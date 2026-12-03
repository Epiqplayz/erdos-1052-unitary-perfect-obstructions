// Exact, zero-float, zero-external-solver C++17+GMP verifier for UPNs and unitary 2^s-multiperfect numbers
// restricted to the surviving component box C(B) (e.g. data/seg_1e16.txt).
// Compile: g++ -O3 -Wall -Wextra -std=c++17 solve_box_exact.cpp -lgmpxx -lgmp -o /tmp/solve_box_exact
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

struct SurvOdd {
    uint64_t q;
    uint64_t p;
    int pid;
    int e;
    int dv2;
    int dv3;
    vector<pair<int, int>> fac_odd; // (prime_id, exp) excluding 2 and 3 (3 stored in dv3 when pid_3 >= 0, also in fac_odd)
    int64_t w_ub; // ceil(LOG_SCALE * ln(1 + 1/q))
};

static const int64_t LOG_SCALE = 1000000000000LL; // 10^12
static mpz_class Z_LOG_SCALE;
static mpq_class LN2_LB;
static mpq_class LN3_2_LB;

static int64_t exact_log1p_inv_ub(uint64_t c) {
    if (c >= 1000000000000ULL) return 1;
    if (c >= 1000000ULL) return (LOG_SCALE + (int64_t)c - 1) / (int64_t)c;
    if (c >= 1000ULL) {
        __int128 c2 = (__int128)c * c;
        __int128 num = (__int128)LOG_SCALE * (2 * (__int128)c - 1);
        __int128 den = 2 * c2;
        return (int64_t)((num + den - 1) / den) + 1;
    }
    mpq_class x(1, c);
    mpq_class sum(0), xp = x;
    for (int k = 1; k <= 15; ++k) {
        if (k & 1) sum += xp / k;
        else sum -= xp / k;
        xp *= x;
    }
    mpq_class scaled = sum * Z_LOG_SCALE;
    mpz_class q, r;
    mpz_fdiv_qr(q.get_mpz_t(), r.get_mpz_t(), scaled.get_num_mpz_t(), scaled.get_den_mpz_t());
    if (r != 0) q += 1;
    return q.get_si();
}

static int64_t exact_log_ratio_lb(const mpq_class& target, const mpq_class& cur_prod) {
    mpq_class ratio = target / cur_prod;
    if (ratio <= 1) return 0;
    int k2 = 0;
    while (ratio >= 2) { ratio /= 2; k2++; }
    int k32 = 0;
    if (ratio.get_num() * 2 > ratio.get_den() * 3) {
        ratio = (ratio * 2) / 3;
        k32 = 1;
    }
    mpq_class y = ratio - 1;
    if (k2 == 0 && k32 == 0 && y.get_num() * 100 < y.get_den()) {
        mpz_class Yz = (y.get_num() * Z_LOG_SCALE) / y.get_den();
        int64_t Y = Yz.get_si();
        __int128 y1 = (__int128)(Y + 1) * (Y + 1);
        int64_t sub = (int64_t)((y1 + 2LL * LOG_SCALE - 1) / (2LL * LOG_SCALE));
        return Y > sub ? (Y - sub) : 0;
    }
    mpz_class Yz = (y.get_num() * Z_LOG_SCALE) / y.get_den();
    __int128 Ylo = Yz.get_si();
    __int128 Yhi = Ylo + 1;
    __int128 p_lo = Ylo, p_hi = Yhi, sum = Ylo;
    for (int k = 2; k <= 28; ++k) {
        p_lo = (p_lo * Ylo) / LOG_SCALE;
        p_hi = (p_hi * Yhi + LOG_SCALE - 1) / LOG_SCALE;
        if (k & 1) sum += p_lo / k;
        else sum -= (p_hi + k - 1) / k;
        if (p_hi == 0) break;
    }
    if (k2 > 0 || k32 > 0) {
        mpq_class base = LN2_LB * k2 + LN3_2_LB * k32;
        mpq_class scaled = base * Z_LOG_SCALE;
        mpz_class q = scaled.get_num() / scaled.get_den();
        sum += q.get_si();
    }
    return sum > 0 ? (int64_t)sum : 0;
}

static void factor_over_primes(uint64_t n, const vector<uint64_t>& primes, vector<pair<int,int>>& out, int& dv2, bool& ok) {
    out.clear();
    dv2 = __builtin_ctzll(n);
    n >>= dv2;
    ok = true;
    for (size_t i = 0; i < primes.size() && n > 1; ++i) {
        uint64_t p = primes[i];
        if (p * p > n) break;
        if (n % p == 0) {
            int c = 0;
            while (n % p == 0) { n /= p; c++; }
            out.push_back({(int)i, c});
        }
    }
    if (n > 1) {
        auto it = lower_bound(primes.begin(), primes.end(), n);
        if (it == primes.end() || *it != n) ok = false;
        else out.push_back({(int)(it - primes.begin()), 1});
    }
}

struct BoxSolver {
    vector<uint64_t> primes;
    vector<SurvOdd> items;          // sorted by q ascending!
    vector<vector<int>> by_prime;   // prime_id -> item indices sorted by q
    vector<int> max_e_by_prime;
    vector<int> order_primes_by_w;

    int P = 0;
    int pid_3 = -1;
    int cur_a = 0, cur_s = 1;
    mpq_class target;
    uint64_t nodes = 0;
    vector<string> solutions;

    vector<uint8_t> used;
    vector<int> sup;
    vector<int> req;
    vector<int> chosen_items;

    bool item_compat_static(int idx, int v2_rem, int v3_rem, uint64_t c_lo) const {
        const auto& it = items[idx];
        if (it.q < c_lo || it.dv2 > v2_rem) return false;
        if (v3_rem >= 0 && it.dv3 > v3_rem) return false;
        for (auto& fv : it.fac_odd) {
            int qid = fv.first, vq = fv.second;
            if (used[qid]) {
                if (sup[qid] < vq) return false;
            } else {
                if (req[qid] + vq > max_e_by_prime[qid]) return false;
            }
        }
        return true;
    }

    int64_t sound_log_ub(int v2_rem, int v3_rem, uint64_t c_lo, uint64_t free_min_q, int num_req, int64_t need_w) const {
        if (v2_rem <= 0) return num_req == 0 ? 0 : -1;
        if (num_req > v2_rem) return -1;
        bool use_v3 = (v3_rem >= 0 && v3_rem <= 14);
        int V3 = use_v3 ? v3_rem : 0;
        int V2 = v2_rem;
        if (V2 > 120) return need_w; // never happens for a<=60, safe non-pruning fallback
        static int64_t dp[122][16], ndp[122][16];
        for (int i = 0; i <= V2; ++i)
            for (int j = 0; j <= V3; ++j) dp[i][j] = -1;
        dp[0][0] = 0;
        int v2_cur = 0;

        for (int pid = 0; pid < P; ++pid) {
            if (req[pid] <= 0) continue;
            int need_e = req[pid];
            struct Opt { int dv2, dv3; int64_t w; };
            Opt opts[64];
            int no = 0;
            bool seen[122][16] = {};
            for (int idx : by_prime[pid]) {
                const auto& it = items[idx];
                if (it.e < need_e || !item_compat_static(idx, v2_rem, v3_rem, c_lo)) continue;
                int kv3 = use_v3 ? it.dv3 : 0;
                if (it.dv2 <= V2 && !seen[it.dv2][kv3] && no < 64) {
                    seen[it.dv2][kv3] = true;
                    opts[no++] = {it.dv2, kv3, it.w_ub};
                }
            }
            if (no == 0) return -1;
            int nv2_max = 0;
            for (int i = 0; i <= V2; ++i)
                for (int j = 0; j <= V3; ++j) ndp[i][j] = -1;
            for (int v2 = 0; v2 <= v2_cur; ++v2) {
                for (int v3 = 0; v3 <= V3; ++v3) {
                    if (dp[v2][v3] < 0) continue;
                    for (int oi = 0; oi < no; ++oi) {
                        int nv2 = v2 + opts[oi].dv2;
                        int nv3 = v3 + opts[oi].dv3;
                        if (nv2 <= V2 && nv3 <= V3) {
                            ndp[nv2][nv3] = max(ndp[nv2][nv3], dp[v2][v3] + opts[oi].w);
                            if (nv2 > nv2_max) nv2_max = nv2;
                        }
                    }
                }
            }
            v2_cur = nv2_max;
            for (int i = 0; i <= v2_cur; ++i)
                for (int j = 0; j <= V3; ++j) dp[i][j] = ndp[i][j];
        }

        // Add free primes (sorted descending by max_w) until all reachable DP buckets are saturated!
        uint64_t eff_free_lo = max(c_lo, free_min_q);
        // Track how many free primes we've seen with dv2=1, kv3=0 (pure dominant option)
        int rem_check = 0;
        for (size_t opi = 0; opi < order_primes_by_w.size(); ++opi) {
            int pid = order_primes_by_w[opi];
            if ((rem_check++ & 15) == 0 && !by_prime[pid].empty()) {
                int64_t w_next = items[by_prime[pid][0]].w_ub;
                int64_t opt_best = -1;
                for (int v2 = 0; v2 <= v2_cur; ++v2) {
                    int64_t tail = (int64_t)(V2 - v2) * w_next;
                    for (int v3 = 0; v3 <= V3; ++v3) {
                        if (dp[v2][v3] >= 0) opt_best = max(opt_best, dp[v2][v3] + tail);
                    }
                }
                if (opt_best < need_w) return -1;
            }
            if (used[pid] || req[pid] > 0) continue;
            struct Opt { int dv2, dv3; int64_t w; };
            Opt opts[64];
            int no = 0;
            bool seen[122][16] = {};
            for (int idx : by_prime[pid]) {
                const auto& it = items[idx];
                if (it.q < eff_free_lo || !item_compat_static(idx, v2_rem, v3_rem, c_lo)) continue;
                int kv3 = use_v3 ? it.dv3 : 0;
                if (it.dv2 <= V2 && !seen[it.dv2][kv3] && no < 64) {
                    seen[it.dv2][kv3] = true;
                    opts[no++] = {it.dv2, kv3, it.w_ub};
                    if (it.dv2 == 1 && kv3 == 0) break;
                }
            }
            if (no == 0) continue;

            int add_max = 0;
            for (int oi = 0; oi < no; ++oi) add_max = max(add_max, opts[oi].dv2);
            int next_v2_cur = min(V2, v2_cur + add_max);
            for (int v2 = v2_cur; v2 >= 0; --v2) {
                for (int v3 = V3; v3 >= 0; --v3) {
                    int64_t cur = dp[v2][v3];
                    if (cur < 0) continue;
                    for (int oi = 0; oi < no; ++oi) {
                        int nv2 = v2 + opts[oi].dv2;
                        int nv3 = v3 + opts[oi].dv3;
                        if (nv2 <= V2 && nv3 <= V3) {
                            int64_t cand = cur + opts[oi].w;
                            if (cand > dp[nv2][nv3]) dp[nv2][nv3] = cand;
                        }
                    }
                }
            }
            v2_cur = next_v2_cur;

        }
        int64_t best = -1;
        for (int v2 = 0; v2 <= v2_cur; ++v2)
            for (int v3 = 0; v3 <= V3; ++v3)
                best = max(best, dp[v2][v3]);
        return best;
    }

    // Fast greedy upper bound ignoring v3/compat when items are many (sound & O(num_req + V2))
    int64_t fast_log_ub(int v2_rem, int v3_rem, uint64_t c_lo, uint64_t free_min_q, int num_req) const {
        if (v2_rem <= 0) return num_req == 0 ? 0 : -1;
        if (num_req > v2_rem) return -1;
        int rem_slots = v2_rem;
        int64_t w = 0;
        for (int pid = 0; pid < P; ++pid) {
            if (req[pid] <= 0) continue;
            int need_e = req[pid];
            int64_t best_w = -1;
            int min_d = 1000;
            for (int idx : by_prime[pid]) {
                const auto& it = items[idx];
                if (it.e < need_e || !item_compat_static(idx, v2_rem, v3_rem, c_lo)) continue;
                best_w = max(best_w, it.w_ub);
                min_d = min(min_d, it.dv2);
            }
            if (best_w < 0) return -1;
            rem_slots -= min_d;
            if (rem_slots < 0) return -1;
            w += best_w;
        }
        if (rem_slots == 0) return w;
        uint64_t eff_free_lo = max(c_lo, free_min_q);
        int taken = 0;
        for (int pid : order_primes_by_w) {
            if (used[pid] || req[pid] > 0) continue;
            int64_t bw = -1;
            for (int idx : by_prime[pid]) {
                const auto& it = items[idx];
                if (it.q >= eff_free_lo && item_compat_static(idx, v2_rem, v3_rem, c_lo)) {
                    bw = it.w_ub; // by_prime is sorted by q ascending -> first valid has max w_ub!
                    break;
                }
            }
            if (bw >= 0) {
                w += bw;
                taken++;
                if (taken >= rem_slots) break;
            }
        }
        return w;
    }

    void dfs(int v2_rem, int v3_rem, uint64_t min_q, const mpq_class& cur_prod, int num_req) {
        nodes++;
        if (cur_prod > target) return;
        if (cur_prod == target) {
            if (v2_rem == 0 && (v3_rem < 0 || v3_rem == 0) && num_req == 0) {
                bool ok = true;
                for (int pid = 0; pid < P; ++pid) if (sup[pid] != 0) { ok = false; break; }
                if (ok) {
                    mpz_class n_val(1);
                    n_val <<= cur_a;
                    vector<pair<uint64_t, int>> comps;
                    for (int idx : chosen_items) {
                        comps.push_back({items[idx].p, items[idx].e});
                        for (int k = 0; k < items[idx].e; ++k) n_val *= (unsigned long)items[idx].p;
                    }
                    sort(comps.begin(), comps.end());
                    ostringstream oss;
                    oss << "s=" << cur_s << " n=" << n_val << " a=" << cur_a << " [";
                    for (size_t i = 0; i < comps.size(); ++i) {
                        if (i) oss << "*";
                        oss << comps[i].first << "^" << comps[i].second;
                    }
                    oss << "]";
                    solutions.push_back(oss.str());
                }
            }
            return;
        }
        if (v2_rem <= 0 || num_req > v2_rem) return;

        mpq_class inv = cur_prod / (target - cur_prod);
        mpz_class c_lo_z = (inv.get_num() + inv.get_den() - 1) / inv.get_den();
        if (!c_lo_z.fits_ulong_p()) return;
        uint64_t c_lo = c_lo_z.get_ui();

        int64_t need = exact_log_ratio_lb(target, cur_prod);
        if (fast_log_ub(v2_rem, v3_rem, c_lo, min_q, num_req) < need) return;
        if (sound_log_ub(v2_rem, v3_rem, c_lo, min_q, num_req, need) < need) return;

        if (num_req > 0) {
            // MRV: pick req[pid] > 0 with fewest compatible items!
            int pick_pid = -1;
            int best_cnt = 1000000;
            for (int pid = 0; pid < P; ++pid) {
                if (req[pid] <= 0) continue;
                int cnt = 0;
                for (int idx : by_prime[pid]) {
                    if (items[idx].e >= req[pid] && item_compat_static(idx, v2_rem, v3_rem, c_lo)) cnt++;
                }
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; pick_pid = pid; if (cnt == 1) break; }
            }
            int req_e = req[pick_pid];
            req[pick_pid] = 0;
            used[pick_pid] = 1;
            for (int idx : by_prime[pick_pid]) {
                const auto& it = items[idx];
                if (it.e < req_e || !item_compat_static(idx, v2_rem, v3_rem, c_lo)) continue;
                mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(it.q + 1)), mpz_class((unsigned long)it.q));
                if (np > target) continue;

                int prev_sup = sup[pick_pid];
                sup[pick_pid] = it.e - req_e;
                vector<pair<int,int>> undo_sup, undo_req;
                int add_req_cnt = 0;
                for (auto& fv : it.fac_odd) {
                    int qid = fv.first, vq = fv.second;
                    if (used[qid]) {
                        undo_sup.push_back({qid, sup[qid]});
                        sup[qid] -= vq;
                    } else {
                        if (req[qid] == 0) add_req_cnt++;
                        undo_req.push_back({qid, req[qid]});
                        req[qid] += vq;
                    }
                }
                int nv3 = (pick_pid == pid_3) ? sup[pid_3] : (v3_rem < 0 ? -1 : v3_rem - it.dv3);
                chosen_items.push_back(idx);
                dfs(v2_rem - it.dv2, nv3, min_q, np, num_req - 1 + add_req_cnt);
                chosen_items.pop_back();
                for (auto& u : undo_req) req[u.first] = u.second;
                for (auto& u : undo_sup) sup[u.first] = u.second;
                sup[pick_pid] = prev_sup;
            }
            used[pick_pid] = 0;
            req[pick_pid] = req_e;
            return;
        }

        // num_req == 0: pick next free component sorted by q >= max(min_q, c_lo) up to c_hi!
        uint64_t c_start = max(min_q, c_lo);
        // Binary search c_hi: cur_prod * ((c+1)/c)^{v2_rem} >= target
        uint64_t c_hi = items.back().q;
        {
            mpq_class sf(c_hi + 1, c_hi), tp = cur_prod;
            for (int i = 0; i < v2_rem; ++i) tp *= sf;
            if (tp < target) {
                uint64_t lo = c_start, hi = c_hi;
                if (lo > hi) return;
                while (lo < hi) {
                    uint64_t mid = lo + (hi - lo + 1) / 2;
                    mpq_class s2(mid + 1, mid), p2 = cur_prod;
                    for (int i = 0; i < v2_rem; ++i) p2 *= s2;
                    if (p2 >= target) lo = mid; else hi = mid - 1;
                }
                c_hi = lo;
            }
        }
        if (c_start > c_hi) return;

        auto it_lo = lower_bound(items.begin(), items.end(), c_start, [](const SurvOdd& a, uint64_t v){ return a.q < v; });
        for (size_t idx = (size_t)(it_lo - items.begin()); idx < items.size() && items[idx].q <= c_hi; ++idx) {
            const auto& it = items[idx];
            int pid = it.pid;
            if (used[pid] || !item_compat_static((int)idx, v2_rem, v3_rem, c_start)) continue;
            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(it.q + 1)), mpz_class((unsigned long)it.q));
            if (np > target) continue;

            used[pid] = 1;
            int prev_sup = sup[pid];
            sup[pid] = it.e;
            vector<pair<int,int>> undo_sup, undo_req;
            int add_req_cnt = 0;
            for (auto& fv : it.fac_odd) {
                int qid = fv.first, vq = fv.second;
                if (used[qid]) {
                    undo_sup.push_back({qid, sup[qid]});
                    sup[qid] -= vq;
                } else {
                    if (req[qid] == 0) add_req_cnt++;
                    undo_req.push_back({qid, req[qid]});
                    req[qid] += vq;
                }
            }
            int nv3 = (pid == pid_3) ? sup[pid_3] : (v3_rem < 0 ? -1 : v3_rem - it.dv3);
            chosen_items.push_back((int)idx);
            dfs(v2_rem - it.dv2, nv3, it.q + 1, np, add_req_cnt);
            chosen_items.pop_back();
            for (auto& u : undo_req) req[u.first] = u.second;
            for (auto& u : undo_sup) sup[u.first] = u.second;
            sup[pid] = prev_sup;
            used[pid] = 0;
        }
    }
};

int main(int argc, char** argv) {
    Z_LOG_SCALE = mpz_class("1000000000000");
    LN2_LB = 0; LN3_2_LB = 0;
    for (int k = 1; k <= 50; ++k) {
        if (k & 1) LN2_LB += mpq_class(1, k);
        else LN2_LB -= mpq_class(1, k);
    }
    { mpq_class xp(1,2); for (int k=1;k<=40;++k){ if(k&1) LN3_2_LB+=xp/k; else LN3_2_LB-=xp/k; xp*=mpq_class(1,2);} }

    string path = (argc > 1) ? argv[1] : "/home/user/data/seg_1e16.txt";
    int s_max_arg = (argc > 2) ? stoi(argv[2]) : 2;
    auto t0 = chrono::steady_clock::now();

    vector<pair<int, uint64_t>> p2s;
    struct RawOdd { uint64_t q, p; int e; };
    vector<RawOdd> raw_odds;
    ifstream fin(path);
    if (!fin) { cerr << "Failed to open " << path << "\n"; return 1; }
    string tok;
    while (fin >> tok) {
        if (tok == "SURVIVORS:") continue;
        if (tok == "P2") { int a; uint64_t q; fin >> a >> q; p2s.push_back({a, q}); }
        else if (tok == "ODD") { uint64_t q, p; int e; fin >> q >> p >> e; raw_odds.push_back({q, p, e}); }
    }

    BoxSolver bs;
    set<uint64_t> pset;
    for (auto& r : raw_odds) pset.insert(r.p);
    bs.primes.assign(pset.begin(), pset.end());
    bs.P = (int)bs.primes.size();
    auto it3 = lower_bound(bs.primes.begin(), bs.primes.end(), 3ULL);
    if (it3 != bs.primes.end() && *it3 == 3ULL) bs.pid_3 = (int)(it3 - bs.primes.begin());
    bs.by_prime.resize(bs.P);
    bs.max_e_by_prime.assign(bs.P, 0);

    sort(raw_odds.begin(), raw_odds.end(), [](const RawOdd& a, const RawOdd& b){ return a.q < b.q; });
    for (auto& r : raw_odds) {
        vector<pair<int,int>> fac_odd;
        int dv2 = 0; bool ok = false;
        factor_over_primes(r.q + 1, bs.primes, fac_odd, dv2, ok);
        if (!ok) continue;
        int pid = (int)(lower_bound(bs.primes.begin(), bs.primes.end(), r.p) - bs.primes.begin());
        int dv3 = 0;
        for (auto& fv : fac_odd) if (fv.first == bs.pid_3) dv3 = fv.second;
        int idx = (int)bs.items.size();
        int64_t w = exact_log1p_inv_ub(r.q);
        bs.items.push_back({r.q, r.p, pid, r.e, dv2, dv3, std::move(fac_odd), w});
        bs.by_prime[pid].push_back(idx);
        bs.max_e_by_prime[pid] = max(bs.max_e_by_prime[pid], r.e);
    }
    for (int pid = 0; pid < bs.P; ++pid) bs.order_primes_by_w.push_back(pid);
    sort(bs.order_primes_by_w.begin(), bs.order_primes_by_w.end(), [&](int a, int b){
        if (bs.by_prime[a].empty() != bs.by_prime[b].empty()) return bs.by_prime[b].empty();
        if (bs.by_prime[a].empty()) return a < b;
        return bs.items[bs.by_prime[a][0]].w_ub > bs.items[bs.by_prime[b][0]].w_ub;
    });

    mpq_class tot_prod_ub(3, 2);
    for (int pid = 0; pid < bs.P; ++pid) {
        if (bs.by_prime[pid].empty()) continue;
        uint64_t min_q = bs.items[bs.by_prime[pid][0]].q;
        tot_prod_ub *= mpq_class(mpz_class((unsigned long)(min_q + 1)), mpz_class((unsigned long)min_q));
    }
    int max_possible_s = 0;
    {
        mpq_class p2s_val(1);
        while (p2s_val <= tot_prod_ub) { p2s_val *= 2; max_possible_s++; }
        max_possible_s--;
    }
    cout << "[" << path << "] P2=" << p2s.size() << " ODD=" << bs.items.size()
         << " distinct_primes=" << bs.P << " exact_max_s_ub=" << max_possible_s << "\n";

    int s_limit = max(s_max_arg, max_possible_s);
    for (int s = 1; s <= s_limit; ++s) {
        uint64_t nodes_before = bs.nodes;
        size_t sols_before = bs.solutions.size();
        auto ts = chrono::steady_clock::now();
        for (auto& p2 : p2s) {
            int a = p2.first;
            uint64_t q2 = p2.second;
            vector<pair<int,int>> f2;
            int dv2_2 = 0; bool ok2 = false;
            factor_over_primes(q2 + 1, bs.primes, f2, dv2_2, ok2);
            if (!ok2) continue;
            bool cap_ok = true;
            for (auto& fv : f2) if (fv.second > bs.max_e_by_prime[fv.first]) { cap_ok = false; break; }
            if (!cap_ok) continue;

            bs.cur_a = a;
            bs.cur_s = s;
            mpz_class num(1); num <<= (a + s);
            bs.target = mpq_class(num, mpz_class((unsigned long)(q2 + 1)));
            bs.used.assign(bs.P, 0);
            bs.sup.assign(bs.P, 0);
            bs.req.assign(bs.P, 0);
            bs.chosen_items.clear();
            int nreq = 0;
            for (auto& fv : f2) { bs.req[fv.first] = fv.second; nreq++; }
            bs.dfs(a + s, -1, 3, mpq_class(1), nreq);
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        cout << "  s=" << s << " (" << dt << "s, nodes=" << (bs.nodes - nodes_before)
             << "): sols=" << (bs.solutions.size() - sols_before) << "\n";
        for (size_t i = sols_before; i < bs.solutions.size(); ++i) {
            cout << "    FOUND: " << bs.solutions[i] << "\n";
        }
    }
    cout << "Total time: " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
