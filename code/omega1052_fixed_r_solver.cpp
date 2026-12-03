#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <map>
#include <gmp.h>

using u64 = unsigned long long;
using u128 = __uint128_t;

u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1, s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (u64 r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

u64 pollard_rho(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; ; c++) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) { return (mulmod(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = std::__gcd(diff, n);
        }
        if (d != n) return d;
    }
}

void factor_rec(u64 n, std::map<u64, int>& fac) {
    if (n == 1) return;
    if (is_prime_u64(n)) { fac[n]++; return; }
    u64 d = pollard_rho(n);
    factor_rec(d, fac);
    factor_rec(n / d, fac);
}

const int SPF_LIM = 100000002;
std::vector<int> spf;
std::vector<u64> odd_pp;
std::vector<u64> odd_pp_base;
std::vector<int> odd_pp_exp;
std::vector<std::pair<u64, int>> seed_fac[64];

void init_tables() {
    spf.assign(SPF_LIM + 1, 0);
    for (int i = 2; i <= SPF_LIM; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            if ((int64_t)i * i <= SPF_LIM) {
                for (int j = i * i; j <= SPF_LIM; j += i)
                    if (spf[j] == 0) spf[j] = i;
            }
        }
    }
    struct Item { u64 q, p; int e; };
    std::vector<Item> items;
    for (int p = 3; p < SPF_LIM; p += 2) {
        if (spf[p] == p) {
            u128 cur = p;
            int e = 1;
            while (cur < SPF_LIM) {
                items.push_back({(u64)cur, (u64)p, e});
                cur *= p;
                e++;
            }
        }
    }
    std::sort(items.begin(), items.end(), [](const Item& a, const Item& b){ return a.q < b.q; });
    odd_pp.reserve(items.size());
    odd_pp_base.reserve(items.size());
    odd_pp_exp.reserve(items.size());
    for (auto& it : items) {
        odd_pp.push_back(it.q);
        odd_pp_base.push_back(it.p);
        odd_pp_exp.push_back(it.e);
    }
    for (int a = 1; a <= 62; a++) {
        u64 s = (1ULL << a) + 1ULL;
        std::map<u64, int> fac;
        factor_rec(s, fac);
        seed_fac[a].assign(fac.begin(), fac.end());
    }
}

inline void factor_plus1_fast(u64 c, int& v2, std::pair<u64,int>* ofac, int& nofac) {
    u128 m128 = (u128)c + 1;
    v2 = 0;
    while ((m128 & 1) == 0) { m128 >>= 1; v2++; }
    u64 m = (u64)m128;
    nofac = 0;
    if (m <= (u64)SPF_LIM) {
        while (m > 1) {
            int p = spf[m], cnt = 0;
            while (m % p == 0) { m /= p; cnt++; }
            ofac[nofac++] = {(u64)p, cnt};
        }
        return;
    }
    std::map<u64, int> fac;
    for (u64 p : {3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL,41ULL,43ULL,47ULL,53ULL,59ULL,61ULL}) {
        while (m % p == 0) { fac[p]++; m /= p; }
    }
    if (m > 1 && m <= (u64)SPF_LIM) {
        while (m > 1) {
            int p = spf[m];
            while (m % p == 0) { fac[p]++; m /= p; }
        }
    } else if (m > 1) {
        factor_rec(m, fac);
    }
    for (auto& kv : fac) ofac[nofac++] = kv;
}

std::pair<u64, int> as_odd_prime_power(u64 x) {
    if (x < 3 || (x & 1ULL) == 0) return {0ULL, 0};
    if (x < (u64)SPF_LIM) {
        int p = spf[x], e = 0;
        u64 t = x;
        while (t % p == 0) { t /= p; e++; }
        return (t == 1) ? std::make_pair((u64)p, e) : std::make_pair(0ULL, 0);
    }
    for (u64 sp : {3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL,41ULL,43ULL,47ULL,53ULL}) {
        if (x % sp == 0) {
            int e = 0; u64 t = x;
            while (t % sp == 0) { t /= sp; e++; }
            return (t == 1) ? std::make_pair(sp, e) : std::make_pair(0ULL, 0);
        }
    }
    if (is_prime_u64(x)) return {x, 1};
    int max_e = 63 - __builtin_clzll(x);
    for (int e = max_e; e >= 2; e--) {
        u64 lo = 3ULL;
        u64 hi = (e == 2) ? 4294967295ULL : ((e == 3) ? 2642245ULL : (1ULL << (64 / e + 1)));
        while (lo <= hi) {
            u64 mid = lo + (hi - lo) / 2;
            u128 pw = 1; bool ov = false;
            for (int k = 0; k < e; k++) {
                if (pw > (u128)x / mid) { ov = true; break; }
                pw *= mid;
            }
            if (!ov && (u64)pw == x) {
                if ((mid & 1ULL) && is_prime_u64(mid)) return {mid, e};
                break;
            }
            if (ov || (u64)pw > x) hi = mid - 1;
            else lo = mid + 1;
        }
    }
    return {0ULL, 0};
}

struct SolverHybrid {
    int R_target;
    int min_a_req = 1;
    u64 nodes = 0;
    u64 action_A_count = 0;
    u64 action_B_count = 0;
    u64 open_branches = 0;
    int solutions = 0;
    struct SolRec { int r, a; std::vector<u64> odd_c; };
    std::vector<SolRec> sol_list;
    int split_depth = -1;
    struct SavedTask {
        int j; u64 floor_c; int S2;
        std::vector<u64> cc, cp; std::vector<int> ce;
        std::vector<std::pair<u64,int>> lv;
        std::string A_str, B_str;
    };
    std::vector<SavedTask> saved_tasks;


    u64 chosen_c[20];
    u64 chosen_p[20];
    int chosen_e[20];
    int n_chosen = 0;

    u64 L_p[64];
    int L_v[64];
    int n_L = 0;

    mpz_t s_Delta[20], s_minc[20], s_tmp[20], s_pow2a[20], s_lhs[20], s_rhs[20], s_pnum[20], s_pden[20];
    mpz_t s_nA[20], s_nB[20], s_g[20], s_diff[20], s_uq[20];
    mpz_t m1_twoAB, m1_rhs, m1_term2a, m1_denom, m1_numc, m1_cmpz, m1_mincr;

    SolverHybrid(int r) : R_target(r) {
        for (int d = 0; d < 20; d++) {
            mpz_inits(s_Delta[d], s_minc[d], s_tmp[d], s_pow2a[d], s_lhs[d], s_rhs[d],
                      s_pnum[d], s_pden[d], s_nA[d], s_nB[d], s_g[d], s_diff[d], s_uq[d], NULL);
        }
        mpz_inits(m1_twoAB, m1_rhs, m1_term2a, m1_denom, m1_numc, m1_cmpz, m1_mincr, NULL);
    }
    ~SolverHybrid() {
        for (int d = 0; d < 20; d++) {
            mpz_clears(s_Delta[d], s_minc[d], s_tmp[d], s_pow2a[d], s_lhs[d], s_rhs[d],
                       s_pnum[d], s_pden[d], s_nA[d], s_nB[d], s_g[d], s_diff[d], s_uq[d], NULL);
        }
        mpz_clears(m1_twoAB, m1_rhs, m1_term2a, m1_denom, m1_numc, m1_cmpz, m1_mincr, NULL);
    }

    inline int get_L(u64 p) const {
        for (int i = 0; i < n_L; i++) if (L_p[i] == p) return L_v[i];
        return 0;
    }
    inline void add_L(u64 p, int dv) {
        for (int i = 0; i < n_L; i++) {
            if (L_p[i] == p) { L_v[i] += dv; return; }
        }
        L_p[n_L] = p; L_v[n_L] = dv; n_L++;
    }
    inline void sub_L(u64 p, int dv) {
        for (int i = 0; i < n_L; i++) {
            if (L_p[i] == p) {
                L_v[i] -= dv;
                if (L_v[i] == 0) { L_p[i] = L_p[n_L - 1]; L_v[i] = L_v[n_L - 1]; n_L--; }
                return;
            }
        }
    }
    inline bool is_placed(u64 p, int& e_out) const {
        for (int i = 0; i < n_chosen; i++) {
            if (chosen_p[i] == p) { e_out = chosen_e[i]; return true; }
        }
        return false;
    }

    bool valid_exponent_a(int a, int m, int q_sz) const {
        if (a <= 62) {
            int new_q = 0;
            for (auto& kv : seed_fac[a]) {
                int ep;
                if (is_placed(kv.first, ep)) {
                    if (get_L(kv.first) + kv.second > ep) return false;
                } else {
                    if (get_L(kv.first) == 0) new_q++;
                }
            }
            return (q_sz + new_q <= m);
        }
        for (int i = 0; i < n_chosen; i++) {
            u64 p = chosen_p[i];
            int rem = chosen_e[i] - get_L(p);
            u128 mod = 1; bool ov = false;
            for (int k = 0; k <= rem; k++) {
                mod *= p;
                if (mod > (u128)UINT64_MAX) { ov = true; break; }
            }
            if (!ov) {
                u64 m64 = (u64)mod;
                if ((powmod(2ULL, (u64)a, m64) + 1ULL) % m64 == 0) return false;
            }
        }
        return true;
    }


    void dfs_fixed_a(int j, u64 floor_c, int S2, int a_fixed, mpz_t A, mpz_t B) {
        nodes++;
        int m = R_target - j;
        if (S2 + m > a_fixed + 1) return;

        std::pair<u64, int> Q[20];
        int q_sz = 0;
        for (int i = 0; i < n_chosen; i++) {
            if (get_L(chosen_p[i]) > chosen_e[i]) return;
        }
        for (int i = 0; i < n_L; i++) {
            int ep;
            if (!is_placed(L_p[i], ep)) {
                if (q_sz >= m) return;
                Q[q_sz++] = {L_p[i], L_v[i]};
            }
        }
        std::sort(Q, Q + q_sz);

        // Target: (A / B) * prod_{t=1}^m (1 + 1/c_t) == 2^(a+1) / (2^a + 1)
        // Let lhs_base = A * (2^a + 1), rhs_base = B * 2^(a+1). Need lhs_base < rhs_base!
        mpz_t& tmp = s_tmp[j];
        mpz_t& pow2a = s_pow2a[j];
        mpz_t& lhs_base = s_lhs[j];
        mpz_t& rhs_base = s_rhs[j];
        mpz_t& p_num = s_pnum[j];
        mpz_t& p_den = s_pden[j];
        mpz_t& diff = s_diff[j];

        mpz_ui_pow_ui(pow2a, 2, a_fixed);
        mpz_add_ui(tmp, pow2a, 1);
        mpz_mul(lhs_base, A, tmp);            // A * (2^a + 1)
        mpz_mul_2exp(rhs_base, B, a_fixed+1); // B * 2^(a+1)
        if (mpz_cmp(lhs_base, rhs_base) >= 0) return;

        if (m == 1) {
            // lhs_base * (cr + 1) == rhs_base * cr  <=>  (rhs_base - lhs_base) * cr == lhs_base!
            mpz_sub(diff, rhs_base, lhs_base);
            if (!mpz_divisible_p(lhs_base, diff)) return;
            mpz_divexact(m1_cmpz, lhs_base, diff);
            if (!mpz_fits_ulong_p(m1_cmpz)) { open_branches++; return; }
            u64 cr = mpz_get_ui(m1_cmpz);
            if (cr <= floor_c) return;
            auto pp = as_odd_prime_power(cr);
            if (pp.first == 0) return;
            int e_tmp;
            if (is_placed(pp.first, e_tmp)) return;
            if (q_sz == 1 && pp.first != Q[0].first) return;

            int v2_cr; std::pair<u64,int> ofac_cr[24]; int nofac_cr = 0;
            factor_plus1_fast(cr, v2_cr, ofac_cr, nofac_cr);
            if (S2 + v2_cr != a_fixed + 1) return;

            std::map<u64, int> tot;
            for (int i = 0; i < n_L; i++) tot[L_p[i]] += L_v[i];
            for (int i = 0; i < nofac_cr; i++) tot[ofac_cr[i].first] += ofac_cr[i].second;

            bool ok = true;
            for (auto& kv : tot) {
                if (kv.second == 0) continue;
                if (kv.first == pp.first) {
                    if (kv.second != pp.second) { ok = false; break; }
                } else {
                    int ep;
                    if (!is_placed(kv.first, ep) || ep != kv.second) { ok = false; break; }
                }
            }
            if (ok) {
                for (int i = 0; i < n_chosen; i++) {
                    if (tot[chosen_p[i]] != chosen_e[i]) { ok = false; break; }
                }
                if (tot[pp.first] != pp.second) ok = false;
            }
            if (ok) {
                #pragma omp critical
                {
                    solutions++;
                    std::vector<u64> all_c(chosen_c, chosen_c + n_chosen);
                    all_c.push_back(cr);
                    std::sort(all_c.begin(), all_c.end());
                    sol_list.push_back({R_target, a_fixed, all_c});
                    std::cout << "  [SOLUTION-FA r=" << R_target << "] a=" << a_fixed << " odd=(";
                    for (size_t k = 0; k < all_c.size(); k++) std::cout << (k?",":"") << all_c[k];
                    std::cout << ")\n" << std::flush;
                }
            }
            return;
        }

        // Strict lower bound on ANY future component c: lhs_base * (c + 1) < rhs_base * c  <=>  c > lhs_base / (rhs_base - lhs_base)
        mpz_sub(diff, rhs_base, lhs_base);
        mpz_fdiv_q(s_minc[j], lhs_base, diff);
        mpz_add_ui(s_minc[j], s_minc[j], 1);
        if (!mpz_fits_ulong_p(s_minc[j])) { open_branches++; return; }
        u64 abs_min_c = std::max(floor_c + 1, (u64)mpz_get_ui(s_minc[j]));
        if ((abs_min_c & 1ULL) == 0) abs_min_c++;

        u64 q_min_pw[20], min_q_pow[20];
        for (int qi = 0; qi < q_sz; qi++) {
            u64 q = Q[qi].first;
            int min_e = Q[qi].second;
            u128 pw = 1; u64 found_pw = 0;
            for (int e = 1; e <= 62; e++) {
                pw *= q;
                if (pw > (1ULL << 62)) break;
                if (e < min_e || (u64)pw < abs_min_c) continue;
                bool bad = false;
                for (int i = 0; i < n_chosen; i++) {
                    u64 pp = chosen_p[i];
                    if (get_L(pp) == chosen_e[i] && (((u64)pw + 1ULL) % pp == 0)) { bad = true; break; }
                }
                if (!bad) { found_pw = (u64)pw; break; }
            }
            q_min_pw[qi] = (found_pw == 0) ? (1ULL << 62) : found_pw;
            min_q_pow[qi] = q_min_pw[qi];
        }
        std::sort(min_q_pow, min_q_pow + q_sz);

        // Try Action A on Q first!
        int best_qi = -1; u64 best_U = UINT64_MAX; int best_cnt = 1000;
        for (int qi = 0; qi < q_sz; qi++) {
            mpz_set(p_num, lhs_base); mpz_set(p_den, rhs_base);
            u64 others[20]; int no = 0;
            for (int k = 0; k < q_sz; k++) if (k != qi) others[no++] = q_min_pw[k];
            std::sort(others, others + no);
            int free_slots = (m - 1) - no;
            u64 cur = abs_min_c;
            for (int s = 0; s < free_slots; s++) {
                mpz_mul_ui(p_num, p_num, cur + 1); mpz_mul_ui(p_den, p_den, cur); cur += 2;
            }
            for (int k = 0; k < no; k++) {
                u64 val = std::max(cur, others[k]);
                mpz_mul_ui(p_num, p_num, val + 1); mpz_mul_ui(p_den, p_den, val); cur = val + 2;
            }
            if (mpz_cmp(p_num, p_den) < 0) {
                mpz_sub(diff, p_den, p_num);
                mpz_fdiv_q(s_uq[j], p_num, diff);
                if (mpz_cmp_ui(s_uq[j], (1ULL << 61)) < 0) {
                    u64 U = mpz_get_ui(s_uq[j]);
                    int cnt = 0; u128 pw = 1;
                    for (int e = 1; e <= 62; e++) {
                        pw *= Q[qi].first; if (pw > U) break;
                        if (e >= Q[qi].second && (u64)pw >= abs_min_c) cnt++;
                    }
                    if (cnt == 0) return;
                    if (cnt < best_cnt || (cnt == best_cnt && U < best_U)) {
                        best_cnt = cnt; best_U = U; best_qi = qi;
                    }
                }
            }
        }

        mpz_t& nA = s_nA[j]; mpz_t& nB = s_nB[j]; mpz_t& g = s_g[j];
        std::pair<u64,int> ofac[24]; int nofac = 0;

        if (best_qi != -1) {
            u64 qstar = Q[best_qi].first; int min_e = Q[best_qi].second;
            u128 pw = 1;
            for (int e = 1; e <= 62; e++) {
                pw *= qstar; if (pw > best_U) break;
                u64 c = (u64)pw;
                if (e < min_e || c < abs_min_c) continue;
                int v2_c; factor_plus1_fast(c, v2_c, ofac, nofac);
                if (S2 + v2_c + (m - 1) > a_fixed + 1) continue;
                bool bad = false; int new_Q = 0;
                for (int k = 0; k < nofac; k++) {
                    u64 qf = ofac[k].first; int vf = ofac[k].second;
                    if (qf == qstar) { bad = true; break; }
                    int ep;
                    if (is_placed(qf, ep)) { if (get_L(qf) + vf > ep) { bad = true; break; } }
                    else if (get_L(qf) == 0) new_Q++;
                }
                if (bad || q_sz - 1 + new_Q > m - 1) continue;

                mpz_mul_ui(nA, A, c + 1); mpz_mul_ui(nB, B, c);
                mpz_gcd(g, nA, nB); mpz_divexact(nA, nA, g); mpz_divexact(nB, nB, g);
                chosen_c[n_chosen] = c; chosen_p[n_chosen] = qstar; chosen_e[n_chosen] = e; n_chosen++;
                for (int k = 0; k < nofac; k++) add_L(ofac[k].first, ofac[k].second);
                dfs_fixed_a(j + 1, floor_c, S2 + v2_c, a_fixed, nA, nB);
                for (int k = 0; k < nofac; k++) sub_L(ofac[k].first, ofac[k].second);
                n_chosen--;
            }
            return;
        }

        // Action B in fixed_a:
        auto feasible_c = [&](u64 c) -> bool {
            mpz_set(p_num, lhs_base); mpz_set(p_den, rhs_base);
            mpz_mul_ui(p_num, p_num, c + 1); mpz_mul_ui(p_den, p_den, c);
            int big_q = 0;
            for (int qi = 0; qi < q_sz; qi++) if (min_q_pow[qi] > c) big_q++;
            if (big_q > m - 1) return false;
            int free_slots = (m - 1) - big_q;
            u64 cur = c + 2;
            for (int s = 0; s < free_slots; s++) {
                mpz_mul_ui(p_num, p_num, cur + 1); mpz_mul_ui(p_den, p_den, cur); cur += 2;
            }
            for (int qi = 0; qi < q_sz; qi++) {
                if (min_q_pow[qi] > c) {
                    u64 val = std::max(cur, min_q_pow[qi]);
                    mpz_mul_ui(p_num, p_num, val + 1); mpz_mul_ui(p_den, p_den, val); cur = val + 2;
                }
            }
            return mpz_cmp(p_num, p_den) >= 0;
        };

        u64 c_lo = (q_sz == m) ? std::max(abs_min_c, min_q_pow[0]) : abs_min_c;
        if ((c_lo & 1ULL) == 0) c_lo++;
        if (!feasible_c(c_lo)) return;
        u64 k_lo = (c_lo - 1) / 2, step = 1;
        while ((2 * (k_lo + step) + 1) < (1ULL << 60) && feasible_c(2 * (k_lo + step) + 1)) step *= 2;
        u64 k_hi = k_lo + step;
        if (2 * k_hi + 1 >= (1ULL << 60)) k_hi = ((1ULL << 60) - 1) / 2;
        while (k_lo < k_hi) {
            u64 k_mid = k_lo + (k_hi - k_lo + 1) / 2;
            if (feasible_c(2 * k_mid + 1)) k_lo = k_mid; else k_hi = k_mid - 1;
        }
        u64 c_max = 2 * k_lo + 1;

        std::vector<std::tuple<u64, u64, int>> cands;
        if (c_max >= (1ULL << 60) - 3ULL) { open_branches++; return; }
        if (q_sz == m) {
            for (int qi = 0; qi < q_sz; qi++) {
                u64 q = Q[qi].first; int min_e = Q[qi].second; u128 pw = 1;
                for (int e = 1; e <= 62; e++) {
                    pw *= q; if (pw > c_max) break;
                    if (e >= min_e && (u64)pw >= abs_min_c) cands.push_back({(u64)pw, q, e});
                }
            }
            std::sort(cands.begin(), cands.end());
        } else if (q_sz == m - 1 && c_max < (1ULL << 61)) {
            for (int qi = 0; qi < q_sz; qi++) {
                u64 q = Q[qi].first; int min_e = Q[qi].second; u128 pw = 1;
                for (int e = 1; e <= 62; e++) {
                    pw *= q; if (pw > c_max) break;
                    if (e >= min_e && (u64)pw >= abs_min_c) cands.push_back({(u64)pw, q, e});
                }
            }
            std::vector<std::pair<u64, int>> smooth_primes;
            for (int i = 0; i < n_chosen; i++) {
                int lv = get_L(chosen_p[i]);
                if (lv < chosen_e[i]) smooth_primes.push_back({chosen_p[i], chosen_e[i] - lv});
            }
            for (int qi = 0; qi < q_sz; qi++) smooth_primes.push_back({Q[qi].first, 62});
            u64 M_max = c_max + 1, M_min = abs_min_c + 1;
            int max_v2 = (a_fixed + 1) - S2 - (m - 1);
            auto gen_smooth = [&](auto& self, size_t idx, u128 cur_odd) -> void {
                if (idx == smooth_primes.size()) {
                    u128 m2 = cur_odd * 2;
                    for (int v = 1; v <= max_v2 && m2 <= M_max; v++, m2 *= 2) {
                        if (m2 >= M_min) {
                            u64 cand_c = (u64)m2 - 1;
                            auto pp = as_odd_prime_power(cand_c);
                            if (pp.first != 0) {
                                int ep_tmp;
                                if (!is_placed(pp.first, ep_tmp) && get_L(pp.first) == 0)
                                    cands.push_back({cand_c, pp.first, pp.second});
                            }
                        }
                    }
                    return;
                }
                u64 sp = smooth_primes[idx].first; int max_e = smooth_primes[idx].second;
                u128 pw = cur_odd;
                for (int e = 0; e <= max_e; e++) {
                    if (pw * 2 > M_max) break;
                    self(self, idx + 1, pw);
                    pw *= sp;
                }
            };
            gen_smooth(gen_smooth, 0, 1);
            std::sort(cands.begin(), cands.end());
            cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
        } else if (c_max < (u64)SPF_LIM) {
            auto it_start = std::lower_bound(odd_pp.begin(), odd_pp.end(), abs_min_c);
            for (size_t idx = it_start - odd_pp.begin(); idx < odd_pp.size() && odd_pp[idx] <= c_max; idx++) {
                u64 c = odd_pp[idx], p = odd_pp_base[idx]; int e = odd_pp_exp[idx];
                int ep_tmp; if (is_placed(p, ep_tmp)) continue;
                int lvp = get_L(p);
                if (lvp > 0) { if (e < lvp) continue; }
                else if (q_sz + 1 > m) continue;
                cands.push_back({c, p, e});
            }
        } else {
            open_branches++;
            return;
        }

        for (auto& [c, p, e] : cands) {
            int v2_c; factor_plus1_fast(c, v2_c, ofac, nofac);
            if (S2 + v2_c + (m - 1) > a_fixed + 1) continue;
            bool bad = false; int new_Q = 0; bool p_in_Q = (get_L(p) > 0);
            for (int k = 0; k < nofac; k++) {
                u64 qf = ofac[k].first; int vf = ofac[k].second;
                if (qf == p) { bad = true; break; }
                int ep;
                if (is_placed(qf, ep)) { if (get_L(qf) + vf > ep) { bad = true; break; } }
                else if (get_L(qf) == 0) new_Q++;
            }
            if (bad || q_sz - (p_in_Q ? 1 : 0) + new_Q > m - 1) continue;
            mpz_mul_ui(nA, A, c + 1); mpz_mul_ui(nB, B, c);
            mpz_gcd(g, nA, nB); mpz_divexact(nA, nA, g); mpz_divexact(nB, nB, g);
            chosen_c[n_chosen] = c; chosen_p[n_chosen] = p; chosen_e[n_chosen] = e; n_chosen++;
            for (int k = 0; k < nofac; k++) add_L(ofac[k].first, ofac[k].second);
            dfs_fixed_a(j + 1, c, S2 + v2_c, a_fixed, nA, nB);
            for (int k = 0; k < nofac; k++) sub_L(ofac[k].first, ofac[k].second);
            n_chosen--;
        }
    }

    void dfs(int j, u64 floor_c, int S2, mpz_t A, mpz_t B) {
        nodes++;
        if (j == split_depth) {
            SavedTask st;
            st.j = j; st.floor_c = floor_c; st.S2 = S2;
            st.cc.assign(chosen_c, chosen_c + n_chosen);
            st.cp.assign(chosen_p, chosen_p + n_chosen);
            st.ce.assign(chosen_e, chosen_e + n_chosen);
            for (int i = 0; i < n_L; i++) st.lv.push_back({L_p[i], L_v[i]});
            char* sa = mpz_get_str(NULL, 16, A);
            char* sb = mpz_get_str(NULL, 16, B);
            st.A_str = sa; st.B_str = sb;
            free(sa); free(sb);
            saved_tasks.push_back(std::move(st));
            return;
        }
        int m = R_target - j;

        std::pair<u64, int> Q[20];
        int q_sz = 0;
        for (int i = 0; i < n_chosen; i++) {
            if (get_L(chosen_p[i]) > chosen_e[i]) return;
        }
        for (int i = 0; i < n_L; i++) {
            int ep;
            if (!is_placed(L_p[i], ep)) {
                if (q_sz >= m) return;
                Q[q_sz++] = {L_p[i], L_v[i]};
            }
        }
        // Sort Q by prime for canonical determinism!
        std::sort(Q, Q + q_sz);

        mpz_t& Delta = s_Delta[j];
        mpz_mul_ui(Delta, B, 2);
        mpz_sub(Delta, Delta, A);
        if (mpz_sgn(Delta) <= 0) return;

        mpz_t& min_c_mpz = s_minc[j];
        mpz_fdiv_q(min_c_mpz, A, Delta);
        mpz_add_ui(min_c_mpz, min_c_mpz, 1);
        if (!mpz_fits_ulong_p(min_c_mpz)) {
            #pragma omp critical
            { std::cout << "  [OPEN-MINC j=" << j << "]\n"; }
            open_branches++; return;
        }
        u64 abs_min_c = std::max(floor_c + 1, (u64)mpz_get_ui(min_c_mpz));
        if ((abs_min_c & 1ULL) == 0) abs_min_c++;

        if (m == 1) {
            mpz_mul(m1_twoAB, A, B);
            mpz_mul_ui(m1_twoAB, m1_twoAB, 2);

            mpz_set_ui(m1_mincr, abs_min_c);
            if (q_sz == 1) {
                mpz_set_ui(m1_mincr, 1);
                int e = 0;
                while (e < Q[0].second || mpz_cmp_ui(m1_mincr, abs_min_c) < 0) {
                    mpz_mul_ui(m1_mincr, m1_mincr, Q[0].first);
                    e++;
                }
            }
            int a_min = std::max(min_a_req, S2);
            mpz_mul(m1_denom, Delta, m1_mincr);
            mpz_sub(m1_denom, m1_denom, A);
            if (mpz_sgn(m1_denom) <= 0) mpz_set_ui(m1_denom, 1);
            mpz_fdiv_q(m1_rhs, m1_twoAB, m1_denom);
            mpz_add(m1_rhs, m1_rhs, A);
            mpz_fdiv_q(m1_rhs, m1_rhs, Delta);
            size_t max_bits = mpz_sizeinbase(m1_rhs, 2) + 1;

            for (int a = a_min; a <= (int)max_bits; a++) {
                if (!valid_exponent_a(a, 1, q_sz)) continue;
                mpz_mul_2exp(m1_term2a, Delta, a);
                mpz_sub(m1_term2a, m1_term2a, A);
                if (mpz_sgn(m1_term2a) <= 0) continue;
                if (mpz_cmp(m1_term2a, m1_twoAB) > 0) break;
                if (!mpz_divisible_p(m1_twoAB, m1_term2a)) continue;

                mpz_divexact(m1_numc, m1_twoAB, m1_term2a);
                mpz_add(m1_numc, m1_numc, A);
                if (!mpz_divisible_p(m1_numc, Delta)) continue;
                mpz_divexact(m1_cmpz, m1_numc, Delta);

                if (mpz_cmp(m1_cmpz, m1_mincr) < 0) continue;
                if (!mpz_fits_ulong_p(m1_cmpz) || a >= 63) {
                    if (mpz_cmp_ui(m1_cmpz, floor_c) <= 0 || mpz_even_p(m1_cmpz)) continue;
                    bool cop_ok = true;
                    for (int i = 0; i < n_chosen; i++) {
                        if (mpz_divisible_ui_p(m1_cmpz, chosen_p[i])) { cop_ok = false; break; }
                    }
                    if (!cop_ok) continue;
                    if (q_sz > 1) continue;
                    if (q_sz == 1) {
                        mpz_set(m1_rhs, m1_cmpz);
                        while (mpz_divisible_ui_p(m1_rhs, Q[0].first)) mpz_divexact_ui(m1_rhs, m1_rhs, Q[0].first);
                        if (mpz_cmp_ui(m1_rhs, 1) != 0) continue;
                        // Exact pure power of Q[0].first — a genuine solution or verifiable candidate!
                    } else {
                        // Extract maximal exact root base^{k} == m1_cmpz:
                        size_t b_cnt = mpz_sizeinbase(m1_cmpz, 2);
                        mpz_set(m1_rhs, m1_cmpz);
                        for (size_t rk = b_cnt; rk >= 2; rk--) {
                            if (mpz_root(m1_denom, m1_cmpz, rk) != 0) { mpz_set(m1_rhs, m1_denom); break; }
                        }
                        // Note: mpz_probab_prime_p == 0 is a 100% deterministic Fermat/Miller-Rabin compositeness proof!
                        if (mpz_probab_prime_p(m1_rhs, 25) == 0) continue;
                        if (mpz_fits_ulong_p(m1_rhs) && !is_prime_u64(mpz_get_ui(m1_rhs))) continue;
                    }
                    #pragma omp critical
                    {
                        char* sc = mpz_get_str(NULL, 10, m1_cmpz);
                        std::cout << "  [OPEN-M1 a=" << a << " q_sz=" << q_sz << " cr=" << sc << "] chosen=(";
                        for (int i=0;i<n_chosen;i++) std::cout << (i?",":"") << chosen_c[i];
                        std::cout << ")\n";
                        free(sc);
                    }
                    open_branches++; continue;
                }
                u64 cr = mpz_get_ui(m1_cmpz);
                if (cr <= floor_c) continue;
                auto pp = as_odd_prime_power(cr);
                if (pp.first == 0) continue;
                int e_tmp;
                if (is_placed(pp.first, e_tmp)) continue;
                if (q_sz == 1 && pp.first != Q[0].first) continue;

                int v2_cr; std::pair<u64,int> ofac_cr[24]; int nofac_cr = 0;
                factor_plus1_fast(cr, v2_cr, ofac_cr, nofac_cr);
                if (S2 + v2_cr != a + 1) continue;

                std::map<u64, int> tot;
                for (int i = 0; i < n_L; i++) tot[L_p[i]] += L_v[i];
                for (int i = 0; i < nofac_cr; i++) tot[ofac_cr[i].first] += ofac_cr[i].second;
                for (auto& kv : seed_fac[a]) tot[kv.first] += kv.second;

                bool ok = true;
                for (auto& kv : tot) {
                    if (kv.second == 0) continue;
                    if (kv.first == pp.first) {
                        if (kv.second != pp.second) { ok = false; break; }
                    } else {
                        int ep;
                        if (!is_placed(kv.first, ep) || ep != kv.second) { ok = false; break; }
                    }
                }
                if (ok) {
                    for (int i = 0; i < n_chosen; i++) {
                        if (tot[chosen_p[i]] != chosen_e[i]) { ok = false; break; }
                    }
                    if (tot[pp.first] != pp.second) ok = false;
                }
                if (ok) {
                    #pragma omp critical
                    {
                    solutions++;
                    std::vector<u64> all_c(chosen_c, chosen_c + n_chosen);
                    all_c.push_back(cr);
                    std::sort(all_c.begin(), all_c.end());
                    sol_list.push_back({R_target, a, all_c});
                    std::cout << "  [SOLUTION r=" << R_target << "] a=" << a << " odd=(";
                    for (size_t k = 0; k < all_c.size(); k++) std::cout << (k?",":"") << all_c[k];
                    std::cout << ")\n" << std::flush;
                    }
                }
            }
            return;
        }

        // Compute min_q_pow[qi] (unsorted, aligned with Q[qi]) AND sorted copy!
        u64 q_min_pw[20];
        u64 min_q_pow[20];
        for (int qi = 0; qi < q_sz; qi++) {
            u64 q = Q[qi].first;
            int min_e = Q[qi].second;
            u128 pw = 1;
            u64 found_pw = 0;
            for (int e = 1; e <= 62; e++) {
                pw *= q;
                if (pw > (1ULL << 62)) break;
                if (e < min_e || (u64)pw < abs_min_c) continue;
                bool bad = false;
                for (int i = 0; i < n_chosen; i++) {
                    u64 pp = chosen_p[i];
                    if (get_L(pp) == chosen_e[i] && (((u64)pw + 1ULL) % pp == 0)) { bad = true; break; }
                }
                if (!bad) { found_pw = (u64)pw; break; }
            }
            q_min_pw[qi] = (found_pw == 0) ? (1ULL << 62) : found_pw;
            min_q_pow[qi] = q_min_pw[qi];
        }
        std::sort(min_q_pow, min_q_pow + q_sz);

        mpz_t& tmp = s_tmp[j];
        mpz_t& pow2a0 = s_pow2a[j];
        mpz_t& lhs_base = s_lhs[j];
        mpz_t& rhs_base = s_rhs[j];
        mpz_t& p_num = s_pnum[j];
        mpz_t& p_den = s_pden[j];

        int a0 = std::max(min_a_req, S2 + m - 1);
        int steps = 0;
        while (true) {
            mpz_ui_pow_ui(pow2a0, 2, a0);
            mpz_mul(tmp, Delta, pow2a0);
            if (mpz_cmp(tmp, A) > 0 && valid_exponent_a(a0, m, q_sz)) break;
            a0++;
            if (++steps > 5000) { open_branches++; return; }
        }
        mpz_add_ui(tmp, pow2a0, 1);
        mpz_mul(lhs_base, A, tmp);
        mpz_mul_2exp(rhs_base, B, a0 + 1);

        // TEST ACTION A: Is there a forced prime Q[qi] whose maximum feasible power U(qi) is < 2^62?
        // For a given qi, the OTHER m-1 components consist of (q_sz - 1) forced primes and (m - q_sz) free components >= abs_min_c!
        int best_qi = -1;
        u64 best_U = UINT64_MAX;
        int best_num_exps = 1000;

        if (q_sz > 0) {
            // Sort other q_min_pw to get tightest valid upper product of the other m-1 components
            for (int qi = 0; qi < q_sz; qi++) {
                mpz_set(p_num, lhs_base);
                mpz_set(p_den, rhs_base);
                u64 others[20];
                int no = 0;
                for (int k = 0; k < q_sz; k++) if (k != qi) others[no++] = q_min_pw[k];
                std::sort(others, others + no);

                int free_slots = (m - 1) - no;
                u64 cur = abs_min_c;
                for (int s = 0; s < free_slots; s++) {
                    mpz_mul_ui(p_num, p_num, cur + 1);
                    mpz_mul_ui(p_den, p_den, cur);
                    cur += 2;
                }
                for (int k = 0; k < no; k++) {
                    u64 val = std::max(cur, others[k]);
                    mpz_mul_ui(p_num, p_num, val + 1);
                    mpz_mul_ui(p_den, p_den, val);
                    cur = val + 2;
                }
                // Need p_num * (c + 1) >= p_den * c  <=>  p_num >= (p_den - p_num) * c!
                if (mpz_cmp(p_num, p_den) < 0) {
                    mpz_sub(s_diff[j], p_den, p_num);
                    mpz_fdiv_q(s_uq[j], p_num, s_diff[j]); // max valid value of Q[qi]^e!
                    if (mpz_cmp_ui(s_uq[j], (1ULL << 61)) < 0) {
                        u64 U = mpz_get_ui(s_uq[j]);
                        // Count how many exponents e >= Q[qi].second have Q[qi]^e in [abs_min_c, U]!
                        int cnt = 0;
                        u128 pw = 1;
                        for (int e = 1; e <= 62; e++) {
                            pw *= Q[qi].first;
                            if (pw > U) break;
                            if (e >= Q[qi].second && (u64)pw >= abs_min_c) cnt++;
                        }
                        if (cnt == 0) return; // IMMEDIATE DEAD END! Q[qi] has ZERO valid exponents!
                        if (cnt < best_num_exps || (cnt == best_num_exps && U < best_U)) {
                            best_num_exps = cnt;
                            best_U = U;
                            best_qi = qi;
                        }
                    }
                }
            }
        }

        mpz_t& nA = s_nA[j];
        mpz_t& nB = s_nB[j];
        mpz_t& g = s_g[j];
        std::pair<u64,int> ofac[24];
        int nofac = 0;

        // EXECUTE ACTION A if found! (floor_c DOES NOT CHANGE!)
        if (best_qi != -1) {
            action_A_count++;
            u64 qstar = Q[best_qi].first;
            int min_e = Q[best_qi].second;
            u128 pw = 1;
            for (int e = 1; e <= 62; e++) {
                pw *= qstar;
                if (pw > best_U) break;
                u64 c = (u64)pw;
                if (e < min_e || c < abs_min_c) continue;

                int v2_c;
                factor_plus1_fast(c, v2_c, ofac, nofac);
                bool bad = false;
                int new_Q_added = 0;
                for (int k = 0; k < nofac; k++) {
                    u64 qf = ofac[k].first;
                    int vf = ofac[k].second;
                    if (qf == qstar) { bad = true; break; }
                    int ep;
                    if (is_placed(qf, ep)) {
                        if (get_L(qf) + vf > ep) { bad = true; break; }
                    } else {
                        if (get_L(qf) == 0) new_Q_added++;
                    }
                }
                if (bad) continue;
                if (q_sz - 1 + new_Q_added > m - 1) continue;

                mpz_mul_ui(nA, A, c + 1);
                mpz_mul_ui(nB, B, c);
                mpz_gcd(g, nA, nB);
                mpz_divexact(nA, nA, g);
                mpz_divexact(nB, nB, g);
                mpz_mul_ui(g, nB, 2);
                if (mpz_cmp(nA, g) >= 0) continue;

                chosen_c[n_chosen] = c;
                chosen_p[n_chosen] = qstar;
                chosen_e[n_chosen] = e;
                n_chosen++;
                for (int k = 0; k < nofac; k++) add_L(ofac[k].first, ofac[k].second);

                // floor_c stays unchanged!
                dfs(j + 1, floor_c, S2 + v2_c, nA, nB);

                for (int k = 0; k < nofac; k++) sub_L(ofac[k].first, ofac[k].second);
                n_chosen--;
            }
            return;
        }

        // EXECUTE ACTION B: Branch on MINIMUM of ALL remaining m components c > floor_c, setting floor_c := c!
        action_B_count++;
        auto feasible_c = [&](u64 c) -> bool {
            mpz_set(p_num, lhs_base);
            mpz_set(p_den, rhs_base);
            mpz_mul_ui(p_num, p_num, c + 1);
            mpz_mul_ui(p_den, p_den, c);

            int big_q = 0;
            for (int qi = 0; qi < q_sz; qi++) if (min_q_pow[qi] > c) big_q++;
            if (big_q > m - 1) return false;
            int free_slots = (m - 1) - big_q;
            u64 cur = c + 2;
            for (int s = 0; s < free_slots; s++) {
                mpz_mul_ui(p_num, p_num, cur + 1);
                mpz_mul_ui(p_den, p_den, cur);
                cur += 2;
            }
            for (int qi = 0; qi < q_sz; qi++) {
                if (min_q_pow[qi] > c) {
                    u64 val = std::max(cur, min_q_pow[qi]);
                    mpz_mul_ui(p_num, p_num, val + 1);
                    mpz_mul_ui(p_den, p_den, val);
                    cur = val + 2;
                }
            }
            return mpz_cmp(p_num, p_den) >= 0;
        };

        u64 c_lo = (q_sz == m) ? std::max(abs_min_c, min_q_pow[0]) : abs_min_c;
        if ((c_lo & 1ULL) == 0) c_lo++;
        if (!feasible_c(c_lo)) return;

        u64 k_lo = (c_lo - 1) / 2;
        u64 step = 1;
        while ((2 * (k_lo + step) + 1) < (1ULL << 60) && feasible_c(2 * (k_lo + step) + 1)) step *= 2;
        u64 k_hi = k_lo + step;
        if (2 * k_hi + 1 >= (1ULL << 60)) k_hi = ((1ULL << 60) - 1) / 2;
        while (k_lo < k_hi) {
            u64 k_mid = k_lo + (k_hi - k_lo + 1) / 2;
            if (feasible_c(2 * k_mid + 1)) k_lo = k_mid; else k_hi = k_mid - 1;
        }
        u64 c_max = 2 * k_lo + 1;

        std::vector<std::tuple<u64, u64, int>> cands;
        if (c_max >= (1ULL << 60) - 3ULL) { open_branches++; return; }
        if (q_sz == m) {
            for (int qi = 0; qi < q_sz; qi++) {
                u64 q = Q[qi].first;
                int min_e = Q[qi].second;
                u128 pw = 1;
                for (int e = 1; e <= 62; e++) {
                    pw *= q;
                    if (pw > c_max) break;
                    if (e >= min_e && (u64)pw >= abs_min_c) cands.push_back({(u64)pw, q, e});
                }
            }
            std::sort(cands.begin(), cands.end());
        } else if (q_sz == m - 1 && c_max > abs_min_c + 500 && c_max < (1ULL << 61)) {
            for (int qi = 0; qi < q_sz; qi++) {
                u64 q = Q[qi].first;
                int min_e = Q[qi].second;
                u128 pw = 1;
                for (int e = 1; e <= 62; e++) {
                    pw *= q;
                    if (pw > c_max) break;
                    if (e >= min_e && (u64)pw >= abs_min_c) cands.push_back({(u64)pw, q, e});
                }
            }
            std::vector<std::pair<u64, int>> smooth_primes;
            for (int i = 0; i < n_chosen; i++) {
                int lv = get_L(chosen_p[i]);
                if (lv < chosen_e[i]) smooth_primes.push_back({chosen_p[i], chosen_e[i] - lv});
            }
            for (int qi = 0; qi < q_sz; qi++) smooth_primes.push_back({Q[qi].first, 62});

            u64 M_max = c_max + 1;
            u64 M_min = abs_min_c + 1;
            auto gen_smooth = [&](auto& self, size_t idx, u128 cur_odd) -> void {
                if (idx == smooth_primes.size()) {
                    u128 m2 = cur_odd * 2;
                    while (m2 <= M_max) {
                        if (m2 >= M_min) {
                            u64 cand_c = (u64)m2 - 1;
                            auto pp = as_odd_prime_power(cand_c);
                            if (pp.first != 0) {
                                int ep_tmp;
                                if (!is_placed(pp.first, ep_tmp) && get_L(pp.first) == 0) {
                                    cands.push_back({cand_c, pp.first, pp.second});
                                }
                            }
                        }
                        m2 *= 2;
                    }
                    return;
                }
                u64 sp = smooth_primes[idx].first;
                int max_e = smooth_primes[idx].second;
                u128 pw = cur_odd;
                for (int e = 0; e <= max_e; e++) {
                    if (pw * 2 > M_max) break;
                    self(self, idx + 1, pw);
                    pw *= sp;
                }
            };
            gen_smooth(gen_smooth, 0, 1);
            std::sort(cands.begin(), cands.end());
            cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
        } else if (c_max < (u64)SPF_LIM) {
            auto it_start = std::lower_bound(odd_pp.begin(), odd_pp.end(), abs_min_c);
            for (size_t idx = it_start - odd_pp.begin(); idx < odd_pp.size() && odd_pp[idx] <= c_max; idx++) {
                u64 c = odd_pp[idx];
                u64 p = odd_pp_base[idx];
                int e = odd_pp_exp[idx];
                int ep_tmp;
                if (is_placed(p, ep_tmp)) continue;
                int lvp = get_L(p);
                if (lvp > 0) {
                    if (e < lvp) continue;
                } else {
                    if (q_sz + 1 > m) continue;
                }
                cands.push_back({c, p, e});
            }
        } else {
            // EXPONENT-PEELING RESOLUTION:
            // While c_max >= SPF_LIM and a0 <= 62, solve the exact fixed-exponent subproblem at a = a0
            // (adding seed_fac[a0] to L_val!), then advance a0 to the next valid exponent!
            while (c_max >= (u64)SPF_LIM && a0 <= 62) {
                for (auto& kv : seed_fac[a0]) add_L(kv.first, kv.second);
                dfs_fixed_a(j, floor_c, S2, a0, A, B);
                for (auto& kv : seed_fac[a0]) sub_L(kv.first, kv.second);

                a0++;
                while (a0 <= 62 && !valid_exponent_a(a0, m, q_sz)) a0++;
                mpz_ui_pow_ui(pow2a0, 2, a0);
                mpz_add_ui(tmp, pow2a0, 1);
                mpz_mul(lhs_base, A, tmp);
                mpz_mul_2exp(rhs_base, B, a0 + 1);

                if (!feasible_c(c_lo)) return;
                k_lo = (c_lo - 1) / 2; step = 1;
                while ((2 * (k_lo + step) + 1) < (1ULL << 60) && feasible_c(2 * (k_lo + step) + 1)) step *= 2;
                k_hi = k_lo + step;
                if (2 * k_hi + 1 >= (1ULL << 60)) k_hi = ((1ULL << 60) - 1) / 2;
                while (k_lo < k_hi) {
                    u64 k_mid = k_lo + (k_hi - k_lo + 1) / 2;
                    if (feasible_c(2 * k_mid + 1)) k_lo = k_mid; else k_hi = k_mid - 1;
                }
                c_max = 2 * k_lo + 1;
            }
            if (c_max < (u64)SPF_LIM) {
                auto it_start = std::lower_bound(odd_pp.begin(), odd_pp.end(), abs_min_c);
                for (size_t idx = it_start - odd_pp.begin(); idx < odd_pp.size() && odd_pp[idx] <= c_max; idx++) {
                    u64 c = odd_pp[idx], p = odd_pp_base[idx]; int e = odd_pp_exp[idx];
                    int ep_tmp; if (is_placed(p, ep_tmp)) continue;
                    int lvp = get_L(p);
                    if (lvp > 0) { if (e < lvp) continue; }
                    else if (q_sz + 1 > m) continue;
                    cands.push_back({c, p, e});
                }
            } else {
                #pragma omp critical
                {
                    std::cout << "  [STILL-OPEN m=" << m << " c_max=" << c_max << " a0=" << a0 << "]\n" << std::flush;
                }
                open_branches++;
                return;
            }
        }

        for (auto& [c, p, e] : cands) {
            int v2_c;
            factor_plus1_fast(c, v2_c, ofac, nofac);

            bool bad = false;
            int new_Q_added = 0;
            bool p_was_in_Q = (get_L(p) > 0);
            for (int k = 0; k < nofac; k++) {
                u64 qf = ofac[k].first;
                int vf = ofac[k].second;
                if (qf == p) { bad = true; break; }
                int ep;
                if (is_placed(qf, ep)) {
                    if (get_L(qf) + vf > ep) { bad = true; break; }
                } else {
                    if (get_L(qf) == 0) new_Q_added++;
                }
            }
            if (bad) continue;
            if (q_sz - (p_was_in_Q ? 1 : 0) + new_Q_added > m - 1) continue;

            mpz_mul_ui(nA, A, c + 1);
            mpz_mul_ui(nB, B, c);
            mpz_gcd(g, nA, nB);
            mpz_divexact(nA, nA, g);
            mpz_divexact(nB, nB, g);
            mpz_mul_ui(g, nB, 2);
            if (mpz_cmp(nA, g) >= 0) continue;

            chosen_c[n_chosen] = c;
            chosen_p[n_chosen] = p;
            chosen_e[n_chosen] = e;
            n_chosen++;
            for (int k = 0; k < nofac; k++) add_L(ofac[k].first, ofac[k].second);

            // Action B picked c as the MINIMUM of all remaining m components => floor_c := c!
            dfs(j + 1, c, S2 + v2_c, nA, nB);

            for (int k = 0; k < nofac; k++) sub_L(ofac[k].first, ofac[k].second);
            n_chosen--;
        }
    }
};

#include <omp.h>
#include <cstring>

int main(int argc, char** argv) {
    int min_r = 1;
    int max_r = 11;
    int min_a = 1;
    std::string out_json = "";
    for (int i = 1; i < argc; i++) {
        if (std::strcmp(argv[i], "--min-r") == 0 && i + 1 < argc) min_r = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--max-r") == 0 && i + 1 < argc) max_r = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--min-a") == 0 && i + 1 < argc) min_a = std::atoi(argv[++i]);
        else if (std::strcmp(argv[i], "--out") == 0 && i + 1 < argc) out_json = argv[++i];
    }

    init_tables();

    struct LevelSummary {
        int r, omega, sols;
        u64 open_b, nodes, actA, actB, tasks;
        double elapsed_s;
        std::vector<SolverHybrid::SolRec> found;
    };
    std::vector<LevelSummary> summaries;
    u64 grand_open = 0, grand_nodes = 0;

    for (int r = min_r; r <= max_r; r++) {
        auto t0 = std::chrono::steady_clock::now();
        SolverHybrid root(r);
        root.min_a_req = min_a;
        root.split_depth = (r >= 9 ? 4 : -1);
        mpz_t A, B;
        mpz_init_set_ui(A, 1); mpz_init_set_ui(B, 1);
        root.dfs(0, 2, 0, A, B);
        mpz_clears(A, B, NULL);

        u64 tot_nodes = root.nodes - root.saved_tasks.size();
        u64 tot_A = root.action_A_count, tot_B = root.action_B_count, tot_open = root.open_branches;
        int tot_sols = root.solutions;
        std::vector<SolverHybrid::SolRec> r_sols = root.sol_list;

        #pragma omp parallel reduction(+:tot_nodes,tot_A,tot_B,tot_open,tot_sols)
        {
            SolverHybrid worker(r);
            worker.min_a_req = min_a;
            mpz_t wA, wB;
            mpz_inits(wA, wB, NULL);
            #pragma omp for schedule(dynamic, 1)
            for (size_t ti = 0; ti < root.saved_tasks.size(); ti++) {
                const auto& st = root.saved_tasks[ti];
                worker.nodes = 0; worker.action_A_count = 0; worker.action_B_count = 0;
                worker.open_branches = 0; worker.solutions = 0; worker.sol_list.clear();
                worker.n_chosen = (int)st.cc.size();
                for (int i = 0; i < worker.n_chosen; i++) {
                    worker.chosen_c[i] = st.cc[i];
                    worker.chosen_p[i] = st.cp[i];
                    worker.chosen_e[i] = st.ce[i];
                }
                worker.n_L = (int)st.lv.size();
                for (int i = 0; i < worker.n_L; i++) {
                    worker.L_p[i] = st.lv[i].first;
                    worker.L_v[i] = st.lv[i].second;
                }
                mpz_set_str(wA, st.A_str.c_str(), 16);
                mpz_set_str(wB, st.B_str.c_str(), 16);
                worker.dfs(st.j, st.floor_c, st.S2, wA, wB);
                tot_nodes += worker.nodes;
                tot_A += worker.action_A_count;
                tot_B += worker.action_B_count;
                tot_open += worker.open_branches;
                tot_sols += worker.solutions;
                if (!worker.sol_list.empty()) {
                    #pragma omp critical
                    {
                        for (auto& sr : worker.sol_list) r_sols.push_back(sr);
                    }
                }
            }
            mpz_clears(wA, wB, NULL);
        }
        std::sort(r_sols.begin(), r_sols.end(), [](const auto& x, const auto& y) {
            if (x.a != y.a) return x.a < y.a;
            return x.odd_c < y.odd_c;
        });
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "r=" << r << " (omega=" << r + 1 << ") | sols=" << tot_sols
                  << " | open=" << tot_open << " | nodes=" << tot_nodes
                  << " (A=" << tot_A << ",B=" << tot_B << ") | time=" << dt << "s\n" << std::flush;
        summaries.push_back({r, r + 1, tot_sols, tot_open, tot_nodes, tot_A, tot_B, root.saved_tasks.size(), dt, r_sols});
        grand_open += tot_open;
        grand_nodes += tot_nodes;
    }

    if (!out_json.empty()) {
        std::ofstream f(out_json);
        f << "{\n";
        f << "  \"engine\": \"omega1052_fixed_r_solver (C++17 + GMP exact rational + zero floating point)\",\n";
        f << "  \"max_r\": " << max_r << ",\n";
        f << "  \"max_omega_certified\": " << (max_r + 1) << ",\n";
        f << "  \"implied_6th_upn_omega_lower_bound\": " << (grand_open == 0 ? (max_r + 2) : -1) << ",\n";
        f << "  \"total_open_branches\": " << grand_open << ",\n";
        f << "  \"total_nodes\": " << grand_nodes << ",\n";
        f << "  \"levels\": [\n";
        for (size_t i = 0; i < summaries.size(); i++) {
            const auto& L = summaries[i];
            f << "    {\"r\": " << L.r << ", \"omega\": " << L.omega
              << ", \"solutions\": " << L.sols << ", \"open_branches\": " << L.open_b
              << ", \"nodes\": " << L.nodes << ", \"action_A\": " << L.actA
              << ", \"action_B\": " << L.actB << ", \"parallel_tasks\": " << L.tasks
              << ", \"found_upns\": [";
            for (size_t k = 0; k < L.found.size(); k++) {
                if (k) f << ", ";
                f << "{\"v2\": " << L.found[k].a << ", \"odd_components\": [";
                for (size_t j = 0; j < L.found[k].odd_c.size(); j++) {
                    if (j) f << ", ";
                    f << L.found[k].odd_c[j];
                }
                f << "]}";
            }
            f << "]}" << (i + 1 < summaries.size() ? "," : "") << "\n";
        }
        f << "  ]\n}\n";
    }
    return (grand_open == 0) ? 0 : 2;
}
