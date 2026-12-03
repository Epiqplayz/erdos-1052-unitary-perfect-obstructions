#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
#include <chrono>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

u64 mulmod(u64 a, u64 b, u64 m) { return (u128)a * b % m; }
u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

u64 pollard_rho(u64 n) {
    if ((n & 1) == 0) return 2;
    for (u64 c = 1; ; ++c) {
        auto f = [&](u64 x) { return (mulmod(x, x, n) + c) % n; };
        u64 x = 2, y = 2, d = 1;
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = __gcd(diff, n);
        }
        if (d != n) return d;
    }
}

void factor_rec(u64 n, vector<u64>& pf, const vector<uint32_t>& spf, u64 spf_lim) {
    if (n == 1) return;
    if (n <= spf_lim) {
        while (n > 1) { pf.push_back(spf[n]); n /= spf[n]; }
        return;
    }
    if (is_prime_u64(n)) { pf.push_back(n); return; }
    u64 d = pollard_rho(n);
    factor_rec(d, pf, spf, spf_lim);
    factor_rec(n / d, pf, spf, spf_lim);
}

vector<pair<u64, uint8_t>> factor_u64(u64 n, const vector<uint32_t>& spf, u64 spf_lim) {
    vector<u64> pf;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL}) {
        while (n % p == 0) { pf.push_back(p); n /= p; }
    }
    if (n > 1) factor_rec(n, pf, spf, spf_lim);
    sort(pf.begin(), pf.end());
    vector<pair<u64, uint8_t>> res;
    for (u64 p : pf) {
        if (!res.empty() && res.back().first == p) res.back().second++;
        else res.push_back({p, 1});
    }
    return res;
}

// Pure integer floor_sqrt (no floating point!)
u64 isqrt_u64(u64 n) {
    u64 x = n, y = (x + 1) / 2;
    while (y < x) { x = y; y = (x + n / x) / 2; }
    return x;
}

struct PP64 {
    u64 p;
    uint8_t e;
    u64 val;
    bool active;
    vector<pair<u64, uint8_t>> fac_plus1;
};

int main(int argc, char** argv) {
    u64 B = (argc > 1) ? stoull(argv[1]) : 1000000000000ULL;
    string out_path = (argc > 2) ? argv[2] : "/tmp/surv_1e12.txt";
    auto t0 = chrono::steady_clock::now();

    u64 sieve_lim = isqrt_u64(B) + 2;
    vector<uint32_t> spf(sieve_lim + 1, 0);
    vector<uint32_t> small_primes;
    for (u64 i = 2; i <= sieve_lim; ++i) {
        if (spf[i] == 0) { spf[i] = (uint32_t)i; small_primes.push_back((uint32_t)i); }
        for (uint32_t p : small_primes) {
            if (p > spf[i] || i * p > sieve_lim) break;
            spf[i * p] = p;
        }
    }

    vector<PP64> pps;
    unordered_set<u64> seen_vals;
    auto add_pp = [&](u64 p, uint8_t e, u64 val) -> size_t {
        pps.push_back({p, e, val, true, factor_u64(val + 1, spf, sieve_lim)});
        seen_vals.insert(val);
        return pps.size() - 1;
    };

    vector<size_t> seed_and_upper;
    {
        u64 v = 2; uint8_t e = 1;
        while (v <= B) {
            seed_and_upper.push_back(add_pp(2, e, v));
            if (v > B / 2) break;
            v *= 2; e++;
        }
    }

    vector<pair<u64, pair<u64, uint8_t>>> higher_odd;
    for (uint32_t p : small_primes) {
        if (p == 2) continue;
        if ((u64)p > B / p) break;
        u64 v = (u64)p * p; uint8_t e = 2;
        while (v <= B) {
            higher_odd.push_back({v, {p, e}});
            if (v > B / p) break;
            v *= p; e++;
        }
    }
    sort(higher_odd.begin(), higher_odd.end());

    vector<u64> bounds;
    u64 cur = B;
    bounds.push_back(cur);
    while (cur > 2) {
        u64 nxt = (cur + 1) / 2;
        bounds.push_back(nxt);
        cur = nxt;
    }

    size_t hi_ptr = higher_odd.size();
    for (size_t j = 0; j + 1 < bounds.size(); ++j) {
        u64 hi = bounds[j], lo = bounds[j + 1];
        vector<u64> new_primes;
        for (size_t idx : seed_and_upper) {
            for (auto [q, c] : pps[idx].fac_plus1) {
                if (q > lo && q <= hi) new_primes.push_back(q);
            }
        }
        sort(new_primes.begin(), new_primes.end());
        new_primes.erase(unique(new_primes.begin(), new_primes.end()), new_primes.end());

        while (hi_ptr > 0 && higher_odd[hi_ptr - 1].first > lo) {
            hi_ptr--;
            auto [val, pe] = higher_odd[hi_ptr];
            if (!seen_vals.count(val)) seed_and_upper.push_back(add_pp(pe.first, pe.second, val));
        }
        for (u64 q : new_primes) {
            if (!seen_vals.count(q)) seed_and_upper.push_back(add_pp(q, 1, q));
        }
    }

    unordered_map<u64, vector<size_t>> by_p;
    for (size_t i = 0; i < pps.size(); ++i) by_p[pps[i].p].push_back(i);
    unordered_map<u64, uint32_t> max_supply;
    unordered_map<u64, uint8_t> max_active_exp;

    int iter = 0;
    while (true) {
        iter++;
        max_supply.clear(); max_active_exp.clear();
        for (auto& [p, idxs] : by_p) {
            uint8_t mae = 0;
            for (size_t idx : idxs) if (pps[idx].active && pps[idx].e > mae) mae = pps[idx].e;
            if (mae == 0) continue;
            max_active_exp[p] = mae;
            if (idxs.size() == 1) {
                for (auto [q, c] : pps[idxs[0]].fac_plus1) if (q <= B) max_supply[q] += c;
            } else {
                vector<pair<u64, uint8_t>> best;
                for (size_t idx : idxs) {
                    if (!pps[idx].active) continue;
                    for (auto [q, c] : pps[idx].fac_plus1) {
                        if (q > B) continue;
                        bool fnd = false;
                        for (auto& [bq, bc] : best) if (bq == q) { if (c > bc) bc = c; fnd = true; break; }
                        if (!fnd) best.push_back({q, c});
                    }
                }
                for (auto [q, c] : best) max_supply[q] += c;
            }
        }
        size_t removed = 0;
        for (auto& item : pps) {
            if (!item.active) continue;
            bool ok = true;
            if (item.p == 2) {
                uint32_t ms2 = max_supply.count(2) ? max_supply[2] : 0;
                if ((uint32_t)item.e + 1 > ms2) ok = false;
            } else {
                uint32_t msp = max_supply.count(item.p) ? max_supply[item.p] : 0;
                if (msp < item.e) ok = false;
            }
            if (ok) {
                uint8_t mae2 = max_active_exp.count(2) ? max_active_exp[2] : 0;
                for (auto [q, c] : item.fac_plus1) {
                    if (q == 2) {
                        if (mae2 == 0 || (uint32_t)mae2 + 1 < c) { ok = false; break; }
                    } else {
                        auto itq = max_active_exp.find(q);
                        if (q > B || itq == max_active_exp.end() || itq->second < c) { ok = false; break; }
                    }
                }
            }
            if (!ok) { item.active = false; removed++; }
        }
        if (removed == 0) break;
    }

    vector<PP64> surv;
    for (auto& item : pps) if (item.active) surv.push_back(item);
    sort(surv.begin(), surv.end(), [](const PP64& a, const PP64& b) {
        return tie(a.p, a.e) < tie(b.p, b.e);
    });

    ofstream out(out_path);
    for (auto& item : surv) {
        out << item.p << " " << (int)item.e << " " << item.val << " ";
        for (size_t i = 0; i < item.fac_plus1.size(); ++i) {
            if (i) out << ",";
            out << item.fac_plus1[i].first << ":" << (int)item.fac_plus1[i].second;
        }
        out << "\n";
    }
    auto t1 = chrono::steady_clock::now();
    cout << "B=" << B << " candidates=" << pps.size() << " iter=" << iter
         << " survivors=" << surv.size()
         << " total_ms=" << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << "\n";
    return 0;
}
