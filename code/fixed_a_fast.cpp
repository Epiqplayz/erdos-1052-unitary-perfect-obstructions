// High-speed exact, zero-float unbounded fixed-a solver for Erdos Problem #1052 (sigma*(n) = 2n)
// Covers all n = 2^a * prod p_i^{e_i} over all of N for a fixed a >= 1 (assuming 3 | n,
// unconditionally forced for all a <= 4071 via the 3 \nmid n bound a >= 4072).
//
// Compile: g++ -O3 -Wall -Wextra -std=c++17 fixed_a_fast.cpp -lgmpxx -lgmp -pthread -o /tmp/fixed_a_fast
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

static const uint64_t SPF_LIMIT = 40000000ULL;
static const uint64_t DEFER_CAP = 20000000ULL;
static const uint64_t PRIME_OPT_LIM = 2000ULL;
static const int64_t LOG_SCALE = 1000000000000LL; // 10^12

static vector<uint32_t> spf;
static vector<uint32_t> primes_list;
struct OddPP { uint64_t c; uint32_t p; int e; };
static vector<OddPP> odd_pps;

struct OddFac { uint64_t q; int v; };
struct PrimeOpt {
    uint64_t c;
    int dv2;
    int dv3;
    int64_t w_ub;
    int nf;
    OddFac facs[8];
};
static vector<pair<uint32_t, vector<PrimeOpt>>> prime_opts;

static mpz_class Z_LOG_SCALE;
static vector<int64_t> w_ub_tbl;
static mpq_class LN2_LB;

static int64_t exact_log1p_inv_ub_slow(uint64_t c) {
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

static inline int64_t exact_log1p_inv_ub(uint64_t c) {
    if (c >= 1000000000000ULL) return 1;
    if (c < w_ub_tbl.size()) return w_ub_tbl[c];
    if (c >= 1000000ULL) return (LOG_SCALE + (int64_t)c - 1) / (int64_t)c;
    __int128 c2 = (__int128)c * c;
    __int128 num = (__int128)LOG_SCALE * (2 * (__int128)c - 1);
    __int128 den = 2 * c2;
    return (int64_t)((num + den - 1) / den) + 1;
}

static mpq_class LN3_2_LB;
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
    mpq_class y = ratio - 1; // 0 <= y <= 1/2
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
    __int128 p_lo = Ylo;
    __int128 p_hi = Yhi;
    __int128 sum = Ylo;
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

static inline uint64_t mul_mod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static uint64_t pow_mod64(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (d) {
        if (d & 1) r = mul_mod64(r, a, m);
        a = mul_mod64(a, a, m);
        d >>= 1;
    }
    return r;
}
static bool is_prime64(uint64_t n) {
    if (n <= SPF_LIMIT) return n >= 2 && spf[n] == n;
    if (n % 2 == 0 || n % 3 == 0 || n % 5 == 0) return false;
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static uint64_t pollard_rho64(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    for (uint64_t c = 1; ; ++c) {
        uint64_t x = 2, y = 2, d = 1;
        auto f = [&](uint64_t v) { return (mul_mod64(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            uint64_t diff = x > y ? x - y : y - x;
            d = std::gcd(diff, n);
        }
        if (d != n) return d;
    }
}

static void factor64(uint64_t n, map<uint64_t, int>& out) {
    if (n <= 1) return;
    if (n <= SPF_LIMIT) {
        while (n > 1) {
            uint32_t p = spf[n];
            int cnt = 0;
            while (n % p == 0) { n /= p; cnt++; }
            out[p] += cnt;
        }
        return;
    }
    if (is_prime64(n)) { out[n] += 1; return; }
    uint64_t d = pollard_rho64(n);
    factor64(d, out);
    factor64(n / d, out);
}

static void factor64_fast(uint64_t n, vector<pair<uint64_t, int>>& out) {
    out.clear();
    if (n <= 1) return;
    if (n <= SPF_LIMIT) {
        while (n > 1) {
            uint32_t p = spf[n];
            int cnt = 0;
            while (n % p == 0) { n /= p; cnt++; }
            out.push_back({p, cnt});
        }
        return;
    }
    map<uint64_t, int> m;
    factor64(n, m);
    for (auto& kv : m) out.push_back(kv);
}

static mpz_class pollard_rho_mpz(const mpz_class& n) {
    if (n % 2 == 0) return 2;
    for (unsigned long c = 1; ; ++c) {
        mpz_class x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (x * x + c) % n;
            y = (y * y + c) % n;
            y = (y * y + c) % n;
            mpz_class diff = x > y ? x - y : y - x;
            mpz_gcd(d.get_mpz_t(), diff.get_mpz_t(), n.get_mpz_t());
        }
        if (d != n) return d;
    }
}

static void factor_mpz(const mpz_class& n_in, map<mpz_class, int>& out) {
    if (n_in <= 1) return;
    if (n_in.fits_ulong_p()) {
        map<uint64_t, int> f64;
        factor64(n_in.get_ui(), f64);
        for (auto& kv : f64) out[mpz_class((unsigned long)kv.first)] += kv.second;
        return;
    }
    mpz_class n = n_in;
    for (uint32_t p : primes_list) {
        if (p > 10000) break;
        if (n % p == 0) {
            int c = 0;
            while (n % p == 0) { n /= p; c++; }
            out[mpz_class(p)] += c;
        }
    }
    while (n % 2 == 0) { n /= 2; out[2] += 1; }
    if (n <= 1) return;
    if (mpz_probab_prime_p(n.get_mpz_t(), 40) > 0) { out[n] += 1; return; }
    mpz_class d = pollard_rho_mpz(n);
    factor_mpz(d, out);
    factor_mpz(n / d, out);
}

static void gen_divisors_mpz(const vector<pair<mpz_class, int>>& pf, size_t idx, mpz_class cur, vector<mpz_class>& out) {
    if (idx == pf.size()) { out.push_back(cur); return; }
    mpz_class pw = 1;
    for (int e = 0; e <= pf[idx].second; ++e) {
        gen_divisors_mpz(pf, idx + 1, cur * pw, out);
        pw *= pf[idx].first;
    }
}

static void init_tables() {
    Z_LOG_SCALE = mpz_class("1000000000000");
    w_ub_tbl.assign(1001, 0);
    for (uint64_t c = 1; c <= 1000; ++c) w_ub_tbl[c] = exact_log1p_inv_ub_slow(c);
    spf.assign(SPF_LIMIT + 1, 0);
    for (uint64_t i = 2; i <= SPF_LIMIT; ++i) {
        if (spf[i] == 0) {
            spf[i] = (uint32_t)i;
            if (i >= 3) primes_list.push_back((uint32_t)i);
            for (uint64_t j = i * i; j <= SPF_LIMIT; j += i) {
                if (spf[j] == 0) spf[j] = (uint32_t)i;
            }
        }
    }
    LN2_LB = 0; LN3_2_LB = 0;
    { mpq_class xp(1,2); for(int k=1;k<=40;++k){ if(k&1) LN3_2_LB+=xp/k; else LN3_2_LB-=xp/k; xp*=mpq_class(1,2);} }
    for (int k = 1; k <= 50; ++k) {
        if (k & 1) LN2_LB += mpq_class(1, k);
        else LN2_LB -= mpq_class(1, k);
    }
    vector<pair<uint64_t, int>> tmpf;
    for (uint32_t p : primes_list) {
        if (p > PRIME_OPT_LIM) break;
        if (p < 5) continue;
        vector<PrimeOpt> opts;
        __uint128_t pw = p;
        for (int e = 1; pw <= 1000000ULL; ++e, pw *= p) {
            uint64_t c = (uint64_t)pw;
            uint64_t t = c + 1;
            int dv2 = __builtin_ctzll(t); t >>= dv2;
            int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
            factor64_fast(t, tmpf);
            if (tmpf.size() <= 8) {
                PrimeOpt po;
                po.c = c; po.dv2 = dv2; po.dv3 = dv3;
                po.w_ub = exact_log1p_inv_ub(c);
                po.nf = (int)tmpf.size();
                for (int fi = 0; fi < po.nf; ++fi) po.facs[fi] = {tmpf[fi].first, tmpf[fi].second};
                opts.push_back(po);
            }
        }
        if (!opts.empty()) prime_opts.push_back({p, std::move(opts)});
    }
    for (uint32_t p : primes_list) {
        if (p < 5) continue;
        __uint128_t pw = p;
        for (int e = 1; pw <= SPF_LIMIT; ++e, pw *= p) {
            odd_pps.push_back({(uint64_t)pw, p, e});
        }
    }
    sort(odd_pps.begin(), odd_pps.end(), [](const OddPP& a, const OddPP& b){ return a.c < b.c; });
}

struct DeferredPrime {
    uint64_t p;
    int me;
    uint64_t cap;
};

// Compact flat state with Bloom masks (zero heap std::map/std::set overhead per node!)
struct FlatState {
    uint64_t used_p[48];
    int n_used = 0;
    uint64_t used_bloom = 0;

    uint64_t sup_p[48];
    int sup_v[48];
    int n_sup = 0;
    uint64_t sup_bloom = 0;

    uint64_t req_p[48];
    int req_v[48];
    int n_req = 0;
    uint64_t req_bloom = 0;

    DeferredPrime def[24];
    int n_def = 0;
    uint64_t def_bloom = 0;

    pair<uint64_t, int> chosen[48];
    int n_chosen = 0;

    static inline uint64_t bit(uint64_t q) { return 1ULL << ((q >> 1) & 63); }

    bool has_used(uint64_t q) const {
        if ((used_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_used; ++i) if (used_p[i] == q) return true;
        return false;
    }
    void add_used(uint64_t q) {
        if (!has_used(q)) { used_p[n_used++] = q; used_bloom |= bit(q); }
    }
    bool has_def(uint64_t q) const {
        if ((def_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_def; ++i) if (def[i].p == q) return true;
        return false;
    }
    void add_def(uint64_t q, int me, uint64_t cap) {
        def[n_def++] = {q, me, cap};
        def_bloom |= bit(q);
    }
    int get_sup(uint64_t q) const {
        if ((sup_bloom & bit(q)) == 0) return 0;
        for (int i = 0; i < n_sup; ++i) if (sup_p[i] == q) return sup_v[i];
        return 0;
    }
    void set_sup(uint64_t q, int v) {
        if (sup_bloom & bit(q)) {
            for (int i = 0; i < n_sup; ++i) if (sup_p[i] == q) { sup_v[i] = v; return; }
        }
        sup_p[n_sup] = q; sup_v[n_sup] = v; n_sup++; sup_bloom |= bit(q);
    }
    void add_sup(uint64_t q, int dv) { set_sup(q, get_sup(q) + dv); }

    bool has_req(uint64_t q) const {
        if ((req_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_req; ++i) if (req_p[i] == q && req_v[i] > 0) return true;
        return false;
    }
    int get_req(uint64_t q) const {
        if ((req_bloom & bit(q)) == 0) return 0;
        for (int i = 0; i < n_req; ++i) if (req_p[i] == q) return req_v[i];
        return 0;
    }
    void add_req(uint64_t q, int dv) {
        if (req_bloom & bit(q)) {
            for (int i = 0; i < n_req; ++i) if (req_p[i] == q) { req_v[i] += dv; return; }
        }
        req_p[n_req] = q; req_v[n_req] = dv; n_req++; req_bloom |= bit(q);
    }
    void erase_req(uint64_t q) {
        for (int i = 0; i < n_req; ++i) if (req_p[i] == q) {
            req_p[i] = req_p[n_req - 1]; req_v[i] = req_v[n_req - 1]; n_req--;
            req_bloom = 0; for (int j = 0; j < n_req; ++j) req_bloom |= bit(req_p[j]);
            return;
        }
    }
};

static bool is_prime_power64(uint64_t n, uint64_t& p_out, int& e_out) {
    if (n <= 1) return false;
    if (n <= SPF_LIMIT) {
        uint32_t p = spf[n];
        int e = 0;
        while (n % p == 0) { n /= p; e++; }
        if (n != 1) return false;
        p_out = p; e_out = e; return true;
    }
    if ((n & 1ULL) == 0) return false;
    if (n % 3 == 0) {
        int e = 0; while (n % 3 == 0) { n /= 3; e++; }
        if (n == 1) { p_out = 3; e_out = e; return true; }
        return false;
    }
    if (is_prime64(n)) { p_out = n; e_out = 1; return true; }
    for (int k = 2; k <= 60; ++k) {
        double r_d = (k == 2) ? sqrt((double)n) : (k == 3 ? cbrt((double)n) : pow((double)n, 1.0 / k));
        if (r_d < 2.5) break;
        uint64_t r0 = (uint64_t)max(2.0, floor(r_d) - 2);
        uint64_t r1 = (uint64_t)ceil(r_d) + 2;
        for (uint64_t r = r0; r <= r1; ++r) {
            if (r < 3 || (r & 1ULL) == 0) continue;
            __uint128_t pw = 1; bool ok = true;
            for (int i = 0; i < k; ++i) {
                if (pw > (__uint128_t)n / r) { ok = false; break; }
                pw *= r;
            }
            if (ok && (uint64_t)pw == n) {
                if (is_prime64(r)) { p_out = r; e_out = k; return true; }
                return false;
            }
        }
    }
    return false;
}

static mpz_class real_def_min_c(uint64_t p, int me, uint64_t cap, const mpz_class& min_c, int v3_rem) {
    mpz_class cap1(cap + 1); mpz_class floor_c = (cap1 > min_c ? cap1 : min_c);
    mpz_class pw = 1; int e = 0;
    for (; e < me; ++e) pw *= (unsigned long)p;
    while (pw < floor_c) { pw *= (unsigned long)p; e++; }
    while (v3_rem >= 0) {
        mpz_class t = pw + 1; int dv3 = 0;
        while (t % 3 == 0) { t /= 3; dv3++; }
        if (dv3 <= v3_rem) break;
        pw *= (unsigned long)p; e++;
        if (e > 80) break;
    }
    return pw;
}

static mpz_class real_def_min_c_smooth(uint64_t p, int me, uint64_t cap, const mpz_class& min_c, int v3_rem,
                                       const FlatState& st, int max_exp_lim = 60, const mpz_class& max_pw_lim = mpz_class("10000000000000000")) {
    mpz_class cap1(cap + 1); mpz_class floor_c = (cap1 > min_c ? cap1 : min_c);
    mpz_class pw = 1; int e = 0;
    for (; e < me; ++e) pw *= (unsigned long)p;
    while (pw < floor_c) { pw *= (unsigned long)p; e++; }
    while (e <= max_exp_lim && pw <= max_pw_lim) {
        mpz_class t = pw + 1;
        if (t % 2 == 0) {
            t /= 2;
            if (t % 2 != 0) {
                int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                if (v3_rem < 0 || dv3 <= v3_rem) {
                    for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] > 0) {
                        int cnt = 0;
                        while (cnt < st.sup_v[i] && t % (unsigned long)st.sup_p[i] == 0) {
                            t /= (unsigned long)st.sup_p[i]; cnt++;
                        }
                    }
                    for (int i = 0; i < st.n_def; ++i) {
                        while (t % (unsigned long)st.def[i].p == 0) t /= (unsigned long)st.def[i].p;
                    }
                    if (t == 1) return pw;
                }
            }
        }
        pw *= (unsigned long)p; e++;
    }
    return pw;
}

static bool is_prime_power_allowed(uint64_t R, const FlatState& st, const vector<pair<uint64_t,int>>& active_req) {
    if (R == 1) return true;
    uint64_t p_out = 0; int e_out = 0;
    if (!is_prime_power64(R, p_out, e_out)) return false;
    if (st.has_used(p_out)) return false;
    if (!active_req.empty()) {
        for (auto& kv : active_req) if (kv.first == p_out) return true;
        return false;
    }
    return true;
}

static mpz_class real_def_min_c_v2a1(uint64_t p, int me, uint64_t cap, const mpz_class& min_c, int v3_rem,
                                      const FlatState& st, const vector<pair<uint64_t,int>>& active_req) {
    mpz_class cap1(cap + 1); mpz_class floor_c = (cap1 > min_c ? cap1 : min_c);
    mpz_class pw = 1; int e = 0;
    for (; e < me; ++e) pw *= (unsigned long)p;
    while (pw < floor_c) { pw *= (unsigned long)p; e++; }
    mpz_class lim12("1000000000000");
    while (e <= 80 && pw <= lim12) {
        mpz_class t = pw + 1;
        if (t % 2 == 0) {
            t /= 2;
            if (t % 2 != 0) {
                int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                if (v3_rem < 0 || dv3 <= v3_rem) {
                    for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] > 0) {
                        int cnt = 0;
                        while (cnt < st.sup_v[i] && t % (unsigned long)st.sup_p[i] == 0) {
                            t /= (unsigned long)st.sup_p[i]; cnt++;
                        }
                    }
                    for (int i = 0; i < st.n_def; ++i) {
                        while (t % (unsigned long)st.def[i].p == 0) t /= (unsigned long)st.def[i].p;
                    }
                    if (t == 1) return pw;
                    if (t.fits_ulong_p() && is_prime_power_allowed(t.get_ui(), st, active_req)) return pw;
                }
            }
        }
        pw *= (unsigned long)p; e++;
    }
    return pw;
}

static mpz_class real_def_min_c_checked(uint64_t p, int me, uint64_t cap, const mpz_class& min_c, int v3_rem,
                                        int v2_active, const FlatState& st, bool allow_fac = false) {
    mpz_class cap1(cap + 1); mpz_class floor_c = (cap1 > min_c ? cap1 : min_c);
    mpz_class pw = 1; int e = 0;
    for (; e < me; ++e) pw *= (unsigned long)p;
    while (pw < floor_c) { pw *= (unsigned long)p; e++; }
    int max_dv2 = v2_active + 1;
    mpz_class lim18("1000000000000000000");
    vector<pair<uint64_t, int>> tmpf;
    while (e <= 80 && pw <= lim18) {
        uint64_t c = pw.get_ui();
        uint64_t t0 = c + 1;
        int dv2 = __builtin_ctzll(t0);
        if (dv2 <= max_dv2) {
            t0 >>= dv2;
            int dv3 = 0; while (t0 % 3 == 0) { t0 /= 3; dv3++; }
            if (v3_rem < 0 || dv3 <= v3_rem) {
                bool ok = true;
                for (int i = 0; i < st.n_used; ++i) {
                    uint64_t q = st.used_p[i];
                    if (q <= 3 || st.has_def(q)) continue;
                    int maxq = st.get_sup(q);
                    int cnt = 0;
                    while (t0 % q == 0) { t0 /= q; cnt++; if (cnt > maxq) { ok = false; break; } }
                    if (!ok) break;
                }
                if (ok && allow_fac && v2_active <= 12 && t0 > 1) {
                    factor64_fast(t0, tmpf);
                    int new_cnt = 0;
                    for (auto& kv : tmpf) if (!st.has_used(kv.first)) new_cnt++;
                    if ((dv2 - 1) + new_cnt > v2_active) ok = false;
                }
                if (ok) break;
            }
        }
        pw *= (unsigned long)p; e++;
    }
    return pw;
}

static void gen_smooth_S(uint64_t limit, int v3_rem, const FlatState& st, vector<uint64_t>& out) {
    out.clear();
    out.push_back(1);
    if (v3_rem != 0) {
        int mv3 = (v3_rem > 0 ? v3_rem : 40);
        size_t sz = out.size();
        for (size_t i = 0; i < sz; ++i) {
            __uint128_t x = out[i];
            for (int k = 1; k <= mv3; ++k) {
                x *= 3; if (x > limit) break;
                out.push_back((uint64_t)x);
            }
        }
    }
    for (int j = 0; j < st.n_sup; ++j) if (st.sup_v[j] > 0) {
        size_t sz = out.size();
        for (size_t i = 0; i < sz; ++i) {
            __uint128_t x = out[i];
            for (int k = 1; k <= st.sup_v[j]; ++k) {
                x *= st.sup_p[j]; if (x > limit) break;
                out.push_back((uint64_t)x);
            }
        }
    }
    for (int j = 0; j < st.n_def; ++j) {
        size_t sz = out.size();
        for (size_t i = 0; i < sz; ++i) {
            __uint128_t x = out[i];
            while (true) {
                x *= st.def[j].p; if (x > limit) break;
                out.push_back((uint64_t)x);
            }
        }
    }
    sort(out.begin(), out.end());
}

struct Solver {
    int a;
    mpq_class target;
    uint64_t nodes = 0;
    uint64_t leaf_def_unres = 0;
    uint64_t hit_limit = 0;
    uint64_t max_nodes;
    vector<string> solutions;
    vector<string> unres_samples;

    // 2D-DP upper bound WITH full sup/used_p/v3/new_p compatibility filtering!
    int64_t sound_log_ub_inc(int v2_rem, const pair<uint64_t,int>* active_req, int n_act, const FlatState& st, int v3_rem, uint64_t min_p, int64_t need_w, bool check_need) {
        if (v2_rem < 0 || n_act > v2_rem) return -1;
        if (v2_rem == 0) return n_act == 0 ? 0 : -1;
        if (v2_rem > 40) return LOG_SCALE * 10;
        if (n_act == 0 && min_p > 1000000ULL) {
            return (int64_t)v2_rem * exact_log1p_inv_ub(max<uint64_t>(PRIME_OPT_LIM + 1, min_p));
        }
        bool use_v3 = (v3_rem >= 0 && v3_rem <= 3);
        int V3 = use_v3 ? v3_rem : 0;
        int64_t dp[42][4];
        int64_t ndp[42][4];
        for (int i = 0; i <= v2_rem; ++i)
            for (int j = 0; j <= V3; ++j) dp[i][j] = -1;
        dp[0][0] = 0;
        int v2_max_cur = 0;

        static vector<pair<uint64_t, int>> tmpf;
        for (int ai = 0; ai < n_act; ++ai) {
            uint64_t r = active_req[ai].first;
            int me = active_req[ai].second;
            struct ReqOpt { uint64_t c; int dv2; int dv3; int64_t w_ub; };
            ReqOpt opts_arr[16];
            int n_opts = 0;
            bool seen[42][4] = {};
            __uint128_t pw = 1;
            for (int e = 0; e < me; ++e) {
                if (pw > (__uint128_t)1000000000000000000ULL / r) { pw = 0; break; }
                pw *= r;
            }
            for (int e = me; pw > 0 && e <= me + 40; ++e) {
                uint64_t c = (uint64_t)pw;
                if (c < min_p) {
                    if (pw > (__uint128_t)1000000000000000000ULL / r) break;
                    pw *= r; continue;
                }
                uint64_t t = c + 1;
                int dv2 = __builtin_ctzll(t); t >>= dv2;
                int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                int kv3 = use_v3 ? dv3 : 0;
                if (dv2 <= v2_rem && (!use_v3 || dv3 <= V3)) {
                    bool compat = true;
                    if (t > 1) {
                        for (int i = 0; i < st.n_used; ++i) {
                            uint64_t q = st.used_p[i];
                            if (q <= 3 || st.has_def(q)) continue;
                            if (t % q == 0) {
                                int cnt = 0;
                                while (t % q == 0) { t /= q; cnt++; }
                                if (cnt > st.get_sup(q)) { compat = false; break; }
                            }
                        }
                        if (compat && t > 1 && v2_rem <= 15) {
                            factor64_fast(t, tmpf);
                            int new_cnt = 0;
                            for (auto& fv : tmpf) {
                                uint64_t q = fv.first;
                                if (!st.has_used(q) && !st.has_req(q)) new_cnt++;
                            }
                            if (dv2 + new_cnt > v2_rem) compat = false;
                        }
                    }
                    if (compat && !seen[dv2][kv3] && n_opts < 16) {
                        seen[dv2][kv3] = true;
                        opts_arr[n_opts++] = {c, dv2, kv3, exact_log1p_inv_ub(c)};
                        if (dv2 == 1 && (!use_v3 || dv3 == 0)) break;
                    }
                }
                if (pw > (__uint128_t)1000000000000000000ULL / r) break;
                pw *= r;
            }
            if (n_opts == 0) return -1;
            int next_v2_max = 0;
            for (int i = 0; i <= v2_rem; ++i)
                for (int j = 0; j <= V3; ++j) ndp[i][j] = -1;
            for (int v2 = 0; v2 <= v2_max_cur; ++v2) {
                for (int v3 = 0; v3 <= V3; ++v3) {
                    if (dp[v2][v3] < 0) continue;
                    for (int oi = 0; oi < n_opts; ++oi) {
                        int nv2 = v2 + opts_arr[oi].dv2;
                        int nv3 = v3 + opts_arr[oi].dv3;
                        if (nv2 <= v2_rem && nv3 <= V3) {
                            ndp[nv2][nv3] = max(ndp[nv2][nv3], dp[v2][v3] + opts_arr[oi].w_ub);
                            if (nv2 > next_v2_max) next_v2_max = nv2;
                        }
                    }
                }
            }
            v2_max_cur = next_v2_max;
            for (int i = 0; i <= v2_max_cur; ++i)
                for (int j = 0; j <= V3; ++j) dp[i][j] = ndp[i][j];
        }

        auto eval_ub = [&](uint64_t next_p) -> int64_t {
            uint64_t tp = max<uint64_t>(next_p, min_p);
            int64_t tw = exact_log1p_inv_ub(tp);
            int64_t best = -1;
            for (int v2 = 0; v2 <= v2_max_cur; ++v2) {
                int64_t tail = (int64_t)(v2_rem - v2) * tw;
                for (int v3 = 0; v3 <= V3; ++v3) {
                    if (dp[v2][v3] >= 0) best = max(best, dp[v2][v3] + tail);
                }
            }
            return best;
        };

        if (min_p <= 1000000ULL) {
            uint64_t cuts[3] = {150ULL, 600ULL, PRIME_OPT_LIM};
            int ci = 0;
            for (auto& po : prime_opts) {
                uint64_t p = po.first;
                while (ci < 2 && p > cuts[ci]) {
                    if (check_need && eval_ub(p) < need_w) return -1;
                    ci++;
                }
                if (po.second.back().c < min_p) continue;
                if (st.has_used(p) || st.has_req(p)) continue;
                struct BO { int dv2, dv3; int64_t w_ub; };
                BO best_opts[8];
                int nb = 0;
                bool seen_po[42][4] = {};
                for (auto& opt : po.second) {
                    if (opt.c < min_p) continue;
                    int kv3 = use_v3 ? opt.dv3 : 0;
                    if (opt.dv2 > v2_rem || (use_v3 && opt.dv3 > V3)) continue;
                    if (seen_po[opt.dv2][kv3]) continue;
                    bool compat = true;
                    int new_cnt = 0;
                    for (int fi = 0; fi < opt.nf; ++fi) {
                        uint64_t q = opt.facs[fi].q;
                        int vq = opt.facs[fi].v;
                        if (st.has_def(q)) continue;
                        if (st.has_used(q)) {
                            if (vq > st.get_sup(q)) { compat = false; break; }
                        } else if (!st.has_req(q)) {
                            new_cnt++;
                        }
                    }
                    if (!compat || opt.dv2 + new_cnt > v2_rem) continue;
                    seen_po[opt.dv2][kv3] = true;
                    best_opts[nb++] = {opt.dv2, kv3, opt.w_ub};
                    if (opt.dv2 == 1 && kv3 == 0) break;
                    if (nb >= 8) break;
                }
                if (nb == 0) continue;
                int add_max = 0;
                for (int bi = 0; bi < nb; ++bi) if (best_opts[bi].dv2 > add_max) add_max = best_opts[bi].dv2;
                int new_v2_max = min(v2_rem, v2_max_cur + add_max);
                for (int v2 = v2_max_cur; v2 >= 0; --v2) {
                    for (int v3 = V3; v3 >= 0; --v3) {
                        int64_t cur = dp[v2][v3];
                        if (cur < 0) continue;
                        for (int bi = 0; bi < nb; ++bi) {
                            int nv2 = v2 + best_opts[bi].dv2;
                            int nv3 = v3 + best_opts[bi].dv3;
                            if (nv2 <= v2_rem && nv3 <= V3) {
                                int64_t cand = cur + best_opts[bi].w_ub;
                                if (cand > dp[nv2][nv3]) dp[nv2][nv3] = cand;
                            }
                        }
                    }
                }
                v2_max_cur = new_v2_max;
            }
        }
        return eval_ub(PRIME_OPT_LIM + 1);
    }

    int64_t sound_log_ub(int v2_rem, const vector<pair<uint64_t,int>>& active_req, const FlatState& st, int v3_rem, uint64_t min_p) {
        return sound_log_ub_inc(v2_rem, active_req.data(), (int)active_req.size(), st, v3_rem, min_p, 0, false);
    }
    bool sound_log_ub_ge(int64_t need_w, int v2_rem, const vector<pair<uint64_t,int>>& active_req, const FlatState& st, int v3_rem, uint64_t min_p) {
        return sound_log_ub_inc(v2_rem, active_req.data(), (int)active_req.size(), st, v3_rem, min_p, need_w, true) >= need_w;
    }

    mpq_class compute_tight_def_ub(const FlatState& st, const mpz_class& eff_min_z, int v3_rem,
                                   int v2_active, const mpq_class& cur_prod) {
        if (st.n_def == 0) return mpq_class(1);
        vector<mpz_class> mcs(st.n_def);
        mpq_class ub(1);
        for (int i = 0; i < st.n_def; ++i) {
            mcs[i] = real_def_min_c_checked(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, v2_active, st, true);
            ub *= mpq_class(mcs[i] + 1, mcs[i]);
        }
        if (v2_active >= 1 && v2_active <= 6 && cur_prod < target) {
            mpz_class lim18("1000000000000000000");
            vector<pair<uint64_t, int>> tmpf;
            for (int pass = 0; pass < 3; ++pass) {
                bool changed = false;
                for (int i = 0; i < st.n_def; ++i) {
                    mpq_class f_i(mcs[i] + 1, mcs[i]);
                    mpq_class other_ub = ub / f_i;
                    mpz_class pw = mcs[i];
                    while (pw <= lim18) {
                        uint64_t c = pw.get_ui();
                        uint64_t t = c + 1;
                        int dv2 = __builtin_ctzll(t); t >>= dv2;
                        int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                        bool ok = (dv2 <= v2_active + 1) && (v3_rem < 0 || dv3 <= v3_rem);
                        vector<uint64_t> new_ps;
                        if (ok && t > 1) {
                            factor64_fast(t, tmpf);
                            for (auto& kv : tmpf) {
                                uint64_t q = kv.first; int vq = kv.second;
                                if (st.has_def(q)) continue;
                                if (st.has_used(q)) {
                                    if (vq > st.get_sup(q)) { ok = false; break; }
                                } else new_ps.push_back(q);
                            }
                        }
                        if (ok) {
                            int rem_act = v2_active - (dv2 - 1);
                            if ((int)new_ps.size() > rem_act) ok = false;
                            else if (!new_ps.empty() && ((int)new_ps.size() == rem_act || v2_active <= 4)) {
                                mpq_class pin_prod = cur_prod * other_ub * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                                int free_slots = rem_act - (int)new_ps.size();
                                int nv3_after = (v3_rem < 0 ? -1 : v3_rem - dv3);
                                for (uint64_t q : new_ps) {
                                    mpz_class mq;
                                    if (free_slots == 0) {
                                        mq = real_def_min_c_smooth(q, 1, 0, eff_min_z, nv3_after, st, 60, mpz_class("10000000000000000"));
                                    } else {
                                        mq = real_def_min_c_checked(q, 1, 0, eff_min_z, nv3_after, free_slots, st, true);
                                    }
                                    pin_prod *= mpq_class(mq + 1, mq);
                                }
                                if (free_slots > 0 && eff_min_z > 1) {
                                    mpq_class slot_ub(eff_min_z + 1, eff_min_z);
                                    for (int fs = 0; fs < free_slots; ++fs) pin_prod *= slot_ub;
                                }
                                if (pin_prod < target) ok = false;
                            }
                        }
                        if (ok) break;
                        pw *= (unsigned long)st.def[i].p;
                    }
                    if (pw != mcs[i]) {
                        mcs[i] = pw;
                        ub = other_ub * mpq_class(pw + 1, pw);
                        changed = true;
                    }
                }
                if (!changed) break;
            }
        }
        if (v2_active >= 1 && v2_active <= 4 && st.n_def >= 2 && cur_prod * ub >= target) {
            // Check joint new_ps & dv2-1 across deferred primes up to c <= 10^15
            struct DOpt { mpz_class c; int dv2e; uint64_t np[4]; int nnp; };
            vector<vector<DOpt>> all_opts(st.n_def);
            mpz_class lim15("1000000000000000");
            vector<pair<uint64_t,int>> tmpf2;
            for (int i = 0; i < st.n_def; ++i) {
                mpz_class pw = mcs[i];
                while (pw <= lim15) {
                    uint64_t c = pw.get_ui();
                    uint64_t t = c + 1;
                    int dv2 = __builtin_ctzll(t); t >>= dv2;
                    int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                    if (dv2 - 1 <= v2_active && (v3_rem < 0 || dv3 <= v3_rem)) {
                        bool ok = true;
                        DOpt dopt{pw, dv2 - 1, {}, 0};
                        if (t > 1) {
                            factor64_fast(t, tmpf2);
                            for (auto& kv : tmpf2) {
                                uint64_t q = kv.first; int vq = kv.second;
                                if (st.has_def(q)) continue;
                                if (st.has_used(q)) {
                                    if (vq > st.get_sup(q)) { ok = false; break; }
                                } else {
                                    if (dopt.nnp < 4) dopt.np[dopt.nnp++] = q;
                                    else { ok = false; break; }
                                }
                            }
                        }
                        if (ok && dopt.dv2e + dopt.nnp <= v2_active) {
                            all_opts[i].push_back(dopt);
                            if (all_opts[i].size() >= 3) break;
                        }
                    }
                    pw *= (unsigned long)st.def[i].p;
                }
                // Option: > lim15 (ub factor 1 + 1/lim15, zero dv2/new_p constraint)
                all_opts[i].push_back({lim15, 0, {}, 0});
            }
            // Small DFS over st.n_def items (only keep valid combinations!)
            mpq_class best_joint(0);
            uint64_t u_np[8];
            auto jdfs = [&](auto& self, int idx, int used_dv2e, int n_unp, const mpq_class& prod_so_far) -> void {
                if (used_dv2e + n_unp > v2_active) return;
                if (idx == st.n_def) {
                    if (prod_so_far > best_joint) best_joint = prod_so_far;
                    return;
                }
                // Quick optimistic bound on remaining
                mpq_class opt_rem = prod_so_far;
                for (int j = idx; j < st.n_def; ++j) opt_rem *= mpq_class(all_opts[j][0].c + 1, all_opts[j][0].c);
                if (opt_rem <= best_joint) return;
                for (const auto& op : all_opts[idx]) {
                    int nu = n_unp;
                    bool fit = true;
                    for (int k = 0; k < op.nnp; ++k) {
                        bool found = false;
                        for (int u = 0; u < nu; ++u) if (u_np[u] == op.np[k]) { found = true; break; }
                        if (!found) {
                            if (used_dv2e + nu + 1 > v2_active) { fit = false; break; }
                            u_np[nu++] = op.np[k];
                        }
                    }
                    if (fit) {
                        self(self, idx + 1, used_dv2e + op.dv2e, nu, prod_so_far * mpq_class(op.c + 1, op.c));
                    }
                }
            };
            jdfs(jdfs, 0, 0, 0, mpq_class(1));
            if (best_joint < ub) ub = best_joint;
        }
        return ub;
    }

    bool can_reach_target(const mpq_class& cur_prod_with_def, int v2_active, const vector<pair<uint64_t,int>>& active_req, const FlatState& st, int v3_rem, uint64_t min_p) {
        if (cur_prod_with_def >= target) return true;
        if (v2_active <= 0) return false;
        if (v2_active == 1 && active_req.size() == 1) {
            mpz_class mc = real_def_min_c(active_req[0].first, active_req[0].second, 0, min_p, v3_rem);
            return cur_prod_with_def * mpq_class(mc + 1, mc) >= target;
        }
        if (v2_active == 1 && active_req.empty() && min_p > 100000ULL) {
            return cur_prod_with_def * mpq_class(mpz_class((unsigned long)(min_p + 1)), mpz_class((unsigned long)min_p)) >= target;
        }
        int64_t need_w = exact_log_ratio_lb(target, cur_prod_with_def);
        return sound_log_ub_ge(need_w, v2_active, active_req, st, v3_rem, min_p);
    }

    void check_1def(const mpq_class& cur_prod, int v2_rem, int v3_rem, const FlatState& st, uint64_t p_def, int me_def, uint64_t cap_def) {
        if (cur_prod >= target) return;
        mpq_class cf = cur_prod / (target - cur_prod);
        if (cf.get_den() != 1) return;
        mpz_class c = cf.get_num();
        if (c <= mpz_class((unsigned long)cap_def) || c % 2 == 0) return;
        mpz_class tmp = c; int e = 0;
        while (tmp % (unsigned long)p_def == 0) { tmp /= (unsigned long)p_def; e++; }
        if (tmp != 1 || e < me_def) return;
        mpz_class expected = 1; expected <<= v2_rem;
        if (v3_rem >= 0) {
            for (int i = 0; i < v3_rem; ++i) expected *= 3;
            for (int i = 0; i < st.n_sup; ++i) if (st.sup_p[i] != p_def) {
                for (int k = 0; k < st.sup_v[i]; ++k) expected *= (unsigned long)st.sup_p[i];
            }
            if (c + 1 != expected) return;
        } else {
            mpz_class cp1 = c + 1; int dv2 = 0;
            while (cp1 % 2 == 0) { cp1 /= 2; dv2++; }
            if (dv2 != v2_rem) return;
            while (cp1 % 3 == 0) cp1 /= 3;
            mpz_class req_other = 1;
            for (int i = 0; i < st.n_sup; ++i) if (st.sup_p[i] != p_def) {
                for (int k = 0; k < st.sup_v[i]; ++k) req_other *= (unsigned long)st.sup_p[i];
            }
            if (cp1 != req_other) return;
        }
        ostringstream oss;
        oss << "a=" << a << " [";
        for (int i = 0; i < st.n_chosen; ++i) oss << st.chosen[i].first << "^" << st.chosen[i].second << "*";
        oss << p_def << "^" << e << "]";
        solutions.push_back(oss.str());
    }

    void check_2def(const mpq_class& cur_prod, int v2_rem, int v3_rem, const FlatState& st) {
        if (cur_prod >= target || v2_rem != 2) return;
        mpq_class diff = target / cur_prod - 1;
        mpz_class U = diff.get_num(), V = diff.get_den(), rhs = V * (U + V);
        if (mpz_sizeinbase(rhs.get_mpz_t(), 2) > 84) {
            leaf_def_unres++;
            if (unres_samples.size() < 5) unres_samples.push_back("2DEF_BIG");
            return;
        }
        map<mpz_class, int> pf; factor_mpz(rhs, pf);
        vector<pair<mpz_class, int>> pf_vec(pf.begin(), pf.end());
        vector<mpz_class> divs; gen_divisors_mpz(pf_vec, 0, 1, divs);
        uint64_t p1 = st.def[0].p; int me1 = st.def[0].me; uint64_t cap1 = st.def[0].cap;
        uint64_t p2 = st.def[1].p; int me2 = st.def[1].me; uint64_t cap2 = st.def[1].cap;
        for (const mpz_class& d1 : divs) {
            mpz_class d2 = rhs / d1;
            if (d1 >= d2 || (V + d1) % U != 0 || (V + d2) % U != 0) continue;
            mpz_class cs = (V + d1) / U, cl = (V + d2) / U;
            for (int sw = 0; sw < 2; ++sw) {
                uint64_t pa = sw ? p2 : p1, pb = sw ? p1 : p2;
                int ma = sw ? me2 : me1, mb = sw ? me1 : me2;
                uint64_t ca = sw ? cap2 : cap1, cb = sw ? cap1 : cap2;
                if (cs <= mpz_class((unsigned long)ca) || cl <= mpz_class((unsigned long)cb)) continue;
                mpz_class t1 = cs, t2 = cl; int e1 = 0, e2 = 0;
                while (t1 % (unsigned long)pa == 0) { t1 /= (unsigned long)pa; e1++; }
                while (t2 % (unsigned long)pb == 0) { t2 /= (unsigned long)pb; e2++; }
                if (t1 == 1 && t2 == 1 && e1 >= ma && e2 >= mb) {
                    map<mpz_class, int> f1, f2;
                    factor_mpz(cs + 1, f1); factor_mpz(cl + 1, f2);
                    int dv2_1 = f1.count(2) ? f1[2] : 0; f1.erase(2);
                    int dv2_2 = f2.count(2) ? f2[2] : 0; f2.erase(2);
                    if (dv2_1 != 1 || dv2_2 != 1) continue;
                    int dv3_1 = f1.count(3) ? f1[3] : 0; f1.erase(3);
                    int dv3_2 = f2.count(3) ? f2[3] : 0; f2.erase(3);
                    if (v3_rem >= 0 && dv3_1 + dv3_2 != v3_rem) continue;
                    map<mpz_class, int> tot = f1;
                    for (auto& kv : f2) tot[kv.first] += kv.second;
                    map<mpz_class, int> avail;
                    for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] > 0) avail[mpz_class((unsigned long)st.sup_p[i])] = st.sup_v[i];
                    avail[mpz_class((unsigned long)pa)] += e1 - ma;
                    avail[mpz_class((unsigned long)pb)] += e2 - mb;
                    if (tot == avail) {
                        ostringstream oss;
                        oss << "a=" << a << " (2DEF) [";
                        for (int i = 0; i < st.n_chosen; ++i) oss << st.chosen[i].first << "^" << st.chosen[i].second << "*";
                        oss << pa << "^" << e1 << "*" << pb << "^" << e2 << "]";
                        solutions.push_back(oss.str());
                    }
                }
            }
        }
    }

    void dfs(const FlatState& st, mpq_class cur_prod, int v2_rem, int v3_rem, uint64_t min_p) {
        if (nodes >= max_nodes) { hit_limit = 1; return; }
        nodes++;
        if (cur_prod > target) return;
        if (v2_rem < st.n_def + st.n_req) return;

        mpz_class eff_min_z((unsigned long)min_p);
        uint64_t eff_min_p = min_p;
        if (cur_prod < target) {
            mpq_class inv = cur_prod / (target - cur_prod);
            mpz_class clo = (inv.get_num() + inv.get_den() - 1) / inv.get_den();
            if (clo > eff_min_z) eff_min_z = clo;
            if (eff_min_z.fits_ulong_p()) eff_min_p = eff_min_z.get_ui();
            else eff_min_p = 1000000000000000000ULL;
        }

        int v2_active = v2_rem - st.n_def;
        vector<pair<uint64_t, int>> active_req;
        for (int i = 0; i < st.n_req; ++i) {
            if (!st.has_def(st.req_p[i])) active_req.push_back({st.req_p[i], st.req_v[i]});
        }
        sort(active_req.begin(), active_req.end());

        mpq_class def_ub(1);
        if (st.n_def > 0) {
            if (v2_active == 0) {
                for (int i = 0; i < st.n_def; ++i) {
                    mpz_class mc = real_def_min_c_smooth(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, st);
                    def_ub *= mpq_class(mc + 1, mc);
                }
            } else if (v2_active == 1 && active_req.size() <= 1) {
                for (int i = 0; i < st.n_def; ++i) {
                    mpz_class mc = real_def_min_c_v2a1(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, st, active_req);
                    def_ub *= mpq_class(mc + 1, mc);
                }
            } else {
                for (int i = 0; i < st.n_def; ++i) {
                    mpz_class mc = real_def_min_c_checked(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, v2_active, st, false);
                    def_ub *= mpq_class(mc + 1, mc);
                }
            }
        }

        if (cur_prod == target) {
            if (st.n_def == 0 && v2_rem == 0 && (v3_rem < 0 || v3_rem == 0) && st.n_req == 0) {
                bool ok = true;
                for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] != 0) ok = false;
                if (ok) {
                    ostringstream oss;
                    oss << "a=" << a << " [";
                    for (int i = 0; i < st.n_chosen; ++i) {
                        if (i) oss << "*";
                        oss << st.chosen[i].first << "^" << st.chosen[i].second;
                    }
                    oss << "]";
                    solutions.push_back(oss.str());
                }
            }
            return;
        }

        if (st.n_def == 1 && st.n_req == 0 && v2_rem >= 1) {
            check_1def(cur_prod, v2_rem, v3_rem, st, st.def[0].p, st.def[0].me, st.def[0].cap);
        }

        if (v2_rem == st.n_def) {
            if (cur_prod * def_ub < target) return;
            if (st.n_def <= 1 && st.n_req == 0) return;
            mpq_class tight_def_ub(1);
            for (int i = 0; i < st.n_def; ++i) {
                mpz_class mc = real_def_min_c_smooth(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, st, 140, mpz_class("10000000000000000000000000000000000"));
                tight_def_ub *= mpq_class(mc + 1, mc);
            }
            if (cur_prod * tight_def_ub < target) return;
            if (st.n_def == 2 && st.n_req == 0 && v2_rem == 2) {
                check_2def(cur_prod, v2_rem, v3_rem, st);
                return;
            }
            leaf_def_unres++;
            if (unres_samples.size() < 5) {
                ostringstream oss; oss << "LEAF(d=" << st.n_def << ",v2=" << v2_rem << ")";
                unres_samples.push_back(oss.str());
            }
            return;
        }

        if (v2_rem == 1) {
            if (st.n_req <= 1 && st.n_def == 0) {
                mpq_class cf = cur_prod / (target - cur_prod);
                if (cf.get_den() == 1) {
                    mpz_class c = cf.get_num();
                    if (c % 2 == 1 && c >= mpz_class((unsigned long)min_p)) {
                        mpz_class expected = 2;
                        if (v3_rem >= 0) for (int i = 0; i < v3_rem; ++i) expected *= 3;
                        for (int i = 0; i < st.n_sup; ++i) for (int k = 0; k < st.sup_v[i]; ++k) expected *= (unsigned long)st.sup_p[i];
                        bool match = false;
                        if (v3_rem >= 0) match = (c + 1 == expected);
                        else {
                            mpz_class cp1 = c + 1;
                            if (cp1 % 2 == 0) { cp1 /= 2; while (cp1 % 3 == 0) cp1 /= 3; match = (cp1 * 2 == expected); }
                        }
                        if (match) {
                            map<mpz_class, int> fc; factor_mpz(c, fc);
                            if (fc.size() == 1 && fc.begin()->first.fits_ulong_p()) {
                                uint64_t pl = fc.begin()->first.get_ui();
                                int el = fc.begin()->second;
                                if (!st.has_used(pl) && pl >= min_p && (st.n_req == 0 || (st.req_p[0] == pl && el == st.req_v[0]))) {
                                    ostringstream oss; oss << "a=" << a << " [";
                                    for (int i = 0; i < st.n_chosen; ++i) oss << st.chosen[i].first << "^" << st.chosen[i].second << "*";
                                    oss << pl << "^" << el << "]";
                                    solutions.push_back(oss.str());
                                }
                            }
                        }
                    }
                }
            }
            return;
        }

        if (!can_reach_target(cur_prod * def_ub, v2_active, active_req, st, v3_rem, eff_min_p)) return;

        if (!active_req.empty()) {
            uint64_t p = active_req[0].first;
            int me = active_req[0].second;
            FlatState st_wo = st;
            st_wo.erase_req(p);
            st_wo.add_used(p);
            vector<pair<uint64_t, int>> rem_active(active_req.begin() + 1, active_req.end());

            FlatState st_plus = st_wo;
            st_plus.add_def(p, me, DEFER_CAP);
            mpz_class mc_p = real_def_min_c_checked(p, me, DEFER_CAP, eff_min_z, v3_rem, v2_active - 1, st_plus, false);
            mpq_class prod_def_p = cur_prod * def_ub * mpq_class(mc_p + 1, mc_p);
            int64_t need_w_p = exact_log_ratio_lb(target, prod_def_p);
            bool can_large = (prod_def_p >= target) || sound_log_ub_ge(need_w_p, v2_active - 1, rem_active, st_wo, v3_rem, eff_min_p);

            mpq_class prod_def = cur_prod * def_ub;
            int64_t need_w = exact_log_ratio_lb(target, prod_def);
            uint64_t cap = DEFER_CAP;
            if (!can_large) {
                int64_t ub_wo_w = sound_log_ub(v2_active - 1, rem_active, st_wo, v3_rem, eff_min_p);
                if (need_w > ub_wo_w + 200) {
                    uint64_t est = (uint64_t)(LOG_SCALE / (need_w - ub_wo_w - 10)) + 5;
                    if (est < cap) cap = est;
                }
            } else {
                __uint128_t min_p_pw = 1;
                for (int i = 0; i < me && min_p_pw <= 1000000000000000ULL; ++i) min_p_pw *= p;
                while (min_p_pw < eff_min_p && min_p_pw <= 1000000000000000ULL) min_p_pw *= p;
                if (min_p_pw <= 1000000000000000ULL && (uint64_t)min_p_pw > cap) cap = (uint64_t)min_p_pw;
            }

            __uint128_t pw = 1;
            int e_start = me;
            for (int e = 0; e < me; ++e) {
                if (pw > (__uint128_t)cap / p) { pw = 0; break; }
                pw *= p;
            }
            while (pw > 0 && pw < eff_min_p) {
                if (pw > (__uint128_t)cap / p) { pw = 0; break; }
                pw *= p; e_start++;
            }
            vector<pair<uint64_t, int>> tmpf;
            for (int e = e_start; pw > 0 && pw <= cap; ++e) {
                uint64_t c = (uint64_t)pw;
                uint64_t x = c + 1;
                int dv2 = __builtin_ctzll(x); x >>= dv2;
                int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                if (dv2 <= v2_active && (v3_rem < 0 || dv3 <= v3_rem)) {
                    mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                    if (np <= target) {
                        factor64_fast(x, tmpf);
                        bool ok = true;
                        FlatState nst = st_wo;
                        for (auto& qv : tmpf) {
                            uint64_t q = qv.first; int vq = qv.second;
                            if (st.has_def(q)) continue;
                            if (st.has_used(q) || q == p) {
                                if (q == p) {
                                    if (e - me < vq) { ok = false; break; }
                                } else if (nst.get_sup(q) < vq) { ok = false; break; }
                                nst.add_sup(q, -vq);
                            } else {
                                nst.add_req(q, vq);
                            }
                        }
                        if (ok) {
                            int nv2_rem = v2_rem - dv2;
                            int nv2_act = nv2_rem - nst.n_def;
                            int nact_cnt = 0; uint64_t only_q = 0; int only_me = 0;
                            for (int i = 0; i < nst.n_req; ++i) if (!nst.has_def(nst.req_p[i])) {
                                nact_cnt++; only_q = nst.req_p[i]; only_me = nst.req_v[i];
                            }
                            int nv3_rem = (v3_rem < 0 ? -1 : v3_rem - dv3);
                            bool pass = (nv2_act >= nact_cnt);
                            if (pass && nv2_act == 0 && nact_cnt > 0) pass = false;
                            if (pass && nv2_act == 1 && nact_cnt == 1) {
                                mpz_class mc_q1 = real_def_min_c(only_q, only_me, 0, min_p, nv3_rem);
                                if (np * mpq_class(mc_q1 + 1, mc_q1) * def_ub < target) pass = false;
                            }
                            if (pass) {
                                nst.add_sup(p, e - me);
                                nst.chosen[nst.n_chosen++] = {p, e};
                                dfs(nst, np, nv2_rem, nv3_rem, min_p);
                            }
                        }
                    }
                }
                if (pw > (__uint128_t)cap / p) break;
                pw *= p;
            }
            if (can_large) {
                st_wo.add_def(p, me, cap);
                dfs(st_wo, cur_prod, v2_rem, v3_rem, min_p);
            }
            return;
        }

        // No active_req: tighten def_ub if prod_def >= target
        mpq_class prod_def = cur_prod * def_ub;
        if (prod_def >= target && st.n_def > 0) {
            mpq_class t_def_ub = compute_tight_def_ub(st, eff_min_z, v3_rem, v2_active, cur_prod);
            if (t_def_ub < def_ub) {
                def_ub = t_def_ub;
                prod_def = cur_prod * def_ub;
                if (!can_reach_target(prod_def, v2_active, active_req, st, v3_rem, eff_min_p)) return;
            }
        }
        if (prod_def >= target) {
            leaf_def_unres++;
            if (unres_samples.size() < 5) {
                ostringstream oss; oss << "GE_FREE(d=" << st.n_def << ",v2=" << v2_rem << ")";
                unres_samples.push_back(oss.str());
            }
            return;
        }

        if (v2_active == 1) {
            uint64_t c_start1 = max<uint64_t>(5, eff_min_p);
            if (cur_prod < target) {
                mpq_class inv = cur_prod / (target - cur_prod);
                mpz_class clo = (inv.get_num() + inv.get_den() - 1) / inv.get_den();
                if (!clo.fits_ulong_p()) return;
                if (clo.get_ui() > c_start1) c_start1 = clo.get_ui();
            }
            uint64_t c_hi1 = 1000000000000000ULL;
            if (prod_def < target) {
                mpq_class inv = prod_def / (target - prod_def);
                mpz_class chi = inv.get_num() / inv.get_den();
                if (chi.fits_ulong_p() && chi.get_ui() < c_hi1) c_hi1 = chi.get_ui();
            }
            if (c_start1 > c_hi1) return;
            if (c_hi1 >= 1000000000000000ULL) {
                leaf_def_unres++;
                if (unres_samples.size() < 5) unres_samples.push_back("V2A1_HUGE");
                return;
            }
            vector<uint64_t> bases = {2};
            if (v3_rem != 0) {
                int mv3 = (v3_rem > 0 ? v3_rem : 40);
                vector<uint64_t> nb;
                for (uint64_t b : bases) { __uint128_t x = b; for (int k = 0; k <= mv3 && x <= c_hi1 + 1; ++k, x *= 3) nb.push_back((uint64_t)x); }
                bases.swap(nb);
            }
            for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] > 0) {
                vector<uint64_t> nb;
                for (uint64_t b : bases) { __uint128_t x = b; for (int k = 0; k <= st.sup_v[i] && x <= c_hi1 + 1; ++k, x *= st.sup_p[i]) nb.push_back((uint64_t)x); }
                bases.swap(nb);
            }
            for (int i = 0; i < st.n_def; ++i) {
                vector<uint64_t> nb;
                for (uint64_t b : bases) { __uint128_t x = b; while (x <= c_hi1 + 1) { nb.push_back((uint64_t)x); x *= st.def[i].p; } }
                bases.swap(nb);
            }
            sort(bases.begin(), bases.end());
            vector<pair<uint64_t, int>> tmpf;
            for (uint64_t x : bases) {
                if (x < c_start1 + 1 || x > c_hi1 + 1) continue;
                uint64_t c = x - 1;
                if ((c & 1ULL) == 0) continue;
                uint64_t p = 0; int e = 0;
                if (!is_prime_power64(c, p, e) || st.has_used(p)) continue;
                uint64_t t = x;
                int dv2 = __builtin_ctzll(t); t >>= dv2;
                if (dv2 != 1) continue;
                int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                if (v3_rem >= 0 && dv3 > v3_rem) continue;
                factor64_fast(t, tmpf);
                FlatState nst = st;
                bool ok = true;
                for (auto& qv : tmpf) {
                    if (st.has_def(qv.first)) continue;
                    if (nst.get_sup(qv.first) < qv.second) { ok = false; break; }
                    nst.add_sup(qv.first, -qv.second);
                }
                if (!ok) continue;
                mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                if (np > target) continue;
                nst.set_sup(p, e);
                nst.chosen[nst.n_chosen++] = {p, e};
                nst.add_used(p);
                dfs(nst, np, v2_rem - dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), c + 1);
            }
            return;
        }

        int64_t need_w = exact_log_ratio_lb(target, prod_def);
        uint64_t c_hi;
        if (need_w <= (int64_t)v2_active * 100) c_hi = SPF_LIMIT;
        else c_hi = (uint64_t)(((__int128)v2_active * LOG_SCALE) / (need_w - v2_active)) + 5;
        if (c_hi > SPF_LIMIT) c_hi = SPF_LIMIT;
        {
            mpq_class test_hi = prod_def, sf_hi(c_hi + 1, c_hi);
            for (int i = 0; i < v2_active; ++i) test_hi *= sf_hi;
            if (test_hi < target) {
                uint64_t lo = eff_min_p, hi = c_hi;
                while (lo < hi) {
                    uint64_t mid = lo + (hi - lo + 1) / 2;
                    mpq_class tp = prod_def, sf(mid + 1, mid);
                    for (int i = 0; i < v2_active; ++i) tp *= sf;
                    if (tp >= target) lo = mid; else hi = mid - 1;
                }
                c_hi = lo;
            }
        }
        bool did_tighten = false;
        if (v2_active == 2 && st.n_def > 0 && (c_hi >= SPF_LIMIT || c_hi > eff_min_p + 200)) {
            did_tighten = true;
            mpq_class t_def_ub = compute_tight_def_ub(st, eff_min_z, v3_rem, v2_active, cur_prod);
            if (t_def_ub < def_ub) {
                def_ub = t_def_ub;
                prod_def = cur_prod * def_ub;
                if (prod_def < target && !can_reach_target(prod_def, v2_active, active_req, st, v3_rem, eff_min_p)) return;
            }
            if (prod_def < target) {
                mpq_class inv1 = prod_def / (target - prod_def);
                mpz_class chi1 = inv1.get_num() / inv1.get_den();
                if (chi1 < eff_min_z || (chi1 - eff_min_z <= 20000000)) c_hi = SPF_LIMIT;
            }
        }
        if (!did_tighten && c_hi >= SPF_LIMIT && st.n_def > 0) {
            mpq_class t_def_ub = compute_tight_def_ub(st, eff_min_z, v3_rem, v2_active, cur_prod);
            if (t_def_ub < def_ub) {
                def_ub = t_def_ub;
                prod_def = cur_prod * def_ub;
                if (prod_def < target) {
                    if (!can_reach_target(prod_def, v2_active, active_req, st, v3_rem, eff_min_p)) return;
                    int64_t nw2 = exact_log_ratio_lb(target, prod_def);
                    uint64_t chi2 = (nw2 <= (int64_t)v2_active * 100) ? SPF_LIMIT : (uint64_t)(((__int128)v2_active * LOG_SCALE) / (nw2 - v2_active)) + 5;
                    if (chi2 > SPF_LIMIT) chi2 = SPF_LIMIT;
                    mpq_class th2 = prod_def, sf2(chi2 + 1, chi2);
                    for (int i = 0; i < v2_active; ++i) th2 *= sf2;
                    if (th2 < target) {
                        uint64_t lo = eff_min_p, hi = chi2;
                        while (lo < hi) {
                            uint64_t mid = lo + (hi - lo + 1) / 2;
                            mpq_class tp = prod_def, sf(mid + 1, mid);
                            for (int i = 0; i < v2_active; ++i) tp *= sf;
                            if (tp >= target) lo = mid; else hi = mid - 1;
                        }
                        chi2 = lo;
                    }
                    c_hi = chi2;
                }
            }
        }

        if (c_hi >= SPF_LIMIT) {
            if (v2_active == 1 && st.n_def == 0) return;
            if (v2_active == 2 && st.n_def > 0) {
                mpq_class inv1 = prod_def / (target - prod_def);
                mpz_class chi1_z = inv1.get_num() / inv1.get_den();
                uint64_t eff_after_chi1 = eff_min_p;
                if (chi1_z >= eff_min_z) {
                    mpz_class span = chi1_z - eff_min_z;
                    if (span > 2000000000UL || chi1_z > mpz_class("100000000000000")) {
                        leaf_def_unres++;
                        if (unres_samples.size() < 5) unres_samples.push_back("CHI1_SPAN");
                        return;
                    }
                    uint64_t chi1_u = chi1_z.get_ui();
                    uint64_t ca0 = (eff_min_p % 2 == 0 ? eff_min_p + 1 : eff_min_p);
                    auto proc_ca = [&](uint64_t ca, uint64_t pa, int ea) {
                        if (st.has_used(pa)) return;
                        uint64_t x = ca + 1;
                        int dv2 = __builtin_ctzll(x);
                        if (dv2 > 2) return;
                        x >>= dv2;
                        int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                        if (v3_rem >= 0 && dv3 > v3_rem) return;
                        FlatState nst = st;
                        for (int i = 0; i < nst.n_sup; ++i) if (nst.sup_v[i] > 0 && x % nst.sup_p[i] == 0) {
                            int cnt = 0; while (x % nst.sup_p[i] == 0) { x /= nst.sup_p[i]; cnt++; }
                            if (nst.sup_v[i] < cnt) return;
                            nst.sup_v[i] -= cnt;
                        }
                        for (int i = 0; i < nst.n_def; ++i) while (x % nst.def[i].p == 0) x /= nst.def[i].p;
                        if (dv2 == 2) {
                            if (x != 1) return;
                            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(ca + 1)), mpz_class((unsigned long)ca));
                            if (np > target) return;
                            nst.set_sup(pa, ea);
                            nst.chosen[nst.n_chosen++] = {pa, ea};
                            nst.add_used(pa);
                            dfs(nst, np, v2_rem - 2, (v3_rem < 0 ? -1 : v3_rem - dv3), ca + 1);
                        } else {
                            if (x > 1) {
                                uint64_t pb = 0; int eb = 0;
                                if (!is_prime_power64(x, pb, eb) || pb == pa || st.has_used(pb)) return;
                                nst.add_req(pb, eb);
                            }
                            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(ca + 1)), mpz_class((unsigned long)ca));
                            if (np > target) return;
                            nst.set_sup(pa, ea);
                            nst.chosen[nst.n_chosen++] = {pa, ea};
                            nst.add_used(pa);
                            dfs(nst, np, v2_rem - 1, (v3_rem < 0 ? -1 : v3_rem - dv3), ca + 1);
                        }
                    };
                    if (ca0 <= chi1_u) {
                        uint64_t fast_hi = min(chi1_u, SPF_LIMIT);
                        if (ca0 <= fast_hi) {
                            auto it_ca = lower_bound(odd_pps.begin(), odd_pps.end(), ca0, [](const OddPP& o, uint64_t v){ return o.c < v; });
                            for (; it_ca != odd_pps.end() && it_ca->c <= fast_hi; ++it_ca) {
                                proc_ca(it_ca->c, it_ca->p, it_ca->e);
                            }
                        }
                        if (chi1_u > SPF_LIMIT) {
                            uint64_t seg_lo = max(ca0, SPF_LIMIT + 1);
                            if ((seg_lo & 1ULL) == 0) seg_lo++;
                            const uint64_t CHUNK = 2000000ULL;
                            static vector<uint8_t> seg_comp(CHUNK / 2 + 1);
                            for (uint64_t lo_c = seg_lo; lo_c <= chi1_u; lo_c += CHUNK) {
                                uint64_t hi_c = min(chi1_u, lo_c + CHUNK - 2);
                                size_t seg_len = (size_t)((hi_c - lo_c) / 2 + 1);
                                fill(seg_comp.begin(), seg_comp.begin() + seg_len, 0);
                                uint64_t sq_lim = (uint64_t)sqrt((double)hi_c) + 2;
                                for (uint32_t q : primes_list) {
                                    if (q > sq_lim) break;
                                    uint64_t rem = lo_c % q;
                                    uint64_t first = (rem == 0 ? lo_c : lo_c + (q - rem));
                                    if (first % 2 == 0) first += q;
                                    if (first < (uint64_t)q * q) first = (uint64_t)q * q;
                                    for (uint64_t m = first; m <= hi_c; m += 2ULL * q) seg_comp[(m - lo_c) / 2] = 1;
                                }
                                for (size_t idx = 0; idx < seg_len; ++idx) {
                                    if (!seg_comp[idx]) proc_ca(lo_c + 2ULL * idx, lo_c + 2ULL * idx, 1);
                                }
                            }
                            for (uint32_t q : primes_list) {
                                if ((uint64_t)q * q > chi1_u) break;
                                if (st.has_used(q)) continue;
                                __uint128_t pw = (__uint128_t)q * q;
                                for (int ea = 2; pw <= chi1_u; ++ea, pw *= q) if (pw >= seg_lo) proc_ca((uint64_t)pw, q, ea);
                            }
                        }
                    }
                    eff_after_chi1 = chi1_u + 1;
                }
                mpz_class chi2_ub = 2 * chi1_z + 1000;
                if (chi2_ub > mpz_class("100000000000000")) {
                    leaf_def_unres++;
                    if (unres_samples.size() < 5) unres_samples.push_back("V2A2_HUGE_CHI2");
                    return;
                }
                uint64_t lo2 = eff_after_chi1, hi2 = chi2_ub.get_ui();
                if (lo2 > hi2) return;
                while (lo2 < hi2) {
                    uint64_t mid = lo2 + (hi2 - lo2 + 1) / 2;
                    mpq_class sf(mid + 1, mid);
                    if (prod_def * sf * sf >= target) lo2 = mid; else hi2 = mid - 1;
                }
                uint64_t c_hi_2 = lo2;
                if (c_hi_2 < eff_after_chi1) return;

                vector<uint64_t> S_list;
                gen_smooth_S((c_hi_2 + 1) / 2, v3_rem, st, S_list);
                for (uint64_t S : S_list) {
                    __uint128_t x = (__uint128_t)2 * S;
                    if (x < eff_after_chi1 + 1 || x > c_hi_2 + 1) continue;
                    uint64_t c = (uint64_t)(x - 1);
                    uint64_t pa = 0; int ea = 0;
                    if (!is_prime_power64(c, pa, ea) || st.has_used(pa)) continue;
                    uint64_t t = (uint64_t)x;
                    int dv2 = __builtin_ctzll(t); t >>= dv2;
                    if (dv2 != 1) continue;
                    int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
                    if (v3_rem >= 0 && dv3 > v3_rem) continue;
                    FlatState nst = st;
                    bool ok = true;
                    for (int i = 0; i < nst.n_sup; ++i) if (nst.sup_v[i] > 0 && t % nst.sup_p[i] == 0) {
                        int cnt = 0; while (t % nst.sup_p[i] == 0) { t /= nst.sup_p[i]; cnt++; }
                        if (nst.sup_v[i] < cnt) { ok = false; break; }
                        nst.sup_v[i] -= cnt;
                    }
                    if (!ok) continue;
                    for (int i = 0; i < nst.n_def; ++i) while (t % nst.def[i].p == 0) t /= nst.def[i].p;
                    if (t != 1) continue;
                    mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                    if (np > target) continue;
                    nst.set_sup(pa, ea);
                    nst.chosen[nst.n_chosen++] = {pa, ea};
                    nst.add_used(pa);
                    dfs(nst, np, v2_rem - 1, (v3_rem < 0 ? -1 : v3_rem - dv3), c + 1);
                }

                gen_smooth_S((c_hi_2 + 1) / 10, v3_rem, st, S_list);
                auto test_ca_pb = [&](uint64_t S, uint64_t pb, int eb, uint64_t c_a) {
                    if (c_a < eff_after_chi1 || c_a > c_hi_2 || (c_a & 1ULL) == 0 || st.has_used(pb)) return;
                    uint64_t pa = 0; int ea = 0;
                    if (!is_prime_power64(c_a, pa, ea) || pa == pb || st.has_used(pa)) return;
                    if (__builtin_ctzll(c_a + 1) != 1) return;
                    uint64_t ts = S;
                    int dv3 = 0; while (ts % 3 == 0) { ts /= 3; dv3++; }
                    if (v3_rem >= 0 && dv3 > v3_rem) return;
                    FlatState nst = st;
                    for (int i = 0; i < nst.n_sup; ++i) if (nst.sup_v[i] > 0 && ts % nst.sup_p[i] == 0) {
                        int cnt = 0; while (ts % nst.sup_p[i] == 0) { ts /= nst.sup_p[i]; cnt++; }
                        if (nst.sup_v[i] < cnt) return;
                        nst.sup_v[i] -= cnt;
                    }
                    for (int i = 0; i < nst.n_def; ++i) while (ts % nst.def[i].p == 0) ts /= nst.def[i].p;
                    if (ts != 1) return;
                    mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c_a + 1)), mpz_class((unsigned long)c_a));
                    if (np >= target) return;
                    int nv3 = (v3_rem < 0 ? -1 : v3_rem - dv3);
                    nst.set_sup(pa, ea);
                    mpz_class mc_b = real_def_min_c_smooth(pb, 2, 0, mpz_class((unsigned long)(c_a + 1)), nv3, nst);
                    if (np * mpq_class(mc_b + 1, mc_b) * def_ub < target) return;
                    nst.add_req(pb, eb);
                    nst.chosen[nst.n_chosen++] = {pa, ea};
                    nst.add_used(pa);
                    dfs(nst, np, v2_rem - 1, nv3, c_a + 1);
                };
                for (uint64_t S : S_list) {
                    uint64_t lo_a = eff_after_chi1, hi_a = c_hi_2;
                    auto check_eb1 = [&](uint64_t ca) -> bool {
                        mpz_class cap1((unsigned long)(ca + 1));
                        mpz_class cb_lb = (cap1 * cap1) / (mpz_class(4) * mpz_class((unsigned long)S) * mpz_class((unsigned long)S));
                        if (cb_lb <= cap1) cb_lb = cap1;
                        return prod_def * mpq_class(mpz_class((unsigned long)(ca + 1)), mpz_class((unsigned long)ca)) * mpq_class(cb_lb + 1, cb_lb) >= target;
                    };
                    if (check_eb1(lo_a)) {
                        while (lo_a < hi_a) {
                            uint64_t mid = lo_a + (hi_a - lo_a + 1) / 2;
                            if (check_eb1(mid)) lo_a = mid; else hi_a = mid - 1;
                        }
                        uint64_t k_lo = (eff_after_chi1 + 1 + 2 * S - 1) / (2 * S);
                        uint64_t k_hi = (lo_a + 1) / (2 * S);
                        if (k_lo < 5) k_lo = 5;
                        for (uint64_t pb = k_lo; pb <= k_hi; ++pb) {
                            if (pb % 2 == 0 || pb % 3 == 0 || !is_prime64(pb)) continue;
                            test_ca_pb(S, pb, 1, 2 * S * pb - 1);
                        }
                    }
                    uint64_t pb_lim = (uint64_t)sqrt((double)((c_hi_2 + 1) / (2 * S))) + 1;
                    for (uint32_t pb : primes_list) {
                        if (pb < 5) continue;
                        if (pb > pb_lim) break;
                        __uint128_t pw = (__uint128_t)2 * S * pb * pb;
                        for (int eb = 2; pw <= c_hi_2 + 1; ++eb) {
                            if (pw >= eff_after_chi1 + 1) test_ca_pb(S, pb, eb, (uint64_t)(pw - 1));
                            if (pw > (__uint128_t)(c_hi_2 + 1) / pb) break;
                            pw *= pb;
                        }
                    }
                }
                return;
            }
            if (v2_active == 2 && st.n_def == 0) {
                mpq_class diff = target / cur_prod - 1;
                if (diff > 0) {
                    mpz_class U = diff.get_num(), V = diff.get_den(), rhs = V * (U + V);
                    if (mpz_sizeinbase(rhs.get_mpz_t(), 2) > 84) {
                        leaf_def_unres++;
                        if (unres_samples.size() < 5) unres_samples.push_back("RECT_BIG");
                        return;
                    }
                    map<mpz_class, int> pf; factor_mpz(rhs, pf);
                    vector<pair<mpz_class, int>> pf_vec(pf.begin(), pf.end());
                    vector<mpz_class> divs; gen_divisors_mpz(pf_vec, 0, 1, divs);
                    for (const mpz_class& d1 : divs) {
                        mpz_class d2 = rhs / d1;
                        if (d1 >= d2 || (V + d1) % U != 0 || (V + d2) % U != 0) continue;
                        mpz_class cs = (V + d1) / U, cl = (V + d2) / U;
                        if (cs < mpz_class((unsigned long)min_p) || cs % 2 == 0 || cl % 2 == 0) continue;
                        map<mpz_class, int> fcs, fcl;
                        factor_mpz(cs, fcs); factor_mpz(cl, fcl);
                        if (fcs.size() != 1 || fcl.size() != 1) continue;
                        mpz_class ps = fcs.begin()->first, pl = fcl.begin()->first;
                        int es = fcs.begin()->second, el = fcl.begin()->second;
                        if (ps == pl || (ps.fits_ulong_p() && st.has_used(ps.get_ui())) || (pl.fits_ulong_p() && st.has_used(pl.get_ui()))) continue;
                        map<mpz_class, int> fs1, fl1;
                        factor_mpz(cs + 1, fs1); factor_mpz(cl + 1, fl1);
                        int dv2s = fs1.count(2) ? fs1[2] : 0; fs1.erase(2);
                        int dv2l = fl1.count(2) ? fl1[2] : 0; fl1.erase(2);
                        if (dv2s + dv2l != 2) continue;
                        int dv3s = fs1.count(3) ? fs1[3] : 0; fs1.erase(3);
                        int dv3l = fl1.count(3) ? fl1[3] : 0; fl1.erase(3);
                        if (v3_rem >= 0 && dv3s + dv3l != v3_rem) continue;
                        map<mpz_class, int> tot = fs1;
                        for (auto& kv : fl1) tot[kv.first] += kv.second;
                        map<mpz_class, int> avail;
                        for (int i = 0; i < st.n_sup; ++i) if (st.sup_v[i] > 0) avail[mpz_class((unsigned long)st.sup_p[i])] = st.sup_v[i];
                        avail[ps] += es; avail[pl] += el;
                        if (tot == avail) {
                            ostringstream oss; oss << "a=" << a << " (RECT) [";
                            for (int i = 0; i < st.n_chosen; ++i) oss << st.chosen[i].first << "^" << st.chosen[i].second << "*";
                            oss << ps << "^" << es << "*" << pl << "^" << el << "]";
                            solutions.push_back(oss.str());
                        }
                    }
                }
                return;
            }
            if (st.n_def > 0) {
                int best_i = -1; uint64_t best_mc = UINT64_MAX;
                for (int i = 0; i < st.n_def; ++i) {
                    mpz_class mc = real_def_min_c_checked(st.def[i].p, st.def[i].me, st.def[i].cap, eff_min_z, v3_rem, v2_active, st, false);
                    if (mc.fits_ulong_p() && mc.get_ui() < best_mc) { best_mc = mc.get_ui(); best_i = i; }
                }
                if (best_i >= 0 && best_mc <= 1000000000000000000ULL) {
                    uint64_t c = best_mc, p = st.def[best_i].p; int me = st.def[best_i].me;
                    int e = 0; uint64_t tmp = c; while (tmp % p == 0) { tmp /= p; e++; }
                    uint64_t x = c + 1;
                    int dv2 = __builtin_ctzll(x); x >>= dv2;
                    int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                    if (dv2 <= v2_rem && (v3_rem < 0 || dv3 <= v3_rem)) {
                        vector<pair<uint64_t, int>> tmpf; factor64_fast(x, tmpf);
                        mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                        if (np <= target) {
                            FlatState nst = st;
                            nst.def[best_i] = nst.def[nst.n_def - 1]; nst.n_def--;
                            nst.def_bloom = 0; for (int j = 0; j < nst.n_def; ++j) nst.def_bloom |= FlatState::bit(nst.def[j].p);
                            bool ok = true;
                            for (auto& qv : tmpf) {
                                uint64_t q = qv.first; int vq = qv.second;
                                if (nst.has_def(q)) continue;
                                if (nst.has_used(q) || q == p) {
                                    if (q == p) { if (e - me < vq) { ok = false; break; } }
                                    else if (nst.get_sup(q) < vq) { ok = false; break; }
                                    nst.add_sup(q, -vq);
                                } else nst.add_req(q, vq);
                            }
                            if (ok) {
                                nst.add_sup(p, e - me);
                                nst.chosen[nst.n_chosen++] = {p, e};
                                dfs(nst, np, v2_rem - dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), min_p);
                            }
                        }
                    }
                    FlatState st_b = st; st_b.def[best_i].cap = best_mc;
                    dfs(st_b, cur_prod, v2_rem, v3_rem, min_p);
                    return;
                }
            }
            leaf_def_unres++;
            if (unres_samples.size() < 5) {
                ostringstream oss;
                oss << "C_HI_GE_SPF(d=" << st.n_def << ",v2a=" << v2_active << ",prod=" << cur_prod.get_d() << ")";
                unres_samples.push_back(oss.str());
            }
            return;
        }

        uint64_t c_start = max<uint64_t>(5, eff_min_p);
        if (cur_prod < target) {
            mpq_class inv = cur_prod / (target - cur_prod);
            mpz_class c_lo_z = (inv.get_num() + inv.get_den() - 1) / inv.get_den();
            if (!c_lo_z.fits_ulong_p()) return;
            if (c_lo_z.get_ui() > c_start) c_start = c_lo_z.get_ui();
        }
        if (c_start > c_hi) return;

        auto it = lower_bound(odd_pps.begin(), odd_pps.end(), c_start, [](const OddPP& o, uint64_t val){ return o.c < val; });
        for (; it != odd_pps.end() && it->c <= c_hi; ++it) {
            uint64_t c = it->c;
            uint64_t p = it->p;
            if (st.has_used(p)) continue;
            int e = it->e;

            uint64_t x = c + 1;
            int dv2 = __builtin_ctzll(x);
            if (dv2 > v2_active) continue;
            x >>= dv2;
            int dv3 = 0;
            while (x % 3 == 0) { x /= 3; dv3++; }
            if (v3_rem >= 0 && dv3 > v3_rem) continue;
            int nv2_rem = v2_rem - dv2;
            int nv2_act = nv2_rem - st.n_def;

            pair<uint64_t, int> f_arr[16];
            int fn = 0;
            uint64_t xt = x;
            while (xt > 1) {
                uint32_t q = spf[xt];
                int cnt = 0;
                while (xt % q == 0) { xt /= q; cnt++; }
                f_arr[fn++] = {q, cnt};
            }
            bool ok = true;
            int nreq_cnt = 0;
                        for (int fi = 0; fi < fn; ++fi) {
                uint64_t q = f_arr[fi].first;
                int vq = f_arr[fi].second;
                if (st.has_def(q)) continue;
                if (st.has_used(q) || q == p) {
                    if (q == p) { if (e < vq) { ok = false; break; } }
                    else if (st.get_sup(q) < vq) { ok = false; break; }
                } else {
                    nreq_cnt++;
                    if (nreq_cnt > nv2_act) { ok = false; break; }
                    
                }
            }
            if (!ok) continue;
            if (nv2_act == 0 && nreq_cnt > 0) continue;

            int nv3_rem = (v3_rem < 0 ? -1 : v3_rem - dv3);
            if (nv2_act <= 6 && nreq_cnt >= 1) {
                int free_slots = nv2_act - nreq_cnt;
                int max_dv2_each = 1 + free_slots;
                int64_t w_sum = exact_log1p_inv_ub(c);
                for (int fi = 0; fi < fn; ++fi) {
                    uint64_t q = f_arr[fi].first;
                    int vq = f_arr[fi].second;
                    if (st.has_def(q) || st.has_used(q) || q == p) continue;
                    __uint128_t pw128 = 1;
                    int ee = 0;
                    for (; ee < vq; ++ee) {
                        if (pw128 > (__uint128_t)1000000000000000000ULL / q) { pw128 = 1000000000000000001ULL; break; }
                        pw128 *= q;
                    }
                    while (pw128 < c + 1) {
                        if (pw128 > (__uint128_t)1000000000000000000ULL / q) { pw128 = 1000000000000000001ULL; break; }
                        pw128 *= q; ee++;
                    }
                    while (ee <= 64 && pw128 <= (__uint128_t)1000000000000000000ULL) {
                        uint64_t t2 = (uint64_t)pw128 + 1;
                        int d2 = __builtin_ctzll(t2);
                        if (d2 <= max_dv2_each) {
                            if (nv3_rem < 0) break;
                            t2 >>= d2;
                            int d3 = 0; while (t2 % 3 == 0) { t2 /= 3; d3++; }
                            if (d3 <= nv3_rem) break;
                        }
                        if (pw128 > (__uint128_t)1000000000000000000ULL / q) { pw128 = 1000000000000000001ULL; break; }
                        pw128 *= q; ee++;
                    }
                    uint64_t mc_u = (pw128 <= (__uint128_t)1000000000000000000ULL) ? (uint64_t)pw128 : 1000000000000000000ULL;
                    w_sum += exact_log1p_inv_ub(mc_u);
                }
                if (free_slots > 0) w_sum += (int64_t)free_slots * exact_log1p_inv_ub(c + 1);
                if (w_sum < need_w) continue;
            }
            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
            if (np > target) continue;

            FlatState nst = st;
            for (int fi = 0; fi < fn; ++fi) {
                uint64_t q = f_arr[fi].first; int vq = f_arr[fi].second;
                if (nst.has_def(q)) continue;
                if (nst.has_used(q) || q == p) nst.add_sup(q, -vq);
                else nst.add_req(q, vq);
            }
            nst.add_sup(p, e);
            nst.chosen[nst.n_chosen++] = {p, e};
            nst.add_used(p);
            dfs(nst, np, nv2_rem, nv3_rem, c + 1);
        }
    }

    void run(bool check_large_e3, int only_e3 = -1) {
        mpz_class pow2a = 1; pow2a <<= a;
        target = mpq_class(pow2a << 1, pow2a + 1);
        map<mpz_class, int> init_fac;
        factor_mpz(pow2a + 1, init_fac);
        init_fac.erase(2);
        int v3_2a = init_fac.count(3) ? init_fac[3] : 0;
        init_fac.erase(3);
        vector<pair<uint64_t, int>> init_req;
        for (auto& kv : init_fac) {
            if (!kv.first.fits_ulong_p()) {
                cout << "Large prime in 2^a+1: " << kv.first << endl;
                return;
            }
            init_req.push_back({kv.first.get_ui(), kv.second});
        }
        int max_e3 = min(35, a + 1);
        for (int e3 = max(1, v3_2a); e3 <= max_e3; ++e3) {
            if (only_e3 > 0 && e3 != only_e3) continue;
            uint64_t c1 = 1;
            for (int i = 0; i < e3; ++i) c1 *= 3;
            map<uint64_t, int> f1;
            factor64(c1 + 1, f1);
            int dv2 = f1.count(2) ? f1[2] : 0; f1.erase(2); f1.erase(3);
            if (dv2 <= a + 1) {
                FlatState st;
                st.add_used(3);
                st.chosen[st.n_chosen++] = {3, e3};
                for (auto& kv : init_req) st.add_req(kv.first, kv.second);
                for (auto& kv : f1) st.add_req(kv.first, kv.second);
                dfs(st, mpq_class(c1 + 1, c1), a + 1 - dv2, e3 - v3_2a, 5);
            }
        }
        if (check_large_e3 && only_e3 <= 0) {
            uint64_t c3_cap = 1;
            for (int i = 0; i < max_e3; ++i) c3_cap *= 3;
            FlatState st;
            st.add_used(3);
            st.add_def(3, max_e3 + 1, c3_cap);
            for (auto& kv : init_req) st.add_req(kv.first, kv.second);
            dfs(st, mpq_class(1), a + 1, -1, 5);
        }
    }
};

int main(int argc, char** argv) {
    init_tables();
    int a_lo = argc > 1 ? stoi(argv[1]) : 1;
    int a_hi = argc > 2 ? stoi(argv[2]) : 25;
    bool large_e3 = argc > 3 ? (stoi(argv[3]) != 0) : true;
    uint64_t max_n = argc > 4 ? stoull(argv[4]) : 5000000ULL;
    int only_e3 = argc > 5 ? stoi(argv[5]) : -1;

    for (int a = a_lo; a <= a_hi; ++a) {
        auto t0 = chrono::steady_clock::now();
        Solver s;
        s.a = a;
        s.max_nodes = max_n;
        s.run(large_e3, only_e3);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "a=" << a << " | " << sec << "s | nodes=" << s.nodes
             << " | hit_lim=" << s.hit_limit << " | leaf_unres=" << s.leaf_def_unres
             << " | sols=" << s.solutions.size();
        for (auto& sol : s.solutions) cout << " [" << sol << "]";
        if (!s.unres_samples.empty()) cout << " sample=" << s.unres_samples[0];
        cout << endl;
    }
    return 0;
}
