#include <omp.h>
#include <unordered_map>
// Exact, zero-float, unconditional C++17+GMP solver verifying all UPNs with omega(n) <= K (over ALL N).
// Specifically verifies omega(n) in {10, 11, 12, 13} (r in {9, 10, 11, 12} odd prime powers)
// using a >= 16 for target_min = 2^17/(2^16+1) (paired with fixed_a_fast closing a=1..15 unconditionally),
// OR optional a_min=14 for standalone omega<=13 verification.
//
// Compile: g++ -O3 -Wall -Wextra -std=c++17 verify_omega13_unbounded.cpp -lgmpxx -lgmp -o /tmp/verify_omega13
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <vector>

using namespace std;

static const uint64_t SPF_LIMIT = 65000000ULL;
static const uint64_t DEFER_CAP = 20000000ULL;
static const uint64_t BOX_B = 10000000000000000ULL; // 10^16
static const uint64_t PRIME_OPT_LIM = 5000ULL;
static const int64_t LOG_SCALE = 1000000000000LL; // 10^12

static vector<uint32_t> spf;
static vector<uint32_t> primes_list;
struct OddPP { uint64_t c; uint32_t p; int e; };
static vector<OddPP> odd_pps;

struct OddFac { uint64_t q; int v; };
struct PrimeOpt {
    uint64_t c;
    int dv3;
    int64_t w_ub;
    int nf;
    OddFac facs[8];
};
static vector<pair<uint32_t, vector<PrimeOpt>>> prime_opts;
struct FastOpt { uint64_t p, c; int64_t w_ub; };
static vector<FastOpt> fast_v3_0, fast_v3_1;

static mpz_class Z_LOG_SCALE;
static mpq_class LN2_LB, LN3_2_LB;
static vector<int64_t> w_ub_tbl;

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
    __int128 Ylo = Yz.get_si(), Yhi = Ylo + 1;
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

static inline uint64_t mul_mod64(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t)((__uint128_t)a * b % m); }
static uint64_t pow_mod64(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (d) { if (d & 1) r = mul_mod64(r, a, m); a = mul_mod64(a, a, m); d >>= 1; }
    return r;
}
static bool is_prime64(uint64_t n) {
    if (n <= SPF_LIMIT) return n >= 2 && spf[n] == n;
    if (n % 2 == 0 || n % 3 == 0 || n % 5 == 0) return false;
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) { x = mul_mod64(x, x, n); if (x == n - 1) { comp = false; break; } }
        if (comp) return false;
    }
    return true;
}
static uint64_t pollard_rho64(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    for (uint64_t c = 1;; ++c) {
        uint64_t x = 2, y = 2, d = 1;
        auto f = [&](uint64_t v) { return (mul_mod64(v, v, n) + c) % n; };
        while (d == 1) { x = f(x); y = f(f(y)); uint64_t diff = x > y ? x - y : y - x; d = std::gcd(diff, n); }
        if (d != n) return d;
    }
}
static void factor64(uint64_t n, map<uint64_t, int>& out) {
    if (n <= 1) return;
    if (n <= SPF_LIMIT) {
        while (n > 1) { uint32_t p = spf[n]; int cnt = 0; while (n % p == 0) { n /= p; cnt++; } out[p] += cnt; }
        return;
    }
    if (is_prime64(n)) { out[n] += 1; return; }
    uint64_t d = pollard_rho64(n);
    factor64(d, out); factor64(n / d, out);
}
static void factor64_fast(uint64_t n, vector<pair<uint64_t, int>>& out) {
    out.clear();
    if (n <= 1) return;
    if (n <= SPF_LIMIT) {
        while (n > 1) { uint32_t p = spf[n]; int cnt = 0; while (n % p == 0) { n /= p; cnt++; } out.push_back({p, cnt}); }
        return;
    }
    map<uint64_t, int> m; factor64(n, m);
    for (auto& kv : m) out.push_back(kv);
}
static mpz_class pollard_rho_mpz(const mpz_class& n) {
    if (n % 2 == 0) return 2;
    for (unsigned long c = 1;; ++c) {
        mpz_class x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (x * x + c) % n; y = (y * y + c) % n; y = (y * y + c) % n;
            mpz_class diff = x > y ? x - y : y - x;
            mpz_gcd(d.get_mpz_t(), diff.get_mpz_t(), n.get_mpz_t());
        }
        if (d != n) return d;
    }
}
static void factor_mpz(const mpz_class& n_in, map<mpz_class, int>& out) {
    if (n_in <= 1) return;
    if (n_in.fits_ulong_p()) {
        map<uint64_t, int> f64; factor64(n_in.get_ui(), f64);
        for (auto& kv : f64) out[mpz_class((unsigned long)kv.first)] += kv.second;
        return;
    }
    mpz_class n = n_in;
    for (uint32_t p : primes_list) {
        if (p > 10000) break;
        if (n % p == 0) { int c = 0; while (n % p == 0) { n /= p; c++; } out[mpz_class(p)] += c; }
    }
    while (n % 2 == 0) { n /= 2; out[2] += 1; }
    if (n <= 1) return;
    if (mpz_probab_prime_p(n.get_mpz_t(), 40) > 0) { out[n] += 1; return; }
    mpz_class d = pollard_rho_mpz(n);
    factor_mpz(d, out); factor_mpz(n / d, out);
}
[[maybe_unused]] static bool is_prime_power64(uint64_t n, uint64_t& p_out, int& e_out) {
    if (n < 3 || (n & 1ULL) == 0) return false;
    if (n <= SPF_LIMIT) {
        uint32_t p = spf[n]; int e = 0;
        while (n % p == 0) { n /= p; e++; }
        if (n == 1) { p_out = p; e_out = e; return true; }
        return false;
    }
    if (n % 3 == 0) {
        int e = 0; while (n % 3 == 0) { n /= 3; e++; }
        if (n == 1) { p_out = 3; e_out = e; return true; }
        return false;
    }
    if (is_prime64(n)) { p_out = n; e_out = 1; return true; }
    for (int k = 2; k <= 60; ++k) {
        double r_d = (k == 2) ? sqrt((double)n) : (k == 3 ? cbrt((double)n) : pow((double)n, 1.0 / k));
        if (r_d < 2.5) break;
        uint64_t r0 = (uint64_t)max(2.0, floor(r_d) - 2), r1 = (uint64_t)ceil(r_d) + 2;
        for (uint64_t r = r0; r <= r1; ++r) {
            if (r < 3 || (r & 1ULL) == 0) continue;
            __uint128_t pw = 1; bool ok = true;
            for (int i = 0; i < k; ++i) { if (pw > (__uint128_t)n / r) { ok = false; break; } pw *= r; }
            if (ok && (uint64_t)pw == n) { if (is_prime64(r)) { p_out = r; e_out = k; return true; } return false; }
        }
    }
    return false;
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
            for (uint64_t j = i * i; j <= SPF_LIMIT; j += i) if (spf[j] == 0) spf[j] = (uint32_t)i;
        }
    }
    LN2_LB = 0; LN3_2_LB = 0;
    for (int k = 1; k <= 50; ++k) { if (k & 1) LN2_LB += mpq_class(1, k); else LN2_LB -= mpq_class(1, k); }
    { mpq_class xp(1,2); for (int k=1;k<=40;++k){ if(k&1) LN3_2_LB+=xp/k; else LN3_2_LB-=xp/k; xp*=mpq_class(1,2);} }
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
                PrimeOpt po; po.c = c; po.dv3 = dv3; po.w_ub = exact_log1p_inv_ub(c); po.nf = (int)tmpf.size();
                for (int fi = 0; fi < po.nf; ++fi) po.facs[fi] = {tmpf[fi].first, tmpf[fi].second};
                opts.push_back(po);
            }
        }
        if (!opts.empty()) prime_opts.push_back({p, std::move(opts)});
    }
    for (uint32_t p : primes_list) {
        if (p < 5) continue;
        __uint128_t pw = p;
        for (int e = 1; pw <= SPF_LIMIT; ++e, pw *= p) odd_pps.push_back({(uint64_t)pw, p, e});
    }
    sort(odd_pps.begin(), odd_pps.end(), [](const OddPP& a, const OddPP& b){ return a.c < b.c; });
    for (auto& po : prime_opts) {
        uint64_t p = po.first;
        for (auto& opt : po.second) {
            if (opt.c > PRIME_OPT_LIM) break;
            if (opt.dv3 == 0) fast_v3_0.push_back({p, opt.c, opt.w_ub});
            else if (opt.dv3 == 1) fast_v3_1.push_back({p, opt.c, opt.w_ub});
        }
    }
    sort(fast_v3_0.begin(), fast_v3_0.end(), [](const FastOpt& a, const FastOpt& b){ return a.w_ub > b.w_ub; });
    sort(fast_v3_1.begin(), fast_v3_1.end(), [](const FastOpt& a, const FastOpt& b){ return a.w_ub > b.w_ub; });
}

struct DeferredPrime { uint64_t p = 0; int me = 0; uint64_t cap = 0; };
struct OmegaState {
    uint64_t used_p[24]; int n_used = 0; uint64_t used_bloom = 0;
    uint64_t sup_p[24]; int sup_v[24]; int n_sup = 0; uint64_t sup_bloom = 0;
    uint64_t req_p[24]; int req_v[24]; int n_req = 0; uint64_t req_bloom = 0;
    DeferredPrime def[16]; int n_def = 0; uint64_t def_bloom = 0;
    pair<uint64_t, int> chosen[24]; int n_chosen = 0;

    static inline uint64_t bit(uint64_t q) { return 1ULL << ((q >> 1) & 63); }
    bool has_used(uint64_t q) const {
        if ((used_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_used; ++i) if (used_p[i] == q) return true;
        return false;
    }
    void add_used(uint64_t q) { if (!has_used(q)) { used_p[n_used++] = q; used_bloom |= bit(q); } }
    bool has_def(uint64_t q) const {
        if ((def_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_def; ++i) if (def[i].p == q) return true;
        return false;
    }
    void add_def(uint64_t q, int me, uint64_t cap) { def[n_def++] = {q, me, cap}; def_bloom |= bit(q); }
    int get_sup(uint64_t q) const {
        if ((sup_bloom & bit(q)) == 0) return 0;
        for (int i = 0; i < n_sup; ++i) if (sup_p[i] == q) return sup_v[i];
        return 0;
    }
    void set_sup(uint64_t q, int v) {
        if (sup_bloom & bit(q)) { for (int i = 0; i < n_sup; ++i) if (sup_p[i] == q) { sup_v[i] = v; return; } }
        sup_p[n_sup] = q; sup_v[n_sup] = v; n_sup++; sup_bloom |= bit(q);
    }
    void add_sup(uint64_t q, int dv) { set_sup(q, get_sup(q) + dv); }
    bool has_req(uint64_t q) const {
        if ((req_bloom & bit(q)) == 0) return false;
        for (int i = 0; i < n_req; ++i) if (req_p[i] == q && req_v[i] > 0) return true;
        return false;
    }
    void add_req(uint64_t q, int dv) {
        if (req_bloom & bit(q)) { for (int i = 0; i < n_req; ++i) if (req_p[i] == q) { req_v[i] += dv; return; } }
        req_p[n_req] = q; req_v[n_req] = dv; n_req++; req_bloom |= bit(q);
    }
    void erase_req(uint64_t q) {
        for (int i = 0; i < n_req; ++i) if (req_p[i] == q) { req_p[i] = req_p[n_req - 1]; req_v[i] = req_v[n_req - 1]; n_req--; break; }
        req_bloom = 0; for (int i = 0; i < n_req; ++i) req_bloom |= bit(req_p[i]);
    }
};

// Min valid power >= max(p^me, cap+1, floor_c) compatible with v3_rem, used/sup, and new_primes <= k_active_rem


static inline bool is_prime_fast(uint64_t n) {
    if (n <= SPF_LIMIT) return n >= 2 && spf[n] == n;
    return is_prime64(n);
}
static inline bool is_pp_fast(uint64_t n, uint64_t& p_out, int& e_out) {
    if (n <= SPF_LIMIT) {
        if (n < 3) return false;
        uint32_t p = spf[n];
        uint64_t x = n; int e = 0;
        while (x % p == 0) { x /= p; e++; }
        if (x == 1) { p_out = p; e_out = e; return true; }
        return false;
    }
    return is_prime_power64(n, p_out, e_out);
}

struct PowCacheEntry {
    uint64_t pw = 0;
    int dv3 = 0;
    vector<pair<uint64_t, int>> facs;
};
struct PowCacheList {
    uint64_t p = 0;
    uint64_t next_pw = 0; // 0 means exhausted > 1e18
    vector<PowCacheEntry> ents;
};
static thread_local unordered_map<uint64_t, PowCacheList> g_pow_cache;
static const PowCacheEntry* get_pow_entry(uint64_t p, size_t idx) {
    auto& lst = g_pow_cache[p];
    if (lst.p == 0) {
        lst.p = p;
        lst.next_pw = p;
    }
    while (lst.ents.size() <= idx && lst.next_pw > 0) {
        uint64_t c = lst.next_pw;
        uint64_t t = c + 1;
        t >>= __builtin_ctzll(t);
        int dv3 = 0; while (t % 3 == 0) { t /= 3; dv3++; }
        PowCacheEntry ent; ent.pw = c; ent.dv3 = dv3;
        factor64_fast(t, ent.facs);
        lst.ents.push_back(move(ent));
        if (lst.next_pw > 1000000000000000000ULL / p) lst.next_pw = 0;
        else lst.next_pw *= p;
    }
    if (idx < lst.ents.size()) return &lst.ents[idx];
    return nullptr;
}

static mpz_class real_def_min_c(uint64_t p, int me, uint64_t cap, const mpz_class& floor_c, int v3_rem,
                                int k_active_rem, const OmegaState& st) {
    mpz_class cap1(cap + 1);
    mpz_class lb = (cap1 > floor_c ? cap1 : floor_c);
    mpz_class pw_lb = 1;
    for (int e = 0; e < me; ++e) pw_lb *= (unsigned long)p;
    if (pw_lb > lb) lb = pw_lb;
    uint64_t lb64 = lb.fits_ulong_p() ? lb.get_ui() : UINT64_MAX;

    for (size_t idx = (size_t)max(0, me - 1); ; ++idx) {
        const PowCacheEntry* ep = get_pow_entry(p, idx);
        if (!ep) break;
        const auto& ent = *ep;
        if (ent.pw < lb64) continue;
        if (v3_rem >= 0 && ent.dv3 > v3_rem) continue;
        bool ok = true; int new_cnt = 0;
        for (const auto& kv : ent.facs) {
            uint64_t q = kv.first;
            if (st.has_def(q)) continue;
            if (st.has_used(q)) {
                if (kv.second > st.get_sup(q)) { ok = false; break; }
            } else {
                new_cnt++;
                if (new_cnt > k_active_rem) { ok = false; break; }
            }
        }
        if (ok) return mpz_class((unsigned long)ent.pw);
    }
    mpz_class pw = pw_lb;
    while (pw < lb || pw <= mpz_class("1000000000000000000")) pw *= (unsigned long)p;
    return pw;
}


static void gen_smooth_candidates(uint64_t lo_c, uint64_t hi_c, const uint64_t* allowed_p, int n_allow,
                                  const OmegaState& st, int v3_rem, vector<OddPP>& out) {
    out.clear();
    if (lo_c > hi_c) return;
    uint64_t lim = (hi_c == UINT64_MAX) ? UINT64_MAX : hi_c + 1;

    // Generate all odd smooth multiples b of primes in sup (<= sup[q]) and v3 <= v3_rem and arbitrary powers of allowed_p!
    vector<uint64_t> bases = {1ULL};
    for (int i = 0; i < st.n_sup; ++i) {
        uint64_t q = st.sup_p[i];
        int vq = st.sup_v[i];
        if (q <= 3 || vq <= 0 || st.has_def(q)) continue;
        size_t sz = bases.size();
        for (size_t bi = 0; bi < sz; ++bi) {
            __uint128_t pw = bases[bi];
            for (int e = 1; e <= vq; ++e) {
                pw *= q;
                if (pw > lim) break;
                bases.push_back((uint64_t)pw);
            }
        }
    }
    if (v3_rem != 0) {
        int max3 = (v3_rem < 0) ? 40 : v3_rem;
        size_t sz = bases.size();
        for (size_t bi = 0; bi < sz; ++bi) {
            __uint128_t pw = bases[bi];
            for (int e = 1; e <= max3; ++e) {
                pw *= 3ULL;
                if (pw > lim) break;
                bases.push_back((uint64_t)pw);
            }
        }
    }
    for (int ai = 0; ai < n_allow; ++ai) {
        uint64_t q = allowed_p[ai];
        if (q <= 3) continue;
        size_t sz = bases.size();
        for (size_t bi = 0; bi < sz; ++bi) {
            __uint128_t pw = bases[bi];
            while (true) {
                pw *= q;
                if (pw > lim) break;
                bases.push_back((uint64_t)pw);
            }
        }
    }
    vector<uint64_t> cs;
    for (uint64_t b : bases) {
        __uint128_t x = (__uint128_t)b * 2ULL;
        while (x <= lim) {
            uint64_t c = (uint64_t)x - 1ULL;
            if (c >= lo_c && c <= hi_c) cs.push_back(c);
            x <<= 1;
        }
    }
    sort(cs.begin(), cs.end());
    cs.erase(unique(cs.begin(), cs.end()), cs.end());
    for (uint64_t c : cs) {
        uint64_t p = 0; int e = 0;
        if (is_prime_power64(c, p, e)) out.push_back({c, (uint32_t)p, e});
    }
}


struct WorkTask {
    OmegaState st;
    mpq_class cur_prod;
    int s_v2, v3_rem;
    bool is_even_a;
    uint64_t min_p;
    int fixed_a;
    bool have_gt16;
};

struct OmegaSolver {
    int r_target;       // odd prime power count = omega - 1
    int a_min;          // e.g. 14 or 16
    int fixed_a = 0;
    mpq_class target_min; // 2^(a_min+1) / (2^a_min + 1)
    mpq_class target_max; // 2
    uint64_t nodes = 0, hit_limit = 0, leaf_unres = 0, max_nodes = 10000000ULL;
    vector<string> solutions, unres_samples;
    vector<WorkTask>* collect_tasks = nullptr;

    // 2D DP over (slots_used <= k_active, v3_used <= v3_rem) for target_min!
    bool sound_log_ub_ge(int64_t need_w, int k_active, const pair<uint64_t,int>* active_req, int n_act,
                         const OmegaState& st, int v3_rem, uint64_t min_p, uint64_t forbid_div_q = 0) {
        if (k_active < 0 || n_act > k_active) return false;
        if (k_active == 0) return n_act == 0 && 0 >= need_w;
        if (forbid_div_q == 0 && min_p > 3 && n_act == 0 && (int64_t)k_active * exact_log1p_inv_ub(min_p) < need_w) return false;
        if (forbid_div_q == 0 && n_act == 0 && min_p > 1000000ULL) {
            return (int64_t)k_active * exact_log1p_inv_ub(max<uint64_t>(PRIME_OPT_LIM + 1, min_p)) >= need_w;
        }

        bool use_v3 = (v3_rem >= 0 && v3_rem <= 4);
        int V3 = use_v3 ? v3_rem : 0;
        int K = min(k_active, 24);
        int64_t dp[26][6], ndp[26][6];
        for (int i = 0; i <= K; ++i) for (int j = 0; j <= V3; ++j) dp[i][j] = -1;
        dp[0][0] = 0;
        int k_cur = 0;

        for (int ai = 0; ai < n_act; ++ai) {
            uint64_t r = active_req[ai].first;
            int me = active_req[ai].second;
            if (r == 5 && min_p > 5 && me < 2) me = 2;
            struct ReqOpt { int dv3; int64_t w_ub; };
            ReqOpt opts_arr[8]; int n_opts = 0; bool seen[6] = {};
            for (size_t idx = (size_t)max(0, me - 1); ; ++idx) {
                const PowCacheEntry* ep = get_pow_entry(r, idx);
                if (!ep) break;
                const auto& ent = *ep;
                int kv3 = use_v3 ? ent.dv3 : 0;
                if (!use_v3 || ent.dv3 <= V3) {
                    if (!seen[kv3]) {
                        bool compat = true;
                        int new_cnt = 0;
                        for (const auto& fv : ent.facs) {
                            uint64_t q = fv.first;
                            if (forbid_div_q && q == forbid_div_q) { compat = false; break; }
                            if (st.has_def(q)) continue;
                            if (st.has_used(q)) {
                                if (fv.second > st.get_sup(q)) { compat = false; break; }
                            } else if (!st.has_req(q)) {
                                new_cnt++;
                                if (1 + new_cnt > K) { compat = false; break; }
                            }
                        }
                        if (compat && n_opts < 8) {
                            seen[kv3] = true;
                            opts_arr[n_opts++] = {kv3, exact_log1p_inv_ub(ent.pw)};
                            if (kv3 == 0) break;
                        }
                    }
                }
            }
            if (n_opts == 0) {
                if (forbid_div_q) return false;
                opts_arr[n_opts++] = {0, 1};
            }
            int next_k = k_cur + 1;
            if (next_k > K) return false;
            for (int i = 0; i <= next_k; ++i) for (int j = 0; j <= V3; ++j) ndp[i][j] = -1;
            for (int k = 0; k <= k_cur; ++k) {
                for (int v3 = 0; v3 <= V3; ++v3) {
                    if (dp[k][v3] < 0) continue;
                    for (int oi = 0; oi < n_opts; ++oi) {
                        int nv3 = v3 + opts_arr[oi].dv3;
                        if (nv3 <= V3) ndp[k + 1][nv3] = max(ndp[k + 1][nv3], dp[k][v3] + opts_arr[oi].w_ub);
                    }
                }
            }
            k_cur = next_k;
            for (int i = 0; i <= k_cur; ++i) for (int j = 0; j <= V3; ++j) dp[i][j] = ndp[i][j];
        }

        int rem_free = K - n_act;
        if (rem_free == 0) {
            int64_t best = -1;
            for (int v3 = 0; v3 <= V3; ++v3) best = max(best, dp[n_act][v3]);
            return best >= need_w;
        }
        if (v3_rem == 0) {
            int64_t base_w = dp[n_act][0];
            if (base_w < 0) return false;
            // Scan prime_opts in increasing p order; first compatible dv3==0 option per prime is optimal for that prime (except if c_opt is slightly larger than min_p, wait: prime_opts is sorted by p, NOT by opt.c!)
            // Wait: if opt.c is p^1, p^1 is sorted by p! Only higher powers p^e (e>=2) have c > p!
            // To be 100% sound even when p^e (e>=2) is out of order with p'>p:
            // Only stop early at next_p >= min_p when ALL p' >= next_p have c >= next_p (ALWAYS true since c >= p' >= next_p!!)!
            // WAIT: when a prime p < min_p uses p^e >= min_p, its c >= min_p could be LARGER than some p2 >= min_p!
            // So collect compatible weights: track best ones in a tiny min-heap or collect into an array and check tail against p!
            int64_t extra_w[32]; int n_ex = 0;
            int64_t big_pow_w = exact_log1p_inv_ub(max<uint64_t>(1000001ULL, min_p));
            int64_t tail_w = exact_log1p_inv_ub(max<uint64_t>(PRIME_OPT_LIM + 1, min_p));
            for (const auto& po : prime_opts) {
                uint64_t p = po.first;
                if (forbid_div_q == 0 && n_ex == rem_free) {
                    int64_t cur_tot = base_w;
                    for (int i = 0; i < rem_free; ++i) cur_tot += extra_w[i];
                    if (cur_tot >= need_w) return true;
                    uint64_t tp = max<uint64_t>(p, min_p);
                    int64_t tw = max(exact_log1p_inv_ub(tp), big_pow_w);
                    if (tw <= extra_w[rem_free - 1]) return false;
                }
                if (forbid_div_q == 0 && p >= min_p) {
                    int64_t tw = max(exact_log1p_inv_ub(p), big_pow_w);
                    int64_t ub_now = base_w;
                    for (int i = 0; i < rem_free; ++i) {
                        ub_now += (i < n_ex && extra_w[i] > tw) ? extra_w[i] : tw;
                    }
                    if (ub_now < need_w) return false;
                }
                if (po.second.back().c < min_p) continue;
                if (st.has_used(p) || st.has_req(p)) continue;
                int64_t w_best = -1;
                for (const auto& opt : po.second) {
                    if (opt.c < min_p || opt.dv3 != 0) continue;
                    bool compat = true; int new_cnt = 0;
                    for (int fi = 0; fi < opt.nf; ++fi) {
                        uint64_t q = opt.facs[fi].q;
                        if (forbid_div_q && q == forbid_div_q) { compat = false; break; }
                        if (st.has_def(q)) continue;
                        if (st.has_used(q)) {
                            if (opt.facs[fi].v > st.get_sup(q)) { compat = false; break; }
                        } else if (!st.has_req(q)) {
                            new_cnt++;
                            if (1 + new_cnt > K) { compat = false; break; }
                        }
                    }
                    if (compat) { w_best = opt.w_ub; break; }
                }
                if (w_best >= 0) {
                    if (n_ex < rem_free) {
                        extra_w[n_ex++] = w_best;
                        for (int i = n_ex - 1; i > 0 && extra_w[i] > extra_w[i - 1]; --i) swap(extra_w[i], extra_w[i - 1]);
                    } else if (w_best > extra_w[rem_free - 1]) {
                        extra_w[rem_free - 1] = w_best;
                        for (int i = rem_free - 1; i > 0 && extra_w[i] > extra_w[i - 1]; --i) swap(extra_w[i], extra_w[i - 1]);
                    }
                }
            }
            int64_t tot = base_w;
            for (int i = 0; i < rem_free; ++i) {
                tot += (i < n_ex && extra_w[i] > tail_w) ? extra_w[i] : tail_w;
            }
            return tot >= need_w;
        }
        if (forbid_div_q == 0 && (v3_rem == 0 || v3_rem == 1)) {
            int64_t tail_w_f = exact_log1p_inv_ub(max<uint64_t>(PRIME_OPT_LIM + 1, min_p));
            int64_t s0 = 0, s0_m1 = 0; int cnt0 = 0;
            uint64_t seen_fp[32];
            for (size_t idx = 0; idx < fast_v3_0.size() && cnt0 < rem_free; ++idx) {
                const auto& fo = fast_v3_0[idx];
                if (fo.w_ub <= tail_w_f) break;
                if (fo.c < min_p || st.has_used(fo.p) || st.has_req(fo.p)) continue;
                bool dup = false;
                for (int si = 0; si < cnt0; ++si) if (seen_fp[si] == fo.p) { dup = true; break; }
                if (dup) continue;
                seen_fp[cnt0] = fo.p;
                s0 += fo.w_ub;
                cnt0++;
                if (cnt0 < rem_free) s0_m1 = s0;
            }
            if (cnt0 < rem_free) {
                s0 += (int64_t)(rem_free - cnt0) * tail_w_f;
                if (cnt0 < rem_free - 1) s0_m1 += (int64_t)(rem_free - 1 - cnt0) * tail_w_f;
            }
            if (v3_rem == 0) {
                if (dp[n_act][0] < 0 || dp[n_act][0] + s0 < need_w) return false;
            } else {
                int64_t ub = -1;
                if (dp[n_act][1] >= 0) ub = max(ub, dp[n_act][1] + s0);
                if (dp[n_act][0] >= 0) {
                    int64_t best1 = exact_log1p_inv_ub(max<uint64_t>(PRIME_OPT_LIM + 1, min_p));
                    for (size_t idx = 0; idx < fast_v3_1.size(); ++idx) {
                        const auto& fo = fast_v3_1[idx];
                        if (fo.c < min_p || st.has_used(fo.p) || st.has_req(fo.p)) continue;
                        if (fo.w_ub > best1) best1 = fo.w_ub;
                        break;
                    }
                    ub = max(ub, dp[n_act][0] + max(s0, s0_m1 + best1));
                }
                if (ub < need_w) return false;
            }
        }

        auto eval_ub = [&](uint64_t next_p) -> int64_t {
            uint64_t tp = max<uint64_t>(next_p, min_p);
            int64_t tw = exact_log1p_inv_ub(tp);
            int64_t best = -1;
            for (int k = 0; k <= k_cur; ++k) {
                int64_t tail = (int64_t)(K - k) * tw;
                for (int v3 = 0; v3 <= V3; ++v3) if (dp[k][v3] >= 0) best = max(best, dp[k][v3] + tail);
            }
            return best;
        };
        if (eval_ub(5) < need_w) return false;

        if (min_p <= 1000000ULL) {
            uint64_t cuts[6] = {19ULL, 43ULL, 97ULL, 200ULL, 450ULL, PRIME_OPT_LIM};
            int ci = 0;
            for (auto& po : prime_opts) {
                uint64_t p = po.first;
                while (ci < 5 && p > cuts[ci]) {
                    if (eval_ub(p) < need_w) return false;
                    ci++;
                }
                if (po.second.back().c < min_p) continue;
                if (st.has_used(p) || st.has_req(p)) continue;
                struct BO { int dv3; int64_t w_ub; };
                BO best_opts[6]; int nb = 0; bool seen_po[6] = {};
                for (auto& opt : po.second) {
                    if (opt.c < min_p) continue;
                    int kv3 = use_v3 ? opt.dv3 : 0;
                    if (use_v3 && opt.dv3 > V3) continue;
                    if (seen_po[kv3]) continue;
                    bool compat = true;
                    int new_cnt = 0;
                    for (int fi = 0; fi < opt.nf; ++fi) {
                        uint64_t q = opt.facs[fi].q;
                        if (forbid_div_q && q == forbid_div_q) { compat = false; break; }
                        if (st.has_def(q)) continue;
                        if (st.has_used(q)) {
                            if (opt.facs[fi].v > st.get_sup(q)) { compat = false; break; }
                        } else if (!st.has_req(q)) {
                            new_cnt++;
                            if (1 + new_cnt > K) { compat = false; break; }
                        }
                    }
                    if (!compat) continue;
                    seen_po[kv3] = true;
                    best_opts[nb++] = {kv3, opt.w_ub};
                    if (kv3 == 0) break;
                }
                if (nb == 0) continue;
                int new_k = min(K, k_cur + 1);
                for (int k = k_cur; k >= 0; --k) {
                    if (k + 1 > K) continue;
                    for (int v3 = V3; v3 >= 0; --v3) {
                        int64_t cur = dp[k][v3];
                        if (cur < 0) continue;
                        for (int bi = 0; bi < nb; ++bi) {
                            int nv3 = v3 + best_opts[bi].dv3;
                            if (nv3 <= V3) dp[k + 1][nv3] = max(dp[k + 1][nv3], cur + best_opts[bi].w_ub);
                        }
                    }
                }
                k_cur = new_k;
            }
        }
        return eval_ub(PRIME_OPT_LIM + 1) >= need_w;
    }

    // Solve exact 1 remaining slot over a == fixed_a (if fixed_a > 0) or ALL a >= a_min!
    void solve_exact_1_slot(const OmegaState& st, const mpq_class& cur_prod, int s_v2, int v3_rem,
                            bool is_even_a, uint64_t min_c, uint64_t p_forced, int me_forced, bool have_gt16 = true) {
        if (cur_prod >= target_max) return;
        int a_lo = (fixed_a > 0) ? fixed_a : max(a_min, s_v2);
        int a_hi = (fixed_a > 0) ? fixed_a : 300;
        int a_step = (fixed_a == 0 && v3_rem >= 0) ? 2 : 1;
        int a = a_lo;
        if (fixed_a == 0 && v3_rem >= 0 && (a % 2 == 0) != is_even_a) a++;
        if (fixed_a > 0 && !have_gt16 && min_c <= BOX_B) min_c = BOX_B + 1;
        while (a <= a_hi) {
            mpz_class p2a = 1; p2a <<= a;
            mpq_class rhs(p2a << 1, p2a + 1);
            int req_dv2 = a + 1 - s_v2;
            if (req_dv2 >= 1) {
                if (req_dv2 >= 2) {
                    mpz_class p2d = 1; p2d <<= req_dv2;
                    if (cur_prod * mpq_class(p2d, p2d - 1) < rhs && rhs > cur_prod) break;
                }
                if (rhs > cur_prod) {
                    mpq_class cf = cur_prod / (rhs - cur_prod);
                    if (cf.get_den() == 1) {
                        mpz_class cr = cf.get_num();
                        if (cr % 2 == 1 && cr >= mpz_class((unsigned long)min_c)) {
                            // Factor cr (must be prime power p^e)
                            map<mpz_class, int> fcr; factor_mpz(cr, fcr);
                            if (fcr.size() == 1 && fcr.begin()->first.fits_ulong_p()) {
                                uint64_t pr = fcr.begin()->first.get_ui();
                                int er = fcr.begin()->second;
                                if (((p_forced == 0 && !st.has_used(pr)) || (p_forced > 0 && pr == p_forced && er >= me_forced))) {
                                    // Check exact All-Prime Balance: (2^a + 1) * prod_chosen p_i^{v_{p_i}(c_j+1)}?
                                    // Equivalently: factor(2^a+1) + sum_{j} factor(c_j+1) == chosen exponents!
                                    map<mpz_class, int> fc1; factor_mpz(cr + 1, fc1);
                                    int dv2_r = fc1.count(2) ? fc1[2] : 0; fc1.erase(2);
                                    int dv3_r = fc1.count(3) ? fc1[3] : 0; fc1.erase(3);
                                    if (dv2_r == req_dv2 && (v3_rem < 0 || dv3_r <= v3_rem)) {
                                        map<mpz_class, int> f2a; factor_mpz(p2a + 1, f2a);
                                        f2a.erase(2);
                                        int v3_2a = f2a.count(3) ? f2a[3] : 0; f2a.erase(3);
                                        // Check 3 (fixed_a>0 already subtracted v3_2a from v3_rem at root; v3_rem<0 computes exact chosen dv3 sum):
                                        bool ok3 = false;
                                        if (v3_rem >= 0) {
                                            if (fixed_a > 0) ok3 = (v3_rem == dv3_r);
                                            else ok3 = ((is_even_a ? v3_rem - dv3_r : v3_rem + 1 - dv3_r) == v3_2a);
                                        } else {
                                            if (pr == 3) {
                                                int sum_dv3_ch = 0;
                                                for (int ci = 0; ci < st.n_chosen; ++ci) {
                                                    mpz_class pw(1);
                                                    for (int ei = 0; ei < st.chosen[ci].second; ++ei) pw *= mpz_class((unsigned long)st.chosen[ci].first);
                                                    pw += 1;
                                                    while (pw % 3 == 0) { pw /= 3; sum_dv3_ch++; }
                                                }
                                                ok3 = (er == sum_dv3_ch + dv3_r + v3_2a);
                                            } else ok3 = true;
                                        }
                                        if (ok3) {
                                            // Check all other primes >= 5:
                                            bool ok = true;
                                            for (auto& kv : fc1) {
                                                if (!kv.first.fits_ulong_p()) { ok = false; break; }
                                                uint64_t q = kv.first.get_ui();
                                                if (!st.has_used(q)) { ok = false; break; }
                                            }
                                            if (fixed_a == 0) {
                                                for (auto& kv : f2a) {
                                                    if (!kv.first.fits_ulong_p()) { ok = false; break; }
                                                    uint64_t q = kv.first.get_ui();
                                                    if (q != pr && !st.has_used(q)) { ok = false; break; }
                                                }
                                            }
                                            if (ok) {
                                                for (int i = 0; i < st.n_sup; ++i) {
                                                    uint64_t q = st.sup_p[i]; if (q == 3) continue;
                                                    int avail = st.sup_v[i];
                                                    int need_c = fc1.count(mpz_class((unsigned long)q)) ? fc1[mpz_class((unsigned long)q)] : 0;
                                                    int need_2 = (fixed_a > 0) ? 0 : (f2a.count(mpz_class((unsigned long)q)) ? f2a[mpz_class((unsigned long)q)] : 0);
                                                    if (avail != need_c + need_2) { ok = false; break; }
                                                }
                                                int need_pr_2 = (fixed_a > 0) ? 0 : (f2a.count(mpz_class((unsigned long)pr)) ? f2a[mpz_class((unsigned long)pr)] : 0);
                                                if (ok && (p_forced > 0 ? (er - me_forced == need_pr_2) : (er == need_pr_2))) {
                                                    ostringstream oss;
                                                    oss << "a=" << a << " [";
                                                    for (int i = 0; i < st.n_chosen; ++i) oss << st.chosen[i].first << "^" << st.chosen[i].second << "*";
                                                    oss << pr << "^" << er << "]";
                                                    solutions.push_back(oss.str());
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            a += a_step;
        }
    }

    void dfs(const OmegaState& st, const mpq_class& cur_prod, int s_v2, int v3_rem, bool is_even_a, uint64_t min_p, bool have_gt16 = true) {
        if (nodes >= max_nodes) { hit_limit = 1; return; }
        nodes++; 
        if (cur_prod >= target_max) return;
        if (collect_tasks && (st.n_chosen + st.n_def >= (r_target >= 12 ? 7 : 5))) { collect_tasks->push_back({st, cur_prod, s_v2, v3_rem, is_even_a, min_p, fixed_a, have_gt16}); return; }
        int rem_slots = r_target - st.n_chosen;
        if (rem_slots <= 0) return;

        pair<uint64_t, int> active_req[24]; int n_act = 0;
        for (int i = 0; i < st.n_req; ++i) {
            if (!st.has_def(st.req_p[i])) active_req[n_act++] = {st.req_p[i], st.req_v[i]};
        }
        sort(active_req, active_req + n_act);

        if (rem_slots < st.n_def + n_act) return;
        int k_active = rem_slots - st.n_def;

        mpq_class def_ub(1);
        mpq_class def_ub_gt16(1);
        if (st.n_def > 0) {
            mpq_class gap = target_max - cur_prod; // > 0
            mpq_class fc_q = cur_prod / gap;
            mpz_class floor_c = fc_q.get_num() / fc_q.get_den() + 1;
            if (fixed_a > 0 && !have_gt16 && k_active == 0 && st.n_def == 1) {
                mpz_class b1(BOX_B + 1);
                if (floor_c < b1) floor_c = b1;
            }
            mpq_class mcs[20];
            mpq_class mcs16[20];
            bool need_gt16_split = (fixed_a > 0 && !have_gt16 && k_active == 0 && st.n_def >= 2);
            for (int i = 0; i < st.n_def; ++i) {
                mpz_class mc = real_def_min_c(st.def[i].p, st.def[i].me, st.def[i].cap, floor_c, v3_rem, k_active, st);
                mcs[i] = mpq_class(mc + 1, mc);
                def_ub *= mcs[i];
                if (need_gt16_split) {
                    mpz_class b1(BOX_B + 1);
                    mpz_class mc16 = mc >= b1 ? mc : real_def_min_c(st.def[i].p, st.def[i].me, max(st.def[i].cap, BOX_B), max(floor_c, b1), v3_rem, k_active, st);
                    mcs16[i] = mpq_class(mc16 + 1, mc16);
                }
            }
            if (need_gt16_split) {
                for (int j = 0; j < st.n_def; ++j) {
                    mpq_class alt = (def_ub / mcs[j]) * mcs16[j];
                    if (j == 0 || alt > def_ub_gt16) def_ub_gt16 = alt;
                }
                def_ub = def_ub_gt16;
            }
        }
        mpq_class prod_def = cur_prod * def_ub;


        auto split_first_def = [&](uint64_t max_mc_split = 100000000000000ULL) -> bool {
            if (st.n_def == 0) return false;
            int best_i = 0;
            uint64_t best_mc = UINT64_MAX;
            mpq_class gap_s = target_max - cur_prod;
            mpq_class fc_qs = cur_prod / gap_s;
            mpz_class floor_cs = fc_qs.get_num() / fc_qs.get_den() + 1;
            for (int i = 0; i < st.n_def; ++i) {
                mpz_class mc = real_def_min_c(st.def[i].p, st.def[i].me, st.def[i].cap, floor_cs, v3_rem, k_active, st);
                if (mc.fits_ulong_p() && mc.get_ui() < best_mc) {
                    best_mc = mc.get_ui();
                    best_i = i;
                }
            }
            if (best_mc == UINT64_MAX || best_mc > max_mc_split) return false;
            // Branch A: def[best_i] == best_mc
            {
                uint64_t c = best_mc, p = st.def[best_i].p;
                int me = st.def[best_i].me;
                int e = 0; uint64_t tmp = c; while (tmp % p == 0) { tmp /= p; e++; }
                uint64_t x = c + 1;
                int dv2 = __builtin_ctzll(x); x >>= dv2;
                int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                if (v3_rem < 0 || dv3 <= v3_rem) {
                    vector<pair<uint64_t, int>> f_arr; factor64_fast(x, f_arr);
                    mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                    if (np < target_max) {
                        OmegaState nst = st;
                        // remove def[best_i]
                        nst.def[best_i] = nst.def[nst.n_def - 1];
                        nst.n_def--;
                        nst.def_bloom = 0; for (int i = 0; i < nst.n_def; ++i) nst.def_bloom |= OmegaState::bit(nst.def[i].p);
                        bool ok = true;
                        for (auto& kv : f_arr) {
                            uint64_t q = kv.first; int vq = kv.second;
                            if (nst.has_def(q)) continue;
                            if (nst.has_used(q) || q == p) {
                                if (q == p) { if (e - me < vq) { ok = false; break; } }
                                else if (nst.get_sup(q) < vq) { ok = false; break; }
                                nst.add_sup(q, -vq);
                            } else {
                                nst.add_req(q, vq);
                            }
                        }
                        if (ok) {
                            nst.add_sup(p, e - me);
                            nst.chosen[nst.n_chosen++] = {p, e};
                            dfs(nst, np, s_v2 + dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), is_even_a, min_p, have_gt16 || (c > BOX_B));
                        }
                    }
                }
            }
            // Branch B: def[best_i] >= best_mc + 1
            {
                OmegaState nst = st;
                nst.def[best_i].cap = best_mc;
                dfs(nst, cur_prod, s_v2, v3_rem, is_even_a, min_p);
            }
            return true;
        };

        mpq_class t_eff = target_min;
        if (fixed_a == 0 && cur_prod >= t_eff) {
            mpq_class gap2 = target_max - cur_prod;
            mpq_class bound = mpq_class(2) / gap2;
            int ae = a_min;
            mpz_class p2a(1); p2a <<= ae;
            while (p2a + 1 <= bound.get_num() / bound.get_den()) { ae += 2; p2a <<= 2; }
            t_eff = mpq_class(p2a << 1, p2a + 1);
            while (t_eff <= cur_prod) { ae += 2; p2a <<= 2; t_eff = mpq_class(p2a << 1, p2a + 1); }
        }

        if (k_active == 0) {
            if (prod_def < t_eff) return;
            if (st.n_def == 1 && n_act == 0) { solve_exact_1_slot(st, cur_prod, s_v2, v3_rem, is_even_a, st.def[0].cap + 1, st.def[0].p, st.def[0].me, have_gt16); return; }
            if (st.n_def >= 2) {
                bool any_viable_a = false;
                if (fixed_a > 0) {
                    any_viable_a = (cur_prod < target_max && target_min <= prod_def);
                } else {
                    int ae = max(a_min, s_v2);
                    int ae_step = (v3_rem >= 0) ? 2 : 1;
                    if (v3_rem >= 0 && (ae % 2 == 0) != is_even_a) ae++;
                    while (ae <= 300) {
                        mpz_class p2a(1); p2a <<= ae;
                        mpq_class rhs(p2a << 1, p2a + 1);
                        if (rhs > prod_def) break;
                        if (rhs > cur_prod) {
                            map<mpz_class, int> f2a; factor_mpz(p2a + 1, f2a);
                            f2a.erase(2);
                            int v3_2a = f2a.count(3) ? f2a[3] : 0; f2a.erase(3);
                            bool a_ok = true;
                            if (v3_rem >= 0 && v3_2a > v3_rem) a_ok = false;
                            if (a_ok) {
                                for (const auto& kv : f2a) {
                                    if (!kv.first.fits_ulong_p()) { a_ok = false; break; }
                                    uint64_t q = kv.first.get_ui();
                                    if (!st.has_used(q)) { a_ok = false; break; }
                                    if (!st.has_def(q) && st.get_sup(q) < kv.second) { a_ok = false; break; }
                                }
                            }
                            if (a_ok) { any_viable_a = true; break; }
                        }
                        ae += ae_step;
                    }
                }
                if (!any_viable_a) return;
                if (split_first_def(1000000000000000000ULL)) return;
            }
            leaf_unres++;
            if (unres_samples.size() < 5) unres_samples.push_back("K_ACT0_DEF");
            return;
        }

        if (k_active == 1 && st.n_def == 0) {
            if (n_act <= 1) {
                solve_exact_1_slot(st, cur_prod, s_v2, v3_rem, is_even_a, min_p,
                                   n_act == 1 ? active_req[0].first : 0,
                                   n_act == 1 ? active_req[0].second : 0, have_gt16);
            }
            return;
        }
        int64_t need_w = exact_log_ratio_lb(t_eff, prod_def);
        if (fixed_a > 0 && !have_gt16 && st.n_def == 0) {
                bool ok_gt16 = false;
                if (k_active > n_act) {
                    if (sound_log_ub_ge(max<int64_t>(0, need_w - 1), k_active - 1, active_req, n_act, st, v3_rem, min_p)) ok_gt16 = true;
                }
                if (!ok_gt16 && n_act > 0) {
                    pair<uint64_t, int> sub_act[24];
                    for (int drop = 0; drop < n_act && !ok_gt16; ++drop) {
                        int sn = 0;
                        for (int j = 0; j < n_act; ++j) if (j != drop) sub_act[sn++] = active_req[j];
                        if (sound_log_ub_ge(max<int64_t>(0, need_w - 1), k_active - 1, sub_act, sn, st, v3_rem, min_p)) ok_gt16 = true;
                    }
                }
                if (!ok_gt16) return;
            } else {
                if (!sound_log_ub_ge(need_w, k_active, active_req, n_act, st, v3_rem, min_p)) return;
        }

        if (n_act > 0) {
            uint64_t p = active_req[0].first;
            int me = active_req[0].second;
            if (p == 5 && min_p > 5 && me < 2) me = 2;
            OmegaState st_wo = st;
            st_wo.erase_req(p);
            st_wo.add_used(p);

            OmegaState st_plus = st_wo;
            st_plus.add_def(p, me, DEFER_CAP);
            mpq_class gap_p = target_max - cur_prod;
            mpq_class fc_pq = cur_prod / gap_p;
            mpz_class floor_cp = fc_pq.get_num() / fc_pq.get_den() + 1;
            mpz_class mc_p = real_def_min_c(p, me, DEFER_CAP, floor_cp, v3_rem, k_active - 1, st_plus);
            mpq_class prod_def_p = prod_def * mpq_class(mc_p + 1, mc_p);
            int64_t need_w_p = exact_log_ratio_lb(t_eff, prod_def_p);
            bool can_large = (prod_def_p >= t_eff) || sound_log_ub_ge(need_w_p, k_active - 1, active_req + 1, n_act - 1, st_wo, v3_rem, min_p);

            uint64_t cap = DEFER_CAP;
            __uint128_t pw = 1;
            for (int e = 0; e < me; ++e) {
                if (pw > (__uint128_t)cap / p) { pw = 0; break; }
                pw *= p;
            }
            vector<pair<uint64_t, int>> tmpf;
            for (int e = me; pw > 0 && pw <= cap; ++e) {
                uint64_t c = (uint64_t)pw;
                uint64_t x = c + 1;
                int dv2 = __builtin_ctzll(x); x >>= dv2;
                int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                if (v3_rem < 0 || dv3 <= v3_rem) {
                    mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                    if (np < target_max) {
                        factor64_fast(x, tmpf);
                        bool ok = true;
                        OmegaState nst = st_wo;
                        for (auto& qv : tmpf) {
                            uint64_t q = qv.first; int vq = qv.second;
                            if (st.has_def(q)) continue;
                            if (st.has_used(q) || q == p) {
                                if (q == p) { if (e - me < vq) { ok = false; break; } }
                                else if (nst.get_sup(q) < vq) { ok = false; break; }
                                nst.add_sup(q, -vq);
                            } else {
                                nst.add_req(q, vq);
                            }
                        }
                        if (ok) {
                            nst.add_sup(p, e - me);
                            nst.chosen[nst.n_chosen++] = {p, e};
                            dfs(nst, np, s_v2 + dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), is_even_a, min_p, have_gt16 || (c > BOX_B));
                        }
                    }
                }
                if (pw > (__uint128_t)cap / p) break;
                pw *= p;
            }
            if (can_large) {
                st_wo.add_def(p, me, cap);
                dfs(st_wo, cur_prod, s_v2, v3_rem, is_even_a, min_p, have_gt16);
            }
            return;
        }

        // Fast exact smooth resolution when k_active == 1 (and n_act == 0, st.n_def >= 1)!
        if (k_active == 1 && st.n_def >= 1 && prod_def < t_eff) {
            uint64_t lo = min_p, hi = 100000000000000000ULL;
            if (lo <= hi && prod_def * mpq_class(mpz_class((unsigned long)(hi + 1)), mpz_class((unsigned long)hi)) < t_eff) {
                while (lo < hi) {
                    uint64_t mid = lo + (hi - lo + 1) / 2;
                    if (prod_def * mpq_class(mpz_class((unsigned long)(mid + 1)), mpz_class((unsigned long)mid)) >= t_eff) lo = mid;
                    else hi = mid - 1;
                }
                uint64_t c_hi_1 = lo;
                if (min_p <= c_hi_1) {
                    uint64_t allow[16];
                    for (int i = 0; i < st.n_def; ++i) allow[i] = st.def[i].p;
                    vector<OddPP> sm;
                    gen_smooth_candidates(min_p, c_hi_1, allow, st.n_def, st, v3_rem, sm);
                    for (const auto& cand : sm) {
                        uint64_t c = cand.c, p = cand.p; int e = cand.e;
                        if (st.has_used(p)) continue;
                        uint64_t x = c + 1;
                        int dv2 = __builtin_ctzll(x); x >>= dv2;
                        int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                        if (v3_rem >= 0 && dv3 > v3_rem) continue;
                        vector<pair<uint64_t, int>> f_arr; factor64_fast(x, f_arr);
                        bool ok = true;
                        for (auto& kv : f_arr) {
                            uint64_t q = kv.first; int vq = kv.second;
                            if (st.has_def(q)) continue;
                            if (st.has_used(q) || q == p) {
                                if (q == p) { if (e < vq) { ok = false; break; } }
                                else if (st.get_sup(q) < vq) { ok = false; break; }
                            } else { ok = false; break; }
                        }
                        if (!ok) continue;
                        mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                        if (np >= target_max) continue;
                        OmegaState nst = st;
                        for (auto& kv : f_arr) {
                            uint64_t q = kv.first; int vq = kv.second;
                            if (nst.has_def(q)) continue;
                            nst.add_sup(q, -vq);
                        }
                        nst.add_sup(p, e);
                        nst.chosen[nst.n_chosen++] = {p, e};
                        nst.add_used(p);
                        dfs(nst, np, s_v2 + dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), is_even_a, c + 1, have_gt16 || (c > BOX_B)); 
                    }
                }
                return;
            }
        }


        // Fast exact k_active == 2 solver when c_hi is large (> 15000 above c_lo, or >= SPF_LIMIT)!
        // Avoids scanning hundreds of thousands of odd_pps AND eliminates C_HI_GE_SPF at k_active == 2!
        if (k_active == 2 && prod_def < t_eff) {
            mpq_class _gap2 = target_max - cur_prod;
            mpq_class _clq2 = cur_prod / _gap2;
            mpz_class _clz2 = _clq2.get_num() / _clq2.get_den() + 1;
            uint64_t c_lo2 = max<uint64_t>(min_p, _clz2.fits_ulong_p() ? _clz2.get_ui() : 1000000000000000000ULL);
            // Compute true c_hi2 for k_active == 2: prod_def * ((c+1)/c)^2 >= t_eff
            uint64_t c_hi2 = 0;
            {
                // Estimate upper bound in double first (soundly padded up) then exact mpq binary search
                double g_est = mpq_class(t_eff - prod_def).get_d();
                uint64_t hi_est = (g_est > 1e-16) ? min<uint64_t>(1000000000000000ULL, (uint64_t)(4.5 / g_est) + 1000) : 1000000000000000ULL;
                if (hi_est < c_lo2) hi_est = c_lo2;
                mpq_class s_hi(hi_est + 1, hi_est);
                while (prod_def * s_hi * s_hi >= t_eff && hi_est < 1000000000000000ULL) {
                    hi_est *= 2;
                    s_hi = mpq_class(hi_est + 1, hi_est);
                }
                uint64_t lo_b = c_lo2, hi_b = hi_est;
                if (prod_def * mpq_class(lo_b + 1, lo_b) * mpq_class(lo_b + 1, lo_b) < t_eff) return;
                while (lo_b < hi_b) {
                    uint64_t mid = lo_b + (hi_b - lo_b + 1) / 2;
                    mpq_class sm(mid + 1, mid);
                    if (prod_def * sm * sm >= t_eff) lo_b = mid; else hi_b = mid - 1;
                }
                c_hi2 = lo_b;
            }
            if (c_lo2 > c_hi2) return;
            if (c_hi2 >= SPF_LIMIT || c_hi2 - c_lo2 > 100000ULL) {
                // Find exact c_1_G = max c_1 such that prod_def * (c_1 + 1)/c_1 >= t_eff (for small S correction)
                // Actually if (c_1_G - c_lo2) > 50000 and st.n_def > 0, split_first_def shrinks gap!
                uint64_t c_1_G = c_lo2;
                {
                    uint64_t lo_b = c_lo2, hi_b = c_hi2;
                    if (prod_def * mpq_class(lo_b + 1, lo_b) >= t_eff) {
                        while (lo_b < hi_b) {
                            uint64_t mid = lo_b + (hi_b - lo_b + 1) / 2;
                            if (prod_def * mpq_class(mid + 1, mid) >= t_eff) lo_b = mid; else hi_b = mid - 1;
                        }
                        c_1_G = lo_b;
                    }
                }
                if (c_1_G > c_lo2 + 5000ULL && st.n_def > 0) {
                    if (split_first_def() || split_first_def(1000000000000000000ULL)) return;
                }
                if (c_hi2 <= 200000000000ULL) { // up to 2e11 cleanly in uint64
                    // Collect candidates c_1 in [c_lo2, c_hi2] with nreq <= 1!
                    vector<OddPP> c1_list;
                    uint64_t allow[16];
                    for (int i = 0; i < st.n_def; ++i) allow[i] = st.def[i].p;
                    // Case 0: smooth over {2, 3, sup, def}
                    gen_smooth_candidates(c_lo2, c_hi2, allow, st.n_def, st, v3_rem, c1_list);

                    // Build all smooth S <= c_hi2 + 1 over {2, 3^{<=v3_rem}, sup, def}
                    uint64_t limS = c_hi2 + 1;
                    vector<uint64_t> S_list = {1ULL};
                    for (int i = 0; i < st.n_sup; ++i) {
                        uint64_t q = st.sup_p[i]; int vq = st.sup_v[i];
                        if (q <= 3 || vq <= 0 || st.has_def(q)) continue;
                        size_t sz = S_list.size();
                        for (size_t bi = 0; bi < sz; ++bi) {
                            __uint128_t pw = S_list[bi];
                            for (int e = 1; e <= vq; ++e) {
                                pw *= q; if (pw > limS) break;
                                S_list.push_back((uint64_t)pw);
                            }
                        }
                    }
                    if (v3_rem != 0) {
                        int max3 = (v3_rem < 0) ? 40 : v3_rem;
                        size_t sz = S_list.size();
                        for (size_t bi = 0; bi < sz; ++bi) {
                            __uint128_t pw = S_list[bi];
                            for (int e = 1; e <= max3; ++e) {
                                pw *= 3ULL; if (pw > limS) break;
                                S_list.push_back((uint64_t)pw);
                            }
                        }
                    }
                    for (int i = 0; i < st.n_def; ++i) {
                        uint64_t q = st.def[i].p; if (q <= 3) continue;
                        size_t sz = S_list.size();
                        for (size_t bi = 0; bi < sz; ++bi) {
                            __uint128_t pw = S_list[bi];
                            while (true) {
                                pw *= q; if (pw > limS) break;
                                S_list.push_back((uint64_t)pw);
                            }
                        }
                    }
                    // Multiply by 2^a (a >= 1, since c_1 is odd so c_1+1 is even => 2 | S!)
                    vector<uint64_t> even_S;
                    even_S.reserve(S_list.size() * 8);
                    for (uint64_t b : S_list) {
                        __uint128_t x = (__uint128_t)b * 2ULL;
                        while (x <= limS) { even_S.push_back((uint64_t)x); x <<= 1; }
                    }
                    sort(even_S.begin(), even_S.end());
                    even_S.erase(unique(even_S.begin(), even_S.end()), even_S.end());

                    uint64_t q_small_lim = (uint64_t)sqrt((double)(c_hi2 + 1)) + 2;
                    // Case 1A: all new primes q <= q_small_lim (covers ALL v >= 2 AND ALL v == 1 with S >= (c_lo2+1)/q_small_lim)
                    // Wait: if q <= q_small_lim, iterate prime powers q^v <= limS / 2 and multiply by S in even_S!
                    // Only primes q <= q_small_lim!
                    for (uint32_t q : primes_list) {
                        if (q > q_small_lim) break;
                        if (q < 5 || st.has_used(q) || st.has_def(q)) continue;
                        // Ensure q has SOME compatible power q^e > c_lo2 (since c_2 = q^e > c_1 >= c_lo2)!
                        // Actually just generate c_1 = S * q^v - 1 in [c_lo2, c_hi2]
                        __uint128_t qv = q;
                        for (int v = 1; qv <= limS / 2; ++v, qv *= q) {
                            uint64_t qv64 = (uint64_t)qv;
                            uint64_t slo = (c_lo2 + 1 + qv64 - 1) / qv64;
                            uint64_t shi = (c_hi2 + 1) / qv64;
                            auto itS = lower_bound(even_S.begin(), even_S.end(), slo);
                            for (; itS != even_S.end() && *itS <= shi; ++itS) {
                                uint64_t c1 = (*itS) * qv64 - 1ULL;
                                if (c1 >= c_lo2 && c1 <= c_hi2) {
                                    uint64_t p1 = 0; int e1 = 0;
                                    if (is_pp_fast(c1, p1, e1) && !st.has_used(p1)) c1_list.push_back({c1, (uint32_t)p1, e1});
                                }
                            }
                        }
                    }

                    // Case 1B: q > q_small_lim AND v == 1 (so c_1 + 1 = S * q, c_2 = q^e >= q^2 = ((c_1+1)/S)^2)!
                    bool fallback_to_scan = false;
                    for (uint64_t S : even_S) {
                        // q > q_small_lim => c_1 + 1 >= S * (q_small_lim + 1) => S <= (c_hi2 + 1) / (q_small_lim + 1)
                        if ((__uint128_t)S * (q_small_lim + 1) > c_hi2 + 1) break;
                        // Binary search max c_1 in [c_lo2, c_hi2] where prod_def * (1+1/c_1) * (1 + S^2 / (c_1+1)^2) >= t_eff
                        auto check_c = [&](uint64_t c1) -> bool {
                            __uint128_t q_lb = (c1 + 1) / S;
                            if (q_lb <= q_small_lim) return true;
                            __uint128_t c2_lb = q_lb * q_lb;
                            mpq_class m1(c1 + 1, c1);
                            mpz_class zc2 = (mpz_class((unsigned long)(uint64_t)(c2_lb >> 64)) << 64) + mpz_class((unsigned long)(uint64_t)c2_lb);
                            // Actually c2_lb <= (2e11)^2 = 4e22, fits easily via mpz_class
                            mpq_class m2(zc2 + 1, zc2);
                            return prod_def * m1 * m2 >= t_eff;
                        };
                        if (!check_c(c_lo2)) continue;
                        uint64_t lo_s = c_lo2, hi_s = c_hi2;
                        while (lo_s < hi_s) {
                            uint64_t mid = lo_s + (hi_s - lo_s + 1) / 2;
                            if (check_c(mid)) lo_s = mid; else hi_s = mid - 1;
                        }
                        uint64_t q_min = max<uint64_t>(q_small_lim + 1, (c_lo2 + 1 + S - 1) / S);
                        uint64_t q_max = (lo_s + 1) / S;
                        if (q_max < q_min) continue;
                        if (q_max - q_min > 200000ULL) { fallback_to_scan = true; break; }
                        for (uint64_t q = q_min; q <= q_max; ++q) {
                            if ((q & 1ULL) == 0 || q % 3 == 0 || q % 5 == 0) continue;
                            uint64_t c1 = S * q - 1ULL;
                            if (c1 < c_lo2 || c1 > lo_s) continue;
                            if (c1 > 20000000ULL && ((c1 % 3 == 0 && st.has_used(3)) || (c1 % 5 == 0 && st.has_used(5)) || (c1 % 7 == 0 && st.has_used(7)))) continue;
                            if (st.has_used(q) || st.has_def(q) || !is_prime_fast(q)) continue;
                            uint64_t p1 = 0; int e1 = 0;
                            if (is_pp_fast(c1, p1, e1) && !st.has_used(p1)) c1_list.push_back({c1, (uint32_t)p1, e1});
                        }
                    }

                    if (!fallback_to_scan) {
                        sort(c1_list.begin(), c1_list.end(), [](const OddPP& a, const OddPP& b){ return a.c < b.c; });
                        c1_list.erase(unique(c1_list.begin(), c1_list.end(), [](const OddPP& a, const OddPP& b){ return a.c == b.c; }), c1_list.end());
                        for (const auto& cand : c1_list) {
                            uint64_t c = cand.c, p = cand.p; int e = cand.e;
                            if (st.has_used(p)) continue;
                            uint64_t x = c + 1;
                            int dv2 = __builtin_ctzll(x); x >>= dv2;
                            int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
                            if (v3_rem >= 0 && dv3 > v3_rem) continue;
                            vector<pair<uint64_t, int>> f_arr; factor64_fast(x, f_arr);
                            bool ok = true; int nreq_cnt = 0;
                            for (auto& kv : f_arr) {
                                uint64_t q = kv.first; int vq = kv.second;
                                if (st.has_def(q)) continue;
                                if (st.has_used(q) || q == p) {
                                    if (q == p) { if (e < vq) { ok = false; break; } }
                                    else if (st.get_sup(q) < vq) { ok = false; break; }
                                } else { nreq_cnt++; if (nreq_cnt > 1) { ok = false; break; } }
                            }
                            if (!ok) continue;
                            {
                                int64_t wc = exact_log1p_inv_ub(c);
                                int64_t best_wq = 0;
                                int child_v3 = (v3_rem < 0 ? -1 : v3_rem - dv3);
                                if (nreq_cnt == 1) {
                                    uint64_t q_new = 0; int meq = 0;
                                    for (auto& kv : f_arr) {
                                        if (!st.has_def(kv.first) && !st.has_used(kv.first) && kv.first != p) {
                                            q_new = kv.first; meq = kv.second; break;
                                        }
                                    }
                                    if (q_new == 5 && c + 1 > 5 && meq < 2) meq = 2;
                                    best_wq = -1;
                                    for (size_t idx = (size_t)max(0, meq - 1); ; ++idx) {
                                        const PowCacheEntry* ep = get_pow_entry(q_new, idx);
                                        if (!ep) break;
                                        const auto& ent = *ep;
                                        if (ent.pw <= c) continue;
                                        if (child_v3 >= 0 && ent.dv3 > child_v3) continue;
                                        bool c_ok = true;
                                        for (const auto& fv : ent.facs) {
                                            uint64_t q2 = fv.first;
                                            if (st.has_def(q2)) continue;
                                            if (q2 == p) {
                                                int rem_p = e;
                                                for (auto& kv2 : f_arr) if (kv2.first == p) rem_p -= kv2.second;
                                                if (fv.second > rem_p) { c_ok = false; break; }
                                            } else if (st.has_used(q2)) {
                                                int rem_q2 = st.get_sup(q2);
                                                for (auto& kv2 : f_arr) if (kv2.first == q2) rem_q2 -= kv2.second;
                                                if (fv.second > rem_q2) { c_ok = false; break; }
                                            } else { c_ok = false; break; }
                                        }
                                        if (c_ok) { best_wq = exact_log1p_inv_ub(ent.pw); break; }
                                    }
                                    if (best_wq < 0) best_wq = 1;
                                } else {
                                    best_wq = exact_log1p_inv_ub(c + 1);
                                }
                                if (wc + best_wq < need_w) continue;
                            }
                            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
                            if (np >= target_max) continue;
                            OmegaState nst = st;
                            for (auto& kv : f_arr) {
                                uint64_t q = kv.first; int vq = kv.second;
                                if (nst.has_def(q)) continue;
                                if (nst.has_used(q) || q == p) nst.add_sup(q, -vq);
                                else nst.add_req(q, vq);
                            }
                            nst.add_sup(p, e);
                            nst.chosen[nst.n_chosen++] = {p, e};
                            nst.add_used(p);
                            dfs(nst, np, s_v2 + dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), is_even_a, c + 1, have_gt16 || (c > BOX_B));
                        }
                        return;
                    }
                }
            }
        }

        // No active_req: branch over next free prime power c >= min_p up to c_hi!
        if (prod_def >= t_eff) {
            if (split_first_def() || split_first_def(1000000000000000000ULL)) return;
            leaf_unres++;
            if (unres_samples.size() < 5) { ostringstream _os; _os << "PROD_DEF(k=" << k_active << ",nd=" << st.n_def << ",nact=" << n_act << ",v3=" << v3_rem << ")"; unres_samples.push_back(_os.str()); }
            return;
        }
        uint64_t c_hi = SPF_LIMIT;
        {
            mpq_class tp = prod_def, sf(c_hi + 1, c_hi);
            for (int i = 0; i < k_active; ++i) tp *= sf;
            if (tp < t_eff) {
                uint64_t lo = min_p, hi = c_hi;
                if (lo > hi) return;
                while (lo < hi) {
                    uint64_t mid = lo + (hi - lo + 1) / 2;
                    mpq_class p2 = prod_def, s2(mid + 1, mid);
                    for (int i = 0; i < k_active; ++i) p2 *= s2;
                    if (p2 >= t_eff) lo = mid; else hi = mid - 1;
                }
                c_hi = lo;
            }
        }
        if (c_hi >= SPF_LIMIT) {
            if (split_first_def() || split_first_def(1000000000000000000ULL)) return;
            leaf_unres++;
            if (unres_samples.size() < 5) {
                ostringstream _os;
                _os << "C_HI_GE_SPF(k=" << k_active << ",nd=" << st.n_def << ",minp=" << min_p
                    << ",gap_cur=" << mpq_class(t_eff - cur_prod).get_d()
                    << ",gap_def=" << mpq_class(t_eff - prod_def).get_d();
                for (int i=0; i<st.n_def; ++i) _os << ",d" << i << "=" << st.def[i].p;
                _os << ")";
                unres_samples.push_back(_os.str());
            }
            return;
        }
        if (min_p > c_hi) return;

        mpq_class _gap = target_max - cur_prod;
        mpq_class _clq = cur_prod / _gap;
        mpz_class _clz = _clq.get_num() / _clq.get_den() + 1;
        uint64_t c_lo = max<uint64_t>(min_p, _clz.fits_ulong_p() ? _clz.get_ui() : SPF_LIMIT + 1);
        if (c_lo > c_hi) return;
        auto it = lower_bound(odd_pps.begin(), odd_pps.end(), c_lo, [](const OddPP& o, uint64_t val){ return o.c < val; });
        for (; it != odd_pps.end() && it->c <= c_hi; ++it) {
            uint64_t c = it->c, p = it->p;
            if (st.has_used(p)) continue;
            int e = it->e;
            uint64_t x = c + 1;
            int dv2 = __builtin_ctzll(x); x >>= dv2;
            int dv3 = 0; while (x % 3 == 0) { x /= 3; dv3++; }
            if (v3_rem >= 0 && dv3 > v3_rem) continue;

            pair<uint64_t, int> f_arr[16]; int fn = 0; uint64_t xt = x;
            while (xt > 1) { uint32_t q = spf[xt]; int cnt = 0; while (xt % q == 0) { xt /= q; cnt++; } f_arr[fn++] = {q, cnt}; }
            bool ok = true; int nreq_cnt = 0;
            for (int fi = 0; fi < fn; ++fi) {
                uint64_t q = f_arr[fi].first; int vq = f_arr[fi].second;
                if (st.has_def(q)) continue;
                if (st.has_used(q) || q == p) {
                    if (q == p) { if (e < vq) { ok = false; break; } }
                    else if (st.get_sup(q) < vq) { ok = false; break; }
                } else { nreq_cnt++; if (nreq_cnt > k_active - 1) { ok = false; break; } }
            }
            if (!ok) continue;
            int64_t wc = exact_log1p_inv_ub(c);
            int rem_k_after = k_active - 1 - nreq_cnt;
            int64_t new_req_ub = 0;
            bool req_ok = true;
            int child_v3 = (v3_rem < 0 ? -1 : v3_rem - dv3);
            if (nreq_cnt > 0) {
                for (int fi = 0; fi < fn; ++fi) {
                    uint64_t q = f_arr[fi].first;
                    if (!st.has_def(q) && !st.has_used(q) && q != p) {
                        int meq = f_arr[fi].second;
                        if (q == 5 && c + 1 > 5 && meq < 2) meq = 2;
                        int64_t best_wq = -1;
                        for (size_t idx = (size_t)max(0, meq - 1); ; ++idx) {
                            const PowCacheEntry* ep = get_pow_entry(q, idx);
                            if (!ep) break;
                            const auto& ent = *ep;
                            if (child_v3 >= 0 && ent.dv3 > child_v3) continue;
                            if (k_active == 2 && ent.pw <= c) continue;
                            bool c_ok = true; int nnew = 0;
                            for (const auto& fv : ent.facs) {
                                uint64_t q2 = fv.first;
                                if (st.has_def(q2)) continue;
                                if (q2 == p) {
                                    int rem_p = e;
                                    for (int f2 = 0; f2 < fn; ++f2) if (f_arr[f2].first == p) rem_p -= f_arr[f2].second;
                                    if (fv.second > rem_p) { c_ok = false; break; }
                                } else if (st.has_used(q2)) {
                                    int rem_q2 = st.get_sup(q2);
                                    for (int f2 = 0; f2 < fn; ++f2) if (f_arr[f2].first == q2) rem_q2 -= f_arr[f2].second;
                                    if (fv.second > rem_q2) { c_ok = false; break; }
                                } else {
                                    nnew++;
                                    if (nnew > k_active - 2) { c_ok = false; break; }
                                }
                            }
                            if (c_ok) { best_wq = exact_log1p_inv_ub(ent.pw); break; }
                        }
                        if (best_wq < 0) best_wq = 1;
                        new_req_ub += best_wq;
                    }
                }
            }
            if (!req_ok || wc + new_req_ub + (int64_t)rem_k_after * exact_log1p_inv_ub(c + 1) < need_w) continue;
            mpq_class np = cur_prod * mpq_class(mpz_class((unsigned long)(c + 1)), mpz_class((unsigned long)c));
            if (np >= target_max) continue;

            OmegaState nst = st;
            for (int fi = 0; fi < fn; ++fi) {
                uint64_t q = f_arr[fi].first; int vq = f_arr[fi].second;
                if (nst.has_def(q)) continue;
                if (nst.has_used(q) || q == p) nst.add_sup(q, -vq);
                else nst.add_req(q, vq);
            }
            nst.add_sup(p, e);
            nst.chosen[nst.n_chosen++] = {p, e};
            nst.add_used(p);
            dfs(nst, np, s_v2 + dv2, (v3_rem < 0 ? -1 : v3_rem - dv3), is_even_a, c + 1, have_gt16 || (c > BOX_B)); 
        }
    }


    void run_case2(int a_val) {
        fixed_a = a_val;
        mpz_class p2a(1); p2a <<= a_val;
        target_min = target_max = mpq_class(p2a << 1, p2a + 1);
        map<mpz_class, int> f2a; factor_mpz(p2a + 1, f2a);
        f2a.erase(2);
        int v3_2a = f2a.count(3) ? f2a[3] : 0; f2a.erase(3);
        bool ev = (a_val % 2 == 0);

        // If v3_2a == 0, check e3 = 0 (3 !| n)
        if (v3_2a == 0) {
            OmegaState st0; st0.add_used(3);
            bool ok0 = true;
            for (auto& kv : f2a) {
                if (!kv.first.fits_ulong_p()) { ok0 = false; break; }
                st0.add_req(kv.first.get_ui(), kv.second);
            }
            if (ok0) dfs(st0, mpq_class(1), 0, 0, ev, 5, false);
        }
        // e3 = max(1, v3_2a) .. 33 (3^33 <= 10^16)
        uint64_t c3 = 1;
        for (int e3 = 1; e3 <= 33; ++e3) {
            c3 *= 3ULL;
            if (e3 < v3_2a) continue;
            int rem3 = e3 - v3_2a;
            map<uint64_t, int> f1; factor64(c3 + 1, f1);
            int dv2 = f1.count(2) ? f1[2] : 0; f1.erase(2); f1.erase(3);
            OmegaState st; st.add_used(3); st.chosen[st.n_chosen++] = {3, e3};
            bool ok = true;
            for (auto& kv : f2a) {
                if (!kv.first.fits_ulong_p()) { ok = false; break; }
                st.add_req(kv.first.get_ui(), kv.second);
            }
            if (!ok) continue;
            for (auto& kv : f1) st.add_req(kv.first, kv.second);
            dfs(st, mpq_class(c3 + 1, c3), dv2, rem3, ev, 5, false);
        }
        // e3 >= 34: 3^34 = 16677181699666569 > 10^16 -> have_gt16 = true!
        {
            uint64_t c3_34 = c3 * 3ULL;
            if (34 >= v3_2a) {
                OmegaState st; st.add_used(3);
                bool ok = true;
                for (auto& kv : f2a) {
                    if (!kv.first.fits_ulong_p()) { ok = false; break; }
                    st.add_req(kv.first.get_ui(), kv.second);
                }
                if (ok) {
                    st.add_def(3, 34, c3_34 - 1);
                    dfs(st, mpq_class(1), 0, -1, ev, 5, true);
                }
            }
        }
    }

    void run() {
        mpz_class p2m = 1; p2m <<= a_min;
        target_min = mpq_class(p2m << 1, p2m + 1);
        target_max = mpq_class(2);

        // e3 = 0 (3 \nmid n): already < 1.6 < target_min for r <= 13! Verify via sound_log_ub_ge:
        {
            OmegaState st0; st0.add_used(3);
            int64_t nw0 = exact_log_ratio_lb(target_min, mpq_class(1));
            if (sound_log_ub_ge(nw0, r_target, nullptr, 0, st0, 0, 5)) {
                cout << "  WARNING: 3\\nmid n not ruled out at r=" << r_target << "\n";
                dfs(st0, mpq_class(1), 0, 0, true, 5);
            }
        }
        // e3 = 1 .. 15:
        for (int e3 = 1; e3 <= 15; ++e3) {
            uint64_t c1 = 1; for (int i = 0; i < e3; ++i) c1 *= 3;
            map<uint64_t, int> f1; factor64(c1 + 1, f1);
            int dv2 = f1.count(2) ? f1[2] : 0; f1.erase(2); f1.erase(3);
            // Branch 1: a >= a_min even (v3(2^a+1) = 0 => v3_rem = e3)
            {
                OmegaState st; st.add_used(3); st.chosen[st.n_chosen++] = {3, e3};
                for (auto& kv : f1) st.add_req(kv.first, kv.second);
                mpq_class p1(c1 + 1, c1);
                // Check dynamically if 7 is forced (7 !| n and 7 !| (c+1) impossible by sound_log_ub_ge)!
                bool force_7 = false;
                if (e3 == 1 && f1.empty()) {
                    OmegaState st_no7 = st; st_no7.add_used(7);
                    int64_t nw_no7 = exact_log_ratio_lb(target_min, p1);
                    if (!sound_log_ub_ge(nw_no7, r_target - 1, nullptr, 0, st_no7, e3, 5, 7)) force_7 = true;
                }
                if (r_target == 1 && e3 == 1 && f1.empty()) { solutions.push_back("a=1 [3^1]"); }
                if (force_7) {
                    // Branch directly on 7^e7 <= DEFER_CAP + large 7!
                    uint64_t pw7 = 7;
                    for (int e7 = 1; pw7 <= DEFER_CAP; ++e7, pw7 *= 7) {
                        uint64_t x7 = pw7 + 1;
                        int dv2_7 = __builtin_ctzll(x7); x7 >>= dv2_7;
                        int dv3_7 = 0; while (x7 % 3 == 0) { x7 /= 3; dv3_7++; }
                        if (dv3_7 > e3) continue;
                        vector<pair<uint64_t, int>> f7; factor64_fast(x7, f7);
                        OmegaState nst = st; nst.add_used(7); nst.chosen[nst.n_chosen++] = {7, e7};
                        nst.add_sup(7, e7);
                        for (auto& kv7 : f7) nst.add_req(kv7.first, kv7.second);
                        dfs(nst, p1 * mpq_class(mpz_class((unsigned long)(pw7 + 1)), mpz_class((unsigned long)pw7)),
                            dv2 + dv2_7, e3 - dv3_7, true, 5);
                    }
                    // Also check 7 >= DEFER_CAP + 1
                    OmegaState st_d7 = st; st_d7.add_used(7); st_d7.add_def(7, 1, DEFER_CAP);
                    dfs(st_d7, p1, dv2, e3, true, 5);
                } else {
                    dfs(st, p1, dv2, e3, true, 5);
                }
            }
            // Branch 2: a >= a_min odd (v3(2^a+1) >= 1 => v3_rem <= e3 - 1)
            {
                OmegaState st; st.add_used(3); st.chosen[st.n_chosen++] = {3, e3};
                for (auto& kv : f1) st.add_req(kv.first, kv.second);
                dfs(st, mpq_class(c1 + 1, c1), dv2, e3 - 1, false, 5);
            }
        }
        // e3 >= 16: c1 >= 3^16 = 43,046,721 (even without v3 restriction, 1 + 1/43046721 * best (r-1) primes)
        {
            uint64_t c3_16 = 43046721ULL;
            OmegaState st; st.add_used(3);
            int64_t nw16 = exact_log_ratio_lb(target_min, mpq_class(c3_16 + 1, c3_16));
            if (sound_log_ub_ge(nw16, r_target - 1, nullptr, 0, st, -1, 5)) {
                st.add_def(3, 16, c3_16 - 1);
                dfs(st, mpq_class(1), 0, -1, true, 5);
            }
        }
    }
};

int main(int argc, char** argv) {
    init_tables();
    int omega_lo = argc > 1 ? stoi(argv[1]) : 10;
    int omega_hi = argc > 2 ? stoi(argv[2]) : 13;
    string mode = argc > 3 ? string(argv[3]) : "case1";
    uint64_t max_n = argc > 4 ? stoull(argv[4]) : 100000000ULL;

    if (mode == "case2") {
        for (int om = omega_lo; om <= omega_hi; ++om) {
            auto t0 = chrono::steady_clock::now();
            uint64_t tot_nodes = 0, tot_unres = 0; int tot_hit = 0;
            vector<string> tot_sols; string samp;
            int max_a = 0; uint64_t max_a_nodes = 0;
            #pragma omp parallel for schedule(dynamic, 1)
            for (int a = 16; a <= 53; ++a) {
                OmegaSolver s;
                s.r_target = om - 1;
                s.a_min = a;
                s.max_nodes = max_n;
                s.run_case2(a);
                #pragma omp critical
                {
                    tot_nodes += s.nodes;
                    tot_unres += s.leaf_unres;
                    tot_hit |= s.hit_limit;
                    for (auto& sol : s.solutions) tot_sols.push_back(sol);
                    if (samp.empty() && !s.unres_samples.empty()) samp = s.unres_samples[0];
                    if (s.nodes > max_a_nodes) { max_a_nodes = s.nodes; max_a = a; }
                }
            }
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "Case(ii) omega=" << om << " (a=16..53, c_max>1e16) | " << dt << "s | nodes=" << tot_nodes
                 << " | hit_lim=" << tot_hit << " | leaf_unres=" << tot_unres << " | max_a=" << max_a << "(" << max_a_nodes << ")"
                 << " | sols=" << tot_sols.size();
            for (auto& sol : tot_sols) cout << " [" << sol << "]";
            if (!samp.empty()) cout << " sample=" << samp;
            cout << endl;
        }
        return 0;
    }

    int a_min = (mode == "case1") ? 54 : (mode == "unbounded" ? 16 : stoi(mode));
    for (int om = omega_lo; om <= omega_hi; ++om) {
        auto t0 = chrono::steady_clock::now();
        OmegaSolver s;
        s.r_target = om - 1;
        s.a_min = a_min;
        s.max_nodes = max_n;
        if (om >= 12) {
            vector<WorkTask> tasks;
            s.collect_tasks = &tasks;
            s.run();
            s.collect_tasks = nullptr;
            cerr << "  [om=" << om << " parallel tasks=" << tasks.size() << " root_nodes=" << s.nodes << "]\n";
            mpz_class p2m = 1; p2m <<= a_min;
            mpq_class t_min(p2m << 1, p2m + 1), t_max(2);
            { vector<WorkTask> shuf; shuf.reserve(tasks.size()); size_t step = 37; if (tasks.size() > 1) { for (size_t off = 0; off < min(tasks.size(), step); ++off) for (size_t k = off; k < tasks.size(); k += step) shuf.push_back(move(tasks[k])); tasks.swap(shuf); } }
            #pragma omp parallel
            {
                OmegaSolver ws;
                ws.r_target = om - 1; ws.a_min = a_min; ws.max_nodes = max_n;
                ws.target_min = t_min; ws.target_max = t_max;
                #pragma omp for schedule(dynamic, 1)
                for (size_t ti = 0; ti < tasks.size(); ++ti) {
                    const auto& tk = tasks[ti];
                    ws.dfs(tk.st, tk.cur_prod, tk.s_v2, tk.v3_rem, tk.is_even_a, tk.min_p, tk.have_gt16);
                }
                #pragma omp critical
                {
                    s.nodes += ws.nodes;
                    s.hit_limit |= ws.hit_limit;
                    s.leaf_unres += ws.leaf_unres;
                    for (auto& sol : ws.solutions) s.solutions.push_back(sol);
                    for (auto& u : ws.unres_samples) if (s.unres_samples.size() < 5) s.unres_samples.push_back(u);
                }
            }
        } else {
            s.run();
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "omega=" << om << " (r=" << s.r_target << ", a>=" << a_min << ") | " << dt << "s | nodes=" << s.nodes
             << " | hit_lim=" << s.hit_limit << " | leaf_unres=" << s.leaf_unres << " | sols=" << s.solutions.size();
        for (auto& sol : s.solutions) cout << " [" << sol << "]";
        if (!s.unres_samples.empty()) cout << " sample=" << s.unres_samples[0];
        cout << endl;
    }
    return 0;
}
