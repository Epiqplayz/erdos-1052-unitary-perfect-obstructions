#include <bits/stdc++.h>
using namespace std;

// Memory-frugal exact O(sqrt(B)) reachable-closure + valuation-capacity cascade up to B = 10^16+.
// Key optimizations vs box_closure_fast.cpp:
//   1. Odd-only uint16_t SPF sieve up to sqrt(B) (valid up to sqrt(B) < 2^32, i.e., B <= 10^18; uses 100 MB at B=10^16).
//   2. On-the-fly factoring of r^1 + 1 for r <= sqrt(B) via odd_spf (0 fac_pool memory for ~5.76M r^1 primes!).
//   3. Compact uint32_t fac_pool entries: (rid << 6) | exp (up to 67M prime IDs, exp <= 63).
//   4. Open-addressed flat hash table for big primes P > sqrt(B) instead of std::unordered_map/set.

static inline uint64_t mul_mod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}

static uint64_t pow_mod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t res = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) res = mul_mod64(res, a, m);
        a = mul_mod64(a, a, m);
        e >>= 1;
    }
    return res;
}

static bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t smalls[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (uint64_t p : smalls) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1, s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (uint64_t r = 1; r < s; r++) {
            x = mul_mod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static uint64_t pollard_rho(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    static mt19937_64 rng(0x9e3779b97f4a7c15ULL);
    while (true) {
        uint64_t c = uniform_int_distribution<uint64_t>(1, n - 1)(rng);
        uint64_t y = uniform_int_distribution<uint64_t>(0, n - 1)(rng);
        uint64_t m = 128, g = 1, r = 1, q = 1, x = 0, ys = 0;
        auto f = [&](uint64_t v) {
            uint64_t t = mul_mod64(v, v, n) + c;
            return t >= n ? t - n : t;
        };
        while (g == 1) {
            x = y;
            for (uint64_t i = 0; i < r; i++) y = f(y);
            uint64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                uint64_t lim = min(m, r - k);
                for (uint64_t i = 0; i < lim; i++) {
                    y = f(y);
                    uint64_t diff = x > y ? x - y : y - x;
                    q = mul_mod64(q, diff, n);
                }
                g = std::gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = f(ys);
                uint64_t diff = x > ys ? x - ys : ys - x;
                g = std::gcd(diff, n);
            } while (g == 1);
        }
        if (g != n) return g;
    }
}

static void factor_odd_rec(uint64_t n, vector<uint64_t>& out) {
    if (n <= 1) return;
    if (is_prime64(n)) { out.push_back(n); return; }
    uint64_t d = pollard_rho(n);
    factor_odd_rec(d, out);
    factor_odd_rec(n / d, out);
}

static uint64_t sqrt_minus_one(uint64_t p) {
    uint64_t q = p - 1, s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    for (uint64_t z = 2; ; z++) {
        if (pow_mod64(z, (p - 1) >> 1, p) == p - 1) {
            uint64_t c = pow_mod64(z, q, p);
            uint64_t r = pow_mod64(p - 1, (q + 1) >> 1, p);
            uint64_t t = pow_mod64(p - 1, q, p);
            uint64_t m = s;
            while (t != 1) {
                uint64_t i = 1, tt = mul_mod64(t, t, p);
                while (tt != 1) { tt = mul_mod64(tt, tt, p); i++; }
                uint64_t b = pow_mod64(c, 1ULL << (m - i - 1), p);
                r = mul_mod64(r, b, p);
                c = mul_mod64(b, b, p);
                t = mul_mod64(t, c, p);
                m = i;
            }
            return r;
        }
    }
}

// Flat open-addressed hash map: key (uint64_t, odd prime > sb) -> val (uint32_t index in big_primes)
struct FlatPrimeMap {
    vector<uint64_t> keys;
    vector<uint32_t> vals;
    size_t mask = 0;
    size_t count = 0;

    void init(size_t pow2_cap) {
        keys.assign(pow2_cap, 0ULL);
        vals.assign(pow2_cap, 0U);
        mask = pow2_cap - 1;
        count = 0;
    }

    static inline uint64_t mix(uint64_t x) {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return x;
    }

    int64_t find(uint64_t k) const {
        size_t pos = mix(k) & mask;
        while (true) {
            uint64_t cur = keys[pos];
            if (cur == k) return (int64_t)vals[pos];
            if (cur == 0) return -1;
            pos = (pos + 1) & mask;
        }
    }

    // Returns (id, inserted)
    pair<uint32_t, bool> insert_or_get(uint64_t k, uint32_t next_id) {
        if ((count + 1) * 10 >= keys.size() * 7) rehash(keys.size() * 2);
        size_t pos = mix(k) & mask;
        while (true) {
            uint64_t cur = keys[pos];
            if (cur == k) return {vals[pos], false};
            if (cur == 0) {
                keys[pos] = k;
                vals[pos] = next_id;
                count++;
                return {next_id, true};
            }
            pos = (pos + 1) & mask;
        }
    }

    void rehash(size_t new_cap) {
        vector<uint64_t> ok(new_cap, 0ULL);
        vector<uint32_t> ov(new_cap, 0U);
        size_t nmask = new_cap - 1;
        for (size_t i = 0; i < keys.size(); i++) {
            if (keys[i] != 0) {
                size_t pos = mix(keys[i]) & nmask;
                while (ok[pos] != 0) pos = (pos + 1) & nmask;
                ok[pos] = keys[i];
                ov[pos] = vals[i];
            }
        }
        keys.swap(ok);
        vals.swap(ov);
        mask = nmask;
    }

    void clear() {
        vector<uint64_t>().swap(keys);
        vector<uint32_t>().swap(vals);
        mask = count = 0;
    }
};

struct HeavyNode {
    uint64_t q;
    uint32_t base_id; // 0 = prime 2, 1..n_small = odd_small[base_id - 1], >= 1+n_small = big_primes
    uint32_t fac_off;
    uint8_t fac_len;
    uint8_t e;
    bool alive;
};

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    uint64_t B = (argc > 1) ? stoull(argv[1]) : 1000000000ULL;
    string out_path = (argc > 2) ? argv[2] : "";
    auto t0 = chrono::steady_clock::now();

    uint64_t sb = (uint64_t)sqrt((long double)B);
    while ((sb + 1) * (sb + 1) <= B) sb++;
    while (sb * sb > B) sb--;
    uint64_t odd_lim = (sb % 2 == 0) ? (sb - 1) : sb;
    size_t half_sz = (size_t)(odd_lim / 2 + 1); // index i represents odd number 2*i + 1 <= odd_lim

    // 1. Compact odd-only uint16_t SPF sieve up to sb (at B=10^16: 50M * 2B = 100 MB)
    vector<uint16_t> spf_odd(half_sz, 0);
    uint64_t ssb = (uint64_t)sqrt((long double)odd_lim) + 1;
    for (uint64_t p = 3; p <= ssb; p += 2) {
        if (spf_odd[p >> 1] == 0) {
            for (uint64_t m = p * p; m <= odd_lim; m += 2 * p) {
                if (spf_odd[m >> 1] == 0) spf_odd[m >> 1] = (uint16_t)p;
            }
        }
    }

    vector<uint32_t> odd_small;
    odd_small.reserve((size_t)(sb / max(1.0, log((double)sb) - 1.1)) + 100);
    vector<uint32_t> tiny_primes;
    for (size_t i = 1; i < half_sz; i++) {
        if (spf_odd[i] == 0) {
            uint32_t p = (uint32_t)(2 * i + 1);
            odd_small.push_back(p);
            if (p <= 1000) tiny_primes.push_back(p);
        }
    }
    size_t n_small = odd_small.size();

    // Map odd prime p <= sb -> small index 0..n_small-1 using odd-only int32 array
    vector<int32_t> small_idx(half_sz, -1);
    for (size_t i = 0; i < n_small; i++) small_idx[odd_small[i] >> 1] = (int32_t)i;

    // Prime ID layout:
    //   0             -> prime 2 (base of P2 nodes only)
    //   1 .. n_small  -> odd_small[id - 1]
    //   1 + n_small + k -> big_primes[k] (for P > sb, <= B)
    auto get_small_id = [&](uint64_t p) -> uint32_t {
        return (uint32_t)(1 + small_idx[p >> 1]);
    };

    // Fast odd-only factoring up to sb using spf_odd, or fallback to trial+rho for > sb
    auto factor_odd_with_spf = [&](uint64_t m, vector<pair<uint64_t, uint8_t>>& out) {
        out.clear();
        m >>= __builtin_ctzll(m);
        if (m <= 1) return;
        if (m <= odd_lim) {
            while (m > 1) {
                uint16_t sp = spf_odd[m >> 1];
                uint64_t p = (sp == 0) ? m : (uint64_t)sp;
                uint8_t c = 0;
                while (m % p == 0) { m /= p; c++; }
                out.push_back({p, c});
            }
            return;
        }
        for (uint32_t p : tiny_primes) {
            if ((uint64_t)p * p > m) break;
            if (m % p == 0) {
                uint8_t c = 0;
                while (m % p == 0) { m /= p; c++; }
                out.push_back({p, c});
                if (m <= odd_lim) {
                    while (m > 1) {
                        uint16_t sp = spf_odd[m >> 1];
                        uint64_t pp = (sp == 0) ? m : (uint64_t)sp;
                        uint8_t cc = 0;
                        while (m % pp == 0) { m /= pp; cc++; }
                        out.push_back({pp, cc});
                    }
                    return;
                }
            }
        }
        if (m <= 1) return;
        if (is_prime64(m)) {
            out.push_back({m, 1});
            return;
        }
        vector<uint64_t> raw;
        factor_odd_rec(m, raw);
        sort(raw.begin(), raw.end());
        for (size_t i = 0; i < raw.size(); ) {
            size_t j = i + 1;
            while (j < raw.size() && raw[j] == raw[i]) j++;
            out.push_back({raw[i], (uint8_t)(j - i)});
            i = j;
        }
    };

    FlatPrimeMap big_map;
    size_t init_cap = 1 << 20;
    while (init_cap < max<size_t>(n_small * 2, 1 << 16)) init_cap <<= 1;
    big_map.init(init_cap);
    vector<uint64_t> big_primes;
    big_primes.reserve(n_small);
    vector<uint64_t> queue_big;
    queue_big.reserve(n_small);

    vector<HeavyNode> nodes;
    vector<uint32_t> fac_pool; // packed: (rid << 6) | min(v, 63)  [max v <= 53 < 63]
    nodes.reserve(n_small * 2 + 10000);
    fac_pool.reserve(n_small * 6 + 100000);

    auto reg_prime_id = [&](uint64_t p) -> int64_t {
        if (p <= sb) return (int64_t)get_small_id(p);
        if (p > B) return -1;
        uint32_t next_id = (uint32_t)(1 + n_small + big_primes.size());
        auto [id, ins] = big_map.insert_or_get(p, next_id);
        if (ins) {
            big_primes.push_back(p);
            queue_big.push_back(p);
        }
        return (int64_t)id;
    };

    vector<pair<uint64_t, uint8_t>> tmp_fac;
    auto push_node = [&](uint64_t q, uint32_t bid, uint8_t e, const vector<pair<uint64_t, uint8_t>>& facs) {
        uint32_t off = (uint32_t)fac_pool.size();
        bool ok = true;
        for (auto& kv : facs) {
            int64_t rid = reg_prime_id(kv.first);
            if (rid < 0) { ok = false; break; }
            fac_pool.push_back(((uint32_t)rid << 6) | (uint32_t)kv.second);
        }
        if (!ok) {
            fac_pool.resize(off);
            return;
        }
        nodes.push_back({q, bid, off, (uint8_t)facs.size(), e, true});
    };

    // 2. Powers of 2 <= B
    for (uint8_t a = 1; (1ULL << a) <= B; a++) {
        uint64_t q = 1ULL << a;
        factor_odd_with_spf(q + 1, tmp_fac);
        push_node(q, 0, a, tmp_fac);
    }

    // 3. r^2 <= B via Tonelli-Shanks sieve (segmented in flat buffers, zero per-prime std::vector!)
    {
        vector<uint64_t> rem_sq(n_small);
        for (size_t i = 0; i < n_small; i++) {
            uint64_t q = (uint64_t)odd_small[i] * odd_small[i];
            uint64_t m = q + 1;
            m >>= __builtin_ctzll(m);
            rem_sq[i] = m;
        }
        vector<uint64_t> sq_edges;
        sq_edges.reserve(n_small * 2 + 1024);
        for (uint32_t p : odd_small) {
            if ((p & 3U) != 1) continue;
            uint32_t pid = get_small_id(p);
            uint64_t rt = sqrt_minus_one(p);
            uint64_t rts[2] = {rt, p - rt};
            for (uint64_t start : rts) {
                uint64_t r = (start & 1ULL) ? start : (start + p);
                for (; r <= odd_lim; r += 2ULL * p) {
                    int32_t idx = small_idx[r >> 1];
                    if (idx >= 0) {
                        uint64_t m = rem_sq[idx];
                        if (m % p == 0) {
                            uint8_t c = 0;
                            while (m % p == 0) { m /= p; c++; }
                            rem_sq[idx] = m;
                            sq_edges.push_back(((uint64_t)idx << 32) | ((uint64_t)pid << 6) | c);
                        }
                    }
                }
            }
        }
        sort(sq_edges.begin(), sq_edges.end());
        size_t epos = 0;
        for (size_t i = 0; i < n_small; i++) {
            uint64_t r = odd_small[i];
            uint64_t q = r * r;
            uint32_t off = (uint32_t)fac_pool.size();
            uint8_t len = 0;
            bool ok = true;
            while (epos < sq_edges.size() && (sq_edges[epos] >> 32) == i) {
                fac_pool.push_back((uint32_t)(sq_edges[epos] & 0xffffffffULL));
                len++;
                epos++;
            }
            if (rem_sq[i] > 1) {
                int64_t rid = reg_prime_id(rem_sq[i]);
                if (rid < 0) ok = false;
                else {
                    fac_pool.push_back(((uint32_t)rid << 6) | 1U);
                    len++;
                }
            }
            if (!ok) fac_pool.resize(off);
            else nodes.push_back({q, get_small_id(r), off, len, 2, true});
        }
    }

    // 4. Higher powers r^e <= B with e >= 3
    for (uint32_t r : odd_small) {
        uint64_t q = (uint64_t)r * r;
        if (q > B / r) break;
        q *= r;
        uint8_t e = 3;
        uint32_t bid = get_small_id(r);
        while (true) {
            factor_odd_with_spf(q + 1, tmp_fac);
            push_node(q, bid, e, tmp_fac);
            if (q > B / r) break;
            q *= r;
            e++;
        }
    }

    // 5. Recursively factor P + 1 for reachable P > sb
    size_t qhead = 0;
    while (qhead < queue_big.size()) {
        uint64_t P = queue_big[qhead++];
        uint32_t bid = (uint32_t)big_map.find(P);
        factor_odd_with_spf(P + 1, tmp_fac);
        push_node(P, bid, 1, tmp_fac);
    }

    // Free big_map & queue_big before cascade (we still keep odd_spf + small_idx for on-the-fly r^1 factoring!)
    {
        big_map.clear();
        vector<uint64_t>().swap(queue_big);
    }

    auto t_gen = chrono::steady_clock::now();
    cerr << "B=" << B << ": gen=" << chrono::duration<double>(t_gen - t0).count()
         << "s, heavy_nodes=" << nodes.size() << ", small_p=" << n_small
         << ", big_p=" << big_primes.size() << ", fac_pool=" << fac_pool.size() << "\n";

    size_t P_tot = 1 + n_small + big_primes.size();
    vector<uint32_t> alive_heavy;
    alive_heavy.reserve(nodes.size());
    for (uint32_t i = 0; i < nodes.size(); i++) if (nodes[i].alive) alive_heavy.push_back(i);

    sort(alive_heavy.begin(), alive_heavy.end(), [&](uint32_t a, uint32_t b) {
        return nodes[a].base_id < nodes[b].base_id;
    });

    // Track alive r^1 primes in odd_small (initially all alive; on-the-fly factoring via odd_spf!)
    vector<uint8_t> small_r1_alive(n_small, 1);
    size_t n_r1_alive = n_small;

    vector<uint8_t> max_exp(P_tot, 0);
    vector<uint32_t> cap_ub(P_tot, 0);
    vector<uint32_t> stamp_arr(P_tot, 0);
    vector<uint8_t> max_b(P_tot, 0);
    uint32_t stamp = 1;

    // Helper: on-the-fly factor r + 1 using spf_odd
    uint32_t r1_rid_buf[32];
    uint8_t r1_v_buf[32];
    auto factor_r1_plus1 = [&](uint32_t r) -> int {
        uint32_t m = r + 1;
        m >>= __builtin_ctz(m);
        int len = 0;
        while (m > 1) {
            uint16_t sp = spf_odd[m >> 1];
            uint32_t p = (sp == 0) ? m : (uint32_t)sp;
            uint8_t c = 0;
            while (m % p == 0) { m /= p; c++; }
            r1_rid_buf[len] = (uint32_t)(1 + small_idx[p >> 1]);
            r1_v_buf[len] = c;
            len++;
        }
        return len;
    };

    // Fast pre-pass: merge heavy nodes + r1 primes grouped by base_id 0..P_tot-1!
    // Wait: alive_heavy is ALREADY sorted by base_id! And r1 primes have base_id = 1..n_small in strict order!
    // So a simple two-pointer merge over base_id = 0..P_tot-1 processes EVERY base cleanly in O(alive_heavy + n_r1_alive)!
    for (int rnd = 1; rnd <= 200; rnd++) {
        fill(max_exp.begin(), max_exp.end(), 0);
        fill(cap_ub.begin(), cap_ub.end(), 0);

        size_t hpos = 0;
        // First handle base_id = 0 (P2 nodes)
        if (hpos < alive_heavy.size() && nodes[alive_heavy[hpos]].base_id == 0) {
            stamp++;
            while (hpos < alive_heavy.size() && nodes[alive_heavy[hpos]].base_id == 0) {
                const auto& nd = nodes[alive_heavy[hpos]];
                for (uint8_t k = 0; k < nd.fac_len; k++) {
                    uint32_t pk = fac_pool[nd.fac_off + k];
                    uint32_t rid = pk >> 6;
                    uint8_t v = (uint8_t)(pk & 63U);
                    if (stamp_arr[rid] != stamp) {
                        stamp_arr[rid] = stamp; max_b[rid] = v; cap_ub[rid] += v;
                    } else if (v > max_b[rid]) {
                        cap_ub[rid] += (uint32_t)(v - max_b[rid]); max_b[rid] = v;
                    }
                }
                hpos++;
            }
        }

        // Now iterate small bases bid = 1..n_small, merging r1 and heavy nodes!
        for (size_t si = 0; si < n_small; si++) {
            uint32_t bid = (uint32_t)(si + 1);
            bool has_r1 = small_r1_alive[si];
            bool has_hv = (hpos < alive_heavy.size() && nodes[alive_heavy[hpos]].base_id == bid);
            if (!has_r1 && !has_hv) continue;
            stamp++;
            if (has_r1) {
                max_exp[bid] = 1;
                int len = factor_r1_plus1(odd_small[si]);
                for (int k = 0; k < len; k++) {
                    uint32_t rid = r1_rid_buf[k];
                    uint8_t v = r1_v_buf[k];
                    stamp_arr[rid] = stamp; max_b[rid] = v; cap_ub[rid] += v;
                }
            }
            while (hpos < alive_heavy.size() && nodes[alive_heavy[hpos]].base_id == bid) {
                const auto& nd = nodes[alive_heavy[hpos]];
                if (nd.e > max_exp[bid]) max_exp[bid] = nd.e;
                for (uint8_t k = 0; k < nd.fac_len; k++) {
                    uint32_t pk = fac_pool[nd.fac_off + k];
                    uint32_t rid = pk >> 6;
                    uint8_t v = (uint8_t)(pk & 63U);
                    if (stamp_arr[rid] != stamp) {
                        stamp_arr[rid] = stamp; max_b[rid] = v; cap_ub[rid] += v;
                    } else if (v > max_b[rid]) {
                        cap_ub[rid] += (uint32_t)(v - max_b[rid]); max_b[rid] = v;
                    }
                }
                hpos++;
            }
        }

        // Remaining heavy nodes (big_primes, base_id >= 1 + n_small)
        while (hpos < alive_heavy.size()) {
            uint32_t bid = nodes[alive_heavy[hpos]].base_id;
            stamp++;
            while (hpos < alive_heavy.size() && nodes[alive_heavy[hpos]].base_id == bid) {
                const auto& nd = nodes[alive_heavy[hpos]];
                if (nd.e > max_exp[bid]) max_exp[bid] = nd.e;
                for (uint8_t k = 0; k < nd.fac_len; k++) {
                    uint32_t pk = fac_pool[nd.fac_off + k];
                    uint32_t rid = pk >> 6;
                    uint8_t v = (uint8_t)(pk & 63U);
                    if (stamp_arr[rid] != stamp) {
                        stamp_arr[rid] = stamp; max_b[rid] = v; cap_ub[rid] += v;
                    } else if (v > max_b[rid]) {
                        cap_ub[rid] += (uint32_t)(v - max_b[rid]); max_b[rid] = v;
                    }
                }
                hpos++;
            }
        }

        // Filter heavy nodes + small_r1_alive
        vector<uint32_t> next_heavy;
        next_heavy.reserve(alive_heavy.size());
        for (uint32_t idx : alive_heavy) {
            auto& nd = nodes[idx];
            if (nd.base_id > 0 && nd.e > cap_ub[nd.base_id]) {
                nd.alive = false;
                continue;
            }
            bool ok = true;
            for (uint8_t k = 0; k < nd.fac_len; k++) {
                uint32_t pk = fac_pool[nd.fac_off + k];
                uint32_t rid = pk >> 6;
                uint8_t v = (uint8_t)(pk & 63U);
                if (v > max_exp[rid]) { ok = false; break; }
            }
            if (!ok) nd.alive = false;
            else next_heavy.push_back(idx);
        }

        size_t next_r1 = 0;
        for (size_t si = 0; si < n_small; si++) {
            if (!small_r1_alive[si]) continue;
            uint32_t bid = (uint32_t)(si + 1);
            if (1 > cap_ub[bid]) { small_r1_alive[si] = 0; continue; }
            int len = factor_r1_plus1(odd_small[si]);
            bool ok = true;
            for (int k = 0; k < len; k++) {
                if (r1_v_buf[k] > max_exp[r1_rid_buf[k]]) { ok = false; break; }
            }
            if (!ok) small_r1_alive[si] = 0;
            else next_r1++;
        }

        if (next_heavy.size() == alive_heavy.size() && next_r1 == n_r1_alive) break;
        alive_heavy.swap(next_heavy);
        n_r1_alive = next_r1;
    }

    struct OutNode { uint64_t q, p; uint8_t e; };
    vector<OutNode> p2_out, odd_out;
    for (uint32_t idx : alive_heavy) {
        const auto& nd = nodes[idx];
        if (nd.base_id == 0) p2_out.push_back({nd.q, 2, nd.e});
        else {
            uint64_t p = (nd.base_id <= n_small) ? (uint64_t)odd_small[nd.base_id - 1]
                                                 : big_primes[nd.base_id - 1 - n_small];
            odd_out.push_back({nd.q, p, nd.e});
        }
    }
    for (size_t si = 0; si < n_small; si++) {
        if (small_r1_alive[si]) {
            uint64_t p = odd_small[si];
            odd_out.push_back({p, p, 1});
        }
    }
    sort(p2_out.begin(), p2_out.end(), [](const OutNode& a, const OutNode& b){ return a.q < b.q; });
    sort(odd_out.begin(), odd_out.end(), [](const OutNode& a, const OutNode& b){ return a.q < b.q; });

    auto t_end = chrono::steady_clock::now();
    cerr << "B=" << B << ": total=" << chrono::duration<double>(t_end - t0).count()
         << "s | P2=" << p2_out.size() << " ODD=" << odd_out.size()
         << " TOTAL=" << (p2_out.size() + odd_out.size()) << "\n";

    if (!out_path.empty()) {
        ofstream fout(out_path);
        fout << "SURVIVORS:\n";
        for (auto& x : p2_out) fout << "P2 " << (int)x.e << " " << x.q << "\n";
        for (auto& x : odd_out) fout << "ODD " << x.q << " " << x.p << " " << (int)x.e << "\n";
    }
    return 0;
}
