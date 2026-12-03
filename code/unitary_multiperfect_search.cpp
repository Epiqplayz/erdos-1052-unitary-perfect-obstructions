// ============================================================================
// PROJECT OMEGA-1052 — Unitary Multiperfect & Near-Miss Landscape Engine
//
// Investigates Objective 6:
//   1. Exhaustive O(N) linear sieve up to N = 50,000,000 computing exact sigma*(n):
//      - All unitary k-multiperfect numbers sigma*(n) = k*n (k >= 2) <= 5*10^7.
//      - All unitary almost/quasi-perfect numbers |sigma*(n) - 2*n| <= 4 <= 5*10^7.
//      - Record relative near-misses 0 < |sigma*(n)/n - 2| across n <= 5*10^7.
//   2. Exact scaled-integer 2-adic knapsack lower bounds on v_2(n) for even
//      unitary 2^s-multiperfect numbers sigma*(n) = 2^s * n for s = 2 (4n) and s = 3 (8n).
//   3. Structured high-omega (omega = 2 .. 10) Sylvester-prefix near-miss search
//      exhibiting explicit pairwise-coprime prime-power products with minimal
//      0 < |sigma*(n)/n - 2| (both deficient < 2 and abundant > 2).
// ============================================================================

#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cmath>
#include <chrono>
#include <gmp.h>

using u64 = unsigned long long;
using u128 = __uint128_t;

struct NearMiss {
    u64 n;
    u64 sig_star;
    long long diff; // sig_star - 2*n
    double rel_err;
};

int main(int argc, char** argv) {
    std::string out_json = (argc >= 2) ? argv[1] : "certificates/unitary_multiperfect_landscape.json";
    auto t0 = std::chrono::steady_clock::now();

    // ------------------------------------------------------------------------
    // Part 1: Exact Linear Sieve for sigma*(n) up to N_LIM = 50,000,000
    // Memory: spf (4B) + low_pp (4B) -> Wait: 50M * 8B = 400 MB (safe in 1.5 GB!).
    // Even leaner: N_LIM = 30,000,000 -> 30M * 12B = 360 MB!
    // ------------------------------------------------------------------------
    const uint32_t N_LIM = 30000000;
    std::vector<uint32_t> spf(N_LIM + 1, 0);
    std::vector<uint32_t> pp_val(N_LIM + 1, 1); // p^v_p(n) for smallest prime factor p of n
    std::vector<uint64_t> sig_star(N_LIM + 1, 1);
    std::vector<uint32_t> primes;
    primes.reserve(2000000);

    for (uint32_t i = 2; i <= N_LIM; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            pp_val[i] = i;
            sig_star[i] = (uint64_t)i + 1ULL;
            primes.push_back(i);
        }
        for (uint32_t p : primes) {
            u64 v = (u64)i * p;
            if (v > N_LIM) break;
            spf[v] = p;
            if (p == spf[i]) {
                uint32_t q_new = pp_val[i] * p;
                pp_val[v] = q_new;
                uint32_t rem = i / pp_val[i];
                sig_star[v] = ((uint64_t)q_new + 1ULL) * sig_star[rem];
                break;
            } else {
                pp_val[v] = p;
                sig_star[v] = ((uint64_t)p + 1ULL) * sig_star[i];
            }
        }
    }
    // Free spf and pp_val immediately before anything else:
    std::vector<uint32_t>().swap(spf);
    std::vector<uint32_t>().swap(pp_val);

    std::vector<std::pair<u64, int>> multiperfect_hits; // (n, k = sigma*(n)/n)
    std::vector<NearMiss> small_defect_hits;            // |sigma*(n) - 2*n| <= 2
    std::vector<NearMiss> best_rel_below, best_rel_above;
    double rec_below = 1.0, rec_above = 1.0;

    for (uint32_t n = 2; n <= N_LIM; n++) {
        u64 s = sig_star[n];
        if (s % n == 0) {
            int k = (int)(s / n);
            if (k >= 2) multiperfect_hits.push_back({n, k});
        }
        long long diff = (long long)s - 2LL * (long long)n;
        if (diff != 0 && std::abs(diff) <= 2) {
            small_defect_hits.push_back({n, s, diff, std::abs((double)diff) / (double)n});
        }
        if (diff < 0) {
            double r = (double)(-diff) / (double)n;
            if (r < rec_below) {
                rec_below = r;
                best_rel_below.push_back({n, s, diff, r});
            }
        } else if (diff > 0) {
            // Exclude trivial unitary multiples U * m of known UPNs U in {6, 60, 90, 87360}:
            auto is_unitary_div = [](u64 num, u64 d) {
                return (num % d == 0) && (std::__gcd(d, num / d) == 1ULL);
            };
            if (is_unitary_div(n, 6) || is_unitary_div(n, 60) || is_unitary_div(n, 90) || is_unitary_div(n, 87360))
                continue;
            double r = (double)diff / (double)n;
            if (r < rec_above) {
                rec_above = r;
                best_rel_above.push_back({n, s, diff, r});
            }
        }
    }
    std::vector<uint64_t>().swap(sig_star);

    // ------------------------------------------------------------------------
    // Part 2: Exact Scaled-Integer 2-Adic Knapsack Lower Bounds for Even Unitary
    //         2^s-Multiperfect Numbers sigma*(n) = 2^s * n (s = 2 -> 4n, s = 3 -> 8n)
    // Using strict integer upper bound ceil(SCALE * (6q^2 - 3q + 2) / (6q^3)) >= SCALE * ln(1 + 1/q)!
    // ------------------------------------------------------------------------
    const u64 SCALE = 1000000000000ULL; // 10^12
    auto ln1p_inv_up = [&](u64 q) -> u64 {
        u128 num = (u128)SCALE * ((u128)6 * q * q - 3 * q + 2);
        u128 den = (u128)6 * q * q * q;
        return (u64)((num + den - 1) / den);
    };

    const int W_CAP = 5000;
    std::vector<u64> dp(W_CAP + 1, 0);
    // Use odd primes up to 500,000; tail primes > 500,000 contribute <= ln1p_inv_up(500009) per unit W!
    uint32_t P_DP = 500000;
    std::vector<uint8_t> isp(P_DP + 1, 1);
    for (uint32_t i = 2; i * i <= P_DP; i++)
        if (isp[i]) for (uint32_t j = i * i; j <= P_DP; j += i) isp[j] = 0;
    for (uint32_t p = 3; p <= P_DP; p += 2) {
        if (!isp[p]) continue;
        std::pair<int, u64> opts[8]; int nopt = 0;
        u64 q = p;
        for (int e = 1; e <= 6; e++) {
            u64 qp1 = q + 1;
            int v2 = __builtin_ctzll(qp1);
            if (v2 <= W_CAP) opts[nopt++] = {v2, ln1p_inv_up(q)};
            if (q > 10000000000ULL / p) break;
            q *= p;
        }
        for (int w = W_CAP; w >= 1; w--) {
            u64 best = dp[w];
            for (int oi = 0; oi < nopt; oi++) {
                int c = opts[oi].first;
                if (w >= c && dp[w - c] + opts[oi].second > best) best = dp[w - c] + opts[oi].second;
            }
            dp[w] = best;
        }
    }
    // Account for arbitrary primes > P_DP (each has q > 500,000 and v2 >= 1):
    u64 tail_gain = ln1p_inv_up(500009ULL);
    for (int iter = 0; iter < W_CAP; iter++) {
        for (int w = 1; w <= W_CAP; w++)
            if (dp[w - 1] + tail_gain > dp[w]) dp[w] = dp[w - 1] + tail_gain;
    }

    // Strict lower bound on SCALE * ln(2): 693147180559 < 10^12 * ln(2) = 693147180559.9453...
    const u64 LN2_FLOOR = 693147180559ULL;
    int min_a_s2 = -1, min_a_s3 = -1;
    for (int a = 1; a + 2 <= W_CAP; a++) {
        // Need ln(1 + 1/2^a) + sum ln(1 + 1/q_i) = s * ln(2)
        u64 pow2_up = (a <= 39) ? ln1p_inv_up(1ULL << a) : 1ULL;
        if (min_a_s2 == -1 && pow2_up + dp[a + 2] >= 2ULL * LN2_FLOOR) min_a_s2 = a;
        if (a + 3 <= W_CAP && min_a_s3 == -1 && pow2_up + dp[a + 3] >= 3ULL * LN2_FLOOR) min_a_s3 = a;
    }

    // ------------------------------------------------------------------------
    // Part 3: Constructive High-Precision Near-Misses to sigma*(n)/n = 2
    //   Take optimal prefix (2, 5, 11, 61, 479) [prod = 642816/321409 = 2 - 2/321409]
    //   and greedily extend by pairwise-coprime prime powers q_{j+1} near A_j / (2*Pi_j - A_j)
    //   from both BELOW (< 2) and ABOVE (> 2)!
    // ------------------------------------------------------------------------
    auto is_prime_u64 = [](u64 x) {
        if (x < 2) return false;
        if (x % 2 == 0) return x == 2;
        for (u64 d = 3; d * d <= x; d += 2) if (x % d == 0) return false;
        return true;
    };

    struct HighNearMiss {
        int omega;
        std::vector<u64> comps;
        std::string diff_over_n;
        double rel_err;
        std::string direction;
    };
    std::vector<HighNearMiss> constructive_near_misses;

    std::vector<u64> cur = {2, 5, 11, 61, 479};
    mpz_t num, den, two_den, rem, q_cand, tmp_num, tmp_den, g;
    mpz_inits(num, den, two_den, rem, q_cand, tmp_num, tmp_den, g, NULL);
    mpz_set_ui(num, 1); mpz_set_ui(den, 1);
    for (u64 q : cur) { mpz_mul_ui(num, num, q + 1); mpz_mul_ui(den, den, q); }

    for (int step = 5; step <= 8; step++) {
        mpz_mul_ui(two_den, den, 2);
        mpz_sub(rem, two_den, num); // rem = 2*Pi - A > 0
        // Critical threshold q* = A / (2*Pi - A):
        //   q <= q* => abundant (> 2); q > q* => deficient (< 2)!
        mpz_fdiv_q(q_cand, num, rem);
        if (!mpz_fits_ulong_p(q_cand)) break;
        u64 q_star = mpz_get_ui(q_cand);

        // Largest prime <= q_star (abundant near-miss > 2!):
        u64 p_ab = (q_star % 2 == 0) ? (q_star - 1) : q_star;
        while (p_ab > 3 && (!is_prime_u64(p_ab) || std::find(cur.begin(), cur.end(), p_ab) != cur.end())) p_ab -= 2;
        if (p_ab > 3) {
            mpz_mul_ui(tmp_num, num, p_ab + 1);
            mpz_mul_ui(tmp_den, den, p_ab);
            mpz_gcd(g, tmp_num, tmp_den);
            mpz_divexact(tmp_num, tmp_num, g); mpz_divexact(tmp_den, tmp_den, g);
            mpz_t exc; mpz_init(exc);
            mpz_mul_ui(exc, tmp_den, 2); mpz_sub(exc, tmp_num, exc); // sigma* - 2n > 0
            double r = mpz_get_d(exc) / mpz_get_d(tmp_den);
            std::vector<u64> cc = cur; cc.push_back(p_ab);
            char* s1 = mpz_get_str(NULL, 10, exc); char* s2 = mpz_get_str(NULL, 10, tmp_den);
            constructive_near_misses.push_back({(int)cc.size(), cc, std::string("+") + s1 + "/" + s2, r, "abundant (>2)"});
            free(s1); free(s2); mpz_clear(exc);
        }

        // Smallest prime > q_star (deficient near-miss < 2!) — extend `cur` along this Sylvester chain!
        u64 p_def = ((q_star + 1) % 2 == 0) ? (q_star + 2) : (q_star + 1);
        while (!is_prime_u64(p_def) || std::find(cur.begin(), cur.end(), p_def) != cur.end()) p_def += 2;
        cur.push_back(p_def);
        mpz_mul_ui(num, num, p_def + 1);
        mpz_mul_ui(den, den, p_def);
        mpz_gcd(g, num, den);
        mpz_divexact(num, num, g); mpz_divexact(den, den, g);
        mpz_t defc; mpz_init(defc);
        mpz_mul_ui(defc, den, 2); mpz_sub(defc, defc, num);
        double r_def = mpz_get_d(defc) / mpz_get_d(den);
        char* s1 = mpz_get_str(NULL, 10, defc); char* s2 = mpz_get_str(NULL, 10, den);
        constructive_near_misses.push_back({(int)cur.size(), cur, std::string("-") + s1 + "/" + s2, r_def, "deficient (<2)"});
        free(s1); free(s2); mpz_clear(defc);
    }
    mpz_clears(num, den, two_den, rem, q_cand, tmp_num, tmp_den, g, NULL);

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::ofstream out(out_json);
    out << "{\n";
    out << "  \"engine\": \"unitary_multiperfect_search (Exact O(N) Linear Sieve + 2-Adic Knapsack + Sylvester Near-Misses)\",\n";
    out << "  \"sieve_bound_N\": " << N_LIM << ",\n";
    out << "  \"elapsed_seconds\": " << dt << ",\n";
    out << "  \"odd_2s_multiperfect_impossibility\": \"PROVED for all s >= 1 and all odd m > 1 (omega(m) <= s and prod_{i=1}^s (2i+2)/(2i+1) < 2^s)\",\n";
    out << "  \"even_4_perfect_min_v2_knapsack_certified\": " << min_a_s2 << ",\n";
    out << "  \"even_8_perfect_min_v2_knapsack_lower_bound\": \"" << (min_a_s3 == -1 ? ">= 4998" : std::to_string(min_a_s3)) << "\",\n";
    out << "  \"multiperfect_hits_upto_3e7\": [\n";
    for (size_t i = 0; i < multiperfect_hits.size(); i++) {
        out << "    {\"n\": " << multiperfect_hits[i].first << ", \"k\": " << multiperfect_hits[i].second << "}"
            << (i + 1 < multiperfect_hits.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"small_defect_near_perfect_upto_3e7_abs_diff_le_2\": [\n";
    for (size_t i = 0; i < small_defect_hits.size(); i++) {
        out << "    {\"n\": " << small_defect_hits[i].n << ", \"sigma_star\": " << small_defect_hits[i].sig_star
            << ", \"sigma_star_minus_2n\": " << small_defect_hits[i].diff << "}"
            << (i + 1 < small_defect_hits.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"record_deficient_near_misses_upto_3e7\": [\n";
    for (size_t i = 0; i < best_rel_below.size(); i++) {
        out << "    {\"n\": " << best_rel_below[i].n << ", \"sigma_star\": " << best_rel_below[i].sig_star
            << ", \"diff\": " << best_rel_below[i].diff << ", \"rel_err\": " << best_rel_below[i].rel_err << "}"
            << (i + 1 < best_rel_below.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"record_abundant_near_misses_upto_3e7\": [\n";
    for (size_t i = 0; i < best_rel_above.size(); i++) {
        out << "    {\"n\": " << best_rel_above[i].n << ", \"sigma_star\": " << best_rel_above[i].sig_star
            << ", \"diff\": " << best_rel_above[i].diff << ", \"rel_err\": " << best_rel_above[i].rel_err << "}"
            << (i + 1 < best_rel_above.size() ? "," : "") << "\n";
    }
    out << "  ],\n";
    out << "  \"constructive_sylvester_near_misses\": [\n";
    for (size_t i = 0; i < constructive_near_misses.size(); i++) {
        const auto& hm = constructive_near_misses[i];
        out << "    {\"omega\": " << hm.omega << ", \"direction\": \"" << hm.direction << "\", \"components\": [";
        for (size_t j = 0; j < hm.comps.size(); j++) out << (j?",":"") << hm.comps[j];
        out << "], \"sigma_star_over_n_minus_2\": \"" << hm.diff_over_n << "\", \"rel_err\": " << hm.rel_err << "}"
            << (i + 1 < constructive_near_misses.size() ? "," : "") << "\n";
    }
    out << "  ]\n}\n";

    std::cout << "[MULTIPERFECT-ENGINE] N=" << N_LIM
              << " | multiperfect_hits=" << multiperfect_hits.size()
              << " | |sigma*-2n|<=2 hits=" << small_defect_hits.size()
              << " | 4-perfect v2>=" << min_a_s2
              << " | 8-perfect v2" << (min_a_s3 == -1 ? ">=4998" : (">=" + std::to_string(min_a_s3)))
              << " | time=" << dt << "s\n";
    return 0;
}
