#!/usr/bin/env python3
"""
PROJECT OMEGA-1052 — Zero-Dependency Pure-Integer Farkas Dual Verifier (v2)
Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

Independently verifies ALL THREE infinite-horizon cutting-plane Farkas dual certificates:
  - `certificates/farkas_no3_certificate.json` (3 does not divide n)
  - `certificates/farkas_coprime15_certificate.json` (gcd(n, 15) = 1)
  - `certificates/farkas_delta2_zero_certificate.json` (Delta_2(n) = 0, n != 90)
using ONLY Python's built-in arbitrary-precision `int`, `fractions.Fraction`,
and `json`. ZERO floating-point operations, ZERO math.log, ZERO scipy/numpy/sympy!
"""

import json
import time
from collections import defaultdict
from fractions import Fraction


def sieve_primes_upto(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    d = 2
    while d * d <= limit:
        if is_p[d]:
            is_p[d * d : limit + 1 : d] = bytearray(len(range(d * d, limit + 1, d)))
        d += 1
    return [i for i in range(2, limit + 1) if is_p[i]]


def v_p(x: int, p: int) -> int:
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def exact_ln1p_inv_upper(q: int, scale: int) -> int:
    return ceil_div(scale * (6 * q * q - 3 * q + 2), 6 * q * q * q)


LN2_LOW_9 = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(9))


def exact_ln_q_lower(q: int, ln_scale: int) -> int:
    m = q.bit_length() - 1
    num_z = q - (1 << m)
    den_z = q + (1 << m)
    S_FIX = 10**14
    ln2_fix = (S_FIX * LN2_LOW_9.numerator) // LN2_LOW_9.denominator
    tot_fix = m * ln2_fix
    term = (2 * S_FIX * num_z) // den_z
    nz2 = num_z * num_z
    dz2 = den_z * den_z
    for k in range(9):
        tot_fix += term // (2 * k + 1)
        term = (term * nz2) // dz2
    return (tot_fix * ln_scale) // S_FIX


def exact_ln10_upper() -> Fraction:
    ln2_up = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(20)) + Fraction(1, 3 ** 40)
    ln54_up = sum(Fraction(2, (2 * k + 1) * (9 ** (2 * k + 1))) for k in range(15)) + Fraction(1, 9 ** 30)
    return 3 * ln2_up + ln54_up


def allowed_exp(mode: str, p: int, e: int) -> bool:
    if mode == "no3":
        return pow(p, e, 3) == 1
    if mode == "coprime15":
        return pow(p, e, 3) == 1 and pow(p, e, 5) != 4
    if mode == "delta2_zero":
        return not (p % 4 == 3 and e % 2 == 1)
    raise ValueError(f"Unknown mode {mode}")


def get_M(p: int, S_max: int) -> int:
    if p <= 499:
        return 8
    if p <= 3000:
        return 6
    if p < S_max:
        return 4
    return 0


def verify_base_regimes_exact():
    """Independently certifies small-a base regimes in 100% exact Fraction / int DP."""
    primes = sieve_primes_upto(6000)

    # 1. Mode `no3` (and automatically `coprime15`, since gcd(n,15)=1 => 3 \nmid n):
    #    prove no solution with 3 \nmid n exists for EVEN a in [2, 240]:
    SCALE = 10**12
    W_MAX = 241
    dp = [0] * (W_MAX + 1)
    for p in primes:
        if p < 5:
            continue
        opts = []
        if p % 12 == 1:
            opts.append((1, exact_ln1p_inv_upper(p, SCALE)))
        elif p % 3 == 2:
            opts.append((1, exact_ln1p_inv_upper(p * p, SCALE)))
        else:  # p % 12 == 7
            opts.append((v_p(p + 1, 2), exact_ln1p_inv_upper(p, SCALE)))
            opts.append((1, exact_ln1p_inv_upper(p * p, SCALE)))
        for w in range(W_MAX, 0, -1):
            best = dp[w]
            for c_v2, gain in opts:
                if w >= c_v2 and dp[w - c_v2] + gain > best:
                    best = dp[w - c_v2] + gain
            dp[w] = best

    ln2_low = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(25))
    ln2_floor = (SCALE * ln2_low.numerator) // ln2_low.denominator
    for a in range(2, 241, 2):
        lhs_max = exact_ln1p_inv_upper(1 << a, SCALE) + dp[a + 1]
        assert lhs_max < ln2_floor, f"Base regime no3 failed at a={a}"

    # 2. Mode `delta2_zero`: prove no solution exists for 2 <= a <= 28 in exact Fraction arithmetic:
    cands = sorted([p if p % 4 == 1 else p * p for p in primes if p >= 3])
    prod_odd = Fraction(cands[0] + 1, cands[0]) * Fraction(cands[1] + 1, cands[1])
    for a in range(2, 29):
        q_new = cands[a]
        prod_odd *= Fraction(q_new + 1, q_new)
        tot = Fraction((1 << a) + 1, 1 << a) * prod_odd
        assert tot < 2, f"Base regime delta2_zero failed at a={a}"


def verify_certificate(cert_path: str):
    t0 = time.time()
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    mode = cert["mode"]
    P_cut = cert["P_cut"]
    S_max = cert["S_max"]
    p_next = cert["p_next"]
    a_cut = cert["a_base_cutoff"]
    SCALE = cert["scale"]
    LN_N_SCALE = cert["ln_n_scale"]

    primes = sieve_primes_upto(p_next + 100)
    assert p_next in primes and p_next > P_cut
    for q_between in [pr for pr in primes if P_cut < pr < p_next]:
        assert not allowed_exp(mode, q_between, 1), f"Missed admissible prime {q_between} between P_cut and p_next!"

    start_p = 5 if mode == "no3" else (7 if mode == "coprime15" else 3)
    all_p = [p for p in primes if start_p <= p < P_cut]

    var_info = []  # (p, e_min, v2c, G_int, is_z_tail, cap_exact, q_min_val, q_exp)
    by_p = defaultdict(list)
    qexp_to_var = {}

    for p in all_p:
        M_p = get_M(p, S_max)
        if M_p > 0:
            for e in range(1, M_p):
                if not allowed_exp(mode, p, e):
                    continue
                q = p ** e
                v2c = 1 if (mode == "delta2_zero" or e % 2 == 0) else v_p(p + 1, 2)
                idx = len(var_info)
                var_info.append((p, e, v2c, exact_ln1p_inv_upper(q, SCALE), False, e, q, q))
                by_p[p].append(idx)
                qexp_to_var[q] = idx
            e_min = M_p
            while not allowed_exp(mode, p, e_min):
                e_min += 1
            q_min = p ** e_min
            idx = len(var_info)
            var_info.append((p, e_min, 1, exact_ln1p_inv_upper(q_min, SCALE), True, 0, q_min, None))
            by_p[p].append(idx)
        else:
            e1 = 1
            while not allowed_exp(mode, p, e1):
                e1 += 1
            q1 = p ** e1
            v2c1 = 1 if (mode == "delta2_zero" or e1 % 2 == 0) else v_p(p + 1, 2)
            q_exp_val = q1 if q1 <= 4 * 10**18 else None
            i1 = len(var_info)
            var_info.append((p, e1, v2c1, exact_ln1p_inv_upper(q1, SCALE), False, e1, q1, q_exp_val))
            by_p[p].append(i1)
            if q_exp_val is not None:
                qexp_to_var[q1] = i1
            e2 = e1 + 1
            while not allowed_exp(mode, p, e2):
                e2 += 1
            q2 = p ** e2
            i2 = len(var_info)
            var_info.append((p, e2, 1, exact_ln1p_inv_upper(q2, SCALE), True, 0, q2, None))
            by_p[p].append(i2)

    tail_idx = len(var_info)
    var_info.append((0, 1, 1, exact_ln1p_inv_upper(p_next, SCALE), True, 0, p_next, None))
    num_vars = len(var_info)

    ln2_low = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(28))
    target_frac = ln2_low - Fraction(1, 1 << a_cut)
    target_int_check = (SCALE * target_frac.numerator) // target_frac.denominator
    assert cert["target_int"] <= target_int_check, "Invalid target_int!"
    T_INT = cert["target_int"]

    ln2_int = exact_ln_q_lower(2, LN_N_SCALE)

    for obj in cert["objectives"]:
        oname = obj["objective"]
        DS = obj["dual_scale"]
        u_prod = obj["u_prod"]
        assert u_prod >= 0

        if oname == "W_eq_a_plus_1":
            c_int = [v[2] for v in var_info]
            sub_c = 0
        elif oname == "omega_odd":
            c_int = [1] * num_vars
            sub_c = 0
        elif oname == "scaled_ln_n":
            c_int = [v[2] * ln2_int + exact_ln_q_lower(v[6], LN_N_SCALE) for v in var_info]
            sub_c = ln2_int + 1
            assert obj["subtract_const"] >= sub_c
        else:
            raise AssertionError(f"Unknown objective {oname}")

        atu = [-v[3] * u_prod for v in var_info]
        utb = -T_INT * u_prod

        for p_b, u_val in obj["active_base_duals"]:
            assert u_val >= 0 and p_b in by_p
            utb += u_val * 1
            for idx in by_p[p_b]:
                atu[idx] += u_val

        for cap in obj["active_capacity_duals"]:
            s = cap["s"]
            u_val = cap["u"]
            sub_qs = cap["subset_qs"]
            assert u_val >= 0 and s in by_p
            assert len(sub_qs) == len(set(sub_qs)), "Duplicate q in subset cut!"
            M_A = 0
            for qq in sub_qs:
                idx = qexp_to_var[qq]
                assert var_info[idx][0] != s, "Base equals s in subset cut!"
                vs = v_p(qq + 1, s)
                assert vs >= 1, "Zero s-valuation in subset cut!"
                M_A += vs
                atu[idx] += u_val * vs
            for s_idx in by_p[s]:
                if var_info[s_idx][4]:
                    atu[s_idx] -= u_val * M_A
                elif var_info[s_idx][5] > 0:
                    atu[s_idx] -= u_val * min(M_A, var_info[s_idx][5])

        assert DS * c_int[tail_idx] + atu[tail_idx] >= 0, "Tail column dual infeasibility!"

        w_sum = 0
        for j in range(num_vars - 1):
            slack = DS * c_int[j] + atu[j]
            if slack < 0:
                w_sum += (-slack)

        exact_lb_num = -utb - w_sum - DS * obj["subtract_const"]
        assert exact_lb_num == obj["certified_numerator"], "Certified numerator mismatch!"
        int_ceil = (exact_lb_num + DS - 1) // DS if exact_lb_num % DS != 0 else (exact_lb_num // DS)

        extra = ""
        if oname == "scaled_ln_n":
            ln_n_frac = Fraction(exact_lb_num, DS * LN_N_SCALE)
            log10_n_frac = ln_n_frac / exact_ln10_upper()
            log10_floor = log10_n_frac.numerator // log10_n_frac.denominator
            extra = f" => CERTIFIED n > 10^{log10_floor}!"
        print(f"  [PURE-INTEGER FARKAS VERIFIED] {mode}:{oname} >= {exact_lb_num}/{DS} "
              f"(integer >= {int_ceil}){extra}")

    print(f"Verified {cert_path} in {time.time() - t0:.2f}s (ZERO float / ZERO solver trust).")


if __name__ == "__main__":
    print("Step 1: Verifying small-a base regimes in exact integer/rational arithmetic...")
    verify_base_regimes_exact()
    print("  [PURE-INTEGER BASE REGIMES VERIFIED] no3/coprime15 (2 <= a <= 240 even) & delta2_zero (2 <= a <= 28) OK!")
    verify_certificate("certificates/farkas_no3_certificate.json")
    verify_certificate("certificates/farkas_coprime15_certificate.json")
    verify_certificate("certificates/farkas_delta2_zero_certificate.json")
