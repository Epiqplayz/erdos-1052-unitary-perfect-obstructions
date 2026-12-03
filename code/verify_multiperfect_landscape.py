#!/usr/bin/env python3
"""
Independent Exact-Rational Verifier for Objective 6 (`unitary_multiperfect_landscape.json`).
"""
import json
from fractions import Fraction
from pathlib import Path


def sigma_star_exact(n: int) -> int:
    res = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            q = 1
            while x % d == 0:
                x //= d
                q *= d
            res *= (q + 1)
        d += 1 if d == 2 else 2
    if x > 1:
        res *= (x + 1)
    return res


def main():
    root = Path(__file__).resolve().parents[2]
    cert = json.loads((root / "certificates" / "unitary_multiperfect_landscape.json").read_text())

    for hit in cert["multiperfect_hits_upto_3e7"]:
        n, k = hit["n"], hit["k"]
        assert sigma_star_exact(n) == k * n and k == 2

    for sd in cert["small_defect_near_perfect_upto_3e7_abs_diff_le_2"]:
        n = sd["n"]
        s = sigma_star_exact(n)
        assert s == sd["sigma_star"] and s - 2 * n == sd["sigma_star_minus_2n"]

    for group in ("record_deficient_near_misses_upto_3e7", "record_abundant_near_misses_upto_3e7"):
        prev_err = Fraction(10, 1)
        for row in cert[group]:
            n = row["n"]
            s = sigma_star_exact(n)
            assert s == row["sigma_star"] and s - 2 * n == row["diff"]
            err = abs(Fraction(s - 2 * n, n))
            assert err < prev_err
            prev_err = err

    for cm in cert["constructive_sylvester_near_misses"]:
        comps = cm["components"]
        assert len(comps) == cm["omega"]
        ratio = Fraction(1, 1)
        bases = set()
        for q in comps:
            # Verify prime power and distinct bases:
            d = 2
            x = q
            while d * d <= x and x % d != 0:
                d += 1 if d == 2 else 2
            b = d if d * d <= x else x
            while x % b == 0:
                x //= b
            assert x == 1 and b not in bases
            bases.add(b)
            ratio *= Fraction(q + 1, q)
        diff_frac = ratio - 2
        s_str = cm["sigma_star_over_n_minus_2"]
        sign = 1 if s_str.startswith("+") else -1
        num_s, den_s = map(int, s_str[1:].split("/"))
        assert diff_frac == Fraction(sign * num_s, den_s)

    print("[VERIFIED] Objective 6 multiperfect & near-miss landscape certificate verified in exact rationals.")


if __name__ == "__main__":
    main()
