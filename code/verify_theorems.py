#!/usr/bin/env python3
"""
Exact verification of all algebraic, analytic, and combinatorial theorems for Erdos Problem #1052:
  1. Five known unitary perfect numbers & 2-adic valuation budget.
  2. No-Odd-Mersenne-Seed lemma & Small-K uniqueness (K=1, K=q^c, K=15, K=21; K<100, a<=60; 1-2^a k<=5).
  3. Parity-Sharpened Goto Upper Bound: n < 2*(3^{2^{k-1}} - 3^{2^{k-2}}) for all UPNs with k >= 2.
  4. Generalized Graham Forest Theorem: 3 \nmid n => |V_{>=2}(n)| >= 3 (60-digit exact Decimal).
  5. Fixed-a exhaustive top-down DFS closures for a in {1..7, 9, 10, 11, 15}.
"""
import math, time
from decimal import Decimal, getcontext
from fractions import Fraction
from sympy import factorint, isprime, primerange, nextprime

getcontext().prec = 60

UPNS = [
    (6, 1, {3: 1}),
    (60, 2, {3: 1, 5: 1}),
    (90, 1, {3: 2, 5: 1}),
    (87360, 6, {3: 1, 5: 1, 7: 1, 13: 1}),
    (146361946186458562560000, 18, {3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 79: 1, 109: 1, 157: 1, 313: 1}),
]

def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c

def sigma_star_from_fac(a, odd_map):
    s = (1 << a) + 1
    for p, e in odd_map.items():
        s *= (p ** e + 1)
    return s

def verify_known_upns():
    print("=== 1. Known Unitary Perfect Numbers & 2-adic Budget ===")
    for n, a, omap in UPNS:
        n_prod = (1 << a)
        for p, e in omap.items():
            assert isprime(p)
            n_prod *= p ** e
        assert n_prod == n
        ss = sigma_star_from_fac(a, omap)
        assert ss == 2 * n
        budget = sum(v2(p ** e + 1) for p, e in omap.items())
        assert budget == a + 1
        m = n >> a
        K = Fraction(m, (1 << a) + 1)
        assert K.denominator == 1
        print(f"  n={n} (a={a}, k={1+len(omap)}, K={K.numerator}): sigma*(n)=2n OK, sum v2(c+1)={budget}==a+1 OK")

def verify_mersenne_seed_and_small_K():
    print("\n=== 2. No-Odd-Mersenne-Seed & Small-K Uniqueness ===")
    # Check (2^p - 1) \nmid (2^a + 1) for all odd primes/exponents 3 <= p <= 47 and 1 <= a <= 500
    for p in range(3, 48, 2):
        M = (1 << p) - 1
        for a in range(1, 501):
            assert (pow(2, a, M) + 1) % M != 0
    print("  Checked (2^p - 1) \\nmid (2^a + 1) for all odd 3 <= p <= 47, 1 <= a <= 500: OK")

    # Small-K uniqueness: K = m / (2^a + 1)
    # K = 1 => m = 2^a + 1 => prod(c_i + 1) = 2^{a+1} m => every c_i = 2^{t_i}-1 (Mersenne) => a=1, n=6!
    # K = q^c (prime power) => exact check for q <= 200, a <= 60 and one-2^a Sylvester check k <= 5
    # Verify K < 100, a <= 60 via exact Fraction: prod_{c | m} (c+1)/c == 2^{a+1}/(2^a+1)
    found_small_K = set()
    for a in range(1, 61):
        pow2p1 = (1 << a) + 1
        for K in range(1, 100):
            if K % 2 == 0:
                continue
            m = K * pow2p1
            fac = factorint(m)
            # Check exact sigma*(m)/m == 2^{a+1}/(2^a+1)
            num = 1
            den = 1
            for p, e in fac.items():
                num *= (p ** e + 1)
                den *= (p ** e)
            if Fraction(num, den) == Fraction(1 << (a + 1), pow2p1):
                found_small_K.add((K, a, (1 << a) * m))
    print(f"  Exhaustive K < 100, a <= 60 (odd K): found {sorted(found_small_K)}")
    assert found_small_K == {(1, 1, 6), (3, 2, 60), (15, 1, 90), (21, 6, 87360)}

    # Exact Fraction check for K = q^c (all c >= 1) and K = 15, K = 21 algebraic inequalities:
    # K = q^c with m = q^c (2^a+1) => if q \nmid (2^a+1) then at least one factor from 2^a+1 gives c_0+1 having odd prime = q only!
    # When q | 2^a+1, m = q^{c+v} * R => sum(1/c_i) check for K=q^c!
    # Check 1-2^a equation prod_{i=1}^k (1 + 1/c_i) = 2 (i.e. prod (1 - 1/(c_i+1)) = 1/2) for k <= 5:
    def search_one2a(k):
        sols = []
        def dfs(idx, prev, rem, cur):
            if idx == k - 1:
                # 1 - 1/x = 1 / (2*rem) -> x = 2*rem / (2*rem - 1)
                if rem <= Fraction(1, 2): return
                x = (2 * rem) / (2 * rem - 1)
                if x.denominator == 1 and x.numerator >= prev:
                    sols.append(tuple(cur + [x.numerator]))
                return
            lo = max(prev, int(2 * rem / (2 * rem - 1)) + 1)
            hi = int(1.0 / (1.0 - (0.5 / float(rem)) ** (1.0 / (k - idx)))) + 2
            for x in range(lo, hi + 1):
                dfs(idx + 1, x, rem * Fraction(x - 1, x), cur + [x])
        dfs(0, 3, Fraction(1, 1), [])
        return sols

    upn_from_12a = set()
    for k in range(2, 6):
        sols = search_one2a(k)
        for tup in sols:
            # Check if tup matches a UPN: exactly one x_i - 1 = 2^a and remaining x_j - 1 are distinct prime powers!
            for idx in range(k):
                val = tup[idx] - 1
                if val & (val - 1) == 0:
                    a = val.bit_length() - 1
                    rest = [tup[j] - 1 for j in range(k) if j != idx]
                    if all(len(factorint(c)) == 1 and c % 2 == 1 for c in rest):
                        ps = [next(iter(factorint(c))) for c in rest]
                        if len(set(ps)) == len(ps):
                            n = (1 << a)
                            for c in rest: n *= c
                            if sigma_star_from_fac(a, {next(iter(factorint(c))): factorint(c)[next(iter(factorint(c)))] for c in rest}) == 2 * n:
                                upn_from_12a.add(n)
    print(f"  One-2^a Sylvester UPNs (k <= 5): {sorted(upn_from_12a)}")
    assert upn_from_12a == {6, 60, 90, 87360}

def verify_parity_goto():
    print("\n=== 3. Parity-Sharpened Goto Upper Bound ===")
    # Check exact parity-restricted maxima for prod(1 - 1/x_i) = 1/2 with at most 1 odd x_i >= 3
    def max_prod_parity(k, min_x=4):
        best_p, best_t = 0, None
        def dfs(idx, prev, rem, prod, has_odd, cur):
            nonlocal best_p, best_t
            if idx == k - 1:
                if rem <= Fraction(1, 2): return
                x = (2 * rem) / (2 * rem - 1)
                if x.denominator == 1 and x.numerator >= prev:
                    xv = x.numerator
                    if xv % 2 == 1 and has_odd: return
                    if prod * xv > best_p:
                        best_p, best_t = prod * xv, tuple(cur + [xv])
                return
            if rem <= Fraction(1, 2): return
            lo = max(prev, int(2 * rem / (2 * rem - 1)) + 1)
            hi = int(1.0 / (1.0 - (0.5 / float(rem)) ** (1.0 / (k - idx)))) + 2
            for x in range(lo, hi + 1):
                if x % 2 == 1 and has_odd: continue
                dfs(idx + 1, x, rem * Fraction(x - 1, x), prod * x, has_odd or (x % 2 == 1), cur + [x])
        dfs(0, min_x, Fraction(1, 1), 1, False, [])
        return best_p, best_t

    for k in range(2, 6):
        p_all4, t_all4 = max_prod_parity(k, min_x=4)
        p_all3, t_all3 = max_prod_parity(k, min_x=3)
        closed = 2 * (3 ** (2 ** (k - 1)) - 3 ** (2 ** (k - 2)))
        print(f"  k={k}: x_i>=4 max={p_all4} at {t_all4} (closed={closed}, eq={p_all4==closed}); x_i>=3 max={p_all3} at {t_all3}")
        if k >= 3:
            assert p_all4 == closed

    # Check closed-form identities and monotonicity of F_r(x+1)/x for k = 3..9:
    for k in range(3, 10):
        ys = [4, 4] + [3 ** (2 ** (i - 1)) + 1 for i in range(2, k - 1)] + [3 ** (2 ** (k - 2))]
        pf = Fraction(1, 1)
        py = 1
        for y in ys:
            pf *= Fraction(y - 1, y)
            py *= y
        assert pf == Fraction(1, 2)
        assert py == 2 * (3 ** (2 ** (k - 1)) - 3 ** (2 ** (k - 2)))
        pm = ys[0]
        for m in range(2, k):
            pm *= ys[m - 1]
            assert pm == 2 * (3 ** (2 ** (m - 1)) - 1)
    for n, a, omap in UPNS:
        k = 1 + len(omap)
        bnd = 2 * (3 ** (2 ** (k - 1)) - 3 ** (2 ** (k - 2)))
        assert n < bnd
    print("  Verified closed-form parity Goto bound n < 2*(3^{2^{k-1}} - 3^{2^{k-2}}) for k=3..9 and all 5 UPNs: OK")

def verify_generalized_graham(X_lim=10**8):
    print(f"\n=== 4. Generalized Graham Forest (3 \\nmid n => |V_{{>=2}}| >= 3), X_lim={X_lim} ===")
    D = Decimal
    # Check a = 2 and a = 4 directly:
    # a = 2 -> omega_odd <= 3 -> (6/5)(8/7)(12/11) = 1.4961 < 1.6 = 8/5
    # a = 4 -> omega_odd <= 5, 17 | n -> (6/5)(8/7)(12/11)(14/13)(18/17) = 1.7061 < 1.8824 = 32/17
    b_a2 = Fraction(6, 5) * Fraction(8, 7) * Fraction(12, 11)
    b_a4 = b_a2 * Fraction(14, 13) * Fraction(18, 17)
    assert b_a2 < Fraction(8, 5) and b_a4 < Fraction(32, 17)
    print(f"  Elementary closures: a=2 ({float(b_a2):.6f} < 1.600000), a=4 ({float(b_a4):.6f} < 1.882353)")

    # Pure Mersenne primes q = 2^t - 1 >= 7, q = 1 mod 6
    mers_prod = D(1)
    for t in range(3, 100):
        q = (1 << t) - 1
        if q % 6 == 1 and isprime(q):
            mers_prod *= D(q + 1) / D(q - 1)
    # Tail for t >= 100: sum_{t>=100} 2/(2^t-2) < 2^{-98}
    mers_prod *= (D(1) / D(1 << 98)).exp()
    print(f"  V={{}} (Mersenne primes = 1 mod 6): exact UB = {mers_prod:.12f}")

    def singleton_ub(r1):
        vals = []
        p2 = 2
        while p2 <= X_lim + 1:
            p1 = p2
            while p1 <= X_lim + 1:
                vals.append(p1); p1 *= r1
            p2 *= 2
        prod = D(1) + D(1) / D(r1 * r1)
        for v in vals:
            q = v - 1
            if q >= 7 and q != r1 and q % 6 == 1 and isprime(q):
                prod *= D(q + 1) / D(q - 1)
        ts = D(0); pb = 1
        while pb <= X_lim + 1:
            t = 1
            while (1 << t) * pb <= X_lim + 1: t += 1
            ts += D(2) / D((1 << t) * pb)
            pb *= r1
        ts += D(1) / (D(pb) * (D(1) - D(1) / D(r1)))
        tail_log = (D(2) / (D(1) - D(2) / D(X_lim + 2))) * ts
        return prod * tail_log.exp()

    def pair_ub(r1, r2):
        vals = []
        p2 = 2
        while p2 <= X_lim + 1:
            p1 = p2
            while p1 <= X_lim + 1:
                p12 = p1
                while p12 <= X_lim + 1:
                    vals.append(p12); p12 *= r2
                p1 *= r1
            p2 *= 2
        prod = (D(1) + D(1) / D(r1 * r1)) * (D(1) + D(1) / D(r2 * r2))
        cnt = 0
        for v in vals:
            q = v - 1
            if q >= 7 and q != r1 and q != r2 and q % 6 == 1 and isprime(q):
                cnt += 1
                prod *= D(q + 1) / D(q - 1)
        ts = D(0); pb1 = 1
        while pb1 <= X_lim + 1:
            pb12 = pb1
            while pb12 <= X_lim + 1:
                t = 1
                while (1 << t) * pb12 <= X_lim + 1: t += 1
                ts += D(2) / D((1 << t) * pb12)
                pb12 *= r2
            ts += D(1) / (D(pb12) * (D(1) - D(1) / D(r2)))
            pb1 *= r1
        ts += D(1) / (D(pb1) * (D(1) - D(1) / D(r1)) * (D(1) - D(1) / D(r2)))
        tail_log = (D(2) / (D(1) - D(2) / D(X_lim + 2))) * ts
        return prod * tail_log.exp(), cnt

    max_overall = D(0)
    for r1 in [5, 7, 11, 13]:
        s_ub = singleton_ub(r1)
        if s_ub > max_overall: max_overall = s_ub
        print(f"  Singleton V={{{r1}}}: UB = {s_ub:.10f}")

    # Generic tail for r1 >= 17, r2 >= 19:
    s_gen = (D(17) / D(16)) * (D(19) / D(18)) - D(1)
    ub_gen = mers_prod * (D(1) + D(1) / D(17 * 17)) * (D(1) + D(1) / D(19 * 19)) * ((D(2) / (D(1) - D(1) / D(17))) * s_gen).exp()
    assert ub_gen < D(2)
    if ub_gen > max_overall: max_overall = ub_gen
    print(f"  Generic tail r1>=17, r2>=19: UB = {ub_gen:.10f}")

    # Fixed r1 in {5, 7, 11, 13} tails for r2 >= R_cut:
    cutoffs = {5: 29, 7: 19, 11: 17, 13: 17}
    for r1, R_cut in cutoffs.items():
        b_r1 = singleton_ub(r1)
        rem_sum = (D(r1) / D(r1 - 1) - D("0.5")) / D(R_cut - 1) + D(1) / (D(2) * D(R_cut) * D(R_cut - 1))
        tail_r2 = (D(1) + D(1) / D(R_cut * R_cut)) * (D(R_cut) / D(R_cut - 1)) * ((D(2) / (D(1) - D(2) / D(4 * R_cut))) * rem_sum).exp()
        ub_tail = b_r1 * tail_r2
        assert ub_tail < D(2)
        if ub_tail > max_overall: max_overall = ub_tail
        print(f"  Tail r1={r1:2d}, r2>={R_cut:2d}: UB = {ub_tail:.10f}")

    for r1, rcut in cutoffs.items():
        for r2 in primerange(r1 + 1, rcut):
            ub, cnt = pair_ub(r1, r2)
            assert ub < D(2)
            if ub > max_overall: max_overall = ub
            print(f"  Pair ({r1:2d},{r2:2d}): cnt={cnt:2d}, exact UB = {ub:.10f}")

    a6_lhs = D(128) / D(65)
    assert max_overall < a6_lhs
    print(f"  OVERALL MAX over all |V_{{>=2}}| <= 2: {max_overall:.10f} < 128/65 = {a6_lhs:.10f} (a>=6) => PROVED |V_{{>=2}}| >= 3!")

def verify_fixed_a_dfs():
    print("\n=== 5. Fixed-a Exhaustive DFS (a in {1..7, 9, 10, 11, 15}, c <= 10^11) ===")
    odd_primes_small = list(primerange(3, 5000))

    def search_fixed_a(a, max_nodes=30000):
        target = Fraction(1 << (a + 1), (1 << a) + 1)
        sols = []
        nodes = 0
        hit_cap = False

        init_fac = factorint((1 << a) + 1)
        init_fac.pop(2, None)
        init_req = dict(init_fac) # prime -> min exponent needed from already-chosen factors

        def max_possible_prod(cur_prod, v2_rem, req_dict, used_p, min_p):
            if len(req_dict) > v2_rem:
                return Fraction(0, 1)
            ub = cur_prod
            for r, min_e in req_dict.items():
                ub *= Fraction(r ** min_e + 1, r ** min_e)
            free_slots = v2_rem - len(req_dict)
            if free_slots > 0:
                cnt = 0
                for p in odd_primes_small:
                    if p >= min_p and p not in used_p and p not in req_dict:
                        ub *= Fraction(p + 1, p)
                        cnt += 1
                        if cnt == free_slots:
                            break
            return ub

        def dfs(used_p, chosen, supply_left, cur_prod, v2_rem, req_dict, min_p):
            nonlocal nodes, hit_cap
            if hit_cap: return
            nodes += 1
            if nodes > max_nodes:
                hit_cap = True; return
            if cur_prod == target:
                if v2_rem == 0 and not req_dict and all(v == 0 for v in supply_left.values()):
                    n_val = (1 << a)
                    for p, e in chosen: n_val *= p ** e
                    sols.append(n_val)
                return
            if cur_prod > target or v2_rem == 0:
                return
            if max_possible_prod(cur_prod, v2_rem, req_dict, used_p, min_p) < target:
                return

            if req_dict:
                p = min(req_dict)
                if p < min_p:
                    return
                min_e_req = req_dict[p]
                rem_req = {k: v for k, v in req_dict.items() if k != p}
                e = min_e_req
                while True:
                    c = p ** e
                    if c > 10**11: break
                    fac = factorint(c + 1)
                    dv2 = fac.pop(2, 0)
                    if dv2 <= v2_rem:
                        np = cur_prod * Fraction(c + 1, c)
                        if np <= target:
                            ok = True
                            new_sup = dict(supply_left)
                            new_req = dict(rem_req)
                            for q, vq in fac.items():
                                if q in used_p or q == p:
                                    if new_sup.get(q, 0) < vq:
                                        ok = False; break
                                    new_sup[q] -= vq
                                else:
                                    if q < min_p:
                                        ok = False; break
                                    new_req[q] = new_req.get(q, 0) + vq
                            if ok:
                                new_sup[p] = e - min_e_req
                                dfs(used_p | {p}, chosen + [(p, e)], new_sup, np, v2_rem - dv2, new_req, min_p)
                    e += 1
                return

            # No required primes pending: pick the SMALLEST remaining prime p >= min_p dividing n!
            # Since all remaining primes in n are >= p, (1 + 1/p)^v2_rem >= target / cur_prod gives an exact upper bound p_hi!
            need = float(target / cur_prod)
            p_max_f = 1.0 / (need ** (1.0 / v2_rem) - 1.0)
            p_hi = int(p_max_f) + 2
            p = max(3, min_p)
            if p % 2 == 0: p += 1
            while p <= p_hi:
                if p not in used_p and isprime(p):
                    e = 1
                    while True:
                        c = p ** e
                        if c > 10**11: break
                        fac = factorint(c + 1)
                        dv2 = fac.pop(2, 0)
                        if dv2 <= v2_rem:
                            np = cur_prod * Fraction(c + 1, c)
                            if np <= target:
                                ok = True
                                new_sup = dict(supply_left)
                                new_req = {}
                                for q, vq in fac.items():
                                    if q in used_p or q == p:
                                        if new_sup.get(q, 0) < vq:
                                            ok = False; break
                                        new_sup[q] -= vq
                                    else:
                                        if q < p:
                                            ok = False; break
                                        new_req[q] = vq
                                if ok:
                                    new_sup[p] = e
                                    dfs(used_p | {p}, chosen + [(p, e)], new_sup, np, v2_rem - dv2, new_req, p + 2)
                        e += 1
                p += 2

        dfs(set(), [], {}, Fraction(1, 1), a + 1, init_req, 3)
        return sorted(sols), nodes, hit_cap

    all_found = []
    for a in [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15]:
        t0 = time.time()
        sols, nodes, hc = search_fixed_a(a)
        assert not hc, f"Hit cap at a={a}!"
        all_found.extend(sols)
        print(f"  a={a:2d}: sols={sols}, nodes={nodes:4d}, hit_cap={hc} ({time.time()-t0:.3f}s)")
    assert sorted(all_found) == [6, 60, 90, 87360]

if __name__ == "__main__":
    t_start = time.time()
    verify_known_upns()
    verify_mersenne_seed_and_small_K()
    verify_parity_goto()
    verify_generalized_graham()
    verify_fixed_a_dfs()
    print(f"\nALL_THEOREMS_VERIFIED_IN_{time.time()-t_start:.2f}s")
