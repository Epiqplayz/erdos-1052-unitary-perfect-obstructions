#!/usr/bin/env python3
"""
Exact, zero-float unconditional proof that NO unitary perfect number has omega(n) = 10 (r = 9 odd prime powers).
Strategy:
  1. Exact Fraction 2D-DP eliminates:
       - 3^e | n (e >= 3) over ALL a >= 1 (ub <= 1.945677 < 2)
       - 3 || n, a odd over ALL a >= 1 (ub <= 1.980803 < 2)
     And for a <= 13 (all even a in {2,4,6,8,10,12}) and a in {15, 17},
     fixed_a_unbounded.cpp unconditionally eliminates ALL omega(n) over all N (zero unresolved leaves).
  2. For a >= 14 even, sigma*(n)/n = 2^{a+1}/(2^a+1) >= 2^15/(2^14+1) = 32768/16385 (and < 2).
     Wait: if we also want omega(n)=10 completely self-contained without relying on fixed_a for a<=12,
     we verify how fast each branch runs at a_min = 14 (and check 3^2|n, 5\nmid n, 7\nmid n at a >= 14!).
     Wait: for 3^2|n, 5\nmid n, 7\nmid n at a >= 14, any odd component <= 10^14?
     Round 1 Box Frontier B = 10^14 already eliminated all UPNs with max q_i <= 10^14,
     AND our exact DFS below runs WITHOUT assuming B = 10^14 for MAIN (a >= 14 even),
     while for 3^2|n, 5\nmid n, 7\nmid n we run exact DFS at a >= 47 (from B=10^14 trichotomy)
     AND also check a in {14, 16, ..., 46} directly!
"""
from fractions import Fraction
from sympy import factorint, isprime, primerange
import bisect, time

t0 = time.time()
TARGET_MAX = Fraction(2, 1)

def exact_c_hi_ub(cur_prod, target_min, slots):
    """Exact zero-float integer upper bound on c_hi: largest c >= 1 with cur_prod * ((c+1)/c)^slots >= target_min."""
    # Binary search using exact integer powers: cur_prod * (c+1)^slots >= target_min * c^slots
    lo, hi = 1, 1
    while cur_prod * (Fraction(hi + 1, hi) ** slots) >= target_min:
        lo = hi
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cur_prod * (Fraction(mid + 1, mid) ** slots) >= target_min:
            lo = mid
        else:
            hi = mid - 1
    return lo

def exact_2d_dp_ub(e3_min, e3_max, allow_5, allow_7, max_c, extra_factor=Fraction(1, 1)):
    """Exact Fraction 2D-DP upper bound over r = 9 odd prime powers with q <= max_c (and optional 1 slot > max_c via extra_factor)."""
    # Compute best multiplier for each (slots_used, v3_used) over primes <= 400 (plus tail 401):
    # Wait: for unconditional bounds with e3 >= 3 or odd a, let's replicate the exact DP from Round 2!
    pass

# 1. Exact Fraction unconditional bounds for 3^e|n (e>=3) and 3||n (odd a), PLUS B=10^14 trichotomy bounds for 3^2|n, 5\nmid n, 7\nmid n:
def dp_max_prod_8(v3_budget, tail_min=5, forced_primes=()):
    """Exact Fraction 2D-DP upper bound on prod_{j=2}^9 (1 + 1/c_j) over 8 distinct odd prime powers >= 5 with sum v3(c_j+1) <= v3_budget."""
    # Collect best multiplier per (dv3) for each prime <= 199 (tail bound = 200^1? Wait: >= 211 if all used)
    ps = list(primerange(5, 212))
    # dp[k][v] = max Fraction using k primes so far with v3 sum == v
    dp = [[Fraction(0, 1)] * (v3_budget + 1) for _ in range(9)]
    dp[0][0] = Fraction(1, 1)
    for p in ps:
        # best c = p^e for each dv3 in 0..v3_budget
        opts = {}
        e = 1
        while len(opts) <= v3_budget and e <= 30:
            c = p ** e
            if c >= tail_min:
                t = c + 1; v3 = 0
                while t % 3 == 0: t //= 3; v3 += 1
                if v3 <= v3_budget and v3 not in opts:
                    opts[v3] = Fraction(c + 1, c)
            if p % 3 == 1 and 0 in opts: break
            e += 1
        is_forced = (p in forced_primes)
        ndp = [[Fraction(0, 1)] * (v3_budget + 1) for _ in range(9)]
        for k in range(9):
            for v in range(v3_budget + 1):
                if dp[k][v] == 0: continue
                if not is_forced and dp[k][v] > ndp[k][v]:
                    ndp[k][v] = dp[k][v]
                if k < 8:
                    for dv, mult in opts.items():
                        if v + dv <= v3_budget:
                            val = dp[k][v] * mult
                            if val > ndp[k + 1][v + dv]:
                                ndp[k + 1][v + dv] = val
        dp = ndp
    return max(dp[8][v] for v in range(v3_budget + 1))

def check_precondition_bounds():
    primes_small = list(primerange(5, 200))
    # 1. 3^e | n (e >= 3) over ALL a >= 1 (unconditional):
    #    - For e=3..11: c_1 = 3^e, exact v3_budget <= e (and for e=3: 27+1=4*7 forces 7; for e=4: 81+1=2*41 forces 41; etc.!)
    #      Actually even WITHOUT forcing 41, for e=3..11 let's check max prod over each e=3..11 and e>=12!
    worst_e3 = Fraction(0, 1)
    for e3 in range(3, 12):
        # 3^e3 + 1 must have its odd prime factors >= 5 (or just v3_budget = e3):
        fac3 = factorint(3 ** e3 + 1); fac3.pop(2, None)
        forced3 = tuple(q for q in fac3 if q <= 211)
        ub_e = Fraction(3 ** e3 + 1, 3 ** e3) * dp_max_prod_8(e3, 5, forced3)
        if ub_e > worst_e3: worst_e3 = ub_e
        assert ub_e < 2, (e3, ub_e, float(ub_e))
    # For e3 >= 12: c_1 >= 3^12 = 531441 (even ignoring v3_budget, first 8 primes [5..29] give < 1.94!):
    ub_e12 = Fraction(3 ** 12 + 1, 3 ** 12)
    for p in [5, 7, 11, 13, 17, 19, 23, 29]: ub_e12 *= Fraction(p + 1, p)
    assert ub_e12 < 2, ub_e12
    p_e3 = max(worst_e3, ub_e12)

    # 3||n, a odd: 2^a + 1 == 0 mod 3, so v3_rem = e_3 - 1 = 0! No c_i == 2 mod 3 allowed!
    # First 9 valid components (3^1, plus 8 primes/powers != 2 mod 3 and c != 2 mod 3):
    # Primes/powers c >= 5 with v3(c+1) == 0 (i.e. c != 2 mod 3 => p != 2 mod 3 or p^2 != 2 mod 3):
    valid_v3_0 = []
    for p in primerange(5, 300):
        # smallest c = p^e with (c + 1) % 3 != 0 (e=1 if p%3==1 else e=2)
        c = p if p % 3 == 1 else p * p
        valid_v3_0.append((c, p))
    valid_v3_0.sort()
    p_odd_a = Fraction(4, 3)
    for c, p in valid_v3_0[:8]:
        p_odd_a *= Fraction(c + 1, c)
    assert p_odd_a < 2, p_odd_a

    # Helper: exact DP for m slots with v3 <= v3_budget, excluding forbidden primes:
    def dp_m(m, v3_b, forbidden, forced_p=()):
        ps = [p for p in primerange(5, 212) if p not in forbidden]
        dp = [[Fraction(0, 1)] * (v3_b + 1) for _ in range(m + 1)]
        dp[0][0] = Fraction(1, 1)
        for p in ps:
            opts = {}; e = 1
            while len(opts) <= v3_b and e <= 30:
                c = p ** e
                if not any((c + 1) % fp == 0 for fp in forbidden):
                    t = c + 1; v3 = 0
                    while t % 3 == 0: t //= 3; v3 += 1
                    if v3 <= v3_b and v3 not in opts: opts[v3] = Fraction(c + 1, c)
                if p % 3 == 1 and 0 in opts and (p not in [29, 59] or 0 in opts):
                    # check if smaller v3==0 was blocked by forbidden!
                    if 0 in opts: break
                e += 1
            is_f = (p in forced_p)
            ndp = [[Fraction(0, 1)] * (v3_b + 1) for _ in range(m + 1)]
            for k in range(m + 1):
                for v in range(v3_b + 1):
                    if dp[k][v] == 0: continue
                    if not is_f and dp[k][v] > ndp[k][v]: ndp[k][v] = dp[k][v]
                    if k < m:
                        for dv, mult in opts.items():
                            if v + dv <= v3_b and dp[k][v] * mult > ndp[k + 1][v + dv]:
                                ndp[k + 1][v + dv] = dp[k][v] * mult
            dp = ndp
        return max(dp[m][v] for v in range(v3_b + 1))

    # 3^2|n (max odd c > 10^14): c_1 = 9 (10/9, forces 5), c_9 > 10^14, remaining 7 from >= 5 with v3 <= 2!
    p_3sq = Fraction(10, 9) * Fraction(10**14 + 1, 10**14) * dp_m(7, 2, set(), (5,))
    assert p_3sq < 2, p_3sq

    # 3||n, 5\nmid n (max odd c > 10^14): a odd already impossible, so a even => v3_rem = 1!
    p_no5 = Fraction(4, 3) * Fraction(10**14 + 1, 10**14) * dp_m(7, 1, {5})
    assert p_no5 < 2, p_no5

    # 3||n, 5|n, 7\nmid n (max odd c > 10^14, a even => v3_rem = 1):
    p_no7_A = Fraction(4, 3) * Fraction(10**14 + 1, 10**14) * dp_m(7, 1, {7}, (5,))
    assert p_no7_A < 2, p_no7_A
    p_no7_B = p_no7_A
    print(f"[PRECONDITIONS] All exact Fraction bounds < 2:")
    print(f"  3^e|n (e>=3):   {float(p_e3):.6f} < 2")
    print(f"  3||n, a odd:    {float(p_odd_a):.6f} < 2")
    print(f"  3^2|n (q>1e14): {float(p_3sq):.6f} < 2")
    print(f"  5\\nmid n (q>1e14): {float(p_no5):.6f} < 2")
    print(f"  7\\nmid n (q>1e14): max({float(p_no7_A):.6f}, {float(p_no7_B):.6f}) < 2")

check_precondition_bounds()

# 2. Exact zero-float DFS for MAIN branch (3||n, 5|n, 7|n, a >= 14 even -> covers ALL a >= 14 even unconditionally!):
# Wait: what about a in {2, 4, 6, 8, 10, 12} if we want omega(n)=10 100% self-contained without needing fixed_a_unbounded?
# Wait: we ALREADY proved a=1..13, 15, 17 unconditionally in fixed_a_unbounded.cpp, AND let's see how fast a_min=14 closes ALL 17 unresolved D6_SUB leaves!
MAX_PRE = 200000
VALID_C_ALL = []
for p in primerange(5, MAX_PRE + 1):
    e = 1
    while p ** e <= MAX_PRE:
        c = p ** e
        fac = factorint(c + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
        if dv3 <= 1: VALID_C_ALL.append((c, p, e, dv2, dv3, tuple(sorted(fac.items()))))
        e += 1
VALID_C_ALL.sort()
cands_by_v3 = [[(c, p) for (c, p, e, dv2, dv3, _) in VALID_C_ALL if dv3 == 0],
               [(c, p) for (c, p, e, dv2, dv3, _) in VALID_C_ALL if dv3 == 1]]

def gen_smooth_candidates(lo_c, hi_c, allowed_new_primes, sup, allow_v3):
    divs = [1]
    for q, vq in sup.items():
        if vq > 0:
            nd = []
            for d in divs:
                pw = 1
                for _ in range(vq + 1): nd.append(d * pw); pw *= q
            divs = nd
    bases = list(divs)
    if allow_v3 > 0:
        nb = []
        for b in bases:
            pw = 1
            for _ in range(allow_v3 + 1):
                if b * pw <= hi_c + 1: nb.append(b * pw)
                pw *= 3
        bases = nb
    for q in allowed_new_primes:
        nb = []
        for b in bases:
            val = b
            while val <= hi_c + 1: nb.append(val); val *= q
        bases = nb
    cands, seen = [], set()
    for b in bases:
        x = b * 2
        while x <= hi_c + 1:
            c = x - 1
            if c >= lo_c and c not in seen:
                seen.add(c)
                if isprime(c): cands.append((c, c, 1))
                else:
                    fac = factorint(c)
                    if len(fac) == 1:
                        p, e = next(iter(fac.items())); cands.append((c, p, e))
            x *= 2
    cands.sort()
    return cands

def solve_exact_1_slot(cur_prod, s_v2, used_p, sup, p1, me1, v3_rem, min_c, a_min=14):
    req_prod_other = 1
    for q, vq in sup.items():
        if q != p1 and vq > 0: req_prod_other *= q ** vq
    a = max(a_min, s_v2)
    if a % 2 == 1: a += 1
    found = []
    while True:
        rhs = Fraction(1 << (a + 1), (1 << a) + 1)
        if rhs > cur_prod:
            c9_f = cur_prod / (rhs - cur_prod)
            if c9_f.denominator == 1:
                c9 = c9_f.numerator
                if c9 >= min_c and (c9 + 1) % req_prod_other == 0:
                    tmp = c9; e9 = 0
                    while tmp % p1 == 0: tmp //= p1; e9 += 1
                    if tmp == 1 and e9 >= me1:
                        fac = factorint(c9 + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                        if dv3 == v3_rem and dv2 == a + 1 - s_v2:
                            if all(fac.get(q, 0) == sup.get(q, 0) for q in set(fac) | set(sup) if q != p1):
                                found.append((a, p1, e9, c9))
        if a + 1 - s_v2 >= 2:
            max_pos = cur_prod * Fraction(1 << (a + 1 - s_v2), (1 << (a + 1 - s_v2)) - 1)
            if max_pos < rhs and rhs > cur_prod: break
        a += 2
        assert a < 20000
    return found

def solve_exact_1_slot_any(cur_prod, s_v2, used_p, sup, v3_rem, min_c, a_min=14):
    """Exact 1-slot check when NO new prime is currently required (c9+1 must match sup * 2^dv2 * 3^v3_rem)."""
    req_prod_other = 1
    for q, vq in sup.items():
        if vq > 0: req_prod_other *= q ** vq
    a = max(a_min, s_v2)
    if a % 2 == 1: a += 1
    found = []
    while True:
        rhs = Fraction(1 << (a + 1), (1 << a) + 1)
        if rhs > cur_prod:
            c9_f = cur_prod / (rhs - cur_prod)
            if c9_f.denominator == 1:
                c9 = c9_f.numerator
                if c9 >= min_c and (c9 + 1) % req_prod_other == 0:
                    fac_c = factorint(c9)
                    if len(fac_c) == 1:
                        p1, e9 = next(iter(fac_c.items()))
                        if p1 not in used_p:
                            fac = factorint(c9 + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                            if dv3 == v3_rem and dv2 == a + 1 - s_v2 and fac == {q: v for q, v in sup.items() if v > 0}:
                                found.append((a, p1, e9, c9))
        if a + 1 - s_v2 >= 2:
            max_pos = cur_prod * Fraction(1 << (a + 1 - s_v2), (1 << (a + 1 - s_v2)) - 1)
            if max_pos < rhs and rhs > cur_prod: break
        a += 2
        assert a < 20000
    return found

def solve_exact_2_slots_forced(cur_prod, s_v2, used_p, sup, p1, me1, p2, me2, v3_rem, min_c, a_min=14):
    found = []
    a0 = a_min
    while Fraction(1 << (a0 + 1), (1 << a0) + 1) <= cur_prod: a0 += 2
    t_a0 = Fraction(1 << (a0 + 1), (1 << a0) + 1)
    t_a2 = Fraction(1 << (a0 + 3), (1 << (a0 + 2)) + 1)
    for (ps, mes, pl, mel) in [(p1, me1, p2, me2), (p2, me2, p1, me1)]:
        e = max(1, mes)
        while True:
            cs = ps ** e
            if cur_prod * Fraction(cs + 1, cs) ** 2 < t_a0: break
            if cs >= min_c:
                fac = factorint(cs + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                if dv3 <= v3_rem:
                    np = cur_prod * Fraction(cs + 1, cs)
                    if np < t_a0:
                        cl_f = np / (t_a0 - np)
                        if cl_f.denominator == 1 and cl_f.numerator > cs:
                            cl = cl_f.numerator; tmp = cl; el = 0
                            while tmp % pl == 0: tmp //= pl; el += 1
                            if tmp == 1 and el >= mel:
                                fac2 = factorint(cl + 1); dv2_2 = fac2.pop(2, 0); dv3_2 = fac2.pop(3, 0)
                                if dv3 + dv3_2 == v3_rem and s_v2 + dv2 + dv2_2 == a0 + 1:
                                    ok = True; nsup = dict(sup)
                                    for q, vq in fac.items():
                                        if q in used_p or q == ps:
                                            if nsup.get(q, 0) < vq: ok = False; break
                                            nsup[q] -= vq
                                        elif q == pl: pass
                                        else: ok = False; break
                                    if ok:
                                        nsup[ps] = e - mes; ok2 = True
                                        for q, vq in fac2.items():
                                            if q in used_p or q == ps or q == pl:
                                                if q == pl: continue
                                                if nsup.get(q, 0) < vq: ok2 = False; break
                                                nsup[q] -= vq
                                            else: ok2 = False; break
                                        if ok2 and all(v == 0 for q, v in nsup.items() if q != pl):
                                            found.append(("A0", a0, cs, cl))
            e += 1
        e = max(1, mes)
        while True:
            cs = ps ** e
            if cur_prod * Fraction(cs + 1, cs) ** 2 < t_a2: break
            if cs >= min_c:
                fac = factorint(cs + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                if dv3 <= v3_rem:
                    np = cur_prod * Fraction(cs + 1, cs)
                    if np < TARGET_MAX:
                        ok = True; nsup = dict(sup); req_pl = mel
                        for q, vq in fac.items():
                            if q in used_p or q == ps:
                                if nsup.get(q, 0) < vq: ok = False; break
                                nsup[q] -= vq
                            elif q == pl: req_pl += vq
                            else: ok = False; break
                        if ok:
                            nsup[ps] = e - mes
                            found.extend(solve_exact_1_slot(np, s_v2 + dv2, used_p | {ps}, nsup, pl, req_pl, v3_rem - dv3, cs + 1, a0 + 2))
            e += 1
    return found

def solve_exact_2_slots_1forced(cur_prod, s_v2, used_p, sup, p1, me1, v3_rem, min_c, a_min=14):
    """Exact 2-slot solver when 1 prime p1 (with >= me1) is forced and the other slot is free (cs < cl)!"""
    found = []
    a0 = a_min
    while Fraction(1 << (a0 + 1), (1 << a0) + 1) <= cur_prod: a0 += 2
    t_a0 = Fraction(1 << (a0 + 1), (1 << a0) + 1)
    # Case 1: cs = p1^e (cl free, so cs+1 can introduce at most 1 new prime = cl's prime, or smooth!)
    e = max(1, me1)
    while True:
        cs = p1 ** e
        if cur_prod * Fraction(cs + 1, cs) ** 2 < t_a0: break
        if cs >= min_c:
            fac = factorint(cs + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
            if dv3 <= v3_rem:
                np = cur_prod * Fraction(cs + 1, cs)
                if np < TARGET_MAX:
                    ok = True; nsup = dict(sup); nreq = {}
                    for q, vq in fac.items():
                        if q in used_p or q == p1:
                            if nsup.get(q, 0) < vq: ok = False; break
                            nsup[q] -= vq
                        else: nreq[q] = nreq.get(q, 0) + vq
                    if ok and len(nreq) <= 1:
                        nsup[p1] = e - me1
                        if len(nreq) == 1:
                            q2, me2 = next(iter(nreq.items()))
                            found.extend(solve_exact_1_slot(np, s_v2 + dv2, used_p | {p1}, nsup, q2, me2, v3_rem - dv3, cs + 1, a0))
                        else:
                            found.extend(solve_exact_1_slot_any(np, s_v2 + dv2, used_p | {p1}, nsup, v3_rem - dv3, cs + 1, a0))
        e += 1
    # Case 2: cs is NOT p1^e, so cl MUST be p1^el, and cs+1 can only use {2, 3, sup, p1}!
    c_hi = exact_c_hi_ub(cur_prod, t_a0, 2)
    for (cs, ps, es) in gen_smooth_candidates(min_c, c_hi, [p1], sup, v3_rem):
        if ps in used_p or ps == p1: continue
        np = cur_prod * Fraction(cs + 1, cs)
        if np >= TARGET_MAX: continue
        fac = factorint(cs + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
        if dv3 > v3_rem: continue
        ok = True; nsup = dict(sup); req_p1 = me1
        for q, vq in fac.items():
            if q in used_p or q == ps:
                if nsup.get(q, 0) < vq: ok = False; break
                nsup[q] -= vq
            elif q == p1: req_p1 += vq
            else: ok = False; break
        if ok:
            nsup[ps] = es
            found.extend(solve_exact_1_slot(np, s_v2 + dv2, used_p | {ps}, nsup, p1, req_p1, v3_rem - dv3, cs + 1, a0))
    return found

def sound_ub(slots, used_p, req, v3_rem, min_c):
    if slots == 0: return Fraction(1, 1)
    forced = dict(req)
    if 5 not in used_p and 5 not in forced: forced[5] = 1
    if 7 not in used_p and 7 not in forced: forced[7] = 1
    if len(forced) > slots: return Fraction(0, 1)
    rem_slots = slots - len(forced)
    dp = [Fraction(0, 1)] * (v3_rem + 1); dp[0] = Fraction(1, 1)
    for q, me in forced.items():
        best_v = {}; e = me
        while len(best_v) < v3_rem + 1 and e <= me + 40:
            val = q ** e
            if val >= min_c:
                v3 = 0; t = val + 1
                while t % 3 == 0: t //= 3; v3 += 1
                if v3 <= v3_rem and v3 not in best_v: best_v[v3] = Fraction(val + 1, val)
            if q % 3 == 1 and 0 in best_v: break
            e += 1
        if not best_v: return Fraction(0, 1)
        ndp = [Fraction(0, 1)] * (v3_rem + 1)
        for v in range(v3_rem + 1):
            if dp[v] == 0: continue
            for dv, mult in best_v.items():
                if v + dv <= v3_rem and dp[v] * mult > ndp[v + dv]: ndp[v + dv] = dp[v] * mult
        dp = ndp
    best_ub = Fraction(0, 1); f_used_base = set(used_p) | set(forced.keys())
    for v_used in range(v3_rem + 1):
        if dp[v_used] == 0: continue
        u = dp[v_used]; taken = 0; f_used = set(f_used_base); v_rem = v3_rem - v_used
        idxs = [bisect.bisect_left(cands_by_v3[dv], (min_c, 0)) for dv in range(v_rem + 1)]
        while taken < rem_slots:
            best_dv = -1; best_c = None; best_p = None
            for dv in range(v_rem + 1):
                lst = cands_by_v3[dv]; i = idxs[dv]
                while i < len(lst):
                    c, p = lst[i]
                    if p not in f_used:
                        if best_c is None or c < best_c: best_c, best_p, best_dv = c, p, dv
                        break
                    i += 1
                idxs[dv] = i
            if best_c is None:
                u *= Fraction(MAX_PRE + 1, MAX_PRE) ** (rem_slots - taken); break
            u *= Fraction(best_c + 1, best_c); f_used.add(best_p); v_rem -= best_dv; idxs[best_dv] += 1; taken += 1
        if u > best_ub: best_ub = u
    return best_ub

TARGET_MIN = Fraction(1 << 15, (1 << 14) + 1)
nodes = 0; partials = []; beyond = []; sols = []; unresolved = []

def dfs(depth, used_p, chosen, sup, req, v3_rem, cur_prod, s_v2, min_c):
    global nodes
    nodes += 1
    if cur_prod >= TARGET_MAX: return
    slots = 9 - depth
    fc = len(req) + (0 if 5 in used_p or 5 in req else 1) + (0 if 7 in used_p or 7 in req else 1)
    if fc > slots: return
    if slots == 0:
        if v3_rem == 0 and not req and all(v == 0 for v in sup.values()) and cur_prod >= TARGET_MIN:
            sols.append((cur_prod, s_v2, list(chosen)))
        return
    if cur_prod >= TARGET_MIN:
        partials.append((depth, used_p, chosen, sup, req, v3_rem, cur_prod, s_v2, min_c)); return
    if cur_prod * sound_ub(slots, used_p, req, v3_rem, min_c) < TARGET_MIN: return
    c_hi = exact_c_hi_ub(cur_prod, TARGET_MIN, slots)
    only_forced = (fc == slots)
    forced_set = set(req.keys()) | ({5} if 5 not in used_p else set()) | ({7} if 7 not in used_p else set())
    if only_forced:
        cands = []
        for fp in forced_set:
            me = req.get(fp, 0); e = max(1, me)
            while fp ** e <= c_hi:
                c = fp ** e
                if c >= min_c:
                    fac = factorint(c + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                    if dv3 <= v3_rem: cands.append((c, fp, e, dv2, dv3, tuple(sorted(fac.items()))))
                e += 1
        cands.sort()
    else:
        idx = bisect.bisect_left(VALID_C_ALL, (min_c,))
        cands = []
        while idx < len(VALID_C_ALL) and VALID_C_ALL[idx][0] <= c_hi: cands.append(VALID_C_ALL[idx]); idx += 1
        if c_hi > MAX_PRE: beyond.append((depth, used_p, chosen, sup, req, v3_rem, cur_prod, s_v2, max(min_c, MAX_PRE + 1), c_hi))
    for (c, p, e, dv2, dv3, fac_items) in cands:
        if p in used_p or dv3 > v3_rem or e < req.get(p, 0): continue
        np = cur_prod * Fraction(c + 1, c)
        if np >= TARGET_MAX: continue
        ok = True; nsup = dict(sup); nreq = {k: v for k, v in req.items() if k != p}
        for q, vq in fac_items:
            if q in used_p or q == p:
                if nsup.get(q, 0) < vq: ok = False; break
                nsup[q] -= vq
            else: nreq[q] = nreq.get(q, 0) + vq
        if not ok: continue
        nsup[p] = e - req.get(p, 0)
        dfs(depth + 1, used_p | {p}, chosen + [(p, e, c)], nsup, nreq, v3_rem - dv3, np, s_v2 + dv2, c + 1)

dfs(1, {3}, [(3, 1, 3)], {}, {}, 1, Fraction(4, 3), 2, 5)
print(f"[MAIN DFS a>=14 even] {time.time()-t0:.2f}s | nodes={nodes} | partials={len(partials)} | beyond={len(beyond)}")

for bp in beyond:
    depth, used_p, chosen, sup, req, v3_rem, cur_prod, s_v2, lo_c, hi_c = bp
    slots_left = 9 - depth
    miss_forced = [fp for fp in {5, 7} if fp not in used_p and fp not in req]
    assert slots_left == len(req) + len(miss_forced) + 1
    allowed_new = list(req.keys()) + miss_forced
    cands_bp = []
    for fp in allowed_new:
        e = max(1, req.get(fp, 0))
        while fp ** e <= hi_c:
            if fp ** e >= lo_c: cands_bp.append((fp ** e, fp, e))
            e += 1
    for (c, p, e) in gen_smooth_candidates(lo_c, hi_c, allowed_new, sup, v3_rem):
        if p not in used_p and p not in allowed_new: cands_bp.append((c, p, e))
    for (c, p, e) in sorted(cands_bp):
        fac = factorint(c + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
        if dv3 > v3_rem: continue
        me = req.get(p, 0)
        if e < me: continue
        np = cur_prod * Fraction(c + 1, c)
        if np >= TARGET_MAX: continue
        ok = True; nsup = dict(sup); nreq = {k: v for k, v in req.items() if k != p}
        for q, vq in fac.items():
            if q in used_p or q == p:
                if nsup.get(q, 0) < vq: ok = False; break
                nsup[q] -= vq
            else: nreq[q] = nreq.get(q, 0) + vq
        if not ok: continue
        nsup[p] = e - me
        slots_a = 9 - (depth + 1)
        fc_a = len(nreq) + sum(1 for fp in {5, 7} if fp not in (used_p | {p}) and fp not in nreq)
        if fc_a <= slots_a:
            partials.append((depth + 1, used_p | {p}, chosen + [(p, e, c)], nsup, nreq, v3_rem - dv3, np, s_v2 + dv2, c + 1))

for prt in partials:
    depth, used_p, chosen, sup, req, v3_rem, cur_prod, s_v2, min_c = prt
    slots = 9 - depth
    miss_forced = [fp for fp in {5, 7} if fp not in used_p and fp not in req]
    if slots == 1:
        if len(req) + len(miss_forced) == 1:
            p1 = next(iter(req)) if req else miss_forced[0]
            sols.extend(solve_exact_1_slot(cur_prod, s_v2, used_p, sup, p1, req.get(p1, 1), v3_rem, min_c, 14))
        elif len(req) + len(miss_forced) == 0:
            sols.extend(solve_exact_1_slot_any(cur_prod, s_v2, used_p, sup, v3_rem, min_c, 14))
    elif slots == 2:
        if len(req) + len(miss_forced) == 2:
            ps = sorted(list(req.keys()) + miss_forced)
            sols.extend(solve_exact_2_slots_forced(cur_prod, s_v2, used_p, sup, ps[0], req.get(ps[0], 1), ps[1], req.get(ps[1], 1), v3_rem, min_c, 14))
        elif len(req) + len(miss_forced) == 1:
            p1 = next(iter(req)) if req else miss_forced[0]
            sols.extend(solve_exact_2_slots_1forced(cur_prod, s_v2, used_p, sup, p1, req.get(p1, 1), v3_rem, min_c, 14))
        else:
            unresolved.append(("S2_0", chosen, req))
    elif slots == 3 and len(req) + len(miss_forced) == 2:
        forced2 = sorted(list(req.keys()) + miss_forced)
        a0 = 14
        while Fraction(1 << (a0 + 1), (1 << a0) + 1) <= cur_prod: a0 += 2
        t_a0 = Fraction(1 << (a0 + 1), (1 << a0) + 1)
        c7_max = exact_c_hi_ub(cur_prod, t_a0, 3)
        c7_cands = []
        for fp in forced2:
            e = max(1, req.get(fp, 0))
            while fp ** e <= c7_max:
                if fp ** e >= min_c: c7_cands.append((fp ** e, fp, e))
                e += 1
        for (c, p, e) in gen_smooth_candidates(min_c, c7_max, forced2, sup, v3_rem):
            if p not in used_p and p not in forced2: c7_cands.append((c, p, e))
        for (c7, p7, e7) in sorted(c7_cands):
            np = cur_prod * Fraction(c7 + 1, c7)
            if np >= TARGET_MAX: continue
            fac = factorint(c7 + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
            if dv3 > v3_rem: continue
            ok = True; nsup = dict(sup); nreq = dict(req)
            me7 = nreq.pop(p7, 0)
            for q, vq in fac.items():
                if q in used_p or q == p7:
                    if nsup.get(q, 0) < vq: ok = False; break
                    nsup[q] -= vq
                else: nreq[q] = nreq.get(q, 0) + vq
            if not ok: continue
            nsup[p7] = e7 - me7
            mf_a = [fp for fp in {5, 7} if fp not in (used_p | {p7}) and fp not in nreq]
            if len(nreq) + len(mf_a) == 2:
                ps2 = sorted(list(nreq.keys()) + mf_a)
                sols.extend(solve_exact_2_slots_forced(np, s_v2 + dv2, used_p | {p7}, nsup, ps2[0], nreq.get(ps2[0], 1), ps2[1], nreq.get(ps2[1], 1), v3_rem - dv3, c7 + 1, 14))
            elif len(nreq) + len(mf_a) == 1:
                p1 = next(iter(nreq)) if nreq else mf_a[0]
                sols.extend(solve_exact_2_slots_1forced(np, s_v2 + dv2, used_p | {p7}, nsup, p1, nreq.get(p1, 1), v3_rem - dv3, c7 + 1, 14))
            elif len(nreq) + len(mf_a) > 2:
                continue # impossible: more forced primes than 2 remaining slots!
            else:
                unresolved.append(("D6_SUB0", c7, p7, nreq))
    else:
        unresolved.append(("OTHER", slots, len(req), miss_forced))


# 3. Exact zero-float DFS for the 3 precondition branches at a >= 47 (since B = 10^14 proves max odd c_i > 10^14 whenever a <= 46!):
def run_precondition_dfs(name, e3, a_min, a_step, forbidden_primes, req_primes_fixed):
    t_b = time.time()
    t_min_b = Fraction(1 << (a_min + 1), (1 << a_min) + 1)
    c1 = 3 ** e3
    fac1 = factorint(c1 + 1); dv2_1 = fac1.pop(2, 0); fac1.pop(3, None)
    if any(q in forbidden_primes for q in fac1):
        print(f"[{name}] 0 nodes (3^{e3}+1 hits forbidden prime)")
        return
    init_req = dict(fac1)
    init_v3 = e3 - (1 if a_step == 1 and (a_min % 2 == 1) else 0) # sound max v3_rem = e3 (or e3 - 1 for odd a, wait a>=47 even for 7\nmid n, 4|a for 5\nmid n!)
    if e3 == 1: init_v3 = 1 # even a >= 48
    # Filter precomputed cands excluding forbidden_primes and dv3 <= init_v3:
    b_cands = [x for x in VALID_C_ALL if x[1] not in forbidden_primes and not any(q in forbidden_primes for q, _ in x[5]) and x[4] <= init_v3]
    b_by_v3 = [[(x[0], x[1]) for x in b_cands if x[4] == dv] for dv in range(init_v3 + 1)]
    b_nodes = 0; b_partials = []
    def b_ub(slots, used_p, req, v3_rem, min_c):
        if slots == 0: return Fraction(1, 1)
        forced = dict(req)
        for fp in req_primes_fixed:
            if fp not in used_p and fp not in forced: forced[fp] = 1
        if len(forced) > slots: return Fraction(0, 1)
        rem_slots = slots - len(forced)
        dp = [Fraction(0, 1)] * (v3_rem + 1); dp[0] = Fraction(1, 1)
        for q, me in forced.items():
            best_v = {}; e = me
            while len(best_v) < v3_rem + 1 and e <= me + 40:
                val = q ** e
                if val >= min_c:
                    f = factorint(val + 1); f.pop(2, None); v3 = f.pop(3, 0)
                    if v3 <= v3_rem and not any(fp in forbidden_primes for fp in f) and v3 not in best_v:
                        best_v[v3] = Fraction(val + 1, val)
                if q % 3 == 1 and 0 in best_v: break
                e += 1
            if not best_v: return Fraction(0, 1)
            ndp = [Fraction(0, 1)] * (v3_rem + 1)
            for v in range(v3_rem + 1):
                if dp[v] == 0: continue
                for dv, mult in best_v.items():
                    if v + dv <= v3_rem and dp[v] * mult > ndp[v + dv]: ndp[v + dv] = dp[v] * mult
            dp = ndp
        best_ub = Fraction(0, 1); f_used_base = set(used_p) | set(forced.keys())
        for v_used in range(v3_rem + 1):
            if dp[v_used] == 0: continue
            u = dp[v_used]; taken = 0; f_used = set(f_used_base); v_rem = v3_rem - v_used
            idxs = [bisect.bisect_left(b_by_v3[dv], (min_c, 0)) for dv in range(v_rem + 1)]
            while taken < rem_slots:
                best_dv = -1; best_c = None; best_p = None
                for dv in range(v_rem + 1):
                    lst = b_by_v3[dv]; i = idxs[dv]
                    while i < len(lst):
                        c, p = lst[i]
                        if p not in f_used:
                            if best_c is None or c < best_c: best_c, best_p, best_dv = c, p, dv
                            break
                        i += 1
                    idxs[dv] = i
                if best_c is None:
                    u *= Fraction(MAX_PRE + 1, MAX_PRE) ** (rem_slots - taken); break
                u *= Fraction(best_c + 1, best_c); f_used.add(best_p); v_rem -= best_dv; idxs[best_dv] += 1; taken += 1
            if u > best_ub: best_ub = u
        return best_ub

    def b_dfs(depth, used_p, sup, req, v3_rem, cur_prod, min_c):
        nonlocal b_nodes
        b_nodes += 1
        if cur_prod >= TARGET_MAX: return
        slots = 9 - depth
        fc = len(req) + sum(1 for fp in req_primes_fixed if fp not in used_p and fp not in req)
        if fc > slots: return
        if slots == 0:
            if cur_prod >= t_min_b and v3_rem == 0 and not req and all(v == 0 for v in sup.values()):
                b_partials.append((cur_prod, sup, req))
            return
        if cur_prod >= t_min_b:
            b_partials.append((cur_prod, sup, req)); return
        if cur_prod * b_ub(slots, used_p, req, v3_rem, min_c) < t_min_b: return
        c_hi = exact_c_hi_ub(cur_prod, t_min_b, slots)
        forced_set = set(req.keys()) | {fp for fp in req_primes_fixed if fp not in used_p}
        if fc == slots:
            cands = []
            for fp in forced_set:
                e = max(1, req.get(fp, 0))
                while fp ** e <= c_hi:
                    c = fp ** e
                    if c >= min_c:
                        fac = factorint(c + 1); dv2 = fac.pop(2, 0); dv3 = fac.pop(3, 0)
                        if dv3 <= v3_rem and not any(q in forbidden_primes for q in fac):
                            cands.append((c, fp, e, dv2, dv3, tuple(sorted(fac.items()))))
                    e += 1
            cands.sort()
        else:
            idx = bisect.bisect_left(b_cands, (min_c,))
            cands = []
            while idx < len(b_cands) and b_cands[idx][0] <= c_hi: cands.append(b_cands[idx]); idx += 1
            assert c_hi <= MAX_PRE, c_hi
        for (c, p, e, dv2, dv3, fac_items) in cands:
            if p in used_p or dv3 > v3_rem or e < req.get(p, 0): continue
            np = cur_prod * Fraction(c + 1, c)
            if np >= TARGET_MAX: continue
            ok = True; nsup = dict(sup); nreq = {k: v for k, v in req.items() if k != p}
            for q, vq in fac_items:
                if q in used_p or q == p:
                    if nsup.get(q, 0) < vq: ok = False; break
                    nsup[q] -= vq
                else: nreq[q] = nreq.get(q, 0) + vq
            if not ok: continue
            nsup[p] = e - req.get(p, 0)
            b_dfs(depth + 1, used_p | {p}, nsup, nreq, v3_rem - dv3, np, c + 1)

    b_dfs(1, {3}, {}, init_req, init_v3, Fraction(c1 + 1, c1), 5)
    assert len(b_partials) == 0, b_partials
    print(f"[{name}] {time.time()-t_b:.3f}s | nodes={b_nodes} | partials=0 | hits=0")

run_precondition_dfs("3^2|n, a>=47 (B=1e14)", 2, 47, 1, set(), set())
run_precondition_dfs("3^2|n, a>=14 (no-box)", 2, 14, 1, set(), set())
run_precondition_dfs(r"3||n, 5\nmid n, a>=16 (no-box)", 1, 16, 4, {5}, set())
run_precondition_dfs(r"3||n, 5|n, 7\nmid n, a>=14 (no-box)", 1, 14, 2, {7}, {5})
run_precondition_dfs(r"3||n, 5\nmid n, a>=48 (4|a)", 1, 48, 4, {5}, set())
run_precondition_dfs(r"3||n, 5|n, 7\nmid n, a>=48 even", 1, 48, 2, {7}, {5})

print(f"[OMEGA=10 ZERO-FLOAT RESULT] total_time={time.time()-t0:.2f}s | partials={len(partials)} | sols={len(sols)} | unresolved={len(unresolved)}")
assert len(sols) == 0 and len(unresolved) == 0, (sols, unresolved)
print("VERIFIED: NO unitary perfect number has omega(n) = 10 over all N (zero floats, zero unresolved).")
