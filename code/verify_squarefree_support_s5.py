#!/usr/bin/env python3
"""
Project OMEGA-1052 — Exact Verification of Synthesis Theorem S5
Squarefree Odd-Support Lower Bounds |V_1(n)| via prod_{p odd}(1+1/p^2) = 12/pi^2.
Author: Nawaf Mujtaba
"""
from decimal import Decimal, getcontext
from sympy import nextprime

getcontext().prec = 60

def atan_inv(m, terms=80):
    s = Decimal(0)
    inv = Decimal(1) / Decimal(m)
    inv2 = inv * inv
    p = inv
    for k in range(terms):
        term = p / Decimal(2 * k + 1)
        s = s + term if k % 2 == 0 else s - term
        p *= inv2
    return s

pi = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
full_sq_ub = Decimal(12) / (pi * pi)

def check(name, a_min, forbid_sq, filt):
    sq_ub = full_sq_ub
    for fp in forbid_sq:
        sq_ub /= (Decimal(1) + Decimal(1) / Decimal(fp * fp))
    req = (Decimal(2 * (1 << a_min)) / Decimal((1 << a_min) + 1)) / sq_ub
    prod, cnt, p = Decimal(1), 0, 3
    while prod < req:
        if filt(p):
            prod *= (Decimal(1) + Decimal(1) / Decimal(p))
            cnt += 1
        p = nextprime(p)
    print(f"{name}: |V_1(n)| >= {cnt} (sq_ub <= {str(sq_ub)[:12]}, req >= {str(req)[:12]})")

if __name__ == "__main__":
    check("General 6th UPN (a>=16)", 16, [], lambda p: True)
    check("Delta_2=0 (n!=90, a>=860)", 860, [], lambda p: p % 4 == 1)
    check("3 not| n (a>=5692)", 5692, [3], lambda p: p % 6 == 1)
    check("gcd(n,15)=1 (a>=72098)", 72098, [3, 5], lambda p: p % 6 == 1 and p % 5 != 4)
