#!/usr/bin/env python3
"""
Project OMEGA-1052 — Exact Valuation-Balance CP-SAT Certifier
Author: Nawaf

Reads a survivor pool of prime powers (p, e, q = p^e) produced by either
`dyadic_cascade_reducer.cpp` (for σ*(n) = 2n) or `odd_balance_reducer.cpp`
(for unitary 2^s-multiperfect numbers σ*(n) = 2^s * n), factors every q + 1
exactly via SymPy, builds the exact integer p-adic valuation-balance IP in
OR-Tools CP-SAT, and enumerates / certifies optimality over the entire box.
"""

import argparse
import hashlib
import json
import time
from collections import defaultdict
import sympy as sp
from ortools.sat.python import cp_model


KNOWN_FIVE_UPNS = [
    6,
    60,
    90,
    87360,
    146361946186458562560000,
]


def verify_sigma_star(components):
    """Exact big-integer verification of σ*(n) / n from prime-power list [(p, e, q)]."""
    n_val = 1
    sig_val = 1
    seen_p = set()
    for p, e, q in components:
        assert p not in seen_p, f"Duplicate prime {p}"
        seen_p.add(p)
        assert sp.isprime(p) and p ** e == q
        n_val *= q
        sig_val *= (q + 1)
    assert sig_val % n_val == 0, f"n={n_val} does not divide sigma*(n)={sig_val}"
    ratio = sig_val // n_val
    assert ratio > 0 and (ratio & (ratio - 1)) == 0, f"Ratio {ratio} is not a power of 2"
    s = ratio.bit_length() - 1
    return n_val, s


def certify_pool(survivor_file: str, mode: str, box_bound: int, out_json: str | None):
    t0 = time.perf_counter()
    with open(survivor_file, "rb") as f:
        raw_bytes = f.read()
    pool_sha256 = hashlib.sha256(raw_bytes).hexdigest()

    items = []
    by_prime = defaultdict(list)
    for line in raw_bytes.decode().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        p, e, q = int(parts[0]), int(parts[1]), int(parts[2])
        idx = len(items)
        items.append((p, e, q))
        by_prime[p].append(idx)

    # Exact SymPy factorization of q + 1 for every survivor
    contrib = defaultdict(list)
    dead_vars = set()
    for idx, (p, e, q) in enumerate(items):
        fac = sp.factorint(q + 1)
        for r, vr in fac.items():
            if r == 2 and mode == "oddonly":
                continue
            if r not in by_prime:
                dead_vars.add(idx)
            else:
                contrib[r].append((idx, vr))

    t_fact = time.perf_counter() - t0

    model = cp_model.CpModel()
    x = [model.new_bool_var(f"x_{i}") for i in range(len(items))]

    for idx in dead_vars:
        model.add(x[idx] == 0)

    # At-most-one exponent per prime p
    for p, idxs in by_prime.items():
        if len(idxs) > 1:
            model.add_at_most_one(x[i] for i in idxs)

    # Non-triviality: n > 1
    if mode == "upn":
        assert 2 in by_prime, "2^a survivors missing from pool"
        model.add(sum(x[i] for i in by_prime[2]) == 1)
    else:
        model.add(sum(x) >= 1)

    # Exact valuation balance at every prime r in pool
    for r, idxs in by_prime.items():
        lhs = sum(vr * x[i] for i, vr in contrib[r])
        if r == 2:
            if mode == "upn":
                rhs = sum((items[i][1] + 1) * x[i] for i in idxs)
                model.add(lhs == rhs)
        else:
            rhs = sum(items[i][1] * x[i] for i in idxs)
            model.add(lhs == rhs)

    found_solutions = []

    # Iteratively find and forbid all feasible component sets, then prove INFEASIBLE
    solve_wall = 0.0
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    while True:
        ts = time.perf_counter()
        status = solver.solve(model)
        solve_wall += time.perf_counter() - ts
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            chosen = [i for i in range(len(items)) if solver.value(x[i]) == 1]
            comps = [items[i] for i in chosen]
            n_val, s_exp = verify_sigma_star(comps)
            found_solutions.append({
                "n": str(n_val),
                "s": s_exp,
                "omega": len(comps),
                "components": [[p, e, q] for p, e, q in comps],
            })
            # Forbid this exact indicator vector
            model.add(
                sum((1 - x[i]) for i in chosen)
                + sum(x[i] for i in range(len(items)) if i not in set(chosen))
                >= 1
            )
        elif status == cp_model.INFEASIBLE:
            final_status = "INFEASIBLE_AFTER_ENUMERATION (COMPLETE_OPTIMAL)"
            break
        else:
            raise RuntimeError(f"Unexpected solver status: {solver.status_name(status)}")

    found_solutions.sort(key=lambda d: int(d["n"]))
    found_ints = [int(d["n"]) for d in found_solutions]

    cert = {
        "project": "OMEGA-1052",
        "author": "Nawaf",
        "mode": mode,
        "box_bound": box_bound,
        "survivor_file": survivor_file,
        "survivor_pool_count": len(items),
        "survivor_pool_sha256": pool_sha256,
        "factorization_seconds": round(t_fact, 4),
        "cpsat_solve_seconds": round(solve_wall, 4),
        "total_seconds": round(time.perf_counter() - t0, 4),
        "certification_status": final_status,
        "matches_exact_five_known_upns": (found_ints == KNOWN_FIVE_UPNS),
        "solutions": found_solutions,
    }

    if out_json:
        with open(out_json, "w") as f:
            json.dump(cert, f, indent=2)
    print(json.dumps(cert, indent=2))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--survivors", required=True)
    ap.add_argument("--mode", choices=["upn", "oddonly"], default="upn")
    ap.add_argument("--bound", type=int, required=True)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    certify_pool(args.survivors, args.mode, args.bound, args.out)
