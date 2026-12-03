#!/usr/bin/env python3
"""
PROJECT OMEGA-1052 — Standalone Zero-Dependency Proof-Tree Verifier
Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

Independently verifies `certificates/b1e9_proof_tree.json` against
`certificates/core_1e9.txt` using ONLY Python's built-in arbitrary-precision
integers (`int`) and `json` module. ZERO external libraries, ZERO solvers,
and ZERO floating-point operations are used.
"""

import json
import math
import sys
import time
from collections import defaultdict


def is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def factor_odd_part(x: int):
    v2 = 0
    while (x & 1) == 0:
        x >>= 1
        v2 += 1
    facs = []
    d = 3
    while d * d <= x:
        if x % d == 0:
            c = 0
            while x % d == 0:
                x //= d
                c += 1
            facs.append((d, c))
        d += 2
    if x > 1:
        facs.append((x, 1))
    return v2, facs


def main():
    core_path = sys.argv[1] if len(sys.argv) > 1 else "certificates/core_1e9.txt"
    cert_path = sys.argv[2] if len(sys.argv) > 2 else "certificates/b1e9_proof_tree.json"
    B = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9

    t0 = time.time()
    items = []
    q_to_idx = {}
    with open(core_path, "r", encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            p, e, q = int(parts[0]), int(parts[1]), int(parts[2])
            assert is_prime_exact(p), f"Non-prime base {p}"
            assert e >= 1 and p**e == q <= B, f"Invalid prime power {p}^{e}={q}"
            assert q not in q_to_idx, f"Duplicate component {q}"
            idx = len(items)
            q_to_idx[q] = idx
            v2, facs = factor_odd_part(q + 1)
            items.append((p, e, q, (-e if p == 2 else v2), facs))

    N = len(items)
    # Check all powers of 2 up to B are present:
    expected_a = []
    pw = 2
    a_exp = 1
    while pw <= B:
        assert pw in q_to_idx, f"Missing 2^{a_exp}={pw} in core!"
        expected_a.append(a_exp)
        pw *= 2
        a_exp += 1

    by_base = defaultdict(list)
    prime_terms = defaultdict(list)  # prime r -> list of (idx, coeff)
    for idx, (p, e, q, v2, facs) in enumerate(items):
        by_base[p].append(idx)
        if p != 2:
            prime_terms[p].append((idx, -e))
            prime_terms[2].append((idx, v2))
        for r, c in facs:
            prime_terms[r].append((idx, c))

    odd_bases = sorted([p for p in by_base if p != 2], key=lambda b: min(items[i][2] for i in by_base[b]))
    for b in odd_bases:
        by_base[b].sort(key=lambda i: items[i][2])

    # Pre-group positive terms by base prime for each odd prime r:
    pos_by_base = {}
    neg_terms = {}
    for r, terms in prime_terms.items():
        if r == 2:
            continue
        pb = defaultdict(list)
        negs = []
        for idx, c in terms:
            if c > 0:
                pb[items[idx][0]].append((idx, c))
            else:
                negs.append((idx, c))
        pos_by_base[r] = list(pb.items())
        neg_terms[r] = negs

    def check_constraint_infeasible(r: int, assign: list, target_v2: int) -> bool:
        """Returns True iff prime r's linear valuation equation + base exclusivity is strictly infeasible."""
        if r == 0:
            # Base exclusivity violated somewhere
            for b, idxs in by_base.items():
                if sum(1 for i in idxs if assign[i] == 1) > 1:
                    return True
            return False
        if r == 2:
            # Check base exclusivity on odd bases too:
            cur = 0
            max_add = 0
            for b in odd_bases:
                ones = [i for i in by_base[b] if assign[i] == 1]
                if len(ones) > 1:
                    return True
                if len(ones) == 1:
                    cur += items[ones[0]][3]
                else:
                    best = 0
                    for i in by_base[b]:
                        if assign[i] == -1 and items[i][3] > best:
                            best = items[i][3]
                    max_add += best
            return (cur > target_v2) or (cur + max_add < target_v2)
        else:
            # Odd prime r: sum c_i x_i == 0 under base exclusivity
            fixed = 0
            min_add = 0
            for idx, c in neg_terms.get(r, []):
                b = items[idx][0]
                if sum(1 for i in by_base[b] if assign[i] == 1) > 1:
                    return True
                if assign[idx] == 1:
                    fixed += c
                elif assign[idx] == -1:
                    # Wait: if another power of r is already 1, idx cannot be 1!
                    if not any(assign[i] == 1 for i in by_base[b]):
                        if c < min_add:
                            min_add = c
            max_add = 0
            for bp, plist in pos_by_base.get(r, []):
                ones = [i for i in by_base[bp] if assign[i] == 1]
                if len(ones) > 1:
                    return True
                if len(ones) == 1:
                    for idx, c in plist:
                        if idx == ones[0]:
                            fixed += c
                else:
                    best = 0
                    for idx, c in plist:
                        if assign[idx] == -1 and c > best:
                            best = c
                    max_add += best
            return (fixed + min_add > 0) or (fixed + max_add < 0)

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    subtrees = {entry["a"]: entry for entry in cert["subtrees_by_2adic_exponent"]}
    assert sorted(subtrees.keys()) == expected_a, "Missing 2-adic exponent subtrees!"

    checked_nodes = 0
    checked_steps = 0
    found_upns = []

    def verify_node(node: dict, assign: list, target_v2: int):
        nonlocal checked_nodes, checked_steps
        checked_nodes += 1
        modified = []

        for q, val, w_prime in node.get("steps", []):
            checked_steps += 1
            idx = q_to_idx[q]
            assert val in (0, 1), f"Invalid literal value {val}"
            if assign[idx] != -1:
                assert assign[idx] == val, f"Step contradicts existing assignment on q={q}"
                continue
            # Hypothetically set idx = 1 - val and assert witness constraint `w_prime` is IMMEDIATELY infeasible!
            assign[idx] = 1 - val
            ok = check_constraint_infeasible(w_prime, assign, target_v2)
            assert ok, f"UNJUSTIFIED PROPAGATION STEP: q={q} -> {val} (witness r={w_prime})!"
            assign[idx] = val
            modified.append(idx)

        ntype = node["type"]
        if ntype == "valuation_conflict":
            w_p = node["prime"]
            if node.get("reason") == "exhausted_unset_vars":
                assert all(assign[i] != -1 for b in odd_bases for i in by_base[b])
                assert check_constraint_infeasible(2, assign, target_v2)
            elif node.get("reason") == "contradictory_assignment":
                # A forced literal conflicted directly; check SOME prime or base is infeasible:
                assert any(check_constraint_infeasible(r, assign, target_v2) for r in ([0, 2] + list(pos_by_base.keys())))
            else:
                assert check_constraint_infeasible(w_p, assign, target_v2), (
                    f"Invalid valuation_conflict at prime {w_p}, reason={node.get('reason')}"
                )

        elif ntype in ("product_exceeded", "product_shortfall_at_zero_v2", "product_upper_bound_prune"):
            # Recompute exact rational product from scratch in pure Python ints!
            num, den = 1, 1
            used_v2 = 0
            for idx, (p, e, q, v2, _) in enumerate(items):
                if assign[idx] == 1:
                    num *= (q + 1)
                    den *= q
                    if p != 2:
                        used_v2 += v2
            rem_v2 = target_v2 - used_v2
            if ntype == "product_exceeded":
                assert num > 2 * den or (num == 2 * den and rem_v2 > 0), "Invalid product_exceeded leaf!"
            elif ntype == "product_shortfall_at_zero_v2":
                assert rem_v2 == 0 and num != 2 * den, "Invalid product_shortfall_at_zero_v2 leaf!"
            elif ntype == "product_upper_bound_prune":
                assert rem_v2 >= 0
                ub_num, ub_den = num, den
                picked = 0
                for b in odd_bases:
                    if any(assign[i] == 1 for i in by_base[b]):
                        continue
                    unset = [i for i in by_base[b] if assign[i] == -1]
                    if unset and picked < rem_v2:
                        qq = items[unset[0]][2]  # smallest unset q for base b
                        ub_num *= (qq + 1)
                        ub_den *= qq
                        picked += 1
                assert ub_num < 2 * ub_den, "Invalid product_upper_bound_prune leaf!"

        elif ntype == "solution":
            chosen = [idx for idx in range(N) if assign[idx] == 1]
            bases = [items[idx][0] for idx in chosen]
            assert len(bases) == len(set(bases)), "Duplicate prime base in solution!"
            n_val = 1
            sig_val = 1
            for idx in chosen:
                q = items[idx][2]
                n_val *= q
                sig_val *= (q + 1)
            assert sig_val == 2 * n_val, f"sigma*(n) != 2n for {n_val}"
            assert str(n_val) == node["upn"]
            found_upns.append(n_val)

        elif ntype == "branch":
            bq = node["branch_q"]
            bidx = q_to_idx[bq]
            assert assign[bidx] == -1, f"Branching on already-assigned q={bq}"

            # Branch 1: bq = 1 (and sibling powers of same base = 0 by base exclusivity)
            assign[bidx] = 1
            bp = items[bidx][0]
            sibs = []
            for s_i in by_base[bp]:
                if s_i != bidx and assign[s_i] == -1:
                    assign[s_i] = 0
                    sibs.append(s_i)
            verify_node(node["when_1"], assign, target_v2)
            for s_i in sibs:
                assign[s_i] = -1

            # Branch 0: bq = 0
            assign[bidx] = 0
            verify_node(node["when_0"], assign, target_v2)
            assign[bidx] = -1
        else:
            raise AssertionError(f"Unknown node type: {ntype}")

        for idx in reversed(modified):
            assign[idx] = -1

    for a in expected_a:
        assign = [-1] * N
        q2 = 1 << a
        for idx in by_base[2]:
            assign[idx] = 1 if items[idx][2] == q2 else 0
        verify_node(subtrees[a]["root"], assign, a + 1)

    found_upns.sort()
    expected_upns = [6, 60, 90, 87360, 146361946186458562560000]
    assert found_upns == expected_upns, f"Mismatch in UPNs: {found_upns}"

    dt = time.time() - t0
    print(f"[VERIFIED OK] Core size={N} (B={B}), Proof nodes={checked_nodes}, "
          f"Step-witnessed propagations={checked_steps}, Solutions={len(found_upns)}, Time={dt:.2f}s")
    print(f"Certified Unitary Perfect Numbers: {found_upns}")


if __name__ == "__main__":
    main()
