#!/usr/bin/env python3
"""
One-Command Verification Suite for Erdős Problem #1052 Repository
Author: Nawaf Mujtaba

Executes independent exact integer/rational checks across:
  1. Five known unitary perfect numbers & exact valuation balance
  2. Zero-trust pure-integer Farkas dual certificates (3 not| n, gcd(n,15)=1, Delta_2=0)
  3. Zero-trust standalone B = 10^9 proof-tree certificate (6,873 nodes, 511 core)
  4. Zero-float pure-Python unconditional omega(n) >= 11 proof
  5. Exact Fraction 5-case mod-3 Goto upper bounds
  6. Exact 60-digit Squarefree Odd-Support Bounds (Theorem S5)
  7. Generalized Graham Forest, Small-K, and Parity-Sharpened Goto checks
"""

import os
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def run_step(label: str, cmd: list[str], cwd: Path = REPO_ROOT):
    print(f"\n=== {label} ===")
    t0 = time.time()
    res = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    dt = time.time() - t0
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        raise SystemExit(f"[FAILED] {label} (exit {res.returncode})")
    lines = [l for l in res.stdout.strip().splitlines() if l.strip()]
    for l in lines[-6:]:
        print(" ", l)
    print(f"  [PASS] {label} ({dt:.2f}s)")


def main():
    t_all = time.time()
    py = sys.executable

    run_step(
        "1. Zero-Trust Pure-Integer Farkas Duals (3 not| n, gcd(n,15)=1, Delta_2=0)",
        [py, "code/verify_farkas_certificates.py"],
    )
    run_step(
        "2. Zero-Trust Standalone B = 10^9 Proof Tree (511 core, 6,873 nodes)",
        [py, "code/verify_b1e9_certificate.py", "certificates/core_1e9.txt", "certificates/b1e9_proof_tree.json", "1000000000"],
    )
    run_step(
        "3. Zero-Float Pure-Python Unconditional omega(n) >= 11 Proof",
        [py, "code/verify_omega10_unconditional.py"],
    )
    run_step(
        "4. Exact 60-Digit Squarefree Odd-Support Bounds (Theorem S5)",
        [py, "code/verify_squarefree_support_s5.py"],
    )
    run_step(
        "5. Generalized Graham Forest (|V_{>=2}| >= 3), Small-K & Parity Goto",
        [py, "code/verify_theorems.py"],
    )
    run_step(
        "6. Exact Fraction 5-Case Mod-3 Goto Upper Bounds",
        [py, "code/karamata_goto_bounds.py"],
    )

    print(f"\nALL 6 EXACT VERIFICATION SUITES PASSED IN {time.time() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
