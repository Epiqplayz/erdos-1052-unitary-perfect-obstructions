# Structural Obstructions, Spectral Valuation Dynamics, Exact Box Classifications to $10^{16}$, and Unconditional $\omega(n) \ge 14$ for Unitary Perfect Numbers (Erdős Problem #1052)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24767217.svg)](https://doi.org/10.5281/zenodo.24767217)

**Author:** Nawaf Mujtaba  
**Problem Status:** Erdős Problem #1052 (*Are there finitely many unitary perfect numbers?*, https://www.erdosproblems.com/1052, OEIS `A002827`) remains **OPEN**. This repository presents independently verifiable unconditional structural theorems, exact integer-certified computational records, zero-trust Farkas dual certificates, and Lean 4 formalizations, with all refuted and unverified exploratory claims excluded.

## Main Results

1. **Exact Component-Box Classification to $B = 10^{16}$ (`COMPUTATIONALLY CERTIFIED` + `PROVED`):**
   - Top-down dyadic shell reachability (`docs/THEOREMS_AND_PROOFS.md` §5) collapses all prime powers $p^e \le 10^{16}$ into **3,069 exact survivors** (`53` powers of $2$ and `3,016` odd prime powers).
   - Dual independent zero-float engines (C++17+GMP in `38.55 s` and OR-Tools CP-SAT in `67.40 s`) certify that any 6th unitary perfect number satisfies $\max_{p^e \parallel n} p^e > 10^{16}$ (a $10^9\times$ extension over the July 2026 $10^7$ frontier) and exclude all unitary $2^s$-multiperfect numbers ($s \ge 2$) in $B \le 10^{16}$.
2. **Unconditional Lower Bound $\omega(n) \ge 14$ & 19 Unbounded Fixed-$v_2(n)$ Closures (`COMPUTATIONALLY CERTIFIED`):**
   - Improves Wall's (1988) $\omega(n) \ge 10$ record by $+4$: $\omega(n) \ge 11$ is verified directly in zero-float pure Python (`code/verify_omega10_unconditional.py`, `1.64 s`), and $\omega(n) \ge 14$ is certified via audited exact C++17+GMP branch-and-bound (`20.1M` nodes, `0` unresolved; `certificates/omega13_unconditional.log`).
   - Closes **19 unbounded exponents** $a = v_2(n) \in \{1..15, 17, 19, 21, 23\}$ over all $\mathbb{N}$ (zero box bound, 3-way consensus).
3. **Zero-Trust Pure-Integer Farkas Lower Bounds (`COMPUTATIONALLY CERTIFIED` + `PROVED`):**
   - $3 \nmid n \implies 2 \mid a,\; a \ge 5{,}692,\; \omega_{\mathrm{odd}}(n) \ge 3{,}744,\; n > 10^{25{,}385}$ (improving Frei 1978's $10^{440}$), plus $|V_{\ge 2}(n)| \ge 3$ (Generalized Graham Forest) and $|V_1(n)| \ge 87$.
   - $\gcd(n, 15) = 1 \implies 2 \mid a,\; a \ge 72{,}098,\; \omega_{\mathrm{odd}}(n) \ge 66{,}961,\; n > 10^{415{,}145}$ and $|V_1(n)| \ge 1{,}490$.
   - $\Delta_2(n) = 0,\; n \ne 90 \implies a \ge 860,\; \omega_{\mathrm{odd}}(n) \ge 861,\; n > 10^{5{,}372}$ ($a \ge 1{,}055$ via exact-scaled HiGHS MILP) and $|V_1(n)| \ge 15$.
4. **Unconditional Structural, Spectral, & Core-Growth Theorems (`PROVED`):**
   - **Maximal-Component Trichotomy:** $q_{\max} \in \{2^a,\; p^e\,(e \ge 2),\; F_m = 2^{2^m} + 1\}$ unconditionally.
   - **Valuation-Matrix Log-Potential & Neumann Contraction:** $(I - P)\mathbf{h}_{\mathrm{odd}} = \mathbf{m}_0 \ln 2 - \boldsymbol{\varepsilon}_{\mathrm{odd}}$ with $\rho(P) < 1$, $P_{V_1, V_1}$ strictly lower-triangular (nilpotent), and every odd valuation cycle forced through $V_{\ge 2}(n)$.
   - **Two-Sided Peeling Core Bounds:** $2\lfloor\log_2(B-1)\rfloor - 2 \le |\mathcal{C}(B)| \le (\frac{1}{\ln 2}+o(1)) B^{1/2}$ for all $B \ge 16$.
   - **Global Conservation, Decoupling, & Goto Sharpening:** $E(n) + S_{\mathcal{M}}(n) + \mathbf{1}_{3\parallel n} \ge \Omega_{\mathrm{odd}}(2^a+1)$; $(2D-N)2^a = N$; and 5-case mod-3 Goto upper bounds $n < 2^{0.437239 \cdot 2^{\omega(n)}}$ and $n < 2^{0.523721 \cdot 2^{v_2(n)}}$.
5. **Five Proved Impossibility Barriers & Preprint Refutation (`PROVED` / `REFUTED`):**
   - Formal proofs of the Dirichlet Valuation-Evasion Obstruction, Multi-Sink Shared-Supplier Construction, Global $abc$ Odd-Part Cancellation, $S$-Unit Solution-Count Barrier, and Zsigmondy $e = 1$ Barrier, plus refutation of `arXiv:2605.20475v2` Prop. 1 & Filter O.
6. **Lean 4 Formalization (`lean4/`):**
   - Modular `Omega1052` suite (`112` theorems/lemmas) plus standalone `Erdos1052` (`47` compiled theorems with archived build log, `0 sorry`, standard axioms only).

## Certified Component-Box Ladder

| Box Bound $B$ | Surviving Powers of 2 | Surviving Odd Prime Powers | Total Core $|\mathcal{C}(B)|$ | Certification Engine | Certificate / Survivor File |
|---|---|---|---|---|---|
| $10^7$ | 23 | 262 | 285 | C++17 + GMP / CP-SAT | `certificates/survivors_1e7.txt` |
| $10^9$ | 29 | 482 | 511 | Zero-Trust Proof Tree (`6,873` nodes) | `certificates/b1e9_proof_tree.json` |
| $10^{12}$ | 39 | 1,244 | 1,283 | C++17 Dyadic Cascade + CP-SAT | `certificates/cert_1e12_cpsat.json` |
| $10^{14}$ | 46 | 1,987 | 2,033 | 3-Way Consensus (GMP + CP-SAT) | `certificates/cert_1e14_cpsat.json` |
| $10^{15}$ | 49 | 2,518 | 2,567 | 2-Way Consensus (GMP) | `certificates/b1e15_box_certificate.json` |
| **$10^{16}$** | **53** | **3,016** | **3,069** | **Dual-Engine (C++17+GMP + CP-SAT)** | **`certificates/survivors_1e16.txt`** |

## One-Command Reproduction

Requires **Python 3.10+** (`sympy` optional for `verify_theorems.py`; all core Farkas and $B=10^9$ proof-tree checks use pure Python standard library with zero floating-point arithmetic):

```bash
python3 code/verify_all.py
```

To verify cryptographic integrity of all files:

```bash
sha256sum -c SHA256SUMS.txt
```

## Repository Structure

- `paper/`: Publication-ready LaTeX paper (`erdos1052_unitary_perfect_nawaf.tex`), compiled PDF (`erdos1052_unitary_perfect_nawaf.pdf`), and `references.bib`.
- `code/`: One-command verifier (`verify_all.py`), zero-trust Farkas & proof-tree verifiers, pure-Python $\omega(n) \ge 11$ prover, Goto/Graham/S5 verifiers, and C++17+GMP engines (`box_closure_1e16.cpp`, `solve_box_exact.cpp`, `verify_omega13_unbounded.cpp`, `fixed_a_fast.cpp`).
- `certificates/`: Machine-checkable JSON certificates (Farkas duals, $B = 10^9$ proof tree, $B = 10^{12}..10^{16}$ boxes, fixed-$r$/fixed-$a$, spectral/multiperfect) and verification logs.
- `lean4/`: Modular Lean 4 formalization (`Omega1052/`, `112` declarations), compiled standalone suite (`Erdos1052_Standalone/`, `47` declarations + build log), and `LEAN4_STATUS.md`.
- `docs/`: `CLAIM_LEDGER.md`, `LIMITATIONS_AND_OPEN_GAPS.md`, `THEOREMS_AND_PROOFS.md`, `COUNTEREXAMPLES_AND_REFUTATIONS.md`, `LITERATURE_AND_PREPRINT_AUDIT.md`, and `REPRODUCIBILITY.md`.
- `data/`: Machine-readable JSON datasets (`claim_ledger.json`, `known_upns.json`, `peeling_core_growth.json`).
- `DISCLOSURE.md`: Author attribution and AI-assistance transparency statement.
- `LICENSE`: Standard MIT License.
- `CITATION.cff`: Machine-readable citation metadata.
- `SHA256SUMS.txt`: Cryptographic SHA-256 manifest for all files.

## AI-Assistance Disclosure & License

See `DISCLOSURE.md` for full AI-assistance transparency and verification standards. Released under the MIT License (`LICENSE`).
