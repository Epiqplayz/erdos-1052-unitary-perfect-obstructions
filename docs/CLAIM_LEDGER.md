# Audited Mathematical Claim Ledger

| Result | Summary | Verified Status | Evidence |
|---|---|---|---|
| **Erdős Problem #1052** | Global finiteness of unitary perfect numbers ($\sup \omega(n) < \infty \iff \sup v_2(n) < \infty$) | **OPEN** | `docs/LIMITATIONS_AND_OPEN_GAPS.md` |
| **Five Known UPNs** | Exact verification of $6, 60, 90, 87{,}360$, and 24-digit $N_5$ | **PROVED** | `code/verify_all.py`, `lean4/` |
| **Generalized No-Odd Theorem** | $\sigma^*(n) \ne 2^s n$ for all odd $n > 1$ and all $s \ge 0$ | **PROVED** | `docs/THEOREMS_AND_PROOFS.md` §1, `lean4/` |
| **Maximal-Component Trichotomy** | $q_{\max} \in \{2^a,\; p^e\,(e\ge 2),\; F_m = 2^{2^m}+1\}$ unconditionally | **PROVED** | `paper/` Thm 2.1, `docs/THEOREMS_AND_PROOFS.md` §2 |
| **Valuation-Matrix Log-Potential & Contraction** | $(I-P)\mathbf{h}_{\mathrm{odd}} = \mathbf{m}_0\ln 2 - \boldsymbol{\varepsilon}_{\mathrm{odd}}$, $\rho(P)<1$, $P_{V_1,V_1}$ nilpotent | **PROVED** | `paper/` Thm 2.2, `code/verify_diophantine_spectral.py` |
| **Two-Sided Peeling Core Bounds** | $2\lfloor\log_2(B-1)\rfloor - 2 \le |\mathcal{C}(B)| \le (\frac{1}{\ln 2}+o(1))B^{1/2}$ ($B \ge 16$) | **PROVED** | `paper/` Thm 2.3, `docs/THEOREMS_AND_PROOFS.md` §4 |
| **Mersenne Forcing & Global Conservation** | $M_t \ge 7$ needs odd-exp supplier $\ge 2^{t+1}-3$; $E + S_{\mathcal{M}} + \mathbf{1}_{3\parallel n} \ge \Omega_{\mathrm{odd}}(2^a+1)$ | **PROVED** | `paper/` Thm 2.4(2), `docs/THEOREMS_AND_PROOFS.md` §6 |
| **Decoupling Lemma** | $2^a m \in \mathcal{U} \iff (2D-N)2^a = N$ where $\prod(1+1/q_i) = N/D$ | **PROVED** | `paper/` Thm 2.4(1) |
| **Squarefree Odd-Support Bounds** | $|V_1| \ge 3$ (6th UPN), $\ge 15$ ($\Delta_2=0$), $\ge 87$ ($3\nmid n$), $\ge 1{,}490$ ($\gcd(n,15)=1$) | **PROVED** | `paper/` Thm 2.4(3), `code/verify_squarefree_support_s5.py` |
| **5-Case Mod-3 Goto Upper Bounds** | $n < 2^{0.437239 \cdot 2^{\omega(n)}}$ and $n < 2^{0.523721 \cdot 2^{v_2(n)}}$ ($n \notin \{6,60,90,87360\}$) | **PROVED** | `paper/` Thm 2.4(4), `code/karamata_goto_bounds.py` |
| **Generalized Graham Forest** | $3 \nmid n \implies |V_{\ge 2}(n)| \ge 3$ | **COMPUTATIONALLY CERTIFIED + PROVED** | `code/verify_theorems.py` |
| **Component-Box Bound $B = 10^{16}$** | No 6th UPN and no $2^s$-multiperfect ($s\ge 2$) with $\max q_i \le 10^{16}$ (`3,069` core) | **COMPUTATIONALLY CERTIFIED** | `certificates/survivors_1e16.txt`, `certificates/box_exact_1e16.log`, `certificates/box_cpsat_1e16.log` |
| **Zero-Trust $B = 10^9$ Proof Tree** | Standalone 6,873-node proof tree over 511 core (zero float, zero solver trust) | **COMPUTATIONALLY CERTIFIED** | `certificates/b1e9_proof_tree.json`, `code/verify_b1e9_certificate.py` |
| **Unconditional $\omega(n) \ge 14$** | Improves Wall (1988) by $+4$ ($\omega \ge 11$ pure-Python; $\omega \ge 14$ GMP, 0 unresolved) | **COMPUTATIONALLY CERTIFIED** | `code/verify_omega10_unconditional.py`, `certificates/omega13_unconditional.log` |
| **19 Unbounded Fixed-$v_2(n)$ Exponents** | $a \in \{1..15,17,19,21,23\}$ closed over all $\mathbb{N}$ ($a=25$ for $e_3\le 35$) | **COMPUTATIONALLY CERTIFIED** | `certificates/fixed_a_certificate.json`, `certificates/fixed_a_summary.log` |
| **Zero-Trust Farkas ($3\nmid n$, $\gcd(n,15)=1$, $\Delta_2=0$)** | $n > 10^{25{,}385}$ ($3\nmid n$), $n > 10^{415{,}145}$ ($\gcd(n,15)=1$), $n > 10^{5{,}372}$ ($\Delta_2=0$) | **COMPUTATIONALLY CERTIFIED + PROVED** | `certificates/farkas_*_certificate.json`, `code/verify_farkas_certificates.py` |
| **Five Impossibility Barriers** | Dirichlet evasion, multi-sink suppliers, global $abc$ cancellation, $S$-unit count, Zsigmondy $e=1$ | **PROVED** | `paper/` §4, `docs/LIMITATIONS_AND_OPEN_GAPS.md` |
| **Refuted Preprint & Exploratory Claims (Excluded)** | `arXiv:2605.20475v2` Prop. 1 / Filter O / odd-balance; erroneous squarefree-$2^a+1$ claim | **EXCLUDED / REFUTED** | `docs/COUNTEREXAMPLES_AND_REFUTATIONS.md` |
