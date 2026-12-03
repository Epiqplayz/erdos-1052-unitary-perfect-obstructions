# Literature Survey & Preprint Audit

| Year | Author(s) | Core Contribution | Status vs. This Repository |
|---|---|---|---|
| 1966 | Subbarao & Warren | Found $6, 60, 90, 87{,}360$; no odd UPN; fixed-$k$ and fixed-$a$ finiteness | Classical foundation (formalized in `lean4/`) |
| 1975 | Wall | Found 24-digit $N_5$ ($\omega=12, a=18$); $\max q_i > 2^{15}$ | Verified |
| 1978 | Frei | $3\nmid n \implies a\ge 144, \omega_{\mathrm{odd}}\ge 144, n > 10^{440}$ | Improved to $a\ge 5{,}692, \omega_{\mathrm{odd}}\ge 3{,}744, n > 10^{25{,}385}$ |
| 1988 | Wall | Any 6th UPN has $\omega(n) \ge 10$ | Improved to $\omega(n) \ge 14$ ($\ge 11$ pure-Python) |
| 1989 | Graham | Only $6, 60, 87{,}360$ have squarefree odd part ($V_{\ge 2} = \emptyset$) | Generalized: $3\nmid n \implies |V_{\ge 2}| \ge 3$ |
| 2007 | Goto | $n < 2^{2^{\omega(n)}}$ | Sharpened to $n < 2^{0.437239 \cdot 2^{\omega(n)}}$ |
| May 2026 | Maciejewski (`arXiv:2605.20475v2`) | Claimed 3-Higgs Prop 1, Filter O, $N > 10^{3\times 10^6}$ | Refuted & withdrawn by author in v3.0.0 |
| Jul 2026 | `erdosproblemaday.com/report/1052` | CP-SAT proof $\max q_i > 10^7$ | Extended $10^9\times$ to $\max q_i > 10^{16}$ |
| Nov 2026 | `tommac/unitary-perfect-numbers` v3.0.0 | Unconditional $a \ge 18$, $a \notin \{19,21,23,25\}$ | Independently corroborated across 19 exponents |
