# Refuted Claims & Exact Counterexamples

1. **Refutation of `arXiv:2605.20475v2` (Maciejewski, May 2026) — `REFUTED` (Withdrawn in v3.0.0):**
   - **Proposition 1 ($q \mid (p-1) \implies q \mid (p^e+1)$):** False for every odd prime $q$: $p \equiv 1 \pmod q \implies p^e + 1 \equiv 2 \not\equiv 0 \pmod q$ for all $e \ge 1$ (e.g., $q=3, p=7$: $3 \mid 6$, yet $7^e+1 \equiv 2 \pmod 3$).
   - **Filter O ($v_2(p^e+1)$ non-decreasing in $e$):** False for every $p \equiv 3 \pmod 4$: $v_2(3^1+1) = 2 > 1 = v_2(3^2+1)$.
   - **Odd-Balance Omission:** Omitted $v_q(2^a+1)$ fails at $n = 6, q = 3$ ($v_3(6)=1 \ne v_3(4)=0$).
   - **$H_{\mathrm{even}}$ Conjectures:** Refuted by 3-Higgs Cunningham pairs $(7,29), (13,53), (37,149), (79,317), (97,389)$.
2. **Excluded Exploratory AI Errors:**
   - Erroneous claim that $2^a + 1$ must be squarefree (conflated $v_r(n) = e_r$ with $[r \mid n] \in \{0,1\}$; $v_r(2^a+1) \le e_r$ permits square factors when $r^2 \mid n$).
   - Unsubstantiated text-only claim of a 4.2-second $B = 10^7$ search without code or certificates.
3. **Failure of Greedy Pairwise-Coprime Sylvester Maximization at $j = 5$:**
   - Greedy $(2, 5, 11, 59, 653)$ achieves $2 - 10/423{,}797$, beaten nearly $4\times$ by non-greedy $(2, 5, 11, 61, 479)$ achieving $2 - 2/321{,}409$.
