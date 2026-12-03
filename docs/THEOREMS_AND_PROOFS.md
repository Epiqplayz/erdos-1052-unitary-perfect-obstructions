# Consolidated Theorems and Proofs

## 1. Classical Foundations & Generalized No-Odd Theorem (`PROVED`)
For every odd integer $n > 1$, strong induction on $\omega(n)$ peeling $p^e \parallel n$ ($p \ge 3$ odd, $2 \mid (p^e+1)$, $p^e+1 < 2p^e$) gives $k \ge 1$ with $2^k \mid \sigma^*(n)$ and $\sigma^*(n) < 2^k n$. Hence $\sigma^*(n) \ne 2^s n$ for all odd $n > 1$ and all $s \ge 0$. For even $n = 2^a m$, comparing valuations in $(2^a+1)\prod_{i=1}^r(q_i+1) = 2^{a+1} m$ yields $\sum_{i=1}^r v_2(q_i+1) = a + 1$ ($r \le a+1$) and $v_s(2^a+1) + \sum_{i=1}^r v_s(q_i+1) = e_s$ for every odd prime $s$.

## 2. Maximal-Component Trichotomy (`PROVED`)
Let $q_{\max} = \max(\{2^a\} \cup \{p_i^{e_i}\})$. If $q_{\max} = p$ is an odd prime with $p \parallel n$, then $p \mid \sigma^*(n)$ forces $p \mid (q_j+1)$ for some $q_j < p$. Since $0 < q_j + 1 \le p$, this forces $q_j = p - 1$ (even), so $q_j = 2^a$ and $p = 2^a + 1 = F_m$ is a Fermat prime. Combined with $B = 10^{16}$ and compositeness of $F_5..F_{32}$, any 6th UPN satisfies $a \ge 54$, $\exists p^e \parallel n\,(e\ge 2)$ with $p^e > 10^{16}$, or an undiscovered Fermat prime $F_m$ ($m \ge 33$).

## 3. Valuation-Matrix Log-Potential & Neumann Contraction (`PROVED`)
Let $h_i = \ln q_i = e_i \ln p_i$, $M_{ij} = v_{p_j}(q_i+1)$, $P_{ij} = M_{ij}/e_j$, $m_{0,i} = v_2(q_i+1)$, and $\varepsilon_i = \ln(1+1/q_i)$. Then $\sum_j P_{ij} h_j = \ln(q_i+1) - m_{0,i}\ln 2 = h_i + \varepsilon_i - m_{0,i}\ln 2$, giving $(I-P)\mathbf{h}_{\mathrm{odd}} = \mathbf{m}_0\ln 2 - \boldsymbol{\varepsilon}_{\mathrm{odd}}$. Column sums satisfy $\sum_i P_{ij} = 1 - v_{p_j}(2^a+1)/e_j \le 1$, and dyadic reachability forces $\rho(P) < 1$ unconditionally, so $\mathbf{h}_{\mathrm{odd}} \le (\ln 2)(I-P)^{-1}\mathbf{m}_0$. On $V_1(n)$, $p_j \le (p_i+1)/2 < p_i$ makes $P_{V_1, V_1}$ strictly lower-triangular (nilpotent), forcing every odd valuation cycle through $V_{\ge 2}(n)$.

## 4. Two-Sided Peeling Core Bounds (`PROVED`)
For all $B \ge 16$, $2\lfloor\log_2(B-1)\rfloor - 2 \le |\mathcal{C}(B)| \le (\frac{1}{\ln 2}+o(1))B^{1/2}$:
- *Lower bound:* $U(B) = \bigcup_{a=1}^{\lfloor\log_2(B-1)\rfloor} S_a$ (downward odd-prime closures of $2^a$) is sink- and source-closed with $\ge 2A-2$ elements by Zsigmondy's theorem and total 2-adic supply $\ge A+1$.
- *Upper bound:* For $y = \sqrt{(B+1)/2}$, every odd $q \le B$ has at most one prime factor of $q+1$ exceeding $y$, decomposing $\mathcal{C}(B) \cap (y, B]$ into disjoint unbranched chains of length $\le \frac{1}{2}\log_2 B$ rooted at $\le \log_2 B$ seed primes plus $\le (2+o(1))\frac{\sqrt{B}}{\ln B}$ higher odd prime powers $r^e \le B$ ($e \ge 2$).

## 5. Top-Down Dyadic Shell Reachability (`PROVED`)
With $X_0 = B$ and $X_{j+1} = \lfloor(X_j+1)/2\rfloor$, any odd prime $p \in (X_{j+1}, X_j]$ with $p \parallel n$ divides $2^a+1$ or some odd $q_i+1$, forcing $q_i \ge 2p-1 \ge 2X_{j+1}+1 > X_j$. Seeding $\{2^a \le B\}$ and all higher odd prime powers $\{p^e \le B : e \ge 2\}$ ($p \le \sqrt{B}$) and descending shells is 100% lossless in $O(\sqrt{B}\log\log B)$ sieve space.

## 6. Mersenne-Supplier Forcing, Global Conservation, Decoupling, & Squarefree Support (`PROVED`)
- **Mersenne Forcing:** For odd $t \ge 3$, $\operatorname{ord}_{2^t-1}(2) = t$ odd precludes $(2^t-1) \mid (2^a+1)$, and $2^t - 1 \equiv 3 \pmod 4$ precludes $(2^t-1) \mid (p^{2b}+1)$; thus every $M_t \ge 7$ dividing $n$ requires an odd-exponent supplier $p_j^{e_j} \ge 2^{t+1}-3$.
- **Global Conservation:** From $M(n) + E(n) = \Omega_{\mathrm{odd}}(2^a+1) + \sum_{q_j \notin \mathcal{M}}(\Omega_{\mathrm{odd}}(q_j+1)-1)$ and $\sum_{q_j \notin \mathcal{M}}(\Omega_{\mathrm{odd}}(q_j+1)-1) \ge M_{\ge 7}(n) - S_{\mathcal{M}}(n)$, cancelling $M_{\ge 7}(n)$ gives $E(n) + S_{\mathcal{M}}(n) + \mathbf{1}_{3\parallel n} \ge \Omega_{\mathrm{odd}}(2^a+1)$.
- **Decoupling Lemma:** $\prod_{i=1}^r(1+1/q_i) = N/D = 2^{a+1}/(2^a+1) \iff (2D-N)2^a = N$.
- **Squarefree Support:** $\prod_{p\text{ odd}}(1+1/p^2) = 12/\pi^2$ bounds $\prod_{r \in V_{\ge 2}}(1+1/r^{e_r})$ from above, forcing $|V_1| \ge 3$ ($a\ge 16$), $\ge 15$ ($\Delta_2=0$), $\ge 87$ ($3\nmid n$), and $\ge 1{,}490$ ($\gcd(n,15)=1$).
