/-
  PROJECT OMEGA-1052 — Formal Verification in Lean 4 (v4.15.0)
  Root Module: Omega1052
  Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

  Imports all five verified modules of the pure Lean 4 Core formalization:
    1. `Omega1052.Basic`           — `IsUnitaryDivisor`, `sigmaStar`, Euclid's lemma,
                                     prime-power formula, coprime multiplicativity, and
                                     exact formal certification of all 5 known UPNs (`6..N_5`).
    2. `Omega1052.ParityAndExcess` — Unconditional `no_odd_unitary_perfect` (`∀ n, n % 2 = 1 → ¬ IsUnitaryPerfect n`),
                                     2-adic excess invariants, and Frei's `3 ∤ m → a % 2 = 0` theorem.
    3. `Omega1052.SmallOmega`      — Complete pairwise-coprime fixed-`k` classification for `k = 1, 2, 3`
                                     (`6` at `k = 2`, `60` and `90` at `k = 3`).
    4. `Omega1052.PreprintAudit`   — Formal refutation of Maciejewski's Proposition 1 modular step
                                     (`q ∣ p - 1 → ¬ (q ∣ p^e + 1)`) and formal salvage of Filter O.
    5. `Omega1052.PeelingAndBounds`— Soundness of bidirectional valuation peeling, Subset Disjunctive
                                     Capacity Cuts (Farkas dual certificates), and Goto concave smoothing.
-/

import Omega1052.Basic
import Omega1052.ParityAndExcess
import Omega1052.SmallOmega
import Omega1052.PreprintAudit
import Omega1052.PeelingAndBounds
import Omega1052.Round2Breakthroughs
import Omega1052.Round3Breakthroughs
