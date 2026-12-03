# Lean 4 Formalization Status

## Included Projects
1. **Primary Modular Suite (`lean4/Omega1052/`, Lean 4.15):**
   - `Basic.lean` (49 declarations), `ParityAndExcess.lean` (16), `PeelingAndBounds.lean` (8), `PreprintAudit.lean` (5), `SmallOmega.lean` (4), `Round2Breakthroughs.lean` (19), `Round3Breakthroughs.lean` (11).
   - **Total:** 112 theorems/lemmas; statically audited with **`0 sorry`**, **`0 admit`**, **`0 custom axioms`**.
2. **Compiled Standalone Suite (`lean4/Erdos1052_Standalone/`, Lean `v4.37.0-rc1` + Mathlib):**
   - `Erdos1052.lean` (47 theorems/lemmas, `0 sorry`).
   - Verified compilation log preserved in `lean4/Erdos1052_Standalone/lean_build.log` (`lake build`, exit 0, `2,625` jobs; 15 axiom-checked theorems using standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Scope Limitations
- Large finite box-search certificates ($B = 10^{12}..10^{16}$), Farkas dual arrays, and GMP $\omega(n) \ge 14$ search trees are verified by standalone zero-float Python/C++ checkers rather than replayed inside the Lean kernel.
