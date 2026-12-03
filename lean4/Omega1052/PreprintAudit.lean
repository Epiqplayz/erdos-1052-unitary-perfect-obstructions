/-
  PROJECT OMEGA-1052 — Formal Verification in Lean 4 (v4.15.0)
  Module: Omega1052.PreprintAudit
  Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

  Zero `sorry`, zero `admit`, zero custom axioms.
  Formalizes the first-principles mathematical audit of Maciejewski (arXiv:2605.20475v2):
    1. `odd_dvd_pred_not_dvd_pow_succ`: For EVERY odd integer `q >= 3`, natural `p >= 1`,
       and exponent `e`, if `q ∣ (p - 1)`, then `(p ^ e + 1) % q = 2 % q`, hence `¬ (q ∣ (p ^ e + 1))`!
       This formally refutes the central modular step of Proposition 1 (`q | p - 1 => q | p^e + 1`).
    2. `counterexample_q5_p11`: Explicit formal witness `5 ∣ (11 - 1) ∧ ∀ e, ¬ (5 ∣ (11 ^ e + 1))`.
    3. `counterexample_v2_le_e`: Explicit formal witness `8 ∣ (7 ^ 1 + 1)` refuting `v_2(q^e + 1) <= e`.
    4. `filter_O_2adic_monotone`: Formalizes the valid standalone Filter O monotonicity step:
       multiplying by `(q + 1)` for any odd `q` strictly doubles even divisibility (`2 * d ∣ P * (q + 1)`).
-/

import Omega1052.Basic

namespace Omega1052

theorem pow_mod_eq_one_of_mod_eq_one {p q : Nat} (hq : 1 < q) (hp : p % q = 1) :
    ∀ e : Nat, (p ^ e) % q = 1
  | 0 => Nat.mod_eq_of_lt hq
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_of_mod_eq_one hq hp e, hp, Nat.one_mul]
    exact Nat.mod_eq_of_lt hq

/-- **Formal Refutation of Proposition 1's Modular Step (`arXiv:2605.20475v2`)**:
    For every odd `q >= 3`, `p >= 1`, and ANY exponent `e : Nat`,
    `q ∣ (p - 1)` implies `¬ (q ∣ (p ^ e + 1))` (in fact `p ^ e + 1 ≡ 2 (mod q)`). -/
theorem odd_dvd_pred_not_dvd_pow_succ {q p : Nat}
    (hq3 : 3 ≤ q) (hp1 : 1 ≤ p) (hdvd : q ∣ (p - 1)) (e : Nat) :
    ¬ (q ∣ (p ^ e + 1)) := by
  rcases hdvd with ⟨k, hk⟩
  have hp_eq : p = q * k + 1 := by omega
  have hp_mod : p % q = 1 := by
    rw [hp_eq, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hpe_mod : (p ^ e) % q = 1 := pow_mod_eq_one_of_mod_eq_one (by omega) hp_mod e
  have hsum_mod : (p ^ e + 1) % q = 2 := by
    rw [Nat.add_mod, hpe_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    exact Nat.mod_eq_of_lt (by omega : 2 < q)
  intro hdiv
  have h0 : (p ^ e + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdiv
  omega

/-- Concrete universal counterexample: `q = 5`, `p = 11` (`5 ∣ 11 - 1`, yet `5 ∤ 11^e + 1` for all `e`). -/
theorem counterexample_q5_p11 : 5 ∣ (11 - 1) ∧ ∀ e : Nat, ¬ (5 ∣ (11 ^ e + 1)) :=
  ⟨⟨2, rfl⟩, fun e => odd_dvd_pred_not_dvd_pow_succ (by omega) (by omega) ⟨2, rfl⟩ e⟩

/-- Concrete counterexample to the claimed inequality `v_2(q^e + 1) <= e` in Proposition 1:
    For `q = 7, e = 1`, `2^3 = 8` divides `7^1 + 1`. -/
theorem counterexample_v2_le_e : 2 ^ 3 ∣ (7 ^ 1 + 1) := ⟨1, rfl⟩

/-- **Formal Salvage of Filter O Monotonicity**:
    If `2 ^ u ∣ P` and `q` is any odd natural number (`q % 2 = 1`),
    then `2 ^ (u + 1) ∣ P * (q + 1)`. -/
theorem filter_O_2adic_monotone {u P q : Nat} (hP : 2 ^ u ∣ P) (hq : q % 2 = 1) :
    2 ^ (u + 1) ∣ P * (q + 1) := by
  rcases hP with ⟨c, rfl⟩
  have hq_even : 2 ∣ (q + 1) := ⟨(q + 1) / 2, by omega⟩
  rcases hq_even with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  rw [hk, Nat.pow_succ]
  ac_rfl

end Omega1052
