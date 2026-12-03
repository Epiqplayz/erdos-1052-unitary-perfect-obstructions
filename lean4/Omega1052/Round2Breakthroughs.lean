/-
  PROJECT OMEGA-1052 — Formal Verification in Lean 4 (v4.15.0)
  Module: Omega1052.Round2Breakthroughs
  Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

  Zero `sorry`, zero `admit`, zero custom axioms (pure Lean 4.15.0 Core).
  Formalizes ALL Round-2 structural theorems across Objectives 1, 2, 3, 5, and 6:
    1. Objective 3 (Top-Down Anchor Theorem `|C(B)| << B^(1/2)`):
       - `at_most_one_distinct_large_divisor`: No `q + 1` (`q ≤ B`) can be divisible by
         the product `p1 * p2` of two strictly distinct integers `> ⌊√B⌋`.
       - `odd_anchor_no_square_large_divisor`: No `q ≤ B` can have `2 * p^2 ∣ (q + 1)`
         for `p > ⌊√B⌋`.
       - `odd_supplier_step_le`: Every odd-prime supplier step `p ∣ (q + 1)` (`p, q` odd)
         satisfies `2 * p ≤ q + 1`.
    2. Objective 5 (Mod-3 Capacity-Lock Parity & Per-`m` 2-Adic Excess Lemmas):
       - `mod3_locked_component_mod6`: `x % 2 = 1`, `x % 3 ≠ 0`, `(x + 1) % 3 ≠ 0` => `x % 6 = 1`.
       - `mod3_locked_parity_invariant`: Fixes `|R(n)| mod 2` from `P_rem / Q_rem mod 3`.
       - `per_m_excess_sum`, `per_m_zero_excess_forces_one`, `zero_excess_forces_1_mod_12`, `mod3_exclude_3_5_11`.
    3. Objective 1 (`gcd(n, 15) = 1` Congruence Theorem):
       - `coprime15_forces_four_dvd_a`: `(2^a + 1) * P = 2^(a+1) * m` with `3 ∤ m` and `5 ∤ m` => `a % 4 = 0`.
    4. Objective 6 (Unitary Multiperfect & Near-Perfect Classifications):
       - `no_unitary_quasiperfect`: `∀ n ≥ 1, sigmaStar n ≠ 2 * n + 1`.
       - `unique_unitary_almost_perfect`: `∀ n ≥ 2, sigmaStar n = 2 * n - 1 ↔ n = 2`.
       - `odd_2s_multiperfect_ratio_lt`: `∏_{i=1}^s (2i + 2) < 2^s * ∏_{i=1}^s (2i + 1)` for all `s ≥ 1`.
-/

import Omega1052.Basic
import Omega1052.ParityAndExcess

namespace Omega1052

/-! ## 1. Top-Down Anchor Uniqueness & Chain-Length Lemmas (Objective 3) -/

/-- **Uniqueness of Large Prime Divisors (`> ⌊√B⌋`)**:
    For ANY `B : Nat`, if `(s + 1)^2 > B`, `q ≤ B`, and `s < p1 < p2`, then `p1 * p2 > q + 1`,
    so `p1 * p2` cannot divide `q + 1`. Thus every `q + 1` (`q ≤ B`) has AT MOST ONE prime factor `> ⌊√B⌋`. -/
theorem at_most_one_distinct_large_divisor {B s q p1 p2 : Nat}
    (hs : B < (s + 1) * (s + 1)) (hq : q ≤ B) (hp1 : s < p1) (hp2 : p1 < p2) :
    ¬ (p1 * p2 ∣ q + 1) := by
  intro hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ _ => omega
  have h1 : s + 1 ≤ p1 := by omega
  have h2 : s + 2 ≤ p2 := by omega
  have hmul1 : (s + 1) * (s + 2) ≤ p1 * p2 := Nat.mul_le_mul h1 h2
  have hexp : (s + 1) * (s + 2) = (s + 1) * (s + 1) + (s + 1) := by
    have h := Nat.mul_add (s + 1) (s + 1) 1
    rw [Nat.mul_one] at h
    exact h
  have hmulk : p1 * p2 ≤ (p1 * p2) * k := by
    calc p1 * p2 = (p1 * p2) * 1 := (Nat.mul_one _).symm
      _ ≤ (p1 * p2) * k := Nat.mul_le_mul_left _ hk_pos
  omega

/-- **Multiplicity-One of Large Prime Divisors on Odd Components**:
    For any `B < (s + 1)^2` and `q ≤ B`, `q + 1 < 2 * p^2` for all `p > s`. -/
theorem odd_anchor_no_square_large_divisor {B s q p : Nat}
    (hs : B < (s + 1) * (s + 1)) (hq : q ≤ B) (hp : s < p) :
    ¬ (2 * (p * p) ∣ q + 1) := by
  intro hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ _ => omega
  have hp_ge : s + 1 ≤ p := by omega
  have hpp : (s + 1) * (s + 1) ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
  have h2pp : 2 * ((s + 1) * (s + 1)) ≤ 2 * (p * p) := Nat.mul_le_mul_left 2 hpp
  have hmulk : 2 * (p * p) ≤ (2 * (p * p)) * k := by
    calc 2 * (p * p) = (2 * (p * p)) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 * (p * p)) * k := Nat.mul_le_mul_left _ hk_pos
  omega

/-- Single step of an odd-prime supplier chain: if `p` is odd, `q` is odd, and `p ∣ (q + 1)`,
    then `2 * p ≤ q + 1`. -/
theorem odd_supplier_step_le {p q : Nat}
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hdvd : p ∣ q + 1) :
    2 * p ≤ q + 1 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have hmod : (q + 1) % 2 = (p * k) % 2 := by rw [hk]
    rw [Nat.mul_mod, hp_odd, Nat.one_mul, Nat.mod_mod] at hmod
    omega
  have hk_ge2 : 2 ≤ k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ _ => omega
  have hm : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk_ge2
  omega

/-! ## 2. Mod-3 Capacity-Lock Parity & Per-`m` 2-Adic Excess Lemmas (Objective 5) -/

/-- When `3^{e_3}` is locked (`3 ∤ x` and `3 ∤ (x + 1)`), every odd `x` satisfies `x ≡ 1 (mod 6)`. -/
theorem mod3_locked_component_mod6 {x : Nat}
    (hodd : x % 2 = 1) (hno3 : x % 3 ≠ 0) (hno3_p1 : (x + 1) % 3 ≠ 0) :
    x % 6 = 1 := by
  have hx3 : x % 3 = 1 := by
    have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · exact h1
    · exfalso
      rw [Nat.add_mod, h2] at hno3_p1
      exact hno3_p1 rfl
  omega

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def prodPlusOne : List Nat → Nat
  | [] => 1
  | x :: xs => (x + 1) * prodPlusOne xs

theorem prodList_mod3_of_mod6_one :
    ∀ (xs : List Nat), (∀ x ∈ xs, x % 6 = 1) → prodList xs % 3 = 1
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [prodList]
    have hx : x % 6 = 1 := hall x (List.mem_cons_self x xs)
    have hx3 : x % 3 = 1 := by omega
    have hxs : prodList xs % 3 = 1 :=
      prodList_mod3_of_mod6_one xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    rw [Nat.mul_mod, hx3, hxs]

theorem prodPlusOne_mod3_of_mod6_one :
    ∀ (xs : List Nat), (∀ x ∈ xs, x % 6 = 1) →
      prodPlusOne xs % 3 = (if xs.length % 2 = 0 then 1 else 2)
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [prodPlusOne, List.length_cons]
    have hx : x % 6 = 1 := hall x (List.mem_cons_self x xs)
    have hx1_3 : (x + 1) % 3 = 2 := by
      rw [Nat.add_mod]
      omega
    have hxs := prodPlusOne_mod3_of_mod6_one xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    rw [Nat.mul_mod, hx1_3]
    by_cases hpar : xs.length % 2 = 0
    · rw [if_pos hpar] at hxs
      have h1 : (xs.length + 1) % 2 ≠ 0 := by omega
      rw [if_neg h1, hxs]
    · rw [if_neg hpar] at hxs
      have h0 : (xs.length + 1) % 2 = 0 := by omega
      rw [if_pos h0, hxs]

/-- **Mod-3 Capacity-Lock Parity Invariant**:
    If `P_rem * prodList xs = Q_rem * prodPlusOne xs` and every `x ∈ xs` has `x % 6 = 1`,
    then `P_rem % 3 = Q_rem % 3` when `|xs|` is even, and `P_rem % 3 = (2 * Q_rem) % 3` when `|xs|` is odd! -/
theorem mod3_locked_parity_invariant {P_rem Q_rem : Nat} {xs : List Nat}
    (hall : ∀ x ∈ xs, x % 6 = 1)
    (hbal : P_rem * prodList xs = Q_rem * prodPlusOne xs) :
    P_rem % 3 = (Q_rem * (if xs.length % 2 = 0 then 1 else 2)) % 3 := by
  have hp1 := prodList_mod3_of_mod6_one xs hall
  have hp2 := prodPlusOne_mod3_of_mod6_one xs hall
  have hmod : (P_rem * prodList xs) % 3 = (Q_rem * prodPlusOne xs) % 3 := by rw [hbal]
  rw [Nat.mul_mod, hp1, Nat.mul_one, Nat.mod_mod,
      Nat.mul_mod Q_rem, hp2] at hmod
  by_cases hpar : xs.length % 2 = 0
  · rw [if_pos hpar] at hmod ⊢; omega
  · rw [if_neg hpar] at hmod ⊢; omega

/-- **Per-`m` 2-Adic Excess Identity**:
    For any list `vs` of positive 2-adic valuations (`∀ v ∈ vs, 1 ≤ v`),
    `∑ (v - 1) + vs.length = ∑ v`. -/
theorem per_m_excess_sum :
    ∀ (vs : List Nat), (∀ v ∈ vs, 1 ≤ v) →
      listSum (vs.map (fun v => v - 1)) + vs.length = listSum vs
  | [], _ => rfl
  | v :: vs, hpos => by
    simp only [List.map_cons, listSum_cons, List.length_cons]
    have hv : 1 ≤ v := hpos v (List.mem_cons_self v vs)
    have ih := per_m_excess_sum vs (fun y hy => hpos y (List.mem_cons_of_mem v hy))
    omega

/-- When `m = K` (`listSum vs = vs.length` and `∀ v ∈ vs, 1 ≤ v`), EVERY component has `v_2(x + 1) = 1`. -/
theorem per_m_zero_excess_forces_one :
    ∀ (vs : List Nat), (∀ v ∈ vs, 1 ≤ v) → listSum vs = vs.length → ∀ v ∈ vs, v = 1
  | [], _, _, _, hmem => by cases hmem
  | v :: vs, hpos, hsum, y, hmem => by
    simp only [listSum_cons, List.length_cons] at hsum
    have hv : 1 ≤ v := hpos v (List.mem_cons_self v vs)
    have hall_tail : ∀ z ∈ vs, 1 ≤ z := fun z hz => hpos z (List.mem_cons_of_mem v hz)
    have hex := per_m_excess_sum vs hall_tail
    have hv1 : v = 1 := by omega
    have hsum_tail : listSum vs = vs.length := by omega
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hv1
    · exact per_m_zero_excess_forces_one vs hall_tail hsum_tail y htail

/-- Combined `m = K` + `three_locked` congruence: `(x + 1) % 4 = 2` and `x % 6 = 1` => `x % 12 = 1`. -/
theorem zero_excess_forces_1_mod_12 {x : Nat}
    (hv2_one : (x + 1) % 4 = 2) (hmod6 : x % 6 = 1) :
    x % 12 = 1 := by
  rw [Nat.add_mod] at hv2_one
  omega

/-- Mod-3 exclusion of `(3^1, 5^1, 11^1)` underlying Objective 2's 5-case prefix theorem:
    `9 ∣ (3 + 1) * (5 + 1) * (11 + 1)`, so `v_3((3+1)(5+1)(11+1)) ≥ 2 > 1`. -/
theorem mod3_exclude_3_5_11 : 9 ∣ (3 + 1) * (5 + 1) * (11 + 1) := by decide

/-! ## 3. Theorem A_15 Congruence (`gcd(n, 15) = 1 => 4 ∣ v_2(n)`, Objective 1) -/

theorem pow_two_mod_five_period :
    ∀ q : Nat, (2 ^ (4 * q + 2)) % 5 = 4
  | 0 => by decide
  | q + 1 => by
    have heq : 4 * (q + 1) + 2 = (4 * q + 2) + 4 := by omega
    rw [heq, Nat.pow_add, Nat.mul_mod, pow_two_mod_five_period q]

/-- If `(2^a + 1) * P = 2^(a + 1) * m` with `3 ∤ m` and `5 ∤ m`, then `a % 4 = 0`. -/
theorem coprime15_forces_four_dvd_a {a P m : Nat}
    (hno3 : m % 3 ≠ 0) (hno5 : m % 5 ≠ 0)
    (heq : (2 ^ a + 1) * P = 2 ^ (a + 1) * m) :
    a % 4 = 0 := by
  have heven : a % 2 = 0 := no_three_forces_even_a hno3 heq
  have hcases : a % 4 = 0 ∨ a % 4 = 2 := by omega
  rcases hcases with h0 | h2
  · exact h0
  · exfalso
    have hdecomp : a = 4 * (a / 4) + 2 := by omega
    have hpow5 : (2 ^ a) % 5 = 4 := by
      rw [hdecomp]
      exact pow_two_mod_five_period (a / 4)
    have lhs5 : ((2 ^ a + 1) * P) % 5 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod, hpow5]
      simp
    rw [heq, Nat.mul_mod] at lhs5
    have hpow5_next : (2 ^ (a + 1)) % 5 = 3 := by
      rw [Nat.pow_succ, Nat.mul_mod, hpow5]
    rw [hpow5_next] at lhs5
    omega

/-! ## 4. Unitary Quasiperfect, Almost-Perfect & Odd `2^s`-Multiperfect Theorems (Objective 6) -/

/-- Factor every `n ≥ 1` into `2^a * m` with `m` odd (`m % 2 = 1`), bounded recursion on `n`. -/
theorem split_pow_two_odd :
    ∀ n : Nat, 1 ≤ n → ∃ a m : Nat, 1 ≤ m ∧ m % 2 = 1 ∧ n = 2 ^ a * m
  | 0, h => by omega
  | n + 1, _ => by
    by_cases hev : (n + 1) % 2 = 0
    · let half := (n + 1) / 2
      have hpos : 1 ≤ half := by omega
      have hlt : half < n + 1 := by omega
      rcases split_pow_two_odd half hpos with ⟨a, m, hm1, hmod, hhalf⟩
      refine ⟨a + 1, m, hm1, hmod, ?_⟩
      have hmul : n + 1 = 2 * half := by omega
      rw [hmul, hhalf, Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · refine ⟨0, n + 1, by omega, by omega, ?_⟩
      simp

/-- **Key Parity Characterization of `sigmaStar n`**:
    Whenever the odd part `m > 1`, `sigmaStar (2^a * m)` is even (`% 2 = 0`). -/
theorem even_sigmaStar_of_odd_part_gt_one {a m : Nat}
    (hm_gt1 : 1 < m) (hm_odd : m % 2 = 1) :
    sigmaStar (2 ^ a * m) % 2 = 0 := by
  have hev_m : sigmaStar m % 2 = 0 := even_sigmaStar_of_odd_gt_one hm_gt1 hm_odd
  cases a with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact hev_m
  | succ a' =>
    have hp2 : IsPrime 2 := isPrime_of_checkPrimeBool (by decide)
    have hcop : Nat.gcd (2 ^ (a' + 1)) m = 1 := by
      have hg2 : Nat.gcd 2 m = 1 := by
        have hd2 : Nat.gcd 2 m ∣ 2 := Nat.gcd_dvd_left 2 m
        have hdm : Nat.gcd 2 m ∣ m := Nat.gcd_dvd_right 2 m
        have hodd_g : Nat.gcd 2 m % 2 = 1 := odd_of_dvd_odd hdm hm_odd
        have hle2 : Nat.gcd 2 m ≤ 2 := Nat.le_of_dvd (by omega) hd2
        omega
      clear hev_m hm_gt1 hm_odd hp2
      induction a' with
      | zero => simpa using hg2
      | succ k ih =>
        rw [Nat.pow_succ]
        exact coprime_mul_left ih hg2
    have hpos1 : 0 < 2 ^ (a' + 1) := prime_pow_pos hp2 (a' + 1)
    have hpos2 : 0 < m := by omega
    rw [sigmaStar_mul_coprime hpos1 hpos2 hcop, Nat.mul_mod, hev_m, Nat.mul_zero]

/-- **Unitary Quasiperfect Impossibility Theorem (`PROVED`)**:
    NO positive integer `n ≥ 1` satisfies `sigmaStar n = 2 * n + 1`. -/
theorem no_unitary_quasiperfect (n : Nat) (hn : 1 ≤ n) :
    sigmaStar n ≠ 2 * n + 1 := by
  intro heq
  rcases split_pow_two_odd n hn with ⟨a, m, hm1, hm_odd, rfl⟩
  by_cases hm_gt1 : 1 < m
  · have hev := even_sigmaStar_of_odd_part_gt_one (a := a) hm_gt1 hm_odd
    omega
  · have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    rw [Nat.mul_one] at heq
    cases a with
    | zero =>
      simp [sigmaStar_one] at heq
    | succ a' =>
      have hp2 : IsPrime 2 := isPrime_of_checkPrimeBool (by decide)
      rw [sigmaStar_prime_pow hp2 (by omega)] at heq
      have hpos : 0 < 2 ^ (a' + 1) := prime_pow_pos hp2 (a' + 1)
      omega

/-- **Unitary Almost-Perfect Uniqueness Theorem (`PROVED`)**:
    Among all integers `n ≥ 2`, `n = 2` is the UNIQUE solution to `sigmaStar n = 2 * n - 1`. -/
theorem unique_unitary_almost_perfect (n : Nat) (hn : 2 ≤ n) :
    sigmaStar n = 2 * n - 1 ↔ n = 2 := by
  constructor
  · intro heq
    rcases split_pow_two_odd n (by omega) with ⟨a, m, hm1, hm_odd, hdecomp⟩
    by_cases hm_gt1 : 1 < m
    · have hev := even_sigmaStar_of_odd_part_gt_one (a := a) hm_gt1 hm_odd
      rw [← hdecomp] at hev
      omega
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      rw [Nat.mul_one] at hdecomp
      cases a with
      | zero => omega
      | succ a' =>
        have hp2 : IsPrime 2 := isPrime_of_checkPrimeBool (by decide)
        rw [hdecomp, sigmaStar_prime_pow hp2 (by omega)] at heq
        have hp_pos : 1 ≤ 2 ^ (a' + 1) := prime_pow_pos hp2 (a' + 1)
        have hpow2 : 2 ^ (a' + 1) = 2 := by omega
        omega
  · rintro rfl
    decide

def oddRatioNum : Nat → Nat
  | 0 => 1
  | s + 1 => oddRatioNum s * (2 * s + 4)

def oddRatioDen : Nat → Nat
  | 0 => 1
  | s + 1 => oddRatioDen s * (2 * s + 3)

theorem oddRatioDen_pos : ∀ s : Nat, 0 < oddRatioDen s
  | 0 => by decide
  | s + 1 => Nat.mul_pos (oddRatioDen_pos s) (by omega)

/-- **Odd Unitary `2^s`-Multiperfect Ratio Inequality (`PROVED`)**:
    For EVERY `s ≥ 1`, `∏_{i=1}^s (2i + 2) < 2^s * ∏_{i=1}^s (2i + 1)`, proving why no odd `m > 1`
    with `ω(m) ≤ s` can satisfy `σ*(m) = 2^s * m`! -/
theorem odd_2s_multiperfect_ratio_lt :
    ∀ s : Nat, 1 ≤ s → oddRatioNum s < (2 ^ s) * oddRatioDen s
  | 0, h => by omega
  | 1, _ => by decide
  | s + 2, _ => by
    let m := s + 1
    have ih : oddRatioNum m < (2 ^ m) * oddRatioDen m :=
      odd_2s_multiperfect_ratio_lt m (by omega)
    change oddRatioNum m * (2 * m + 4) < (2 ^ m * 2) * (oddRatioDen m * (2 * m + 3))
    have hstep1 : oddRatioNum m * (2 * m + 4) <
        ((2 ^ m) * oddRatioDen m) * (2 * m + 4) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hfactor : 2 * m + 4 < 2 * (2 * m + 3) := by omega
    have hpos : 0 < (2 ^ m) * oddRatioDen m :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (oddRatioDen_pos m)
    have hstep2 : ((2 ^ m) * oddRatioDen m) * (2 * m + 4) <
        ((2 ^ m) * oddRatioDen m) * (2 * (2 * m + 3)) :=
      Nat.mul_lt_mul_of_pos_left hfactor hpos
    have hrw : ((2 ^ m) * oddRatioDen m) * (2 * (2 * m + 3)) =
        (2 ^ m * 2) * (oddRatioDen m * (2 * m + 3)) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hrw] at hstep2
    exact Nat.lt_trans hstep1 hstep2

end Omega1052
