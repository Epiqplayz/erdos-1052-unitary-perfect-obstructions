/-
  PROJECT OMEGA-1052 — Formal Verification in Lean 4 (v4.15.0)
  Module: Omega1052.ParityAndExcess
  Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

  Zero `sorry`, zero `admit`, zero custom axioms.
  Proves unconditionally for ALL `n : Nat`:
    1. `even_sigmaStar_of_odd_gt_one`: for every odd `m > 1`, `sigmaStar m % 2 = 0`
       via fixed-point-free unitary involution `d |-> m / d`.
    2. `no_odd_unitary_perfect`: NO odd natural number is unitary perfect (`∀ n, n % 2 = 1 → ¬ IsUnitaryPerfect n`).
    3. 2-adic valuation & `(Z/8Z)^x` parity identities:
       - `odd_sq_mod_eight`: `p % 2 = 1 → (p * p) % 8 = 1`
       - `odd_even_pow_add_one_mod_eight`: `p % 2 = 1 → (p ^ (2 * k) + 1) % 8 = 2`
       - `mod_four_one_pow_add_one_mod_four`: `p % 4 = 1 → (p ^ e + 1) % 4 = 2`
    4. `no_three_forces_even_a`: if `m % 3 ≠ 0` and `(2 ^ a + 1) * P = 2 ^ (a + 1) * m`, then `a % 2 = 0`.
-/

import Omega1052.Basic

namespace Omega1052

/-! ## 1. Fixed-Point-Free Unitary Involution & Evenness of `\sigma^*(m)` for Odd `m > 1` -/

theorem odd_of_dvd_odd {d m : Nat} (hd : d ∣ m) (hm : m % 2 = 1) : d % 2 = 1 := by
  rcases hd with ⟨q, rfl⟩
  rw [Nat.mul_mod] at hm
  have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd2 with h0 | h1
  · rw [h0, Nat.zero_mul] at hm; simp at hm
  · exact h1

theorem unitaryDivisor_symm {d m : Nat} (hm : 0 < m) (hu : IsUnitaryDivisor d m) :
    IsUnitaryDivisor (m / d) m := by
  rcases hu with ⟨hd_pos, ⟨q, hq⟩, hcop⟩
  have hq_eq : m / d = q := by rw [hq, Nat.mul_div_right q hd_pos]
  rw [hq_eq] at hcop ⊢
  have hq_pos : 0 < q := by
    cases q with
    | zero => rw [Nat.mul_zero] at hq; omega
    | succ _ => omega
  have hd_eq : m / q = d := by
    rw [hq, Nat.mul_comm d q, Nat.mul_div_right d hq_pos]
  refine ⟨hq_pos, ⟨d, by rw [hq, Nat.mul_comm]⟩, ?_⟩
  rw [hd_eq, Nat.gcd_comm]
  exact hcop

theorem div_div_self_of_dvd {d m : Nat} (hm : 0 < m) (hd_pos : 0 < d) (hd : d ∣ m) :
    m / (m / d) = d := by
  rcases hd with ⟨q, hq⟩
  have hq_eq : m / d = q := by rw [hq, Nat.mul_div_right q hd_pos]
  have hq_pos : 0 < q := by
    cases q with
    | zero => rw [Nat.mul_zero] at hq; omega
    | succ q' => omega
  rw [hq_eq, hq, Nat.mul_comm d q, Nat.mul_div_right d hq_pos]

theorem unitaryDivisor_ne_complement_of_gt_one {d m : Nat}
    (hm1 : 1 < m) (hu : IsUnitaryDivisor d m) : d ≠ m / d := by
  intro heq
  rcases hu with ⟨hd_pos, ⟨q, hq⟩, hcop⟩
  have hq_eq : m / d = q := by rw [hq, Nat.mul_div_right q hd_pos]
  rw [hq_eq] at heq hcop
  subst heq
  rw [Nat.gcd_self] at hcop
  subst hcop
  omega

theorem listSum_partition (p : Nat → Bool) :
    ∀ l : List Nat, listSum l = listSum (l.filter p) + listSum (l.filter (fun x => !p x))
  | [] => rfl
  | x :: xs => by
    simp only [List.filter, listSum_cons]
    cases p x with
    | true =>
      simp only [Bool.not_true, listSum_cons]
      rw [listSum_partition p xs]; omega
    | false =>
      simp only [Bool.not_false, listSum_cons]
      rw [listSum_partition p xs]; omega

theorem listSum_add_map_mod_two {f : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, (x + f x) % 2 = 0) → (listSum l + listSum (l.map f)) % 2 = 0
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [List.map, listSum_cons]
    have hx := hall x (List.mem_cons_self x xs)
    have hxs := listSum_add_map_mod_two (fun y hy => hall y (List.mem_cons_of_mem x hy))
    omega

/-- For every odd natural number `m > 1`, `\sigma^*(m)` is even. -/
theorem even_sigmaStar_of_odd_gt_one {m : Nat} (hm1 : 1 < m) (hodd : m % 2 = 1) :
    sigmaStar m % 2 = 0 := by
  have hm_pos : 0 < m := by omega
  let U := unitaryDivisorList m
  let p : Nat → Bool := fun d => decide (d < m / d)
  let L_low := U.filter p
  let L_high := U.filter (fun d => !p d)
  have hpart : sigmaStar m = listSum L_low + listSum L_high := listSum_partition p U
  -- Show `L_high` has the exact same elements as `L_low.map (fun d => m / d)` and both are `NoDup`:
  let M_high := L_low.map (fun d => m / d)
  have hnd_low : NoDup L_low := noDup_filter p (unitaryDivisorList_noDup m)
  have hnd_high : NoDup L_high := noDup_filter _ (unitaryDivisorList_noDup m)
  have hnd_M : NoDup M_high := by
    -- Prove injectivity on elements of `L_low` directly by induction:
    have hinj_on : ∀ {l : List Nat}, NoDup l → (∀ x ∈ l, IsUnitaryDivisor x m) → NoDup (l.map (fun d => m / d)) := by
      intro l hndl hmeml
      induction l with
      | nil => trivial
      | cons x xs ih =>
        rcases hndl with ⟨hx_not, hnd_xs⟩
        have hux := hmeml x (List.mem_cons_self x xs)
        have hxs_u : ∀ y ∈ xs, IsUnitaryDivisor y m := fun y hy => hmeml y (List.mem_cons_of_mem x hy)
        simp only [List.map, NoDup, List.mem_map]
        refine ⟨?_, ih hnd_xs hxs_u⟩
        rintro ⟨y, hy, heq⟩
        have huy := hxs_u y hy
        have hx_rec := div_div_self_of_dvd hm_pos hux.1 hux.2.1
        have hy_rec := div_div_self_of_dvd hm_pos huy.1 huy.2.1
        have hxy : y = x := by rw [← hy_rec, heq, hx_rec]
        subst hxy
        exact hx_not hy
    apply hinj_on hnd_low
    intro x hx
    exact (mem_unitaryDivisorList_iff hm_pos).mp (List.mem_filter.mp hx).1
  have hiff : ∀ z, z ∈ L_high ↔ z ∈ M_high := by
    intro z
    simp only [L_high, M_high, L_low, p, List.mem_filter, List.mem_map, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hzU, hnot_lt⟩
      have huz : IsUnitaryDivisor z m := (mem_unitaryDivisorList_iff hm_pos).mp hzU
      have hne : z ≠ m / z := unitaryDivisor_ne_complement_of_gt_one hm1 huz
      have hgt : m / z < z := by omega
      have hu_comp : IsUnitaryDivisor (m / z) m := unitaryDivisor_symm hm_pos huz
      have hrec : m / (m / z) = z := div_div_self_of_dvd hm_pos huz.1 huz.2.1
      refine ⟨m / z, ⟨(mem_unitaryDivisorList_iff hm_pos).mpr hu_comp, ?_⟩, hrec⟩
      rw [hrec]; exact hgt
    · rintro ⟨d, ⟨hdU, hd_lt⟩, rfl⟩
      have hud : IsUnitaryDivisor d m := (mem_unitaryDivisorList_iff hm_pos).mp hdU
      have hu_comp : IsUnitaryDivisor (m / d) m := unitaryDivisor_symm hm_pos hud
      have hrec : m / (m / d) = d := div_div_self_of_dvd hm_pos hud.1 hud.2.1
      refine ⟨(mem_unitaryDivisorList_iff hm_pos).mpr hu_comp, ?_⟩
      rw [hrec]; omega
  have hsum_eq : listSum L_high = listSum M_high :=
    listSum_eq_of_noDup_iff L_high M_high hnd_high hnd_M hiff
  rw [hpart, hsum_eq]
  apply listSum_add_map_mod_two
  intro d hd
  have hud : IsUnitaryDivisor d m := (mem_unitaryDivisorList_iff hm_pos).mp (List.mem_filter.mp hd).1
  have hu_comp : IsUnitaryDivisor (m / d) m := unitaryDivisor_symm hm_pos hud
  have hd_odd : d % 2 = 1 := odd_of_dvd_odd hud.2.1 hodd
  have hq_odd : (m / d) % 2 = 1 := odd_of_dvd_odd hu_comp.2.1 hodd
  omega

/-- **Theorem (No Odd Unitary Perfect Numbers)**:
    No odd natural number `n` satisfies `\sigma^*(n) = 2 * n`. -/
theorem no_odd_unitary_perfect (n : Nat) (hodd : n % 2 = 1) : ¬ IsUnitaryPerfect n := by
  rintro ⟨hn_pos, hperf⟩
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : sigmaStar 1 = 1 := sigmaStar_one
    omega
  · have hgt1 : 1 < n := by omega
    -- Check if `n` has a proper unitary divisor `1 < d < n`:
    let proper := (unitaryDivisorList n).filter (fun d => decide (1 < d ∧ d < n))
    cases hprop : proper with
    | nil =>
      -- Every unitary divisor of `n` is `1` or `n`, so `sigmaStar n = 1 + n < 2 * n`!
      have hiff : ∀ d, d ∈ unitaryDivisorList n ↔ d ∈ ([1, n] : List Nat) := by
        intro d
        constructor
        · intro hdU
          have hud : IsUnitaryDivisor d n := (mem_unitaryDivisorList_iff hn_pos).mp hdU
          have hle : d ≤ n := Nat.le_of_dvd hn_pos hud.2.1
          have hd_pos : 0 < d := hud.1
          by_cases hd1 : d = 1
          · simp [hd1]
          · by_cases hdn : d = n
            · simp [hdn]
            · exfalso
              have hmem : d ∈ proper := by
                simp only [proper, List.mem_filter, decide_eq_true_eq]
                exact ⟨hdU, by omega, by omega⟩
              rw [hprop] at hmem
              contradiction
        · intro hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rw [mem_unitaryDivisorList_iff hn_pos]
          rcases hd with h1 | hdn
          · rw [h1]
            exact ⟨by omega, Nat.one_dvd n, by simp⟩
          · rw [hdn]
            exact ⟨hn_pos, Nat.dvd_refl n, by rw [Nat.div_self hn_pos]; exact Nat.gcd_one_right n⟩
      have hnd2 : NoDup [1, n] := by
        simp only [NoDup, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨by omega, ⟨False.elim, trivial⟩⟩
      have hsum : sigmaStar n = 1 + n := by
        unfold sigmaStar
        rw [listSum_eq_of_noDup_iff _ [1, n] (unitaryDivisorList_noDup n) hnd2 hiff]
        simp
      omega
    | cons a rest =>
      have ha_mem : a ∈ proper := by rw [hprop]; exact List.mem_cons_self a rest
      simp only [proper, List.mem_filter, decide_eq_true_eq] at ha_mem
      rcases ha_mem with ⟨haU, ha_gt1, ha_lt_n⟩
      have hua : IsUnitaryDivisor a n := (mem_unitaryDivisorList_iff hn_pos).mp haU
      let b := n / a
      have hub : IsUnitaryDivisor b n := unitaryDivisor_symm hn_pos hua
      have hab_eq : a * b = n := Nat.mul_div_cancel' hua.2.1
      have hb_pos : 0 < b := hub.1
      have hb_ne1 : b ≠ 1 := by
        intro hb1
        rw [hb1, Nat.mul_one] at hab_eq
        omega
      have hb_gt1 : 1 < b := by omega
      have ha_odd : a % 2 = 1 := odd_of_dvd_odd hua.2.1 hodd
      have hb_odd : b % 2 = 1 := odd_of_dvd_odd hub.2.1 hodd
      have hcop_ab : Nat.gcd a b = 1 := hua.2.2
      have hmul_sig : sigmaStar n = sigmaStar a * sigmaStar b := by
        rw [← hab_eq]
        exact sigmaStar_mul_coprime (by omega) (by omega) hcop_ab
      have heven_a : sigmaStar a % 2 = 0 := even_sigmaStar_of_odd_gt_one ha_gt1 ha_odd
      have heven_b : sigmaStar b % 2 = 0 := even_sigmaStar_of_odd_gt_one hb_gt1 hb_odd
      -- Since `sigmaStar a` and `sigmaStar b` are both even, `4 ∣ sigmaStar n`, while `(2 * n) % 4 = 2`!
      have hdiv4 : (sigmaStar a * sigmaStar b) % 4 = 0 := by
        have ha4 : sigmaStar a % 4 = 0 ∨ sigmaStar a % 4 = 2 := by omega
        have hb4 : sigmaStar b % 4 = 0 ∨ sigmaStar b % 4 = 2 := by omega
        rw [Nat.mul_mod]
        rcases ha4 with h1 | h1 <;> rcases hb4 with h2 | h2 <;> rw [h1, h2]
      rw [← hmul_sig, hperf] at hdiv4
      omega

/-! ## 2. `(Z/8Z)^x` Squares, 2-Adic Excess Identities, and Mod-3 Parity -/

/-- Every odd integer squares to `1 (mod 8)`. -/
theorem odd_sq_mod_eight (p : Nat) (hp : p % 2 = 1) : (p * p) % 8 = 1 := by
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hm : (p * p) % 8 = ((p % 8) * (p % 8)) % 8 := Nat.mul_mod p p 8
  rcases hr with h | h | h | h <;> rw [hm, h] <;> rfl

theorem pow_even_mod_eight_eq_one (p : Nat) (hp : p % 2 = 1) : ∀ k : Nat, (p ^ (2 * k)) % 8 = 1
  | 0 => rfl
  | k + 1 => by
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_mod, pow_even_mod_eight_eq_one p hp k]
    have hp2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
    rw [hp2, odd_sq_mod_eight p hp]

/-- For every odd `p` and even exponent `2 * k`, `(p^(2*k) + 1) % 8 = 2`, hence `v_2(p^(2*k) + 1) = 1`. -/
theorem odd_even_pow_add_one_mod_eight (p k : Nat) (hp : p % 2 = 1) :
    (p ^ (2 * k) + 1) % 8 = 2 := by
  have h1 := pow_even_mod_eight_eq_one p hp k
  omega

theorem mod_four_one_pow_mod_four (p : Nat) (hp : p % 4 = 1) : ∀ e : Nat, (p ^ e) % 4 = 1
  | 0 => rfl
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, mod_four_one_pow_mod_four p hp e, hp]

/-- For every `p ≡ 1 (mod 4)` and all `e`, `(p^e + 1) % 4 = 2`, so `v_2(p^e + 1) = 1`. -/
theorem mod_four_one_pow_add_one_mod_four (p e : Nat) (hp : p % 4 = 1) :
    (p ^ e + 1) % 4 = 2 := by
  have h1 := mod_four_one_pow_mod_four p hp e
  omega

theorem pow_two_odd_mod_three : ∀ k : Nat, (2 ^ (2 * k + 1)) % 3 = 2
  | 0 => rfl
  | k + 1 => by
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_mod, pow_two_odd_mod_three k]

theorem pow_two_mod_three_ne_zero : ∀ e : Nat, (2 ^ e) % 3 ≠ 0
  | 0 => by decide
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod]
    have ih := pow_two_mod_three_ne_zero e
    omega

/-- **Frei's Mod-3 Parity Lemma**: If `3` does not divide `m` and `(2 ^ a + 1) * P = 2 ^ (a + 1) * m`,
    then `a` must be even (`a % 2 = 0`). -/
theorem no_three_forces_even_a {a P m : Nat}
    (hm3 : m % 3 ≠ 0)
    (heq : (2 ^ a + 1) * P = 2 ^ (a + 1) * m) :
    a % 2 = 0 := by
  by_cases ha : a % 2 = 0
  · exact ha
  · exfalso
    have ha_odd : a = 2 * (a / 2) + 1 := by omega
    have h2a_mod3 : (2 ^ a) % 3 = 2 := by
      rw [ha_odd]; exact pow_two_odd_mod_three (a / 2)
    have hlhs_mod3 : ((2 ^ a + 1) * P) % 3 = 0 := by
      rw [Nat.mul_mod]
      have h0 : (2 ^ a + 1) % 3 = 0 := by omega
      rw [h0, Nat.zero_mul]
    rw [heq, Nat.mul_mod] at hlhs_mod3
    have hpow_ne0 : (2 ^ (a + 1)) % 3 ≠ 0 := pow_two_mod_three_ne_zero (a + 1)
    have hp_cases : (2 ^ (a + 1)) % 3 = 1 ∨ (2 ^ (a + 1)) % 3 = 2 := by omega
    have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hp_cases with h1 | h1 <;> rcases hm_cases with h2 | h2 <;>
      rw [h1, h2] at hlhs_mod3 <;> contradiction

end Omega1052
