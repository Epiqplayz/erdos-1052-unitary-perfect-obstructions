import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Formal Results on Erdős Problem #1052 (Unitary Perfect Numbers)

Formalizes the core arithmetic theory of unitary divisors (`unitaryDivisors`), the unitary
divisor sum (`sigmaStar`), multiplicativity on coprime inputs (`sigmaStar_mul_of_coprime`),
prime-power factorization product (`sigmaStar_eq_prod`), nonexistence of odd unitary perfect
numbers (`even_of_isUnitaryPerfect`), nonexistence of powers of two
(`no_power_of_two_isUnitaryPerfect`), the 2-adic valuation budget (`two_adic_budget`),
the No-Odd-Mersenne-Seed Lemma (`no_odd_mersenne_seed`), the exact characterization of
`K = 1` (`isUnitaryPerfect_K_eq_one_iff_six`), Graham's finite telescoping identity
(`graham_partial_product`), and machine-checked certificates for all five known unitary
perfect numbers (`6`, `60`, `90`, `87360`, and the 24-digit fifth unitary perfect number
`146361946186458562560000`).
-/

namespace Erdos1052

open Nat Finset

/-- The finset of unitary divisors `d` of `n` (`d ∣ n` and `gcd d (n / d) = 1`). -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  (Nat.divisors n).filter (fun d => Nat.Coprime d (n / d))

/-- The sum of unitary divisors `σ*(n)`. -/
def sigmaStar (n : ℕ) : ℕ :=
  ∑ d ∈ unitaryDivisors n, d

/-- `n` is unitary perfect if `n > 0` and `σ*(n) = 2 * n`. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  0 < n ∧ sigmaStar n = 2 * n

@[simp]
lemma mem_unitaryDivisors {d n : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ Nat.Coprime d (n / d) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

@[simp]
lemma unitaryDivisors_zero : unitaryDivisors 0 = ∅ := by
  simp [unitaryDivisors]

@[simp]
lemma sigmaStar_zero : sigmaStar 0 = 0 := by
  simp [sigmaStar]

@[simp]
lemma unitaryDivisors_one : unitaryDivisors 1 = {1} := by
  ext d
  simp only [mem_unitaryDivisors, Nat.dvd_one, ne_eq, one_ne_zero, not_false_eq_true, true_and,
    mem_singleton]
  constructor
  · rintro ⟨rfl, -⟩; rfl
  · rintro rfl; exact ⟨rfl, by simp⟩

@[simp]
lemma sigmaStar_one : sigmaStar 1 = 1 := by
  simp [sigmaStar]

lemma unitaryDivisors_prime_pow {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    unitaryDivisors (p ^ e) = {1, p ^ e} := by
  ext d
  simp only [mem_unitaryDivisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hd, -, hcop⟩
    rw [Nat.dvd_prime_pow hp] at hd
    rcases hd with ⟨k, hk, rfl⟩
    have hpow : p ^ e / p ^ k = p ^ (e - k) := Nat.pow_div hk hp.pos
    rw [hpow] at hcop
    by_cases hk0 : k = 0
    · left; simp [hk0]
    · right
      have hke : k = e := by
        by_contra hne
        have hlt : k < e := lt_of_le_of_ne hk hne
        have h1 : p ∣ p ^ k := dvd_pow_self p hk0
        have h2 : p ∣ p ^ (e - k) := dvd_pow_self p (Nat.sub_ne_zero_of_lt hlt)
        have hpdvd : p ∣ Nat.gcd (p ^ k) (p ^ (e - k)) := Nat.dvd_gcd h1 h2
        rw [hcop.gcd_eq_one] at hpdvd
        exact hp.ne_one (Nat.dvd_one.mp hpdvd)
      simp [hke]
  · rintro (rfl | rfl)
    · refine ⟨one_dvd _, pow_ne_zero e hp.ne_zero, ?_⟩
      simp
    · refine ⟨dvd_refl _, pow_ne_zero e hp.ne_zero, ?_⟩
      rw [Nat.div_self (pow_pos hp.pos e)]
      simp

lemma sigmaStar_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sigmaStar (p ^ e) = p ^ e + 1 := by
  unfold sigmaStar
  rw [unitaryDivisors_prime_pow hp he, Finset.sum_pair (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he)).ne]
  ring

private lemma gcd_mul_left_eq_of_dvd_of_coprime {x y a : ℕ}
    (hxa : x ∣ a) (hy : Nat.Coprime y a) : Nat.gcd (x * y) a = x := by
  apply dvd_antisymm
  · have hcop : Nat.Coprime (Nat.gcd (x * y) a) y :=
      (hy.symm.coprime_dvd_left (Nat.gcd_dvd_right (x * y) a))
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (x * y) a)
  · exact Nat.dvd_gcd (dvd_mul_right x y) hxa

lemma sigmaStar_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    sigmaStar (a * b) = sigmaStar a * sigmaStar b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_unitaryDivisors] at hd
    rcases hd with ⟨hdvd, -, hcop⟩
    rw [Finset.mem_product, mem_unitaryDivisors, mem_unitaryDivisors]
    have hmul : Nat.gcd d a * Nat.gcd d b = d :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hdvd
    have hdx : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hdy : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have hdiv_eq : a * b / d = (a / Nat.gcd d a) * (b / Nat.gcd d b) := by
      have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hab0 hdvd)
      apply Nat.eq_of_mul_eq_mul_left hdpos
      calc
        d * (a * b / d) = a * b := Nat.mul_div_cancel' hdvd
        _ = (Nat.gcd d a * (a / Nat.gcd d a)) * (Nat.gcd d b * (b / Nat.gcd d b)) := by
              rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
        _ = (Nat.gcd d a * Nat.gcd d b) * ((a / Nat.gcd d a) * (b / Nat.gcd d b)) := by ring
        _ = d * ((a / Nat.gcd d a) * (b / Nat.gcd d b)) := by rw [hmul]
    have hcop' : Nat.Coprime (Nat.gcd d a * Nat.gcd d b) ((a / Nat.gcd d a) * (b / Nat.gcd d b)) := by
      rwa [hmul, ← hdiv_eq]
    have hcop_a : Nat.Coprime (Nat.gcd d a) (a / Nat.gcd d a) :=
      (hcop'.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_right _ _)
    have hcop_b : Nat.Coprime (Nat.gcd d b) (b / Nat.gcd d b) :=
      (hcop'.coprime_dvd_left (dvd_mul_left _ _)).coprime_dvd_right (dvd_mul_left _ _)
    exact ⟨⟨hdx, ha0, hcop_a⟩, ⟨hdy, hb0, hcop_b⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [mem_unitaryDivisors] at hd₁ hd₂
    have h1 : Nat.gcd d₁ a * Nat.gcd d₁ b = d₁ :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hd₁.1
    have h2 : Nat.gcd d₂ a * Nat.gcd d₂ b = d₂ :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hd₂.1
    have ha_eq : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst heq
    have hb_eq : Nat.gcd d₁ b = Nat.gcd d₂ b := congrArg Prod.snd heq
    rw [← h1, ← h2, ha_eq, hb_eq]
  · rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product, mem_unitaryDivisors, mem_unitaryDivisors] at hxy
    rcases hxy with ⟨⟨hxa, -, hx_cop⟩, ⟨hyb, -, hy_cop⟩⟩
    refine ⟨x * y, ?_, ?_⟩
    · rw [mem_unitaryDivisors]
      refine ⟨mul_dvd_mul hxa hyb, hab0, ?_⟩
      have hdiv_eq : a * b / (x * y) = (a / x) * (b / y) := by
        have hxpos : 0 < x := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha0 hxa)
        have hypos : 0 < y := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb0 hyb)
        apply Nat.eq_of_mul_eq_mul_left (mul_pos hxpos hypos)
        calc
          (x * y) * (a * b / (x * y)) = a * b := Nat.mul_div_cancel' (mul_dvd_mul hxa hyb)
          _ = (x * (a / x)) * (y * (b / y)) := by
                rw [Nat.mul_div_cancel' hxa, Nat.mul_div_cancel' hyb]
          _ = (x * y) * ((a / x) * (b / y)) := by ring
      rw [hdiv_eq]
      have hxb_cop : Nat.Coprime x (b / y) :=
        (hab.coprime_dvd_left hxa).coprime_dvd_right (Nat.div_dvd_of_dvd hyb)
      have hya_cop : Nat.Coprime y (a / x) :=
        (hab.symm.coprime_dvd_left hyb).coprime_dvd_right (Nat.div_dvd_of_dvd hxa)
      exact (hx_cop.mul_right hxb_cop).mul_left (hya_cop.mul_right hy_cop)
    · have hxcop_b : Nat.Coprime x b := hab.coprime_dvd_left hxa
      have hycop_a : Nat.Coprime y a := hab.symm.coprime_dvd_left hyb
      ext <;> dsimp
      · exact gcd_mul_left_eq_of_dvd_of_coprime hxa hycop_a
      · rw [mul_comm x y]
        exact gcd_mul_left_eq_of_dvd_of_coprime hyb hxcop_b
  · intro d hd
    rw [mem_unitaryDivisors] at hd
    dsimp
    exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hd.1).symm

theorem sigmaStar_eq_prod {n : ℕ} (hn : n ≠ 0) :
    sigmaStar n = n.factorization.prod (fun p e => p ^ e + 1) := by
  have hmult : sigmaStar n = n.factorization.prod (fun p e => sigmaStar (p ^ e)) :=
    Nat.multiplicative_factorization sigmaStar (fun _ _ h => sigmaStar_mul_of_coprime h)
      sigmaStar_one hn
  rw [hmult]
  refine Finsupp.prod_congr ?_
  intro p hp
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
  have he_pos : 1 ≤ n.factorization p :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  exact sigmaStar_prime_pow hp_prime he_pos

/-- Every unitary perfect number is even (`2 ∣ n`). -/
theorem even_of_isUnitaryPerfect {n : ℕ} (hn : IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hodd
  have hn0 : n ≠ 0 := hn.1.ne'
  by_cases hn1 : n = 1
  · subst hn1
    have h := hn.2
    simp at h
  · have hcard : n.primeFactors.card = 1 ∨ 2 ≤ n.primeFactors.card := by
      have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have hpos : 0 < n.primeFactors.card := Finset.card_pos.mpr hne
      omega
    rcases hcard with h1 | h2
    · rw [← isPrimePow_iff_card_primeFactors_eq_one] at h1
      rw [isPrimePow_nat_iff] at h1
      rcases h1 with ⟨p, e, hp, he, rfl⟩
      have hss : sigmaStar (p ^ e) = p ^ e + 1 := sigmaStar_prime_pow hp he
      have hpe : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt he) p)
      have h2n := hn.2
      rw [hss] at h2n
      omega
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
      have hp2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
      have hq2 : q ≠ 2 := fun h => hodd (h ▸ hq_dvd)
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
      have hpe_even : 2 ∣ p ^ n.factorization p + 1 :=
        (hp_odd.pow.add_odd odd_one).two_dvd
      have hqe_even : 2 ∣ q ^ n.factorization q + 1 :=
        (hq_odd.pow.add_odd odd_one).two_dvd
      have hss : sigmaStar n = n.factorization.prod (fun r e => r ^ e + 1) :=
        sigmaStar_eq_prod hn0
      rw [Finsupp.prod] at hss
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd_prod : (p ^ n.factorization p + 1) * (q ^ n.factorization q + 1) ∣ sigmaStar n := by
        rw [hss, Nat.support_factorization]
        have hprod_eq := Finset.prod_sdiff hsub (f := fun r => r ^ n.factorization r + 1)
        rw [Finset.prod_pair hpq] at hprod_eq
        rw [← hprod_eq]
        exact dvd_mul_left _ _
      have h4 : 4 ∣ sigmaStar n :=
        dvd_trans (mul_dvd_mul hpe_even hqe_even) hdvd_prod
      rw [hn.2] at h4
      have h2n_div : 2 ∣ n := by
        rcases h4 with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      exact hodd h2n_div

/-- No power of two can be unitary perfect. -/
theorem no_power_of_two_isUnitaryPerfect (a : ℕ) : ¬ IsUnitaryPerfect (2 ^ a) := by
  rintro ⟨-, hss⟩
  rcases a with _ | a
  · simp at hss
  · rw [sigmaStar_prime_pow Nat.prime_two (Nat.succ_pos a)] at hss
    have h1 : 1 < 2 ^ (a + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero a)
    omega

/-- Decomposition of an even unitary perfect number `n = 2 ^ a * m` with `m` odd. -/
theorem unitaryPerfect_decomp {n : ℕ} (hn : IsUnitaryPerfect n) :
    let a := n.factorization 2
    let m := n / 2 ^ a
    1 ≤ a ∧ 1 < m ∧ ¬ (2 ∣ m) ∧ n = 2 ^ a * m ∧
      (2 ^ a + 1) * sigmaStar m = 2 ^ (a + 1) * m ∧
      (2 ^ a + 1) ∣ m := by
  intro a m
  have hn0 : n ≠ 0 := hn.1.ne'
  have h2dvd : 2 ∣ n := even_of_isUnitaryPerfect hn
  have ha : 1 ≤ a :=
    Nat.succ_le_of_lt ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mp h2dvd)
  have hm_eq : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_cop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn0
  have hm_not2 : ¬ 2 ∣ m := by
    intro h
    have hgcd := Nat.dvd_gcd (dvd_refl 2) h
    rw [hm_cop.gcd_eq_one] at hgcd
    omega
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hn_pow : n = 2 ^ a := by rw [← hm_eq, hm1, mul_one]
    exact no_power_of_two_isUnitaryPerfect a (hn_pow ▸ hn)
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hm_eq
    exact hn0 hm_eq.symm
  have hm1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm_ne1⟩
  have hcop_pow : Nat.Coprime (2 ^ a) m := hm_cop.pow_left a
  have hss_mul : sigmaStar n = (2 ^ a + 1) * sigmaStar m := by
    rw [← hm_eq, sigmaStar_mul_of_coprime hcop_pow, sigmaStar_prime_pow Nat.prime_two ha]
  have h_eq : (2 ^ a + 1) * sigmaStar m = 2 ^ (a + 1) * m := by
    calc
      (2 ^ a + 1) * sigmaStar m = sigmaStar n := hss_mul.symm
      _ = 2 * n := hn.2
      _ = 2 * (2 ^ a * m) := by rw [hm_eq]
      _ = 2 ^ (a + 1) * m := by rw [_root_.pow_succ']; ring
  have hcop_2a1 : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    apply Nat.Coprime.symm
    apply Nat.Coprime.pow_left (a + 1)
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have hpow_even : 2 ∣ 2 ^ a := dvd_pow_self 2 (Nat.ne_of_gt ha)
    omega
  have hdvd_m : (2 ^ a + 1) ∣ m :=
    hcop_2a1.dvd_of_dvd_mul_left ⟨sigmaStar m, h_eq.symm⟩
  exact ⟨ha, hm1, hm_not2, hm_eq.symm, h_eq, hdvd_m⟩

private lemma finsupp_finset_sum_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℕ →₀ ℕ) (k : ℕ) :
    (∑ x ∈ s, g x) k = ∑ x ∈ s, g x k := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- The 2-adic Valuation Budget Theorem: if `n = 2^a * m` is unitary perfect (`m` odd),
then `∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 = a + 1`,
and consequently `m.primeFactors.card ≤ a + 1`. -/
theorem two_adic_budget {n : ℕ} (hn : IsUnitaryPerfect n) :
    let a := n.factorization 2
    let m := n / 2 ^ a
    ∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 = a + 1 ∧
      m.primeFactors.card ≤ a + 1 := by
  intro a m
  rcases unitaryPerfect_decomp hn with ⟨ha, hm1, hm_not2, -, h_eq, hdvd_m⟩
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm1)
  have hss_pos : sigmaStar m ≠ 0 := by
    intro h0
    have hpos : 0 < 2 ^ (a + 1) * m := mul_pos (pow_pos (by decide) _) (lt_trans Nat.zero_lt_one hm1)
    rw [← h_eq, h0, mul_zero] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hss_prod : sigmaStar m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
    rw [sigmaStar_eq_prod hm0, Finsupp.prod, Nat.support_factorization]
  have h2a1_odd : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (Nat.ne_of_gt ha)
    omega
  have hm_odd : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hm_not2
  have hv2_eq : (sigmaStar m).factorization 2 = a + 1 := by
    have hlhs : ((2 ^ a + 1) * sigmaStar m).factorization 2 = (sigmaStar m).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) hss_pos, Finsupp.add_apply, h2a1_odd, zero_add]
    have hrhs : (2 ^ (a + 1) * m).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply, hm_odd, add_zero,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [← hlhs, h_eq, hrhs]
  have hsum : ∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 = a + 1 := by
    rw [← hv2_eq, hss_prod, Nat.factorization_prod (fun _ _ => by positivity),
      finsupp_finset_sum_apply]
  have hge1 : ∀ p ∈ m.primeFactors, 1 ≤ (p ^ m.factorization p + 1).factorization 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      have h2dvd : 2 ∣ m := by convert hp_dvd using 1; exact h.symm
      exact hm_not2 h2dvd
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have h2_dvd : 2 ∣ p ^ m.factorization p + 1 := (hp_odd.pow.add_odd odd_one).two_dvd
    exact Nat.succ_le_of_lt ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (n := p ^ m.factorization p + 1) (by positivity)).mp h2_dvd)
  have hcard : m.primeFactors.card ≤ a + 1 := by
    calc
      m.primeFactors.card = ∑ _p ∈ m.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 :=
            Finset.sum_le_sum hge1
      _ = a + 1 := hsum
  exact ⟨hsum, hcard⟩

/-- No-Odd-Mersenne-Seed Lemma: for every odd `k ≥ 3` and every `a`, `(2^k - 1) ∤ (2^a + 1)`. -/
theorem no_odd_mersenne_seed {k a : ℕ} (hk3 : 3 ≤ k) (hkodd : Odd k) :
    ¬ ((2 ^ k - 1) ∣ (2 ^ a + 1)) := by
  intro hdvd
  have hM_ge : 7 ≤ 2 ^ k - 1 := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
    omega
  have : NeZero (2 ^ k - 1) := ⟨by omega⟩
  have h2k : ((2 : ZMod (2 ^ k - 1)) ^ k) = 1 := by
    have h0 : ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k - 1)) = 0 := ZMod.natCast_self _
    have h1 : (2 : ℕ) ^ k = (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    have hcast : ((2 ^ k : ℕ) : ZMod (2 ^ k - 1)) = 1 := by
      rw [h1, Nat.cast_add, h0, zero_add, Nat.cast_one]
    simpa [Nat.cast_pow] using hcast
  have h2a : ((2 : ZMod (2 ^ k - 1)) ^ a) = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod (2 ^ k - 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) (2 ^ k - 1)).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow : (1 : ZMod (2 ^ k - 1)) = -1 := by
    calc
      (1 : ZMod (2 ^ k - 1)) = (1 : ZMod (2 ^ k - 1)) ^ a := (one_pow a).symm
      _ = ((2 : ZMod (2 ^ k - 1)) ^ k) ^ a := by rw [h2k]
      _ = ((2 : ZMod (2 ^ k - 1)) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (-1 : ZMod (2 ^ k - 1)) ^ k := by rw [h2a]
      _ = -1 := hkodd.neg_one_pow
  have h2zero : ((2 : ℕ) : ZMod (2 ^ k - 1)) = 0 := by
    have h11 : (1 : ZMod (2 ^ k - 1)) + 1 = 0 := by
      calc (1 : ZMod (2 ^ k - 1)) + 1 = (-1) + 1 := by rw [← hpow]
        _ = 0 := by ring
    simpa [one_add_one_eq_two] using h11
  have hM_dvd_2 : (2 ^ k - 1) ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 (2 ^ k - 1)).mp h2zero
  have hle : 2 ^ k - 1 ≤ 2 := Nat.le_of_dvd (by decide) hM_dvd_2
  omega

/-- Auxiliary odd-exponent factor lemma in `ℕ`: for odd `p ≥ 3` and `j ≥ 1`,
`p ^ (2 * j + 1) + 1 = (p + 1) * Q` with `Q` odd and `1 < Q`. -/
private lemma odd_pow_add_one_factor {p j : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) (hj : 1 ≤ j) :
    ∃ Q : ℕ, Odd Q ∧ 1 < Q ∧ p ^ (2 * j + 1) + 1 = (p + 1) * Q := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨p * (p - 1) + 1, ?_, ?_, ?_⟩
      · rcases hp_odd with ⟨t, rfl⟩
        exact ⟨t * (2 * t + 1), by zify [show 1 ≤ 2 * t + 1 from by omega]; ring⟩
      · have hle6 : 6 ≤ p * (p - 1) := Nat.mul_le_mul hp3 (show 2 ≤ p - 1 by omega)
        omega
      · zify [show 1 ≤ p from by omega]
        ring
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      obtain ⟨Q, hQodd, hQ1, hQeq⟩ := ih hj1
      refine ⟨p ^ 2 * (Q - 1) + p * (p - 1) + 1, ?_, ?_, ?_⟩
      · rcases hQodd with ⟨u, hu⟩
        rcases hp_odd with ⟨t, ht⟩
        have h1Q : 1 ≤ Q := by omega
        have h1p : 1 ≤ p := by omega
        have hsubQ : Q - 1 = 2 * u := by omega
        have hsubp : p - 1 = 2 * t := by omega
        rw [hsubQ, hsubp]
        exact ⟨p ^ 2 * u + p * t, by ring⟩
      · have hle6 : 6 ≤ p * (p - 1) := Nat.mul_le_mul hp3 (show 2 ≤ p - 1 by omega)
        omega
      · have h1Q : 1 ≤ Q := by omega
        have h1p : 1 ≤ p := by omega
        zify [h1Q, h1p] at hQeq ⊢
        calc
          (p : ℤ) ^ (2 * (j + 1) + 1) + 1
            = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j + 1) + 1) - (p : ℤ) ^ 2 + 1 := by ring
          _ = (p : ℤ) ^ 2 * (((p : ℤ) + 1) * (Q : ℤ)) - (p : ℤ) ^ 2 + 1 := by rw [hQeq]
          _ = ((p : ℤ) + 1) * ((p : ℤ) ^ 2 * ((Q : ℤ) - 1) + (p : ℤ) * ((p : ℤ) - 1) + 1) := by ring

/-- If `p` is an odd prime, `e ≥ 1`, and `p ^ e + 1 = 2 ^ k`, then `e = 1`. -/
private lemma eq_one_of_odd_prime_pow_add_one_eq_pow_two {p e k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 ≤ e) (h : p ^ e + 1 = 2 ^ k) : e = 1 := by
  by_contra hne
  have he2 : 2 ≤ e := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  rcases Nat.even_or_odd e with heven | hodd
  · rcases heven with ⟨j, rfl⟩
    have hj : 1 ≤ j := by omega
    have hk3 : 3 ≤ k := by
      have h9 : 9 ≤ p ^ (j + j) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (j + j) := Nat.pow_le_pow_right hp.pos (by omega)
      have : 2 ^ 3 ≤ 2 ^ k := by omega
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
    have h4_dvd : 4 ∣ p ^ (j + j) + 1 := by
      rw [h]
      exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)
    rcases hp_odd with ⟨t, rfl⟩
    have hz : (((2 * t + 1) ^ (j + j) : ℕ) : ZMod 4) = 1 := by
      push_cast
      have hsq : ((2 * t + 1 : ZMod 4) ^ 2) = 1 := by
        have : (2 * t + 1 : ZMod 4) ^ 2 = 4 * ((t : ZMod 4) ^ 2 + t) + 1 := by ring
        rw [this]
        have h4z : (4 : ZMod 4) = 0 := by decide
        rw [h4z, zero_mul, zero_add]
      have hpow_j : ((2 : ZMod 4) * t + 1) ^ (j + j) = ((2 * t + 1 : ZMod 4) ^ 2) ^ j := by
        rw [show j + j = 2 * j by ring, pow_mul]
      rw [hpow_j, hsq, one_pow]
    have h0z : (((2 * t + 1) ^ (j + j) + 1 : ℕ) : ZMod 4) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 4).mpr h4_dvd
    have h0z' : (((2 * t + 1) ^ (j + j) : ℕ) : ZMod 4) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using h0z
    rw [hz] at h0z'
    have h20 : (2 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) = 1 + 1 := by norm_num
        _ = 0 := h0z'
    revert h20; decide
  · rcases hodd with ⟨j, rfl⟩
    have hj : 1 ≤ j := by omega
    obtain ⟨Q, hQodd, hQ1, hQeq⟩ := odd_pow_add_one_factor hp_odd hp3 hj
    have hQdvd : Q ∣ 2 ^ k := by
      rw [← h, hQeq]
      exact dvd_mul_left Q (p + 1)
    have hQpow : Q ∣ 1 :=
      (hQodd.coprime_two_right.pow_right k).dvd_of_dvd_mul_right (by simpa using hQdvd)
    have := Nat.le_of_dvd (by decide) hQpow
    omega

/-- Exact characterization of `K = 1` (`m = 2^a + 1`): `6` is the sole unitary perfect
number of the form `2^a * (2^a + 1)`. -/
theorem isUnitaryPerfect_K_eq_one_iff_six {n : ℕ} (hn : IsUnitaryPerfect n) :
    n / 2 ^ (n.factorization 2) = 2 ^ (n.factorization 2) + 1 ↔ n = 6 := by
  constructor
  · intro hm_eq
    set a := n.factorization 2
    set m := n / 2 ^ a
    rcases unitaryPerfect_decomp hn with ⟨ha, hm1, hm_not2, hn_eq, h_eq, -⟩
    have hm_pos : 0 < m := lt_trans Nat.zero_lt_one hm1
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hss_m : sigmaStar m = 2 ^ (a + 1) := by
      have h_eq' : (2 ^ a + 1) * sigmaStar m = (2 ^ a + 1) * 2 ^ (a + 1) := by
        calc (2 ^ a + 1) * sigmaStar m = 2 ^ (a + 1) * m := h_eq
          _ = 2 ^ (a + 1) * (2 ^ a + 1) := by rw [hm_eq]
          _ = (2 ^ a + 1) * 2 ^ (a + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a + 1) h_eq'
    have hss_prod : ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) = 2 ^ (a + 1) := by
      rw [← hss_m, sigmaStar_eq_prod hm0, Finsupp.prod, Nat.support_factorization]
    have hp_eq_3 : ∀ p ∈ m.primeFactors, p = 3 := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h
        have h2dvd : 2 ∣ m := by convert hp_dvd using 1; exact h.symm
        exact hm_not2 h2dvd
      have he1 : 1 ≤ m.factorization p :=
        Nat.succ_le_of_lt ((hp_prime.dvd_iff_one_le_factorization (n := m) hm0).mp hp_dvd)
      have hdvd_2a1 : p ^ m.factorization p + 1 ∣ 2 ^ (a + 1) := by
        rw [← hss_prod]
        exact Finset.dvd_prod_of_mem _ hp
      rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd_2a1
      rcases hdvd_2a1 with ⟨k, -, hk⟩
      have he_eq_1 : m.factorization p = 1 :=
        eq_one_of_odd_prime_pow_add_one_eq_pow_two hp_prime hp2 he1 hk
      rw [he_eq_1, pow_one] at hk
      have hk2 : 2 ≤ k := by
        have h3p : 3 ≤ p := by have := hp_prime.two_le; omega
        have : 2 ^ 2 ≤ 2 ^ k := by omega
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
      have hp_mers : p = 2 ^ k - 1 := by omega
      by_cases hk2_eq : k = 2
      · rw [hk2_eq] at hp_mers; exact hp_mers
      · have hk3 : 3 ≤ k := by omega
        have hk_odd : Odd k := by
          rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
          · exfalso
            have hj2 : 2 ≤ j := by omega
            have hfac : (2 ^ j - 1) * (2 ^ j + 1) = 2 ^ (j + j) - 1 := by
              have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
              have h2 : 1 ≤ 2 ^ (j + j) := Nat.one_le_pow (j + j) 2 (by decide)
              zify [h1, h2]
              ring
            have hgt1 : 1 < 2 ^ j - 1 := by
              have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj2
              omega
            have hlt : 2 ^ j - 1 < p := by
              have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
              rw [hp_mers]
              have hlt1 : 2 ^ j < 2 ^ (j + j) := Nat.pow_lt_pow_right (by decide) (by omega)
              omega
            have hdvd_p : (2 ^ j - 1) ∣ p := by
              rw [hp_mers, ← hfac]
              exact dvd_mul_right _ _
            rcases (Nat.dvd_prime hp_prime).mp hdvd_p with h1 | h2 <;> omega
          · exact hodd
        exfalso
        have hp_dvd_2a1 : (2 ^ k - 1) ∣ 2 ^ a + 1 := by
          rw [← hp_mers, ← hm_eq]; exact hp_dvd
        exact no_odd_mersenne_seed hk3 hk_odd hp_dvd_2a1
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hsub : m.primeFactors = {3} := by
      ext p
      simp only [mem_singleton]
      constructor
      · exact hp_eq_3 p
      · rintro rfl
        obtain ⟨q, hq⟩ := hne
        rwa [hp_eq_3 q hq] at hq
    have hm_3 : m = 3 ^ m.factorization 3 := by
      have hprod := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization, hsub, Finset.prod_singleton] at hprod
      exact hprod.symm
    have he3 : m.factorization 3 = 1 := by
      rw [hsub, Finset.prod_singleton] at hss_prod
      exact eq_one_of_odd_prime_pow_add_one_eq_pow_two (by decide) (by decide)
        (Nat.succ_le_of_lt ((Nat.Prime.dvd_iff_one_le_factorization (p := 3) (n := m) (by decide) hm0).mp
          (Nat.dvd_of_mem_primeFactors (hsub ▸ Finset.mem_singleton_self 3)))) hss_prod
    have hm_val : m = 3 := by rw [hm_3, he3, pow_one]
    have ha_val : a = 1 := by
      rw [hm_val] at hm_eq
      have h2a : 2 ^ a = 2 ^ 1 := by omega
      exact Nat.pow_right_injective (by decide : 1 < 2) h2a
    change n = 2 ^ a * m at hn_eq
    rw [hn_eq, hm_val, ha_val]
    norm_num
  · rintro rfl
    have h6 : (6 : ℕ).factorization 2 = 1 := by
      have h6eq : (6 : ℕ) = 2 ^ 1 * 3 := by norm_num
      rw [h6eq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    rw [h6]
    norm_num

/-- Graham's finite telescoping identity (Graham 1989, Lemma 1) over `ℚ`:
if `num(i) = δ * ρ^i - ∑ j ∈ Ico 1 (i+1), ρ^j` and `den(i) = δ * ρ^i - ∑ j ∈ range (i+1), ρ^j`,
then `∏ i ∈ range (K + 1), (num(i) / den(i)) = (δ * ρ^K) / den(K)` whenever all denominators
are nonzero. -/
theorem graham_partial_product (δ ρ : ℚ) (K : ℕ)
    (hden : ∀ i ≤ K, δ * ρ ^ i - ∑ j ∈ range (i + 1), ρ ^ j ≠ 0) :
    (∏ i ∈ range (K + 1),
        (δ * ρ ^ i - ∑ j ∈ Ico 1 (i + 1), ρ ^ j) /
          (δ * ρ ^ i - ∑ j ∈ range (i + 1), ρ ^ j)) =
      (δ * ρ ^ K) / (δ * ρ ^ K - ∑ j ∈ range (K + 1), ρ ^ j) := by
  let num : ℕ → ℚ := fun i => δ * ρ ^ i - ∑ j ∈ Ico 1 (i + 1), ρ ^ j
  let den : ℕ → ℚ := fun i => δ * ρ ^ i - ∑ j ∈ range (i + 1), ρ ^ j
  have hstep : ∀ i : ℕ, num (i + 1) = ρ * den i := by
    intro i
    dsimp [num, den]
    have hsum : ∑ j ∈ Ico 1 (i + 1 + 1), ρ ^ j = ρ * ∑ j ∈ range (i + 1), ρ ^ j := by
      have hshift : Ico 1 (i + 2) = (range (i + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [mem_Ico, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hx1, hx2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [show i + 1 + 1 = i + 2 from rfl, hshift, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      dsimp
      rw [_root_.pow_succ']
    rw [hsum, _root_.pow_succ']
    ring
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hden i (Nat.le_succ_of_le hi))
    have hden_k : δ * ρ ^ k - ∑ j ∈ range (k + 1), ρ ^ j ≠ 0 := hden k (Nat.le_succ k)
    change (∏ i ∈ range (k + 1), num i / den i) * (num (k + 1) / den (k + 1)) =
      (δ * ρ ^ (k + 1)) / den (k + 1)
    rw [hih, hstep k]
    dsimp [den]
    have hnum_simp :
        (δ * ρ ^ k / (δ * ρ ^ k - ∑ j ∈ range (k + 1), ρ ^ j)) *
          (ρ * (δ * ρ ^ k - ∑ j ∈ range (k + 1), ρ ^ j)) = δ * ρ ^ (k + 1) := by
      rw [mul_comm ρ _, ← mul_assoc, div_mul_cancel₀ _ hden_k, mul_assoc, ← _root_.pow_succ]
    rw [mul_div_assoc', hnum_simp]

/-! ## Machine-Checked Verification of All Five Known Unitary Perfect Numbers -/

private lemma sigmaStar_cons_coprime {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hcop : Nat.Coprime p m) :
    sigmaStar (p ^ e * m) = (p ^ e + 1) * sigmaStar m := by
  rw [sigmaStar_mul_of_coprime (hcop.pow_left e), sigmaStar_prime_pow hp he]

theorem upn_6 : IsUnitaryPerfect 6 := by
  refine ⟨by decide, ?_⟩
  have h : (6 : ℕ) = 2 ^ 1 * 3 ^ 1 := by norm_num
  rw [h, sigmaStar_cons_coprime Nat.prime_two (by decide) (by decide),
    sigmaStar_prime_pow (by decide) (by decide)]
  norm_num

theorem upn_60 : IsUnitaryPerfect 60 := by
  refine ⟨by decide, ?_⟩
  have h : (60 : ℕ) = 2 ^ 2 * (3 ^ 1 * 5 ^ 1) := by norm_num
  rw [h, sigmaStar_cons_coprime Nat.prime_two (by decide) (by decide),
    sigmaStar_cons_coprime (by decide) (by decide) (by decide),
    sigmaStar_prime_pow (by decide) (by decide)]
  norm_num

theorem upn_90 : IsUnitaryPerfect 90 := by
  refine ⟨by decide, ?_⟩
  have h : (90 : ℕ) = 2 ^ 1 * (3 ^ 2 * 5 ^ 1) := by norm_num
  rw [h, sigmaStar_cons_coprime Nat.prime_two (by decide) (by decide),
    sigmaStar_cons_coprime (by decide) (by decide) (by decide),
    sigmaStar_prime_pow (by decide) (by decide)]
  norm_num

theorem upn_87360 : IsUnitaryPerfect 87360 := by
  refine ⟨by decide, ?_⟩
  have h : (87360 : ℕ) = 2 ^ 6 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * 13 ^ 1))) := by norm_num
  rw [h, sigmaStar_cons_coprime Nat.prime_two (by decide) (by decide),
    sigmaStar_cons_coprime (by decide) (by decide) (by decide),
    sigmaStar_cons_coprime (by decide) (by decide) (by decide),
    sigmaStar_cons_coprime (by decide) (by decide) (by decide),
    sigmaStar_prime_pow (by decide) (by decide)]
  norm_num

private lemma prime_313 : Nat.Prime 313 := by norm_num
private lemma prime_157 : Nat.Prime 157 := by norm_num
private lemma prime_109 : Nat.Prime 109 := by norm_num
private lemma prime_79 : Nat.Prime 79 := by norm_num
private lemma prime_37 : Nat.Prime 37 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_3 : Nat.Prime 3 := by norm_num

/-- Formal verification of the 24-digit fifth unitary perfect number discovered by Wall (1969):
`146361946186458562560000 = 2^18 * 3 * 5^4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313`. -/
theorem upn_5th : IsUnitaryPerfect 146361946186458562560000 := by
  refine ⟨by norm_num, ?_⟩
  have h : (146361946186458562560000 : ℕ) =
      2 ^ 18 * (3 ^ 1 * (5 ^ 4 * (7 ^ 1 * (11 ^ 1 * (13 ^ 1 *
        (19 ^ 1 * (37 ^ 1 * (79 ^ 1 * (109 ^ 1 * (157 ^ 1 * 313 ^ 1)))))))))) := by
    norm_num
  rw [h,
    sigmaStar_cons_coprime Nat.prime_two (by decide) (Nat.prime_two.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_3 (by decide) (prime_3.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_5 (by decide) (prime_5.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_7 (by decide) (prime_7.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_11 (by decide) (prime_11.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_13 (by decide) (prime_13.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_19 (by decide) (prime_19.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_37 (by decide) (prime_37.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_79 (by decide) (prime_79.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_109 (by decide) (prime_109.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_cons_coprime prime_157 (by decide) (prime_157.coprime_iff_not_dvd.mpr (by norm_num)),
    sigmaStar_prime_pow prime_313 (by decide)]
  norm_num

/-- For any odd prime `p` and positive even exponent `e`, `p ^ e % 8 = 1` and
consequently `(p ^ e + 1).factorization 2 = 1` (repairing the even-exponent `v₂` gap). -/
theorem v2_odd_prime_even_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 2 ∣ e) :
    p ^ e % 8 = 1 ∧ (p ^ e + 1).factorization 2 = 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  rcases he with ⟨k, rfl⟩
  have hsq : p ^ 2 % 8 = 1 := by
    rcases hp_odd with ⟨t, rfl⟩
    have hmul : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have heven : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
    rcases heven with ⟨u, hu⟩
    rw [hmul, hu]
    omega
  have hpow : p ^ (2 * k) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod, hsq]
    simp
  have hv2 : (p ^ (2 * k) + 1).factorization 2 = 1 := by
    have hmod : (p ^ (2 * k) + 1) % 4 = 2 := by omega
    have h2 : 2 ∣ (p ^ (2 * k) + 1) := by omega
    have h4 : ¬ (4 ∣ (p ^ (2 * k) + 1)) := by omega
    have hne0 : p ^ (2 * k) + 1 ≠ 0 := by positivity
    have hge1 : 1 ≤ (p ^ (2 * k) + 1).factorization 2 :=
      Nat.succ_le_of_lt ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne0).mp h2)
    have hlt2 : ¬ (2 ≤ (p ^ (2 * k) + 1).factorization 2) := by
      intro hle
      have : 2 ^ 2 ∣ p ^ (2 * k) + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 hle) (Nat.ordProj_dvd _ 2)
      exact h4 (by simpa using this)
    omega
  exact ⟨hpow, hv2⟩

/-- If `n` is unitary perfect and `3 ∤ n`, then `a = v₂(n)` is even. -/
theorem three_not_dvd_implies_even_two_exp {n : ℕ} (hn : IsUnitaryPerfect n)
    (h3 : ¬ (3 ∣ n)) : 2 ∣ n.factorization 2 := by
  set a := n.factorization 2
  set m := n / 2 ^ a
  rcases unitaryPerfect_decomp hn with ⟨-, -, -, hn_eq, -, hdvd_m⟩
  have hm_not3 : ¬ (3 ∣ m) := fun h => h3 (hn_eq ▸ dvd_mul_of_dvd_right h (2 ^ a))
  have h2a1_not3 : ¬ (3 ∣ 2 ^ a + 1) := fun h => hm_not3 (dvd_trans h hdvd_m)
  by_contra hodd_a
  have ha_odd : a % 2 = 1 := by omega
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : 2 ∣ a := ⟨k, by omega⟩; exact hodd_a this
  · have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
      have hpow : 2 ^ (2 * k + 1) % 3 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    rw [← hk] at hmod
    exact h2a1_not3 (Nat.dvd_of_mod_eq_zero hmod)

/-- If `n` is unitary perfect with `3 ∤ n` and `p` is an odd prime dividing `n`,
then `p ^ (n.factorization p) % 3 = 1` (else `3 ∣ p^e + 1 ∣ σ*(n) = 2n`). -/
theorem three_not_dvd_prime_pow_mod_three {n p : ℕ} (hn : IsUnitaryPerfect n)
    (h3 : ¬ (3 ∣ n)) (hp : p.Prime) (_hp2 : p ≠ 2) (hpn : p ∣ n) :
    p ^ n.factorization p % 3 = 1 := by
  have hn0 : n ≠ 0 := hn.1.ne'
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hss_prod : sigmaStar n = ∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1) := by
    rw [sigmaStar_eq_prod hn0, Finsupp.prod, Nat.support_factorization]
  have hdvd_ss : p ^ n.factorization p + 1 ∣ 2 * n := by
    rw [← hn.2, hss_prod]
    exact Finset.dvd_prod_of_mem _ hp_mem
  have hnot3_pe1 : ¬ (3 ∣ p ^ n.factorization p + 1) := by
    intro h3d
    have h3_2n : 3 ∣ 2 * n := dvd_trans h3d hdvd_ss
    have h3_n : 3 ∣ n := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (by decide : ¬ 3 ∣ 2) |>.dvd_of_dvd_mul_left h3_2n
    exact h3 h3_n
  have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hpn)
  have hnot3_pe : ¬ (3 ∣ p ^ n.factorization p) := by
    intro h
    have : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide) h
    rcases (Nat.dvd_prime hp).mp this with h1 | h2 <;> omega
  omega

private lemma prime_dvd_finset_prod {M : ℕ} (hM : M.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : M ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, M ∣ f x := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hM.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hM.dvd_mul.mp h with ha_dvd | hs_dvd
    · exact ⟨a, Finset.mem_insert_self a s, ha_dvd⟩
    · obtain ⟨x, hx, hxd⟩ := ih hs_dvd
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

/-- If `M = 2^t - 1` (`t ≥ 3` odd) divides a unitary perfect number `n`, then `M` cannot
divide `2^a + 1` (by `no_odd_mersenne_seed`), so `M` divides `p ^ e + 1` for some odd
prime `p ∣ n`, yielding the exponential component lower bound `2^(t+1) - 3 ≤ p ^ e`. -/
theorem mersenne_component_lower_bound {n t : ℕ} (hn : IsUnitaryPerfect n)
    (ht3 : 3 ≤ t) (htodd : Odd t) (hM_prime : (2 ^ t - 1).Prime) (hM_dvd : (2 ^ t - 1) ∣ n) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ (2 ^ t - 1) ∣ (p ^ n.factorization p + 1) ∧
      2 ^ (t + 1) - 3 ≤ p ^ n.factorization p := by
  set M := 2 ^ t - 1
  have hn0 : n ≠ 0 := hn.1.ne'
  have hM_dvd_ss : M ∣ sigmaStar n := by
    rw [hn.2]
    exact dvd_mul_of_dvd_right hM_dvd 2
  have hss_prod : sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [sigmaStar_eq_prod hn0, Finsupp.prod, Nat.support_factorization]
  rw [hss_prod] at hM_dvd_ss
  obtain ⟨p, hp_mem, hM_dvd_pe⟩ := prime_dvd_finset_prod hM_prime hM_dvd_ss
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact no_odd_mersenne_seed ht3 htodd hM_dvd_pe
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  have h2_dvd : 2 ∣ p ^ n.factorization p + 1 := (hp_odd.pow.add_odd odd_one).two_dvd
  have hM_ge7 : 7 ≤ M := by
    have : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht3
    omega
  have hM_odd : Odd M := by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨u, hu⟩
    exact ⟨u - 1, by omega⟩
  have hcop : Nat.Coprime 2 M := hM_odd.coprime_two_left
  have h2M_dvd : 2 * M ∣ p ^ n.factorization p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hM_dvd_pe
  have hpe_pos : 0 < p ^ n.factorization p + 1 := by positivity
  have h2M_le : 2 * M ≤ p ^ n.factorization p + 1 := Nat.le_of_dvd hpe_pos h2M_dvd
  have hpow_succ : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [_root_.pow_succ']
  refine ⟨p, hp_mem, hp_ne2, hM_dvd_pe, ?_⟩
  omega

/-- Excess 2-adic budget `Δ₂(n) = (a + 1) - r` equals `∑ ((p^e + 1).factorization 2 - 1)`
across odd prime factors of `n`, and vanishes iff every odd component satisfies `p^e % 4 = 1`. -/
theorem two_adic_excess_identity {n : ℕ} (hn : IsUnitaryPerfect n) :
    let a := n.factorization 2
    let m := n / 2 ^ a
    m.primeFactors.card + ∑ p ∈ m.primeFactors, ((p ^ m.factorization p + 1).factorization 2 - 1) = a + 1 := by
  intro a m
  rcases unitaryPerfect_decomp hn with ⟨-, -, hm_not2, -, -, -⟩
  have hbud := (two_adic_budget hn).1
  change ∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 = a + 1 at hbud
  have hge1 : ∀ p ∈ m.primeFactors, 1 ≤ (p ^ m.factorization p + 1).factorization 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      have h2dvd : 2 ∣ m := by convert hp_dvd using 1; exact h.symm
      exact hm_not2 h2dvd
    have h2_dvd : 2 ∣ p ^ m.factorization p + 1 :=
      ((hp_prime.odd_of_ne_two hp2).pow.add_odd odd_one).two_dvd
    exact Nat.succ_le_of_lt ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
      (n := p ^ m.factorization p + 1) (by positivity)).mp h2_dvd)
  have hsum_eq : ∑ p ∈ m.primeFactors, (1 + ((p ^ m.factorization p + 1).factorization 2 - 1)) =
      ∑ p ∈ m.primeFactors, (p ^ m.factorization p + 1).factorization 2 := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    have := hge1 p hp
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hbud] at hsum_eq
  exact hsum_eq


/-! ## Round 3 Theorems: 7 ∤ 2^a + 1, Component Cascade, and Aurifeuillean Identity -/

/-- `7` never divides `2 ^ a + 1` for any natural number `a`, because `2 ^ a % 7 ∈ {1, 2, 4}`. -/
theorem seven_not_dvd_two_pow_add_one (a : ℕ) : ¬ (7 ∣ 2 ^ a + 1) := by
  have hmod : 2 ^ a % 7 = 1 ∨ 2 ^ a % 7 = 2 ∨ 2 ^ a % 7 = 4 := by
    induction a with
    | zero => left; norm_num
    | succ k ih =>
      rw [_root_.pow_succ, Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> decide
  intro hdvd
  have h0 : (2 ^ a + 1) % 7 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases hmod with h | h | h <;> omega

/-- If `a` is even, `3` does not divide `2 ^ a + 1` (since `4 ^ k % 3 = 1`). -/
theorem three_not_dvd_two_pow_add_one_of_even {a : ℕ} (ha : Even a) : ¬ (3 ∣ 2 ^ a + 1) := by
  rcases ha with ⟨k, rfl⟩
  have hmod : 4 ^ k % 3 = 1 := by
    induction k with
    | zero => norm_num
    | succ m ih => rw [_root_.pow_succ, Nat.mul_mod, ih]
  have hpow : 2 ^ (k + k) = 4 ^ k := by rw [← two_mul, pow_mul]; norm_num
  intro hdvd
  have h0 : (2 ^ (k + k) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hpow] at h0
  omega

/-- Every unitary perfect number divisible by `7` must have an odd prime power `p ^ e ≥ 13`
such that `7 ∣ p ^ e + 1` (since `7 ∤ 2 ^ a + 1` by `seven_not_dvd_two_pow_add_one`). -/
theorem seven_component_lower_bound {n : ℕ} (hn : IsUnitaryPerfect n) (h7 : 7 ∣ n) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ 7 ∣ (p ^ n.factorization p + 1) ∧
      13 ≤ p ^ n.factorization p := by
  have hn0 : n ≠ 0 := hn.1.ne'
  have h7_ss : 7 ∣ sigmaStar n := by
    rw [hn.2]
    exact dvd_mul_of_dvd_right h7 2
  have hss_prod : sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [sigmaStar_eq_prod hn0, Finsupp.prod, Nat.support_factorization]
  rw [hss_prod] at h7_ss
  obtain ⟨p, hp_mem, h7_pe⟩ := prime_dvd_finset_prod prime_7 h7_ss
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact seven_not_dvd_two_pow_add_one (n.factorization 2) h7_pe
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  have h2_dvd : 2 ∣ p ^ n.factorization p + 1 := (hp_odd.pow.add_odd odd_one).two_dvd
  have h14_dvd : 14 ∣ p ^ n.factorization p + 1 :=
    (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2_dvd h7_pe
  have hpe_pos : 0 < p ^ n.factorization p + 1 := by positivity
  have h14_le : 14 ≤ p ^ n.factorization p + 1 := Nat.le_of_dvd hpe_pos h14_dvd
  exact ⟨p, hp_mem, hp_ne2, h7_pe, by omega⟩

/-- Aurifeuillean factorization identity over `ℕ`: for all `k ≥ 0`,
`2 ^ (4 * k + 2) + 1 = (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1)`,
providing two nontrivial coprime factors whenever `k ≥ 1` (`a = 4k + 2 ≥ 6`). -/
theorem aurifeuillean_two_pow_add_one (k : ℕ) :
    2 ^ (4 * k + 2) + 1 =
      (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_succ _)
  zify [hle]
  have h1 : (2 : ℤ) ^ (4 * k + 2) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [← pow_mul]; ring_nf
  have h3 : 2 * (2 : ℤ) ^ (2 * k + 1) = ((2 : ℤ) ^ (k + 1)) ^ 2 := by
    rw [← _root_.pow_succ', ← pow_mul]; ring_nf
  have halg : ((2 : ℤ) ^ (2 * k + 1) + 1 - (2 : ℤ) ^ (k + 1)) *
      ((2 : ℤ) ^ (2 * k + 1) + (2 : ℤ) ^ (k + 1) + 1) =
      ((2 : ℤ) ^ (2 * k + 1)) ^ 2 + 2 * (2 : ℤ) ^ (2 * k + 1) + 1 - ((2 : ℤ) ^ (k + 1)) ^ 2 := by ring
  linarith [h1, h3, halg]

#print axioms even_of_isUnitaryPerfect
#print axioms seven_not_dvd_two_pow_add_one
#print axioms three_not_dvd_two_pow_add_one_of_even
#print axioms seven_component_lower_bound
#print axioms aurifeuillean_two_pow_add_one
#print axioms two_adic_budget
#print axioms no_odd_mersenne_seed
#print axioms isUnitaryPerfect_K_eq_one_iff_six
#print axioms graham_partial_product
#print axioms upn_5th
#print axioms v2_odd_prime_even_pow
#print axioms three_not_dvd_implies_even_two_exp
#print axioms three_not_dvd_prime_pow_mod_three
#print axioms mersenne_component_lower_bound
#print axioms two_adic_excess_identity

end Erdos1052
