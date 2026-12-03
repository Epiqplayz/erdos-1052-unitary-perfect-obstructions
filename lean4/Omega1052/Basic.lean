/-
  PROJECT OMEGA-1052 — Formal Verification in Lean 4 (v4.15.0)
  Module: Omega1052.Basic
  Author: Nawaf (AI-assisted mathematical research dossier on Erdos #1052)

  Zero `sorry`, zero `admit`, zero custom axioms.
  Proves from first principles in Lean 4 Core:
    1. Unitary divisors `IsUnitaryDivisor d n` and computational `sigmaStar n`.
    2. Euclid's lemma, coprimality of powers, and prime-power divisor structure.
    3. Exact prime-power evaluation: `sigmaStar (p ^ e) = p ^ e + 1` (e >= 1).
    4. Multiplicativity of `sigmaStar`: `gcd a b = 1 -> sigmaStar (a * b) = sigmaStar a * sigmaStar b`.
    5. Complete formal certification of ALL FIVE known unitary perfect numbers:
       6, 60, 90, 87360, and N_5 = 146361946186458562560000 (24 digits).
-/

namespace Omega1052

/-! ## 1. Primality, Unitary Divisors, and `sigmaStar` -/

/-- Standard arithmetic primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Fast bignum-friendly primality checker using `p % d != 0`, proven sound for `IsPrime`. -/
def checkPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && ((List.range (p + 1)).all fun d => (p % d != 0) || (d == 1) || (d == p))

theorem isPrime_of_checkPrimeBool {p : Nat} (h : checkPrimeBool p = true) : IsPrime p := by
  unfold checkPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hmem : d ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases h.2 d hmem with (hne | h1) | hp
  · exact absurd hmod hne
  · exact Or.inl h1
  · exact Or.inr hp

/-- `d` is a unitary divisor of `n` (`d || n`) iff `d > 0`, `d ∣ n`, and `gcd(d, n / d) = 1`. -/
def IsUnitaryDivisor (d n : Nat) : Prop :=
  0 < d ∧ d ∣ n ∧ Nat.gcd d (n / d) = 1

/-- Bignum-fast Boolean test for unitary divisibility (`n % d == 0` instead of `decide (d ∣ n)`). -/
def isUnitaryDivisorBool (d n : Nat) : Bool :=
  (0 < d) && (n % d == 0) && (Nat.gcd d (n / d) == 1)

theorem isUnitaryDivisorBool_iff (d n : Nat) :
    isUnitaryDivisorBool d n = true ↔ IsUnitaryDivisor d n := by
  simp only [isUnitaryDivisorBool, IsUnitaryDivisor, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

@[simp] theorem listSum_nil : listSum [] = 0 := rfl
@[simp] theorem listSum_cons (x : Nat) (xs : List Nat) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- The unitary divisor sum function `\sigma^*(n)`. -/
def unitaryDivisorList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => isUnitaryDivisorBool d n)

def sigmaStar (n : Nat) : Nat :=
  listSum (unitaryDivisorList n)

/-- `n` is a unitary perfect number iff `n > 0` and `\sigma^*(n) = 2 * n`. -/
def IsUnitaryPerfect (n : Nat) : Prop :=
  0 < n ∧ sigmaStar n = 2 * n

/-! ## 2. Number-Theoretic GCD & Coprimality Foundations -/

/-- Euclid's Lemma: if `gcd k m = 1` and `k ∣ m * n`, then `k ∣ n`. -/
theorem coprime_dvd_of_dvd_mul_left {k m n : Nat} (hc : Nat.gcd k m = 1) (hd : k ∣ m * n) :
    k ∣ n := by
  have h1 : k ∣ Nat.gcd k (m * n) := Nat.dvd_gcd (Nat.dvd_refl k) hd
  have h2 : Nat.gcd k (m * n) ∣ Nat.gcd k m * Nat.gcd k n := Nat.gcd_mul_dvd_mul_gcd k m n
  rw [hc, Nat.one_mul] at h2
  exact Nat.dvd_trans h1 (Nat.dvd_trans h2 (Nat.gcd_dvd_right k n))

theorem coprime_dvd_of_dvd_mul_right {k m n : Nat} (hc : Nat.gcd k n = 1) (hd : k ∣ m * n) :
    k ∣ m := by
  rw [Nat.mul_comm] at hd
  exact coprime_dvd_of_dvd_mul_left hc hd

theorem coprime_mul_right {k m n : Nat} (hm : Nat.gcd k m = 1) (hn : Nat.gcd k n = 1) :
    Nat.gcd k (m * n) = 1 := by
  have h := Nat.gcd_mul_dvd_mul_gcd k m n
  rw [hm, hn, Nat.one_mul] at h
  exact Nat.eq_one_of_dvd_one h

theorem coprime_mul_left {k m n : Nat} (hk : Nat.gcd k n = 1) (hm : Nat.gcd m n = 1) :
    Nat.gcd (k * m) n = 1 := by
  rw [Nat.gcd_comm]
  apply coprime_mul_right
  · rw [Nat.gcd_comm]; exact hk
  · rw [Nat.gcd_comm]; exact hm

theorem coprime_of_dvd_left {d a b : Nat} (hd : d ∣ a) (hc : Nat.gcd a b = 1) :
    Nat.gcd d b = 1 := by
  have h : Nat.gcd d b ∣ Nat.gcd a b := Nat.gcd_dvd_gcd_of_dvd_left b hd
  rw [hc] at h
  exact Nat.eq_one_of_dvd_one h

theorem coprime_of_dvd_right {a d b : Nat} (hd : d ∣ b) (hc : Nat.gcd a b = 1) :
    Nat.gcd a d = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_of_dvd_left hd (Nat.gcd_comm a b ▸ hc)

theorem coprime_pow_right {a b : Nat} (hc : Nat.gcd a b = 1) : ∀ e : Nat, Nat.gcd a (b ^ e) = 1
  | 0 => Nat.gcd_one_right a
  | e + 1 => by
    rw [Nat.pow_succ]
    exact coprime_mul_right (coprime_pow_right hc e) hc

theorem coprime_pow_left {a b : Nat} (hc : Nat.gcd a b = 1) (e : Nat) : Nat.gcd (a ^ e) b = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_pow_right (Nat.gcd_comm a b ▸ hc) e

theorem prime_dvd_or_coprime {p : Nat} (hp : IsPrime p) (x : Nat) :
    p ∣ x ∨ Nat.gcd p x = 1 := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with h1 | hp_eq
  · exact Or.inr h1
  · exact Or.inl (hp_eq ▸ Nat.gcd_dvd_right p x)

theorem distinct_primes_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases prime_dvd_or_coprime hp q with hdvd | hcop
  · rcases hq.2 p hdvd with rfl | rfl
    · have := hp.1; omega
    · exact absurd rfl hne
  · exact hcop

theorem distinct_prime_pows_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (e1 e2 : Nat) : Nat.gcd (p ^ e1) (q ^ e2) = 1 :=
  coprime_pow_right (coprime_pow_left (distinct_primes_coprime hp hq hne) e1) e2

/-! ## 3. Divisors and Unitary Divisors of Prime Powers -/

theorem prime_pow_pos {p : Nat} (hp : IsPrime p) (e : Nat) : 0 < p ^ e :=
  Nat.pow_pos (by have := hp.1; omega)

/-- Every divisor of `p ^ e` (for prime `p`) is of the form `p ^ k` with `k ≤ e`. -/
theorem dvd_prime_pow {p : Nat} (hp : IsPrime p) :
    ∀ (e d : Nat), d ∣ p ^ e → ∃ k : Nat, k ≤ e ∧ d = p ^ k
  | 0, d, hd => by
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one hd⟩
  | e + 1, d, hd => by
    rcases prime_dvd_or_coprime hp d with hpd | hcop
    · rcases hpd with ⟨c, rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p] at hd
      have hc : c ∣ p ^ e := Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) hd
      rcases dvd_prime_pow hp e c hc with ⟨k, hk, rfl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
    · rw [Nat.pow_succ] at hd
      have hcd : d ∣ p ^ e := coprime_dvd_of_dvd_mul_right (Nat.gcd_comm p d ▸ hcop) hd
      rcases dvd_prime_pow hp e d hcd with ⟨k, hk, hdk⟩
      exact ⟨k, Nat.le_trans hk (Nat.le_succ e), hdk⟩

/-- For prime `p` and `e ≥ 1`, the unitary divisors of `p ^ e` are precisely `1` and `p ^ e`. -/
theorem isUnitaryDivisor_prime_pow_iff {p e d : Nat} (hp : IsPrime p) (he : 1 ≤ e) :
    IsUnitaryDivisor d (p ^ e) ↔ d = 1 ∨ d = p ^ e := by
  constructor
  · rintro ⟨_, hdvd, hcop⟩
    rcases dvd_prime_pow hp e d hdvd with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl rfl
    · by_cases hke : k = e
      · subst hke; exact Or.inr rfl
      · exfalso
        have hdiv : p ^ e / p ^ k = p ^ (e - k) := by
          have hmul : p ^ k * p ^ (e - k) = p ^ e := by
            rw [← Nat.pow_add]; congr 1; omega
          have hpos : 0 < p ^ k := prime_pow_pos hp k
          calc p ^ e / p ^ k = (p ^ k * p ^ (e - k)) / p ^ k := by rw [hmul]
            _ = p ^ (e - k) := Nat.mul_div_right (p ^ (e - k)) hpos
        rw [hdiv] at hcop
        have hp_left : p ∣ p ^ k := by
          rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k', rfl⟩
          rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ k')
        have hp_right : p ∣ p ^ (e - k) := by
          have hne : e - k ≠ 0 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨m', hm'⟩
          rw [hm', Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ m')
        have hp_gcd : p ∣ Nat.gcd (p ^ k) (p ^ (e - k)) := Nat.dvd_gcd hp_left hp_right
        rw [hcop] at hp_gcd
        have hp1 := Nat.eq_one_of_dvd_one hp_gcd
        have := hp.1; omega
  · rintro (rfl | rfl)
    · refine ⟨by omega, Nat.one_dvd _, ?_⟩
      simp
    · have hpos : 0 < p ^ e := prime_pow_pos hp e
      refine ⟨hpos, Nat.dvd_refl _, ?_⟩
      rw [Nat.div_self hpos]
      exact Nat.gcd_one_right (p ^ e)

/-! ## 4. Self-Contained `NoDup` List Sum Invariance -/

def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def removeFirst (z : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = z then ys else y :: removeFirst z ys

theorem listSum_removeFirst {z : Nat} :
    ∀ {l : List Nat}, z ∈ l → listSum l = z + listSum (removeFirst z l)
  | [], hz => by contradiction
  | y :: ys, hz => by
    simp only [removeFirst]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ite_false, listSum_cons]
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact absurd rfl hyz
      · rw [listSum_removeFirst hmem]; omega

theorem mem_removeFirst_of_ne {z w : Nat} (hne : w ≠ z) :
    ∀ {l : List Nat}, w ∈ removeFirst z l ↔ w ∈ l
  | [] => by simp [removeFirst]
  | y :: ys => by
    simp only [removeFirst]
    by_cases hyz : y = z
    · subst hyz
      simp only [ite_true, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => by
        rcases h with rfl | hm
        · exact absurd rfl hne
        · exact hm⟩
    · simp only [hyz, ite_false, List.mem_cons, mem_removeFirst_of_ne hne]

theorem not_mem_removeFirst_self {z : Nat} :
    ∀ {l : List Nat}, NoDup l → z ∉ removeFirst z l
  | [], _ => by simp [removeFirst]
  | y :: ys, ⟨hy_not, hnd⟩ => by
    simp only [removeFirst]
    by_cases hyz : y = z
    · subst hyz; simpa using hy_not
    · simp only [hyz, ite_false, List.mem_cons, not_or]
      exact ⟨fun h => hyz h.symm, not_mem_removeFirst_self hnd⟩

theorem noDup_removeFirst (z : Nat) : ∀ {l : List Nat}, NoDup l → NoDup (removeFirst z l)
  | [], _ => trivial
  | y :: ys, ⟨hy_not, hnd⟩ => by
    simp only [removeFirst]
    by_cases hyz : y = z
    · simp [hyz, hnd]
    · simp only [hyz, ite_false, NoDup]
      refine ⟨fun hm => hy_not ((mem_removeFirst_of_ne hyz).mp hm), noDup_removeFirst z hnd⟩

theorem listSum_eq_of_noDup_iff :
    ∀ (l1 l2 : List Nat), NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 ↔ x ∈ l2) → listSum l1 = listSum l2
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hiff => by
    have hm : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self y ys)
    contradiction
  | x :: xs, l2, ⟨hx_not, hnd1⟩, hnd2, hiff => by
    have hx_l2 : x ∈ l2 := (hiff x).mp (List.mem_cons_self x xs)
    have hsum2 : listSum l2 = x + listSum (removeFirst x l2) := listSum_removeFirst hx_l2
    have hnd2' : NoDup (removeFirst x l2) := noDup_removeFirst x hnd2
    have hiff' : ∀ w, w ∈ xs ↔ w ∈ removeFirst x l2 := by
      intro w
      by_cases hwx : w = x
      · subst hwx
        exact ⟨fun h => absurd h hx_not, fun h => absurd h (not_mem_removeFirst_self hnd2)⟩
      · rw [mem_removeFirst_of_ne hwx]
        constructor
        · intro hw; exact (hiff w).mp (List.mem_cons_of_mem x hw)
        · intro hw
          rcases List.mem_cons.mp ((hiff w).mpr hw) with rfl | hm
          · exact absurd rfl hwx
          · exact hm
    rw [listSum_cons, hsum2, listSum_eq_of_noDup_iff xs (removeFirst x l2) hnd1 hnd2' hiff']

theorem noDup_append {l1 l2 : List Nat} (h1 : NoDup l1) (h2 : NoDup l2)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) : NoDup (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    rcases h1 with ⟨hx_not, hnd_xs⟩
    change x ∉ (xs ++ l2) ∧ NoDup (xs ++ l2)
    rw [List.mem_append]
    refine ⟨fun h => ?_, ?_⟩
    · rcases h with hxs | hl2
      · exact hx_not hxs
      · exact hdisj x (List.mem_cons_self x xs) hl2
    · exact ih hnd_xs (fun z hz => hdisj z (List.mem_cons_of_mem x hz))

theorem noDup_range (n : Nat) : NoDup (List.range n) := by
  induction n with
  | zero => simp [NoDup]
  | succ m ih =>
    rw [List.range_succ]
    refine noDup_append ih ⟨by simp, trivial⟩ ?_
    intro x hx hmem
    simp at hx hmem
    omega

theorem noDup_filter (p : Nat → Bool) : ∀ {l : List Nat}, NoDup l → NoDup (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx_not, hnd⟩ => by
    simp only [List.filter]
    cases p x with
    | false => exact noDup_filter p hnd
    | true =>
      refine ⟨fun hm => hx_not (List.mem_filter.mp hm).1, noDup_filter p hnd⟩

theorem noDup_map {f : Nat → Nat} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List Nat}, NoDup l → NoDup (l.map f)
  | [], _ => trivial
  | x :: xs, ⟨hx_not, hnd⟩ => by
    simp only [List.map, NoDup, List.mem_map]
    refine ⟨?_, noDup_map hinj hnd⟩
    rintro ⟨y, hy, hfy⟩
    have hxy := hinj y x hfy
    subst hxy
    exact hx_not hy

theorem unitaryDivisorList_noDup (n : Nat) : NoDup (unitaryDivisorList n) :=
  noDup_filter _ (noDup_range (n + 1))

theorem mem_unitaryDivisorList_iff {n d : Nat} (hn : 0 < n) :
    d ∈ unitaryDivisorList n ↔ IsUnitaryDivisor d n := by
  unfold unitaryDivisorList
  rw [List.mem_filter, List.mem_range, isUnitaryDivisorBool_iff]
  constructor
  · exact fun h => h.2
  · intro hd
    have hle : d ≤ n := Nat.le_of_dvd hn hd.2.1
    exact ⟨by omega, hd⟩

/-- Exact formula `\sigma^*(p^e) = p^e + 1` for every prime `p` and `e ≥ 1`. -/
theorem sigmaStar_prime_pow {p e : Nat} (hp : IsPrime p) (he : 1 ≤ e) :
    sigmaStar (p ^ e) = p ^ e + 1 := by
  have hpos : 0 < p ^ e := prime_pow_pos hp e
  have hgt1 : 1 < p ^ e := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨e', rfl⟩
    rw [Nat.pow_succ]
    have hp2 := hp.1
    have hp' : 1 ≤ p ^ e' := prime_pow_pos hp e'
    calc 1 < 1 * 2 := by omega
      _ ≤ p ^ e' * p := Nat.mul_le_mul hp' hp2
  have hnd2 : NoDup [1, p ^ e] := by
    simp [NoDup]; omega
  have hiff : ∀ d, d ∈ unitaryDivisorList (p ^ e) ↔ d ∈ ([1, p ^ e] : List Nat) := by
    intro d
    rw [mem_unitaryDivisorList_iff hpos, isUnitaryDivisor_prime_pow_iff hp he]
    simp
  unfold sigmaStar
  rw [listSum_eq_of_noDup_iff _ [1, p ^ e] (unitaryDivisorList_noDup _) hnd2 hiff]
  simp; omega

/-! ## 5. Unitary Divisor Bijection & Multiplicativity of `sigmaStar` -/

theorem gcd_mul_recover_left {d1 d2 a b : Nat}
    (hd1 : d1 ∣ a) (hd2 : d2 ∣ b) (hab : Nat.gcd a b = 1) :
    Nat.gcd (d1 * d2) a = d1 := by
  have hab_symm : Nat.gcd b a = 1 := Nat.gcd_comm a b ▸ hab
  rcases hd1 with ⟨q1, rfl⟩
  have hcop : Nat.gcd d2 q1 = 1 := by
    have h1 : Nat.gcd d2 (d1 * q1) = 1 := coprime_of_dvd_left hd2 hab_symm
    exact coprime_of_dvd_right (Nat.dvd_mul_left q1 d1) h1
  rw [Nat.gcd_mul_left, hcop, Nat.mul_one]

theorem isUnitaryDivisor_mul_of_coprime {a b d1 d2 : Nat}
    (hab : Nat.gcd a b = 1)
    (hu1 : IsUnitaryDivisor d1 a) (hu2 : IsUnitaryDivisor d2 b) :
    IsUnitaryDivisor (d1 * d2) (a * b) := by
  rcases hu1 with ⟨hp1, ⟨q1, hq1⟩, hc1⟩
  rcases hu2 with ⟨hp2, ⟨q2, hq2⟩, hc2⟩
  have hq1_eq : a / d1 = q1 := by rw [hq1, Nat.mul_div_right q1 hp1]
  have hq2_eq : b / d2 = q2 := by rw [hq2, Nat.mul_div_right q2 hp2]
  rw [hq1_eq] at hc1
  rw [hq2_eq] at hc2
  have hprod_pos : 0 < d1 * d2 := Nat.mul_pos hp1 hp2
  have hdvd : d1 * d2 ∣ a * b := ⟨q1 * q2, by rw [hq1, hq2]; ac_rfl⟩
  have hdiv : (a * b) / (d1 * d2) = q1 * q2 := by
    have hmul : (d1 * d2) * (q1 * q2) = a * b := by rw [hq1, hq2]; ac_rfl
    rw [← hmul, Nat.mul_div_right (q1 * q2) hprod_pos]
  refine ⟨hprod_pos, hdvd, ?_⟩
  rw [hdiv]
  have hd1_q2 : Nat.gcd d1 q2 = 1 :=
    coprime_of_dvd_right ⟨d2, by rw [hq2, Nat.mul_comm]⟩ (coprime_of_dvd_left ⟨q1, hq1⟩ hab)
  have hd2_q1 : Nat.gcd d2 q1 = 1 :=
    coprime_of_dvd_right ⟨d1, by rw [hq1, Nat.mul_comm]⟩ (coprime_of_dvd_left ⟨q2, hq2⟩ (Nat.gcd_comm a b ▸ hab))
  exact coprime_mul_left (coprime_mul_right hc1 hd1_q2) (coprime_mul_right hd2_q1 hc2)

theorem isUnitaryDivisor_split_of_coprime {a b d : Nat}
    (hab : Nat.gcd a b = 1)
    (hud : IsUnitaryDivisor d (a * b)) :
    IsUnitaryDivisor (Nat.gcd d a) a ∧ IsUnitaryDivisor (Nat.gcd d b) b ∧
      d = Nat.gcd d a * Nat.gcd d b := by
  rcases hud with ⟨hd_pos, ⟨q, hq⟩, hcop_dq⟩
  have hq_eq : (a * b) / d = q := by rw [hq, Nat.mul_div_right q hd_pos]
  rw [hq_eq] at hcop_dq
  let d1 := Nat.gcd d a
  let d2 := Nat.gcd d b
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left a hd_pos
  have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left b hd_pos
  have hd1_a : d1 ∣ a := Nat.gcd_dvd_right d a
  have hd2_b : d2 ∣ b := Nat.gcd_dvd_right d b
  have hd12_cop : Nat.gcd d1 d2 = 1 :=
    coprime_of_dvd_right hd2_b (coprime_of_dvd_left hd1_a hab)
  have hd_eq : d = d1 * d2 := by
    apply Nat.dvd_antisymm
    · have h1 : d ∣ Nat.gcd d (a * b) := Nat.dvd_gcd (Nat.dvd_refl d) ⟨q, hq⟩
      exact Nat.dvd_trans h1 (Nat.gcd_mul_dvd_mul_gcd d a b)
    · have hd1_d : d1 ∣ d := Nat.gcd_dvd_left d a
      rcases hd1_d with ⟨r, hr⟩
      have hd2_d : d2 ∣ d1 * r := hr ▸ Nat.gcd_dvd_left d b
      have hd2_r : d2 ∣ r := coprime_dvd_of_dvd_mul_left (Nat.gcd_comm d1 d2 ▸ hd12_cop) hd2_d
      rcases hd2_r with ⟨s, rfl⟩
      exact ⟨s, by rw [hr, Nat.mul_assoc]⟩
  rcases hd1_a with ⟨q1, hq1⟩
  rcases hd2_b with ⟨q2, hq2⟩
  have hq_prod : q = q1 * q2 := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc d * q = a * b := hq.symm
      _ = (d1 * q1) * (d2 * q2) := by rw [hq1, hq2]
      _ = (d1 * d2) * (q1 * q2) := by ac_rfl
      _ = d * (q1 * q2) := by rw [← hd_eq]
  have hdiv1 : a / d1 = q1 := by rw [hq1, Nat.mul_div_right q1 hd1_pos]
  have hdiv2 : b / d2 = q2 := by rw [hq2, Nat.mul_div_right q2 hd2_pos]
  have hc1 : Nat.gcd d1 (a / d1) = 1 := by
    rw [hdiv1]
    exact coprime_of_dvd_right ⟨q2, hq_prod⟩ (coprime_of_dvd_left ⟨d2, hd_eq⟩ hcop_dq)
  have hc2 : Nat.gcd d2 (b / d2) = 1 := by
    rw [hdiv2]
    exact coprime_of_dvd_right ⟨q1, by rw [hq_prod, Nat.mul_comm]⟩
      (coprime_of_dvd_left ⟨d1, by rw [hd_eq, Nat.mul_comm]⟩ hcop_dq)
  exact ⟨⟨hd1_pos, ⟨q1, hq1⟩, hc1⟩, ⟨hd2_pos, ⟨q2, hq2⟩, hc2⟩, hd_eq⟩

def mulList : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, l2 => (l2.map (fun y => x * y)) ++ mulList xs l2

theorem listSum_map_mul (x : Nat) : ∀ l : List Nat, listSum (l.map (fun y => x * y)) = x * listSum l
  | [] => by simp
  | y :: ys => by simp [listSum_map_mul x ys, Nat.mul_add]

theorem listSum_mulList : ∀ (l1 l2 : List Nat), listSum (mulList l1 l2) = listSum l1 * listSum l2
  | [], _ => by simp [mulList]
  | x :: xs, l2 => by
    simp only [mulList, listSum_cons, listSum_append, listSum_map_mul, listSum_mulList xs l2]
    rw [Nat.add_mul]

theorem mem_mulList_iff {l1 l2 : List Nat} {z : Nat} :
    z ∈ mulList l1 l2 ↔ ∃ x ∈ l1, ∃ y ∈ l2, x * y = z := by
  induction l1 with
  | nil => simp [mulList]
  | cons x xs ih =>
    simp only [mulList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x', hx', y, hy, rfl⟩)
      · exact ⟨x, List.mem_cons_self x xs, y, hy, rfl⟩
      · exact ⟨x', List.mem_cons_of_mem x hx', y, hy, rfl⟩
    · rintro ⟨x', hx', y, hy, rfl⟩
      rcases List.mem_cons.mp hx' with rfl | hmem
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x', hmem, y, hy, rfl⟩

theorem mulList_noDup_of_coprime {a b : Nat} {l1 l2 : List Nat}
    (hab : Nat.gcd a b = 1)
    (hl1_pos : ∀ x ∈ l1, 0 < x ∧ x ∣ a)
    (hl2_dvd : ∀ y ∈ l2, y ∣ b)
    (hnd1 : NoDup l1) (hnd2 : NoDup l2) :
    NoDup (mulList l1 l2) := by
  induction l1 with
  | nil => simp [mulList, NoDup]
  | cons x xs ih =>
    rcases hnd1 with ⟨hx_not, hnd_xs⟩
    have hx_info := hl1_pos x (List.mem_cons_self x xs)
    have hxs_pos : ∀ x' ∈ xs, 0 < x' ∧ x' ∣ a :=
      fun x' hx' => hl1_pos x' (List.mem_cons_of_mem x hx')
    rw [mulList]
    refine noDup_append ?_ (ih hxs_pos hnd_xs) ?_
    · exact noDup_map (fun y1 y2 heq => Nat.eq_of_mul_eq_mul_left hx_info.1 heq) hnd2
    · intro u hu hv
      rcases List.mem_map.mp hu with ⟨y, hy, hy_eq⟩
      rcases mem_mulList_iff.mp hv with ⟨x', hx', y', hy', hy'_eq⟩
      have hprod_eq : x * y = x' * y' := hy_eq.trans hy'_eq.symm
      have hg1 : Nat.gcd (x * y) a = x := gcd_mul_recover_left hx_info.2 (hl2_dvd y hy) hab
      have hg2 : Nat.gcd (x' * y') a = x' := gcd_mul_recover_left (hxs_pos x' hx').2 (hl2_dvd y' hy') hab
      rw [hprod_eq] at hg1
      have hxx' : x = x' := hg1.symm.trans hg2
      subst hxx'
      exact hx_not hx'

/-- **Multiplicativity of `\sigma^*`**: For all `a, b > 0` with `gcd(a, b) = 1`,
    `\sigma^*(a * b) = \sigma^*(a) * \sigma^*(b)`. -/
theorem sigmaStar_mul_coprime {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hab : Nat.gcd a b = 1) :
    sigmaStar (a * b) = sigmaStar a * sigmaStar b := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  let L := mulList (unitaryDivisorList a) (unitaryDivisorList b)
  have hndL : NoDup L := by
    apply mulList_noDup_of_coprime hab
    · intro x hx
      have hux := (mem_unitaryDivisorList_iff ha).mp hx
      exact ⟨hux.1, hux.2.1⟩
    · intro y hy
      exact ((mem_unitaryDivisorList_iff hb).mp hy).2.1
    · exact unitaryDivisorList_noDup a
    · exact unitaryDivisorList_noDup b
  have hiff : ∀ d, d ∈ unitaryDivisorList (a * b) ↔ d ∈ L := by
    intro d
    rw [mem_unitaryDivisorList_iff hab_pos, mem_mulList_iff]
    constructor
    · intro hud
      rcases isUnitaryDivisor_split_of_coprime hab hud with ⟨hu1, hu2, hd_eq⟩
      exact ⟨Nat.gcd d a, (mem_unitaryDivisorList_iff ha).mpr hu1,
             Nat.gcd d b, (mem_unitaryDivisorList_iff hb).mpr hu2, hd_eq.symm⟩
    · rintro ⟨d1, hd1, d2, hd2, rfl⟩
      exact isUnitaryDivisor_mul_of_coprime hab
        ((mem_unitaryDivisorList_iff ha).mp hd1)
        ((mem_unitaryDivisorList_iff hb).mp hd2)
  unfold sigmaStar
  rw [listSum_eq_of_noDup_iff _ L (unitaryDivisorList_noDup _) hndL hiff]
  exact listSum_mulList (unitaryDivisorList a) (unitaryDivisorList b)

/-! ## 6. Factored Prime-Power Evaluator & Formal Proof of All 5 Known UPNs -/

def evalNum : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => (p ^ e) * evalNum rest

def evalSigma : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => (p ^ e + 1) * evalSigma rest

def validPrimePowList : List (Nat × Nat) → Bool
  | [] => true
  | (p, e) :: rest =>
    checkPrimeBool p && decide (1 ≤ e) && (rest.all fun pe => pe.1 != p) && validPrimePowList rest

theorem evalNum_pos : ∀ (f : List (Nat × Nat)), validPrimePowList f = true → 0 < evalNum f
  | [], _ => by simp [evalNum]
  | (p, e) :: rest, hv => by
    simp only [validPrimePowList, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hp : IsPrime p := isPrime_of_checkPrimeBool hv.1.1.1
    exact Nat.mul_pos (prime_pow_pos hp e) (evalNum_pos rest hv.2)

theorem coprime_primePow_evalNum {p e : Nat} (hp : IsPrime p) :
    ∀ (rest : List (Nat × Nat)),
      validPrimePowList rest = true →
      (rest.all fun pe => pe.1 != p) = true →
      Nat.gcd (p ^ e) (evalNum rest) = 1
  | [], _, _ => Nat.gcd_one_right _
  | (q, f) :: tail, hv, hall => by
    simp only [validPrimePowList, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hall
    have hq : IsPrime q := isPrime_of_checkPrimeBool hv.1.1.1
    have hcop_head : Nat.gcd (p ^ e) (q ^ f) = 1 :=
      distinct_prime_pows_coprime hp hq hall.1.symm e f
    have hcop_tail : Nat.gcd (p ^ e) (evalNum tail) = 1 :=
      coprime_primePow_evalNum hp tail hv.2 hall.2
    exact coprime_mul_right hcop_head hcop_tail

theorem sigmaStar_one : sigmaStar 1 = 1 := by decide

/-- Master Certification Lemma: For any validated prime-power list `f`,
    `sigmaStar (evalNum f) = evalSigma f`. -/
theorem sigmaStar_evalNum :
    ∀ (f : List (Nat × Nat)), validPrimePowList f = true → sigmaStar (evalNum f) = evalSigma f
  | [], _ => sigmaStar_one
  | (p, e) :: rest, hv => by
    simp only [validPrimePowList, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hp : IsPrime p := isPrime_of_checkPrimeBool hv.1.1.1
    have he : 1 ≤ e := hv.1.1.2
    have hpos_pe : 0 < p ^ e := prime_pow_pos hp e
    have hpos_rest : 0 < evalNum rest := evalNum_pos rest hv.2
    have hcop : Nat.gcd (p ^ e) (evalNum rest) = 1 :=
      coprime_primePow_evalNum hp rest hv.2 hv.1.2
    simp only [evalNum, evalSigma]
    rw [sigmaStar_mul_coprime hpos_pe hpos_rest hcop,
        sigmaStar_prime_pow hp he,
        sigmaStar_evalNum rest hv.2]

/-- General UPN certification from prime-power factorization. -/
theorem certify_upn (n : Nat) (f : List (Nat × Nat))
    (hvalid : validPrimePowList f = true)
    (heq_n : evalNum f = n)
    (heq_sig : evalSigma f = 2 * n) :
    IsUnitaryPerfect n := by
  subst heq_n
  refine ⟨evalNum_pos f hvalid, ?_⟩
  rw [sigmaStar_evalNum f hvalid, heq_sig]

/-- 1st Unitary Perfect Number: `6 = 2 * 3`. -/
theorem upn_1_is_6 : IsUnitaryPerfect 6 :=
  certify_upn 6 [(2, 1), (3, 1)] (by decide) (by decide) (by decide)

/-- 2nd Unitary Perfect Number: `60 = 2^2 * 3 * 5`. -/
theorem upn_2_is_60 : IsUnitaryPerfect 60 :=
  certify_upn 60 [(2, 2), (3, 1), (5, 1)] (by decide) (by decide) (by decide)

/-- 3rd Unitary Perfect Number: `90 = 2 * 3^2 * 5`. -/
theorem upn_3_is_90 : IsUnitaryPerfect 90 :=
  certify_upn 90 [(2, 1), (3, 2), (5, 1)] (by decide) (by decide) (by decide)

/-- 4th Unitary Perfect Number: `87360 = 2^6 * 3 * 5 * 7 * 13`. -/
theorem upn_4_is_87360 : IsUnitaryPerfect 87360 :=
  certify_upn 87360 [(2, 6), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide) (by decide) (by decide)

/-- 5th Unitary Perfect Number (Wall, 1969):
    `N_5 = 146361946186458562560000 = 2^18 * 3 * 5^4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313`. -/
def N5 : Nat := 146361946186458562560000

def N5_factors : List (Nat × Nat) :=
  [(2, 18), (3, 1), (5, 4), (7, 1), (11, 1), (13, 1),
   (19, 1), (37, 1), (79, 1), (109, 1), (157, 1), (313, 1)]

set_option maxRecDepth 4096 in
theorem upn_5_is_N5 : IsUnitaryPerfect N5 :=
  certify_upn N5 N5_factors (by decide) (by decide) (by decide)

end Omega1052
