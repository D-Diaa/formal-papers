module

public import PaperLib.GroupTheory.Equations.RingReduction

import Mathlib.FieldTheory.Finite.Basic

/-!
# Denef's Power-Divisibility Relation and Undecidability over `ℤ`

Develops Denef's signed `p`-power divisibility relation `Int.IsPowDvd p x y` (`x |^p y`, meaning
`y = ± x * p ^ r` for some `r : ℕ`) on the integers, constructs the canonical single-generator
family `Multiplicative.intGenerators` and relational specification `denefPredSpec p` (encoding
ordinary divisibility `x ∣ y` together with `Int.IsPowDvd p x y` on `Multiplicative ℤ`), proves the
elementary positive-existential characterizations of positive `p ^ 3`-powers, exponent doubling,
squaring, and multiplication for every base `1 < p`, and deduces positive-existential
interpretability of the ring `ℤ` and undecidability of the Diophantine problem
`DP(ℤ, |, |^p)` (**Denef's Theorem**, 1978).

## Main declarations

- **Signed power-divisibility (`|^p`) on `ℤ`**: `Int.IsPowDvd`, `Int.isPowDvd_def`,
  `Int.isPowDvd_iff`, `Int.isPowDvd_refl`, `Int.isPowDvd_neg_left`, `Int.isPowDvd_neg_right`,
  `Int.zero_isPowDvd_iff`, `Int.isPowDvd_zero_iff`, `Int.isPowDvd_one_iff`,
  `Int.isPowDvd_two_three_neg_twelve`, `Int.not_isPowDvd_two_two_six`.
- **Canonical generators & Denef relation specification**: `Multiplicative.intGenerators`,
  `Multiplicative.intGenerators_def`, `Multiplicative.val_intGenerators`, `denefPredSpec`,
  `denefPredSpec_def`, `length_denefPredSpec`.
- **Arithmetic characterizations of powers, squaring, and multiplication (`1 < p`)**:
  `Int.isPowDvd_one_and_pow_three_sub_one_dvd_iff`, `Int.isPowDvd_pow_add_one_iff`,
  `Int.eq_sq_iff_exists_isPowDvd`, `Int.mul_eq_iff_exists_sq`.
- **PE-definability, PE-interpretability of `ℤ`, and Denef's undecidability theorem**:
  `isPEDefinableIn_sq_denefPredSpec`, `isPEDefinableIn_mul_denefPredSpec`,
  `isPEInterpretableRing_int_denefPredSpec`, `not_isDecidableDP_int_denefPredSpec`,
  `not_isDecidableDP_int_denefPredSpec_of_prime`, `not_isDecidableDP_denefPredSpec_of_generators`.
-/

@[expose] public section

/-! ### 1. Signed Power-Divisibility Relation `|^p` on `ℤ` -/

namespace Int

/-- Denef's signed power-divisibility relation `x |^p y` on `ℤ`: `y = ± x * p ^ r` for some natural
exponent `r : ℕ`. -/
def IsPowDvd (p x y : ℤ) : Prop :=
  ∃ r : ℕ, y = x * p ^ r ∨ y = -(x * p ^ r)

/-- Definitional unfolding of `Int.IsPowDvd`. -/
theorem isPowDvd_def (p x y : ℤ) :
    IsPowDvd p x y = (∃ r : ℕ, y = x * p ^ r ∨ y = -(x * p ^ r)) := rfl

@[simp, grind =]
theorem isPowDvd_iff (p x y : ℤ) :
    IsPowDvd p x y ↔ ∃ r : ℕ, y = x * p ^ r ∨ y = -(x * p ^ r) := Iff.rfl

/-- Reflexivity of `Int.IsPowDvd` at exponent `r = 0`. -/
theorem isPowDvd_refl (p x : ℤ) : IsPowDvd p x x :=
  ⟨0, Or.inl (by simp)⟩

/-- Negating the left argument preserves `Int.IsPowDvd`. -/
theorem isPowDvd_neg_left (p x y : ℤ) : IsPowDvd p (-x) y ↔ IsPowDvd p x y := by
  simp only [isPowDvd_iff, neg_mul, neg_neg]
  exact exists_congr fun _ ↦ or_comm

/-- Negating the right argument preserves `Int.IsPowDvd`. -/
theorem isPowDvd_neg_right (p x y : ℤ) : IsPowDvd p x (-y) ↔ IsPowDvd p x y := by
  simp only [isPowDvd_iff]
  refine exists_congr fun r ↦ ?_
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> omega

/-- `0` power-divides `y` with base `p` if and only if `y = 0`. -/
theorem zero_isPowDvd_iff (p y : ℤ) : IsPowDvd p 0 y ↔ y = 0 := by
  simp

/-- For a nonzero base `p ≠ 0`, `x` power-divides `0` if and only if `x = 0`. -/
theorem isPowDvd_zero_iff {p : ℤ} (hp : p ≠ 0) (x : ℤ) : IsPowDvd p x 0 ↔ x = 0 := by
  simp only [isPowDvd_iff]
  constructor
  · rintro ⟨r, h | h⟩
    · exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero r hp)
    · have h0 : x * p ^ r = 0 := by omega
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero r hp)
  · rintro rfl
    exact ⟨0, Or.inl (by simp)⟩

/-- At base `p = 1`, `Int.IsPowDvd 1 x y` holds if and only if `y = x` or `y = -x`. -/
theorem isPowDvd_one_iff (x y : ℤ) : IsPowDvd 1 x y ↔ y = x ∨ y = -x := by
  simp

/-- Positive benchmark check: `3` power-divides `-12 = -(3 * 2 ^ 2)` at base `2`. -/
theorem isPowDvd_two_three_neg_twelve : IsPowDvd 2 3 (-12) :=
  ⟨2, Or.inr (by norm_num)⟩

/-- Negative benchmark check: `2` does not `2`-power-divide `6`. -/
theorem not_isPowDvd_two_two_six : ¬ IsPowDvd 2 2 6 := by
  rintro ⟨r, h⟩
  rcases r with _ | _ | r
  · omega
  · omega
  · have hpow : (4 : ℤ) ≤ 2 ^ (r + 2) := by
      have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by omega)
      have h2 : (2 : ℤ) ^ (r + 2) = 4 * 2 ^ r := by ring
      omega
    omega

end Int

/-! ### 2. Canonical Generators and Denef Relation Specification on `Multiplicative ℤ` -/

namespace Multiplicative

/-- Canonical single-generator family of `Multiplicative ℤ` sending `()` to `ofAdd 1`. -/
def intGenerators : Group.Generators (Multiplicative ℤ) Unit where
  val _ := ofAdd 1
  closure_eq_top := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (ofAdd (1 : ℤ)) ^ toAdd x := by simp [← ofAdd_zsmul]
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self ())) _

/-- Definitional unfolding of `Multiplicative.intGenerators.val`. -/
theorem intGenerators_def : intGenerators.val = fun _ ↦ ofAdd 1 := rfl

@[simp, grind =]
theorem val_intGenerators (u : Unit) : intGenerators.val u = ofAdd 1 := rfl

end Multiplicative

/-- Denef's relational specification on the additive group of integers `Multiplicative ℤ`:
ordinary integer divisibility `x ∣ y` at index `0` and signed `p`-power divisibility
`Int.IsPowDvd p x y` at index `1`. -/
def denefPredSpec (p : ℤ) : List (RelSpec (Multiplicative ℤ)) :=
  [⟨2, fun v ↦ Multiplicative.toAdd (v 0) ∣ Multiplicative.toAdd (v 1)⟩,
   ⟨2, fun v ↦ Int.IsPowDvd p (Multiplicative.toAdd (v 0)) (Multiplicative.toAdd (v 1))⟩]

/-- Definitional unfolding of `denefPredSpec`. -/
theorem denefPredSpec_def (p : ℤ) :
    denefPredSpec p =
      [⟨2, fun v ↦ Multiplicative.toAdd (v 0) ∣ Multiplicative.toAdd (v 1)⟩,
       ⟨2, fun v ↦
         Int.IsPowDvd p (Multiplicative.toAdd (v 0)) (Multiplicative.toAdd (v 1))⟩] := rfl

@[simp]
theorem length_denefPredSpec (p : ℤ) : (denefPredSpec p).length = 2 := rfl

/-! ### 3. Arithmetic Characterizations of Positive Powers, Squaring, and Multiplication -/

namespace Int

private lemma not_dvd_pow_add_one {p : ℤ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ¬ p ∣ (p ^ m + 1) := by
  intro hdvd
  have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
  have h1 : p ∣ 1 := by
    have hsub : p ∣ (p ^ m + 1 - p ^ m) := dvd_sub hdvd hpm
    simpa using hsub
  have hle : p ≤ 1 := Int.le_of_dvd zero_lt_one h1
  omega

private lemma eq_of_pow_mul_eq_pow_mul {p u v : ℤ} (hp : 1 < p) {a b : ℕ}
    (h : p ^ a * u = p ^ b * v) (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) : a = b ∧ u = v := by
  have hp0 : p ≠ 0 := by omega
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have h' : p ^ a * u = p ^ a * (p * (p ^ k * v)) := by
      rw [h]; ring
    have hu' : u = p * (p ^ k * v) := mul_left_cancel₀ (pow_ne_zero a hp0) h'
    exact False.elim (hu ⟨p ^ k * v, hu'⟩)
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a hp0) h⟩
  · obtain ⟨k, rfl⟩ : ∃ k, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    have h' : p ^ b * v = p ^ b * (p * (p ^ k * u)) := by
      rw [← h]; ring
    have hv' : v = p * (p ^ k * u) := mul_left_cancel₀ (pow_ne_zero b hp0) h'
    exact False.elim (hv ⟨p ^ k * u, hv'⟩)

private lemma pow_right_inj_of_one_lt {p : ℤ} (hp : 1 < p) {a b : ℕ} (h : p ^ a = p ^ b) :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (pow_lt_pow_right₀ hp hab).ne
  · rfl
  · exact absurd h.symm (pow_lt_pow_right₀ hp hba).ne

/-- For any integer base `1 < p`, the conjunction of `1 |^p Q`, `(p ^ 3 - 1) ∣ (Q - 1)`, and
`p ∣ Q` characterizes positive powers `Q = p ^ (3 * k)` (`1 ≤ k`). -/
theorem isPowDvd_one_and_pow_three_sub_one_dvd_iff {p Q : ℤ} (hp : 1 < p) :
    IsPowDvd p 1 Q ∧ (p ^ 3 - 1) ∣ (Q - 1) ∧ p ∣ Q ↔ ∃ k : ℕ, 1 ≤ k ∧ Q = p ^ (3 * k) := by
  constructor
  · rintro ⟨⟨r, hQ⟩, hdvd3, hpQ⟩
    rw [one_mul] at hQ
    let q := r / 3
    let rem := r % 3
    have hr_decomp : r = 3 * q + rem := (Nat.div_add_mod r 3).symm
    have hrem_lt : rem < 3 := Nat.mod_lt r (by omega)
    have hcong : (p ^ 3 - 1) ∣ (p ^ r - p ^ rem) := by
      have h1 : (p ^ 3 - 1) ∣ ((p ^ 3) ^ q - 1) := sub_one_dvd_pow_sub_one (p ^ 3) q
      have h2 : (p ^ 3 - 1) ∣ ((p ^ 3) ^ q - 1) * p ^ rem := dvd_mul_of_dvd_left h1
      have heq : ((p ^ 3) ^ q - 1) * p ^ rem = p ^ r - p ^ rem := by
        rw [hr_decomp, pow_add, pow_mul]; ring
      rwa [heq] at h2
    have hp3 : p ^ 3 = p * p ^ 2 := by ring
    have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hQ with rfl | rfl
    · have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [pow_zero] at hpQ
          exact absurd (Int.le_of_dvd zero_lt_one hpQ) (by omega)
        · exact hr0
      have hdvd_rem : (p ^ 3 - 1) ∣ (p ^ rem - 1) := by
        have hsub := dvd_sub hdvd3 hcong
        have heq : p ^ r - 1 - (p ^ r - p ^ rem) = p ^ rem - 1 := by ring
        rwa [heq] at hsub
      rcases hrem_cases with h0 | h1 | h2
      · refine ⟨q, by omega, ?_⟩
        rw [hr_decomp, h0, add_zero]
      · rw [h1, pow_one] at hdvd_rem
        have hle : p ^ 3 - 1 ≤ p - 1 := Int.le_of_dvd (by omega) hdvd_rem
        nlinarith [hp3]
      · rw [h2] at hdvd_rem
        have hle : p ^ 3 - 1 ≤ p ^ 2 - 1 := Int.le_of_dvd (by nlinarith) hdvd_rem
        nlinarith [hp3]
    · have hdvd_rem : (p ^ 3 - 1) ∣ (p ^ rem + 1) := by
        have hsum := dvd_add hdvd3 hcong
        have heq : -p ^ r - 1 + (p ^ r - p ^ rem) = -(p ^ rem + 1) := by ring
        rw [heq, dvd_neg] at hsum
        exact hsum
      have hpos : 0 < p ^ rem + 1 := by
        have : 0 < p ^ rem := pow_pos (by omega) rem
        omega
      have hle : p ^ 3 - 1 ≤ p ^ rem + 1 := Int.le_of_dvd hpos hdvd_rem
      rcases hrem_cases with h0 | h1 | h2
      · rw [h0, pow_zero] at hle; nlinarith [hp3]
      · rw [h1, pow_one] at hle; nlinarith [hp3]
      · rw [h2] at hle; nlinarith [hp3]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨3 * k, Or.inl (by simp)⟩, ?_, dvd_pow_self p (by omega)⟩
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one (p ^ 3) k

/-- For `1 < p`, `3 ≤ r`, and `1 ≤ s`, `(p ^ r + 1) |^p (p ^ s + p ^ r)` holds if and only if
`s = 2 * r`. -/
theorem isPowDvd_pow_add_one_iff {p : ℤ} (hp : 1 < p) {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    IsPowDvd p (p ^ r + 1) (p ^ s + p ^ r) ↔ s = 2 * r := by
  constructor
  · rintro ⟨t, ht⟩
    have hps : 0 < p ^ s := pow_pos (by omega) s
    have hpr : 0 < p ^ r := pow_pos (by omega) r
    have hpt : 0 < p ^ t := pow_pos (by omega) t
    have heq : p ^ s + p ^ r = (p ^ r + 1) * p ^ t := by
      rcases ht with h | h
      · exact h
      · exfalso; nlinarith
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · have hfac : p ^ r * (p ^ (s - r) + 1) = p ^ t * (p ^ r + 1) := by
        have hsr' : s = r + (s - r) := by omega
        calc
          p ^ r * (p ^ (s - r) + 1) = p ^ (r + (s - r)) + p ^ r := by rw [pow_add]; ring
          _ = p ^ s + p ^ r := by rw [← hsr']
          _ = p ^ t * (p ^ r + 1) := by rw [heq]; ring
      obtain ⟨_, hu⟩ := eq_of_pow_mul_eq_pow_mul hp hfac
        (not_dvd_pow_add_one hp (by omega)) (not_dvd_pow_add_one hp (by omega))
      have hpow_eq : p ^ (s - r) = p ^ r := by linarith
      have hsr_eq : s - r = r := pow_right_inj_of_one_lt hp hpow_eq
      omega
    · exfalso
      have hpr8 : 8 ≤ p ^ r := by
        calc
          (8 : ℤ) = 2 ^ 3 := by norm_num
          _ ≤ p ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
          _ ≤ p ^ r := pow_le_pow_right₀ (by omega) hr
      rcases le_or_gt r t with hrt | htr
      · have hpt_ge : p ^ r ≤ p ^ t := pow_le_pow_right₀ (by omega) hrt
        nlinarith
      · have hfac : p ^ t * (2 * p ^ (r - t)) = p ^ t * (p ^ r + 1) := by
          have hrt' : r = t + (r - t) := by omega
          calc
            p ^ t * (2 * p ^ (r - t)) = 2 * p ^ (t + (r - t)) := by rw [pow_add]; ring
            _ = p ^ r + p ^ r := by rw [← hrt']; ring
            _ = p ^ t * (p ^ r + 1) := by rw [heq]; ring
        have hcancel : 2 * p ^ (r - t) = p ^ r + 1 :=
          mul_left_cancel₀ (pow_ne_zero t (by omega)) hfac
        have hdvd : p ∣ (p ^ r + 1) := by
          rw [← hcancel]
          have hne : r - t ≠ 0 := by omega
          exact dvd_mul_of_dvd_right (dvd_pow_self p hne)
        exact not_dvd_pow_add_one hp (by omega) hdvd
    · exfalso
      have hfac : p ^ s * (p ^ (r - s) + 1) = p ^ t * (p ^ r + 1) := by
        have hrs' : r = s + (r - s) := by omega
        calc
          p ^ s * (p ^ (r - s) + 1) = p ^ s + p ^ (s + (r - s)) := by rw [pow_add]; ring
          _ = p ^ s + p ^ r := by rw [← hrs']
          _ = p ^ t * (p ^ r + 1) := by rw [heq]; ring
      obtain ⟨_, hu⟩ := eq_of_pow_mul_eq_pow_mul hp hfac
        (not_dvd_pow_add_one hp (by omega)) (not_dvd_pow_add_one hp (by omega))
      have hpow_eq : p ^ (r - s) = p ^ r := by linarith
      have hrs_eq : r - s = r := pow_right_inj_of_one_lt hp hpow_eq
      omega
  · rintro rfl
    refine ⟨r, Or.inl ?_⟩
    rw [two_mul, pow_add]; ring

private lemma two_mul_abs_le_of_mul_add_one_dvd {p z Q : ℤ} (hp : 1 < p) (hQ : 8 ≤ Q)
    (hdvd : (p * z + 1) ∣ (Q - 1)) : 2 * |z| ≤ Q := by
  have hbounds : -(Q - 1) ≤ p * z + 1 ∧ p * z + 1 ≤ Q - 1 := by
    rcases le_or_gt 0 (p * z + 1) with hpz0 | hpz0
    · have hhigh : p * z + 1 ≤ Q - 1 := Int.le_of_dvd (by omega) hdvd
      omega
    · have hlow : -(p * z + 1) ≤ Q - 1 := Int.le_of_dvd (by omega) (neg_dvd.mpr hdvd)
      omega
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have hpz : 2 * z ≤ p * z := mul_le_mul_of_nonneg_right (by omega) hz
    omega
  · rw [abs_of_neg hz]
    have hpz : 2 * (-z) ≤ p * (-z) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith

/-- Positive-existential characterization of the squaring graph `y = x ^ 2` over `ℤ` in terms of
divisibility and `p`-power divisibility (`1 < p`). -/
theorem eq_sq_iff_exists_isPowDvd {p : ℤ} (hp : 1 < p) (x y : ℤ) :
    y = x ^ 2 ↔
      ∃ Q S T : ℤ,
        (IsPowDvd p 1 Q ∧ (p ^ 3 - 1) ∣ (Q - 1) ∧ p ∣ Q) ∧
        (IsPowDvd p 1 S ∧ (p ^ 3 - 1) ∣ (S - 1) ∧ p ∣ S ∧ IsPowDvd p (Q + 1) (S + Q)) ∧
        (IsPowDvd p 1 T ∧ (p ^ 3 - 1) ∣ (T - 1) ∧ p ∣ T ∧ IsPowDvd p (S + 1) (T + S)) ∧
        ((p * x + 1) ∣ (Q - 1) ∧ (p * y + 1) ∣ (Q - 1)) ∧
        (S - x) ∣ (T - y) := by
  constructor
  · rintro rfl
    have hpx_ne : p * x + 1 ≠ 0 := by
      intro h0
      have hdvd1 : p ∣ 1 := ⟨-x, by linarith⟩
      have := Int.le_of_dvd zero_lt_one hdvd1
      omega
    have hpy_ne : p * x ^ 2 + 1 ≠ 0 := by
      intro h0
      have hdvd1 : p ∣ 1 := ⟨-(x ^ 2), by linarith⟩
      have := Int.le_of_dvd zero_lt_one hdvd1
      omega
    let M : ℤ := (p * x + 1) * (p * x ^ 2 + 1)
    let m : ℕ := M.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero hpx_ne hpy_ne)
    have hp_cast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hcop : Nat.Coprime p.toNat m := by
      let d := Nat.gcd p.toNat m
      change d = 1
      have hd_p : (d : ℤ) ∣ p := by
        rw [← hp_cast]
        exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left p.toNat m)
      have hd_M : (d : ℤ) ∣ M := by
        have hd_m : (d : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p.toNat m)
        exact dvd_natAbs.mp hd_m
      have hd_one : (d : ℤ) ∣ 1 := by
        have hM_eq : 1 = M - p * (p * x * x ^ 2 + x + x ^ 2) := by
          dsimp only [M]; ring
        rw [hM_eq]
        exact dvd_sub hd_M (dvd_mul_of_dvd_left hd_p)
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd_one)
    let k : ℕ := m.totient
    have hk : 1 ≤ k := Nat.totient_pos.mpr hm_pos
    have hmod : p.toNat ^ k ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
    have h1le : 1 ≤ p.toNat ^ k := Nat.one_le_pow k p.toNat (by omega)
    have hm_dvd_pk : (m : ℤ) ∣ (p ^ k - 1) := by
      have hnat : m ∣ (p.toNat ^ k - 1) := (Nat.modEq_iff_dvd' h1le).mp hmod.symm
      have hint : (m : ℤ) ∣ ((p.toNat ^ k - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hnat
      rwa [Int.ofNat_sub h1le, Nat.cast_pow, hp_cast, Nat.cast_one] at hint
    have hM_dvd_Q : M ∣ (p ^ (3 * k) - 1) := by
      have hM_m : M ∣ (m : ℤ) := dvd_natAbs.mpr dvd_rfl
      have hpk_Q : (p ^ k - 1) ∣ (p ^ (3 * k) - 1) := by
        rw [mul_comm 3 k, pow_mul]
        exact sub_one_dvd_pow_sub_one (p ^ k) 3
      exact hM_m.trans (hm_dvd_pk.trans hpk_Q)
    let Q : ℤ := p ^ (3 * k)
    let S : ℤ := p ^ (3 * (2 * k))
    let T : ℤ := p ^ (3 * (4 * k))
    have hSQ : S = Q ^ 2 := by
      dsimp only [S, Q]; rw [show 3 * (2 * k) = 3 * k * 2 by omega, pow_mul]
    have hTS : T = S ^ 2 := by
      dsimp only [T, S]; rw [show 3 * (4 * k) = 3 * (2 * k) * 2 by omega, pow_mul]
    refine ⟨Q, S, T,
      (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mpr ⟨k, hk, rfl⟩,
      ?_, ?_,
      ⟨(dvd_mul_right _ _).trans hM_dvd_Q, (dvd_mul_left _ _).trans hM_dvd_Q⟩,
      ⟨S + x, by rw [hTS]; ring⟩⟩
    · obtain ⟨hS1, hS2, hS3⟩ :=
        (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mpr ⟨2 * k, by omega, rfl⟩
      exact ⟨hS1, hS2, hS3,
        (isPowDvd_pow_add_one_iff hp (by omega) (by omega)).mpr (by omega)⟩
    · obtain ⟨hT1, hT2, hT3⟩ :=
        (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mpr ⟨4 * k, by omega, rfl⟩
      exact ⟨hT1, hT2, hT3,
        (isPowDvd_pow_add_one_iff hp (by omega) (by omega)).mpr (by omega)⟩
  · rintro ⟨Q, S, T, hQ, ⟨hS1, hS2, hS3, hSQ_pow⟩, ⟨hT1, hT2, hT3, hTS_pow⟩, ⟨hxQ, hyQ⟩, hSTxy⟩
    obtain ⟨k₁, hk₁, rfl⟩ := (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mp hQ
    obtain ⟨k₂, hk₂, rfl⟩ :=
      (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mp ⟨hS1, hS2, hS3⟩
    obtain ⟨k₃, hk₃, rfl⟩ :=
      (isPowDvd_one_and_pow_three_sub_one_dvd_iff hp).mp ⟨hT1, hT2, hT3⟩
    have hk₂_eq : 3 * k₂ = 2 * (3 * k₁) :=
      (isPowDvd_pow_add_one_iff hp (by omega) (by omega)).mp hSQ_pow
    have hk₃_eq : 3 * k₃ = 2 * (3 * k₂) :=
      (isPowDvd_pow_add_one_iff hp (by omega) (by omega)).mp hTS_pow
    set Q₀ : ℤ := p ^ (3 * k₁)
    set S₀ : ℤ := p ^ (3 * k₂)
    set T₀ : ℤ := p ^ (3 * k₃)
    have hS_sq : S₀ = Q₀ ^ 2 := by
      dsimp only [S₀, Q₀]; rw [hk₂_eq, mul_comm 2 (3 * k₁), pow_mul]
    have hT_sq : T₀ = S₀ ^ 2 := by
      dsimp only [T₀, S₀]; rw [hk₃_eq, mul_comm 2 (3 * k₂), pow_mul]
    have hQ8 : 8 ≤ Q₀ := by
      calc
        (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
        _ ≤ p ^ (3 * k₁) := pow_le_pow_right₀ (by omega) (by omega)
    have hx_bound : 2 * |x| ≤ Q₀ := two_mul_abs_le_of_mul_add_one_dvd hp hQ8 hxQ
    have hy_bound : 2 * |y| ≤ Q₀ := two_mul_abs_le_of_mul_add_one_dvd hp hQ8 hyQ
    have h4x2 : 4 * x ^ 2 ≤ S₀ := by
      nlinarith [abs_nonneg x, sq_abs x, hS_sq]
    have h8Q : 8 * Q₀ ≤ S₀ := by nlinarith [hS_sq]
    have h16x : 16 * |x| ≤ S₀ := by linarith
    have h16y : 16 * |y| ≤ S₀ := by linarith
    have hS64 : 64 ≤ S₀ := by nlinarith
    have hSx_pos : 0 < S₀ - x := by linarith [le_abs_self x]
    have habs_diff : |x ^ 2 - y| ≤ x ^ 2 + |y| := by
      calc
        |x ^ 2 - y| ≤ |x ^ 2| + |y| := abs_sub _ _
        _ = x ^ 2 + |y| := by rw [abs_of_nonneg (sq_nonneg x)]
    have hlt_abs : |x ^ 2 - y| < |S₀ - x| := by
      rw [abs_of_pos hSx_pos]
      have hle_x : x ≤ |x| := le_abs_self x
      linarith
    have hdvd_rem : (S₀ - x) ∣ (x ^ 2 - y) := by
      have hdecomp : T₀ - y = (S₀ - x) * (S₀ + x) + (x ^ 2 - y) := by
        rw [hT_sq]; ring
      rw [hdecomp] at hSTxy
      exact (dvd_add_right (dvd_mul_right (S₀ - x) (S₀ + x))).mp hSTxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_abs : S₀ - x ≤ x ^ 2 - y := Int.le_of_dvd (by omega) hdvd_rem
      rw [abs_of_pos (by omega), abs_of_pos hSx_pos] at hlt_abs
      omega
    · have hle_abs : S₀ - x ≤ -(x ^ 2 - y) := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd_rem)
      rw [abs_of_neg (by omega), abs_of_pos hSx_pos] at hlt_abs
      omega

/-- Positive-existential characterization of integer multiplication `x * y = z` from squaring and
addition via `(x + y) ^ 2 - x ^ 2 - y ^ 2 = 2 * x * y`. -/
theorem mul_eq_iff_exists_sq (x y z : ℤ) :
    x * y = z ↔ ∃ s a b : ℤ, s = (x + y) ^ 2 ∧ a = x ^ 2 ∧ b = y ^ 2 ∧ z + z = s - a - b := by
  constructor
  · rintro rfl
    exact ⟨(x + y) ^ 2, x ^ 2, y ^ 2, rfl, rfl, rfl, by ring⟩
  · rintro ⟨s, a, b, rfl, rfl, rfl, h⟩
    have hid : (x + y) ^ 2 - x ^ 2 - y ^ 2 = x * y + x * y := by ring
    linarith

end Int

/-! ### 4. PE-Interpretability of `ℤ` and Denef's Undecidability Theorem -/

section DenefPEDefinability

private def dVar (v : ℕ) : GroupEqWord Unit :=
  FreeGroup.of (.inr v)

private def dConst (c : ℤ) : GroupEqWord Unit :=
  (FreeGroup.of (.inl ())) ^ c

private lemma toAdd_eval_dVar (σ : ℕ → Multiplicative ℤ) (v : ℕ) :
    Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ (dVar v)) =
      Multiplicative.toAdd (σ v) := by
  simp [dVar]

private lemma toAdd_eval_dConst (σ : ℕ → Multiplicative ℤ) (c : ℤ) :
    Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ (dConst c)) = c := by
  simp [dConst, GroupEqWord.eval_def]

private lemma toAdd_eval_zpow (σ : ℕ → Multiplicative ℤ) (w : GroupEqWord Unit) (c : ℤ) :
    Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ (w ^ c)) =
      c * Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ w) := by
  simp only [GroupEqWord.eval_def, map_zpow, toAdd_zpow, smul_eq_mul]

private def dvdAtom (u w : GroupEqWord Unit) : GroupRelAtom Unit :=
  ⟨0, [u, w]⟩

private def powDvdAtom (u w : GroupEqWord Unit) : GroupRelAtom Unit :=
  ⟨1, [u, w]⟩

private lemma satisfies_dvdAtom (p : ℤ) (u w : GroupEqWord Unit) (σ : ℕ → Multiplicative ℤ) :
    (dvdAtom u w).Satisfies Multiplicative.intGenerators (denefPredSpec p) σ ↔
      Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ u) ∣
        Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ w) := by
  simp [GroupRelAtom.satisfies_def, dvdAtom, denefPredSpec_def]

private lemma satisfies_powDvdAtom (p : ℤ) (u w : GroupEqWord Unit) (σ : ℕ → Multiplicative ℤ) :
    (powDvdAtom u w).Satisfies Multiplicative.intGenerators (denefPredSpec p) σ ↔
      Int.IsPowDvd p
        (Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ u))
        (Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ w)) := by
  simp [GroupRelAtom.satisfies_def, powDvdAtom, denefPredSpec_def]

private def sqWitnessAtoms (p : ℤ) (wx wy : GroupEqWord Unit) (vQ vS vT : ℕ) :
    List (GroupRelAtom Unit) :=
  [powDvdAtom (dConst 1) (dVar vQ),
   dvdAtom (dConst (p ^ 3 - 1)) (dVar vQ * dConst (-1)),
   dvdAtom (dConst p) (dVar vQ),
   powDvdAtom (dConst 1) (dVar vS),
   dvdAtom (dConst (p ^ 3 - 1)) (dVar vS * dConst (-1)),
   dvdAtom (dConst p) (dVar vS),
   powDvdAtom (dVar vQ * dConst 1) (dVar vS * dVar vQ),
   powDvdAtom (dConst 1) (dVar vT),
   dvdAtom (dConst (p ^ 3 - 1)) (dVar vT * dConst (-1)),
   dvdAtom (dConst p) (dVar vT),
   powDvdAtom (dVar vS * dConst 1) (dVar vT * dVar vS),
   dvdAtom (wx ^ p * dConst 1) (dVar vQ * dConst (-1)),
   dvdAtom (wy ^ p * dConst 1) (dVar vQ * dConst (-1)),
   dvdAtom (dVar vS * wx⁻¹) (dVar vT * wy⁻¹)]

private def SqWitnessPred (p x y Q S T : ℤ) : Prop :=
  (Int.IsPowDvd p 1 Q ∧ (p ^ 3 - 1) ∣ (Q - 1) ∧ p ∣ Q) ∧
  (Int.IsPowDvd p 1 S ∧ (p ^ 3 - 1) ∣ (S - 1) ∧ p ∣ S ∧ Int.IsPowDvd p (Q + 1) (S + Q)) ∧
  (Int.IsPowDvd p 1 T ∧ (p ^ 3 - 1) ∣ (T - 1) ∧ p ∣ T ∧ Int.IsPowDvd p (S + 1) (T + S)) ∧
  ((p * x + 1) ∣ (Q - 1) ∧ (p * y + 1) ∣ (Q - 1)) ∧
  (S - x) ∣ (T - y)

private lemma satisfies_sqWitnessAtoms (p : ℤ) (wx wy : GroupEqWord Unit) (vQ vS vT : ℕ)
    (σ : ℕ → Multiplicative ℤ) :
    (∀ a ∈ sqWitnessAtoms p wx wy vQ vS vT,
      a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) ↔
      SqWitnessPred p
        (Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ wx))
        (Multiplicative.toAdd (GroupEqWord.eval Multiplicative.intGenerators σ wy))
        (Multiplicative.toAdd (σ vQ))
        (Multiplicative.toAdd (σ vS))
        (Multiplicative.toAdd (σ vT)) := by
  simp only [sqWitnessAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, satisfies_powDvdAtom, satisfies_dvdAtom, GroupEqWord.eval_mul, GroupEqWord.eval_inv,
    toAdd_mul, toAdd_inv, toAdd_eval_dVar, toAdd_eval_dConst, toAdd_eval_zpow, SqWitnessPred,
    ← sub_eq_add_neg]
  tauto

/-- For `1 < p`, the squaring graph `{(x, y) | y = x ^ 2}` on `Multiplicative ℤ` is
positive-existentially definable in `(Multiplicative.intGenerators, denefPredSpec p)`. -/
theorem isPEDefinableIn_sq_denefPredSpec {p : ℤ} (hp : 1 < p) :
    Set.IsPEDefinableIn Multiplicative.intGenerators (denefPredSpec p) 2
      {v | Multiplicative.toAdd (v 1) = (Multiplicative.toAdd (v 0)) ^ 2} := by
  rw [Set.isPEDefinableIn_def]
  refine ⟨[⟨[], sqWitnessAtoms p (dVar 0) (dVar 1) 2 3 4⟩], fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
    satisfies_sqWitnessAtoms, toAdd_eval_dVar]
  rw [Int.eq_sq_iff_exists_isPowDvd hp]
  constructor
  · rintro ⟨Q, S, T, hQST⟩
    let σ : ℕ → Multiplicative ℤ := fun k ↦
      match k with
      | 0 => v 0 | 1 => v 1
      | 2 => Multiplicative.ofAdd Q | 3 => Multiplicative.ofAdd S | 4 => Multiplicative.ofAdd T
      | _ => 1
    refine ⟨σ, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    simpa [σ, SqWitnessPred] using hQST
  · rintro ⟨σ, hσ, hQST⟩
    have h0 : σ 0 = v 0 := hσ 0
    have h1 : σ 1 = v 1 := hσ 1
    rw [h0, h1] at hQST
    exact ⟨Multiplicative.toAdd (σ 2), Multiplicative.toAdd (σ 3), Multiplicative.toAdd (σ 4),
      hQST⟩

/-- For `1 < p`, the multiplication graph `{(x, y, z) | x * y = z}` on `Multiplicative ℤ` is
positive-existentially definable in `(Multiplicative.intGenerators, denefPredSpec p)`. -/
theorem isPEDefinableIn_mul_denefPredSpec {p : ℤ} (hp : 1 < p) :
    Set.IsPEDefinableIn Multiplicative.intGenerators (denefPredSpec p) 3
      {v | Multiplicative.toAdd (v 0) * Multiplicative.toAdd (v 1) =
        Multiplicative.toAdd (v 2)} := by
  rw [Set.isPEDefinableIn_def]
  let eqWord : GroupEqWord Unit := dVar 2 * dVar 2 * (dVar 3 * (dVar 4)⁻¹ * (dVar 5)⁻¹)⁻¹
  let atoms : List (GroupRelAtom Unit) :=
    sqWitnessAtoms p (dVar 0 * dVar 1) (dVar 3) 6 7 8 ++
      sqWitnessAtoms p (dVar 0) (dVar 4) 9 10 11 ++
      sqWitnessAtoms p (dVar 1) (dVar 5) 12 13 14
  refine ⟨[⟨[eqWord], atoms⟩], fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, atoms, List.mem_append]
  have hall (σ : ℕ → Multiplicative ℤ) :
      (∀ a, (a ∈ sqWitnessAtoms p (dVar 0 * dVar 1) (dVar 3) 6 7 8 ∨
            a ∈ sqWitnessAtoms p (dVar 0) (dVar 4) 9 10 11) ∨
            a ∈ sqWitnessAtoms p (dVar 1) (dVar 5) 12 13 14 →
        a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) ↔
      SqWitnessPred p (Multiplicative.toAdd (σ 0) + Multiplicative.toAdd (σ 1))
          (Multiplicative.toAdd (σ 3)) (Multiplicative.toAdd (σ 6))
          (Multiplicative.toAdd (σ 7)) (Multiplicative.toAdd (σ 8)) ∧
        SqWitnessPred p (Multiplicative.toAdd (σ 0))
          (Multiplicative.toAdd (σ 4)) (Multiplicative.toAdd (σ 9))
          (Multiplicative.toAdd (σ 10)) (Multiplicative.toAdd (σ 11)) ∧
        SqWitnessPred p (Multiplicative.toAdd (σ 1))
          (Multiplicative.toAdd (σ 5)) (Multiplicative.toAdd (σ 12))
          (Multiplicative.toAdd (σ 13)) (Multiplicative.toAdd (σ 14)) := by
    have hsplit :
        (∀ a, (a ∈ sqWitnessAtoms p (dVar 0 * dVar 1) (dVar 3) 6 7 8 ∨
              a ∈ sqWitnessAtoms p (dVar 0) (dVar 4) 9 10 11) ∨
              a ∈ sqWitnessAtoms p (dVar 1) (dVar 5) 12 13 14 →
          a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) ↔
        (∀ a ∈ sqWitnessAtoms p (dVar 0 * dVar 1) (dVar 3) 6 7 8,
            a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) ∧
          (∀ a ∈ sqWitnessAtoms p (dVar 0) (dVar 4) 9 10 11,
            a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) ∧
          (∀ a ∈ sqWitnessAtoms p (dVar 1) (dVar 5) 12 13 14,
            a.Satisfies Multiplicative.intGenerators (denefPredSpec p) σ) :=
      ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl (Or.inl ha)),
          fun a ha ↦ h a (Or.inl (Or.inr ha)),
          fun a ha ↦ h a (Or.inr ha)⟩,
        fun ⟨h1, h2, h3⟩ a ha ↦ ha.elim (fun h12 ↦ h12.elim (h1 a) (h2 a)) (h3 a)⟩
    rw [hsplit, satisfies_sqWitnessAtoms, satisfies_sqWitnessAtoms, satisfies_sqWitnessAtoms]
    simp only [GroupEqWord.eval_mul, toAdd_mul, toAdd_eval_dVar]
  have heqWord (σ : ℕ → Multiplicative ℤ) :
      GroupEqWord.eval Multiplicative.intGenerators σ eqWord = 1 ↔
        Multiplicative.toAdd (σ 2) + Multiplicative.toAdd (σ 2) =
          Multiplicative.toAdd (σ 3) - Multiplicative.toAdd (σ 4) -
            Multiplicative.toAdd (σ 5) := by
    rw [← Multiplicative.toAdd.injective.eq_iff]
    simp only [eqWord, GroupEqWord.eval_mul, GroupEqWord.eval_inv, toAdd_mul, toAdd_inv,
      toAdd_one, toAdd_eval_dVar]
    omega
  rw [Int.mul_eq_iff_exists_sq]
  constructor
  · rintro ⟨s, a, b, hs, ha, hb, hz⟩
    obtain ⟨Q₁, S₁, T₁, h₁⟩ := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mp hs
    obtain ⟨Q₂, S₂, T₂, h₂⟩ := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mp ha
    obtain ⟨Q₃, S₃, T₃, h₃⟩ := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mp hb
    let σ : ℕ → Multiplicative ℤ := fun k ↦
      match k with
      | 0 => v 0 | 1 => v 1 | 2 => v 2
      | 3 => Multiplicative.ofAdd s | 4 => Multiplicative.ofAdd a | 5 => Multiplicative.ofAdd b
      | 6 => Multiplicative.ofAdd Q₁ | 7 => Multiplicative.ofAdd S₁ | 8 => Multiplicative.ofAdd T₁
      | 9 => Multiplicative.ofAdd Q₂ | 10 => Multiplicative.ofAdd S₂
      | 11 => Multiplicative.ofAdd T₂
      | 12 => Multiplicative.ofAdd Q₃ | 13 => Multiplicative.ofAdd S₃
      | 14 => Multiplicative.ofAdd T₃
      | _ => 1
    refine ⟨σ, fun i ↦ by fin_cases i <;> rfl, ?_, ?_⟩
    · rw [heqWord]; simpa [σ] using hz
    · rw [hall]; exact ⟨by simpa [σ, SqWitnessPred] using h₁,
        by simpa [σ, SqWitnessPred] using h₂, by simpa [σ, SqWitnessPred] using h₃⟩
  · rintro ⟨σ, hσ, heq_sat, hatoms_sat⟩
    have h0 : σ 0 = v 0 := hσ 0
    have h1 : σ 1 = v 1 := hσ 1
    have h2 : σ 2 = v 2 := hσ 2
    obtain ⟨hw₁, hw₂, hw₃⟩ := (hall σ).mp hatoms_sat
    have hs := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mpr ⟨_, _, _, hw₁⟩
    have ha := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mpr ⟨_, _, _, hw₂⟩
    have hb := (Int.eq_sq_iff_exists_isPowDvd hp _ _).mpr ⟨_, _, _, hw₃⟩
    have hz := (heqWord σ).mp heq_sat
    rw [h0, h1] at hs
    rw [h0] at ha
    rw [h1] at hb
    rw [h2] at hz
    exact ⟨Multiplicative.toAdd (σ 3), Multiplicative.toAdd (σ 4), Multiplicative.toAdd (σ 5),
      hs, ha, hb, hz⟩

/-- For `1 < p`, the ring `ℤ` (with no auxiliary relations) is positive-existentially interpretable
in `(Multiplicative ℤ, Multiplicative.intGenerators, denefPredSpec p)`. -/
theorem isPEInterpretableRing_int_denefPredSpec {p : ℤ} (hp : 1 < p) :
    IsPEInterpretableRing ℤ [] Multiplicative.intGenerators (denefPredSpec p) := by
  refine IsPEInterpretableRing.of_dimOne ℤ [] Multiplicative.intGenerators (denefPredSpec p)
    Set.univ (fun d ↦ Multiplicative.toAdd d.1)
    (fun z ↦ ⟨⟨Multiplicative.ofAdd z, trivial⟩, toAdd_ofAdd z⟩) ?_ ?_ ?_ ?_
    (fun _ hr ↦ False.elim (List.not_mem_nil hr))
  · rw [Set.isPEDefinableIn_def]
    refine ⟨[⟨[], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, GroupEqFormula.satisfies_def, List.mem_singleton,
      exists_eq_left, GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_self, and_true, true_iff]
    exact ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl⟩
  · rw [Set.isPEDefinableIn_def]
    refine ⟨[⟨[dVar 0 * dVar 1 * (dVar 2)⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    constructor
    · intro h
      refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, toAdd_mul, toAdd_inv, toAdd_one,
        toAdd_eval_dVar]
      change Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
        -Multiplicative.toAdd (a 2) = 0
      omega
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      have hadd := congrArg Multiplicative.toAdd hEq
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, toAdd_mul, toAdd_inv, toAdd_one,
        toAdd_eval_dVar, h0, h1, h2] at hadd
      omega
  · refine (isPEDefinableIn_mul_denefPredSpec hp).congr ?_
    ext a
    simp
  · rw [Set.isPEDefinableIn_def]
    refine ⟨[⟨[dVar 0 * (dVar 1)⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    constructor
    · intro h
      refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, toAdd_mul, toAdd_inv, toAdd_one,
        toAdd_eval_dVar]
      change Multiplicative.toAdd (a 0) + -Multiplicative.toAdd (a 1) = 0
      omega
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have hsub := congrArg Multiplicative.toAdd hEq
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, toAdd_mul, toAdd_inv, toAdd_one,
        toAdd_eval_dVar, h0, h1] at hsub
      omega

/-- **Denef's Theorem (1978)**: for every integer `1 < p`, the Diophantine problem over `ℤ`
(viewed as `Multiplicative ℤ`) with integer divisibility and signed `p`-power divisibility
(`denefPredSpec p`) is undecidable. -/
theorem not_isDecidableDP_int_denefPredSpec {p : ℤ} (hp : 1 < p) :
    ¬ IsDecidableDP Multiplicative.intGenerators (denefPredSpec p) :=
  not_isDecidableDP_of_isPEInterpretableRing_int Multiplicative.intGenerators (denefPredSpec p)
    (isPEInterpretableRing_int_denefPredSpec hp)

/-- **Denef's Theorem for Primes**: for every prime `p : ℕ`, the Diophantine problem over
`Multiplicative ℤ` with integer divisibility and signed `p`-power divisibility is undecidable. -/
theorem not_isDecidableDP_int_denefPredSpec_of_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsDecidableDP Multiplicative.intGenerators (denefPredSpec (p : ℤ)) :=
  not_isDecidableDP_int_denefPredSpec (by exact_mod_cast hp.one_lt)

/-- Generating-set-invariant form of Denef's theorem: for any integer `1 < p` and any finite
effectively enumerated generating family `P` of `Multiplicative ℤ`, `DP(Multiplicative ℤ,
denefPredSpec p)` is undecidable relative to `P`. -/
theorem not_isDecidableDP_denefPredSpec_of_generators {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Multiplicative ℤ) ι) {p : ℤ} (hp : 1 < p) :
    ¬ IsDecidableDP P (denefPredSpec p) :=
  fun hP ↦ not_isDecidableDP_int_denefPredSpec hp
    ((isDecidableDP_iff_of_generators Multiplicative.intGenerators P (denefPredSpec p)).mpr hP)

end DenefPEDefinability
