module

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError

import Mathlib.Tactic.Positivity

/-!
# Two's Complement Integer Arithmetic and Radix-$2^t$ Fixed-Point Slicing

This module develops two's complement and symmetric signed integer range predicates with sharp
bit-width bounds for sums, products, inner products, and integer matrix products, together with
extension lemmas for truncation toward zero (`PaperLib.Real.truncZero`, from
`PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic`), recursive radix-$2^t$ fixed-point slicing
(`PaperLib.FloatingPoint.fixedPointSlice`), telescoping and closed-form slice difference formulas,
magnitude and remainder bounds, dyadic/binary-float exactness characterizations, and the
outer-product Hadamard identity for two-sided diagonal matrix scaling
(`PaperLib.Matrix.diagonal_mul_mul_diagonal`).

## Main declarations

- `PaperLib.FloatingPoint.IsTwosComplement`, `PaperLib.FloatingPoint.IsSymSignedInt`,
  `PaperLib.FloatingPoint.IsSymSignedInt.isTwosComplement`,
  `PaperLib.FloatingPoint.neg_pow_two_isTwosComplement`,
  `PaperLib.FloatingPoint.neg_pow_two_not_isSymSignedInt`,
  `PaperLib.FloatingPoint.IsTwosComplement.add`,
  `PaperLib.FloatingPoint.IsTwosComplement.mul`,
  `PaperLib.FloatingPoint.IsTwosComplement.mul_iff`,
  `PaperLib.FloatingPoint.IsSymSignedInt.abs_mul_le`,
  `PaperLib.FloatingPoint.IsSymSignedInt.mul`,
  `PaperLib.FloatingPoint.abs_sum_mul_le_of_isSymSignedInt`,
  `PaperLib.FloatingPoint.isSymSignedInt_sum_mul_of_le`,
  `PaperLib.FloatingPoint.card_mul_sq_pow_sub_one_le_pow_clog`,
  `PaperLib.FloatingPoint.isSymSignedInt_sum_mul_clog`,
  `PaperLib.FloatingPoint.abs_matMul_le_of_isSymSignedInt`,
  `PaperLib.FloatingPoint.isSymSignedInt_matMul_clog`.
- `PaperLib.Real.truncZero_of_nonpos_eq_ceil`, `PaperLib.Real.truncZero_of_neg_eq_ceil`,
  `PaperLib.Real.truncZero_nonneg`, `PaperLib.Real.truncZero_nonpos`,
  `PaperLib.Real.sub_truncZero_lt_one`, `PaperLib.Real.neg_one_lt_sub_truncZero`,
  `PaperLib.Real.abs_truncZero_le_abs`, `PaperLib.Real.truncZero_eq_zero_iff`,
  `PaperLib.Real.truncZero_eq_self_iff`, `PaperLib.Real.truncZero_pow_two_mul_sub_truncZero`.
- `PaperLib.FloatingPoint.fixedPointSlice`, `PaperLib.FloatingPoint.fixedPointSlice_succ`,
  `PaperLib.FloatingPoint.fixedPointSlice_succ_Icc`,
  `PaperLib.FloatingPoint.sum_fixedPointSlice_eq_truncZero`,
  `PaperLib.FloatingPoint.sum_fixedPointSlice_eq_truncZero_of_abs_lt_one`,
  `PaperLib.FloatingPoint.fixedPointSlice_eq_truncZero_sub`,
  `PaperLib.FloatingPoint.fixedPointSlice_eq_truncZero_sub_of_abs_lt_one`,
  `PaperLib.FloatingPoint.fixedPointSlice_neg`,
  `PaperLib.FloatingPoint.sum_abs_fixedPointSlice_eq_abs_sum`,
  `PaperLib.FloatingPoint.abs_sum_fixedPointSlice_le_abs`,
  `PaperLib.FloatingPoint.isSymSignedInt_fixedPointSlice_of_abs_lt_one`,
  `PaperLib.FloatingPoint.isSymSignedInt_fixedPointSlice_of_two_le`,
  `PaperLib.FloatingPoint.abs_sub_sum_fixedPointSlice_lt`,
  `PaperLib.FloatingPoint.abs_sum_fixedPointSlice_Icc_le_abs`,
  `PaperLib.FloatingPoint.abs_sum_fixedPointSlice_Icc_lt_of_abs_lt_one`,
  `PaperLib.FloatingPoint.sum_fixedPointSlice_eq_self_iff`,
  `PaperLib.FloatingPoint.sum_fixedPointSlice_eq_self_of_eq_intCast_mul_zpow_neg`,
  `PaperLib.FloatingPoint.sum_fixedPointSlice_eq_self_of_isBinaryFloat`.
- `PaperLib.Matrix.diagonal_mul_mul_diagonal`, `PaperLib.Matrix.entryAbs_hadamard`,
  `PaperLib.Matrix.entryAbs_vecMulVec`, `PaperLib.Matrix.entryAbs_diagonal`,
  `PaperLib.Matrix.entryAbs_diagonal_mul_mul_diagonal`.
-/

public section

namespace PaperLib.FloatingPoint

open _root_.FloatingPoint

/-! ### Two's complement and symmetric signed integer ranges -/

section TwosComplement

/-- Membership in the `(t + 1)`-bit signed two's complement integer range `[-2 ^ t, 2 ^ t - 1]`. -/
def IsTwosComplement (t : ℕ) (z : ℤ) : Prop := -(2 : ℤ) ^ t ≤ z ∧ z ≤ (2 : ℤ) ^ t - 1

theorem isTwosComplement_def (t : ℕ) (z : ℤ) :
    IsTwosComplement t z = (-(2 : ℤ) ^ t ≤ z ∧ z ≤ (2 : ℤ) ^ t - 1) := by rfl

@[simp, grind =] theorem isTwosComplement_iff (t : ℕ) (z : ℤ) :
    IsTwosComplement t z ↔ -(2 : ℤ) ^ t ≤ z ∧ z ≤ (2 : ℤ) ^ t - 1 := Iff.rfl

/-- Membership in the symmetric signed integer range `[-(2 ^ t - 1), 2 ^ t - 1]`, equivalently
`|z| ≤ 2 ^ t - 1`. -/
def IsSymSignedInt (t : ℕ) (z : ℤ) : Prop := |z| ≤ (2 : ℤ) ^ t - 1

theorem isSymSignedInt_def (t : ℕ) (z : ℤ) : IsSymSignedInt t z = (|z| ≤ (2 : ℤ) ^ t - 1) := by rfl

@[simp, grind =] theorem isSymSignedInt_iff (t : ℕ) (z : ℤ) :
    IsSymSignedInt t z ↔ |z| ≤ (2 : ℤ) ^ t - 1 := Iff.rfl

/-- Interval characterization of `IsSymSignedInt`: `-(2 ^ t - 1) ≤ z ∧ z ≤ 2 ^ t - 1`. -/
theorem isSymSignedInt_iff_le (t : ℕ) (z : ℤ) :
    IsSymSignedInt t z ↔ -((2 : ℤ) ^ t - 1) ≤ z ∧ z ≤ (2 : ℤ) ^ t - 1 := by
  rw [isSymSignedInt_iff, abs_le]

/-- Natural-absolute-value characterization `IsSymSignedInt t z ↔ z.natAbs ≤ 2 ^ t - 1`. -/
theorem isSymSignedInt_iff_natAbs_le (t : ℕ) (z : ℤ) :
    IsSymSignedInt t z ↔ z.natAbs ≤ 2 ^ t - 1 := by
  have hcast : ((2 ^ t - 1 : ℕ) : ℤ) = (2 : ℤ) ^ t - 1 := by
    rw [Int.ofNat_sub Nat.one_le_two_pow]; simp
  rw [isSymSignedInt_iff, Int.abs_eq_natAbs, ← hcast, Int.ofNat_le]

/-- `IsSymSignedInt` is closed under negation. -/
theorem IsSymSignedInt.neg {t : ℕ} {z : ℤ} (hz : IsSymSignedInt t z) : IsSymSignedInt t (-z) := by
  simpa [isSymSignedInt_iff] using hz

theorem isSymSignedInt_neg_iff (t : ℕ) (z : ℤ) :
    IsSymSignedInt t (-z) ↔ IsSymSignedInt t z := by simp [isSymSignedInt_iff]

/-- Every symmetric signed integer in `IsSymSignedInt t` belongs to `IsTwosComplement t`. -/
theorem IsSymSignedInt.isTwosComplement {t : ℕ} {z : ℤ} (hz : IsSymSignedInt t z) :
    IsTwosComplement t z := by rw [isSymSignedInt_iff_le] at hz; rw [isTwosComplement_iff]; omega

/-- Monotonicity of `IsTwosComplement` in the bit-width parameter `t`. -/
theorem IsTwosComplement.mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {z : ℤ} (hz : IsTwosComplement t₁ z) :
    IsTwosComplement t₂ z := by
  have hpow : (2 : ℤ) ^ t₁ ≤ (2 : ℤ) ^ t₂ := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ht
  rw [isTwosComplement_iff] at hz ⊢; omega

/-- Monotonicity of `IsSymSignedInt` in the bit-width parameter `t`. -/
theorem IsSymSignedInt.mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {z : ℤ} (hz : IsSymSignedInt t₁ z) :
    IsSymSignedInt t₂ z := by
  have hpow : (2 : ℤ) ^ t₁ ≤ (2 : ℤ) ^ t₂ := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ht
  rw [isSymSignedInt_iff] at hz ⊢; omega

/-- Zero belongs to `IsSymSignedInt t` for every `t : ℕ`. -/
theorem isSymSignedInt_zero (t : ℕ) : IsSymSignedInt t 0 := by
  have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  rw [isSymSignedInt_iff, abs_zero]; omega

/-- Zero belongs to `IsTwosComplement t` for every `t : ℕ`. -/
theorem isTwosComplement_zero (t : ℕ) : IsTwosComplement t 0 :=
  (isSymSignedInt_zero t).isTwosComplement

/-- The lower endpoint `-2 ^ t` belongs to `IsTwosComplement t`. -/
theorem neg_pow_two_isTwosComplement (t : ℕ) : IsTwosComplement t (-(2 : ℤ) ^ t) := by
  have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  rw [isTwosComplement_iff]; omega

/-- The lower two's complement endpoint `-2 ^ t` never belongs to `IsSymSignedInt t`. -/
theorem neg_pow_two_not_isSymSignedInt (t : ℕ) : ¬ IsSymSignedInt t (-(2 : ℤ) ^ t) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
  rw [isSymSignedInt_iff, abs_neg, abs_of_pos hpos]; omega

/-- Separation witness: `IsSymSignedInt t` is a strict subset of `IsTwosComplement t`. -/
theorem exists_isTwosComplement_not_isSymSignedInt (t : ℕ) :
    ∃ z : ℤ, IsTwosComplement t z ∧ ¬ IsSymSignedInt t z :=
  ⟨-(2 : ℤ) ^ t, neg_pow_two_isTwosComplement t, neg_pow_two_not_isSymSignedInt t⟩

/-- Non-tautology witness: `2 ^ t` lies outside `IsTwosComplement t` for every `t : ℕ`. -/
theorem exists_not_isTwosComplement (t : ℕ) : ∃ z : ℤ, ¬ IsTwosComplement t z :=
  ⟨(2 : ℤ) ^ t, by rw [isTwosComplement_iff]; omega⟩

/-- Non-vacuity witness for `IsSymSignedInt`: for `1 ≤ t`, `1` is a nonzero member of
`IsSymSignedInt t`. -/
theorem exists_ne_zero_isSymSignedInt {t : ℕ} (ht : 1 ≤ t) :
    ∃ z : ℤ, z ≠ 0 ∧ IsSymSignedInt t z := by
  have hpow : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  exact ⟨1, one_ne_zero, by rw [isSymSignedInt_iff]; norm_num at hpow ⊢; omega⟩

/-- Non-tautology witness for `IsSymSignedInt`: `-2 ^ t` lies outside `IsSymSignedInt t`. -/
theorem exists_not_isSymSignedInt (t : ℕ) : ∃ z : ℤ, ¬ IsSymSignedInt t z :=
  ⟨-(2 : ℤ) ^ t, neg_pow_two_not_isSymSignedInt t⟩

/-- Bit-width growth of addition: `a, b ∈ IsTwosComplement t → a + b ∈ IsTwosComplement (t + 1)`. -/
theorem IsTwosComplement.add {t : ℕ} {a b : ℤ}
    (ha : IsTwosComplement t a) (hb : IsTwosComplement t b) : IsTwosComplement (t + 1) (a + b) := by
  rw [isTwosComplement_iff] at ha hb ⊢; rw [pow_succ']; omega

private lemma abs_le_pow_of_isTwosComplement {t : ℕ} {a : ℤ} (ha : IsTwosComplement t a) :
    |a| ≤ (2 : ℤ) ^ t := by rw [isTwosComplement_iff] at ha; rw [abs_le]; omega

/-- Sharp product criterion in `IsTwosComplement`: for `a, b ∈ IsTwosComplement t`,
`a * b ∈ IsTwosComplement (2 * t) ↔ (a, b) ≠ (-2 ^ t, -2 ^ t)`. -/
theorem IsTwosComplement.mul_iff {t : ℕ} {a b : ℤ}
    (ha : IsTwosComplement t a) (hb : IsTwosComplement t b) :
    IsTwosComplement (2 * t) (a * b) ↔ (a, b) ≠ (-(2 : ℤ) ^ t, -(2 : ℤ) ^ t) := by
  have ha_abs := abs_le_pow_of_isTwosComplement ha
  have hb_abs := abs_le_pow_of_isTwosComplement hb
  have h2t : (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ t * (2 : ℤ) ^ t := by rw [two_mul, pow_add]
  have hab_abs : |a * b| ≤ (2 : ℤ) ^ (2 * t) := by
    rw [abs_mul, h2t]; exact mul_le_mul ha_abs hb_abs (abs_nonneg b) (by positivity)
  have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  refine ⟨fun h heq ↦ ?_, fun hne ↦ ⟨(abs_le.mp hab_abs).1, ?_⟩⟩
  · injection heq with ha_eq hb_eq; subst ha_eq hb_eq; rw [isTwosComplement_iff] at h
    have hmul : (-(2 : ℤ) ^ t) * (-(2 : ℤ) ^ t) = (2 : ℤ) ^ (2 * t) := by rw [h2t]; ring
    omega
  · rw [isTwosComplement_iff] at ha hb
    by_cases ha_ne : a = -(2 : ℤ) ^ t
    · have hb_ne : b ≠ -(2 : ℤ) ^ t := fun hb_eq ↦ hne (Prod.ext ha_ne hb_eq)
      have hb_sym : |b| ≤ (2 : ℤ) ^ t - 1 := by rw [abs_le]; omega
      have hprod : |a * b| ≤ (2 : ℤ) ^ t * ((2 : ℤ) ^ t - 1) := by
        rw [abs_mul]; exact mul_le_mul ha_abs hb_sym (abs_nonneg b) (by positivity)
      linarith [le_abs_self (a * b),
        show (2 : ℤ) ^ t * ((2 : ℤ) ^ t - 1) = (2 : ℤ) ^ (2 * t) - (2 : ℤ) ^ t by rw [h2t]; ring]
    · have ha_sym : |a| ≤ (2 : ℤ) ^ t - 1 := by rw [abs_le]; omega
      have hprod : |a * b| ≤ ((2 : ℤ) ^ t - 1) * (2 : ℤ) ^ t := by
        rw [abs_mul]; exact mul_le_mul ha_sym hb_abs (abs_nonneg b) (by omega)
      linarith [le_abs_self (a * b),
        show ((2 : ℤ) ^ t - 1) * (2 : ℤ) ^ t = (2 : ℤ) ^ (2 * t) - (2 : ℤ) ^ t by rw [h2t]; ring]

/-- Unconditional product closure: `a, b ∈ IsTwosComplement t → a * b ∈ IsTwosComplement (2*t+1)`.
-/
theorem IsTwosComplement.mul {t : ℕ} {a b : ℤ}
    (ha : IsTwosComplement t a) (hb : IsTwosComplement t b) :
    IsTwosComplement (2 * t + 1) (a * b) := by
  have hab : |a * b| ≤ (2 : ℤ) ^ (2 * t) := by
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (abs_le_pow_of_isTwosComplement ha) (abs_le_pow_of_isTwosComplement hb)
      (abs_nonneg b) (by positivity)
  have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * t) := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab; rw [isTwosComplement_iff, pow_succ']; omega

/-- Product magnitude bound on `IsSymSignedInt t`: `|a * b| ≤ (2 ^ t - 1) ^ 2`. -/
theorem IsSymSignedInt.abs_mul_le {t : ℕ} {a b : ℤ}
    (ha : IsSymSignedInt t a) (hb : IsSymSignedInt t b) : |a * b| ≤ ((2 : ℤ) ^ t - 1) ^ 2 := by
  have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg b) (by omega)

/-- Product bit-width closure: `a, b ∈ IsSymSignedInt t → a * b ∈ IsSymSignedInt (2 * t)`. -/
theorem IsSymSignedInt.mul {t : ℕ} {a b : ℤ}
    (ha : IsSymSignedInt t a) (hb : IsSymSignedInt t b) : IsSymSignedInt (2 * t) (a * b) := by
  have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have h2t : (2 : ℤ) ^ (2 * t) = ((2 : ℤ) ^ t) ^ 2 := by rw [two_mul, pow_add, sq]
  exact le_trans (ha.abs_mul_le hb) (by linarith)

/-- Inner-product magnitude bound on `IsSymSignedInt t`:
`|∑ i ∈ S, x i * y i| ≤ S.card * (2 ^ t - 1) ^ 2`. -/
theorem abs_sum_mul_le_of_isSymSignedInt {ι : Type*} (S : Finset ι) {t : ℕ} {x y : ι → ℤ}
    (hx : ∀ i ∈ S, IsSymSignedInt t (x i)) (hy : ∀ i ∈ S, IsSymSignedInt t (y i)) :
    |∑ i ∈ S, x i * y i| ≤ (S.card : ℤ) * ((2 : ℤ) ^ t - 1) ^ 2 := by
  calc |∑ i ∈ S, x i * y i| ≤ ∑ i ∈ S, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, ((2 : ℤ) ^ t - 1) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ (hx i hi).abs_mul_le (hy i hi)
    _ = (S.card : ℤ) * ((2 : ℤ) ^ t - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Inner-product membership in `IsSymSignedInt T` whenever `S.card * (2 ^ t - 1) ^ 2 ≤ 2 ^ T - 1`.
-/
theorem isSymSignedInt_sum_mul_of_le {ι : Type*} (S : Finset ι) {t T : ℕ} {x y : ι → ℤ}
    (hx : ∀ i ∈ S, IsSymSignedInt t (x i)) (hy : ∀ i ∈ S, IsSymSignedInt t (y i))
    (hT : S.card * (2 ^ t - 1) ^ 2 ≤ 2 ^ T - 1) : IsSymSignedInt T (∑ i ∈ S, x i * y i) := by
  have hsub (n : ℕ) : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [Int.ofNat_sub Nat.one_le_two_pow]; simp
  have hcast : (S.card : ℤ) * ((2 : ℤ) ^ t - 1) ^ 2 ≤ (2 : ℤ) ^ T - 1 := by
    simpa [Int.natCast_mul, Int.natCast_pow, hsub t, hsub T] using Int.ofNat_le.mpr hT
  exact le_trans (abs_sum_mul_le_of_isSymSignedInt S hx hy) hcast

/-- Inner-product membership in `IsTwosComplement T` whenever
`S.card * (2 ^ t - 1) ^ 2 ≤ 2 ^ T - 1`. -/
theorem isTwosComplement_sum_mul_of_le {ι : Type*} (S : Finset ι) {t T : ℕ} {x y : ι → ℤ}
    (hx : ∀ i ∈ S, IsSymSignedInt t (x i)) (hy : ∀ i ∈ S, IsSymSignedInt t (y i))
    (hT : S.card * (2 ^ t - 1) ^ 2 ≤ 2 ^ T - 1) : IsTwosComplement T (∑ i ∈ S, x i * y i) :=
  (isSymSignedInt_sum_mul_of_le S hx hy hT).isTwosComplement

/-- Explicit ceiling-logarithm bit-width bound: for all `k, t : ℕ`,
`k * (2 ^ t - 1) ^ 2 ≤ 2 ^ (2 * t + Nat.clog 2 k) - 1`. -/
theorem card_mul_sq_pow_sub_one_le_pow_clog (k t : ℕ) :
    k * (2 ^ t - 1) ^ 2 ≤ 2 ^ (2 * t + Nat.clog 2 k) - 1 := by
  have hsq : (2 ^ t - 1) ^ 2 ≤ 2 ^ (2 * t) - 1 := by
    have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2t : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
    zify [ht1, (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * t))]; nlinarith
  calc k * (2 ^ t - 1) ^ 2
      ≤ 2 ^ Nat.clog 2 k * (2 ^ (2 * t) - 1) :=
        Nat.mul_le_mul (Nat.le_pow_clog (by norm_num : 1 < 2) k) hsq
    _ = 2 ^ Nat.clog 2 k * 2 ^ (2 * t) - 2 ^ Nat.clog 2 k := by rw [Nat.mul_sub, mul_one]
    _ = 2 ^ (2 * t + Nat.clog 2 k) - 2 ^ Nat.clog 2 k := by rw [add_comm, pow_add]
    _ ≤ 2 ^ (2 * t + Nat.clog 2 k) - 1 := Nat.sub_le_sub_left Nat.one_le_two_pow _

/-- Inner-product bit-width bound via `Nat.clog 2` in `IsSymSignedInt`. -/
theorem isSymSignedInt_sum_mul_clog {ι : Type*} (S : Finset ι) {t : ℕ} {x y : ι → ℤ}
    (hx : ∀ i ∈ S, IsSymSignedInt t (x i)) (hy : ∀ i ∈ S, IsSymSignedInt t (y i)) :
    IsSymSignedInt (2 * t + Nat.clog 2 S.card) (∑ i ∈ S, x i * y i) :=
  isSymSignedInt_sum_mul_of_le S hx hy (card_mul_sq_pow_sub_one_le_pow_clog S.card t)

/-- Inner-product bit-width bound via `Nat.clog 2` in `IsTwosComplement`. -/
theorem isTwosComplement_sum_mul_clog {ι : Type*} (S : Finset ι) {t : ℕ} {x y : ι → ℤ}
    (hx : ∀ i ∈ S, IsSymSignedInt t (x i)) (hy : ∀ i ∈ S, IsSymSignedInt t (y i)) :
    IsTwosComplement (2 * t + Nat.clog 2 S.card) (∑ i ∈ S, x i * y i) :=
  (isSymSignedInt_sum_mul_clog S hx hy).isTwosComplement

/-- Entrywise magnitude bound for a product of integer matrices with entries in `IsSymSignedInt t`:
`|(A * B) i j| ≤ Fintype.card K * (2 ^ t - 1) ^ 2`. -/
theorem abs_matMul_le_of_isSymSignedInt {I K J : Type*} [Fintype K] {t : ℕ}
    {A : Matrix I K ℤ} {B : Matrix K J ℤ}
    (hA : ∀ i k, IsSymSignedInt t (A i k)) (hB : ∀ k j, IsSymSignedInt t (B k j))
    (i : I) (j : J) : |(A * B) i j| ≤ (Fintype.card K : ℤ) * ((2 : ℤ) ^ t - 1) ^ 2 := by
  rw [Matrix.mul_apply]
  simpa using abs_sum_mul_le_of_isSymSignedInt Finset.univ (fun k _ ↦ hA i k) (fun k _ ↦ hB k j)

/-- Entrywise bit-width bound for a product of integer matrices with entries in `IsSymSignedInt t`.
-/
theorem isSymSignedInt_matMul_clog {I K J : Type*} [Fintype K] {t : ℕ}
    {A : Matrix I K ℤ} {B : Matrix K J ℤ}
    (hA : ∀ i k, IsSymSignedInt t (A i k)) (hB : ∀ k j, IsSymSignedInt t (B k j))
    (i : I) (j : J) : IsSymSignedInt (2 * t + Nat.clog 2 (Fintype.card K)) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using isSymSignedInt_sum_mul_clog Finset.univ (fun k _ ↦ hA i k) (fun k _ ↦ hB k j)

/-- Entrywise two's complement bit-width bound for a product of integer matrices with entries in
`IsSymSignedInt t`. -/
theorem isTwosComplement_matMul_clog {I K J : Type*} [Fintype K] {t : ℕ}
    {A : Matrix I K ℤ} {B : Matrix K J ℤ}
    (hA : ∀ i k, IsSymSignedInt t (A i k)) (hB : ∀ k j, IsSymSignedInt t (B k j))
    (i : I) (j : J) : IsTwosComplement (2 * t + Nat.clog 2 (Fintype.card K)) ((A * B) i j) :=
  (isSymSignedInt_matMul_clog hA hB i j).isTwosComplement

end TwosComplement

end PaperLib.FloatingPoint

/-! ### Extension API for `PaperLib.Real.truncZero` -/

namespace PaperLib.Real

/-- Evaluation of `PaperLib.Real.truncZero` on nonpositive inputs as integer ceiling:
`PaperLib.Real.truncZero x = ⌈x⌉`. -/
theorem truncZero_of_nonpos_eq_ceil {x : ℝ} (hx : x ≤ 0) : truncZero x = ⌈x⌉ := by
  rw [truncZero_of_nonpos hx, Int.floor_neg, neg_neg]

/-- Evaluation of `PaperLib.Real.truncZero` on negative inputs as integer ceiling:
`PaperLib.Real.truncZero x = ⌈x⌉`. -/
theorem truncZero_of_neg_eq_ceil {x : ℝ} (hx : x < 0) : truncZero x = ⌈x⌉ :=
  truncZero_of_nonpos_eq_ceil hx.le

/-- `PaperLib.Real.truncZero` preserves nonnegativity. -/
theorem truncZero_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncZero x := by
  rw [truncZero_of_nonneg hx]; exact Int.floor_nonneg.mpr hx

/-- `PaperLib.Real.truncZero` preserves nonpositivity. -/
theorem truncZero_nonpos {x : ℝ} (hx : x ≤ 0) : truncZero x ≤ 0 := by
  have h := truncZero_nonneg (neg_nonneg.mpr hx); rw [truncZero_neg] at h; omega

/-- Upper remainder bound `x - PaperLib.Real.truncZero x < 1` for every `x : ℝ`. -/
theorem sub_truncZero_lt_one (x : ℝ) : x - (truncZero x : ℝ) < 1 :=
  (abs_lt.mp (abs_sub_truncZero_lt_one x)).2

/-- Lower remainder bound `-1 < x - PaperLib.Real.truncZero x` for every `x : ℝ`. -/
theorem neg_one_lt_sub_truncZero (x : ℝ) : -1 < x - (truncZero x : ℝ) :=
  (abs_lt.mp (abs_sub_truncZero_lt_one x)).1

/-- Contraction toward zero: `|(PaperLib.Real.truncZero x : ℝ)| ≤ |x|` for every `x : ℝ`. -/
theorem abs_truncZero_le_abs (x : ℝ) : |(truncZero x : ℝ)| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (by exact_mod_cast truncZero_nonneg hx), abs_of_nonneg hx]
    linarith [sub_truncZero_nonneg_of_nonneg hx]
  · rw [abs_of_nonpos (by exact_mod_cast truncZero_nonpos hx), abs_of_nonpos hx]
    linarith [sub_truncZero_nonpos_of_nonpos hx]

/-- Exact vanishing characterization: `PaperLib.Real.truncZero x = 0 ↔ |x| < 1`. -/
theorem truncZero_eq_zero_iff {x : ℝ} : truncZero x = 0 ↔ |x| < 1 := by
  refine ⟨fun h ↦ by simpa [h] using abs_sub_truncZero_lt_one x, fun h ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [truncZero_of_nonneg hx, Int.floor_eq_iff]; simp [hx, (abs_lt.mp h).2]
  · have hpos : truncZero (-x) = 0 := by
      rw [truncZero_of_nonneg (neg_nonneg.mpr hx), Int.floor_eq_iff]
      simp [neg_nonneg.mpr hx, show -x < 1 by linarith [(abs_lt.mp h).1]]
    rw [truncZero_neg] at hpos; omega

/-- Fixed-point characterization: `(PaperLib.Real.truncZero x : ℝ) = x ↔ ∃ n : ℤ, x = (n : ℝ)`.
-/
theorem truncZero_eq_self_iff {x : ℝ} : (truncZero x : ℝ) = x ↔ ∃ n : ℤ, x = (n : ℝ) :=
  ⟨fun h ↦ ⟨truncZero x, h.symm⟩, by rintro ⟨n, rfl⟩; exact_mod_cast truncZero_intCast n⟩

/-- Dyadic shift law for truncation toward zero:
`PaperLib.Real.truncZero (2 ^ t * (z - PaperLib.Real.truncZero z))` equals
`PaperLib.Real.truncZero (2 ^ t * z) - 2 ^ t * PaperLib.Real.truncZero z`. -/
theorem truncZero_pow_two_mul_sub_truncZero (t : ℕ) (z : ℝ) :
    truncZero ((2 : ℝ) ^ t * (z - (truncZero z : ℝ))) =
      truncZero ((2 : ℝ) ^ t * z) - (2 : ℤ) ^ t * truncZero z := by
  have hnn (w : ℝ) (hw : 0 ≤ w) : truncZero ((2 : ℝ) ^ t * (w - (truncZero w : ℝ))) =
      truncZero ((2 : ℝ) ^ t * w) - (2 : ℤ) ^ t * truncZero w := by
    rw [truncZero_of_nonneg (mul_nonneg (by positivity) (sub_truncZero_nonneg_of_nonneg hw)),
      truncZero_of_nonneg (mul_nonneg (by positivity) hw),
      show (2 : ℝ) ^ t * (w - (truncZero w : ℝ)) =
        (2 : ℝ) ^ t * w - (((2 : ℤ) ^ t * truncZero w : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  rcases le_total 0 z with hz | hz
  · exact hnn z hz
  · have h := hnn (-z) (neg_nonneg.mpr hz)
    rw [truncZero_neg, Int.cast_neg,
      show -z - -(truncZero z : ℝ) = -(z - (truncZero z : ℝ)) by ring,
      mul_neg, mul_neg, truncZero_neg, truncZero_neg, mul_neg] at h
    linarith

end PaperLib.Real

namespace PaperLib.FloatingPoint

open _root_.FloatingPoint

/-! ### Recursive radix-`2 ^ t` fixed-point slicing -/

section FixedPointSlice

/-- Recursive radix-`2 ^ t` fixed-point slice `d_{t, ℓ}(x) ∈ ℤ` of `x : ℝ`, defined by
`fixedPointSlice t x 0 = 0` and recursive truncation of the scaled remainder for `ℓ + 1`. -/
noncomputable def fixedPointSlice (t : ℕ) (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | ℓ + 1 => Real.truncZero ((2 : ℝ) ^ ((ℓ + 1) * t) *
      (x - ∑ r ∈ (Finset.range (ℓ + 1)).attach,
        (2 : ℝ) ^ (-((r.1 * t : ℕ) : ℤ)) * (fixedPointSlice t x r.1 : ℝ)))
termination_by ℓ => ℓ
decreasing_by exact Finset.mem_range.mp r.2

@[simp, grind =] theorem fixedPointSlice_zero (t : ℕ) (x : ℝ) :
    fixedPointSlice t x 0 = 0 := by rw [fixedPointSlice]

/-- Recursive unfolding of `fixedPointSlice` over `Finset.range (ℓ + 1)`. -/
theorem fixedPointSlice_succ (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    fixedPointSlice t x (ℓ + 1) = Real.truncZero ((2 : ℝ) ^ ((ℓ + 1) * t) *
      (x - ∑ r ∈ Finset.range (ℓ + 1),
        (2 : ℝ) ^ (-((r * t : ℕ) : ℤ)) * (fixedPointSlice t x r : ℝ))) := by
  conv_lhs => rw [fixedPointSlice]
  rw [Finset.sum_attach (Finset.range (ℓ + 1))
    (fun r ↦ (2 : ℝ) ^ (-((r * t : ℕ) : ℤ)) * (fixedPointSlice t x r : ℝ))]

/-- Because `fixedPointSlice t x 0 = 0`, summing slices over `Finset.range (s + 1)` coincides with
summing over `Finset.Icc 1 s`. -/
theorem sum_range_succ_fixedPointSlice (t : ℕ) (x : ℝ) (s : ℕ) :
    ∑ r ∈ Finset.range (s + 1), (2 : ℝ) ^ (-((r * t : ℕ) : ℤ)) * (fixedPointSlice t x r : ℝ) =
      ∑ r ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((r * t : ℕ) : ℤ)) * (fixedPointSlice t x r : ℝ) := by
  have hset : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]; simp

/-- Recursive unfolding of `fixedPointSlice` over `Finset.Icc 1 ℓ`. -/
theorem fixedPointSlice_succ_Icc (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    fixedPointSlice t x (ℓ + 1) = Real.truncZero ((2 : ℝ) ^ ((ℓ + 1) * t) *
      (x - ∑ r ∈ Finset.Icc 1 ℓ,
        (2 : ℝ) ^ (-((r * t : ℕ) : ℤ)) * (fixedPointSlice t x r : ℝ))) := by
  rw [fixedPointSlice_succ, sum_range_succ_fixedPointSlice]

/-- First radix-`2 ^ t` slice: `fixedPointSlice t x 1 = PaperLib.Real.truncZero (2 ^ t * x)`. -/
theorem fixedPointSlice_one (t : ℕ) (x : ℝ) :
    fixedPointSlice t x 1 = Real.truncZero ((2 : ℝ) ^ t * x) := by
  simpa using fixedPointSlice_succ_Icc t x 0

private lemma zpow_neg_natCast_mul_pow (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

private lemma pow_mul_zpow_neg_natCast (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [mul_comm, zpow_neg_natCast_mul_pow]

private lemma truncZero_pow_succ_mul_sub (t k : ℕ) (x : ℝ) :
    Real.truncZero ((2 : ℝ) ^ ((k + 1) * t) *
      (x - (2 : ℝ) ^ (-((k * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ))) =
      Real.truncZero ((2 : ℝ) ^ ((k + 1) * t) * x) -
        (2 : ℤ) ^ t * Real.truncZero ((2 : ℝ) ^ (k * t) * x) := by
  have hpow : (2 : ℝ) ^ ((k + 1) * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ (k * t) := by
    rw [show (k + 1) * t = t + k * t by ring, pow_add]
  have hcancel : (2 : ℝ) ^ t * (2 : ℝ) ^ (k * t) *
      ((2 : ℝ) ^ (-((k * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ)) =
      (2 : ℝ) ^ t * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ) := by
    calc (2 : ℝ) ^ t * (2 : ℝ) ^ (k * t) *
          ((2 : ℝ) ^ (-((k * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ))
        = (2 : ℝ) ^ t * ((2 : ℝ) ^ (k * t) * (2 : ℝ) ^ (-((k * t : ℕ) : ℤ))) *
            (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ) := by ring
      _ = (2 : ℝ) ^ t * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ) := by
            rw [pow_mul_zpow_neg_natCast, mul_one]
  rw [show (2 : ℝ) ^ ((k + 1) * t) *
        (x - (2 : ℝ) ^ (-((k * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ)) =
      (2 : ℝ) ^ t * ((2 : ℝ) ^ (k * t) * x - (Real.truncZero ((2 : ℝ) ^ (k * t) * x) : ℝ)) by
        rw [hpow, mul_sub, hcancel]; ring,
    Real.truncZero_pow_two_mul_sub_truncZero, ← mul_assoc, ← hpow]

/-- Telescoping reconstruction identity for `1 ≤ s`:
`∑_{ℓ = 1}^s 2 ^ (-ℓ * t) d_{t, ℓ}(x) = 2 ^ (-s * t) PaperLib.Real.truncZero (2 ^ (s * t) * x)`.
-/
theorem sum_fixedPointSlice_eq_truncZero (t : ℕ) (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) =
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ) := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · simp [fixedPointSlice_one]
    · have ih' := ih (by omega : 1 ≤ m + 1)
      rw [show m + 1 + 1 = m + 2 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih',
        fixedPointSlice_succ_Icc t x (m + 1), ih',
        show m + 2 = (m + 1) + 1 from rfl, truncZero_pow_succ_mul_sub]
      have hzpow : (2 : ℝ) ^ (-((((m + 1) + 1) * t : ℕ) : ℤ)) * (2 : ℝ) ^ t =
          (2 : ℝ) ^ (-(((m + 1) * t : ℕ) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      linear_combination (Real.truncZero ((2 : ℝ) ^ ((m + 1) * t) * x) : ℝ) * hzpow.symm

/-- Telescoping reconstruction identity for all `s : ℕ` when `|x| < 1`. -/
theorem sum_fixedPointSlice_eq_truncZero_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) (s : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) =
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp [Real.truncZero_eq_zero_iff.mpr hx]
  · exact sum_fixedPointSlice_eq_truncZero t x hs

/-- Closed-form difference formula for `2 ≤ ℓ`:
`fixedPointSlice t x ℓ` equals
`PaperLib.Real.truncZero (2 ^ (ℓ * t) * x) -`
`2 ^ t * PaperLib.Real.truncZero (2 ^ ((ℓ - 1) * t) * x)`. -/
theorem fixedPointSlice_eq_truncZero_sub (t : ℕ) (x : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    fixedPointSlice t x ℓ = Real.truncZero ((2 : ℝ) ^ (ℓ * t) * x) -
      (2 : ℤ) ^ t * Real.truncZero ((2 : ℝ) ^ ((ℓ - 1) * t) * x) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, fixedPointSlice_succ_Icc,
    sum_fixedPointSlice_eq_truncZero t x (by omega : 1 ≤ k), truncZero_pow_succ_mul_sub]

/-- Closed-form difference formula for all `1 ≤ ℓ` whenever `|x| < 1`. -/
theorem fixedPointSlice_eq_truncZero_sub_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    fixedPointSlice t x ℓ = Real.truncZero ((2 : ℝ) ^ (ℓ * t) * x) -
      (2 : ℤ) ^ t * Real.truncZero ((2 : ℝ) ^ ((ℓ - 1) * t) * x) := by
  rcases hℓ.eq_or_lt with rfl | hℓ2
  · simp [fixedPointSlice_one, Real.truncZero_eq_zero_iff.mpr hx]
  · exact fixedPointSlice_eq_truncZero_sub t x hℓ2

/-- Oddness of every slice: `fixedPointSlice t (-x) ℓ = -fixedPointSlice t x ℓ`. -/
@[simp, grind =] theorem fixedPointSlice_neg (t : ℕ) (x : ℝ) (ℓ : ℕ) :
    fixedPointSlice t (-x) ℓ = -fixedPointSlice t x ℓ := by
  rcases ℓ with _ | _ | k
  · simp
  · rw [fixedPointSlice_one, fixedPointSlice_one, mul_neg, Real.truncZero_neg]
  · rw [fixedPointSlice_eq_truncZero_sub t (-x) (by omega),
      fixedPointSlice_eq_truncZero_sub t x (by omega), mul_neg, mul_neg,
      Real.truncZero_neg, Real.truncZero_neg]; ring

/-- Every slice of `0` vanishes: `fixedPointSlice t 0 ℓ = 0`. -/
@[simp, grind =] theorem fixedPointSlice_zero_arg (t : ℕ) (ℓ : ℕ) : fixedPointSlice t 0 ℓ = 0 := by
  have h := fixedPointSlice_neg t 0 ℓ; rw [neg_zero] at h; omega

private lemma fixedPointSlice_succ_succ_eq_truncZero_rem (t : ℕ) (x : ℝ) (k : ℕ) :
    fixedPointSlice t x (k + 2) = Real.truncZero ((2 : ℝ) ^ t *
      ((2 : ℝ) ^ ((k + 1) * t) * x - (Real.truncZero ((2 : ℝ) ^ ((k + 1) * t) * x) : ℝ))) := by
  rw [fixedPointSlice_eq_truncZero_sub t x (by omega), show k + 2 - 1 = k + 1 by omega,
    show (2 : ℝ) ^ ((k + 2) * t) * x = (2 : ℝ) ^ t * ((2 : ℝ) ^ ((k + 1) * t) * x) by
      rw [show (k + 2) * t = t + (k + 1) * t by ring, pow_add, mul_assoc],
    ← Real.truncZero_pow_two_mul_sub_truncZero]

/-- Nonnegative inputs have nonnegative slices: `0 ≤ x → 0 ≤ fixedPointSlice t x ℓ`. -/
theorem fixedPointSlice_nonneg_of_nonneg (t : ℕ) {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    0 ≤ fixedPointSlice t x ℓ := by
  rcases ℓ with _ | _ | k
  · simp
  · rw [fixedPointSlice_one]; exact Real.truncZero_nonneg (mul_nonneg (by positivity) hx)
  · rw [fixedPointSlice_succ_succ_eq_truncZero_rem]
    exact Real.truncZero_nonneg (mul_nonneg (by positivity)
      (Real.sub_truncZero_nonneg_of_nonneg (mul_nonneg (by positivity) hx)))

/-- Nonpositive inputs have nonpositive slices: `x ≤ 0 → fixedPointSlice t x ℓ ≤ 0`. -/
theorem fixedPointSlice_nonpos_of_nonpos (t : ℕ) {x : ℝ} (hx : x ≤ 0) (ℓ : ℕ) :
    fixedPointSlice t x ℓ ≤ 0 := by
  have h := fixedPointSlice_nonneg_of_nonneg t (neg_nonneg.mpr hx) ℓ
  rw [fixedPointSlice_neg] at h; omega

/-- Because all slices share the weak sign of `x`, there is no sign cancellation in the weighted
slice sum: `∑_{ℓ = 1}^s 2 ^ (-ℓ * t) |d_{t, ℓ}(x)| = |∑_{ℓ = 1}^s 2 ^ (-ℓ * t) d_{t, ℓ}(x)|`. -/
theorem sum_abs_fixedPointSlice_eq_abs_sum (t : ℕ) (x : ℝ) (s : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * |(fixedPointSlice t x ℓ : ℝ)| =
      |∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| := by
  have hnn (y : ℝ) (hy : 0 ≤ y) :
      ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * |(fixedPointSlice t y ℓ : ℝ)| =
        |∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ)| := by
    have hterm (ℓ : ℕ) : 0 ≤ (fixedPointSlice t y ℓ : ℝ) := by
      exact_mod_cast fixedPointSlice_nonneg_of_nonneg t hy ℓ
    rw [abs_of_nonneg (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (by positivity) (hterm ℓ))]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [abs_of_nonneg (hterm ℓ)]
  rcases le_total 0 x with hx | hx
  · exact hnn x hx
  · simpa [fixedPointSlice_neg, mul_neg, Finset.sum_neg_distrib] using hnn (-x) (neg_nonneg.mpr hx)

/-- Prefix-sum contraction bound: `|∑_{ℓ = 1}^s 2 ^ (-ℓ * t) d_{t, ℓ}(x)| ≤ |x|`. -/
theorem abs_sum_fixedPointSlice_le_abs (t : ℕ) (x : ℝ) (s : ℕ) :
    |∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| ≤ |x| := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  · have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by positivity
    rw [sum_fixedPointSlice_eq_truncZero t x hs, abs_mul, abs_of_pos hzpos]
    calc (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * |(Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ)|
        ≤ (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * |(2 : ℝ) ^ (s * t) * x| :=
          mul_le_mul_of_nonneg_left (Real.abs_truncZero_le_abs _) hzpos.le
      _ = |x| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s * t)), ← mul_assoc,
            zpow_neg_natCast_mul_pow, one_mul]

/-- Weighted absolute-slice sum bound: `∑_{ℓ = 1}^s 2 ^ (-ℓ * t) |d_{t, ℓ}(x)| ≤ |x|`. -/
theorem sum_abs_fixedPointSlice_le_abs (t : ℕ) (x : ℝ) (s : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * |(fixedPointSlice t x ℓ : ℝ)| ≤ |x| := by
  rw [sum_abs_fixedPointSlice_eq_abs_sum]; exact abs_sum_fixedPointSlice_le_abs t x s

private lemma isSymSignedInt_truncZero_pow_two_mul_of_abs_lt_one (t : ℕ) {z : ℝ} (hz : |z| < 1) :
    IsSymSignedInt t (Real.truncZero ((2 : ℝ) ^ t * z)) := by
  have hnn (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
      IsSymSignedInt t (Real.truncZero ((2 : ℝ) ^ t * w)) := by
    have hmul0 : 0 ≤ (2 : ℝ) ^ t * w := mul_nonneg (by positivity) hw0
    have hmul1 : (2 : ℝ) ^ t * w < (((2 : ℤ) ^ t : ℤ) : ℝ) := by
      push_cast; exact mul_lt_of_lt_one_right (by positivity) hw1
    have hfl0 : 0 ≤ ⌊(2 : ℝ) ^ t * w⌋ := Int.floor_nonneg.mpr hmul0
    have hfl1 : ⌊(2 : ℝ) ^ t * w⌋ < (2 : ℤ) ^ t := Int.floor_lt.mpr hmul1
    rw [isSymSignedInt_iff, Real.truncZero_of_nonneg hmul0, abs_of_nonneg hfl0]; omega
  rcases le_total 0 z with hz0 | hz0
  · exact hnn z hz0 (abs_lt.mp hz).2
  · simpa [mul_neg, Real.truncZero_neg] using
      hnn (-z) (neg_nonneg.mpr hz0) (by linarith [(abs_lt.mp hz).1])

/-- Every slice of index `2 ≤ ℓ` lies in `IsSymSignedInt t` for any real input `x`. -/
theorem isSymSignedInt_fixedPointSlice_of_two_le (t : ℕ) (x : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsSymSignedInt t (fixedPointSlice t x ℓ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  rw [fixedPointSlice_succ_succ_eq_truncZero_rem]
  exact isSymSignedInt_truncZero_pow_two_mul_of_abs_lt_one t (Real.abs_sub_truncZero_lt_one _)

/-- Every slice of index `2 ≤ ℓ` lies in `IsTwosComplement t` for any real input `x`. -/
theorem isTwosComplement_fixedPointSlice_of_two_le (t : ℕ) (x : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsTwosComplement t (fixedPointSlice t x ℓ) :=
  (isSymSignedInt_fixedPointSlice_of_two_le t x hℓ).isTwosComplement

/-- Whenever `|x| < 1`, every slice `fixedPointSlice t x ℓ` belongs to `IsSymSignedInt t`. -/
theorem isSymSignedInt_fixedPointSlice_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) (ℓ : ℕ) :
    IsSymSignedInt t (fixedPointSlice t x ℓ) := by
  rcases ℓ with _ | _ | k
  · rw [fixedPointSlice_zero]; exact isSymSignedInt_zero t
  · rw [fixedPointSlice_one]; exact isSymSignedInt_truncZero_pow_two_mul_of_abs_lt_one t hx
  · exact isSymSignedInt_fixedPointSlice_of_two_le t x (by omega)

/-- Whenever `|x| < 1`, every slice `fixedPointSlice t x ℓ` belongs to `IsTwosComplement t`. -/
theorem isTwosComplement_fixedPointSlice_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) (ℓ : ℕ) :
    IsTwosComplement t (fixedPointSlice t x ℓ) :=
  (isSymSignedInt_fixedPointSlice_of_abs_lt_one t hx ℓ).isTwosComplement

/-- Truncation remainder bound after `s ≥ 1` slices:
`|(x : ℝ) - ∑_{ℓ = 1}^s 2 ^ (-ℓ * t) d_{t, ℓ}(x)| < 2 ^ (-s * t)`. -/
theorem abs_sub_sum_fixedPointSlice_lt (t : ℕ) (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| <
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by positivity
  rw [sum_fixedPointSlice_eq_truncZero t x hs,
    show x - (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ) =
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) *
        ((2 : ℝ) ^ (s * t) * x - (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ)) by
      rw [mul_sub, ← mul_assoc, zpow_neg_natCast_mul_pow, one_mul],
    abs_mul, abs_of_pos hzpos]
  exact mul_lt_of_lt_one_right hzpos (Real.abs_sub_truncZero_lt_one _)

/-- Truncation remainder bound for all `s : ℕ` whenever `|x| < 1`. -/
theorem abs_sub_sum_fixedPointSlice_lt_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) (s : ℕ) :
    |x - ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| <
      (2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hx
  · exact abs_sub_sum_fixedPointSlice_lt t x hs

/-- Partial-block contraction bound:
`|(∑_{ℓ = s₁ + 1}^{s₂} 2 ^ (-ℓ * t) d_{t, ℓ}(x))| ≤ |x|`. -/
theorem abs_sum_fixedPointSlice_Icc_le_abs (t : ℕ) (x : ℝ) (s₁ s₂ : ℕ) :
    |∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
      (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| ≤ |x| := by
  have hsub : Finset.Icc (s₁ + 1) s₂ ⊆ Finset.Icc 1 s₂ := Finset.Icc_subset_Icc_left (by omega)
  calc |∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
          (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)|
      ≤ ∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
          |(2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
          (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * |(fixedPointSlice t x ℓ : ℝ)| :=
        Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)))]
    _ ≤ ∑ ℓ ∈ Finset.Icc 1 s₂, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * |(fixedPointSlice t x ℓ : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ by positivity
    _ ≤ |x| := sum_abs_fixedPointSlice_le_abs t x s₂

/-- Tail-block bound for `|x| < 1`:
`|(∑_{ℓ = s₁ + 1}^{s₂} 2 ^ (-ℓ * t) d_{t, ℓ}(x))| < 2 ^ (-s₁ * t)`. -/
theorem abs_sum_fixedPointSlice_Icc_lt_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1)
    (s₁ s₂ : ℕ) :
    |∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
      (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ)| <
      (2 : ℝ) ^ (-((s₁ * t : ℕ) : ℤ)) := by
  have hnn (y : ℝ) (hy0 : 0 ≤ y) (hy1 : |y| < 1) :
      |∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
        (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ)| <
        (2 : ℝ) ^ (-((s₁ * t : ℕ) : ℤ)) := by
    by_cases hle : s₂ ≤ s₁
    · rw [Finset.Icc_eq_empty (by omega)]; simp only [Finset.sum_empty, abs_zero]; positivity
    · have hterm (ℓ : ℕ) : 0 ≤ (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ) :=
        mul_nonneg (by positivity) (by exact_mod_cast fixedPointSlice_nonneg_of_nonneg t hy0 ℓ)
      have htail_nn := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.Icc (s₁ + 1) s₂) ↦ hterm ℓ
      have hs₂_nn := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.Icc 1 s₂) ↦ hterm ℓ
      have hunion : Finset.Icc 1 s₁ ∪ Finset.Icc (s₁ + 1) s₂ = Finset.Icc 1 s₂ := by
        ext ℓ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 s₁) (Finset.Icc (s₁ + 1) s₂) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hsplit : (∑ ℓ ∈ Finset.Icc 1 s₁,
            (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ)) +
          (∑ ℓ ∈ Finset.Icc (s₁ + 1) s₂,
            (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ)) =
          ∑ ℓ ∈ Finset.Icc 1 s₂,
            (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ) := by
        rw [← Finset.sum_union hdisj, hunion]
      have hle_y : ∑ ℓ ∈ Finset.Icc 1 s₂,
          (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t y ℓ : ℝ) ≤ y := by
        have hab := abs_sum_fixedPointSlice_le_abs t y s₂
        rwa [abs_of_nonneg hs₂_nn, abs_of_nonneg hy0] at hab
      have hrem := (abs_lt.mp (abs_sub_sum_fixedPointSlice_lt_of_abs_lt_one t hy1 s₁)).2
      rw [abs_of_nonneg htail_nn]; linarith
  rcases le_total 0 x with hx0 | hx0
  · exact hnn x hx0 hx
  · simpa [fixedPointSlice_neg, mul_neg, Finset.sum_neg_distrib] using
      hnn (-x) (neg_nonneg.mpr hx0) (by simpa using hx)

/-- Exact reconstruction criterion for `1 ≤ s`:
`∑_{ℓ = 1}^s 2 ^ (-ℓ * t) d_{t, ℓ}(x) = x ↔ ∃ n : ℤ, 2 ^ (s * t) * x = n`. -/
theorem sum_fixedPointSlice_eq_self_iff (t : ℕ) (x : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = x ↔
      ∃ n : ℤ, (2 : ℝ) ^ (s * t) * x = (n : ℝ) := by
  rw [sum_fixedPointSlice_eq_truncZero t x hs,
    ← Real.truncZero_eq_self_iff (x := (2 : ℝ) ^ (s * t) * x)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← mul_assoc, zpow_neg_natCast_mul_pow, one_mul]⟩
  calc (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ)
      = (2 : ℝ) ^ (s * t) *
          ((2 : ℝ) ^ (-((s * t : ℕ) : ℤ)) * (Real.truncZero ((2 : ℝ) ^ (s * t) * x) : ℝ)) := by
        rw [← mul_assoc, pow_mul_zpow_neg_natCast, one_mul]
    _ = (2 : ℝ) ^ (s * t) * x := by rw [h]

/-- Exact reconstruction criterion for all `s : ℕ` whenever `|x| < 1`. -/
theorem sum_fixedPointSlice_eq_self_iff_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) (s : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = x ↔
      ∃ n : ℤ, (2 : ℝ) ^ (s * t) * x = (n : ℝ) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [Nat.zero_mul, pow_zero, one_mul]
    rw [show ∑ ℓ ∈ Finset.Icc 1 0,
      (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = 0 by simp]
    refine ⟨fun hx0 ↦ ⟨0, by simp [hx0.symm]⟩, ?_⟩
    rintro ⟨n, rfl⟩
    have hlt : |n| < 1 := by exact_mod_cast hx
    have hn : n = 0 := abs_eq_zero.mp (by linarith [abs_nonneg n])
    simp [hn]
  · exact sum_fixedPointSlice_eq_self_iff t x hs

private lemma exists_int_pow_mul_of_eq_intCast_mul_zpow_neg {t s : ℕ} {x : ℝ} {m w : ℤ}
    (hx_eq : x = (m : ℝ) * (2 : ℝ) ^ (-w)) (hw : w ≤ ((s * t : ℕ) : ℤ)) :
    ∃ n : ℤ, (2 : ℝ) ^ (s * t) * x = (n : ℝ) := by
  set k : ℕ := (((s * t : ℕ) : ℤ) - w).toNat
  have hk : ((s * t : ℕ) : ℤ) + -w = (k : ℤ) := by
    have hk' := (Int.toNat_of_nonneg (a := ((s * t : ℕ) : ℤ) - w) (by omega)).symm; linarith
  refine ⟨m * (2 : ℤ) ^ k, ?_⟩
  calc (2 : ℝ) ^ (s * t) * x = (m : ℝ) * ((2 : ℝ) ^ (s * t) * (2 : ℝ) ^ (-w)) := by rw [hx_eq]; ring
    _ = (m : ℝ) * (2 : ℝ) ^ k := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hk, zpow_natCast]
    _ = ((m * (2 : ℤ) ^ k : ℤ) : ℝ) := by push_cast; ring

/-- Dyadic exactness for `x = m * 2 ^ (-w)` with `|x| < 1` and `w ≤ s * t`: the `s`-slice
expansion reconstructs `x` with zero error. -/
theorem sum_fixedPointSlice_eq_self_of_eq_intCast_mul_zpow_neg (t s : ℕ) {x : ℝ}
    (hx : |x| < 1) {m w : ℤ} (hx_eq : x = (m : ℝ) * (2 : ℝ) ^ (-w))
    (hw : w ≤ ((s * t : ℕ) : ℤ)) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = x :=
  (sum_fixedPointSlice_eq_self_iff_of_abs_lt_one t hx s).mpr
    (exists_int_pow_mul_of_eq_intCast_mul_zpow_neg hx_eq hw)

/-- Dyadic exactness for `1 ≤ s` and `x = m * 2 ^ (-w)` with `w ≤ s * t`. -/
theorem sum_fixedPointSlice_eq_self_of_one_le_of_eq_intCast_mul_zpow_neg (t : ℕ) {s : ℕ}
    (hs : 1 ≤ s) {x : ℝ} {m w : ℤ} (hx_eq : x = (m : ℝ) * (2 : ℝ) ^ (-w))
    (hw : w ≤ ((s * t : ℕ) : ℤ)) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = x :=
  (sum_fixedPointSlice_eq_self_iff t x hs).mpr
    (exists_int_pow_mul_of_eq_intCast_mul_zpow_neg hx_eq hw)

/-- Significand factorization of a nonzero precision-`p` binary float (`1 ≤ p`) at its binade ULP
exponent `binadeExponent x + 1 - p`. -/
theorem exists_int_mul_zpow_binadeExponent_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : x ≠ 0) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  refine ⟨roundEven (x / (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ))), ?_⟩
  have hrn := rnBinade_eq_self_of_isBinaryFloat hp hx
  rwa [rnBinade_of_ne_zero p hx0, binadeUlp_of_ne_zero p hx0, eq_comm] at hrn

/-- Exact radix-`2 ^ t` reconstruction of any precision-`p` binary float (`1 ≤ p`) with `|x| < 1`
once `p - 1 - binadeExponent x ≤ s * t` holds whenever `x ≠ 0`. -/
theorem sum_fixedPointSlice_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (t s : ℕ) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx1 : |x| < 1)
    (hwidth : x ≠ 0 → (p : ℤ) - 1 - binadeExponent x ≤ ((s * t : ℕ) : ℤ)) :
    ∑ ℓ ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-((ℓ * t : ℕ) : ℤ)) * (fixedPointSlice t x ℓ : ℝ) = x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · obtain ⟨m, hm⟩ := exists_int_mul_zpow_binadeExponent_of_isBinaryFloat hp hx hx0
    refine sum_fixedPointSlice_eq_self_of_eq_intCast_mul_zpow_neg t s hx1
      (m := m) (w := (p : ℤ) - 1 - binadeExponent x) ?_ (hwidth hx0)
    rw [show -((p : ℤ) - 1 - binadeExponent x) = binadeExponent x + 1 - (p : ℤ) by ring]
    exact hm

end FixedPointSlice

end PaperLib.FloatingPoint

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Diagonal matrix scaling and outer-product Hadamard identity -/

section DiagHadamard

/-- Two-sided diagonal matrix scaling equals entrywise Hadamard multiplication by the outer product
`vecMulVec α β`: `diagonal α * M * diagonal β = hadamard (vecMulVec α β) M`. -/
theorem diagonal_mul_mul_diagonal {I J R : Type*} [NonUnitalCommSemiring R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (α : I → R) (β : J → R) (M : Matrix I J R) :
    diagonal α * M * diagonal β = hadamard (vecMulVec α β) M := by
  ext i j
  rw [mul_diagonal, diagonal_mul, hadamard_apply, vecMulVec_apply, mul_right_comm]

/-- `Matrix.entryAbs` distributes over entrywise Hadamard multiplication. -/
@[simp, grind =] theorem entryAbs_hadamard {I J : Type*} (A B : Matrix I J ℝ) :
    entryAbs (hadamard A B) = hadamard (entryAbs A) (entryAbs B) := by ext i j; simp [abs_mul]

/-- `Matrix.entryAbs` commutes with `Matrix.vecMulVec`. -/
@[simp, grind =] theorem entryAbs_vecMulVec {I J : Type*} (α : I → ℝ) (β : J → ℝ) :
    entryAbs (vecMulVec α β) = vecMulVec (fun i ↦ |α i|) (fun j ↦ |β j|) := by
  ext i j; simp [vecMulVec_apply, abs_mul]

/-- `Matrix.entryAbs` commutes with `Matrix.diagonal`. -/
@[simp, grind =] theorem entryAbs_diagonal {I : Type*} [DecidableEq I] (α : I → ℝ) :
    entryAbs (diagonal α) = diagonal (fun i ↦ |α i|) := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Entrywise absolute value commutes with two-sided diagonal matrix scaling. -/
theorem entryAbs_diagonal_mul_mul_diagonal {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (α : I → ℝ) (β : J → ℝ) (M : Matrix I J ℝ) :
    entryAbs (diagonal α * M * diagonal β) =
      diagonal (fun i ↦ |α i|) * entryAbs M * diagonal (fun j ↦ |β j|) := by
  rw [diagonal_mul_mul_diagonal, diagonal_mul_mul_diagonal, entryAbs_hadamard, entryAbs_vecMulVec]

end DiagHadamard

end PaperLib.Matrix
