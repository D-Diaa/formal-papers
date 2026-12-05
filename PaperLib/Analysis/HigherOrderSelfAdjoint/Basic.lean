module

public import PaperLib.Analysis.OperatorTheory.ElementaryOperator.Basic
public import PaperLib.Analysis.MIsometry.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Higher-Order Self-Adjoint Operators, Skew Operators, and Isometries

Foundational operator-algebraic theory of `m`-self-adjoint, skew `m`-self-adjoint, and
`m`-isometric (`ContinuousLinearMap.IsMIsometry` from `PaperLib.Analysis.MIsometry.Basic`)
bounded linear operators on a complex Hilbert space `H`. For `T : H →L[ℂ] H` and `m : ℕ`, we define
the hereditary defects `mSelfAdjointDefect`, `mSkewSelfAdjointDefect`, and `mIsometryDefect` (and
prove `mIsometryDefect_eq_aglerDefect`), the predicates `IsMSelfAdjoint` and `IsSkewMSelfAdjoint`,
and the operator Cayley transform `cayleyTransform`. We prove elementary-operator power
representations, step recurrences, low-order characterizations, order monotonicity,
scalar/shift/`I`-twist/adjoint symmetries, unitary-equivalence invariance, closed invariant-subspace
compression, nilpotent and commuting-sum bounds, power and real-polynomial stability, operator-norm
closedness, and the `2 × 2` Jordan benchmark witness `jordanNilpotentTwo`.

## Main declarations

* `ContinuousLinearMap.mSelfAdjointDefect`, `ContinuousLinearMap.IsMSelfAdjoint`,
  `ContinuousLinearMap.mSkewSelfAdjointDefect`, `ContinuousLinearMap.IsSkewMSelfAdjoint`,
  `ContinuousLinearMap.mIsometryDefect`, `ContinuousLinearMap.mIsometryDefect_eq_aglerDefect`,
  `ContinuousLinearMap.isMIsometry_iff_mIsometryDefect`, `ContinuousLinearMap.cayleyTransform`.
* `ContinuousLinearMap.mSelfAdjointDefect_eq_genDerivation_pow`,
  `ContinuousLinearMap.mSkewSelfAdjointDefect_eq_genDerivation_pow`,
  `ContinuousLinearMap.mIsometryDefect_eq_elementaryMul_sub_one_pow`,
  `ContinuousLinearMap.mSelfAdjointDefect_succ`, `ContinuousLinearMap.mSkewSelfAdjointDefect_succ`,
  `ContinuousLinearMap.mIsometryDefect_succ`, `ContinuousLinearMap.IsMSelfAdjoint.mono`,
  `ContinuousLinearMap.IsSkewMSelfAdjoint.mono`.
* `ContinuousLinearMap.IsMSelfAdjoint.restrict`, `ContinuousLinearMap.IsSkewMSelfAdjoint.restrict`,
  `ContinuousLinearMap.IsMIsometry.restrict`.
* `ContinuousLinearMap.IsMSelfAdjoint.of_pow_eq_zero`,
  `ContinuousLinearMap.IsMSelfAdjoint.add_of_commute`,
  `ContinuousLinearMap.isMIsometry_smul_one_add_of_pow_eq_zero`,
  `ContinuousLinearMap.IsMSelfAdjoint.pow`,
  `ContinuousLinearMap.IsMSelfAdjoint.aeval_of_coeff_im_eq_zero`,
  `ContinuousLinearMap.IsMSelfAdjoint.aeval_real`.
* `ContinuousLinearMap.isClosed_setOf_isMSelfAdjoint`,
  `ContinuousLinearMap.isClosed_setOf_isSkewMSelfAdjoint`,
  `ContinuousLinearMap.isClosed_setOf_isMIsometry`, `ContinuousLinearMap.jordanNilpotentTwo`.
-/

@[expose] public section

noncomputable section

open PaperLib.ContinuousLinearMap
open scoped Polynomial InnerProductSpace

namespace ContinuousLinearMap

/-! ## Core definitions and basic equivalences -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `m`-self-adjoint defect operator
`∑ k ∈ Finset.range (m + 1), ((-1)^(m - k) * m.choose k) • ((star T)^k * T^(m - k))`. -/
def mSelfAdjointDefect (m : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • ((star T) ^ k * T ^ (m - k))

theorem mSelfAdjointDefect_def (m : ℕ) (T : H →L[ℂ] H) :
    T.mSelfAdjointDefect m = ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • ((star T) ^ k * T ^ (m - k)) := rfl

/-- A bounded operator `T : H →L[ℂ] H` is `m`-self-adjoint if `T.mSelfAdjointDefect m = 0`. -/
def IsMSelfAdjoint (m : ℕ) (T : H →L[ℂ] H) : Prop := T.mSelfAdjointDefect m = 0

theorem isMSelfAdjoint_def (m : ℕ) (T : H →L[ℂ] H) :
    T.IsMSelfAdjoint m = (T.mSelfAdjointDefect m = 0) := rfl

@[simp, grind =] theorem isMSelfAdjoint_iff {m : ℕ} {T : H →L[ℂ] H} :
    T.IsMSelfAdjoint m ↔ T.mSelfAdjointDefect m = 0 := Iff.rfl

/-- The skew `m`-self-adjoint defect operator
`∑ k ∈ Finset.range (m + 1), (m.choose k) • ((star T)^k * T^(m - k))`. -/
def mSkewSelfAdjointDefect (m : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) • ((star T) ^ k * T ^ (m - k))

theorem mSkewSelfAdjointDefect_def (m : ℕ) (T : H →L[ℂ] H) :
    T.mSkewSelfAdjointDefect m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) • ((star T) ^ k * T ^ (m - k)) := rfl

/-- A bounded operator `T : H →L[ℂ] H` is skew `m`-self-adjoint if `Complex.I • T` is
`m`-self-adjoint. -/
def IsSkewMSelfAdjoint (m : ℕ) (T : H →L[ℂ] H) : Prop := (Complex.I • T).IsMSelfAdjoint m

theorem isSkewMSelfAdjoint_def (m : ℕ) (T : H →L[ℂ] H) :
    T.IsSkewMSelfAdjoint m = (Complex.I • T).IsMSelfAdjoint m := rfl

theorem isSkewMSelfAdjoint_iff {m : ℕ} {T : H →L[ℂ] H} :
    T.IsSkewMSelfAdjoint m ↔ (Complex.I • T).IsMSelfAdjoint m := Iff.rfl

/-- Scaling `T` by `Complex.I` intertwines `mSelfAdjointDefect` and `mSkewSelfAdjointDefect` up to
`(-Complex.I) ^ m`. -/
theorem mSelfAdjointDefect_I_smul (m : ℕ) (T : H →L[ℂ] H) :
    (Complex.I • T).mSelfAdjointDefect m = (-Complex.I) ^ m • T.mSkewSelfAdjointDefect m := by
  rw [mSelfAdjointDefect_def, mSkewSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_smul, Complex.star_def, Complex.conj_I, smul_pow, smul_pow, smul_mul_smul_comm,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  congr 1; push_cast
  have hpow : (-1 : ℂ) ^ (m - k) * ((-Complex.I) ^ k * Complex.I ^ (m - k)) = (-Complex.I) ^ m := by
    calc (-1 : ℂ) ^ (m - k) * ((-Complex.I) ^ k * Complex.I ^ (m - k))
        = (-Complex.I) ^ k * ((-1 : ℂ) * Complex.I) ^ (m - k) := by rw [mul_pow]; ring
      _ = (-Complex.I) ^ m := by rw [neg_one_mul, ← pow_add, Nat.add_sub_of_le hkm]
  calc ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * ((-Complex.I) ^ k * Complex.I ^ (m - k))
      = ((-1 : ℂ) ^ (m - k) * ((-Complex.I) ^ k * Complex.I ^ (m - k))) * (m.choose k : ℂ) := by
        ring
    _ = (-Complex.I) ^ m * (m.choose k : ℂ) := by rw [hpow]

@[simp, grind =] theorem isSkewMSelfAdjoint_iff_defect {m : ℕ} {T : H →L[ℂ] H} :
    T.IsSkewMSelfAdjoint m ↔ T.mSkewSelfAdjointDefect m = 0 := by
  have hne : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [isSkewMSelfAdjoint_def, isMSelfAdjoint_iff, mSelfAdjointDefect_I_smul, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

/-- The `m`-isometry defect operator
`∑ k ∈ Finset.range (m + 1), ((-1)^(m - k) * m.choose k) • ((star T)^k * T^k)`. -/
def mIsometryDefect (m : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • ((star T) ^ k * T ^ k)

theorem mIsometryDefect_def (m : ℕ) (T : H →L[ℂ] H) :
    T.mIsometryDefect m = ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ)) • ((star T) ^ k * T ^ k) := rfl

/-- `mIsometryDefect m T` agrees with the Agler–Stankus defect `aglerDefect m T`. -/
theorem mIsometryDefect_eq_aglerDefect (m : ℕ) (T : H →L[ℂ] H) :
    T.mIsometryDefect m = aglerDefect m T := by
  rw [mIsometryDefect_def, aglerDefect_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_zsmul, ← star_eq_adjoint, mul_def]

/-- Characterization of `T.IsMIsometry m` via `T.mIsometryDefect m = 0`. -/
theorem isMIsometry_iff_mIsometryDefect {m : ℕ} {T : H →L[ℂ] H} :
    T.IsMIsometry m ↔ T.mIsometryDefect m = 0 := by
  rw [isMIsometry_iff, mIsometryDefect_eq_aglerDefect]

end Definitions

section CayleyTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator Cayley transform `(T + 1) * Ring.inverse (T - 1)` of `T : H →L[ℂ] H`. -/
def cayleyTransform (T : H →L[ℂ] H) : H →L[ℂ] H := (T + 1) * Ring.inverse (T - 1)

theorem cayleyTransform_def (T : H →L[ℂ] H) :
    T.cayleyTransform = (T + 1) * Ring.inverse (T - 1) := rfl

end CayleyTransform

/-! ## Elementary-operator representation, recurrences, low orders, and monotonicity -/

section ElementaryBridge

private lemma one_eq_zero_iff_subsingleton {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] : (1 : E →L[ℂ] E) = 0 ↔ Subsingleton E := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact (by simpa using DFunLike.congr_fun h x : x = 0).trans
    (by simpa using DFunLike.congr_fun h y : y = 0).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Representation of `T.mSelfAdjointDefect m` as `(genDerivation (star T) T ^ m) 1`. -/
theorem mSelfAdjointDefect_eq_genDerivation_pow (m : ℕ) (T : H →L[ℂ] H) :
    T.mSelfAdjointDefect m = (genDerivation (star T) T ^ m) 1 := by
  rw [genDerivation_pow_apply, ← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
  rw [mSelfAdjointDefect_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hkm, Nat.choose_symm hkm, ← Int.cast_smul_eq_zsmul ℂ]; push_cast; rfl

/-- Representation of `T.mSkewSelfAdjointDefect m` as `(genDerivation (star T) (-T) ^ m) 1`. -/
theorem mSkewSelfAdjointDefect_eq_genDerivation_pow (m : ℕ) (T : H →L[ℂ] H) :
    T.mSkewSelfAdjointDefect m = (genDerivation (star T) (-T) ^ m) 1 := by
  rw [genDerivation_pow_apply, ← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
  rw [mSkewSelfAdjointDefect_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hkm, Nat.choose_symm hkm, ← Int.cast_smul_eq_zsmul ℂ]
  have hneg : (-T) ^ (m - k) = (-1 : ℂ) ^ (m - k) • T ^ (m - k) := by
    rw [← neg_one_smul ℂ T, smul_pow]
  change (m.choose k : ℂ) • ((star T) ^ k * T ^ (m - k)) =
    ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) • (((star T) ^ k).comp ((1 : H →L[ℂ] H).comp
      ((-T) ^ (m - k))))
  have hexp : (((star T) ^ k).comp ((1 : H →L[ℂ] H).comp ((-T) ^ (m - k)))) =
      (-1 : ℂ) ^ (m - k) • ((star T) ^ k * T ^ (m - k)) := by
    rw [one_def, id_comp, hneg, comp_smul]; rfl
  rw [hexp, smul_smul]; congr 1
  calc (m.choose k : ℂ) = ((-1 : ℂ) * (-1 : ℂ)) ^ (m - k) * (m.choose k : ℂ) := by norm_num
    _ = ((-1 : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (-1 : ℂ) ^ (m - k) := by rw [mul_pow]; ring

/-- Representation of `T.mIsometryDefect m` as `((elementaryMul (star T) T - 1) ^ m) 1`. -/
theorem mIsometryDefect_eq_elementaryMul_sub_one_pow (m : ℕ) (T : H →L[ℂ] H) :
    T.mIsometryDefect m = ((elementaryMul (star T) T - 1) ^ m) 1 := by
  have hcomm : Commute (elementaryMul (star T) T) (-1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :=
    (Commute.one_right (elementaryMul (star T) T)).neg_right
  rw [sub_eq_add_neg, hcomm.add_pow m, sum_apply, mIsometryDefect_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg1 : ((-1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) ^ (m - k)) 1 =
      (-1 : ℂ) ^ (m - k) • (1 : H →L[ℂ] H) := by
    rw [← neg_one_smul ℂ (1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)), smul_pow, one_pow]; rfl
  conv_rhs =>
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_apply, mul_def, comp_apply,
      elementaryMul_pow, hneg1, map_smul, elementaryMul_apply_eq_mul, mul_one, smul_smul]
  rw [← Int.cast_smul_eq_zsmul ℂ]; congr 1; push_cast; ring

@[simp, grind =] theorem mSelfAdjointDefect_zero (T : H →L[ℂ] H) : T.mSelfAdjointDefect 0 = 1 := by
  rw [mSelfAdjointDefect_eq_genDerivation_pow, pow_zero]; rfl

@[simp, grind =] theorem mSelfAdjointDefect_one (T : H →L[ℂ] H) :
    T.mSelfAdjointDefect 1 = star T - T := by
  rw [mSelfAdjointDefect_eq_genDerivation_pow, pow_one, genDerivation_apply_eq_mul_sub, mul_one,
    one_mul]

/-- Step recurrence `D_{m+1}(T) = T^* D_m(T) - D_m(T) T`. -/
theorem mSelfAdjointDefect_succ (m : ℕ) (T : H →L[ℂ] H) :
    T.mSelfAdjointDefect (m + 1) =
      star T * T.mSelfAdjointDefect m - T.mSelfAdjointDefect m * T := by
  rw [mSelfAdjointDefect_eq_genDerivation_pow, pow_succ', mul_def, comp_apply,
    ← mSelfAdjointDefect_eq_genDerivation_pow, genDerivation_apply_eq_mul_sub]

@[simp, grind =] theorem mSkewSelfAdjointDefect_zero (T : H →L[ℂ] H) :
    T.mSkewSelfAdjointDefect 0 = 1 := by
  rw [mSkewSelfAdjointDefect_eq_genDerivation_pow, pow_zero]; rfl

@[simp, grind =] theorem mSkewSelfAdjointDefect_one (T : H →L[ℂ] H) :
    T.mSkewSelfAdjointDefect 1 = star T + T := by
  rw [mSkewSelfAdjointDefect_eq_genDerivation_pow, pow_one, genDerivation_apply_eq_mul_sub,
    mul_one, one_mul, sub_neg_eq_add]

/-- Step recurrence `D^+_{m+1}(T) = T^* D^+_m(T) + D^+_m(T) T`. -/
theorem mSkewSelfAdjointDefect_succ (m : ℕ) (T : H →L[ℂ] H) :
    T.mSkewSelfAdjointDefect (m + 1) =
      star T * T.mSkewSelfAdjointDefect m + T.mSkewSelfAdjointDefect m * T := by
  rw [mSkewSelfAdjointDefect_eq_genDerivation_pow, pow_succ', mul_def, comp_apply,
    ← mSkewSelfAdjointDefect_eq_genDerivation_pow, genDerivation_apply_eq_mul_sub, mul_neg,
    sub_neg_eq_add]

@[simp, grind =] theorem mIsometryDefect_zero (T : H →L[ℂ] H) : T.mIsometryDefect 0 = 1 := by
  rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, pow_zero]; rfl

@[simp, grind =] theorem mIsometryDefect_one (T : H →L[ℂ] H) :
    T.mIsometryDefect 1 = star T * T - 1 := by
  rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, pow_one, sub_apply, elementaryMul_apply_eq_mul,
    mul_one, one_def, id_apply]

/-- Step recurrence `B_{m+1}(T) = T^* B_m(T) T - B_m(T)`. -/
theorem mIsometryDefect_succ (m : ℕ) (T : H →L[ℂ] H) :
    T.mIsometryDefect (m + 1) = star T * T.mIsometryDefect m * T - T.mIsometryDefect m := by
  rw [mIsometryDefect_eq_elementaryMul_sub_one_pow, pow_succ', mul_def, comp_apply,
    ← mIsometryDefect_eq_elementaryMul_sub_one_pow, sub_apply, elementaryMul_apply_eq_mul,
    one_def, id_apply]

theorem isMSelfAdjoint_zero_iff {T : H →L[ℂ] H} : T.IsMSelfAdjoint 0 ↔ Subsingleton H := by
  rw [isMSelfAdjoint_iff, mSelfAdjointDefect_zero, one_eq_zero_iff_subsingleton]

theorem isSkewMSelfAdjoint_zero_iff {T : H →L[ℂ] H} :
    T.IsSkewMSelfAdjoint 0 ↔ Subsingleton H := by
  rw [isSkewMSelfAdjoint_iff_defect, mSkewSelfAdjointDefect_zero, one_eq_zero_iff_subsingleton]

theorem isMIsometry_zero_iff {T : H →L[ℂ] H} : T.IsMIsometry 0 ↔ Subsingleton H := by
  rw [isMIsometry_iff_mIsometryDefect, mIsometryDefect_zero, one_eq_zero_iff_subsingleton]

theorem isMSelfAdjoint_one_iff_star_eq {T : H →L[ℂ] H} : T.IsMSelfAdjoint 1 ↔ star T = T := by
  rw [isMSelfAdjoint_iff, mSelfAdjointDefect_one, sub_eq_zero]

theorem isMSelfAdjoint_one_iff {T : H →L[ℂ] H} : T.IsMSelfAdjoint 1 ↔ IsSelfAdjoint T := by
  rw [isMSelfAdjoint_one_iff_star_eq, isSelfAdjoint_iff]

theorem isSkewMSelfAdjoint_one_iff {T : H →L[ℂ] H} : T.IsSkewMSelfAdjoint 1 ↔ star T = -T := by
  rw [isSkewMSelfAdjoint_iff_defect, mSkewSelfAdjointDefect_one, add_eq_zero_iff_eq_neg]

theorem isMIsometry_one_iff {T : H →L[ℂ] H} : T.IsMIsometry 1 ↔ star T * T = 1 := by
  rw [isMIsometry_iff_mIsometryDefect, mIsometryDefect_one, sub_eq_zero]

/-- Order monotonicity for `m`-self-adjoint operators (`m ≤ n`). -/
theorem IsMSelfAdjoint.mono {m n : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) (hmn : m ≤ n) :
    T.IsMSelfAdjoint n := by
  rw [isMSelfAdjoint_iff] at hT ⊢
  induction n, hmn using Nat.le_induction with
  | base => exact hT
  | succ k _ ih => rw [mSelfAdjointDefect_succ, ih, mul_zero, zero_mul, sub_zero]

/-- Order monotonicity for skew `m`-self-adjoint operators (`m ≤ n`). -/
theorem IsSkewMSelfAdjoint.mono {m n : ℕ} {T : H →L[ℂ] H} (hT : T.IsSkewMSelfAdjoint m)
    (hmn : m ≤ n) : T.IsSkewMSelfAdjoint n := IsMSelfAdjoint.mono hT hmn

end ElementaryBridge

/-! ## Algebraic closure: constants, adjoints, scalars, twists, and shifts -/

section AlgebraicClosure

private lemma neg_one_pow_mul_sub {m k : ℕ} (hkm : k ≤ m) :
    (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - k) = (-1 : ℤ) ^ k := by
  have h2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (m - k) = (-1 : ℤ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  calc (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - k)
      = (-1 : ℤ) ^ k * ((-1 : ℤ) * (-1 : ℤ)) ^ (m - k) := by rw [← h2, mul_assoc, ← mul_pow]
    _ = (-1 : ℤ) ^ k := by norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For `1 ≤ m`, the zero operator is `m`-self-adjoint. -/
theorem isMSelfAdjoint_zero {m : ℕ} (hm : 1 ≤ m) : (0 : H →L[ℂ] H).IsMSelfAdjoint m :=
  (isMSelfAdjoint_one_iff.mpr (IsSelfAdjoint.zero (H →L[ℂ] H))).mono hm

/-- For `1 ≤ m`, the identity operator `1` is `m`-self-adjoint. -/
theorem isMSelfAdjoint_one {m : ℕ} (hm : 1 ≤ m) : (1 : H →L[ℂ] H).IsMSelfAdjoint m :=
  (isMSelfAdjoint_one_iff.mpr (IsSelfAdjoint.one (H →L[ℂ] H))).mono hm

/-- For `1 ≤ m`, the zero operator is skew `m`-self-adjoint. -/
theorem isSkewMSelfAdjoint_zero {m : ℕ} (hm : 1 ≤ m) : (0 : H →L[ℂ] H).IsSkewMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_def, smul_zero]; exact isMSelfAdjoint_zero hm

/-- For `1 ≤ m`, the identity operator `1` is an `m`-isometry. -/
theorem isMIsometry_one {m : ℕ} (hm : 1 ≤ m) : (1 : H →L[ℂ] H).IsMIsometry m :=
  (isMIsometry_one_iff.mpr (by simp)).mono hm

/-- Adjoint parity `star (T.mSelfAdjointDefect m) = (-1) ^ m • T.mSelfAdjointDefect m`. -/
theorem star_mSelfAdjointDefect (m : ℕ) (T : H →L[ℂ] H) :
    star (T.mSelfAdjointDefect m) = (-1 : ℤ) ^ m • T.mSelfAdjointDefect m := by
  conv_lhs => rw [mSelfAdjointDefect_def, star_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; rw [mSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_zsmul, star_mul, star_pow, star_pow, star_star, Nat.sub_sub_self hkm,
    Nat.choose_symm hkm, smul_smul, ← mul_assoc, neg_one_pow_mul_sub hkm]

/-- The skew `m`-self-adjoint defect is self-adjoint. -/
theorem star_mSkewSelfAdjointDefect (m : ℕ) (T : H →L[ℂ] H) :
    star (T.mSkewSelfAdjointDefect m) = T.mSkewSelfAdjointDefect m := by
  conv_lhs => rw [mSkewSelfAdjointDefect_def, star_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; rw [mSkewSelfAdjointDefect_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_zsmul, star_mul, star_pow, star_pow, star_star, Nat.sub_sub_self hkm,
    Nat.choose_symm hkm]

/-- The `m`-isometry defect is self-adjoint. -/
theorem star_mIsometryDefect (m : ℕ) (T : H →L[ℂ] H) :
    star (T.mIsometryDefect m) = T.mIsometryDefect m := by
  conv_lhs => rw [mIsometryDefect_def, star_sum]
  rw [mIsometryDefect_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_zsmul, star_mul, star_pow, star_pow, star_star]

/-- For a normal operator `T`, `(star T).mSelfAdjointDefect m = star (T.mSelfAdjointDefect m)`. -/
theorem mSelfAdjointDefect_star (m : ℕ) (T : H →L[ℂ] H) [IsStarNormal T] :
    (star T).mSelfAdjointDefect m = star (T.mSelfAdjointDefect m) := by
  rw [star_mSelfAdjointDefect]; conv_lhs => rw [mSelfAdjointDefect_def, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; rw [mSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_star, Nat.sub_sub_self hkm, Nat.choose_symm hkm,
    ((IsStarNormal.star_comm_self (x := T)).symm.pow_pow (m - k) k).eq, smul_smul, ← mul_assoc,
    neg_one_pow_mul_sub hkm]

theorem isMSelfAdjoint_star_iff (m : ℕ) (T : H →L[ℂ] H) [IsStarNormal T] :
    (star T).IsMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff, isMSelfAdjoint_iff, mSelfAdjointDefect_star, star_eq_zero]

theorem isSkewMSelfAdjoint_star_iff (m : ℕ) (T : H →L[ℂ] H) [IsStarNormal T] :
    (star T).IsSkewMSelfAdjoint m ↔ T.IsSkewMSelfAdjoint m := by
  have hskew : (star T).mSkewSelfAdjointDefect m = star (T.mSkewSelfAdjointDefect m) := by
    rw [star_mSkewSelfAdjointDefect]
    conv_lhs => rw [mSkewSelfAdjointDefect_def, ← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]; rw [mSkewSelfAdjointDefect_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [star_star, Nat.sub_sub_self hkm, Nat.choose_symm hkm,
      ((IsStarNormal.star_comm_self (x := T)).symm.pow_pow (m - k) k).eq]
  rw [isSkewMSelfAdjoint_iff_defect, isSkewMSelfAdjoint_iff_defect, hskew, star_eq_zero]

/-- Scaling `T` by `(r : ℂ)` for `r : ℝ` multiplies `mSelfAdjointDefect m` by `(r : ℂ) ^ m`. -/
theorem mSelfAdjointDefect_ofReal_smul (m : ℕ) (T : H →L[ℂ] H) (r : ℝ) :
    ((r : ℂ) • T).mSelfAdjointDefect m = (r : ℂ) ^ m • T.mSelfAdjointDefect m := by
  conv_lhs => rw [mSelfAdjointDefect_def]
  rw [mSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_pow, smul_pow, smul_mul_smul_comm,
    ← pow_add, Nat.add_sub_of_le hkm, smul_comm]

/-- Negating `T` scales `mSelfAdjointDefect m` by `(-1) ^ m`. -/
theorem mSelfAdjointDefect_neg (m : ℕ) (T : H →L[ℂ] H) :
    (-T).mSelfAdjointDefect m = (-1 : ℤ) ^ m • T.mSelfAdjointDefect m := by
  simpa [← Int.cast_smul_eq_zsmul ℂ] using mSelfAdjointDefect_ofReal_smul m T (-1)

/-- If `T` is `m`-self-adjoint, then `-T` is `m`-self-adjoint. -/
theorem IsMSelfAdjoint.neg {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) :
    (-T).IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff] at hT ⊢; rw [mSelfAdjointDefect_neg, hT, smul_zero]

theorem isMSelfAdjoint_neg_iff {m : ℕ} {T : H →L[ℂ] H} :
    (-T).IsMSelfAdjoint m ↔ T.IsMSelfAdjoint m :=
  ⟨fun h ↦ neg_neg T ▸ h.neg, IsMSelfAdjoint.neg⟩

/-- Negating `T` scales `mSkewSelfAdjointDefect m` by `(-1) ^ m`. -/
theorem mSkewSelfAdjointDefect_neg (m : ℕ) (T : H →L[ℂ] H) :
    (-T).mSkewSelfAdjointDefect m = (-1 : ℤ) ^ m • T.mSkewSelfAdjointDefect m := by
  conv_lhs => rw [mSkewSelfAdjointDefect_def]
  rw [mSkewSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_neg, ← neg_one_smul ℂ (star T), ← neg_one_smul ℂ T, smul_pow, smul_pow,
    smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hkm, ← Int.cast_smul_eq_zsmul ℂ,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  congr 1; push_cast; ring

/-- If `T` is skew `m`-self-adjoint, then `-T` is skew `m`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.neg {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsSkewMSelfAdjoint m) :
    (-T).IsSkewMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_iff_defect] at hT ⊢; rw [mSkewSelfAdjointDefect_neg, hT, smul_zero]

theorem isSkewMSelfAdjoint_neg_iff {m : ℕ} {T : H →L[ℂ] H} :
    (-T).IsSkewMSelfAdjoint m ↔ T.IsSkewMSelfAdjoint m :=
  ⟨fun h ↦ neg_neg T ▸ h.neg, IsSkewMSelfAdjoint.neg⟩

/-- Scaling `T` by a unimodular complex scalar leaves `mIsometryDefect m` unchanged. -/
theorem mIsometryDefect_smul_of_norm_eq_one (m : ℕ) (T : H →L[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) :
    (c • T).mIsometryDefect m = T.mIsometryDefect m := by
  have hcc : star c * c = 1 := by rw [Complex.star_def, mul_comm, Complex.mul_conj', hc]; norm_num
  conv_lhs => rw [mIsometryDefect_def]
  rw [mIsometryDefect_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [star_smul, smul_pow, smul_pow, smul_mul_smul_comm, ← mul_pow, hcc, one_pow, one_smul]

/-- Negating `T` leaves `mIsometryDefect m` unchanged. -/
theorem mIsometryDefect_neg (m : ℕ) (T : H →L[ℂ] H) :
    (-T).mIsometryDefect m = T.mIsometryDefect m := by
  rw [← neg_one_smul ℂ T]; exact mIsometryDefect_smul_of_norm_eq_one m T (by simp)

theorem isMIsometry_neg_iff {m : ℕ} {T : H →L[ℂ] H} :
    (-T).IsMIsometry m ↔ T.IsMIsometry m := by
  simp only [isMIsometry_iff_mIsometryDefect, mIsometryDefect_neg]

/-- Scaling an `m`-isometry by a unimodular complex scalar yields an `m`-isometry. -/
theorem IsMIsometry.smul_of_norm_eq_one {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMIsometry m)
    {c : ℂ} (hc : ‖c‖ = 1) : (c • T).IsMIsometry m := by
  simp only [isMIsometry_iff_mIsometryDefect] at hT ⊢
  rw [mIsometryDefect_smul_of_norm_eq_one m T hc, hT]

theorem isMIsometry_smul_iff_of_norm_eq_one {m : ℕ} {T : H →L[ℂ] H} {c : ℂ} (hc : ‖c‖ = 1) :
    (c • T).IsMIsometry m ↔ T.IsMIsometry m := by
  simp only [isMIsometry_iff_mIsometryDefect, mIsometryDefect_smul_of_norm_eq_one m T hc]

theorem isMIsometry_I_smul_iff {m : ℕ} {T : H →L[ℂ] H} :
    (Complex.I • T).IsMIsometry m ↔ T.IsMIsometry m :=
  isMIsometry_smul_iff_of_norm_eq_one Complex.norm_I

theorem isMIsometry_neg_I_smul_iff {m : ℕ} {T : H →L[ℂ] H} :
    ((-Complex.I) • T).IsMIsometry m ↔ T.IsMIsometry m :=
  isMIsometry_smul_iff_of_norm_eq_one (by simp)

/-- Real-coerced complex scalar multiplication preserves `m`-self-adjointness. -/
theorem IsMSelfAdjoint.ofReal_smul {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) (r : ℝ) :
    ((r : ℂ) • T).IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff] at hT ⊢; rw [mSelfAdjointDefect_ofReal_smul, hT, smul_zero]

/-- Real scalar multiplication preserves `m`-self-adjointness. -/
theorem IsMSelfAdjoint.real_smul {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) (r : ℝ) :
    (r • T).IsMSelfAdjoint m := by rw [← algebraMap_smul ℂ r T]; exact hT.ofReal_smul r

/-- Real-coerced complex scalar multiplication preserves skew `m`-self-adjointness. -/
theorem IsSkewMSelfAdjoint.ofReal_smul {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsSkewMSelfAdjoint m) (r : ℝ) : ((r : ℂ) • T).IsSkewMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_def, smul_comm]; exact IsMSelfAdjoint.ofReal_smul hT r

/-- Real scalar multiplication preserves skew `m`-self-adjointness. -/
theorem IsSkewMSelfAdjoint.real_smul {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsSkewMSelfAdjoint m) (r : ℝ) : (r • T).IsSkewMSelfAdjoint m := by
  rw [← algebraMap_smul ℂ r T]; exact hT.ofReal_smul r

/-- Scaling `T` by `Complex.I` intertwines `mSkewSelfAdjointDefect` with `mSelfAdjointDefect` up to
`(-Complex.I) ^ m`. -/
theorem mSkewSelfAdjointDefect_I_smul (m : ℕ) (T : H →L[ℂ] H) :
    (Complex.I • T).mSkewSelfAdjointDefect m = (-Complex.I) ^ m • T.mSelfAdjointDefect m := by
  rw [mSkewSelfAdjointDefect_def, mSelfAdjointDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [star_smul, Complex.star_def, Complex.conj_I, smul_pow, smul_pow, smul_mul_smul_comm,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  congr 1; push_cast
  have hI : Complex.I ^ (m - k) = (-1 : ℂ) ^ (m - k) * (-Complex.I) ^ (m - k) := by
    rw [← mul_pow]; congr 1; ring
  have hpow : (-Complex.I) ^ k * Complex.I ^ (m - k) = (-Complex.I) ^ m * (-1 : ℂ) ^ (m - k) := by
    calc (-Complex.I) ^ k * Complex.I ^ (m - k)
        = ((-Complex.I) ^ k * (-Complex.I) ^ (m - k)) * (-1 : ℂ) ^ (m - k) := by rw [hI]; ring
      _ = (-Complex.I) ^ m * (-1 : ℂ) ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [mul_comm (m.choose k : ℂ), hpow]; ring

theorem isSkewMSelfAdjoint_I_smul_iff {m : ℕ} {T : H →L[ℂ] H} :
    (Complex.I • T).IsSkewMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_def, smul_smul, Complex.I_mul_I, neg_one_smul, isMSelfAdjoint_neg_iff]

theorem isMSelfAdjoint_neg_I_smul_iff {m : ℕ} {T : H →L[ℂ] H} :
    ((-Complex.I) • T).IsMSelfAdjoint m ↔ T.IsSkewMSelfAdjoint m := by
  rw [neg_smul, isMSelfAdjoint_neg_iff, isSkewMSelfAdjoint_def]

theorem isSkewMSelfAdjoint_neg_I_smul_iff {m : ℕ} {T : H →L[ℂ] H} :
    ((-Complex.I) • T).IsSkewMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [neg_smul, isSkewMSelfAdjoint_neg_iff, isSkewMSelfAdjoint_I_smul_iff]

/-- Shifting `T` by a real multiple of `1` leaves `mSelfAdjointDefect m` invariant. -/
theorem mSelfAdjointDefect_add_real_smul_one (m : ℕ) (T : H →L[ℂ] H) (r : ℝ) :
    (T + (r : ℂ) • 1).mSelfAdjointDefect m = T.mSelfAdjointDefect m := by
  have hstar : star (T + (r : ℂ) • (1 : H →L[ℂ] H)) =
      star T - (-(r : ℂ)) • ContinuousLinearMap.id ℂ H := by
    rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, neg_smul,
      sub_neg_eq_add, one_def]
  have hT : T + (r : ℂ) • (1 : H →L[ℂ] H) = T - (-(r : ℂ)) • ContinuousLinearMap.id ℂ H := by
    rw [neg_smul, sub_neg_eq_add, one_def]
  rw [mSelfAdjointDefect_eq_genDerivation_pow, mSelfAdjointDefect_eq_genDerivation_pow, hstar, hT,
    genDerivation_sub_smul_id]

/-- Subtracting a real multiple of `1` leaves `mSelfAdjointDefect m` invariant. -/
theorem mSelfAdjointDefect_sub_real_smul_one (m : ℕ) (T : H →L[ℂ] H) (r : ℝ) :
    (T - (r : ℂ) • 1).mSelfAdjointDefect m = T.mSelfAdjointDefect m := by
  simpa [sub_eq_add_neg] using mSelfAdjointDefect_add_real_smul_one m T (-r)

theorem isMSelfAdjoint_add_real_smul_one_iff {m : ℕ} {T : H →L[ℂ] H} (r : ℝ) :
    (T + (r : ℂ) • 1).IsMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff, isMSelfAdjoint_iff, mSelfAdjointDefect_add_real_smul_one]

theorem isMSelfAdjoint_sub_real_smul_one_iff {m : ℕ} {T : H →L[ℂ] H} (r : ℝ) :
    (T - (r : ℂ) • 1).IsMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff, isMSelfAdjoint_iff, mSelfAdjointDefect_sub_real_smul_one]

theorem isSkewMSelfAdjoint_add_I_smul_real_iff {m : ℕ} {T : H →L[ℂ] H} (r : ℝ) :
    (T + (Complex.I * (r : ℂ)) • 1).IsSkewMSelfAdjoint m ↔ T.IsSkewMSelfAdjoint m := by
  have hshift : Complex.I • (T + (Complex.I * (r : ℂ)) • (1 : H →L[ℂ] H)) =
      Complex.I • T - (r : ℂ) • 1 := by
    rw [smul_add, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sub_eq_add_neg]
  rw [isSkewMSelfAdjoint_def, isSkewMSelfAdjoint_def, hshift,
    isMSelfAdjoint_sub_real_smul_one_iff]

end AlgebraicClosure

/-! ## Unitary equivalence and closed invariant-subspace restriction -/

section UnitaryAndRestriction

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- `LinearIsometryEquiv.conjStarAlgEquiv` commutes with `mSelfAdjointDefect`. -/
theorem mSelfAdjointDefect_conjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).mSelfAdjointDefect m = U.conjStarAlgEquiv (T.mSelfAdjointDefect m) := by
  rw [mSelfAdjointDefect_def, mSelfAdjointDefect_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, map_mul, map_pow, map_pow, map_star]

/-- `LinearIsometryEquiv.conjStarAlgEquiv` commutes with `mSkewSelfAdjointDefect`. -/
theorem mSkewSelfAdjointDefect_conjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).mSkewSelfAdjointDefect m =
      U.conjStarAlgEquiv (T.mSkewSelfAdjointDefect m) := by
  rw [mSkewSelfAdjointDefect_def, mSkewSelfAdjointDefect_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, map_mul, map_pow, map_pow, map_star]

/-- `LinearIsometryEquiv.conjStarAlgEquiv` commutes with `mIsometryDefect`. -/
theorem mIsometryDefect_conjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).mIsometryDefect m = U.conjStarAlgEquiv (T.mIsometryDefect m) := by
  rw [mIsometryDefect_def, mIsometryDefect_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, map_mul, map_pow, map_pow, map_star]

theorem isMSelfAdjoint_conjStarAlgEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).IsMSelfAdjoint m ↔ T.IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff, isMSelfAdjoint_iff, mSelfAdjointDefect_conjStarAlgEquiv,
    map_eq_zero_iff U.conjStarAlgEquiv U.conjStarAlgEquiv.injective]

theorem isSkewMSelfAdjoint_conjStarAlgEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).IsSkewMSelfAdjoint m ↔ T.IsSkewMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_iff_defect, isSkewMSelfAdjoint_iff_defect,
    mSkewSelfAdjointDefect_conjStarAlgEquiv,
    map_eq_zero_iff U.conjStarAlgEquiv U.conjStarAlgEquiv.injective]

theorem isMIsometry_conjStarAlgEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.conjStarAlgEquiv T).IsMIsometry m ↔ T.IsMIsometry m := by
  rw [isMIsometry_iff_mIsometryDefect, isMIsometry_iff_mIsometryDefect,
    mIsometryDefect_conjStarAlgEquiv,
    map_eq_zero_iff U.conjStarAlgEquiv U.conjStarAlgEquiv.injective]

theorem isMSelfAdjoint_conj_linearIsometryEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsMSelfAdjoint m ↔
      T.IsMSelfAdjoint m := isMSelfAdjoint_conjStarAlgEquiv_iff U m T

theorem isSkewMSelfAdjoint_conj_linearIsometryEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ)
    (T : H →L[ℂ] H) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsSkewMSelfAdjoint m ↔
      T.IsSkewMSelfAdjoint m := isSkewMSelfAdjoint_conjStarAlgEquiv_iff U m T

theorem isMIsometry_conj_linearIsometryEquiv_iff (U : H ≃ₗᵢ[ℂ] H') (m : ℕ) (T : H →L[ℂ] H) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).IsMIsometry m ↔
      T.IsMIsometry m := isMIsometry_conjStarAlgEquiv_iff U m T

/-- Hereditary compression identity on a closed `T`-invariant subspace `M`. -/
theorem adjoint_subtypeL_comp_star_pow_mul_pow_comp_subtypeL
    {T : H →L[ℂ] H} (M : Submodule ℂ H) [CompleteSpace M]
    (hM : ∀ x ∈ M, T x ∈ M) (k l : ℕ) :
    M.subtypeL.adjoint.comp (((star T) ^ k * T ^ l).comp M.subtypeL) =
      (star ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2)) ^ k *
        ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2) ^ l := by
  let T_M : M →L[ℂ] M := (T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2
  have hinter : T.comp M.subtypeL = M.subtypeL.comp T_M := by ext x; rfl
  have hpow : ∀ n : ℕ, (T ^ n).comp M.subtypeL = M.subtypeL.comp (T_M ^ n) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_def, comp_assoc, ih, ← comp_assoc, hinter, comp_assoc, ← mul_def,
        ← pow_succ']
  have hadj_pow : ∀ n : ℕ, M.subtypeL.adjoint.comp ((star T) ^ n) =
      ((star T_M) ^ n).comp M.subtypeL.adjoint := fun n ↦ by
    have h := congrArg adjoint (hpow n)
    rw [adjoint_comp, adjoint_comp, ← star_eq_adjoint, star_pow, ← star_eq_adjoint, star_pow] at h
    exact h
  have hisom : M.subtypeL.adjoint.comp M.subtypeL = ContinuousLinearMap.id ℂ M :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [comp_apply, adjoint_inner_right, id_apply]; rfl
  calc M.subtypeL.adjoint.comp (((star T) ^ k * T ^ l).comp M.subtypeL)
      = (M.subtypeL.adjoint.comp ((star T) ^ k)).comp ((T ^ l).comp M.subtypeL) := by
        rw [mul_def, comp_assoc, comp_assoc]
    _ = (((star T_M) ^ k).comp M.subtypeL.adjoint).comp (M.subtypeL.comp (T_M ^ l)) := by
        rw [hadj_pow k, hpow l]
    _ = ((star T_M) ^ k).comp ((M.subtypeL.adjoint.comp M.subtypeL).comp (T_M ^ l)) := by
        simp only [comp_assoc]
    _ = (star T_M) ^ k * T_M ^ l := by rw [hisom, id_comp, ← mul_def]

private lemma sum_zsmul_star_pow_mul_pow_restrict
    {T : H →L[ℂ] H} (M : Submodule ℂ H) [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M)
    (m : ℕ) (c : ℕ → ℤ) (d : ℕ → ℕ) :
    (∑ k ∈ Finset.range (m + 1), c k •
      ((star ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2)) ^ k *
        ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2) ^ (d k))) =
      M.subtypeL.adjoint.comp ((∑ k ∈ Finset.range (m + 1),
        c k • ((star T) ^ k * T ^ (d k))).comp M.subtypeL) := by
  have hsum : M.subtypeL.adjoint.comp ((∑ k ∈ Finset.range (m + 1),
      c k • ((star T) ^ k * T ^ (d k))).comp M.subtypeL) =
      ∑ k ∈ Finset.range (m + 1),
        M.subtypeL.adjoint.comp ((c k • ((star T) ^ k * T ^ (d k))).comp M.subtypeL) := by
    ext x; simp only [comp_apply, sum_apply, map_sum]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_comp, comp_smul,
    adjoint_subtypeL_comp_star_pow_mul_pow_comp_subtypeL M hM]

/-- Restriction of an `m`-self-adjoint operator `T` to a closed `T`-invariant subspace `M` is
`m`-self-adjoint. -/
theorem IsMSelfAdjoint.restrict {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2).IsMSelfAdjoint m := by
  rw [isMSelfAdjoint_iff] at hT ⊢
  rw [mSelfAdjointDefect_def, sum_zsmul_star_pow_mul_pow_restrict M hM, ← mSelfAdjointDefect_def,
    hT, zero_comp, comp_zero]

/-- Restriction of a skew `m`-self-adjoint operator `T` to a closed `T`-invariant subspace `M` is
skew `m`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.restrict {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsSkewMSelfAdjoint m)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2).IsSkewMSelfAdjoint m := by
  rw [isSkewMSelfAdjoint_iff_defect] at hT ⊢
  rw [mSkewSelfAdjointDefect_def, sum_zsmul_star_pow_mul_pow_restrict M hM,
    ← mSkewSelfAdjointDefect_def, hT, zero_comp, comp_zero]

/-- Restriction of an `m`-isometry `T` to a closed `T`-invariant subspace `M` is an `m`-isometry. -/
theorem IsMIsometry.restrict {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMIsometry m)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    ((T.comp M.subtypeL).codRestrict M fun x ↦ hM x x.2).IsMIsometry m := by
  rw [isMIsometry_iff_mIsometryDefect] at hT ⊢
  rw [mIsometryDefect_def, sum_zsmul_star_pow_mul_pow_restrict M hM, ← mIsometryDefect_def, hT,
    zero_comp, comp_zero]

end UnitaryAndRestriction

/-! ## Nilpotent operators, commuting sums, powers, and real polynomials -/

section NilpotentCommutingAndPolynomials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nilpotent operator `T` with `T ^ q = 0` (`1 ≤ q`) is `(2 * q - 1)`-self-adjoint. -/
theorem IsMSelfAdjoint.of_pow_eq_zero {T : H →L[ℂ] H} {q : ℕ}
    (hq : 1 ≤ q) (hT : T ^ q = 0) : T.IsMSelfAdjoint (2 * q - 1) := by
  have hTs : (star T) ^ q = 0 := by rw [← star_pow, hT, star_zero]
  have hr : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel (by omega)
  rw [isMSelfAdjoint_iff, mSelfAdjointDefect_def, hr]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hlt : k < 2 * q := Finset.mem_range.mp hk
  by_cases hkq : q ≤ k
  · have h0 : (star T) ^ k = 0 := by rw [← Nat.add_sub_of_le hkq, pow_add, hTs, zero_mul]
    rw [h0, zero_mul, smul_zero]
  · have hqk : q ≤ 2 * q - 1 - k := by omega
    have h0 : T ^ (2 * q - 1 - k) = 0 := by rw [← Nat.add_sub_of_le hqk, pow_add, hT, zero_mul]
    rw [h0, mul_zero, smul_zero]

/-- A nilpotent operator `T` with `T ^ q = 0` (`1 ≤ q`) is skew `(2 * q - 1)`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.of_pow_eq_zero {T : H →L[ℂ] H} {q : ℕ}
    (hq : 1 ≤ q) (hT : T ^ q = 0) : T.IsSkewMSelfAdjoint (2 * q - 1) :=
  IsMSelfAdjoint.of_pow_eq_zero hq (by rw [smul_pow, hT, smul_zero])

/-- If `S` and `T` commute, `S` is `m`-self-adjoint (`1 ≤ m`), and `T` is `l`-self-adjoint
(`1 ≤ l`), then `S + T` is `(m + l - 1)`-self-adjoint. -/
theorem IsMSelfAdjoint.add_of_commute {S T : H →L[ℂ] H} (hST : Commute S T)
    {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hS : S.IsMSelfAdjoint m) (hT : T.IsMSelfAdjoint l) :
    (S + T).IsMSelfAdjoint (m + l - 1) := by
  have hpos : 2 ≤ m + l := Nat.add_le_add hm hl
  have hr : m + l - 1 + 1 = m + l := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hpos)
  have hstar : Commute (star S) (star T) := by
    rw [commute_iff_eq, ← star_mul, ← star_mul, hST.symm.eq]
  have hadd : genDerivation (star (S + T)) (S + T) =
      genDerivation (star S) S + genDerivation (star T) T := by
    ext X x; simp only [star_add, genDerivation_apply_apply, add_apply, map_add]; abel
  have hcomm : Commute (genDerivation (star S) S) (genDerivation (star T) T) :=
    commute_genDerivation hstar hST
  rw [isMSelfAdjoint_iff, mSelfAdjointDefect_eq_genDerivation_pow] at hS hT ⊢
  rw [hadd, hcomm.add_pow (m + l - 1), hr, sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hlt : k < m + l := Finset.mem_range.mp hk
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_apply]
  by_cases hkm : m ≤ k
  · rw [(hcomm.pow_pow k (m + l - 1 - k)).eq, mul_def, comp_apply, ← Nat.sub_add_cancel hkm,
      pow_add, mul_def, comp_apply, hS, map_zero, map_zero, smul_zero]
  · have hlk : l ≤ m + l - 1 - k := by omega
    rw [mul_def, comp_apply, ← Nat.sub_add_cancel hlk, pow_add, mul_def, comp_apply, hT, map_zero,
      map_zero, smul_zero]

/-- If `S` and `T` commute, `S` is skew `m`-self-adjoint (`1 ≤ m`), and `T` is skew
`l`-self-adjoint (`1 ≤ l`), then `S + T` is skew `(m + l - 1)`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.add_of_commute {S T : H →L[ℂ] H} (hST : Commute S T)
    {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hS : S.IsSkewMSelfAdjoint m) (hT : T.IsSkewMSelfAdjoint l) :
    (S + T).IsSkewMSelfAdjoint (m + l - 1) := by
  rw [isSkewMSelfAdjoint_def, smul_add]
  exact IsMSelfAdjoint.add_of_commute ((hST.smul_left Complex.I).smul_right Complex.I) hm hl hS hT

/-- Perturbing a unimodular scalar multiple `a₀ • 1` (`‖a₀‖ = 1`) by a nilpotent operator `Q` of
order `q ≥ 1` (`Q ^ q = 0`) produces a `(2 * q - 1)`-isometry. -/
theorem isMIsometry_smul_one_add_of_pow_eq_zero {a₀ : ℂ} (ha₀ : ‖a₀‖ = 1)
    {Q : H →L[ℂ] H} {q : ℕ} (hq : 1 ≤ q) (hQ : Q ^ q = 0) :
    (a₀ • 1 + Q).IsMIsometry (2 * q - 1) := by
  let V : H →L[ℂ] H := a₀ • 1 + Q
  have ha₀_conj : a₀ * star a₀ = 1 := by rw [Complex.star_def, Complex.mul_conj', ha₀]; norm_num
  have hVs : star V = star a₀ • 1 + star Q := by simp [V]
  have hdecomp : elementaryMul (star V) V - 1 =
      elementaryMul (star V) Q + a₀ • elementaryMul (star Q) 1 := by
    ext X x
    simp only [sub_apply, add_apply, smul_apply, elementaryMul_apply_apply, one_def, id_apply]
    change (star V) (X ((a₀ • ContinuousLinearMap.id ℂ H + Q) x)) - X x =
      (star V) (X (Q x)) + a₀ • (star Q) (X x)
    rw [add_apply, smul_apply, id_apply, map_add, map_smul, map_add, map_smul, hVs, add_apply,
      smul_apply, one_def, id_apply, smul_add, smul_smul, ha₀_conj, one_smul]; abel
  have hcomm_Vs_Qs : Commute (star V) (star Q) := by
    rw [hVs]; exact ((Commute.one_left (star Q)).smul_left (star a₀)).add_left (Commute.refl _)
  have hcomm : Commute (elementaryMul (star V) Q) (a₀ • elementaryMul (star Q) 1) :=
    (commute_elementaryMul hcomm_Vs_Qs (Commute.one_right Q)).smul_right a₀
  have hA : elementaryMul (star V) Q ^ q = 0 := by
    rw [elementaryMul_pow, hQ, elementaryMul_zero_right]
  have hB : (a₀ • elementaryMul (star Q) (1 : H →L[ℂ] H)) ^ q = 0 := by
    have hQs : (star Q) ^ q = 0 := by rw [← star_pow, hQ, star_zero]
    rw [smul_pow, elementaryMul_pow, hQs, elementaryMul_zero_left, smul_zero]
  have hpow : (elementaryMul (star V) V - 1) ^ (2 * q - 1) = 0 := by
    rw [hdecomp]; exact hcomm.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hA hB (by omega)
  rw [isMIsometry_iff_mIsometryDefect, mIsometryDefect_eq_elementaryMul_sub_one_pow]
  change ((elementaryMul (star V) V - 1) ^ (2 * q - 1)) 1 = 0; rw [hpow]; rfl

private lemma exists_commute_pow_sub_pow {R : Type*} [Ring R] {a b : R} (hab : Commute a b)
    (k : ℕ) : ∃ q : R, Commute q a ∧ Commute q b ∧ a ^ k - b ^ k = q * (a - b) := by
  induction k with
  | zero => exact ⟨0, Commute.zero_left a, Commute.zero_left b, by simp⟩
  | succ k ih =>
    obtain ⟨q, hqa, hqb, hq⟩ := ih
    refine ⟨a * q + b ^ k, ((Commute.refl a).mul_left hqa).add_left (hab.symm.pow_left k),
      (hab.mul_left hqb).add_left ((Commute.refl b).pow_left k), ?_⟩
    have hbk : (a - b) * b ^ k = b ^ k * (a - b) :=
      ((hab.sub_left (Commute.refl b)).pow_right k).eq
    calc a ^ (k + 1) - b ^ (k + 1)
        = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by rw [pow_succ', pow_succ']; noncomm_ring
      _ = (a * q + b ^ k) * (a - b) := by rw [hq, hbk]; noncomm_ring

/-- Evaluating a complex polynomial `p : ℂ[X]` whose coefficients all have zero imaginary part on
an `m`-self-adjoint operator `T` yields an `m`-self-adjoint operator. -/
theorem IsMSelfAdjoint.aeval_of_coeff_im_eq_zero {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint m) {p : ℂ[X]} (hp : ∀ k, (p.coeff k).im = 0) :
    (Polynomial.aeval T p).IsMSelfAdjoint m := by
  let L := elementaryMul (star T) (ContinuousLinearMap.id ℂ H)
  let R := elementaryMul (ContinuousLinearMap.id ℂ H) T
  have hLR : Commute L R := commute_elementaryMul (Commute.one_right _) (Commute.one_left _)
  have hstar_p : star (Polynomial.aeval T p) = Polynomial.aeval (star T) p := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_eq_smul_one, star_mul, star_pow,
      star_smul, star_one, Complex.star_def, Complex.conj_eq_iff_im.mpr (hp k)]
    exact ((Commute.one_left ((star T) ^ k)).smul_left (p.coeff k)).symm.eq
  have hL_aeval : elementaryMul (Polynomial.aeval (star T) p) (ContinuousLinearMap.id ℂ H) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • L ^ k := by
    rw [Polynomial.aeval_eq_sum_range]; ext X x
    simp only [sum_apply, smul_apply, elementaryMul_apply_apply, id_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hLk : L ^ k = elementaryMul ((star T) ^ k) (ContinuousLinearMap.id ℂ H) := by
      rw [elementaryMul_pow]
      change elementaryMul ((star T) ^ k) ((1 : H →L[ℂ] H) ^ k) = _; rw [one_pow]; rfl
    rw [hLk, elementaryMul_apply_apply, id_apply]
  have hR_aeval : elementaryMul (ContinuousLinearMap.id ℂ H) (Polynomial.aeval T p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • R ^ k := by
    rw [Polynomial.aeval_eq_sum_range]; ext X x
    simp only [sum_apply, smul_apply, elementaryMul_apply_apply, id_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hRk : R ^ k = elementaryMul (ContinuousLinearMap.id ℂ H) (T ^ k) := by
      rw [elementaryMul_pow]
      change elementaryMul ((1 : H →L[ℂ] H) ^ k) (T ^ k) = _; rw [one_pow]; rfl
    rw [hRk, elementaryMul_apply_apply, id_apply]
  classical
  choose Q hQL hQR hQ using exists_commute_pow_sub_pow hLR
  let Qsum := ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • Q k
  have hQsum_comm : Commute Qsum (genDerivation (star T) T) := by
    rw [genDerivation_def]
    exact Commute.sum_left _ _ _ fun k _ ↦ ((hQL k).sub_right (hQR k)).smul_left (p.coeff k)
  have hgen : genDerivation (star (Polynomial.aeval T p)) (Polynomial.aeval T p) =
      Qsum * genDerivation (star T) T := by
    rw [hstar_p, genDerivation_def, hL_aeval, hR_aeval, ← Finset.sum_sub_distrib,
      genDerivation_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, hQ k, smul_mul_assoc]
  rw [isMSelfAdjoint_iff, mSelfAdjointDefect_eq_genDerivation_pow] at hT ⊢
  rw [hgen, hQsum_comm.mul_pow, mul_def, comp_apply, hT, map_zero]

/-- Evaluating any real polynomial `p : ℝ[X]` on an `m`-self-adjoint operator `T` yields an
`m`-self-adjoint operator. -/
theorem IsMSelfAdjoint.aeval_real {m : ℕ} {T : H →L[ℂ] H}
    (hT : T.IsMSelfAdjoint m) (p : ℝ[X]) : (Polynomial.aeval T p).IsMSelfAdjoint m := by
  rw [Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ (H →L[ℂ] H)).symm p T]
  exact hT.aeval_of_coeff_im_eq_zero fun k ↦ by rw [Polynomial.coeff_map]; exact Complex.ofReal_im _

/-- Every natural power `T ^ k` of an `m`-self-adjoint operator `T` is `m`-self-adjoint. -/
theorem IsMSelfAdjoint.pow {m : ℕ} {T : H →L[ℂ] H} (hT : T.IsMSelfAdjoint m) (k : ℕ) :
    (T ^ k).IsMSelfAdjoint m := by simpa using hT.aeval_real (Polynomial.X ^ k)

end NilpotentCommutingAndPolynomials

/-! ## Operator-norm continuity and closedness -/

section TopologicalClosure

private lemma continuous_sum_range {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (n : ℕ) (f : ℕ → X → E)
    (hf : ∀ k, Continuous (f k)) : Continuous (fun x ↦ ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (hf n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuous_star_clm : Continuous (star : (H →L[ℂ] H) → H →L[ℂ] H) :=
  (adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous

/-- For each `m : ℕ`, `mSelfAdjointDefect m` is continuous in the operator norm topology. -/
theorem continuous_mSelfAdjointDefect (m : ℕ) :
    Continuous (fun T : H →L[ℂ] H ↦ T.mSelfAdjointDefect m) := by
  simp only [mSelfAdjointDefect_def]; exact continuous_sum_range (m + 1) _ fun k ↦
    continuous_const.smul ((continuous_star_clm.pow k).mul (continuous_id.pow (m - k)))

/-- For each `m : ℕ`, `mSkewSelfAdjointDefect m` is continuous in the operator norm topology. -/
theorem continuous_mSkewSelfAdjointDefect (m : ℕ) :
    Continuous (fun T : H →L[ℂ] H ↦ T.mSkewSelfAdjointDefect m) := by
  simp only [mSkewSelfAdjointDefect_def]; exact continuous_sum_range (m + 1) _ fun k ↦
    continuous_const.smul ((continuous_star_clm.pow k).mul (continuous_id.pow (m - k)))

/-- For each `m : ℕ`, `mIsometryDefect m` is continuous in the operator norm topology. -/
theorem continuous_mIsometryDefect (m : ℕ) :
    Continuous (fun T : H →L[ℂ] H ↦ T.mIsometryDefect m) := by
  simp only [mIsometryDefect_def]; exact continuous_sum_range (m + 1) _ fun k ↦
    continuous_const.smul ((continuous_star_clm.pow k).mul (continuous_id.pow k))

/-- The set of `m`-self-adjoint operators on `H` is closed in the operator norm topology. -/
theorem isClosed_setOf_isMSelfAdjoint (m : ℕ) : IsClosed {T : H →L[ℂ] H | T.IsMSelfAdjoint m} :=
  isClosed_singleton.preimage (continuous_mSelfAdjointDefect m)

/-- The set of skew `m`-self-adjoint operators on `H` is closed in the operator norm topology. -/
theorem isClosed_setOf_isSkewMSelfAdjoint (m : ℕ) :
    IsClosed {T : H →L[ℂ] H | T.IsSkewMSelfAdjoint m} := by
  have heq : {T : H →L[ℂ] H | T.IsSkewMSelfAdjoint m} =
      (fun T : H →L[ℂ] H ↦ T.mSkewSelfAdjointDefect m) ⁻¹' {0} := by ext T; simp
  rw [heq]; exact isClosed_singleton.preimage (continuous_mSkewSelfAdjointDefect m)

/-- The set of `m`-isometries on `H` is closed in the operator norm topology. -/
theorem isClosed_setOf_isMIsometry (m : ℕ) : IsClosed {T : H →L[ℂ] H | T.IsMIsometry m} := by
  have heq : {T : H →L[ℂ] H | T.IsMIsometry m} =
      (fun T : H →L[ℂ] H ↦ T.mIsometryDefect m) ⁻¹' {0} := by
    ext T
    exact isMIsometry_iff_mIsometryDefect
  rw [heq]; exact isClosed_singleton.preimage (continuous_mIsometryDefect m)

/-- Operator-norm limit of `m`-self-adjoint operators is `m`-self-adjoint. -/
theorem IsMSelfAdjoint.of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℂ] H}
    {T : H →L[ℂ] H} {m : ℕ} (hlim : Filter.Tendsto F l (nhds T))
    (hF : ∀ᶠ i in l, (F i).IsMSelfAdjoint m) : T.IsMSelfAdjoint m :=
  (isClosed_setOf_isMSelfAdjoint m).mem_of_tendsto hlim hF

/-- Operator-norm limit of skew `m`-self-adjoint operators is skew `m`-self-adjoint. -/
theorem IsSkewMSelfAdjoint.of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℂ] H}
    {T : H →L[ℂ] H} {m : ℕ} (hlim : Filter.Tendsto F l (nhds T))
    (hF : ∀ᶠ i in l, (F i).IsSkewMSelfAdjoint m) : T.IsSkewMSelfAdjoint m :=
  (isClosed_setOf_isSkewMSelfAdjoint m).mem_of_tendsto hlim hF

/-- Operator-norm limit of `m`-isometries is an `m`-isometry. -/
theorem IsMIsometry.of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → H →L[ℂ] H}
    {T : H →L[ℂ] H} {m : ℕ} (hlim : Filter.Tendsto F l (nhds T))
    (hF : ∀ᶠ i in l, (F i).IsMIsometry m) : T.IsMIsometry m :=
  (isClosed_setOf_isMIsometry m).mem_of_tendsto hlim hF

end TopologicalClosure

/-! ## Concrete `2 × 2` Jordan nilpotent benchmark witness -/

section BenchmarkWitness

/-- The `2 × 2` Jordan nilpotent shift operator on `EuclideanSpace ℂ (Fin 2)` sending `x` to
`![x 1, 0]`, i.e. the matrix `[0, 1; 0, 0]`. -/
def jordanNilpotentTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))

theorem jordanNilpotentTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    jordanNilpotentTwo x = WithLp.toLp 2 ![x 1, 0] := by
  ext i; fin_cases i <;>
    simp [jordanNilpotentTwo, smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left]

/-- `jordanNilpotentTwo` is nilpotent of order `2`: `jordanNilpotentTwo ^ 2 = 0`. -/
theorem jordanNilpotentTwo_sq : jordanNilpotentTwo ^ 2 = 0 := by
  ext x i; rw [pow_two, mul_def, comp_apply, jordanNilpotentTwo_apply, jordanNilpotentTwo_apply]
  fin_cases i <;> simp

/-- `jordanNilpotentTwo` is `3`-self-adjoint. -/
theorem isMSelfAdjoint_three_jordanNilpotentTwo : jordanNilpotentTwo.IsMSelfAdjoint 3 :=
  IsMSelfAdjoint.of_pow_eq_zero (q := 2) (by decide) jordanNilpotentTwo_sq

/-- `jordanNilpotentTwo` is not `2`-self-adjoint. -/
theorem not_isMSelfAdjoint_two_jordanNilpotentTwo : ¬ jordanNilpotentTwo.IsMSelfAdjoint 2 := by
  intro h2; rw [isMSelfAdjoint_iff] at h2
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hJe₁ : jordanNilpotentTwo e₁ = e₀ := by
    ext i; rw [jordanNilpotentTwo_apply]; fin_cases i <;> simp [e₀, e₁]
  have hJ2 : jordanNilpotentTwo ^ 2 = 0 := jordanNilpotentTwo_sq
  have hJs2 : (star jordanNilpotentTwo) ^ 2 = 0 := by rw [← star_pow, hJ2, star_zero]
  have hd2 : jordanNilpotentTwo.mSelfAdjointDefect 2 =
      (-2 : ℂ) • (star jordanNilpotentTwo * jordanNilpotentTwo) := by
    rw [mSelfAdjointDefect_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [pow_zero, pow_one, hJ2, hJs2, ← Int.cast_smul_eq_zsmul ℂ]
  have hinner : ⟪jordanNilpotentTwo.mSelfAdjointDefect 2 e₁, e₁⟫_ℂ = -2 := by
    rw [hd2, smul_apply, inner_smul_left, mul_def, comp_apply, star_eq_adjoint,
      adjoint_inner_left, hJe₁]
    simp only [e₀, EuclideanSpace.inner_single_left, PiLp.single_apply, ↓reduceIte, map_one,
      mul_one, map_neg, map_ofNat]
  rw [h2, zero_apply, inner_zero_left] at hinner; norm_num at hinner

/-- `jordanNilpotentTwo` is not `1`-self-adjoint. -/
theorem not_isMSelfAdjoint_one_jordanNilpotentTwo : ¬ jordanNilpotentTwo.IsMSelfAdjoint 1 :=
  fun h1 ↦ not_isMSelfAdjoint_two_jordanNilpotentTwo (h1.mono (by decide))

end BenchmarkWitness

end ContinuousLinearMap

end
