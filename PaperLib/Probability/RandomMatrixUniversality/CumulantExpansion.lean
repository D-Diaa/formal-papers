module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Low-Order Classical Cumulants and Quantitative Cumulant-by-Parts Expansions

When real-valued random variables are non-Gaussian, the Gaussian Stein integration-by-parts
identity acquires higher-derivative corrections weighted by the classical cumulants. This module
develops the first four classical cumulants and kurtosis regime predicates on general measure
spaces, proves their centered moment identities, affine equivariance, additivity under
independence, and sharp mesokurtic/sub-kurtotic/super-kurtotic witnesses on `ℝ`, and establishes
quantitative first-, second-, and third-order cumulant-by-parts expansions with explicit absolute
moment remainders.

## Main declarations

* `ProbabilityTheory.firstCumulant`, `ProbabilityTheory.secondCumulant`,
  `ProbabilityTheory.thirdCumulant`, `ProbabilityTheory.fourthCumulant`: the first four classical
  cumulants of a real observable `X : Ω → ℝ` under a measure `μ`.
* `ProbabilityTheory.IsSubkurtotic`, `ProbabilityTheory.IsMesokurtic`,
  `ProbabilityTheory.IsSuperkurtotic`: sub-kurtotic (`κ₄ ≤ 0`), mesokurtic (`κ₄ = 0`), and
  super-kurtotic (`0 < κ₄`) kurtosis regime predicates.
* `ProbabilityTheory.secondCumulant_eq_central_moment`,
  `ProbabilityTheory.secondCumulant_eq_variance`,
  `ProbabilityTheory.thirdCumulant_eq_central_moment`,
  `ProbabilityTheory.fourthCumulant_eq_central_moment`: centered moment representations for
  `X ∈ L⁴(μ)` on a probability space.
* `ProbabilityTheory.firstCumulant_affine`, `ProbabilityTheory.secondCumulant_affine`,
  `ProbabilityTheory.thirdCumulant_affine`, `ProbabilityTheory.fourthCumulant_affine`: affine
  equivariance of the first four cumulants.
* `ProbabilityTheory.firstCumulant_add`, `ProbabilityTheory.secondCumulant_add`,
  `ProbabilityTheory.thirdCumulant_add`, `ProbabilityTheory.fourthCumulant_add`: additivity of
  the first four cumulants for independent `L⁴` random variables.
* `ProbabilityTheory.fourthCumulant_id_gaussianReal`,
  `ProbabilityTheory.isMesokurtic_id_gaussianReal`,
  `ProbabilityTheory.fourthCumulant_id_rademacherMeasure`,
  `ProbabilityTheory.isSubkurtotic_id_rademacherMeasure`,
  `ProbabilityTheory.sparseThreePointMeasure`,
  `ProbabilityTheory.fourthCumulant_id_sparseThreePointMeasure`,
  `ProbabilityTheory.isSuperkurtotic_id_sparseThreePointMeasure`: sharp Gaussian, Rademacher, and
  three-point sparse kurtosis witnesses on `ℝ`.
* `ProbabilityTheory.abs_integral_mul_sub_firstOrder_origin_le`,
  `ProbabilityTheory.abs_integral_mul_sub_secondCumulant_mul_integral_deriv_le`,
  `ProbabilityTheory.abs_integral_mul_sub_secondOrder_origin_le`,
  `ProbabilityTheory.abs_integral_mul_sub_thirdOrder_origin_le`,
  `ProbabilityTheory.abs_integral_mul_sub_cumulant_expansion_le`: quantitative first-, second-,
  and third-order cumulant-by-parts expansions.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Nat

namespace ProbabilityTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first classical cumulant `κ₁(X; μ) := ∫ ω, X ω ∂μ` of a real observable `X` under `μ`. -/
noncomputable def firstCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ := ∫ ω, X ω ∂μ

/-- The second classical cumulant `κ₂(X; μ) := ∫ ω, X ω ^ 2 ∂μ - (∫ ω, X ω ∂μ) ^ 2` of `X` under
`μ`. -/
noncomputable def secondCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2

/-- The third classical cumulant `κ₃(X; μ) := m₃ - 3 m₂ m₁ + 2 m₁³` of `X` under `μ`. -/
noncomputable def thirdCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ^ 3 ∂μ) - 3 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, X ω ∂μ) + 2 * (∫ ω, X ω ∂μ) ^ 3

/-- The fourth classical cumulant `κ₄(X; μ) := m₄ - 4 m₃ m₁ - 3 m₂² + 12 m₂ m₁² - 6 m₁⁴` of `X`
under `μ`, where `m_r = ∫ ω, X ω ^ r ∂μ`. -/
noncomputable def fourthCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ^ 4 ∂μ) - 4 * (∫ ω, X ω ^ 3 ∂μ) * (∫ ω, X ω ∂μ) -
    3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 + 12 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, X ω ∂μ) ^ 2 -
    6 * (∫ ω, X ω ∂μ) ^ 4

/-- Definitional expansion of `ProbabilityTheory.firstCumulant`. -/
theorem firstCumulant_def (X : Ω → ℝ) (μ : Measure Ω) : firstCumulant X μ = ∫ ω, X ω ∂μ := by rfl

/-- Definitional expansion of `ProbabilityTheory.secondCumulant`. -/
theorem secondCumulant_def (X : Ω → ℝ) (μ : Measure Ω) :
    secondCumulant X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := by rfl

/-- Definitional expansion of `ProbabilityTheory.thirdCumulant`. -/
theorem thirdCumulant_def (X : Ω → ℝ) (μ : Measure Ω) :
    thirdCumulant X μ =
      (∫ ω, X ω ^ 3 ∂μ) - 3 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, X ω ∂μ) + 2 * (∫ ω, X ω ∂μ) ^ 3 := by rfl

/-- Definitional expansion of `ProbabilityTheory.fourthCumulant`. -/
theorem fourthCumulant_def (X : Ω → ℝ) (μ : Measure Ω) :
    fourthCumulant X μ =
      (∫ ω, X ω ^ 4 ∂μ) - 4 * (∫ ω, X ω ^ 3 ∂μ) * (∫ ω, X ω ∂μ) -
        3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 + 12 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, X ω ∂μ) ^ 2 -
        6 * (∫ ω, X ω ∂μ) ^ 4 := by rfl

/-- The first cumulant of the zero observable vanishes. -/
@[simp, grind =] theorem firstCumulant_zero (μ : Measure Ω) :
    firstCumulant (0 : Ω → ℝ) μ = 0 := by simp [firstCumulant]

/-- The second cumulant of the zero observable vanishes. -/
@[simp, grind =] theorem secondCumulant_zero (μ : Measure Ω) :
    secondCumulant (0 : Ω → ℝ) μ = 0 := by simp [secondCumulant]

/-- The third cumulant of the zero observable vanishes. -/
@[simp, grind =] theorem thirdCumulant_zero (μ : Measure Ω) :
    thirdCumulant (0 : Ω → ℝ) μ = 0 := by simp [thirdCumulant]

/-- The fourth cumulant of the zero observable vanishes. -/
@[simp, grind =] theorem fourthCumulant_zero (μ : Measure Ω) :
    fourthCumulant (0 : Ω → ℝ) μ = 0 := by simp [fourthCumulant]

/-- The first cumulant under the zero measure vanishes. -/
@[simp, grind =] theorem firstCumulant_zero_measure (X : Ω → ℝ) :
    firstCumulant X (0 : Measure Ω) = 0 := by simp [firstCumulant]

/-- The second cumulant under the zero measure vanishes. -/
@[simp, grind =] theorem secondCumulant_zero_measure (X : Ω → ℝ) :
    secondCumulant X (0 : Measure Ω) = 0 := by simp [secondCumulant]

/-- The third cumulant under the zero measure vanishes. -/
@[simp, grind =] theorem thirdCumulant_zero_measure (X : Ω → ℝ) :
    thirdCumulant X (0 : Measure Ω) = 0 := by simp [thirdCumulant]

/-- The fourth cumulant under the zero measure vanishes. -/
@[simp, grind =] theorem fourthCumulant_zero_measure (X : Ω → ℝ) :
    fourthCumulant X (0 : Measure Ω) = 0 := by simp [fourthCumulant]

/-- Negating an observable negates its first cumulant. -/
@[simp, grind =] theorem firstCumulant_neg (X : Ω → ℝ) (μ : Measure Ω) :
    firstCumulant (-X) μ = -firstCumulant X μ := by simp [firstCumulant, integral_neg]

/-- Negating an observable leaves its second cumulant unchanged. -/
@[simp, grind =] theorem secondCumulant_neg (X : Ω → ℝ) (μ : Measure Ω) :
    secondCumulant (-X) μ = secondCumulant X μ := by simp [secondCumulant, integral_neg]

/-- Negating an observable negates its third cumulant. -/
@[simp, grind =] theorem thirdCumulant_neg (X : Ω → ℝ) (μ : Measure Ω) :
    thirdCumulant (-X) μ = -thirdCumulant X μ := by
  have h3 : (fun ω ↦ (-X ω) ^ 3) = fun ω ↦ -(X ω ^ 3) := funext fun _ ↦ by ring
  simp only [thirdCumulant, Pi.neg_apply, even_two.neg_pow, h3, integral_neg]; ring

/-- Negating an observable leaves its fourth cumulant unchanged. -/
@[simp, grind =] theorem fourthCumulant_neg (X : Ω → ℝ) (μ : Measure Ω) :
    fourthCumulant (-X) μ = fourthCumulant X μ := by
  have h3 : (fun ω ↦ (-X ω) ^ 3) = fun ω ↦ -(X ω ^ 3) := funext fun _ ↦ by ring
  have h4 : (fun ω ↦ (-X ω) ^ 4) = fun ω ↦ X ω ^ 4 := funext fun _ ↦ by ring
  simp only [fourthCumulant, Pi.neg_apply, even_two.neg_pow, h3, h4, integral_neg]; ring

/-- For a centered observable (`∫ ω, X ω ∂μ = 0`), `κ₂(X; μ) = ∫ ω, X ω ^ 2 ∂μ`. -/
theorem secondCumulant_of_integral_eq_zero {X : Ω → ℝ} {μ : Measure Ω} (hX : ∫ ω, X ω ∂μ = 0) :
    secondCumulant X μ = ∫ ω, X ω ^ 2 ∂μ := by simp [secondCumulant, hX]

/-- For a centered observable (`∫ ω, X ω ∂μ = 0`), `κ₃(X; μ) = ∫ ω, X ω ^ 3 ∂μ`. -/
theorem thirdCumulant_of_integral_eq_zero {X : Ω → ℝ} {μ : Measure Ω} (hX : ∫ ω, X ω ∂μ = 0) :
    thirdCumulant X μ = ∫ ω, X ω ^ 3 ∂μ := by simp [thirdCumulant, hX]

/-- For a centered observable (`∫ ω, X ω ∂μ = 0`),
`κ₄(X; μ) = ∫ ω, X ω ^ 4 ∂μ - 3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2`. -/
theorem fourthCumulant_of_integral_eq_zero {X : Ω → ℝ} {μ : Measure Ω} (hX : ∫ ω, X ω ∂μ = 0) :
    fourthCumulant X μ = (∫ ω, X ω ^ 4 ∂μ) - 3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
  simp [fourthCumulant, hX]

/-- For a centered observable (`∫ ω, X ω ∂μ = 0`), the second cumulant is nonnegative. -/
theorem secondCumulant_nonneg_of_integral_eq_zero {X : Ω → ℝ} {μ : Measure Ω}
    (hX : ∫ ω, X ω ∂μ = 0) : 0 ≤ secondCumulant X μ := by
  rw [secondCumulant_of_integral_eq_zero hX]
  exact integral_nonneg fun ω ↦ sq_nonneg (X ω)

private lemma integral_pow_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) (r : ℕ) :
    ∫ ω, X ω ^ r ∂μ = ∫ ω, Y ω ^ r ∂μ :=
  integral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])

/-- Almost-everywhere equal observables have the same first cumulant. -/
theorem firstCumulant_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    firstCumulant X μ = firstCumulant Y μ := integral_congr_ae h

/-- Almost-everywhere equal observables have the same second cumulant. -/
theorem secondCumulant_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    secondCumulant X μ = secondCumulant Y μ := by
  rw [secondCumulant_def, secondCumulant_def, integral_congr_ae h, integral_pow_congr_ae h 2]

/-- Almost-everywhere equal observables have the same third cumulant. -/
theorem thirdCumulant_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    thirdCumulant X μ = thirdCumulant Y μ := by
  rw [thirdCumulant_def, thirdCumulant_def, integral_congr_ae h, integral_pow_congr_ae h 2,
    integral_pow_congr_ae h 3]

/-- Almost-everywhere equal observables have the same fourth cumulant. -/
theorem fourthCumulant_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    fourthCumulant X μ = fourthCumulant Y μ := by
  rw [fourthCumulant_def, fourthCumulant_def, integral_congr_ae h, integral_pow_congr_ae h 2,
    integral_pow_congr_ae h 3, integral_pow_congr_ae h 4]

/-- A real observable `X` is sub-kurtotic (platykurtic) under `μ` if `κ₄(X; μ) ≤ 0`. -/
def IsSubkurtotic (X : Ω → ℝ) (μ : Measure Ω) : Prop := fourthCumulant X μ ≤ 0

/-- A real observable `X` is mesokurtic under `μ` if `κ₄(X; μ) = 0`. -/
def IsMesokurtic (X : Ω → ℝ) (μ : Measure Ω) : Prop := fourthCumulant X μ = 0

/-- A real observable `X` is super-kurtotic (leptokurtic) under `μ` if `0 < κ₄(X; μ)`. -/
def IsSuperkurtotic (X : Ω → ℝ) (μ : Measure Ω) : Prop := 0 < fourthCumulant X μ

/-- Definitional equality for `ProbabilityTheory.IsSubkurtotic`. -/
theorem isSubkurtotic_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsSubkurtotic X μ = (fourthCumulant X μ ≤ 0) := by rfl

/-- Definitional equality for `ProbabilityTheory.IsMesokurtic`. -/
theorem isMesokurtic_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsMesokurtic X μ = (fourthCumulant X μ = 0) := by rfl

/-- Definitional equality for `ProbabilityTheory.IsSuperkurtotic`. -/
theorem isSuperkurtotic_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsSuperkurtotic X μ = (0 < fourthCumulant X μ) := by rfl

/-- Characterization of `ProbabilityTheory.IsSubkurtotic` in terms of `fourthCumulant`. -/
@[simp, grind =] theorem isSubkurtotic_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubkurtotic X μ ↔ fourthCumulant X μ ≤ 0 := by rfl

/-- Characterization of `ProbabilityTheory.IsMesokurtic` in terms of `fourthCumulant`. -/
@[simp, grind =] theorem isMesokurtic_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsMesokurtic X μ ↔ fourthCumulant X μ = 0 := by rfl

/-- Characterization of `ProbabilityTheory.IsSuperkurtotic` in terms of `fourthCumulant`. -/
@[simp, grind =] theorem isSuperkurtotic_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsSuperkurtotic X μ ↔ 0 < fourthCumulant X μ := by rfl

/-- Every mesokurtic observable is sub-kurtotic. -/
theorem IsMesokurtic.isSubkurtotic {X : Ω → ℝ} {μ : Measure Ω} (h : IsMesokurtic X μ) :
    IsSubkurtotic X μ := h.le

/-- Every super-kurtotic observable is not sub-kurtotic. -/
theorem IsSuperkurtotic.not_isSubkurtotic {X : Ω → ℝ} {μ : Measure Ω} (h : IsSuperkurtotic X μ) :
    ¬ IsSubkurtotic X μ := not_le_of_gt h

/-- Every super-kurtotic observable is not mesokurtic. -/
theorem IsSuperkurtotic.not_isMesokurtic {X : Ω → ℝ} {μ : Measure Ω} (h : IsSuperkurtotic X μ) :
    ¬ IsMesokurtic X μ := h.ne'

/-- Almost-everywhere equality preserves `IsSubkurtotic`. -/
theorem isSubkurtotic_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    IsSubkurtotic X μ ↔ IsSubkurtotic Y μ := by simp [fourthCumulant_congr h]

/-- Almost-everywhere equality preserves `IsMesokurtic`. -/
theorem isMesokurtic_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    IsMesokurtic X μ ↔ IsMesokurtic Y μ := by simp [fourthCumulant_congr h]

/-- Almost-everywhere equality preserves `IsSuperkurtotic`. -/
theorem isSuperkurtotic_congr {X Y : Ω → ℝ} {μ : Measure Ω} (h : X =ᵐ[μ] Y) :
    IsSuperkurtotic X μ ↔ IsSuperkurtotic Y μ := by simp [fourthCumulant_congr h]

/-- Negation preserves `ProbabilityTheory.IsSubkurtotic`. -/
@[grind =] theorem isSubkurtotic_neg {X : Ω → ℝ} {μ : Measure Ω} :
    IsSubkurtotic (-X) μ ↔ IsSubkurtotic X μ := by simp

/-- Negation preserves `ProbabilityTheory.IsMesokurtic`. -/
@[grind =] theorem isMesokurtic_neg {X : Ω → ℝ} {μ : Measure Ω} :
    IsMesokurtic (-X) μ ↔ IsMesokurtic X μ := by simp

/-- Negation preserves `ProbabilityTheory.IsSuperkurtotic`. -/
@[grind =] theorem isSuperkurtotic_neg {X : Ω → ℝ} {μ : Measure Ω} :
    IsSuperkurtotic (-X) μ ↔ IsSuperkurtotic X μ := by simp

end Definitions

section Properties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_pow_of_memLp_four [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (r : ℕ) (hr : r ≤ 4) : Integrable (fun ω ↦ X ω ^ r) μ := by
  have hnormr : Integrable (fun ω ↦ ‖X ω‖ ^ r) μ :=
    integrable_norm_pow_of_le hX.aestronglyMeasurable hr hX.integrable_norm_pow'
  exact (integrable_norm_iff (f := fun ω ↦ X ω ^ r) (hX.aestronglyMeasurable.pow r)).mp
    (by simpa only [norm_pow] using hnormr)

private lemma integrable_of_memLp_four [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    Integrable X μ := by
  simpa only [pow_one] using integrable_pow_of_memLp_four hX 1 (by decide)

private lemma integral_sub_pow_of_memLp_four [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (r : ℕ) (hr : r ≤ 4) (c : ℝ) :
    (∫ ω, (X ω - c) ^ r ∂μ) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (-c) ^ (r - j) * ∫ ω, X ω ^ j ∂μ := by
  have hfun : (fun ω ↦ (X ω - c) ^ r) =
      fun ω ↦ ∑ j ∈ Finset.range (r + 1), ((r.choose j : ℝ) * (-c) ^ (r - j)) * X ω ^ j :=
    funext fun _ ↦ by rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_assoc]
  · exact fun j hj ↦ (integrable_pow_of_memLp_four hX j
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr)).const_mul _

/-- On a finite measure space, affine transformations preserve `L⁴(μ)`. -/
theorem memLp_four_affine [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (a b : ℝ) :
    MemLp (fun ω ↦ a * X ω + b) 4 μ := (hX.const_mul a).add (memLp_const b)

/-- On a probability space, for every `X ∈ L⁴(μ)`,
`κ₂(X; μ) = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ`. -/
theorem secondCumulant_eq_central_moment [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    secondCumulant X μ = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ := by
  rw [integral_sub_pow_of_memLp_four hX 2 (by decide), secondCumulant_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  norm_num [Nat.choose]; ring

/-- On a probability space, for every `X ∈ L⁴(μ)`, `κ₂(X; μ) = Var[X; μ]`. -/
theorem secondCumulant_eq_variance [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    secondCumulant X μ = Var[X; μ] := by
  rw [secondCumulant_eq_central_moment hX, variance_eq_integral hX.aemeasurable]

/-- On a probability space, for every `X ∈ L⁴(μ)`,
`κ₃(X; μ) = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 3 ∂μ`. -/
theorem thirdCumulant_eq_central_moment [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    thirdCumulant X μ = ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 3 ∂μ := by
  rw [integral_sub_pow_of_memLp_four hX 3 (by decide), thirdCumulant_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  norm_num [Nat.choose]; ring

/-- On a probability space, for every `X ∈ L⁴(μ)`,
`κ₄(X; μ) = ∫ ω, (X ω - m) ^ 4 ∂μ - 3 * (∫ ω, (X ω - m) ^ 2 ∂μ) ^ 2`, where `m = ∫ ω', X ω' ∂μ`. -/
theorem fourthCumulant_eq_central_moment [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) :
    fourthCumulant X μ =
      (∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 4 ∂μ) - 3 * (∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ) ^ 2 := by
  rw [← secondCumulant_eq_central_moment hX, integral_sub_pow_of_memLp_four hX 4 (by decide),
    fourthCumulant_def, secondCumulant_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  norm_num [Nat.choose]; ring

/-- Affine equivariance of the first cumulant: `κ₁(a X + b; μ) = a κ₁(X; μ) + b`. -/
theorem firstCumulant_affine [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (a b : ℝ) :
    firstCumulant (fun ω ↦ a * X ω + b) μ = a * firstCumulant X μ + b := by
  rw [firstCumulant_def, firstCumulant_def,
    integral_add ((integrable_of_memLp_four hX).const_mul a) (integrable_const b),
    integral_const_mul, integral_const]
  simp

private lemma integral_sub_affine_pow [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (a b : ℝ) (r : ℕ) :
    (∫ ω, (a * X ω + b - ∫ ω', (a * X ω' + b) ∂μ) ^ r ∂μ) =
      a ^ r * ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ r ∂μ := by
  have hm : ∫ ω', (a * X ω' + b) ∂μ = a * (∫ ω', X ω' ∂μ) + b := by
    simpa only [firstCumulant_def] using firstCumulant_affine hX a b
  have hfun : (fun ω ↦ (a * X ω + b - (a * ∫ ω', X ω' ∂μ + b)) ^ r) =
      fun ω ↦ a ^ r * (X ω - ∫ ω', X ω' ∂μ) ^ r :=
    funext fun _ ↦ by rw [← mul_pow]; congr 1; ring
  rw [hm, hfun, integral_const_mul]

/-- Affine equivariance of the second cumulant: `κ₂(a X + b; μ) = a ^ 2 * κ₂(X; μ)`. -/
theorem secondCumulant_affine [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (a b : ℝ) :
    secondCumulant (fun ω ↦ a * X ω + b) μ = a ^ 2 * secondCumulant X μ := by
  rw [secondCumulant_eq_central_moment (memLp_four_affine hX a b),
    secondCumulant_eq_central_moment hX, integral_sub_affine_pow hX a b 2]

/-- Affine equivariance of the third cumulant: `κ₃(a X + b; μ) = a ^ 3 * κ₃(X; μ)`. -/
theorem thirdCumulant_affine [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (a b : ℝ) :
    thirdCumulant (fun ω ↦ a * X ω + b) μ = a ^ 3 * thirdCumulant X μ := by
  rw [thirdCumulant_eq_central_moment (memLp_four_affine hX a b),
    thirdCumulant_eq_central_moment hX, integral_sub_affine_pow hX a b 3]

/-- Affine equivariance of the fourth cumulant: `κ₄(a X + b; μ) = a ^ 4 * κ₄(X; μ)`. -/
theorem fourthCumulant_affine [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) (a b : ℝ) :
    fourthCumulant (fun ω ↦ a * X ω + b) μ = a ^ 4 * fourthCumulant X μ := by
  rw [fourthCumulant_eq_central_moment (memLp_four_affine hX a b),
    fourthCumulant_eq_central_moment hX, integral_sub_affine_pow hX a b 4,
    integral_sub_affine_pow hX a b 2]; ring

/-- Additivity of the first cumulant on a probability space for `X, Y ∈ L⁴(μ)`. -/
theorem firstCumulant_add [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    firstCumulant (X + Y) μ = firstCumulant X μ + firstCumulant Y μ :=
  integral_add (integrable_of_memLp_four hX) (integrable_of_memLp_four hY)

/-- Additivity of the second cumulant for independent `L⁴` random variables. -/
theorem secondCumulant_add [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hXY : IndepFun X Y μ) :
    secondCumulant (X + Y) μ = secondCumulant X μ + secondCumulant Y μ := by
  rw [secondCumulant_eq_variance (hX.add hY), secondCumulant_eq_variance hX,
    secondCumulant_eq_variance hY]
  exact hXY.variance_add (hX.mono_exponent (by norm_num)) (hY.mono_exponent (by norm_num))

private lemma integral_add_pow_of_indepFun [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hUV : IndepFun U V μ) (hU : MemLp U 4 μ) (hV : MemLp V 4 μ) (r : ℕ) (hr : r ≤ 4) :
    (∫ ω, (U ω + V ω) ^ r ∂μ) =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (∫ ω, U ω ^ j ∂μ) * ∫ ω, V ω ^ (r - j) ∂μ := by
  have hfun : (fun ω ↦ (U ω + V ω) ^ r) =
      fun ω ↦ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (U ω ^ j * V ω ^ (r - j)) :=
    funext fun _ ↦ by rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ 4 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr
    have hsub : r - j ≤ 4 := (Nat.sub_le r j).trans hr
    have hind : IndepFun (fun ω ↦ U ω ^ j) (fun ω ↦ V ω ^ (r - j)) μ :=
      hUV.comp (measurable_id.pow_const j) (measurable_id.pow_const (r - j))
    rw [integral_const_mul, hind.integral_fun_mul_eq_mul_integral
      (integrable_pow_of_memLp_four hU j hjr).aestronglyMeasurable
      (integrable_pow_of_memLp_four hV (r - j) hsub).aestronglyMeasurable]
    change (r.choose j : ℝ) * ((∫ ω, U ω ^ j ∂μ) * ∫ ω, V ω ^ (r - j) ∂μ) = _; ring
  · intro j hj
    have hjr : j ≤ 4 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr
    have hsub : r - j ≤ 4 := (Nat.sub_le r j).trans hr
    exact ((hUV.comp (measurable_id.pow_const j) (measurable_id.pow_const (r - j))).integrable_mul
      (integrable_pow_of_memLp_four hU j hjr)
      (integrable_pow_of_memLp_four hV (r - j) hsub)).const_mul _

/-- Additivity of the third cumulant for independent `L⁴` random variables. -/
theorem thirdCumulant_add [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hXY : IndepFun X Y μ) :
    thirdCumulant (X + Y) μ = thirdCumulant X μ + thirdCumulant Y μ := by
  have hm : ∫ ω', (X + Y) ω' ∂μ = (∫ ω', X ω' ∂μ) + ∫ ω', Y ω' ∂μ := by
    simpa only [firstCumulant_def] using firstCumulant_add hX hY
  rw [thirdCumulant_eq_central_moment (hX.add hY), thirdCumulant_eq_central_moment hX,
    thirdCumulant_eq_central_moment hY, hm]
  let U : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂μ
  let V : Ω → ℝ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ
  have hUV : IndepFun U V μ := hXY.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have hU0 : ∫ ω, U ω ∂μ = 0 := by
    simp [U, integral_sub (integrable_of_memLp_four hX) (integrable_const _)]
  have hV0 : ∫ ω, V ω ∂μ = 0 := by
    simp [V, integral_sub (integrable_of_memLp_four hY) (integrable_const _)]
  have hcongr : ∫ ω, ((X + Y) ω - ((∫ ω', X ω' ∂μ) + ∫ ω', Y ω' ∂μ)) ^ 3 ∂μ =
      ∫ ω, (U ω + V ω) ^ 3 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, U, V]; ring)
  rw [hcongr, integral_add_pow_of_indepFun hUV (hX.sub (memLp_const _))
    (hY.sub (memLp_const _)) 3 (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
    hU0, hV0]
  norm_num [Nat.choose]; dsimp only [U, V]; ring

/-- Additivity of the fourth cumulant for independent `L⁴` random variables. -/
theorem fourthCumulant_add [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hXY : IndepFun X Y μ) :
    fourthCumulant (X + Y) μ = fourthCumulant X μ + fourthCumulant Y μ := by
  have hm : ∫ ω', (X + Y) ω' ∂μ = (∫ ω', X ω' ∂μ) + ∫ ω', Y ω' ∂μ := by
    simpa only [firstCumulant_def] using firstCumulant_add hX hY
  rw [fourthCumulant_eq_central_moment (hX.add hY), ← secondCumulant_eq_central_moment (hX.add hY),
    secondCumulant_add hX hY hXY, fourthCumulant_eq_central_moment hX,
    ← secondCumulant_eq_central_moment hX, fourthCumulant_eq_central_moment hY,
    ← secondCumulant_eq_central_moment hY, hm]
  let U : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂μ
  let V : Ω → ℝ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ
  have hUV : IndepFun U V μ := hXY.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have hU0 : ∫ ω, U ω ∂μ = 0 := by
    simp [U, integral_sub (integrable_of_memLp_four hX) (integrable_const _)]
  have hV0 : ∫ ω, V ω ∂μ = 0 := by
    simp [V, integral_sub (integrable_of_memLp_four hY) (integrable_const _)]
  have hcongr : ∫ ω, ((X + Y) ω - ((∫ ω', X ω' ∂μ) + ∫ ω', Y ω' ∂μ)) ^ 4 ∂μ =
      ∫ ω, (U ω + V ω) ^ 4 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, U, V]; ring)
  rw [hcongr, integral_add_pow_of_indepFun hUV (hX.sub (memLp_const _))
    (hY.sub (memLp_const _)) 4 (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
    hU0, hV0]
  norm_num [Nat.choose]; dsimp only [U, V]
  rw [← secondCumulant_eq_central_moment hX, ← secondCumulant_eq_central_moment hY]; ring

end Properties

section Witnesses

/-- Under any real Gaussian measure `gaussianReal m v`, the coordinate observable `id` belongs to
`L⁴`. -/
theorem memLp_four_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    MemLp (id : ℝ → ℝ) 4 (gaussianReal m v) := memLp_id_gaussianReal' 4 (by simp)

/-- The first cumulant of `id` under `gaussianReal m v` is `m`. -/
@[simp, grind =] theorem firstCumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    firstCumulant (id : ℝ → ℝ) (gaussianReal m v) = m := by simp [firstCumulant_def]

/-- The second cumulant of `id` under `gaussianReal m v` is `v`. -/
@[simp, grind =] theorem secondCumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    secondCumulant (id : ℝ → ℝ) (gaussianReal m v) = v := by
  rw [secondCumulant_eq_variance (memLp_four_id_gaussianReal m v), variance_id_gaussianReal]

/-- The third cumulant of `id` under `gaussianReal m v` vanishes. -/
@[simp, grind =] theorem thirdCumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    thirdCumulant (id : ℝ → ℝ) (gaussianReal m v) = 0 := by
  rw [thirdCumulant_eq_central_moment (memLp_four_id_gaussianReal m v)]
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceMul, Nat.reduceAdd]
    using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1

/-- The fourth cumulant of `id` under `gaussianReal m v` vanishes. -/
@[simp, grind =] theorem fourthCumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    fourthCumulant (id : ℝ → ℝ) (gaussianReal m v) = 0 := by
  rw [fourthCumulant_eq_central_moment (memLp_four_id_gaussianReal m v),
    ← secondCumulant_eq_central_moment (memLp_four_id_gaussianReal m v),
    secondCumulant_id_gaussianReal]
  simp only [id_eq, integral_id_gaussianReal,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]; ring

/-- Under any real Gaussian measure `gaussianReal m v`, the coordinate observable is mesokurtic. -/
theorem isMesokurtic_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsMesokurtic (id : ℝ → ℝ) (gaussianReal m v) := by simp

/-- Under `TauCeti.Probability.rademacherMeasure`, the first cumulant of `id` is `0`. -/
@[simp, grind =] theorem firstCumulant_id_rademacherMeasure :
    firstCumulant (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 0 := by
  simp [firstCumulant_def]

/-- Under `TauCeti.Probability.rademacherMeasure`, the second cumulant of `id` is `1`. -/
@[simp, grind =] theorem secondCumulant_id_rademacherMeasure :
    secondCumulant (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 := by
  rw [secondCumulant_def]
  simp only [id_eq, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; norm_num

/-- Under `TauCeti.Probability.rademacherMeasure`, the third cumulant of `id` is `0`. -/
@[simp, grind =] theorem thirdCumulant_id_rademacherMeasure :
    thirdCumulant (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 0 := by
  rw [thirdCumulant_def]
  simp only [id_eq, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; norm_num

/-- Under `TauCeti.Probability.rademacherMeasure`, the fourth cumulant of `id` is `-2`. -/
@[simp, grind =] theorem fourthCumulant_id_rademacherMeasure :
    fourthCumulant (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = -2 := by
  rw [fourthCumulant_def]
  simp only [id_eq, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; norm_num

/-- Under `TauCeti.Probability.rademacherMeasure`, the coordinate observable is sub-kurtotic. -/
theorem isSubkurtotic_id_rademacherMeasure :
    IsSubkurtotic (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by simp

/-- Under `TauCeti.Probability.rademacherMeasure`, the coordinate observable is not mesokurtic. -/
theorem not_isMesokurtic_id_rademacherMeasure :
    ¬ IsMesokurtic (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by simp

/-- The symmetric three-point sparse probability measure
`ν := (1 / 8) δ_{-2} + (3 / 4) δ_0 + (1 / 8) δ_2` on `ℝ`, having unit variance and strictly
positive fourth cumulant `κ₄ = 1`. -/
noncomputable def sparseThreePointMeasure : Measure ℝ :=
  (8⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (8⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)

/-- Definitional expansion of `ProbabilityTheory.sparseThreePointMeasure`. -/
theorem sparseThreePointMeasure_def :
    sparseThreePointMeasure =
      (8⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (8⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by rfl

/-- `sparseThreePointMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSparseThreePointMeasure :
    IsProbabilityMeasure sparseThreePointMeasure where
  measure_univ := by
    rw [sparseThreePointMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    have hsum : (1 / 8 : ℝ) + 3 / 4 + 1 / 8 = 1 := by norm_num
    have heq : (8⁻¹ : ℝ≥0∞) + 3 / 4 + 8⁻¹ = ENNReal.ofReal ((1 / 8 : ℝ) + 3 / 4 + 1 / 8) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [heq, hsum, ENNReal.ofReal_one]

/-- Evaluation of `ProbabilityTheory.sparseThreePointMeasure` on a measurable set `s`. -/
@[simp, grind =]
theorem sparseThreePointMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    sparseThreePointMeasure s =
      (8⁻¹ : ℝ≥0∞) * s.indicator 1 (-2) + (3 / 4 : ℝ≥0∞) * s.indicator 1 0 +
        (8⁻¹ : ℝ≥0∞) * s.indicator 1 2 := by
  rw [sparseThreePointMeasure_def]; simp [Measure.dirac_apply' _ hs]

/-- Every function into a normed group is integrable under `sparseThreePointMeasure`. -/
@[simp]
theorem integrable_sparseThreePointMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f sparseThreePointMeasure := by
  have h8 : (8⁻¹ : ℝ≥0∞) ≠ ∞ := by finiteness
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [sparseThreePointMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure h8).add_measure
    ((integrable_dirac (by simp)).smul_measure h34) |>.add_measure
    ((integrable_dirac (by simp)).smul_measure h8)

/-- Explicit evaluation of Bochner integrals against `sparseThreePointMeasure`. -/
theorem integral_sparseThreePointMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂sparseThreePointMeasure =
      (1 / 8 : ℝ) * f (-2) + (3 / 4 : ℝ) * f 0 + (1 / 8 : ℝ) * f 2 := by
  have h8 : (8⁻¹ : ℝ≥0∞) ≠ ∞ := by finiteness
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := by finiteness
  have hd1 : Integrable f ((8⁻¹ : ℝ≥0∞) • Measure.dirac (-2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure h8
  have hd2 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure h34
  have hd3 : Integrable f ((8⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure h8
  rw [sparseThreePointMeasure_def, integral_add_measure (hd1.add_measure hd2) hd3,
    integral_add_measure hd1 hd2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_div]; ring

/-- Under `sparseThreePointMeasure`, the first cumulant of `id` is `0`. -/
@[simp, grind =] theorem firstCumulant_id_sparseThreePointMeasure :
    firstCumulant (id : ℝ → ℝ) sparseThreePointMeasure = 0 := by
  rw [firstCumulant_def, integral_sparseThreePointMeasure]; norm_num

/-- Under `sparseThreePointMeasure`, the second cumulant of `id` is `1`. -/
@[simp, grind =] theorem secondCumulant_id_sparseThreePointMeasure :
    secondCumulant (id : ℝ → ℝ) sparseThreePointMeasure = 1 := by
  rw [secondCumulant_def, integral_sparseThreePointMeasure, integral_sparseThreePointMeasure]
  norm_num

/-- Under `sparseThreePointMeasure`, the third cumulant of `id` is `0`. -/
@[simp, grind =] theorem thirdCumulant_id_sparseThreePointMeasure :
    thirdCumulant (id : ℝ → ℝ) sparseThreePointMeasure = 0 := by
  rw [thirdCumulant_def, integral_sparseThreePointMeasure, integral_sparseThreePointMeasure,
    integral_sparseThreePointMeasure]; norm_num

/-- Under `sparseThreePointMeasure`, the fourth cumulant of `id` is `1`. -/
@[simp, grind =] theorem fourthCumulant_id_sparseThreePointMeasure :
    fourthCumulant (id : ℝ → ℝ) sparseThreePointMeasure = 1 := by
  rw [fourthCumulant_def, integral_sparseThreePointMeasure, integral_sparseThreePointMeasure,
    integral_sparseThreePointMeasure, integral_sparseThreePointMeasure]; norm_num

/-- Under `sparseThreePointMeasure`, the coordinate observable is super-kurtotic. -/
theorem isSuperkurtotic_id_sparseThreePointMeasure :
    IsSuperkurtotic (id : ℝ → ℝ) sparseThreePointMeasure := by simp

/-- Under `sparseThreePointMeasure`, the coordinate observable is not sub-kurtotic. -/
theorem not_isSubkurtotic_id_sparseThreePointMeasure :
    ¬ IsSubkurtotic (id : ℝ → ℝ) sparseThreePointMeasure :=
  isSuperkurtotic_id_sparseThreePointMeasure.not_isSubkurtotic

/-- Non-vacuity and non-tautology witness on `ℝ`: there exist probability laws under which the
coordinate observable is sub-kurtotic and under which it is not sub-kurtotic. -/
theorem exists_isSubkurtotic_and_not_isSubkurtotic :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsSubkurtotic id μ) ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬ IsSubkurtotic id ν :=
  ⟨⟨TauCeti.Probability.rademacherMeasure, inferInstance, isSubkurtotic_id_rademacherMeasure⟩,
    ⟨sparseThreePointMeasure, inferInstance, not_isSubkurtotic_id_sparseThreePointMeasure⟩⟩

/-- Non-vacuity and non-tautology witness on `ℝ`: there exist probability laws under which the
coordinate observable is mesokurtic and under which it is not mesokurtic. -/
theorem exists_isMesokurtic_and_not_isMesokurtic :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsMesokurtic id μ) ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬ IsMesokurtic id ν :=
  ⟨⟨gaussianReal 0 1, inferInstance, isMesokurtic_id_gaussianReal 0 1⟩,
    ⟨TauCeti.Probability.rademacherMeasure, inferInstance, not_isMesokurtic_id_rademacherMeasure⟩⟩

/-- Non-vacuity and non-tautology witness on `ℝ`: there exist probability laws under which the
coordinate observable is super-kurtotic and under which it is not super-kurtotic. -/
theorem exists_isSuperkurtotic_and_not_isSuperkurtotic :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsSuperkurtotic id μ) ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬ IsSuperkurtotic id ν :=
  ⟨⟨sparseThreePointMeasure, inferInstance, isSuperkurtotic_id_sparseThreePointMeasure⟩,
    ⟨gaussianReal 0 1, inferInstance, by simp⟩⟩

end Witnesses

section CumulantExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_abs_pow_of_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {p q : ℕ} (hpq : p ≤ q)
    (hint : Integrable (fun ω ↦ |X ω| ^ q) μ) :
    Integrable (fun ω ↦ |X ω| ^ p) μ := by
  have hnormq : Integrable (fun ω ↦ ‖X ω‖ ^ q) μ := by simpa only [Real.norm_eq_abs] using hint
  simpa only [Real.norm_eq_abs] using integrable_norm_pow_of_le hX hpq hnormq

private lemma integrable_pow_of_integrable_abs_pow [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {p q : ℕ} (hpq : p ≤ q)
    (hint : Integrable (fun ω ↦ |X ω| ^ q) μ) :
    Integrable (fun ω ↦ X ω ^ p) μ := by
  have habs : Integrable (fun ω ↦ |X ω| ^ p) μ := integrable_abs_pow_of_le hX hpq hint
  exact (integrable_norm_iff (f := fun ω ↦ X ω ^ p) (hX.pow p)).mp
    (by simpa only [Real.norm_eq_abs, abs_pow] using habs)

private lemma abs_taylor_origin_le {g : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM : ∀ t, |iteratedDeriv (k + 1) g t| ≤ M) (x : ℝ) :
    |g x - taylorWithinEval g k univ 0 x| ≤ M / (k + 1)! * |x| ^ (k + 1) := by
  rw [div_mul_eq_mul_div]
  simpa only [sub_zero] using
    TauCeti.abs_sub_taylorWithinEval_le (x₀ := 0) (fun t _ ↦ hg.contDiffAt) fun s _ ↦ hM s

private lemma abs_mul_sub_mul_taylor_origin_le {f : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hf : ContDiff ℝ (k + 1) f) (hM : ∀ t, |iteratedDeriv (k + 1) f t| ≤ M) (x : ℝ) :
    |x * f x - x * taylorWithinEval f k univ 0 x| ≤ M / (k + 1)! * |x| ^ (k + 2) := by
  calc
    |x * f x - x * taylorWithinEval f k univ 0 x|
      = |x| * |f x - taylorWithinEval f k univ 0 x| := by rw [← mul_sub, abs_mul]
    _ ≤ |x| * (M / (k + 1)! * |x| ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (abs_taylor_origin_le hf hM x) (abs_nonneg x)
    _ = M / (k + 1)! * |x| ^ (k + 2) := by rw [pow_succ' |x| (k + 1)]; ring

private lemma continuous_taylor_origin (g : ℝ → ℝ) (k : ℕ) :
    Continuous fun x ↦ taylorWithinEval g k univ 0 x := by
  simp only [taylor_within_apply, iteratedDerivWithin_univ]; fun_prop

private lemma integrable_comp_of_taylor_origin [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {g : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM : ∀ t, |iteratedDeriv (k + 1) g t| ≤ M)
    (hint : Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ) :
    Integrable (fun ω ↦ g (X ω)) μ ∧
      |∫ ω, g (X ω) ∂μ -
          ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j g 0 * ∫ ω, X ω ^ j ∂μ| ≤
        M / (k + 1)! * ∫ ω, |X ω| ^ (k + 1) ∂μ := by
  let P : ℝ → ℝ := fun x ↦ taylorWithinEval g k univ 0 x
  have hPterm : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ ((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j g 0) μ := fun j hj ↦ by
    have hjle : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
    simpa only [smul_eq_mul, sub_zero, mul_comm, mul_left_comm, mul_assoc] using
      ((integrable_pow_of_integrable_abs_pow hX hjle hint).const_mul
        (iteratedDeriv j g 0)).const_mul (j ! : ℝ)⁻¹
  have hPint : Integrable (fun ω ↦ P (X ω)) μ := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]
    exact integrable_finsetSum _ hPterm
  have hPval : (∫ ω, P (X ω) ∂μ) =
      ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j g 0 * ∫ ω, X ω ^ j ∂μ := by
    simp only [P, taylor_within_apply, iteratedDerivWithin_univ]
    rw [integral_finsetSum _ hPterm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ ((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j g 0) =
        fun ω ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j g 0) * X ω ^ j :=
      funext fun _ ↦ by simp only [smul_eq_mul, sub_zero]; ring
    rw [heq, integral_const_mul]
  have hRmeas : AEStronglyMeasurable (fun ω ↦ g (X ω) - P (X ω)) μ :=
    (hg.continuous.sub (continuous_taylor_origin g k)).comp_aestronglyMeasurable hX
  have hRbound : ∀ ω, ‖g (X ω) - P (X ω)‖ ≤ M / (k + 1)! * |X ω| ^ (k + 1) := fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_taylor_origin_le hg hM (X ω)
  have hgint : Integrable (fun ω ↦ g (X ω)) μ :=
    ((Integrable.mono' (hint.const_mul _) hRmeas (Filter.Eventually.of_forall hRbound)).add
      hPint).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  refine ⟨hgint, ?_⟩
  rw [← hPval, ← integral_sub hgint hPint]
  have hb := norm_integral_le_of_norm_le (hint.const_mul (M / (k + 1)!))
    (Filter.Eventually.of_forall hRbound)
  rwa [integral_const_mul, Real.norm_eq_abs] at hb

private lemma integrable_mul_of_taylor_origin [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {f : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hf : ContDiff ℝ (k + 1) f) (hM : ∀ t, |iteratedDeriv (k + 1) f t| ≤ M)
    (hint : Integrable (fun ω ↦ |X ω| ^ (k + 2)) μ) :
    Integrable (fun ω ↦ X ω * f (X ω)) μ ∧
      |∫ ω, X ω * f (X ω) ∂μ -
          ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ| ≤
        M / (k + 1)! * ∫ ω, |X ω| ^ (k + 2) ∂μ := by
  let P : ℝ → ℝ := fun x ↦ taylorWithinEval f k univ 0 x
  have hPterm : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ X ω * (((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0)) μ :=
    fun j hj ↦ by
      have hjle : j + 1 ≤ k + 2 := by have := Finset.mem_range.mp hj; omega
      have heq : (fun ω ↦ X ω * (((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0)) =
          fun ω ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j f 0) * X ω ^ (j + 1) :=
        funext fun _ ↦ by simp only [smul_eq_mul, sub_zero, pow_succ']; ring
      rw [heq]; exact (integrable_pow_of_integrable_abs_pow hX hjle hint).const_mul _
  have hsum : (fun ω ↦ X ω * P (X ω)) = fun ω ↦ ∑ j ∈ Finset.range (k + 1),
      X ω * (((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0) :=
    funext fun _ ↦ by simp only [P, taylor_within_apply, iteratedDerivWithin_univ, Finset.mul_sum]
  have hPint : Integrable (fun ω ↦ X ω * P (X ω)) μ := by
    rw [hsum]; exact integrable_finsetSum _ hPterm
  have hPval : (∫ ω, X ω * P (X ω) ∂μ) =
      ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ := by
    rw [hsum, integral_finsetSum _ hPterm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun ω ↦ X ω * (((j ! : ℝ)⁻¹ * (X ω - 0) ^ j) • iteratedDeriv j f 0)) =
        fun ω ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j f 0) * X ω ^ (j + 1) :=
      funext fun _ ↦ by simp only [smul_eq_mul, sub_zero, pow_succ']; ring
    rw [heq, integral_const_mul]
  have hRmeas : AEStronglyMeasurable (fun ω ↦ X ω * f (X ω) - X ω * P (X ω)) μ :=
    ((continuous_id.mul hf.continuous).sub
      (continuous_id.mul (continuous_taylor_origin f k))).comp_aestronglyMeasurable hX
  have hRbound :
      ∀ ω, ‖X ω * f (X ω) - X ω * P (X ω)‖ ≤ M / (k + 1)! * |X ω| ^ (k + 2) := fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_mul_sub_mul_taylor_origin_le hf hM (X ω)
  have hfint : Integrable (fun ω ↦ X ω * f (X ω)) μ :=
    ((Integrable.mono' (hint.const_mul _) hRmeas (Filter.Eventually.of_forall hRbound)).add
      hPint).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  refine ⟨hfint, ?_⟩
  rw [← hPval, ← integral_sub hfint hPint]
  have hb := norm_integral_le_of_norm_le (hint.const_mul (M / (k + 1)!))
    (Filter.Eventually.of_forall hRbound)
  rwa [integral_const_mul, Real.norm_eq_abs] at hb

/-- Integrability of `X * f(X)` under a finite measure when `|X|³ ∈ L¹(μ)` and `f ∈ C²(ℝ)` has
bounded second derivative. -/
theorem integrable_mul_of_integrable_abs_pow_three [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 2 f) (hM₂ : ∀ t, |iteratedDeriv 2 f t| ≤ M₂) :
    Integrable (fun ω ↦ X ω * f (X ω)) μ :=
  (integrable_mul_of_taylor_origin (k := 1) hX hf hM₂ hint).1

/-- Integrability of `f'(X)` under a finite measure when `|X|³ ∈ L¹(μ)` and `f ∈ C²(ℝ)` has
bounded second derivative. -/
theorem integrable_deriv_of_integrable_abs_pow_three [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 2 f) (hM₂ : ∀ t, |iteratedDeriv 2 f t| ≤ M₂) :
    Integrable (fun ω ↦ deriv f (X ω)) μ :=
  (integrable_comp_of_taylor_origin (k := 0) hX hf.deriv'
    (fun t ↦ by simpa only [← iteratedDeriv_succ'] using hM₂ t)
    (integrable_abs_pow_of_le hX (by decide) hint)).1

/-- **First-order cumulant-by-parts expansion (origin form)**: on a finite measure space, for a
centered observable `X` with `|X|³ ∈ L¹(μ)` and `f ∈ C²(ℝ)` satisfying `|f''| ≤ M₂`,
`|∫ X f(X) dμ - κ₂(X; μ) f'(0)| ≤ (M₂ / 2) ∫ |X|³ dμ`. -/
theorem abs_integral_mul_sub_firstOrder_origin_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 2 f) (hM₂ : ∀ t, |iteratedDeriv 2 f t| ≤ M₂) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0| ≤
      M₂ / 2 * ∫ ω, |X ω| ^ 3 ∂μ := by
  obtain ⟨_, hb⟩ := integrable_mul_of_taylor_origin (k := 1) hX hf hM₂ hint
  have hsum : (∑ j ∈ Finset.range 2, (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ) =
      secondCumulant X μ * deriv f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, iteratedDeriv_zero,
      iteratedDeriv_one, hX0, ← secondCumulant_of_integral_eq_zero hX0]
    norm_num [Nat.factorial]; ring
  rw [hsum] at hb
  simpa only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] using hb

/-- **First-order cumulant-by-parts expansion (Stein expectation form)**: on a probability space,
for a centered observable `X` with `|X|³ ∈ L¹(μ)` and `f ∈ C²(ℝ)` satisfying `|f''| ≤ M₂`,
`|∫ X f(X) dμ - κ₂(X; μ) ∫ f'(X) dμ| ≤ (M₂ / 2) ∫ |X|³ dμ + M₂ κ₂(X; μ) ∫ |X| dμ`. -/
theorem abs_integral_mul_sub_secondCumulant_mul_integral_deriv_le [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 2 f) (hM₂ : ∀ t, |iteratedDeriv 2 f t| ≤ M₂) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ| ≤
      M₂ / 2 * ∫ ω, |X ω| ^ 3 ∂μ + M₂ * secondCumulant X μ * ∫ ω, |X ω| ∂μ := by
  have horig := abs_integral_mul_sub_firstOrder_origin_le hX hX0 hint hf hM₂
  obtain ⟨_, hgb⟩ := integrable_comp_of_taylor_origin (k := 0) hX hf.deriv'
    (fun t ↦ by simpa only [← iteratedDeriv_succ'] using hM₂ t)
    (integrable_abs_pow_of_le hX (by decide) hint)
  have hderiv_diff : |∫ ω, deriv f (X ω) ∂μ - deriv f 0| ≤ M₂ * ∫ ω, |X ω| ∂μ := by
    simpa only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Nat.zero_add, Nat.factorial_one, div_one, pow_one] using hgb
  have hκ2 : 0 ≤ secondCumulant X μ := secondCumulant_nonneg_of_integral_eq_zero hX0
  have hshift :
      |secondCumulant X μ * deriv f 0 - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ| ≤
        M₂ * secondCumulant X μ * ∫ ω, |X ω| ∂μ := by
    calc
      |secondCumulant X μ * deriv f 0 - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ|
        = secondCumulant X μ * |∫ ω, deriv f (X ω) ∂μ - deriv f 0| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hκ2, abs_sub_comm]
      _ ≤ secondCumulant X μ * (M₂ * ∫ ω, |X ω| ∂μ) := mul_le_mul_of_nonneg_left hderiv_diff hκ2
      _ = M₂ * secondCumulant X μ * ∫ ω, |X ω| ∂μ := by ring
  have hdecomp : ∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ =
      (∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0) +
        (secondCumulant X μ * deriv f 0 - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ) := by ring
  rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add horig hshift)

/-- Integrability of `X * f(X)` under a finite measure when `|X|⁴ ∈ L¹(μ)` and `f ∈ C³(ℝ)` has
bounded third derivative. -/
theorem integrable_mul_of_integrable_abs_pow_four [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ 4) μ)
    {f : ℝ → ℝ} {M₃ : ℝ} (hf : ContDiff ℝ 3 f) (hM₃ : ∀ t, |iteratedDeriv 3 f t| ≤ M₃) :
    Integrable (fun ω ↦ X ω * f (X ω)) μ :=
  (integrable_mul_of_taylor_origin (k := 2) hX hf hM₃ hint).1

/-- **Second-order skewness cumulant-by-parts expansion**: on a finite measure space, for a
centered observable `X` with `|X|⁴ ∈ L¹(μ)` and `f ∈ C³(ℝ)` satisfying `|f⁽³⁾| ≤ M₃`,
`|∫ X f(X) dμ - κ₂(X; μ) f'(0) - (κ₃(X; μ) / 2) f''(0)| ≤ (M₃ / 6) ∫ |X|⁴ dμ`. -/
theorem abs_integral_mul_sub_secondOrder_origin_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ 4) μ)
    {f : ℝ → ℝ} {M₃ : ℝ} (hf : ContDiff ℝ 3 f) (hM₃ : ∀ t, |iteratedDeriv 3 f t| ≤ M₃) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0 -
        thirdCumulant X μ / 2 * iteratedDeriv 2 f 0| ≤
      M₃ / 6 * ∫ ω, |X ω| ^ 4 ∂μ := by
  obtain ⟨_, hb⟩ := integrable_mul_of_taylor_origin (k := 2) hX hf hM₃ hint
  have hsum : (∑ j ∈ Finset.range 3, (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ) =
      secondCumulant X μ * deriv f 0 + thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, iteratedDeriv_zero,
      iteratedDeriv_one, hX0, ← secondCumulant_of_integral_eq_zero hX0,
      ← thirdCumulant_of_integral_eq_zero hX0]
    norm_num [Nat.factorial]; ring
  have hfact : (3 ! : ℝ) = 6 := by norm_num [Nat.factorial]
  have hlhs : ∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0 -
      thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 =
      ∫ ω, X ω * f (X ω) ∂μ -
        ∑ j ∈ Finset.range 3, (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ := by
    rw [hsum]; ring
  rw [hlhs]; simpa only [Nat.reduceAdd, hfact] using hb

/-- Integrability of `X * f(X)` under a probability measure when `|X|⁵ ∈ L¹(μ)` and `f ∈ C⁴(ℝ)`
has bounded fourth derivative. -/
theorem integrable_mul_of_integrable_abs_pow_five [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ 5) μ)
    {f : ℝ → ℝ} {M₄ : ℝ} (hf : ContDiff ℝ 4 f) (hM₄ : ∀ t, |iteratedDeriv 4 f t| ≤ M₄) :
    Integrable (fun ω ↦ X ω * f (X ω)) μ :=
  (integrable_mul_of_taylor_origin (k := 3) hX hf hM₄ hint).1

/-- Integrability of `f'(X)` under a probability measure when `|X|⁵ ∈ L¹(μ)` and `f ∈ C⁴(ℝ)` has
bounded fourth derivative. -/
theorem integrable_deriv_of_integrable_abs_pow_five [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hint : Integrable (fun ω ↦ |X ω| ^ 5) μ)
    {f : ℝ → ℝ} {M₄ : ℝ} (hf : ContDiff ℝ 4 f) (hM₄ : ∀ t, |iteratedDeriv 4 f t| ≤ M₄) :
    Integrable (fun ω ↦ deriv f (X ω)) μ :=
  (integrable_comp_of_taylor_origin (k := 2) hX hf.deriv'
    (fun t ↦ by simpa only [← iteratedDeriv_succ'] using hM₄ t)
    (integrable_abs_pow_of_le hX (by decide) hint)).1

/-- **Third-order kurtosis Maclaurin expansion (origin form)**: on a probability space, for a
centered observable `X` with `|X|⁵ ∈ L¹(μ)` and `f ∈ C⁴(ℝ)` satisfying `|f⁽⁴⁾| ≤ M₄`,
`|∫ X f(X) dμ - κ₂ f'(0) - (κ₃ / 2) f''(0) - ((κ₄ + 3 κ₂²) / 6) f⁽³⁾(0)| ≤ (M₄ / 24) ∫ |X|⁵ dμ`. -/
theorem abs_integral_mul_sub_thirdOrder_origin_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ 5) μ)
    {f : ℝ → ℝ} {M₄ : ℝ} (hf : ContDiff ℝ 4 f) (hM₄ : ∀ t, |iteratedDeriv 4 f t| ≤ M₄) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0 -
        thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 -
        (fourthCumulant X μ + 3 * secondCumulant X μ ^ 2) / 6 * iteratedDeriv 3 f 0| ≤
      M₄ / 24 * ∫ ω, |X ω| ^ 5 ∂μ := by
  obtain ⟨_, hb⟩ := integrable_mul_of_taylor_origin (k := 3) hX hf hM₄ hint
  have hm4 : ∫ ω, X ω ^ 4 ∂μ = fourthCumulant X μ + 3 * secondCumulant X μ ^ 2 := by
    rw [fourthCumulant_of_integral_eq_zero hX0, secondCumulant_of_integral_eq_zero hX0]; ring
  have hsum : (∑ j ∈ Finset.range 4, (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ) =
      secondCumulant X μ * deriv f 0 + thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 +
        (fourthCumulant X μ + 3 * secondCumulant X μ ^ 2) / 6 * iteratedDeriv 3 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, iteratedDeriv_zero,
      iteratedDeriv_one, hX0, hm4, ← secondCumulant_of_integral_eq_zero hX0,
      ← thirdCumulant_of_integral_eq_zero hX0]
    norm_num [Nat.factorial]; ring
  have hfact : (4 ! : ℝ) = 24 := by norm_num [Nat.factorial]
  have hlhs : ∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0 -
      thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 -
      (fourthCumulant X μ + 3 * secondCumulant X μ ^ 2) / 6 * iteratedDeriv 3 f 0 =
      ∫ ω, X ω * f (X ω) ∂μ -
        ∑ j ∈ Finset.range 4, (j ! : ℝ)⁻¹ * iteratedDeriv j f 0 * ∫ ω, X ω ^ (j + 1) ∂μ := by
    rw [hsum]; ring
  rw [hlhs]; simpa only [Nat.reduceAdd, hfact] using hb

/-- **Third-order expectation-shifted cumulant-by-parts expansion**: on a probability space, for a
centered observable `X` with `|X|⁵ ∈ L¹(μ)` and `f ∈ C⁴(ℝ)` satisfying `|f⁽⁴⁾| ≤ M₄`, replacing
`f'(0)` by `∫ f'(X) dμ` cancels the `3 κ₂²` Gaussian Wick pairing and leaves pure cumulants
`κ₂`, `κ₃`, `κ₄` up to `(M₄ / 6) κ₂ ∫ |X|³ dμ + (M₄ / 24) ∫ |X|⁵ dμ`. -/
theorem abs_integral_mul_sub_cumulant_expansion_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hX0 : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ |X ω| ^ 5) μ)
    {f : ℝ → ℝ} {M₄ : ℝ} (hf : ContDiff ℝ 4 f) (hM₄ : ∀ t, |iteratedDeriv 4 f t| ≤ M₄) :
    |∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ -
        thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 -
        fourthCumulant X μ / 6 * iteratedDeriv 3 f 0| ≤
      M₄ / 6 * secondCumulant X μ * ∫ ω, |X ω| ^ 3 ∂μ +
        M₄ / 24 * ∫ ω, |X ω| ^ 5 ∂μ := by
  have horig := abs_integral_mul_sub_thirdOrder_origin_le hX hX0 hint hf hM₄
  obtain ⟨_, hgb⟩ := integrable_comp_of_taylor_origin (k := 2) hX hf.deriv'
    (fun t ↦ by simpa only [← iteratedDeriv_succ'] using hM₄ t)
    (integrable_abs_pow_of_le hX (by decide) hint)
  have hPg : (∑ j ∈ Finset.range 3,
      (j ! : ℝ)⁻¹ * iteratedDeriv j (deriv f) 0 * ∫ ω, X ω ^ j ∂μ) =
      deriv f 0 + secondCumulant X μ / 2 * iteratedDeriv 3 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ← iteratedDeriv_succ', integral_const, probReal_univ, smul_eq_mul,
      mul_one, hX0, ← secondCumulant_of_integral_eq_zero hX0]
    rw [iteratedDeriv_one]
    norm_num [Nat.factorial]; ring
  have hfact : (3 ! : ℝ) = 6 := by norm_num [Nat.factorial]
  set shiftVal : ℝ := deriv f 0 + secondCumulant X μ / 2 * iteratedDeriv 3 f 0
  have hderiv_diff : |∫ ω, deriv f (X ω) ∂μ - shiftVal| ≤ M₄ / 6 * ∫ ω, |X ω| ^ 3 ∂μ := by
    rw [hPg] at hgb; simpa only [Nat.reduceAdd, hfact, shiftVal] using hgb
  have hκ2 : 0 ≤ secondCumulant X μ := secondCumulant_nonneg_of_integral_eq_zero hX0
  have hshift :
      |secondCumulant X μ * shiftVal - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ| ≤
        M₄ / 6 * secondCumulant X μ * ∫ ω, |X ω| ^ 3 ∂μ := by
    calc
      |secondCumulant X μ * shiftVal - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ|
        = secondCumulant X μ * |∫ ω, deriv f (X ω) ∂μ - shiftVal| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hκ2, abs_sub_comm]
      _ ≤ secondCumulant X μ * (M₄ / 6 * ∫ ω, |X ω| ^ 3 ∂μ) :=
          mul_le_mul_of_nonneg_left hderiv_diff hκ2
      _ = M₄ / 6 * secondCumulant X μ * ∫ ω, |X ω| ^ 3 ∂μ := by ring
  have hdecomp :
      ∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ -
          thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 -
          fourthCumulant X μ / 6 * iteratedDeriv 3 f 0 =
        (secondCumulant X μ * shiftVal - secondCumulant X μ * ∫ ω, deriv f (X ω) ∂μ) +
          (∫ ω, X ω * f (X ω) ∂μ - secondCumulant X μ * deriv f 0 -
            thirdCumulant X μ / 2 * iteratedDeriv 2 f 0 -
            (fourthCumulant X μ + 3 * secondCumulant X μ ^ 2) / 6 * iteratedDeriv 3 f 0) := by
    simp only [shiftVal]; ring
  rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hshift horig)

end CumulantExpansion

end ProbabilityTheory

end

