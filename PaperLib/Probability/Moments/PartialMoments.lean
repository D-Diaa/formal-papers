module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Partial Moments, Sharp Cantelli–Moment Bounds, and Semi-Infinite Moment Duality

This module develops lower and upper partial moments on `ℝ`, sharp univariate second-moment
extremal bounds (Chebyshev–Cantelli tail bounds and first- and second-order partial-moment bounds
over probability laws with prescribed mean and variance), and weak and strong duality for the
general linear semi-infinite problem of moments:

- **Lower and upper partial moments**: `ProbabilityTheory.lowerPartialMoment` and
  `ProbabilityTheory.upperPartialMoment` defined by pattern matching on `k : ℕ`
  (`μ.real (Set.Iic τ)` and `μ.real (Set.Ici τ)` at `k = 0`, and
  `∫ x, (max (τ - x) 0) ^ (k + 1) ∂μ` and `∫ x, (max (x - τ) 0) ^ (k + 1) ∂μ` at `k + 1` to
  avoid `0 ^ 0 = 1`), with nonnegativity, threshold monotonicity and antitonicity, first-order
  put–call parity, and second-order variance-plus-bias decomposition.
- **Sharp univariate second-moment bounds**: upper bounds for every feasible probability measure
  with finite second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2` (`σ ≥ 0`), together
  with exact `sSup` characterizations (`ProbabilityTheory.sSup_measureReal_Iic_eq`,
  `ProbabilityTheory.sSup_measureReal_Ici_eq`, `ProbabilityTheory.sSup_lowerPartialMoment_one_eq`,
  `ProbabilityTheory.sSup_upperPartialMoment_one_eq`,
  `ProbabilityTheory.sSup_lowerPartialMoment_two_eq`,
  `ProbabilityTheory.sSup_upperPartialMoment_two_eq`) proved via explicit two-point Bernoulli laws
  and limiting two-point mixtures.
- **General linear semi-infinite moment duality**: admissible finite measure sets
  (`ProbabilityTheory.MomentAdmissible`), moment cones (`ProbabilityTheory.momentCone`),
  unconditional weak duality (`ProbabilityTheory.momentProblem_weakDuality`), and strong duality
  (`ProbabilityTheory.momentProblem_strongDuality`) in `EReal` whenever the target moment vector
  lies in `interior (momentCone g f)`, proved via Hahn–Banach point–closed separation on the closure
  of the hypograph cone in `EuclideanSpace ℝ (Fin (m + 1))` and Dirac point masses.

## Main declarations

- `ProbabilityTheory.lowerPartialMoment`, `ProbabilityTheory.upperPartialMoment`,
  `ProbabilityTheory.lowerPartialMoment_def`, `ProbabilityTheory.upperPartialMoment_def`,
  `ProbabilityTheory.lowerPartialMoment_zero`, `ProbabilityTheory.lowerPartialMoment_succ`,
  `ProbabilityTheory.upperPartialMoment_zero`, `ProbabilityTheory.upperPartialMoment_succ`,
  `ProbabilityTheory.lowerPartialMoment_nonneg`, `ProbabilityTheory.upperPartialMoment_nonneg`,
  `ProbabilityTheory.lowerPartialMoment_mono`, `ProbabilityTheory.upperPartialMoment_antitone`,
  `ProbabilityTheory.upperPartialMoment_one_sub_lowerPartialMoment_one`,
  `ProbabilityTheory.lowerPartialMoment_two_add_upperPartialMoment_two`: lower and upper partial
  moments and their basic calculus.
- `ProbabilityTheory.measureReal_Iic_le_of_secondMoment`,
  `ProbabilityTheory.measureReal_Ici_le_of_secondMoment`,
  `ProbabilityTheory.lowerPartialMoment_one_le_of_secondMoment`,
  `ProbabilityTheory.upperPartialMoment_one_le_of_secondMoment`,
  `ProbabilityTheory.lowerPartialMoment_two_le_of_secondMoment`,
  `ProbabilityTheory.upperPartialMoment_two_le_of_secondMoment`: pointwise second-moment bounds.
- `ProbabilityTheory.sSup_measureReal_Iic_eq`, `ProbabilityTheory.sSup_measureReal_Ici_eq`,
  `ProbabilityTheory.sSup_lowerPartialMoment_one_eq`,
  `ProbabilityTheory.sSup_upperPartialMoment_one_eq`,
  `ProbabilityTheory.sSup_lowerPartialMoment_two_eq`,
  `ProbabilityTheory.sSup_upperPartialMoment_two_eq`: exact `sSup` formulas over laws with fixed
  first two moments.
- `ProbabilityTheory.MomentAdmissible`, `ProbabilityTheory.MomentAdmissible_def`,
  `ProbabilityTheory.mem_MomentAdmissible`, `ProbabilityTheory.zero_mem_MomentAdmissible`,
  `ProbabilityTheory.momentCone`, `ProbabilityTheory.momentCone_def`,
  `ProbabilityTheory.mem_momentCone`, `ProbabilityTheory.zero_mem_momentCone`,
  `ProbabilityTheory.convex_momentCone`, `ProbabilityTheory.momentProblem_weakDuality`,
  `ProbabilityTheory.momentProblem_strongDuality`: semi-infinite moment problem cones, weak
  duality, and interior-point strong duality.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Lower and upper partial moments -/

section PartialMoments

/-- The `k`-th lower partial moment of a real measure `μ` below threshold `τ`: `μ.real (Set.Iic τ)`
for `k = 0`, and `∫ x, (max (τ - x) 0) ^ (k + 1) ∂μ` for order `k + 1`. -/
noncomputable def lowerPartialMoment : ℕ → ℝ → Measure ℝ → ℝ
  | 0, τ, μ => μ.real (Set.Iic τ)
  | k + 1, τ, μ => ∫ x, (max (τ - x) 0) ^ (k + 1) ∂μ

/-- The `k`-th upper partial moment of a real measure `μ` above threshold `τ`: `μ.real (Set.Ici τ)`
for `k = 0`, and `∫ x, (max (x - τ) 0) ^ (k + 1) ∂μ` for order `k + 1`. -/
noncomputable def upperPartialMoment : ℕ → ℝ → Measure ℝ → ℝ
  | 0, τ, μ => μ.real (Set.Ici τ)
  | k + 1, τ, μ => ∫ x, (max (x - τ) 0) ^ (k + 1) ∂μ

/-- Unfolding formula for `ProbabilityTheory.lowerPartialMoment` across all orders `k : ℕ`. -/
theorem lowerPartialMoment_def (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    lowerPartialMoment k τ μ =
      if k = 0 then μ.real (Set.Iic τ) else ∫ x, (max (τ - x) 0) ^ k ∂μ := by
  cases k <;> simp [lowerPartialMoment]

/-- Unfolding formula for `ProbabilityTheory.upperPartialMoment` across all orders `k : ℕ`. -/
theorem upperPartialMoment_def (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    upperPartialMoment k τ μ =
      if k = 0 then μ.real (Set.Ici τ) else ∫ x, (max (x - τ) 0) ^ k ∂μ := by
  cases k <;> simp [upperPartialMoment]

/-- Evaluation of `ProbabilityTheory.lowerPartialMoment` at order `0`. -/
@[simp, grind =]
theorem lowerPartialMoment_zero (τ : ℝ) (μ : Measure ℝ) :
    lowerPartialMoment 0 τ μ = μ.real (Set.Iic τ) := rfl

/-- Evaluation of `ProbabilityTheory.lowerPartialMoment` at successor order `k + 1`. -/
@[simp, grind =]
theorem lowerPartialMoment_succ (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    lowerPartialMoment (k + 1) τ μ = ∫ x, (max (τ - x) 0) ^ (k + 1) ∂μ := rfl

/-- Evaluation of `ProbabilityTheory.upperPartialMoment` at order `0`. -/
@[simp, grind =]
theorem upperPartialMoment_zero (τ : ℝ) (μ : Measure ℝ) :
    upperPartialMoment 0 τ μ = μ.real (Set.Ici τ) := rfl

/-- Evaluation of `ProbabilityTheory.upperPartialMoment` at successor order `k + 1`. -/
@[simp, grind =]
theorem upperPartialMoment_succ (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    upperPartialMoment (k + 1) τ μ = ∫ x, (max (x - τ) 0) ^ (k + 1) ∂μ := rfl

/-- Every lower partial moment of a real measure is nonnegative. -/
theorem lowerPartialMoment_nonneg (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    0 ≤ lowerPartialMoment k τ μ := by
  cases k with
  | zero => exact measureReal_nonneg
  | succ k => exact integral_nonneg fun x ↦ pow_nonneg (le_max_right _ _) _

/-- Every upper partial moment of a real measure is nonnegative. -/
theorem upperPartialMoment_nonneg (k : ℕ) (τ : ℝ) (μ : Measure ℝ) :
    0 ≤ upperPartialMoment k τ μ := by
  cases k with
  | zero => exact measureReal_nonneg
  | succ k => exact integral_nonneg fun x ↦ pow_nonneg (le_max_right _ _) _

private lemma abs_max_zero_le_abs (u : ℝ) : |max u 0| ≤ |u| := by
  rcases le_total u 0 with hu | hu <;> simp [hu]

private lemma integrable_max_sub_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (k : ℕ) (hμ : MemLp id ((k + 1 : ℕ) : ℝ≥0∞) μ) (τ : ℝ) :
    Integrable (fun x ↦ (max (τ - x) 0) ^ (k + 1)) μ := by
  have hsub : MemLp (fun x ↦ τ - x) ((k + 1 : ℕ) : ℝ≥0∞) μ := (memLp_const τ).sub hμ
  have hmax : MemLp (fun x ↦ max (τ - x) 0) ((k + 1 : ℕ) : ℝ≥0∞) μ := by
    refine hsub.mono (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_zero_le_abs (τ - x)
  have hint := hmax.integrable_norm_pow (Nat.succ_ne_zero k)
  have heq : (fun x ↦ ‖max (τ - x) 0‖ ^ (k + 1)) = fun x ↦ (max (τ - x) 0) ^ (k + 1) := by
    ext x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
  rwa [heq] at hint

private lemma integrable_sub_max_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (k : ℕ) (hμ : MemLp id ((k + 1 : ℕ) : ℝ≥0∞) μ) (τ : ℝ) :
    Integrable (fun x ↦ (max (x - τ) 0) ^ (k + 1)) μ := by
  have hsub : MemLp (fun x ↦ x - τ) ((k + 1 : ℕ) : ℝ≥0∞) μ := hμ.sub (memLp_const τ)
  have hmax : MemLp (fun x ↦ max (x - τ) 0) ((k + 1 : ℕ) : ℝ≥0∞) μ := by
    refine hsub.mono (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_zero_le_abs (x - τ)
  have hint := hmax.integrable_norm_pow (Nat.succ_ne_zero k)
  have heq : (fun x ↦ ‖max (x - τ) 0‖ ^ (k + 1)) = fun x ↦ (max (x - τ) 0) ^ (k + 1) := by
    ext x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
  rwa [heq] at hint

/-- Monotonicity of `lowerPartialMoment k · μ` in the threshold `τ`: on a finite measure space `μ`
with `MemLp id k μ`, `τ₁ ≤ τ₂` implies `lowerPartialMoment k τ₁ μ ≤ lowerPartialMoment k τ₂ μ`. -/
theorem lowerPartialMoment_mono {k : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp id k μ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    lowerPartialMoment k τ₁ μ ≤ lowerPartialMoment k τ₂ μ := by
  cases k with
  | zero =>
    simpa using measureReal_mono (Set.Iic_subset_Iic.mpr hτ)
  | succ k =>
    simp only [lowerPartialMoment_succ]
    refine integral_mono (integrable_max_sub_pow k hμ τ₁)
      (integrable_max_sub_pow k hμ τ₂) fun x ↦ ?_
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _

/-- Antitonicity of `upperPartialMoment k · μ` in the threshold `τ`: on a finite measure space `μ`
with `MemLp id k μ`, `τ₁ ≤ τ₂` implies `upperPartialMoment k τ₂ μ ≤ upperPartialMoment k τ₁ μ`. -/
theorem upperPartialMoment_antitone {k : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp id k μ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    upperPartialMoment k τ₂ μ ≤ upperPartialMoment k τ₁ μ := by
  cases k with
  | zero =>
    simpa using measureReal_mono (Set.Ici_subset_Ici.mpr hτ)
  | succ k =>
    simp only [upperPartialMoment_succ]
    refine integral_mono (integrable_sub_max_pow k hμ τ₂)
      (integrable_sub_max_pow k hμ τ₁) fun x ↦ ?_
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _

/-- Put–call parity identity for first-order partial moments: for a probability measure `μ` on `ℝ`
with `MemLp id 1 μ`, `upperPartialMoment 1 τ μ - lowerPartialMoment 1 τ μ = (∫ x, x ∂μ) - τ`. -/
theorem upperPartialMoment_one_sub_lowerPartialMoment_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 1 μ) (τ : ℝ) :
    upperPartialMoment 1 τ μ - lowerPartialMoment 1 τ μ = (∫ x, x ∂μ) - τ := by
  have h1 : Integrable (fun x ↦ max (x - τ) 0) μ := by
    simpa using integrable_sub_max_pow 0 (by simpa using hμ) τ
  have h2 : Integrable (fun x ↦ max (τ - x) 0) μ := by
    simpa using integrable_max_sub_pow 0 (by simpa using hμ) τ
  have hid : Integrable (fun x : ℝ ↦ x) μ := memLp_one_iff_integrable.mp hμ
  change (∫ x, (max (x - τ) 0) ^ (0 + 1) ∂μ) -
    (∫ x, (max (τ - x) 0) ^ (0 + 1) ∂μ) = (∫ x, x ∂μ) - τ
  simp only [zero_add, pow_one]
  rw [← integral_sub h1 h2]
  have hpt : (fun x ↦ max (x - τ) 0 - max (τ - x) 0) = fun x ↦ x - τ := by
    ext x
    rcases le_total x τ with hx | hx <;> simp [hx]
  rw [hpt, integral_sub hid (integrable_const τ), integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- Second-moment decomposition into lower and upper second partial moments: for a probability
measure `μ` on `ℝ` with `MemLp id 2 μ`,
`lowerPartialMoment 2 τ μ + upperPartialMoment 2 τ μ = variance id μ + ((∫ x, x ∂μ) - τ) ^ 2`. -/
theorem lowerPartialMoment_two_add_upperPartialMoment_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (τ : ℝ) :
    lowerPartialMoment 2 τ μ + upperPartialMoment 2 τ μ =
      variance id μ + ((∫ x, x ∂μ) - τ) ^ 2 := by
  have h1 : Integrable (fun x ↦ (max (τ - x) 0) ^ 2) μ := by
    simpa using integrable_max_sub_pow 1 (by simpa using hμ) τ
  have h2 : Integrable (fun x ↦ (max (x - τ) 0) ^ 2) μ := by
    simpa using integrable_sub_max_pow 1 (by simpa using hμ) τ
  change (∫ x, (max (τ - x) 0) ^ (1 + 1) ∂μ) +
    (∫ x, (max (x - τ) 0) ^ (1 + 1) ∂μ) = variance id μ + ((∫ x, x ∂μ) - τ) ^ 2
  simp only [Nat.reduceAdd]
  rw [← integral_add h1 h2]
  have hpt : (fun x ↦ (max (τ - x) 0) ^ 2 + (max (x - τ) 0) ^ 2) = fun x ↦ (id x - τ) ^ 2 := by
    ext x
    rcases le_total x τ with hx | hx
    · simp [hx]
      ring
    · simp [hx]
  rw [hpt, integral_sub_const_sq hμ τ]
  rfl

end PartialMoments

/-! ### Sharp univariate second-moment bounds -/

section SecondMomentBounds

private noncomputable def twoPointUnitWeight (σ t : ℝ) : unitInterval :=
  ⟨σ ^ 2 / (σ ^ 2 + t ^ 2),
    ⟨div_nonneg (sq_nonneg σ) (add_nonneg (sq_nonneg σ) (sq_nonneg t)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t))
        (add_nonneg (sq_nonneg σ) (sq_nonneg t))⟩⟩

@[simp]
private lemma coe_twoPointUnitWeight (σ t : ℝ) :
    (twoPointUnitWeight σ t : ℝ) = σ ^ 2 / (σ ^ 2 + t ^ 2) := rfl

private lemma one_sub_coe_twoPointUnitWeight {σ t : ℝ} (h : σ ^ 2 + t ^ 2 ≠ 0) :
    1 - (twoPointUnitWeight σ t : ℝ) = t ^ 2 / (σ ^ 2 + t ^ 2) := by
  rw [coe_twoPointUnitWeight]
  field_simp [h]
  ring

private noncomputable def twoPointMomentLaw (μ₁ σ t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨bernoulliMeasure (μ₁ - t) (μ₁ + σ ^ 2 / t) (twoPointUnitWeight σ t), inferInstance⟩

private lemma memLp_id_twoPointMomentLaw (μ₁ σ t : ℝ) :
    MemLp id 2 (twoPointMomentLaw μ₁ σ t : Measure ℝ) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_bernoulliMeasure _ _ _ _)

private lemma integral_id_twoPointMomentLaw {μ₁ σ t : ℝ} (ht : t ≠ 0) :
    ∫ x, x ∂(twoPointMomentLaw μ₁ σ t : Measure ℝ) = μ₁ := by
  have hden : σ ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_ne_zero ht)).ne'
  change ∫ x, x ∂bernoulliMeasure (μ₁ - t) (μ₁ + σ ^ 2 / t) (twoPointUnitWeight σ t) = μ₁
  rw [integral_bernoulliMeasure]
  simp only [coe_twoPointUnitWeight, smul_eq_mul]
  field_simp [ht, hden]
  ring

private lemma integral_sq_twoPointMomentLaw {μ₁ σ t : ℝ} (ht : t ≠ 0) :
    ∫ x, x ^ 2 ∂(twoPointMomentLaw μ₁ σ t : Measure ℝ) = σ ^ 2 + μ₁ ^ 2 := by
  have hden : σ ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_ne_zero ht)).ne'
  change ∫ x, x ^ 2 ∂bernoulliMeasure (μ₁ - t) (μ₁ + σ ^ 2 / t)
    (twoPointUnitWeight σ t) = σ ^ 2 + μ₁ ^ 2
  rw [integral_bernoulliMeasure]
  simp only [coe_twoPointUnitWeight, smul_eq_mul]
  field_simp [ht, hden]
  ring

private lemma twoPointMomentLaw_real_Iic_ge (μ₁ σ t τ : ℝ) (hτ : μ₁ - t ≤ τ) :
    σ ^ 2 / (σ ^ 2 + t ^ 2) ≤ (twoPointMomentLaw μ₁ σ t : Measure ℝ).real (Set.Iic τ) := by
  change σ ^ 2 / (σ ^ 2 + t ^ 2) ≤
    (bernoulliMeasure (μ₁ - t) (μ₁ + σ ^ 2 / t) (twoPointUnitWeight σ t)).real (Set.Iic τ)
  by_cases hb : μ₁ + σ ^ 2 / t ∈ Set.Iic τ
  · rw [bernoulliMeasure_real_apply_of_mem_of_mem _ measurableSet_Iic hτ hb]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t))
      (add_nonneg (sq_nonneg σ) (sq_nonneg t))
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ measurableSet_Iic hτ hb,
      coe_twoPointUnitWeight]

private noncomputable def reflectLaw (Q : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Q : Measure ℝ).map Neg.neg, inferInstance⟩

private lemma memLp_id_reflectLaw {Q : ProbabilityMeasure ℝ} (hQ : MemLp id 2 (Q : Measure ℝ)) :
    MemLp id 2 (reflectLaw Q : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  change Integrable (fun x : ℝ ↦ x ^ 2) ((Q : Measure ℝ).map Neg.neg)
  rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
  have hsq : ((fun x : ℝ ↦ x ^ 2) ∘ Neg.neg) = fun x : ℝ ↦ x ^ 2 := by
    ext x
    simp
  rw [hsq]
  simpa using hQ.integrable_sq

private lemma integral_id_reflectLaw (Q : ProbabilityMeasure ℝ) :
    ∫ x, x ∂(reflectLaw Q : Measure ℝ) = -(∫ x, x ∂(Q : Measure ℝ)) := by
  change ∫ x, x ∂((Q : Measure ℝ).map Neg.neg) = -(∫ x, x ∂(Q : Measure ℝ))
  rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  simpa using integral_neg (fun x : ℝ ↦ x) (μ := (Q : Measure ℝ))

private lemma integral_sq_reflectLaw (Q : ProbabilityMeasure ℝ) :
    ∫ x, x ^ 2 ∂(reflectLaw Q : Measure ℝ) = ∫ x, x ^ 2 ∂(Q : Measure ℝ) := by
  change ∫ x, x ^ 2 ∂((Q : Measure ℝ).map Neg.neg) = ∫ x, x ^ 2 ∂(Q : Measure ℝ)
  rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp

private lemma reflectLaw_real_Iic (Q : ProbabilityMeasure ℝ) (τ : ℝ) :
    (reflectLaw Q : Measure ℝ).real (Set.Iic (-τ)) = (Q : Measure ℝ).real (Set.Ici τ) := by
  change ((Q : Measure ℝ).map Neg.neg).real (Set.Iic (-τ)) = (Q : Measure ℝ).real (Set.Ici τ)
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  congr 1
  ext x
  simp

private lemma lowerPartialMoment_reflectLaw (k : ℕ) (τ : ℝ) (Q : ProbabilityMeasure ℝ) :
    lowerPartialMoment k (-τ) (reflectLaw Q : Measure ℝ) =
      upperPartialMoment k τ (Q : Measure ℝ) := by
  cases k with
  | zero =>
    simpa using reflectLaw_real_Iic Q τ
  | succ k =>
    simp only [lowerPartialMoment_succ, upperPartialMoment_succ]
    change ∫ x, (max (-τ - x) 0) ^ (k + 1) ∂((Q : Measure ℝ).map Neg.neg) =
      ∫ x, (max (x - τ) 0) ^ (k + 1) ∂(Q : Measure ℝ)
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    congr 1
    ext x
    ring_nf

private lemma reflectLaw_reflectLaw (Q : ProbabilityMeasure ℝ) :
    reflectLaw (reflectLaw Q) = Q := by
  ext s hs
  change (((Q : Measure ℝ).map Neg.neg).map Neg.neg) s = (Q : Measure ℝ) s
  rw [Measure.map_map measurable_neg measurable_neg]
  simp

/-- **Chebyshev–Cantelli lower-tail bound**: for any real probability measure `Q` with finite
second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`Q.real (Set.Iic τ) ≤ if μ₁ ≤ τ then 1 else σ ^ 2 / (σ ^ 2 + (μ₁ - τ) ^ 2)`. -/
theorem measureReal_Iic_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    (Q : Measure ℝ).real (Set.Iic τ) ≤
      if μ₁ ≤ τ then 1 else σ ^ 2 / (σ ^ 2 + (μ₁ - τ) ^ 2) := by
  by_cases hτ : μ₁ ≤ τ
  · simp only [hτ, ↓reduceIte]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · simp only [hτ, ↓reduceIte]
    have ht : 0 < μ₁ - τ := sub_pos.mpr (not_le.mp hτ)
    have hvar : variance id (Q : Measure ℝ) = σ ^ 2 := by
      rw [variance_eq_sub hQ]
      simp only [Pi.pow_apply, id_eq, hm1, hm2]
      ring
    have hcant := measureReal_le_integral_sub_le_variance_div hQ ht
    have hset : {ω : ℝ | id ω ≤ (Q : Measure ℝ)[id] - (μ₁ - τ)} = Set.Iic τ := by
      ext x
      simp only [Set.mem_ofPred_eq, id_eq, hm1, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rwa [hset, hvar] at hcant

/-- **Chebyshev–Cantelli upper-tail bound**: for any real probability measure `Q` with finite
second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`Q.real (Set.Ici τ) ≤ if τ ≤ μ₁ then 1 else σ ^ 2 / (σ ^ 2 + (τ - μ₁) ^ 2)`. -/
theorem measureReal_Ici_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    (Q : Measure ℝ).real (Set.Ici τ) ≤
      if τ ≤ μ₁ then 1 else σ ^ 2 / (σ ^ 2 + (τ - μ₁) ^ 2) := by
  have h := measureReal_Iic_le_of_secondMoment (memLp_id_reflectLaw hQ)
    (by rw [integral_id_reflectLaw Q, hm1])
    (by rw [integral_sq_reflectLaw, hm2]; ring) (-τ)
  rw [reflectLaw_real_Iic] at h
  have hiff : (-μ₁ ≤ -τ) ↔ (τ ≤ μ₁) := neg_le_neg_iff
  have hsq : (-μ₁ - -τ) ^ 2 = (τ - μ₁) ^ 2 := by ring
  simpa only [hiff, hsq] using h

/-- **Sharp first-order lower partial moment bound**: for any real probability measure `Q` with
finite second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`lowerPartialMoment 1 τ Q ≤ ((τ - μ₁) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2`. -/
theorem lowerPartialMoment_one_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    lowerPartialMoment 1 τ (Q : Measure ℝ) ≤
      ((τ - μ₁) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2 := by
  have hsub : MemLp (fun x ↦ x - τ) 2 (Q : Measure ℝ) := hQ.sub (memLp_const τ)
  have habs : MemLp (fun x ↦ |x - τ|) 2 (Q : Measure ℝ) := hsub.abs
  have hvar_nn : 0 ≤ variance (fun x ↦ |x - τ|) (Q : Measure ℝ) := variance_nonneg _ _
  have hvar_eq := variance_eq_sub habs
  simp only [Pi.pow_apply] at hvar_eq
  have hsq_eq : ∫ x, |x - τ| ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + (μ₁ - τ) ^ 2 := by
    have h1 : (fun x ↦ |x - τ| ^ 2) = fun x ↦ (id x - τ) ^ 2 := by
      ext x
      rw [sq_abs]
      rfl
    rw [h1, integral_sub_const_sq hQ τ, variance_eq_sub hQ]
    simp only [Pi.pow_apply, id_eq, hm1, hm2]
    ring
  have habs_le : ∫ x, |x - τ| ∂(Q : Measure ℝ) ≤ Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hlpm_eq : lowerPartialMoment 1 τ (Q : Measure ℝ) =
      ((τ - μ₁) + ∫ x, |x - τ| ∂(Q : Measure ℝ)) / 2 := by
    change ∫ x, (max (τ - x) 0) ^ (0 + 1) ∂(Q : Measure ℝ) = _
    simp only [zero_add, pow_one]
    have hpt : (fun x ↦ max (τ - x) 0) = fun x ↦ ((τ - x) + |x - τ|) / 2 := by
      ext x
      rcases le_total x τ with hx | hx
      · rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
        ring
    have hid : Integrable (fun x : ℝ ↦ x) (Q : Measure ℝ) := hQ.integrable one_le_two
    have hint_sub : Integrable (fun x ↦ τ - x) (Q : Measure ℝ) :=
      (integrable_const τ).sub hid
    have hint_abs : Integrable (fun x ↦ |x - τ|) (Q : Measure ℝ) :=
      habs.integrable one_le_two
    have hsub_val : ∫ x, (τ - x) ∂(Q : Measure ℝ) = τ - μ₁ := by
      rw [integral_sub (integrable_const τ) hid, integral_const,
        probReal_univ, smul_eq_mul, one_mul, hm1]
    rw [hpt, integral_div, integral_add hint_sub hint_abs, hsub_val]
  linarith

/-- **Sharp first-order upper partial moment bound**: for any real probability measure `Q` with
finite second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`upperPartialMoment 1 τ Q ≤ ((μ₁ - τ) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2`. -/
theorem upperPartialMoment_one_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    upperPartialMoment 1 τ (Q : Measure ℝ) ≤
      ((μ₁ - τ) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2 := by
  have h := lowerPartialMoment_one_le_of_secondMoment (memLp_id_reflectLaw hQ)
    (by rw [integral_id_reflectLaw Q, hm1])
    (by rw [integral_sq_reflectLaw, hm2]; ring) (-τ)
  rw [lowerPartialMoment_reflectLaw] at h
  have h1 : (-τ - -μ₁) = μ₁ - τ := by ring
  have h2 : (-μ₁ - -τ) ^ 2 = (μ₁ - τ) ^ 2 := by ring
  simpa only [h1, h2] using h

/-- **Sharp second-order lower partial moment bound**: for any real probability measure `Q` with
finite second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`lowerPartialMoment 2 τ Q ≤ (max (τ - μ₁) 0) ^ 2 + σ ^ 2`. -/
theorem lowerPartialMoment_two_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    lowerPartialMoment 2 τ (Q : Measure ℝ) ≤ (max (τ - μ₁) 0) ^ 2 + σ ^ 2 := by
  have hvar : variance id (Q : Measure ℝ) = σ ^ 2 := by
    rw [variance_eq_sub hQ]
    simp only [Pi.pow_apply, id_eq, hm1, hm2]
    ring
  by_cases hτ : μ₁ ≤ τ
  · rw [max_eq_left (sub_nonneg.mpr hτ)]
    have hsum := lowerPartialMoment_two_add_upperPartialMoment_two hQ τ
    have hup : 0 ≤ upperPartialMoment 2 τ (Q : Measure ℝ) := upperPartialMoment_nonneg 2 τ _
    rw [hvar, hm1] at hsum
    linarith
  · have hlt : τ < μ₁ := not_le.mp hτ
    rw [max_eq_right (sub_nonpos.mpr hlt.le)]
    have hzero : (0 : ℝ) ^ 2 + σ ^ 2 = σ ^ 2 := by ring
    rw [hzero]
    change ∫ x, (max (τ - x) 0) ^ (1 + 1) ∂(Q : Measure ℝ) ≤ σ ^ 2
    simp only [Nat.reduceAdd]
    have hint1 : Integrable (fun x ↦ (max (τ - x) 0) ^ 2) (Q : Measure ℝ) := by
      simpa using integrable_max_sub_pow 1 (by simpa using hQ) τ
    have hint2 : Integrable (fun x ↦ (id x - μ₁) ^ 2) (Q : Measure ℝ) :=
      integrable_sub_const_sq hQ μ₁
    have hmono : ∫ x, (max (τ - x) 0) ^ 2 ∂(Q : Measure ℝ) ≤
        ∫ x, (id x - μ₁) ^ 2 ∂(Q : Measure ℝ) := by
      refine integral_mono hint1 hint2 fun x ↦ ?_
      have habs : max (τ - x) 0 ≤ |id x - μ₁| := by
        rw [max_le_iff]
        have hle : τ - x ≤ μ₁ - x := by linarith
        have hle2 : μ₁ - x ≤ |x - μ₁| := by
          rw [← abs_neg (x - μ₁), neg_sub]
          exact le_abs_self _
        exact ⟨hle.trans hle2, abs_nonneg _⟩
      have hsq := pow_le_pow_left₀ (le_max_right _ _) habs 2
      rwa [sq_abs] at hsq
    rw [integral_sub_const_sq hQ μ₁, hvar] at hmono
    simp only [id_eq, hm1, sub_self] at hmono
    linarith [sq_nonneg (0 : ℝ)]

/-- **Sharp second-order upper partial moment bound**: for any real probability measure `Q` with
finite second moment, mean `μ₁`, and second raw moment `σ ^ 2 + μ₁ ^ 2`, and any threshold `τ : ℝ`,
`upperPartialMoment 2 τ Q ≤ (max (μ₁ - τ) 0) ^ 2 + σ ^ 2`. -/
theorem upperPartialMoment_two_le_of_secondMoment {Q : ProbabilityMeasure ℝ}
    (hQ : MemLp id 2 (Q : Measure ℝ)) {μ₁ σ : ℝ}
    (hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁)
    (hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) (τ : ℝ) :
    upperPartialMoment 2 τ (Q : Measure ℝ) ≤ (max (μ₁ - τ) 0) ^ 2 + σ ^ 2 := by
  have h := lowerPartialMoment_two_le_of_secondMoment (memLp_id_reflectLaw hQ)
    (by rw [integral_id_reflectLaw Q, hm1])
    (by rw [integral_sq_reflectLaw, hm2]; ring) (-τ)
  rw [lowerPartialMoment_reflectLaw] at h
  have h1 : (-τ - -μ₁) = μ₁ - τ := by ring
  simpa only [h1] using h

private lemma dirac_mem_secondMoment {μ₁ σ : ℝ} (hσ : σ = 0) :
    let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac μ₁, Measure.dirac.isProbabilityMeasure⟩
    MemLp id 2 (Q : Measure ℝ) ∧
    (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
    (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) := by
  subst hσ
  refine ⟨(memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_dirac (by simp)),
    ?_, ?_⟩
  · simp
  · simp

private lemma twoPointMomentLaw_mem_secondMoment {μ₁ σ t : ℝ} (ht : t ≠ 0) :
    MemLp id 2 (twoPointMomentLaw μ₁ σ t : Measure ℝ) ∧
    (∫ x, x ∂(twoPointMomentLaw μ₁ σ t : Measure ℝ) = μ₁) ∧
    (∫ x, x ^ 2 ∂(twoPointMomentLaw μ₁ σ t : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) :=
  ⟨memLp_id_twoPointMomentLaw μ₁ σ t, integral_id_twoPointMomentLaw ht,
    integral_sq_twoPointMomentLaw ht⟩

private lemma secondMoment_sSup_le (F : ProbabilityMeasure ℝ → ℝ) (μ₁ σ M : ℝ)
    (hF : ∀ Q : ProbabilityMeasure ℝ, MemLp id 2 (Q : Measure ℝ) →
      (∫ x, x ∂(Q : Measure ℝ) = μ₁) →
      (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) → F Q ≤ M) :
    BddAbove { F Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } ∧
    sSup { F Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } ≤ M := by
  have hS_ub : ∀ y ∈ { F Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } }, y ≤ M := by
    rintro y ⟨Q, ⟨hQ2, hm1, hm2⟩, rfl⟩
    exact hF Q hQ2 hm1 hm2
  have hS_ne : ({ F Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } }).Nonempty :=
    ⟨_, ⟨twoPointMomentLaw μ₁ σ 1, twoPointMomentLaw_mem_secondMoment one_ne_zero, rfl⟩⟩
  exact ⟨⟨M, hS_ub⟩, csSup_le hS_ne hS_ub⟩

/-- **Exact supremum for the Chebyshev–Cantelli lower-tail problem**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `Q.real (Set.Iic τ)` over all real probability measures `Q ∈ L^2(Q)` with mean `μ₁`
and second moment `σ ^ 2 + μ₁ ^ 2` equals `if μ₁ ≤ τ then 1 else σ ^ 2 / (σ ^ 2 + (μ₁ - τ) ^ 2)`.
-/
theorem sSup_measureReal_Iic_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { (Q : Measure ℝ).real (Set.Iic τ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      if μ₁ ≤ τ then 1 else σ ^ 2 / (σ ^ 2 + (μ₁ - τ) ^ 2) := by
  set M : ℝ := if μ₁ ≤ τ then 1 else σ ^ 2 / (σ ^ 2 + (μ₁ - τ) ^ 2)
  obtain ⟨hS_bdd, hS_le⟩ := secondMoment_sSup_le
    (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ).real (Set.Iic τ)) μ₁ σ M
    (fun Q hQ2 hm1 hm2 ↦ measureReal_Iic_le_of_secondMoment hQ2 hm1 hm2 τ)
  refine le_antisymm hS_le ?_
  by_cases hτ : μ₁ ≤ τ
  · simp only [M, hτ, ↓reduceIte]
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · obtain ⟨hQ2, hm1, hm2⟩ := dirac_mem_secondMoment (μ₁ := μ₁) rfl
      refine le_csSup hS_bdd
        ⟨⟨Measure.dirac μ₁, Measure.dirac.isProbabilityMeasure⟩, ⟨hQ2, hm1, hm2⟩, ?_⟩
      simp [hτ]
    · by_contra! hlt
      have hpos1 : σ ^ 2 / (σ ^ 2 + 1 ^ 2) ≤ sSup { (Q : Measure ℝ).real (Set.Iic τ) | Q ∈
          { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
            (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
            (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } :=
        le_trans (twoPointMomentLaw_real_Iic_ge μ₁ σ 1 τ (by linarith))
          (le_csSup hS_bdd ⟨twoPointMomentLaw μ₁ σ 1,
            twoPointMomentLaw_mem_secondMoment one_ne_zero, rfl⟩)
      set S := sSup { (Q : Measure ℝ).real (Set.Iic τ) | Q ∈
        { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
          (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
          (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } }
      have hs_pos : 0 < S := lt_of_lt_of_le (by positivity) hpos1
      set t : ℝ := σ * Real.sqrt ((1 - S) / (2 * S))
      have ht_pos : 0 < t :=
        mul_pos hσ_pos (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hlt) (by positivity)))
      have ht_sq : t ^ 2 = σ ^ 2 * ((1 - S) / (2 * S)) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_pos.mpr hlt).le (by positivity))]
      have hle : σ ^ 2 / (σ ^ 2 + t ^ 2) ≤ S :=
        le_trans (twoPointMomentLaw_real_Iic_ge μ₁ σ t τ (by linarith))
          (le_csSup hS_bdd ⟨twoPointMomentLaw μ₁ σ t,
            twoPointMomentLaw_mem_secondMoment ht_pos.ne', rfl⟩)
      have hgt : S < σ ^ 2 / (σ ^ 2 + t ^ 2) := by
        rw [ht_sq, lt_div_iff₀ (by positivity)]
        have hcalc : S * (σ ^ 2 + σ ^ 2 * ((1 - S) / (2 * S))) =
            σ ^ 2 * ((1 + S) / 2) := by
          field_simp [hs_pos.ne']
          ring
        rw [hcalc]
        nlinarith [sq_pos_of_pos hσ_pos]
      linarith
  · simp only [M, hτ, ↓reduceIte]
    have ht_pos : 0 < μ₁ - τ := sub_pos.mpr (not_le.mp hτ)
    refine le_trans (twoPointMomentLaw_real_Iic_ge μ₁ σ (μ₁ - τ) τ (by linarith)) ?_
    exact le_csSup hS_bdd ⟨twoPointMomentLaw μ₁ σ (μ₁ - τ),
      twoPointMomentLaw_mem_secondMoment ht_pos.ne', rfl⟩

private lemma reflectLaw_secondMoment_iff {Q : ProbabilityMeasure ℝ} {μ₁ σ : ℝ} :
    (MemLp id 2 (reflectLaw Q : Measure ℝ) ∧
      (∫ x, x ∂(reflectLaw Q : Measure ℝ) = -μ₁) ∧
      (∫ x, x ^ 2 ∂(reflectLaw Q : Measure ℝ) = σ ^ 2 + (-μ₁) ^ 2)) ↔
    (MemLp id 2 (Q : Measure ℝ) ∧
      (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
      (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2)) := by
  constructor
  · rintro ⟨hQ2, hm1, hm2⟩
    have hQ2' := memLp_id_reflectLaw hQ2
    rw [reflectLaw_reflectLaw] at hQ2'
    refine ⟨hQ2', ?_, ?_⟩
    · have hid := integral_id_reflectLaw (reflectLaw Q)
      rw [reflectLaw_reflectLaw, hm1, neg_neg] at hid
      exact hid
    · have hsq := integral_sq_reflectLaw (reflectLaw Q)
      rw [reflectLaw_reflectLaw, hm2] at hsq
      linarith
  · rintro ⟨hQ2, hm1, hm2⟩
    refine ⟨memLp_id_reflectLaw hQ2, ?_, ?_⟩
    · rw [integral_id_reflectLaw Q, hm1]
    · rw [integral_sq_reflectLaw, hm2]
      ring

private lemma reflectLaw_sSup_eq (F G : ProbabilityMeasure ℝ → ℝ)
    (hFG : ∀ Q : ProbabilityMeasure ℝ, G (reflectLaw Q) = F Q) (μ₁ σ : ℝ) :
    sSup { F Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
    sSup { G Q | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = -μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + (-μ₁) ^ 2) } } := by
  congr 1
  ext y
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨reflectLaw Q, reflectLaw_secondMoment_iff.mpr hQ, hFG Q⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨reflectLaw Q, ?_, ?_⟩
    · have hQ' := reflectLaw_secondMoment_iff.mpr hQ
      rw [neg_neg] at hQ'
      exact hQ'
    · rw [← hFG (reflectLaw Q), reflectLaw_reflectLaw]

/-- **Exact supremum for the Chebyshev–Cantelli upper-tail problem**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `Q.real (Set.Ici τ)` over all real probability measures `Q ∈ L^2(Q)` with mean `μ₁`
and second moment `σ ^ 2 + μ₁ ^ 2` equals `if τ ≤ μ₁ then 1 else σ ^ 2 / (σ ^ 2 + (τ - μ₁) ^ 2)`.
-/
theorem sSup_measureReal_Ici_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { (Q : Measure ℝ).real (Set.Ici τ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      if τ ≤ μ₁ then 1 else σ ^ 2 / (σ ^ 2 + (τ - μ₁) ^ 2) := by
  rw [reflectLaw_sSup_eq (fun Q ↦ (Q : Measure ℝ).real (Set.Ici τ))
    (fun Q ↦ (Q : Measure ℝ).real (Set.Iic (-τ))) (fun Q ↦ reflectLaw_real_Iic Q τ) μ₁ σ,
    sSup_measureReal_Iic_eq hσ (-μ₁) (-τ)]
  have hiff : (-μ₁ ≤ -τ) ↔ (τ ≤ μ₁) := neg_le_neg_iff
  have hsq : (-μ₁ - -τ) ^ 2 = (τ - μ₁) ^ 2 := by ring
  simp only [hiff, hsq]

/-- **Exact supremum for the first-order lower partial moment**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `lowerPartialMoment 1 τ Q` over all real probability measures `Q ∈ L^2(Q)` with mean
`μ₁` and second moment `σ ^ 2 + μ₁ ^ 2` equals
`((τ - μ₁) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2`. -/
theorem sSup_lowerPartialMoment_one_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { lowerPartialMoment 1 τ (Q : Measure ℝ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      ((τ - μ₁) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2 := by
  set M : ℝ := ((τ - μ₁) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2
  obtain ⟨hS_bdd, hS_le⟩ := secondMoment_sSup_le
    (fun Q : ProbabilityMeasure ℝ ↦ lowerPartialMoment 1 τ (Q : Measure ℝ)) μ₁ σ M
    (fun Q hQ2 hm1 hm2 ↦ lowerPartialMoment_one_le_of_secondMoment hQ2 hm1 hm2 τ)
  refine le_antisymm hS_le ?_
  set d : ℝ := Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = σ ^ 2 + (μ₁ - τ) ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |τ - μ₁| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ])
  obtain ⟨h1, h2⟩ := abs_le.mp habs_le
  set p_val : ℝ := (d + (τ - μ₁)) / (2 * d)
  have hp0 : 0 ≤ p_val := div_nonneg (by linarith) (by positivity)
  have hp1 : p_val ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let p : unitInterval := ⟨p_val, hp0, hp1⟩
  let Q : ProbabilityMeasure ℝ := ⟨bernoulliMeasure (τ - d) (τ + d) p, inferInstance⟩
  have hQ2 : MemLp id 2 (Q : Measure ℝ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_bernoulliMeasure _ _ _ _)
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · have hσ0 : σ = 0 := by
      have hsum0 : σ ^ 2 + (μ₁ - τ) ^ 2 = 0 := by rw [← hd_sq, hd0]; norm_num
      nlinarith [sq_nonneg (μ₁ - τ)]
    have hμτ : μ₁ = τ := by
      have hsum0 : σ ^ 2 + (μ₁ - τ) ^ 2 = 0 := by rw [← hd_sq, hd0]; norm_num
      nlinarith [sq_nonneg σ]
    have hQ_eq : (Q : Measure ℝ) = Measure.dirac τ := by
      change bernoulliMeasure (τ - d) (τ + d) p = Measure.dirac τ
      simp [hd0, bernoulliMeasure_self_eq_dirac]
    refine le_csSup hS_bdd ⟨Q, ⟨hQ2, ?_, ?_⟩, ?_⟩
    · rw [hQ_eq, integral_dirac, hμτ]
    · rw [hQ_eq, integral_dirac, hμτ, hσ0]
      ring
    · change ∫ x, (max (τ - x) 0) ^ (0 + 1) ∂(Q : Measure ℝ) = M
      rw [hQ_eq, integral_dirac]
      simp [M, hμτ, hσ0]
  · have hm1 : ∫ x, x ∂(Q : Measure ℝ) = μ₁ := by
      change ∫ x, x ∂bernoulliMeasure (τ - d) (τ + d) p = μ₁
      rw [integral_bernoulliMeasure]
      have hpcoe : (p : ℝ) = p_val := rfl
      rw [hpcoe, smul_eq_mul, smul_eq_mul]
      dsimp [p_val]
      field_simp [hd_ne]
      ring
    have hm2 : ∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2 := by
      change ∫ x, x ^ 2 ∂bernoulliMeasure (τ - d) (τ + d) p = σ ^ 2 + μ₁ ^ 2
      rw [integral_bernoulliMeasure]
      have hpcoe : (p : ℝ) = p_val := rfl
      rw [hpcoe, smul_eq_mul, smul_eq_mul]
      dsimp [p_val]
      have hcalc : (d + (τ - μ₁)) / (2 * d) * (τ - d) ^ 2 +
          (1 - (d + (τ - μ₁)) / (2 * d)) * (τ + d) ^ 2 =
          d ^ 2 - (μ₁ - τ) ^ 2 + μ₁ ^ 2 := by
        field_simp [hd_ne]
        ring
      rw [hcalc, hd_sq]
      ring
    have hlpm : lowerPartialMoment 1 τ (Q : Measure ℝ) = M := by
      change ∫ x, (max (τ - x) 0) ^ (0 + 1) ∂bernoulliMeasure (τ - d) (τ + d) p = M
      simp only [zero_add, pow_one]
      rw [integral_bernoulliMeasure]
      have hmax1 : max (τ - (τ - d)) 0 = d :=
        (max_eq_left (sub_nonneg.mpr (sub_le_self τ hd_nn))).trans (sub_sub_cancel τ d)
      have hmax2 : max (τ - (τ + d)) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_add_of_nonneg_right hd_nn))
      have hpcoe : (p : ℝ) = p_val := rfl
      rw [hpcoe, hmax1, hmax2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      have hM : M = ((τ - μ₁) + d) / 2 := rfl
      rw [hM]
      dsimp [p_val]
      field_simp [hd_ne]
      ring
    exact le_csSup hS_bdd ⟨Q, ⟨hQ2, hm1, hm2⟩, hlpm⟩

/-- **Exact supremum for the first-order upper partial moment**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `upperPartialMoment 1 τ Q` over all real probability measures `Q ∈ L^2(Q)` with mean
`μ₁` and second moment `σ ^ 2 + μ₁ ^ 2` equals
`((μ₁ - τ) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2`. -/
theorem sSup_upperPartialMoment_one_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { upperPartialMoment 1 τ (Q : Measure ℝ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      ((μ₁ - τ) + Real.sqrt (σ ^ 2 + (μ₁ - τ) ^ 2)) / 2 := by
  rw [reflectLaw_sSup_eq (fun Q ↦ upperPartialMoment 1 τ (Q : Measure ℝ))
    (fun Q ↦ lowerPartialMoment 1 (-τ) (Q : Measure ℝ))
    (fun Q ↦ lowerPartialMoment_reflectLaw 1 τ Q) μ₁ σ,
    sSup_lowerPartialMoment_one_eq hσ (-μ₁) (-τ)]
  have h1 : (-τ - -μ₁) = μ₁ - τ := by ring
  have h2 : (-μ₁ - -τ) ^ 2 = (μ₁ - τ) ^ 2 := by ring
  simp only [h1, h2]

private lemma lowerPartialMoment_two_twoPoint {μ₁ σ t τ : ℝ} (ht : 0 < t) :
    lowerPartialMoment 2 τ (twoPointMomentLaw μ₁ σ t : Measure ℝ) =
      (σ ^ 2 / (σ ^ 2 + t ^ 2)) * (max (τ - (μ₁ - t)) 0) ^ 2 +
        (t ^ 2 / (σ ^ 2 + t ^ 2)) * (max (τ - (μ₁ + σ ^ 2 / t)) 0) ^ 2 := by
  have hden : σ ^ 2 + t ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos ht)).ne'
  change ∫ x, (max (τ - x) 0) ^ (1 + 1) ∂bernoulliMeasure (μ₁ - t) (μ₁ + σ ^ 2 / t)
    (twoPointUnitWeight σ t) = _
  simp only [Nat.reduceAdd]
  rw [integral_bernoulliMeasure, ← one_sub_coe_twoPointUnitWeight hden]
  simp only [coe_twoPointUnitWeight, smul_eq_mul]

/-- **Exact supremum for the second-order lower partial moment**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `lowerPartialMoment 2 τ Q` over all real probability measures `Q ∈ L^2(Q)` with mean
`μ₁` and second moment `σ ^ 2 + μ₁ ^ 2` equals `(max (τ - μ₁) 0) ^ 2 + σ ^ 2`. -/
theorem sSup_lowerPartialMoment_two_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { lowerPartialMoment 2 τ (Q : Measure ℝ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      (max (τ - μ₁) 0) ^ 2 + σ ^ 2 := by
  set M : ℝ := (max (τ - μ₁) 0) ^ 2 + σ ^ 2
  obtain ⟨hS_bdd, hS_le⟩ := secondMoment_sSup_le
    (fun Q : ProbabilityMeasure ℝ ↦ lowerPartialMoment 2 τ (Q : Measure ℝ)) μ₁ σ M
    (fun Q hQ2 hm1 hm2 ↦ lowerPartialMoment_two_le_of_secondMoment hQ2 hm1 hm2 τ)
  refine le_antisymm hS_le ?_
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · obtain ⟨hQ2, hm1, hm2⟩ := dirac_mem_secondMoment (μ₁ := μ₁) rfl
    refine le_csSup hS_bdd ⟨⟨Measure.dirac μ₁, Measure.dirac.isProbabilityMeasure⟩,
      ⟨hQ2, hm1, hm2⟩, ?_⟩
    change ∫ x, (max (τ - x) 0) ^ (1 + 1) ∂Measure.dirac μ₁ = (max (τ - μ₁) 0) ^ 2 + 0 ^ 2
    rw [integral_dirac]
    simp
  · rcases lt_or_ge μ₁ τ with hlt | hge
    · have hτμ : 0 < τ - μ₁ := sub_pos.mpr hlt
      set t : ℝ := σ ^ 2 / (τ - μ₁)
      have ht_pos : 0 < t := div_pos (sq_pos_of_pos hσ_pos) hτμ
      have hlpm : lowerPartialMoment 2 τ (twoPointMomentLaw μ₁ σ t : Measure ℝ) = M := by
        rw [lowerPartialMoment_two_twoPoint ht_pos]
        have h1 : 0 ≤ τ - (μ₁ - t) := by linarith
        have h2 : τ - (μ₁ + σ ^ 2 / t) = 0 := by
          dsimp [t]
          field_simp [hσ_pos.ne', hτμ.ne']
          ring
        rw [max_eq_left h1, h2, max_self]
        have hmax : max (τ - μ₁) 0 = τ - μ₁ := max_eq_left hτμ.le
        simp only [M, hmax]
        dsimp [t]
        field_simp [hσ_pos.ne', hτμ.ne']
        ring
      exact le_csSup hS_bdd
        ⟨twoPointMomentLaw μ₁ σ t, twoPointMomentLaw_mem_secondMoment ht_pos.ne', hlpm⟩
    · have hmax0 : max (τ - μ₁) 0 = 0 := max_eq_right (sub_nonpos.mpr hge)
      have hM_eq : M = σ ^ 2 := by simp [M, hmax0]
      rw [hM_eq]
      by_contra! hlt
      set S := sSup { lowerPartialMoment 2 τ (Q : Measure ℝ) | Q ∈
        { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
          (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
          (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } }
      set δ : ℝ := σ ^ 2 - S
      have hδ : 0 < δ := sub_pos.mpr hlt
      set a : ℝ := μ₁ - τ
      have ha : 0 ≤ a := sub_nonneg.mpr hge
      set ε : ℝ := min (1 / 2)
        (min (σ ^ 2 / (2 * (a + 1))) (δ * σ ^ 2 / (2 * (2 * σ ^ 2 * a + σ ^ 2 + 1))))
      have hε_pos : 0 < ε := by positivity
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_a : ε ≤ σ ^ 2 / (2 * (a + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hε_δ : ε ≤ δ * σ ^ 2 / (2 * (2 * σ ^ 2 * a + σ ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
      have hεa_le : ε * a ≤ σ ^ 2 / 2 := by
        have h1 : ε * (a + 1) ≤ σ ^ 2 / 2 := by
          rw [le_div_iff₀ (by positivity)] at hε_a
          linarith
        nlinarith
      have hnum_nn : 0 ≤ σ ^ 2 - ε * a := by linarith [sq_pos_of_pos hσ_pos]
      set t : ℝ := σ ^ 2 / ε
      have ht_pos : 0 < t := div_pos (sq_pos_of_pos hσ_pos) hε_pos
      have hlpm : lowerPartialMoment 2 τ (twoPointMomentLaw μ₁ σ t : Measure ℝ) =
          (σ ^ 2 - ε * a) ^ 2 / (σ ^ 2 + ε ^ 2) := by
        rw [lowerPartialMoment_two_twoPoint ht_pos]
        have h2 : τ - (μ₁ + σ ^ 2 / t) ≤ 0 := by
          have hst : σ ^ 2 / t = ε := by
            dsimp [t]
            field_simp [hσ_pos.ne', hε_pos.ne']
          linarith
        have h1 : τ - (μ₁ - t) = (σ ^ 2 - ε * a) / ε := by
          dsimp [t, a]
          field_simp [hε_pos.ne']
          ring
        rw [max_eq_right h2, zero_pow (by decide), mul_zero, add_zero, h1,
          max_eq_left (div_nonneg hnum_nn hε_pos.le)]
        dsimp [t]
        field_simp [hσ_pos.ne', hε_pos.ne']
        ring
      have hle : lowerPartialMoment 2 τ (twoPointMomentLaw μ₁ σ t : Measure ℝ) ≤ S :=
        le_csSup hS_bdd
          ⟨twoPointMomentLaw μ₁ σ t, twoPointMomentLaw_mem_secondMoment ht_pos.ne', rfl⟩
      have hgt : S < (σ ^ 2 - ε * a) ^ 2 / (σ ^ 2 + ε ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hε_strict : (2 * σ ^ 2 * a + σ ^ 2) * ε < δ * σ ^ 2 := by
          have hden_pos : 0 < 2 * (2 * σ ^ 2 * a + σ ^ 2 + 1) := by positivity
          rw [le_div_iff₀ hden_pos] at hε_δ
          have h1 : (2 * σ ^ 2 * a + σ ^ 2 + 1) * ε ≤ δ * σ ^ 2 / 2 := by linarith
          nlinarith [sq_pos_of_pos hσ_pos]
        have h_diff : (σ ^ 2 - ε * a) ^ 2 - S * (σ ^ 2 + ε ^ 2) =
            δ * σ ^ 2 - 2 * σ ^ 2 * a * ε - σ ^ 2 * ε ^ 2 + (δ + a ^ 2) * ε ^ 2 := by
          dsimp [δ]
          ring
        have h_term1 : σ ^ 2 * ε ^ 2 ≤ σ ^ 2 * ε :=
          mul_le_mul_of_nonneg_left hε_sq_le (sq_nonneg σ)
        have h_term2 : 0 ≤ (δ + a ^ 2) * ε ^ 2 := by positivity
        linarith
      linarith

/-- **Exact supremum for the second-order upper partial moment**: for `0 ≤ σ` and `μ₁, τ : ℝ`,
the supremum of `upperPartialMoment 2 τ Q` over all real probability measures `Q ∈ L^2(Q)` with mean
`μ₁` and second moment `σ ^ 2 + μ₁ ^ 2` equals `(max (μ₁ - τ) 0) ^ 2 + σ ^ 2`. -/
theorem sSup_upperPartialMoment_two_eq {σ : ℝ} (hσ : 0 ≤ σ) (μ₁ τ : ℝ) :
    sSup { upperPartialMoment 2 τ (Q : Measure ℝ) | Q ∈
      { Q : ProbabilityMeasure ℝ | MemLp id 2 (Q : Measure ℝ) ∧
        (∫ x, x ∂(Q : Measure ℝ) = μ₁) ∧
        (∫ x, x ^ 2 ∂(Q : Measure ℝ) = σ ^ 2 + μ₁ ^ 2) } } =
      (max (μ₁ - τ) 0) ^ 2 + σ ^ 2 := by
  rw [reflectLaw_sSup_eq (fun Q ↦ upperPartialMoment 2 τ (Q : Measure ℝ))
    (fun Q ↦ lowerPartialMoment 2 (-τ) (Q : Measure ℝ))
    (fun Q ↦ lowerPartialMoment_reflectLaw 2 τ Q) μ₁ σ,
    sSup_lowerPartialMoment_two_eq hσ (-μ₁) (-τ)]
  have h1 : (-τ - -μ₁) = μ₁ - τ := by ring
  simp only [h1]

end SecondMomentBounds

/-! ### General linear semi-infinite problem-of-moments duality -/

section SemiInfiniteDuality

/-- The set of finite measures on `Ω` for which both `g : Ω → ℝ` and every moment component
`x ↦ f x i` (`i : Fin m`) are integrable. -/
def MomentAdmissible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) : Set (Measure Ω) :=
  { π : Measure Ω | IsFiniteMeasure π ∧ Integrable g π ∧ ∀ i, Integrable (fun x ↦ f x i) π }

/-- Definitional unfolding of `ProbabilityTheory.MomentAdmissible`. -/
theorem MomentAdmissible_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    MomentAdmissible g f =
      { π : Measure Ω | IsFiniteMeasure π ∧ Integrable g π ∧ ∀ i, Integrable (fun x ↦ f x i) π } :=
  rfl

/-- Membership characterization for `ProbabilityTheory.MomentAdmissible`. -/
@[simp, grind =]
theorem mem_MomentAdmissible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} {π : Measure Ω} :
    π ∈ MomentAdmissible g f ↔
      IsFiniteMeasure π ∧ Integrable g π ∧ ∀ i, Integrable (fun x ↦ f x i) π :=
  Iff.rfl

/-- The zero measure belongs to `ProbabilityTheory.MomentAdmissible g f`. -/
theorem zero_mem_MomentAdmissible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    (0 : Measure Ω) ∈ MomentAdmissible g f :=
  ⟨inferInstance, integrable_zero_measure, fun _ ↦ integrable_zero_measure⟩

/-- The moment cone generated by `f : Ω → Fin m → ℝ` over `MomentAdmissible g f` measures on `Ω`.
-/
def momentCone {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) : Set (Fin m → ℝ) :=
  { y | ∃ π : Measure Ω, ∃ _ : IsFiniteMeasure π,
    Integrable g π ∧ (∀ i, Integrable (fun x ↦ f x i) π) ∧ ∀ i, ∫ x, f x i ∂π = y i }

/-- Definitional unfolding of `ProbabilityTheory.momentCone`. -/
theorem momentCone_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    momentCone g f =
      { y | ∃ π : Measure Ω, ∃ _ : IsFiniteMeasure π,
        Integrable g π ∧ (∀ i, Integrable (fun x ↦ f x i) π) ∧ ∀ i, ∫ x, f x i ∂π = y i } :=
  rfl

/-- Membership characterization for `ProbabilityTheory.momentCone`. -/
@[simp, grind =]
theorem mem_momentCone {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} {y : Fin m → ℝ} :
    y ∈ momentCone g f ↔
      ∃ π : Measure Ω, ∃ _ : IsFiniteMeasure π,
        Integrable g π ∧ (∀ i, Integrable (fun x ↦ f x i) π) ∧ ∀ i, ∫ x, f x i ∂π = y i :=
  Iff.rfl

/-- The zero moment vector belongs to `ProbabilityTheory.momentCone g f`. -/
theorem zero_mem_momentCone {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    (0 : Fin m → ℝ) ∈ momentCone g f :=
  ⟨0, inferInstance, integrable_zero_measure, fun _ ↦ integrable_zero_measure, fun _ ↦ by simp⟩

/-- The moment cone `ProbabilityTheory.momentCone g f` is convex in `Fin m → ℝ`. -/
theorem convex_momentCone {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    Convex ℝ (momentCone g f) := by
  rintro y₁ ⟨π₁, _, hg₁, hf₁, hmom₁⟩ y₂ ⟨π₂, _, hg₂, hf₂, hmom₂⟩ a b ha hb _
  refine ⟨Real.toNNReal a • π₁ + Real.toNNReal b • π₂, inferInstance,
    hg₁.smul_measure_nnreal.add_measure hg₂.smul_measure_nnreal,
    fun i ↦ (hf₁ i).smul_measure_nnreal.add_measure (hf₂ i).smul_measure_nnreal, fun i ↦ ?_⟩
  rw [integral_add_measure (hf₁ i).smul_measure_nnreal (hf₂ i).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, smul_eq_mul, smul_eq_mul, hmom₁ i, hmom₂ i]
  simp [smul_eq_mul]

/-- **Weak duality for the general linear semi-infinite moment problem**: for any measurable space
`Ω`, functions `g : Ω → ℝ` and `f : Ω → Fin m → ℝ`, and target moment vector `q : Fin m → ℝ`, the
primal supremum over admissible finite measures matching `q` is at most the dual infimum over
linear majorants `g x ≤ ∑ i, a i * f x i`. -/
theorem momentProblem_weakDuality {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) (q : Fin m → ℝ) :
    sSup { ((∫ x, g x ∂π : ℝ) : EReal) | (π : Measure Ω) (_ : IsFiniteMeasure π)
      (_ : Integrable g π) (_ : ∀ i, Integrable (fun x ↦ f x i) π)
      (_ : ∀ i, ∫ x, f x i ∂π = q i) } ≤
    sInf { ((∑ i, a i * q i : ℝ) : EReal) | (a : Fin m → ℝ)
      (_ : ∀ x, g x ≤ ∑ i, a i * f x i) } := by
  refine sSup_le ?_
  rintro _ ⟨π, _, hg_int, hf_int, hq_eq, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨a, ha_maj, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have hsum_int : Integrable (fun x ↦ ∑ i, a i * f x i) π :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hf_int i).const_mul (a i)
  have hmono : ∫ x, g x ∂π ≤ ∫ x, ∑ i, a i * f x i ∂π :=
    integral_mono hg_int hsum_int ha_maj
  have hlin : ∫ x, ∑ i, a i * f x i ∂π = ∑ i, a i * q i := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hf_int i).const_mul (a i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hq_eq i]
  exact hmono.trans_eq hlin

private noncomputable def toEucl {m : ℕ} (v : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm v

private lemma toEucl_apply {m : ℕ} (v : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    (toEucl v).ofLp k = v k := rfl

private lemma strongDual_apply_snoc {m : ℕ} (L : StrongDual ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (y : Fin m → ℝ) (z : ℝ) :
    L (toEucl (Fin.snoc y z)) =
      (∑ i : Fin m, y i * L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.castSucc i))) +
        z * L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)) := by
  have hsum := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr (toEucl (Fin.snoc y z))
  conv_lhs => rw [← hsum, map_sum]
  simp_rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, toEucl_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private noncomputable def momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { w | ∃ π : Measure Ω, ∃ _ : IsFiniteMeasure π,
    Integrable g π ∧ (∀ i, Integrable (fun x ↦ f x i) π) ∧
      (∀ i : Fin m, w (Fin.castSucc i) = ∫ x, f x i ∂π) ∧
      w (Fin.last m) ≤ ∫ x, g x ∂π }

private lemma snoc_mem_momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} {π : Measure Ω} [hfin : IsFiniteMeasure π]
    (hg : Integrable g π) (hf : ∀ i, Integrable (fun x ↦ f x i) π)
    {z : ℝ} (hz : z ≤ ∫ x, g x ∂π) :
    toEucl (Fin.snoc (fun i ↦ ∫ x, f x i ∂π) z) ∈ momentHypograph g f := by
  refine ⟨π, hfin, hg, hf, fun i ↦ ?_, ?_⟩
  · simp [toEucl_apply]
  · simpa [toEucl_apply] using hz

private lemma zero_mem_momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ momentHypograph g f := by
  refine ⟨0, inferInstance, integrable_zero_measure, fun _ ↦ integrable_zero_measure,
    fun i ↦ ?_, ?_⟩
  · simp
  · simp

private lemma smul_mem_momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : w ∈ momentHypograph g f) {c : ℝ} (hc : 0 ≤ c) :
    c • w ∈ momentHypograph g f := by
  obtain ⟨π, hfin, hg, hf, hmom, hz⟩ := hw
  refine ⟨Real.toNNReal c • π, inferInstance, hg.smul_measure_nnreal,
    fun i ↦ (hf i).smul_measure_nnreal, fun i ↦ ?_, ?_⟩
  · rw [PiLp.smul_apply, smul_eq_mul, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal c hc, smul_eq_mul, hmom i]
  · rw [PiLp.smul_apply, smul_eq_mul, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal c hc, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hz hc

private lemma convex_momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (g : Ω → ℝ) (f : Ω → Fin m → ℝ) :
    Convex ℝ (momentHypograph g f) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb _
  obtain ⟨π₁, _, hg₁, hf₁, hmom₁, hz₁⟩ := hw₁
  obtain ⟨π₂, _, hg₂, hf₂, hmom₂, hz₂⟩ := hw₂
  refine ⟨Real.toNNReal a • π₁ + Real.toNNReal b • π₂, inferInstance,
    hg₁.smul_measure_nnreal.add_measure hg₂.smul_measure_nnreal,
    fun i ↦ (hf₁ i).smul_measure_nnreal.add_measure (hf₂ i).smul_measure_nnreal,
    fun i ↦ ?_, ?_⟩
  · rw [integral_add_measure (hf₁ i).smul_measure_nnreal (hf₂ i).smul_measure_nnreal,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
      NNReal.smul_def, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, smul_eq_mul,
      smul_eq_mul, hmom₁ i, hmom₂ i]
  · rw [integral_add_measure hg₁.smul_measure_nnreal hg₂.smul_measure_nnreal,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
      NNReal.smul_def, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)

private lemma snoc_not_mem_closure_momentHypograph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} {q : Fin m → ℝ}
    (hq : q ∈ interior (momentCone g f)) {p₀ r : ℝ} (hr : p₀ < r)
    (hp₀ : ∀ (π : Measure Ω) [IsFiniteMeasure π],
      Integrable g π → (∀ i, Integrable (fun x ↦ f x i) π) →
      (∀ i, ∫ x, f x i ∂π = q i) → ∫ x, g x ∂π ≤ p₀) :
    toEucl (Fin.snoc q r) ∉ closure (momentHypograph g f) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  set ρ' : ℝ := ρ / 2
  have hρ' : 0 < ρ' := half_pos hρ
  have hpos_mem : ∀ j : Fin m, q + ρ' • Pi.single j (1 : ℝ) ∈ momentCone g f := by
    intro j
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hρ).mpr fun i ↦ ?_))
    by_cases hij : i = j
    · subst hij
      simp [ρ', abs_of_pos hρ, half_lt_self hρ]
    · simp [hij, hρ]
  have hneg_mem : ∀ j : Fin m, q - ρ' • Pi.single j (1 : ℝ) ∈ momentCone g f := by
    intro j
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hρ).mpr fun i ↦ ?_))
    by_cases hij : i = j
    · subst hij
      simp [ρ', abs_of_pos hρ, half_lt_self hρ]
    · simp [hij, hρ]
  choose piPos hfinPos hgPos hfPos hmomPos using fun j ↦ (mem_momentCone.mp (hpos_mem j))
  choose piNeg hfinNeg hgNeg hfNeg hmomNeg using fun j ↦ (mem_momentCone.mp (hneg_mem j))
  let cPos : (Fin m → ℝ) → Fin m → ℝ := fun y j ↦ max (q j - y j) 0 / ρ'
  let cNeg : (Fin m → ℝ) → Fin m → ℝ := fun y j ↦ max (y j - q j) 0 / ρ'
  let sWeight : (Fin m → ℝ) → ℝ := fun y ↦ ∑ j : Fin m, (cPos y j + cNeg y j)
  let errVal : (Fin m → ℝ) → ℝ := fun y ↦
    ∑ j : Fin m, (cPos y j * ∫ x, g x ∂(piPos j) + cNeg y j * ∫ x, g x ∂(piNeg j))
  have hcPos_nn : ∀ y j, 0 ≤ cPos y j := fun y j ↦ div_nonneg (le_max_right _ _) hρ'.le
  have hcNeg_nn : ∀ y j, 0 ≤ cNeg y j := fun y j ↦ div_nonneg (le_max_right _ _) hρ'.le
  have hsWeight_nn : ∀ y, 0 ≤ sWeight y :=
    fun y ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (hcPos_nn y j) (hcNeg_nn y j)
  have hden_pos : ∀ y, 0 < 1 + sWeight y := fun y ↦ by linarith [hsWeight_nn y]
  have hcPos_cont : ∀ j, Continuous (fun y : Fin m → ℝ ↦ cPos y j) := fun j ↦ by
    dsimp [cPos]
    fun_prop
  have hcNeg_cont : ∀ j, Continuous (fun y : Fin m → ℝ ↦ cNeg y j) := fun j ↦ by
    dsimp [cNeg]
    fun_prop
  have hsWeight_cont : Continuous sWeight := by
    dsimp [sWeight]
    fun_prop
  have herrVal_cont : Continuous errVal := by
    dsimp [errVal]
    fun_prop
  let projY : EuclideanSpace ℝ (Fin (m + 1)) → Fin m → ℝ := fun w i ↦ w (Fin.castSucc i)
  have hprojY_cont : Continuous projY :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) (Fin.castSucc i)
  have hlast_cont : Continuous (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ w (Fin.last m)) :=
    PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let F : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    { w | (w (Fin.last m) + errVal (projY w)) / (1 + sWeight (projY w)) ≤ p₀ }
  have hF_closed : IsClosed F := by
    refine isClosed_le ?_ continuous_const
    exact (hlast_cont.add (herrVal_cont.comp hprojY_cont)).div
      (continuous_const.add (hsWeight_cont.comp hprojY_cont))
      (fun w ↦ (hden_pos (projY w)).ne')
  have hsub : momentHypograph g f ⊆ F := by
    intro w hw
    obtain ⟨π, hfin, hg_int, hf_int, hmom, hz⟩ := hw
    let y : Fin m → ℝ := projY w
    let scale : ℝ≥0 := Real.toNNReal (1 / (1 + sWeight y))
    let piAdj : Measure Ω := ∑ j : Fin m,
      (Real.toNNReal (cPos y j) • piPos j + Real.toNNReal (cNeg y j) • piNeg j)
    let piTilde : Measure Ω := scale • (π + piAdj)
    have hfinAdj : IsFiniteMeasure piAdj := inferInstance
    have hfinTilde : IsFiniteMeasure piTilde := inferInstance
    have hgAdj : Integrable g piAdj := by
      rw [integrable_finsetSum_measure]
      intro j _
      exact (hgPos j).smul_measure_nnreal.add_measure (hgNeg j).smul_measure_nnreal
    have hfAdj : ∀ i, Integrable (fun x ↦ f x i) piAdj := by
      intro i
      rw [integrable_finsetSum_measure]
      intro j _
      exact (hfPos j i).smul_measure_nnreal.add_measure (hfNeg j i).smul_measure_nnreal
    have hgTilde : Integrable g piTilde := (hg_int.add_measure hgAdj).smul_measure_nnreal
    have hfTilde : ∀ i, Integrable (fun x ↦ f x i) piTilde :=
      fun i ↦ ((hf_int i).add_measure (hfAdj i)).smul_measure_nnreal
    have hmomTilde : ∀ i, ∫ x, f x i ∂piTilde = q i := by
      intro i
      have hAdj_int : ∫ x, f x i ∂piAdj =
          ∑ j : Fin m, (cPos y j * (q i + ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) +
            cNeg y j * (q i - ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i)) := by
        rw [integral_finsetSum_measure fun j _ ↦
          (hfPos j i).smul_measure_nnreal.add_measure (hfNeg j i).smul_measure_nnreal]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_add_measure (hfPos j i).smul_measure_nnreal (hfNeg j i).smul_measure_nnreal]
        simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ (hcPos_nn y j), Real.coe_toNNReal _ (hcNeg_nn y j),
          hmomPos j i, hmomNeg j i, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      have hsum_cancel : (∑ j : Fin m,
          (cPos y j * (q i + ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) +
            cNeg y j * (q i - ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i))) =
          sWeight y * q i + (q i - y i) := by
        have hsplit : ∀ j : Fin m,
            cPos y j * (q i + ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) +
              cNeg y j * (q i - ρ' * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) =
            (cPos y j + cNeg y j) * q i +
              ρ' * ((cPos y j - cNeg y j) * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) :=
          fun j ↦ by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsingle : (∑ j : Fin m,
            (cPos y j - cNeg y j) * Pi.single (M := fun _ : Fin m ↦ ℝ) j 1 i) =
            cPos y i - cNeg y i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hij
            simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        have hdiff : ρ' * (cPos y i - cNeg y i) = q i - y i := by
          dsimp [cPos, cNeg]
          have hmax : max (q i - y i) 0 - max (y i - q i) 0 = q i - y i := by
            rcases le_total (y i) (q i) with hle | hle
            · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
            · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
              ring
          field_simp [hρ'.ne']
          exact hmax
        rw [hsingle, hdiff]
      dsimp [piTilde]
      rw [integral_smul_nnreal_measure, integral_add_measure (hf_int i) (hfAdj i), hAdj_int,
        hsum_cancel, ← hmom i, NNReal.smul_def, smul_eq_mul]
      simp only [scale, Real.coe_toNNReal _ (one_div_nonneg.mpr (hden_pos y).le)]
      have hden_ne : 1 + sWeight y ≠ 0 := (hden_pos y).ne'
      change (1 / (1 + sWeight y)) * (y i + (sWeight y * q i + (q i - y i))) = q i
      field_simp [hden_ne]
      ring
    have hgTilde_le : ∫ x, g x ∂piTilde ≤ p₀ := hp₀ piTilde hgTilde hfTilde hmomTilde
    have hgAdj_int : ∫ x, g x ∂piAdj = errVal y := by
      rw [integral_finsetSum_measure fun j _ ↦
        (hgPos j).smul_measure_nnreal.add_measure (hgNeg j).smul_measure_nnreal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_add_measure (hgPos j).smul_measure_nnreal (hgNeg j).smul_measure_nnreal]
      simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (hcPos_nn y j), Real.coe_toNNReal _ (hcNeg_nn y j)]
    have hgTilde_eq : ∫ x, g x ∂piTilde = (∫ x, g x ∂π + errVal y) / (1 + sWeight y) := by
      dsimp [piTilde]
      rw [integral_smul_nnreal_measure, integral_add_measure hg_int hgAdj, hgAdj_int,
        NNReal.smul_def, smul_eq_mul]
      simp only [scale, Real.coe_toNNReal _ (one_div_nonneg.mpr (hden_pos y).le)]
      ring
    have hz_le : (w (Fin.last m) + errVal y) / (1 + sWeight y) ≤
        (∫ x, g x ∂π + errVal y) / (1 + sWeight y) :=
      div_le_div_of_nonneg_right (add_le_add_left hz (errVal y)) (hden_pos y).le
    exact (hz_le.trans_eq hgTilde_eq.symm).trans hgTilde_le
  intro hmem
  have hw₀F : toEucl (Fin.snoc q r) ∈ F := closure_minimal hsub hF_closed hmem
  have hproj_q : projY (toEucl (Fin.snoc q r)) = q := by
    ext i
    simp [projY, toEucl_apply]
  have hs_q : sWeight q = 0 := by
    simp [sWeight, cPos, cNeg]
  have herr_q : errVal q = 0 := by
    simp [errVal, cPos, cNeg]
  change (toEucl (Fin.snoc q r) (Fin.last m) + errVal (projY (toEucl (Fin.snoc q r)))) /
    (1 + sWeight (projY (toEucl (Fin.snoc q r)))) ≤ p₀ at hw₀F
  rw [toEucl_apply, Fin.snoc_last, hproj_q, hs_q, herr_q, add_zero, add_zero, div_one] at hw₀F
  linarith

/-- **Strong duality for the general linear semi-infinite moment problem**: for measurable
`g : Ω → ℝ` and `f : Ω → Fin m → ℝ`, whenever `q : Fin m → ℝ` lies in `interior (momentCone g f)`,
the primal supremum over admissible finite measures matching `q` equals the dual infimum over
linear majorants `g x ≤ ∑ i, a i * f x i` in `EReal`. -/
theorem momentProblem_strongDuality {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin m → ℝ} (hg : Measurable g) (hf : Measurable f)
    {q : Fin m → ℝ} (hq : q ∈ interior (momentCone g f)) :
    sSup { ((∫ x, g x ∂π : ℝ) : EReal) | (π : Measure Ω) (_ : IsFiniteMeasure π)
      (_ : Integrable g π) (_ : ∀ i, Integrable (fun x ↦ f x i) π)
      (_ : ∀ i, ∫ x, f x i ∂π = q i) } =
    sInf { ((∑ i, a i * q i : ℝ) : EReal) | (a : Fin m → ℝ)
      (_ : ∀ x, g x ≤ ∑ i, a i * f x i) } := by
  set primal : EReal := sSup { ((∫ x, g x ∂π : ℝ) : EReal) | (π : Measure Ω)
    (_ : IsFiniteMeasure π) (_ : Integrable g π) (_ : ∀ i, Integrable (fun x ↦ f x i) π)
    (_ : ∀ i, ∫ x, f x i ∂π = q i) }
  set dual : EReal := sInf { ((∑ i, a i * q i : ℝ) : EReal) | (a : Fin m → ℝ)
    (_ : ∀ x, g x ≤ ∑ i, a i * f x i) }
  have hweak : primal ≤ dual := momentProblem_weakDuality g f q
  rcases eq_or_ne primal ⊤ with htop | hne_top
  · rw [htop] at hweak ⊢
    exact (top_le_iff.mp hweak).symm
  obtain ⟨π₀, hfin₀, hg₀, hf₀, hmom₀⟩ := mem_momentCone.mp (interior_subset hq)
  have hbot_lt : (⊥ : EReal) < primal :=
    lt_of_lt_of_le (EReal.bot_lt_coe _)
      (le_sSup ⟨π₀, hfin₀, hg₀, hf₀, hmom₀, rfl⟩)
  have hne_bot : primal ≠ ⊥ := hbot_lt.ne'
  set p₀ : ℝ := primal.toReal
  have hp₀_eq : (p₀ : EReal) = primal := EReal.coe_toReal hne_top hne_bot
  have hp₀_ub : ∀ (π : Measure Ω) [IsFiniteMeasure π],
      Integrable g π → (∀ i, Integrable (fun x ↦ f x i) π) →
      (∀ i, ∫ x, f x i ∂π = q i) → ∫ x, g x ∂π ≤ p₀ := by
    intro π _ hg_int hf_int hq_eq
    rw [← EReal.coe_le_coe_iff, hp₀_eq]
    exact le_sSup ⟨π, inferInstance, hg_int, hf_int, hq_eq, rfl⟩
  have hdual_le : ∀ r : ℝ, p₀ < r → dual ≤ (r : EReal) := by
    intro r hr
    have hnotmem : toEucl (Fin.snoc q r) ∉ closure (momentHypograph g f) :=
      snoc_not_mem_closure_momentHypograph hq hr hp₀_ub
    obtain ⟨L, u, hLu, hLK⟩ := geometric_hahn_banach_point_closed
      (convex_momentHypograph g f).closure isClosed_closure hnotmem
    have hu_neg : u < 0 := by
      have h0 : u < L 0 := hLK 0 (subset_closure (zero_mem_momentHypograph g f))
      simpa using h0
    have hK_nonneg : ∀ w ∈ momentHypograph g f, 0 ≤ L w := by
      intro w hw
      by_contra! hLw
      set t : ℝ := (1 - u) / (-L w)
      have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr hLw)
      have htw : t • w ∈ momentHypograph g f := smul_mem_momentHypograph hw ht.le
      have hLtw : u < L (t • w) := hLK (t • w) (subset_closure htw)
      rw [map_smul, smul_eq_mul] at hLtw
      have hcalc : t * L w = u - 1 := by
        dsimp [t]
        field_simp [hLw.ne]
        ring
      linarith
    set b : Fin m → ℝ := fun i ↦
      L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.castSucc i))
    set β : ℝ := L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m))
    have hL_snoc : ∀ y z, L (toEucl (Fin.snoc y z)) = (∑ i, b i * y i) + β * z := by
      intro y z
      rw [strongDual_apply_snoc]
      dsimp [b, β]
      rw [mul_comm z]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hβ_nonpos : β ≤ 0 := by
      have hneg1 : toEucl (Fin.snoc (0 : Fin m → ℝ) (-1)) ∈ momentHypograph g f :=
        ⟨0, inferInstance, integrable_zero_measure, fun _ ↦ integrable_zero_measure,
          fun i ↦ by simp [toEucl_apply], by simp [toEucl_apply]⟩
      have h0le := hK_nonneg _ hneg1
      rw [hL_snoc] at h0le
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_one]
        at h0le
      linarith
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hq_mem : toEucl (Fin.snoc (fun i ↦ ∫ x, f x i ∂π₀) (∫ x, g x ∂π₀)) ∈
          momentHypograph g f :=
        snoc_mem_momentHypograph hg₀ hf₀ le_rfl
      have h0le := hK_nonneg _ hq_mem
      rw [hL_snoc, hβ0, zero_mul, add_zero] at h0le
      have hq_lt := hLu
      rw [hL_snoc, hβ0, zero_mul, add_zero] at hq_lt
      have hsum_eq : (∑ i, b i * ∫ x, f x i ∂π₀) = ∑ i, b i * q i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hmom₀ i]
      linarith
    have hβ_neg : β < 0 := lt_of_le_of_ne hβ_nonpos hβ_ne
    set γ : ℝ := -β
    have hγ : 0 < γ := neg_pos.mpr hβ_neg
    set a : Fin m → ℝ := fun i ↦ b i / γ
    have ha_maj : ∀ x, g x ≤ ∑ i, a i * f x i := by
      intro x
      have hg_dirac : Integrable g (Measure.dirac x) :=
        integrable_dirac' hg.stronglyMeasurable (by simp)
      have hf_dirac : ∀ i, Integrable (fun y ↦ f y i) (Measure.dirac x) := fun i ↦
        integrable_dirac' ((measurable_pi_iff.mp hf) i).stronglyMeasurable (by simp)
      have hmem_x : toEucl (Fin.snoc (fun i ↦ ∫ y, f y i ∂Measure.dirac x)
          (∫ y, g y ∂Measure.dirac x)) ∈ momentHypograph g f :=
        snoc_mem_momentHypograph hg_dirac hf_dirac le_rfl
      have h0le := hK_nonneg _ hmem_x
      rw [hL_snoc] at h0le
      have hint_g : ∫ y, g y ∂Measure.dirac x = g x :=
        integral_dirac' g x hg.stronglyMeasurable
      have hint_f : ∀ i, ∫ y, f y i ∂Measure.dirac x = f x i := fun i ↦
        integral_dirac' (fun y ↦ f y i) x ((measurable_pi_iff.mp hf) i).stronglyMeasurable
      simp_rw [hint_g, hint_f] at h0le
      have hdiv : 0 ≤ (∑ i, b i * f x i) / γ + (β * g x) / γ := by
        rw [← add_div]
        exact div_nonneg h0le hγ.le
      have h_id : (∑ i, b i * f x i) / γ + (β * g x) / γ = (∑ i, a i * f x i) - g x := by
        rw [Finset.sum_div]
        have h1 : (∑ i, (b i * f x i) / γ) = ∑ i, a i * f x i :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring
        have h2 : (β * g x) / γ = -g x := by
          dsimp [γ]
          field_simp [hβ_ne]
        rw [h1, h2, sub_eq_add_neg]
      linarith
    have ha_val : ∑ i, a i * q i ≤ r := by
      have hlt_u : (∑ i, b i * q i) + β * r < u := by
        simpa [hL_snoc] using hLu
      have hlt_0 : (∑ i, b i * q i) + β * r < 0 := hlt_u.trans hu_neg
      have hdiv : ((∑ i, b i * q i) + β * r) / γ < 0 := div_neg_of_neg_of_pos hlt_0 hγ
      have h_id : ((∑ i, b i * q i) + β * r) / γ = (∑ i, a i * q i) - r := by
        rw [add_div, Finset.sum_div]
        have h1 : (∑ i, (b i * q i) / γ) = ∑ i, a i * q i :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring
        have h2 : (β * r) / γ = -r := by
          dsimp [γ]
          field_simp [hβ_ne]
        rw [h1, h2, sub_eq_add_neg]
      linarith
    have ha_mem : ((∑ i, a i * q i : ℝ) : EReal) ∈
        { x : EReal | ∃ a : Fin m → ℝ, ∃ (_ : ∀ x, g x ≤ ∑ i, a i * f x i),
          ((∑ i, a i * q i : ℝ) : EReal) = x } := ⟨a, ha_maj, rfl⟩
    exact (sInf_le ha_mem).trans (EReal.coe_le_coe_iff.mpr ha_val)
  refine le_antisymm hweak ?_
  have hdual_ne_bot : dual ≠ ⊥ := (lt_of_lt_of_le hbot_lt hweak).ne'
  have hdual_ne_top : dual ≠ ⊤ := by
    have h1 := hdual_le (p₀ + 1) (by linarith)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  rw [← hp₀_eq, ← EReal.coe_toReal hdual_ne_top hdual_ne_bot, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := hdual_le (p₀ + ε) (by linarith)
  rwa [← EReal.coe_toReal hdual_ne_top hdual_ne_bot, EReal.coe_le_coe_iff] at hle

end SemiInfiniteDuality

end ProbabilityTheory
