module

public import PaperLib.InformationTheory.KullbackLeibler.ChiSquareTensorization

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import PaperLib.InformationTheory.KullbackLeibler.ChiSqTensorization

/-!
# Chi-Squared Hypothesis Testing Lower Bounds and Detection Impossibility

Decision-theoretic finite-sample and asymptotic chi-squared lower bounds for deterministic and
randomized binary hypothesis tests, including Le Cam–Cauchy–Schwarz Type I + II error sum bounds,
second-moment non-separation bounds, strong-detection impossibility under $\chi^2 = O(1)$, and
weak-detection impossibility under $\chi^2 = o(1)$.

## Main declarations

- **Error sums and randomized reduction**:
  `Statistics.errorSum`, `Statistics.errorSum_def`, `Statistics.errorSum_apply`,
  `Statistics.errorSum_nonneg`, `Statistics.errorSum_eq_one_sub_integral_sub`,
  `Statistics.detErrorSum`, `Statistics.detErrorSum_def`, `Statistics.detErrorSum_apply`,
  `Statistics.detErrorSum_nonneg`, `Statistics.errorSum_indicator_eq_detErrorSum`,
  `Statistics.randomizedTestMean`, `Statistics.randomizedTestMean_def`,
  `Statistics.randomizedTestMean_apply`, `Statistics.measurable_randomizedTestMean`,
  `Statistics.randomizedTestMean_nonneg`, `Statistics.randomizedTestMean_le_one`,
  `Statistics.errorSum_randomizedTestMean`.
- **Finite-sample $\chi^2$ testing lower bounds**:
  `Statistics.abs_integral_sub_le_half_sqrt_chiSqDiv`,
  `Statistics.one_sub_half_sqrt_chiSqDiv_le_errorSum`,
  `Statistics.one_sub_probTvDist_le_detErrorSum`, `Statistics.one_sub_half_tvDist_le_detErrorSum`,
  `Statistics.one_sub_half_sqrt_chiSqDiv_le_detErrorSum`,
  `Statistics.half_le_detErrorSum_of_chiSqDiv_le_one`,
  `Statistics.one_sub_half_sqrt_chiSqDiv_le_integral_errorSum`,
  `Statistics.sq_integral_le_integral_mul_one_add_chiSqDiv`,
  `Statistics.sq_one_sub_integral_le_integral_mul_one_add_chiSqDiv`,
  `Statistics.min_half_inv_one_add_chiSqDiv_le_errorSum`,
  `Statistics.min_half_inv_one_add_chiSqDiv_le_detErrorSum`,
  `Statistics.min_half_inv_one_add_chiSqDiv_le_integral_errorSum`.
- **Asymptotic strong and weak detection impossibility**:
  `Statistics.StrongDetection`, `Statistics.strongDetection_def`,
  `Statistics.strongDetection_iff`, `Statistics.DetStrongDetection`,
  `Statistics.detStrongDetection_def`, `Statistics.detStrongDetection_iff`,
  `Statistics.DetStrongDetection.strongDetection`, `Statistics.WeakDetection`,
  `Statistics.weakDetection_def`, `Statistics.weakDetection_iff`,
  `Statistics.DetWeakDetection`, `Statistics.detWeakDetection_def`,
  `Statistics.detWeakDetection_iff`, `Statistics.DetWeakDetection.weakDetection`,
  `Statistics.eventually_chiSqDiv_ne_top_of_tendsto_zero`,
  `Statistics.tendsto_toReal_chiSqDiv_of_tendsto_zero`,
  `Statistics.not_strongDetection_of_chiSqDiv_isBoundedUnder`,
  `Statistics.not_detStrongDetection_of_chiSqDiv_isBoundedUnder`,
  `Statistics.not_weakDetection_of_tendsto_chiSqDiv_zero`,
  `Statistics.not_detWeakDetection_of_tendsto_chiSqDiv_zero`.
- **Concrete Bernoulli witnesses on `Bool`**:
  `Statistics.exists_bool_not_strongDetection_witness`,
  `Statistics.not_weakDetection_self`, `Statistics.not_detWeakDetection_self`,
  `Statistics.exists_bool_not_weakDetection_self_witness`,
  `Statistics.exists_bool_not_weakDetection_ne_witness`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace Statistics

/-! ### 1. Test error sums and randomized reduction -/

section TestErrorSums

variable {α : Type*} [MeasurableSpace α]

/-- Sum of Type I and Type II errors `(∫ x, (1 - φ x) ∂μ) + ∫ x, φ x ∂ν` for a randomized test
`φ : α → ℝ` distinguishing `μ` (null/alternative convention with rejection probability `φ`) from
`ν`. -/
noncomputable def errorSum (μ ν : Measure α) (φ : α → ℝ) : ℝ :=
  (∫ x, (1 - φ x) ∂μ) + ∫ x, φ x ∂ν

/-- Definitional unfolding of `errorSum`. -/
theorem errorSum_def (μ ν : Measure α) (φ : α → ℝ) :
    errorSum μ ν φ = (∫ x, (1 - φ x) ∂μ) + ∫ x, φ x ∂ν := by
  rfl

/-- Evaluation formula for `errorSum`. -/
@[simp, grind =]
theorem errorSum_apply (μ ν : Measure α) (φ : α → ℝ) :
    errorSum μ ν φ = (∫ x, (1 - φ x) ∂μ) + ∫ x, φ x ∂ν := by
  rfl

/-- Nonnegativity of `errorSum` whenever the test function `φ` takes values in `[0, 1]`. -/
theorem errorSum_nonneg (μ ν : Measure α) {φ : α → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    0 ≤ errorSum μ ν φ := by
  rw [errorSum_def]
  exact add_nonneg (integral_nonneg fun x ↦ sub_nonneg.mpr (hφ x).2)
    (integral_nonneg fun x ↦ (hφ x).1)

/-- Under a probability measure `μ`, any bounded measurable test `φ : α → [0, 1]` satisfies
`errorSum μ ν φ = 1 - ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν)`. -/
theorem errorSum_eq_one_sub_integral_sub (μ ν : Measure α) [IsProbabilityMeasure μ]
    {φ : α → ℝ} (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    errorSum μ ν φ = 1 - ((∫ x, φ x ∂μ) - ∫ x, φ x ∂ν) := by
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hφ x).1]; exact (hφ x).2)
  rw [errorSum_def, integral_sub (integrable_const 1) hφ_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  ring

/-- Deterministic test error sum `μ.real Sᶜ + ν.real S` for a rejection region `S : Set α`. -/
noncomputable def detErrorSum (μ ν : Measure α) (S : Set α) : ℝ :=
  μ.real Sᶜ + ν.real S

/-- Definitional unfolding of `detErrorSum`. -/
theorem detErrorSum_def (μ ν : Measure α) (S : Set α) :
    detErrorSum μ ν S = μ.real Sᶜ + ν.real S := by
  rfl

/-- Evaluation formula for `detErrorSum`. -/
@[simp, grind =]
theorem detErrorSum_apply (μ ν : Measure α) (S : Set α) :
    detErrorSum μ ν S = μ.real Sᶜ + ν.real S := by
  rfl

/-- Deterministic test error sums are always nonnegative. -/
theorem detErrorSum_nonneg (μ ν : Measure α) (S : Set α) :
    0 ≤ detErrorSum μ ν S :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- For a measurable rejection region `S : Set α`, the randomized error sum of its indicator
`S.indicator (fun _ ↦ 1)` coincides with `detErrorSum μ ν S`. -/
theorem errorSum_indicator_eq_detErrorSum (μ ν : Measure α) {S : Set α} (hS : MeasurableSet S) :
    errorSum μ ν (S.indicator fun _ ↦ 1) = detErrorSum μ ν S := by
  have hcompl : (fun x ↦ 1 - S.indicator (fun _ : α ↦ (1 : ℝ)) x) = Sᶜ.indicator 1 := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hind : (S.indicator fun _ : α ↦ (1 : ℝ)) = S.indicator 1 := rfl
  rw [errorSum_def, detErrorSum_def, hcompl, hind, integral_indicator_one hS.compl,
    integral_indicator_one hS]

end TestErrorSums

section RandomizedReduction

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- The deterministic-equivalent randomized test `x ↦ ∫ ω, ψ ω x ∂ρ` obtained by averaging a
random test family `ψ : Ω → α → ℝ` against the randomization law `ρ`. -/
noncomputable def randomizedTestMean (ρ : Measure Ω) (ψ : Ω → α → ℝ) (x : α) : ℝ :=
  ∫ ω, ψ ω x ∂ρ

/-- Definitional unfolding of `randomizedTestMean`. -/
theorem randomizedTestMean_def (ρ : Measure Ω) (ψ : Ω → α → ℝ) :
    randomizedTestMean ρ ψ = fun x ↦ ∫ ω, ψ ω x ∂ρ := by
  rfl

/-- Evaluation formula for `randomizedTestMean`. -/
@[simp, grind =]
theorem randomizedTestMean_apply (ρ : Measure Ω) (ψ : Ω → α → ℝ) (x : α) :
    randomizedTestMean ρ ψ x = ∫ ω, ψ ω x ∂ρ := by
  rfl

/-- Joint measurability of `Function.uncurry ψ` implies measurability of the averaged test
`randomizedTestMean ρ ψ` for any `σ`-finite (more generally `SFinite`) law `ρ`. -/
theorem measurable_randomizedTestMean [MeasurableSpace α] {ρ : Measure Ω} [SFinite ρ]
    {ψ : Ω → α → ℝ} (hψ_meas : Measurable (Function.uncurry ψ)) :
    Measurable (randomizedTestMean ρ ψ) := by
  rw [randomizedTestMean_def]
  exact hψ_meas.stronglyMeasurable.integral_prod_left.measurable

/-- Nonnegativity of `randomizedTestMean ρ ψ` for pointwise nonnegative `ψ`. -/
theorem randomizedTestMean_nonneg (ρ : Measure Ω) {ψ : Ω → α → ℝ}
    (hψ : ∀ ω x, 0 ≤ ψ ω x) (x : α) :
    0 ≤ randomizedTestMean ρ ψ x := by
  rw [randomizedTestMean_apply]
  exact integral_nonneg fun ω ↦ hψ ω x

/-- Under a probability measure `ρ`, averaging a `[0, 1]`-valued random test `ψ` produces a test
bounded above by `1`. -/
theorem randomizedTestMean_le_one (ρ : Measure Ω) [IsProbabilityMeasure ρ] {ψ : Ω → α → ℝ}
    (hψ : ∀ ω x, 0 ≤ ψ ω x ∧ ψ ω x ≤ 1) (x : α) :
    randomizedTestMean ρ ψ x ≤ 1 := by
  rw [randomizedTestMean_apply]
  by_cases hi : Integrable (fun ω ↦ ψ ω x) ρ
  · calc ∫ ω, ψ ω x ∂ρ
        ≤ ∫ _, (1 : ℝ) ∂ρ := integral_mono hi (integrable_const 1) fun ω ↦ (hψ ω x).2
      _ = 1 := by simp
  · rw [integral_undef hi]
    norm_num

/-- **Fubini reduction for randomized tests**: averaging the error sum of a jointly measurable
`[0, 1]`-valued random test `ψ : Ω → α → ℝ` against a randomization probability measure `ρ` equals
the error sum of its deterministic-equivalent mean test `randomizedTestMean ρ ψ`. -/
theorem errorSum_randomizedTestMean [MeasurableSpace α] {μ ν : Measure α} {ρ : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {ψ : Ω → α → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ : ∀ ω x, 0 ≤ ψ ω x ∧ ψ ω x ≤ 1) :
    ∫ ω, errorSum μ ν (ψ ω) ∂ρ = errorSum μ ν (randomizedTestMean ρ ψ) := by
  have hψ_int_μ : Integrable (fun p : Ω × α ↦ ψ p.1 p.2) (ρ.prod μ) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hψ p.1 p.2).1]; exact (hψ p.1 p.2).2)
  have hψ_int_ν : Integrable (fun p : Ω × α ↦ ψ p.1 p.2) (ρ.prod ν) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hψ p.1 p.2).1]; exact (hψ p.1 p.2).2)
  have h1m_int_μ : Integrable (fun p : Ω × α ↦ 1 - ψ p.1 p.2) (ρ.prod μ) :=
    (integrable_const 1).sub hψ_int_μ
  have hint_left : Integrable (fun ω ↦ ∫ x, (1 - ψ ω x) ∂μ) ρ :=
    h1m_int_μ.integral_prod_left
  have hint_right : Integrable (fun ω ↦ ∫ x, ψ ω x ∂ν) ρ :=
    hψ_int_ν.integral_prod_left
  have hswap1 : ∫ ω, (∫ x, (1 - ψ ω x) ∂μ) ∂ρ = ∫ x, (∫ ω, (1 - ψ ω x) ∂ρ) ∂μ :=
    integral_integral_swap h1m_int_μ
  have hswap2 : ∫ ω, (∫ x, ψ ω x ∂ν) ∂ρ = ∫ x, (∫ ω, ψ ω x ∂ρ) ∂ν :=
    integral_integral_swap hψ_int_ν
  have h1m_mean : ∀ x, ∫ ω, (1 - ψ ω x) ∂ρ = 1 - randomizedTestMean ρ ψ x := fun x ↦ by
    have hslice : Integrable (fun ω ↦ ψ ω x) ρ :=
      Integrable.of_bound
        (hψ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hψ ω x).1]; exact (hψ ω x).2)
    rw [integral_sub (integrable_const 1) hslice, integral_const, probReal_univ, smul_eq_mul,
      mul_one, randomizedTestMean_apply]
  simp_rw [errorSum_apply]
  rw [integral_add hint_left hint_right, hswap1, hswap2]
  simp_rw [h1m_mean, randomizedTestMean_apply]

end RandomizedReduction

/-! ### 2. Non-asymptotic $\chi^2$ testing lower bounds -/

section NonasymptoticBounds

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma memLp_two_of_unit_bounded {φ : α → ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (ρ : Measure α) [IsFiniteMeasure ρ] :
    MemLp φ 2 ρ :=
  MemLp.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hφ x).1]; exact (hφ x).2)

private lemma variance_le_quarter_of_unit_bounded {φ : α → ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    variance φ ν ≤ 1 / 4 := by
  have hmem := memLp_two_of_unit_bounded hφ_meas hφ ν
  have hint_sq : Integrable (fun x ↦ φ x ^ 2) ν := hmem.integrable_sq
  have hint : Integrable φ ν := hmem.integrable one_le_two
  have hle : ∫ x, φ x ^ 2 ∂ν ≤ ∫ x, φ x ∂ν := by
    refine integral_mono hint_sq hint fun x ↦ ?_
    nlinarith [(hφ x).1, (hφ x).2]
  rw [variance_eq_sub hmem]
  change (∫ x, φ x ^ 2 ∂ν) - (∫ x, φ x ∂ν) ^ 2 ≤ 1 / 4
  nlinarith [sq_nonneg ((∫ x, φ x ∂ν) - 1 / 2)]

/-- **Cauchy–Schwarz / variance expectation shift bound for bounded tests**: for probability
measures `μ` and `ν` with `chiSqDiv μ ν ≠ ∞` and any measurable `[0, 1]`-valued test `φ`,
`|(∫ x, φ x ∂μ) - ∫ x, φ x ∂ν| ≤ √(chiSqDiv μ ν).toReal / 2`. -/
theorem abs_integral_sub_le_half_sqrt_chiSqDiv (hχ : chiSqDiv μ ν ≠ ∞) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    |(∫ x, φ x ∂μ) - ∫ x, φ x ∂ν| ≤ Real.sqrt (chiSqDiv μ ν).toReal / 2 := by
  have hmem := memLp_two_of_unit_bounded hφ_meas hφ ν
  have hcs := abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv hmem hχ
  have hvar : Real.sqrt (variance φ ν) ≤ 1 / 2 := by
    calc Real.sqrt (variance φ ν)
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (variance_le_quarter_of_unit_bounded hφ_meas hφ)
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul : Real.sqrt (variance φ ν) * Real.sqrt (chiSqDiv μ ν).toReal ≤
      (1 / 2) * Real.sqrt (chiSqDiv μ ν).toReal :=
    mul_le_mul_of_nonneg_right hvar (Real.sqrt_nonneg _)
  linarith [hcs.trans hmul]

/-- **Le Cam–Cauchy–Schwarz lower bound for randomized tests**: for probability measures `μ` and
`ν` with `chiSqDiv μ ν ≠ ∞` and any measurable `[0, 1]`-valued test `φ`,
`1 - √(chiSqDiv μ ν).toReal / 2 ≤ errorSum μ ν φ`. -/
theorem one_sub_half_sqrt_chiSqDiv_le_errorSum (hχ : chiSqDiv μ ν ≠ ∞) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    1 - Real.sqrt (chiSqDiv μ ν).toReal / 2 ≤ errorSum μ ν φ := by
  have hdiff := (abs_le.mp (abs_integral_sub_le_half_sqrt_chiSqDiv hχ hφ_meas hφ)).2
  rw [errorSum_eq_one_sub_integral_sub μ ν hφ_meas hφ]
  linarith

/-- Deterministic testing lower bound in terms of normalized total-variation distance:
`1 - probTvDist μ ν ≤ detErrorSum μ ν S`. -/
theorem one_sub_probTvDist_le_detErrorSum {S : Set α} (hS : MeasurableSet S) :
    1 - probTvDist μ ν ≤ detErrorSum μ ν S := by
  have htv := (abs_le.mp (abs_measureReal_sub_le_probTvDist μ ν hS)).2
  rw [detErrorSum_def, probReal_compl_eq_one_sub hS]
  linarith

/-- Deterministic testing lower bound in terms of unnormalized total-variation distance:
`1 - tvDist μ ν / 2 ≤ detErrorSum μ ν S`. -/
theorem one_sub_half_tvDist_le_detErrorSum {S : Set α} (hS : MeasurableSet S) :
    1 - tvDist μ ν / 2 ≤ detErrorSum μ ν S := by
  have h := one_sub_probTvDist_le_detErrorSum (μ := μ) (ν := ν) hS
  rw [probTvDist_def] at h
  linarith

/-- **Le Cam–Cauchy–Schwarz lower bound for deterministic tests**: for probability measures
`μ` and `ν` with `chiSqDiv μ ν ≠ ∞` and any measurable rejection region `S`,
`1 - √(chiSqDiv μ ν).toReal / 2 ≤ detErrorSum μ ν S`. -/
theorem one_sub_half_sqrt_chiSqDiv_le_detErrorSum (hχ : chiSqDiv μ ν ≠ ∞)
    {S : Set α} (hS : MeasurableSet S) :
    1 - Real.sqrt (chiSqDiv μ ν).toReal / 2 ≤ detErrorSum μ ν S := by
  have htv : tvDist μ ν / 2 ≤ Real.sqrt (chiSqDiv μ ν).toReal / 2 :=
    div_le_div_of_nonneg_right (tvDist_le_sqrt_chiSqDiv hχ) (by norm_num)
  exact (sub_le_sub_left htv 1).trans (one_sub_half_tvDist_le_detErrorSum hS)

/-- **Half-error deterministic testing bound under `chiSqDiv μ ν ≤ 1`**: whenever
`chiSqDiv μ ν ≤ ENNReal.ofReal 1`, every measurable rejection region `S` satisfies
`1 / 2 ≤ detErrorSum μ ν S`. -/
theorem half_le_detErrorSum_of_chiSqDiv_le_one (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal 1)
    {S : Set α} (hS : MeasurableSet S) :
    1 / 2 ≤ detErrorSum μ ν S := by
  have hfin : chiSqDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ
  have htoReal : (chiSqDiv μ ν).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ
  have htv : probTvDist μ ν ≤ 1 / 2 := (probTvDist_le_half_sqrt_chiSqDiv μ ν hfin).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) (by positivity)).trans_eq (by simp)
  linarith [one_sub_probTvDist_le_detErrorSum (μ := μ) (ν := ν) hS]

/-- **Randomized Le Cam–Cauchy–Schwarz lower bound**: for any jointly measurable `[0, 1]`-valued
random test `ψ : Ω → α → ℝ` under a probability law `ρ`,
`1 - √(chiSqDiv μ ν).toReal / 2 ≤ ∫ ω, errorSum μ ν (ψ ω) ∂ρ`. -/
theorem one_sub_half_sqrt_chiSqDiv_le_integral_errorSum (hχ : chiSqDiv μ ν ≠ ∞)
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {ψ : Ω → α → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ : ∀ ω x, 0 ≤ ψ ω x ∧ ψ ω x ≤ 1) :
    1 - Real.sqrt (chiSqDiv μ ν).toReal / 2 ≤ ∫ ω, errorSum μ ν (ψ ω) ∂ρ := by
  rw [errorSum_randomizedTestMean hψ_meas hψ]
  exact one_sub_half_sqrt_chiSqDiv_le_errorSum hχ (measurable_randomizedTestMean hψ_meas)
    fun x ↦ ⟨randomizedTestMean_nonneg ρ (fun ω y ↦ (hψ ω y).1) x,
      randomizedTestMean_le_one ρ hψ x⟩

/-- **Second-moment non-separation bound for bounded tests**: for probability measures `μ` and `ν`
with `chiSqDiv μ ν ≠ ∞` and any measurable `[0, 1]`-valued test `φ`,
`(∫ x, φ x ∂μ) ^ 2 ≤ (∫ x, φ x ∂ν) * (1 + (chiSqDiv μ ν).toReal)`. -/
theorem sq_integral_le_integral_mul_one_add_chiSqDiv (hχ : chiSqDiv μ ν ≠ ∞) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (∫ x, φ x ∂μ) ^ 2 ≤ (∫ x, φ x ∂ν) * (1 + (chiSqDiv μ ν).toReal) := by
  have hmem := memLp_two_of_unit_bounded hφ_meas hφ ν
  have hcs := abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv hmem hχ
  have hsq_rhs : 0 ≤ Real.sqrt (∫ x, φ x ^ 2 ∂ν) * Real.sqrt (1 + (chiSqDiv μ ν).toReal) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)])] at hpow
  have hmono : ∫ x, φ x ^ 2 ∂ν ≤ ∫ x, φ x ∂ν := by
    refine integral_mono hmem.integrable_sq (hmem.integrable one_le_two) fun x ↦ ?_
    nlinarith [(hφ x).1, (hφ x).2]
  exact hpow.trans (mul_le_mul_of_nonneg_right hmono
    (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]))

/-- Equivalent form of `sq_integral_le_integral_mul_one_add_chiSqDiv` expressed in terms of the
Type I error `∫ x, (1 - φ x) ∂μ`:
`(1 - ∫ x, (1 - φ x) ∂μ) ^ 2 ≤ (∫ x, φ x ∂ν) * (1 + (chiSqDiv μ ν).toReal)`. -/
theorem sq_one_sub_integral_le_integral_mul_one_add_chiSqDiv (hχ : chiSqDiv μ ν ≠ ∞) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (1 - ∫ x, (1 - φ x) ∂μ) ^ 2 ≤ (∫ x, φ x ∂ν) * (1 + (chiSqDiv μ ν).toReal) := by
  have hφ_int : Integrable φ μ :=
    (memLp_two_of_unit_bounded hφ_meas hφ μ).integrable one_le_two
  have hid : 1 - ∫ x, (1 - φ x) ∂μ = ∫ x, φ x ∂μ := by
    rw [integral_sub (integrable_const 1) hφ_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    ring
  rw [hid]
  exact sq_integral_le_integral_mul_one_add_chiSqDiv hχ hφ_meas hφ

/-- **Unconditional positive lower bound on testing error under finite `χ²`-divergence**: for
probability measures `μ` and `ν` with `chiSqDiv μ ν ≠ ∞` and any measurable `[0, 1]`-valued test
`φ`, `min (1 / 2) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ errorSum μ ν φ`. -/
theorem min_half_inv_one_add_chiSqDiv_le_errorSum (hχ : chiSqDiv μ ν ≠ ∞) {φ : α → ℝ}
    (hφ_meas : Measurable φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    min (1 / 2 : ℝ) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ errorSum μ ν φ := by
  set β : ℝ := ∫ x, (1 - φ x) ∂μ
  set αErr : ℝ := ∫ x, φ x ∂ν
  set M : ℝ := 1 + (chiSqDiv μ ν).toReal
  have hβ_nonneg : 0 ≤ β := integral_nonneg fun x ↦ sub_nonneg.mpr (hφ x).2
  have hM_ge : 1 ≤ M := by linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
  have hM_pos : 0 < M := by linarith
  have hsq : (1 - β) ^ 2 ≤ αErr * M :=
    sq_one_sub_integral_le_integral_mul_one_add_chiSqDiv hχ hφ_meas hφ
  have hquad : M * β + (1 - β) ^ 2 ≤ M * errorSum μ ν φ := by
    rw [errorSum_def]
    change M * β + (1 - β) ^ 2 ≤ M * (β + αErr)
    linarith
  rcases le_total M 2 with hM_le | hM_ge2
  · have hhalf : M / 2 ≤ M * errorSum μ ν φ := by
      have hid : M * β + (1 - β) ^ 2 - M / 2 = (β - (1 - M / 2)) ^ 2 + M * (2 - M) / 4 := by
        ring
      have hrem : 0 ≤ (β - (1 - M / 2)) ^ 2 + M * (2 - M) / 4 :=
        add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr hM_le))
          (by norm_num))
      linarith
    have hdiv : 1 / 2 ≤ errorSum μ ν φ := by
      have := (div_le_div_iff_of_pos_right hM_pos).mpr hhalf
      rwa [mul_div_cancel_left₀ _ hM_pos.ne', div_div, mul_comm 2 M, ← div_div,
        div_self hM_pos.ne'] at this
    exact (min_le_left _ _).trans hdiv
  · have hone : 1 ≤ M * errorSum μ ν φ := by
      have hid : M * β + (1 - β) ^ 2 - 1 = β * (β + M - 2) := by ring
      have hrem : 0 ≤ β * (β + M - 2) := mul_nonneg hβ_nonneg (by linarith)
      linarith
    have hdiv : 1 / M ≤ errorSum μ ν φ := by
      rw [div_le_iff₀ hM_pos]
      linarith
    exact (min_le_right _ _).trans hdiv

/-- Deterministic specialization of `min_half_inv_one_add_chiSqDiv_le_errorSum`:
`min (1 / 2) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ detErrorSum μ ν S`. -/
theorem min_half_inv_one_add_chiSqDiv_le_detErrorSum (hχ : chiSqDiv μ ν ≠ ∞)
    {S : Set α} (hS : MeasurableSet S) :
    min (1 / 2 : ℝ) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ detErrorSum μ ν S := by
  rw [← errorSum_indicator_eq_detErrorSum μ ν hS]
  refine min_half_inv_one_add_chiSqDiv_le_errorSum hχ (measurable_const.indicator hS) fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Randomized specialization of `min_half_inv_one_add_chiSqDiv_le_errorSum`:
`min (1 / 2) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ ∫ ω, errorSum μ ν (ψ ω) ∂ρ`. -/
theorem min_half_inv_one_add_chiSqDiv_le_integral_errorSum (hχ : chiSqDiv μ ν ≠ ∞)
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {ψ : Ω → α → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ : ∀ ω x, 0 ≤ ψ ω x ∧ ψ ω x ≤ 1) :
    min (1 / 2 : ℝ) (1 / (1 + (chiSqDiv μ ν).toReal)) ≤ ∫ ω, errorSum μ ν (ψ ω) ∂ρ := by
  rw [errorSum_randomizedTestMean hψ_meas hψ]
  exact min_half_inv_one_add_chiSqDiv_le_errorSum hχ (measurable_randomizedTestMean hψ_meas)
    fun x ↦ ⟨randomizedTestMean_nonneg ρ (fun ω y ↦ (hψ ω y).1) x,
      randomizedTestMean_le_one ρ hψ x⟩

end NonasymptoticBounds

/-! ### 3. Asymptotic strong and weak detection impossibility -/

section AsymptoticImpossibility

/-- Asymptotic strong detection along a filter `L`: existence of measurable randomized tests
`φ i : α i → [0, 1]` whose Type I + II error sum `errorSum (μ i) (ν i) (φ i)` tends to `0`. -/
def StrongDetection {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) : Prop :=
  ∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
    Filter.Tendsto (fun i ↦ errorSum (μ i) (ν i) (φ i)) L (nhds 0)

/-- Definitional unfolding of `StrongDetection`. -/
theorem strongDetection_def {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) :
    StrongDetection L μ ν =
      (∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
        Filter.Tendsto (fun i ↦ errorSum (μ i) (ν i) (φ i)) L (nhds 0)) := by
  rfl

/-- Logical characterization of `StrongDetection`. -/
@[grind =]
theorem strongDetection_iff {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) :
    StrongDetection L μ ν ↔
      ∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
        Filter.Tendsto (fun i ↦ errorSum (μ i) (ν i) (φ i)) L (nhds 0) := by
  exact Iff.rfl

/-- Asymptotic deterministic strong detection along a filter `L`: existence of measurable
rejection regions `S i : Set (α i)` whose deterministic error sum `detErrorSum (μ i) (ν i) (S i)`
tends to `0`. -/
def DetStrongDetection {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) : Prop :=
  ∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
    Filter.Tendsto (fun i ↦ detErrorSum (μ i) (ν i) (S i)) L (nhds 0)

/-- Definitional unfolding of `DetStrongDetection`. -/
theorem detStrongDetection_def {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) :
    DetStrongDetection L μ ν =
      (∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
        Filter.Tendsto (fun i ↦ detErrorSum (μ i) (ν i) (S i)) L (nhds 0)) := by
  rfl

/-- Logical characterization of `DetStrongDetection`. -/
@[grind =]
theorem detStrongDetection_iff {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) :
    DetStrongDetection L μ ν ↔
      ∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
        Filter.Tendsto (fun i ↦ detErrorSum (μ i) (ν i) (S i)) L (nhds 0) := by
  exact Iff.rfl

/-- Deterministic strong detection implies randomized strong detection. -/
theorem DetStrongDetection.strongDetection {ι : Type*} {L : Filter ι} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    (h : DetStrongDetection L μ ν) : StrongDetection L μ ν := by
  obtain ⟨S, hS_meas, htend⟩ := h
  refine ⟨fun i ↦ (S i).indicator (fun _ ↦ 1),
    fun i ↦ measurable_const.indicator (hS_meas i),
    fun i x ↦ by by_cases hx : x ∈ S i <;> simp [hx], ?_⟩
  simpa only [errorSum_indicator_eq_detErrorSum _ _ (hS_meas _)] using htend

/-- Asymptotic weak detection at advantage `ε` along a filter `L`: existence of measurable
randomized tests `φ i : α i → [0, 1]` whose average error `(1 / 2) * errorSum (μ i) (ν i) (φ i)`
is eventually at most `1 / 2 - ε`. -/
def WeakDetection {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) : Prop :=
  ∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
    ∀ᶠ i in L, (1 / 2 : ℝ) * errorSum (μ i) (ν i) (φ i) ≤ 1 / 2 - ε

/-- Definitional unfolding of `WeakDetection`. -/
theorem weakDetection_def {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) :
    WeakDetection L μ ν ε =
      (∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
        ∀ᶠ i in L, (1 / 2 : ℝ) * errorSum (μ i) (ν i) (φ i) ≤ 1 / 2 - ε) := by
  rfl

/-- Logical characterization of `WeakDetection`. -/
@[grind =]
theorem weakDetection_iff {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) :
    WeakDetection L μ ν ε ↔
      ∃ φ : ∀ i, α i → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
        ∀ᶠ i in L, (1 / 2 : ℝ) * errorSum (μ i) (ν i) (φ i) ≤ 1 / 2 - ε := by
  exact Iff.rfl

/-- Asymptotic deterministic weak detection at advantage `ε` along a filter `L`: existence of
measurable rejection regions `S i : Set (α i)` whose average error
`(1 / 2) * detErrorSum (μ i) (ν i) (S i)` is eventually at most `1 / 2 - ε`. -/
def DetWeakDetection {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) : Prop :=
  ∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
    ∀ᶠ i in L, (1 / 2 : ℝ) * detErrorSum (μ i) (ν i) (S i) ≤ 1 / 2 - ε

/-- Definitional unfolding of `DetWeakDetection`. -/
theorem detWeakDetection_def {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) :
    DetWeakDetection L μ ν ε =
      (∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
        ∀ᶠ i in L, (1 / 2 : ℝ) * detErrorSum (μ i) (ν i) (S i) ≤ 1 / 2 - ε) := by
  rfl

/-- Logical characterization of `DetWeakDetection`. -/
@[grind =]
theorem detWeakDetection_iff {ι : Type*} (L : Filter ι) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (ε : ℝ) :
    DetWeakDetection L μ ν ε ↔
      ∃ S : ∀ i, Set (α i), (∀ i, MeasurableSet (S i)) ∧
        ∀ᶠ i in L, (1 / 2 : ℝ) * detErrorSum (μ i) (ν i) (S i) ≤ 1 / 2 - ε := by
  exact Iff.rfl

/-- Deterministic weak detection implies randomized weak detection. -/
theorem DetWeakDetection.weakDetection {ι : Type*} {L : Filter ι} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)} {ε : ℝ}
    (h : DetWeakDetection L μ ν ε) : WeakDetection L μ ν ε := by
  obtain ⟨S, hS_meas, hev⟩ := h
  refine ⟨fun i ↦ (S i).indicator (fun _ ↦ 1),
    fun i ↦ measurable_const.indicator (hS_meas i),
    fun i x ↦ by by_cases hx : x ∈ S i <;> simp [hx], ?_⟩
  simpa only [errorSum_indicator_eq_detErrorSum _ _ (hS_meas _)] using hev

/-- Convergence of `chiSqDiv (μ i) (ν i)` to `0` in `ℝ≥0∞` implies eventual finiteness
`chiSqDiv (μ i) (ν i) ≠ ∞`. -/
theorem eventually_chiSqDiv_ne_top_of_tendsto_zero {ι : Type*} {L : Filter ι} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    (htend : Filter.Tendsto (fun i ↦ chiSqDiv (μ i) (ν i)) L (nhds 0)) :
    ∀ᶠ i in L, chiSqDiv (μ i) (ν i) ≠ ∞ := by
  have hlt : ∀ᶠ i in L, chiSqDiv (μ i) (ν i) < 1 := htend (Iio_mem_nhds zero_lt_one)
  exact hlt.mono fun _ hi ↦ ne_top_of_lt hi

/-- Convergence of `chiSqDiv (μ i) (ν i)` to `0` in `ℝ≥0∞` implies convergence of
`(chiSqDiv (μ i) (ν i)).toReal` to `0` in `ℝ`. -/
theorem tendsto_toReal_chiSqDiv_of_tendsto_zero {ι : Type*} {L : Filter ι} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    (htend : Filter.Tendsto (fun i ↦ chiSqDiv (μ i) (ν i)) L (nhds 0)) :
    Filter.Tendsto (fun i ↦ (chiSqDiv (μ i) (ν i)).toReal) L (nhds 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend

/-- **Impossibility of strong detection under bounded $\chi^2$-divergence**: along any nontrivial
filter `L`, if `chiSqDiv (μ i) (ν i)` is eventually bounded by `ENNReal.ofReal C`, then strong
detection is impossible. -/
theorem not_strongDetection_of_chiSqDiv_isBoundedUnder {ι : Type*} (L : Filter ι) [L.NeBot]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hbound : ∃ C : ℝ, ∀ᶠ i in L, chiSqDiv (μ i) (ν i) ≤ ENNReal.ofReal C) :
    ¬ StrongDetection L μ ν := by
  rintro ⟨φ, hφ_meas, hφ_bd, htend⟩
  obtain ⟨C, hC⟩ := hbound
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀_ev : ∀ᶠ i in L, chiSqDiv (μ i) (ν i) ≤ ENNReal.ofReal C₀ :=
    hC.mono fun _ hi ↦ hi.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  set δ : ℝ := min (1 / 2 : ℝ) (1 / (1 + C₀))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hlow_ev : ∀ᶠ i in L, δ ≤ errorSum (μ i) (ν i) (φ i) := by
    refine hC₀_ev.mono fun i hi ↦ ?_
    have hχ_fin : chiSqDiv (μ i) (ν i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
    have htoReal_le : (chiSqDiv (μ i) (ν i)).toReal ≤ C₀ := by
      simpa [ENNReal.toReal_ofReal hC₀_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    have hinv_le : 1 / (1 + C₀) ≤ 1 / (1 + (chiSqDiv (μ i) (ν i)).toReal) :=
      one_div_le_one_div_of_le (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv (μ i) (ν i))])
        (by linarith)
    exact (min_le_min le_rfl hinv_le).trans
      (min_half_inv_one_add_chiSqDiv_le_errorSum hχ_fin (hφ_meas i) (hφ_bd i))
  have hlt_ev : ∀ᶠ i in L, errorSum (μ i) (ν i) (φ i) < δ := htend (Iio_mem_nhds hδ_pos)
  obtain ⟨i, hlow, hlt⟩ := (hlow_ev.and hlt_ev).exists
  exact (hlow.trans_lt hlt).false

/-- **Impossibility of deterministic strong detection under bounded $\chi^2$-divergence**. -/
theorem not_detStrongDetection_of_chiSqDiv_isBoundedUnder {ι : Type*} (L : Filter ι) [L.NeBot]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hbound : ∃ C : ℝ, ∀ᶠ i in L, chiSqDiv (μ i) (ν i) ≤ ENNReal.ofReal C) :
    ¬ DetStrongDetection L μ ν :=
  fun h ↦ not_strongDetection_of_chiSqDiv_isBoundedUnder L μ ν hbound h.strongDetection

/-- **Impossibility of weak detection under vanishing $\chi^2$-divergence**: along any nontrivial
filter `L`, if `chiSqDiv (μ i) (ν i) → 0` in `ℝ≥0∞`, then no randomized test achieves positive
asymptotic advantage `ε > 0`. -/
theorem not_weakDetection_of_tendsto_chiSqDiv_zero {ι : Type*} (L : Filter ι) [L.NeBot]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (htend : Filter.Tendsto (fun i ↦ chiSqDiv (μ i) (ν i)) L (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ¬ WeakDetection L μ ν ε := by
  intro ε hε ⟨φ, hφ_meas, hφ_bd, hev⟩
  have hfin_ev := eventually_chiSqDiv_ne_top_of_tendsto_zero htend
  have htoReal := tendsto_toReal_chiSqDiv_of_tendsto_zero htend
  have hsqrt_tend :
      Filter.Tendsto (fun i ↦ Real.sqrt (chiSqDiv (μ i) (ν i)).toReal / 4) L (nhds 0) := by
    have hcont : Continuous fun t : ℝ ↦ Real.sqrt t / 4 := Real.continuous_sqrt.div_const 4
    simpa only [Real.sqrt_zero, zero_div, Function.comp_def] using (hcont.tendsto 0).comp htoReal
  have hsmall_ev : ∀ᶠ i in L, Real.sqrt (chiSqDiv (μ i) (ν i)).toReal / 4 < ε :=
    hsqrt_tend (Iio_mem_nhds hε)
  obtain ⟨i, ⟨hi_err, hi_fin⟩, hi_small⟩ := ((hev.and hfin_ev).and hsmall_ev).exists
  have hlow := one_sub_half_sqrt_chiSqDiv_le_errorSum hi_fin (hφ_meas i) (hφ_bd i)
  linarith

/-- **Impossibility of deterministic weak detection under vanishing $\chi^2$-divergence**. -/
theorem not_detWeakDetection_of_tendsto_chiSqDiv_zero {ι : Type*} (L : Filter ι) [L.NeBot]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (htend : Filter.Tendsto (fun i ↦ chiSqDiv (μ i) (ν i)) L (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ¬ DetWeakDetection L μ ν ε :=
  fun ε hε h ↦ not_weakDetection_of_tendsto_chiSqDiv_zero L μ ν htend ε hε h.weakDetection

end AsymptoticImpossibility

/-! ### 4. Concrete Bernoulli witnesses on `Bool` -/

section Witnesses

/-- **Constant Bernoulli strong-detection impossibility witness on `Bool`**: taking
`μ n = Ber(3/4)` and `ν n = Ber(1/2)` gives `chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / 4)` for
every `n`, ruling out both randomized and deterministic strong detection along `atTop`. -/
theorem exists_bool_not_strongDetection_witness :
    ∃ μ ν : ℕ → Measure Bool,
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, IsProbabilityMeasure (ν n)) ∧
      (∀ n, chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / 4)) ∧
      ¬ StrongDetection atTop μ ν ∧
      ¬ DetStrongDetection atTop μ ν := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  let ν : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure true false q
  have hχ : ∀ n, chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / 4) := fun _ ↦ by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p (by norm_num [q]) (by norm_num [q])]
    congr 1
    norm_num [p, q]
  have hbound : ∃ C : ℝ, ∀ᶠ n in atTop, chiSqDiv (μ n) (ν n) ≤ ENNReal.ofReal C :=
    ⟨1 / 4, Eventually.of_forall fun n ↦ (hχ n).le⟩
  refine ⟨μ, ν, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hχ,
    not_strongDetection_of_chiSqDiv_isBoundedUnder atTop μ ν hbound,
    not_detStrongDetection_of_chiSqDiv_isBoundedUnder atTop μ ν hbound⟩

/-- Identical probability families admit no weak detection at any positive advantage `ε > 0`. -/
theorem not_weakDetection_self {ι : Type*} (L : Filter ι) [L.NeBot] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)] {ε : ℝ} (hε : 0 < ε) :
    ¬ WeakDetection L ν ν ε :=
  not_weakDetection_of_tendsto_chiSqDiv_zero L ν ν
    (by simp [chiSqDiv_self]) ε hε

/-- Identical probability families admit no deterministic weak detection at any positive advantage
`ε > 0`. -/
theorem not_detWeakDetection_self {ι : Type*} (L : Filter ι) [L.NeBot] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)] {ε : ℝ} (hε : 0 < ε) :
    ¬ DetWeakDetection L ν ν ε :=
  fun h ↦ not_weakDetection_self L ν hε h.weakDetection

/-- **Identical-Bernoulli weak-detection impossibility witness on `Bool`**: for the constant
fair-coin sequence `ν n = Ber(1/2)`, no test achieves advantage `ε > 0` along `atTop`. -/
theorem exists_bool_not_weakDetection_self_witness :
    ∃ ν : ℕ → Measure Bool,
      (∀ n, IsProbabilityMeasure (ν n)) ∧
      (∀ ε : ℝ, 0 < ε → ¬ WeakDetection atTop ν ν ε) ∧
      (∀ ε : ℝ, 0 < ε → ¬ DetWeakDetection atTop ν ν ε) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure true false q
  exact ⟨ν, fun _ ↦ inferInstance, fun _ hε ↦ not_weakDetection_self atTop ν hε,
    fun _ hε ↦ not_detWeakDetection_self atTop ν hε⟩

/-- **Non-identical vanishing-bias weak-detection impossibility witness on `Bool`**: taking
`μ n = Ber(1/2 + 1 / (2 * (n + 2)))` and `ν n = Ber(1/2)` gives `μ n ≠ ν n` and
`chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / (n + 2)^2) → 0`, ruling out weak detection at every
positive advantage `ε > 0`. -/
theorem exists_bool_not_weakDetection_ne_witness :
    ∃ μ ν : ℕ → Measure Bool,
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, IsProbabilityMeasure (ν n)) ∧
      (∀ n, μ n ≠ ν n) ∧
      (∀ n, chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2)) ∧
      (∀ ε : ℝ, 0 < ε → ¬ WeakDetection atTop μ ν ε) ∧
      (∀ ε : ℝ, 0 < ε → ¬ DetWeakDetection atTop μ ν ε) := by
  let p : ℕ → unitInterval := fun n ↦
    ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 2)),
      by positivity,
      by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : ℕ → Measure Bool := fun n ↦ bernoulliMeasure true false (p n)
  let ν : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure true false q
  have hχ : ∀ n, chiSqDiv (μ n) (ν n) = ENNReal.ofReal (1 / ((n : ℝ) + 2) ^ 2) := fun n ↦ by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one (p n) (by norm_num [q]) (by norm_num [q])]
    congr 1
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    change ((1 / 2 + 1 / (2 * ((n : ℝ) + 2)) - 1 / 2) ^ 2) / ((1 / 2 : ℝ) * (1 - 1 / 2)) =
      1 / ((n : ℝ) + 2) ^ 2
    field_simp [hne]
    ring
  have hne : ∀ n, μ n ≠ ν n := fun n heq ↦ by
    have h0 : chiSqDiv (μ n) (ν n) = 0 := by rw [heq, chiSqDiv_self]
    rw [hχ n, ENNReal.ofReal_eq_zero] at h0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
    linarith
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [one_div, inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using hinv.pow 2
  have htend : Filter.Tendsto (fun n ↦ chiSqDiv (μ n) (ν n)) atTop (nhds 0) := by
    simp_rw [hχ]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
  exact ⟨μ, ν, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hne, hχ,
    not_weakDetection_of_tendsto_chiSqDiv_zero atTop μ ν htend,
    not_detWeakDetection_of_tendsto_chiSqDiv_zero atTop μ ν htend⟩

end Witnesses

end Statistics
