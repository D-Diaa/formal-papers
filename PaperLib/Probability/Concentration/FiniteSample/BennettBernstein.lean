module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Sample Bennett and Bounded / Sub-Exponential Bernstein Inequalities

This module develops a unified finite-sample concentration interface in
`ProbabilityTheory.FiniteConc` covering:

1. The Bennett rate function `bennettFunc u = (1 + u) * Real.log (1 + u) - u` and its comparison
   with the Bernstein quadratic-linear rate `u ^ 2 / (2 * (1 + u / 3))`.
2. Variance-sensitive Bennett and bounded Bernstein tail bounds and `1 - δ` confidence intervals
   for sums of independent centered random variables, parameterized directly by the sum of
   variances `∑ i ∈ s, variance (X i) μ`.
3. The two-parameter `(ν, α)`-sub-exponential moment generating function predicate
   `HasSubexponentialMGF X ν α μ`, its algebra (scaling, negation, pushforward, monotonicity,
   equivalence with `HasSubgaussianMGF` at `α = 0`, bridge to `HasTwoSidedSubGammaMGF`),
   closure under independent sums, products and squares of sub-Gaussian random variables without
   assuming independence of the factors, bounded random variables, and centered Laplace laws.
4. Two-regime sub-exponential Bernstein tail bounds (Gaussian regime for moderate deviations and
   exponential regime for large deviations) and division-free `1 - δ` confidence intervals valid
   for all parameter profiles `ν, α : ι → ℝ≥0`.
5. Concrete non-vacuity witnesses on product Rademacher space and under the standard Laplace law.

All results are proved under standard Lean axioms without introducing additional axioms.

## Main declarations

- `ProbabilityTheory.FiniteConc.bennettFunc`, `bennettFunc_ge_bernstein_rate`,
  `bennettFunc_gt_bernstein_rate`: Bennett rate function and sharp comparison with the Bernstein
  rate.
- `ProbabilityTheory.FiniteConc.bennett_sum_ge`, `bennett_abs_sum_ge`,
  `bennett_sum_ge_zero_variance`: variance-sensitive one-sided, two-sided, and degenerate-variance
  Bennett inequalities.
- `ProbabilityTheory.FiniteConc.bernstein_bounded_sum_ge`, `bernstein_bounded_abs_sum_ge`,
  `bernstein_bounded_confidence_le`, `bernstein_bounded_abs_confidence_le`: bounded Bernstein
  tail bounds and `1 - δ` high-probability bounds.
- `ProbabilityTheory.FiniteConc.HasSubexponentialMGF`: two-parameter `(ν, α)`-sub-exponential MGF
  predicate with full structural API, bridges to sub-Gaussian and two-sided sub-gamma classes,
  independent sum closure (`HasSubexponentialMGF.sum_of_iIndepFun`), sub-Gaussian product and
  square closure (`hasSubexponentialMGF_mul_sub_integral_of_hasSubgaussianMGF`,
  `hasSubexponentialMGF_sq_sub_integral_of_hasSubgaussianMGF`), and bounded / Laplace examples.
- `ProbabilityTheory.FiniteConc.HasSubexponentialMGF.measureReal_ge_le`,
  `HasSubexponentialMGF.measureReal_abs_ge_le`, `bernstein_subexp_sum_ge`,
  `bernstein_subexp_abs_sum_ge`, `bernstein_subexp_confidence_le`,
  `bernstein_subexp_abs_confidence_le`: two-regime sub-exponential Bernstein inequalities and
  `1 - δ` confidence inversions.
- `ProbabilityTheory.FiniteConc.exists_nontrivial_bennett_bernstein_witness`,
  `exists_nontrivial_subexponential_witness`: concrete non-vacuity witnesses.
-/

public section

namespace ProbabilityTheory.FiniteConc

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ### Part 1: Bennett Function and Rate Comparisons -/

/-- The Bennett rate function `h(u) = (1 + u) * log (1 + u) - u`. -/
noncomputable def bennettFunc (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u

/-- Unfolding identity for `bennettFunc`. -/
theorem bennettFunc_def (u : ℝ) :
    bennettFunc u = (1 + u) * Real.log (1 + u) - u := by
  rfl

/-- `bennettFunc` agrees pointwise with `ProbabilityTheory.bennettRate`. -/
theorem bennettFunc_eq_bennettRate (u : ℝ) :
    bennettFunc u = bennettRate u := by
  rw [bennettFunc_def, bennettRate_def]

/-- The Bennett rate function vanishes at zero. -/
@[simp, grind =]
theorem bennettFunc_zero : bennettFunc 0 = 0 := by
  rw [bennettFunc_eq_bennettRate, bennettRate_zero]

/-- The Bennett rate function is nonnegative on `[0, ∞)`. -/
theorem bennettFunc_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bennettFunc u := by
  rw [bennettFunc_eq_bennettRate]
  exact bennettRate_nonneg hu

/-- The Bennett rate function is strictly positive on `(0, ∞)`. -/
theorem bennettFunc_pos {u : ℝ} (hu : 0 < u) : 0 < bennettFunc u := by
  rw [bennettFunc_eq_bennettRate]
  exact bennettRate_pos hu

/-- The Bennett rate dominates the Bernstein quadratic-linear rate on `[0, ∞)`. -/
theorem bennettFunc_ge_bernstein_rate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettFunc u := by
  rw [bennettFunc_eq_bennettRate]
  exact bernstein_rate_le_bennettRate hu

/-- The Bennett rate strictly dominates the Bernstein rate on `(0, ∞)`. -/
theorem bennettFunc_gt_bernstein_rate {u : ℝ} (hu : 0 < u) :
    u ^ 2 / (2 * (1 + u / 3)) < bennettFunc u := by
  rw [bennettFunc_eq_bennettRate]
  exact bernstein_rate_lt_bennettRate hu

/-! ### Part 2: Bennett's Variance-Sensitive Inequality and Bounded Bernstein Bounds -/

section BennettBernstein

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma sum_variance_eq_sum_integral_sq {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0) :
    ∑ i ∈ s, variance (X i) μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
  Finset.sum_congr rfl fun i hi ↦ variance_of_integral_eq_zero (hX i hi) (hmean i hi)

private lemma memLp_two_of_ae_abs_le [IsFiniteMeasure μ] {X : Ω → ℝ} {b : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b) :
    MemLp X 2 μ := by
  refine MemLp.of_bound hX.aestronglyMeasurable b ?_
  filter_upwards [hb] with ω hω
  simpa [Real.norm_eq_abs] using hω

private lemma ae_sum_eq_zero_of_sum_variance_eq_zero {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hV : ∑ i ∈ s, variance (X i) μ = 0) :
    ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
  have hterm : ∀ i ∈ s, X i =ᵐ[μ] 0 := by
    intro i hi
    have hvar0 : variance (X i) μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ variance_nonneg (X j) μ).mp hV i hi
    have hint_sq : ∫ ω, X i ω ^ 2 ∂μ = 0 := by
      rw [← variance_of_integral_eq_zero (hX i hi).aemeasurable (hmean i hi), hvar0]
    have hsq_int : Integrable (fun ω ↦ X i ω ^ 2) μ := (hX i hi).integrable_sq
    have hsq_zero : (fun ω ↦ X i ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (X i ω))
        hsq_int).mp hint_sq
    filter_upwards [hsq_zero] with ω hω
    exact sq_eq_zero_iff.mp hω
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 := (ae_ball_iff s.countable_toSet).mpr hterm
  filter_upwards [hall] with ω hω
  exact Finset.sum_eq_zero hω

/-- One-sided variance-sensitive Bennett inequality for a sum of independent centered random
variables bounded above almost surely by `b > 0`. -/
theorem bennett_sum_ge {X : ι → Ω → ℝ} {s : Finset ι} {b t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hb_pos : 0 < b)
    (hV : 0 < ∑ i ∈ s, variance (X i) μ)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-((∑ i ∈ s, variance (X i) μ) / b ^ 2) *
        bennettFunc (b * t / ∑ i ∈ s, variance (X i) μ)) := by
  have hsum : ∑ i ∈ s, variance (X i) μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
    sum_variance_eq_sum_integral_sq (fun i hi ↦ (hX i hi).aemeasurable) hmean
  rw [bennettFunc_eq_bennettRate, hsum]
  exact h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos (hsum ▸ hV) ht

/-- Two-sided variance-sensitive Bennett inequality for a sum of independent centered random
variables with `|X i| ≤ b` almost surely. -/
theorem bennett_abs_sum_ge {X : ι → Ω → ℝ} {s : Finset ι} {b t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b)
    (hV : 0 < ∑ i ∈ s, variance (X i) μ)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-((∑ i ∈ s, variance (X i) μ) / b ^ 2) *
        bennettFunc (b * t / ∑ i ∈ s, variance (X i) μ)) := by
  have hsum : ∑ i ∈ s, variance (X i) μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
    sum_variance_eq_sum_integral_sq hX hmean
  rw [bennettFunc_eq_bennettRate, hsum]
  exact h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hX hmean hb hb_pos (hsum ▸ hV) ht

/-- Degenerate zero-variance case of Bennett's inequality: if each centered summand has finite
second moment and the total variance vanishes, then every strictly positive upper tail has
measure zero. -/
theorem bennett_sum_ge_zero_variance {X : ι → Ω → ℝ} {s : Finset ι} {t : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hV : ∑ i ∈ s, variance (X i) μ = 0)
    (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} = 0 := by
  have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
    ae_sum_eq_zero_of_sum_variance_eq_zero hX hmean hV
  have hnull : μ {ω | t ≤ ∑ i ∈ s, X i ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hzero
    intro h0
    change ∑ i ∈ s, X i ω = 0 at h0
    change t ≤ ∑ i ∈ s, X i ω at hω
    linarith
  simp [Measure.real, hnull]

/-- One-sided bounded Bernstein inequality for a sum of independent centered random variables
bounded above almost surely by `b > 0`, handling both positive and zero total variance. -/
theorem bernstein_bounded_sum_ge [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι}
    {b t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hb_pos : 0 < b)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * (∑ i ∈ s, variance (X i) μ + b * t / 3))) := by
  have hV_nonneg : 0 ≤ ∑ i ∈ s, variance (X i) μ :=
    Finset.sum_nonneg fun i _ ↦ variance_nonneg (X i) μ
  rcases hV_nonneg.eq_or_lt with hV0 | hV_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · rw [bennett_sum_ge_zero_variance hX hmean hV0.symm ht_pos]
      exact (Real.exp_pos _).le
  · have hben := bennett_sum_ge h_indep hX hmean hb hb_pos hV_pos ht
    rw [bennettFunc_eq_bennettRate] at hben
    exact hben.trans (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hV_pos ht)

/-- Two-sided bounded Bernstein inequality for a sum of independent centered random variables
with `|X i| ≤ b` almost surely, handling both positive and zero total variance. -/
theorem bernstein_bounded_abs_sum_ge [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι}
    {b t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ s, variance (X i) μ + b * t / 3))) := by
  have hV_nonneg : 0 ≤ ∑ i ∈ s, variance (X i) μ :=
    Finset.sum_nonneg fun i _ ↦ variance_nonneg (X i) μ
  rcases hV_nonneg.eq_or_lt with hV0 | hV_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · have h1 : μ.real {ω | (0 : ℝ) ≤ |∑ i ∈ s, X i ω|} ≤ 1 := measureReal_le_one
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith
    · have hMem : ∀ i ∈ s, MemLp (X i) 2 μ :=
        fun i hi ↦ memLp_two_of_ae_abs_le (hX i hi) (hb i hi)
      have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
        ae_sum_eq_zero_of_sum_variance_eq_zero hMem hmean hV0.symm
      have hnull : μ {ω | t ≤ |∑ i ∈ s, X i ω|} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hzero
        intro h0
        change ∑ i ∈ s, X i ω = 0 at h0
        change t ≤ |∑ i ∈ s, X i ω| at hω
        rw [h0, abs_zero] at hω
        linarith
      simp only [Measure.real, hnull, ENNReal.toReal_zero]
      positivity
  · have hben := bennett_abs_sum_ge h_indep hX hmean hb hb_pos hV_pos ht
    rw [bennettFunc_eq_bennettRate] at hben
    exact hben.trans (mul_le_mul_of_nonneg_left
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hV_pos ht) (by norm_num))

/-- One-sided `1 - δ` confidence bound derived from the bounded Bernstein inequality. -/
theorem bernstein_bounded_confidence_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι}
    {b δ : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hb_nonneg : 0 ≤ b)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω | ∑ i ∈ s, X i ω ≤
        √(2 * (∑ i ∈ s, variance (X i) μ) * Real.log (1 / δ)) +
          (b / 3) * Real.log (1 / δ)} := by
  let b' : ℝ≥0 := ⟨b, hb_nonneg⟩
  have hsub : ∀ i ∈ s,
      HasSubGammaMGF (X i) (∫ ω, X i ω ^ 2 ∂μ).toNNReal (b' / 3) μ :=
    fun i hi ↦ hasSubGammaMGF_of_memLp_of_ae_le (hX i hi) (hmean i hi) (hb i hi)
  have hsum : HasSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω)
      (∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ).toNNReal) (b' / 3) μ :=
    (HasSubGammaMGF.sum_of_iIndepFun h_indep hsub).mono le_rfl
      (Finset.sup_le fun _ _ ↦ le_rfl)
  have hV_coe :
      ((∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ).toNNReal : ℝ≥0) : ℝ) = ∑ i ∈ s, variance (X i) μ := by
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← variance_of_integral_eq_zero (hX i hi).aemeasurable (hmean i hi),
      Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have htail := hsum.measureReal_gt_quantile_le hlog
  have hb' : (b' : ℝ) = b := rfl
  rw [hV_coe, NNReal.coe_div, NNReal.coe_ofNat, hb'] at htail
  have hexp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ), one_div, inv_inv]
  rw [hexp] at htail
  set R : ℝ := √(2 * (∑ i ∈ s, variance (X i) μ) * Real.log (1 / δ)) +
    (b / 3) * Real.log (1 / δ)
  have hmeas : NullMeasurableSet {ω | R < ∑ i ∈ s, X i ω} μ :=
    hsum.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hcompl : {ω | ∑ i ∈ s, X i ω ≤ R} = {ω | R < ∑ i ∈ s, X i ω}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  linarith

/-- Two-sided `1 - δ` confidence bound derived from the bounded Bernstein inequality. -/
theorem bernstein_bounded_abs_confidence_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {b δ : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_nonneg : 0 ≤ b)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω | |∑ i ∈ s, X i ω| ≤
        √(2 * (∑ i ∈ s, variance (X i) μ) * Real.log (2 / δ)) +
          (b / 3) * Real.log (2 / δ)} := by
  let b' : ℝ≥0 := ⟨b, hb_nonneg⟩
  have hsub : ∀ i ∈ s,
      HasTwoSidedSubGammaMGF (X i) (∫ ω, X i ω ^ 2 ∂μ).toNNReal (b' / 3) μ :=
    fun i hi ↦ hasTwoSidedSubGammaMGF_of_ae_abs_le (hX i hi) (hmean i hi) (hb i hi)
  have hsum : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, X i ω)
      (∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ).toNNReal) (b' / 3) μ :=
    (HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep hsub).mono le_rfl
      (Finset.sup_le fun _ _ ↦ le_rfl)
  have hV_coe :
      ((∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ).toNNReal : ℝ≥0) : ℝ) = ∑ i ∈ s, variance (X i) μ := by
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← variance_of_integral_eq_zero (hX i hi) (hmean i hi),
      Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hlog : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have htail := hsum.measureReal_abs_gt_quantile_le hlog
  have hb' : (b' : ℝ) = b := rfl
  rw [hV_coe, NNReal.coe_div, NNReal.coe_ofNat, hb'] at htail
  have hexp : 2 * Real.exp (-Real.log (2 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ), inv_div]
    ring
  rw [hexp] at htail
  set R : ℝ := √(2 * (∑ i ∈ s, variance (X i) μ) * Real.log (2 / δ)) +
    (b / 3) * Real.log (2 / δ)
  have hmeas : NullMeasurableSet {ω | R < |∑ i ∈ s, X i ω|} μ :=
    (continuous_abs.measurable.comp_aemeasurable
      hsum.right.aemeasurable).nullMeasurableSet_preimage measurableSet_Ioi
  have hcompl : {ω | |∑ i ∈ s, X i ω| ≤ R} = {ω | R < |∑ i ∈ s, X i ω|}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  linarith

end BennettBernstein

/-! ### Part 3: `(ν, α)`-Sub-Exponential MGF and Full API -/

/-- A real random variable `X` has a `(ν, α)`-sub-exponential moment generating function under `μ`
if `exp (t * X)` is integrable and `mgf X μ t ≤ exp (ν ^ 2 * t ^ 2 / 2)` for every `t : ℝ`
satisfying `α * |t| ≤ 1`. -/
structure HasSubexponentialMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (ν α : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop where
  /-- Exponential moments `exp (t * X)` are integrable whenever `α * |t| ≤ 1`. -/
  integrable_exp_mul : ∀ t : ℝ, (α : ℝ) * |t| ≤ 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ
  /-- The MGF satisfies the quadratic bound `exp (ν ^ 2 * t ^ 2 / 2)` whenever `α * |t| ≤ 1`. -/
  mgf_le : ∀ t : ℝ, (α : ℝ) * |t| ≤ 1 → mgf X μ t ≤ Real.exp ((ν : ℝ) ^ 2 * t ^ 2 / 2)

section SubexponentialAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {ν α ν' α' : ℝ≥0}

/-- Unfolding characterization of `HasSubexponentialMGF`. -/
theorem hasSubexponentialMGF_iff :
    HasSubexponentialMGF X ν α μ ↔
      (∀ t : ℝ, (α : ℝ) * |t| ≤ 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
      ∀ t : ℝ, (α : ℝ) * |t| ≤ 1 → mgf X μ t ≤ Real.exp ((ν : ℝ) ^ 2 * t ^ 2 / 2) :=
  ⟨fun h ↦ ⟨h.integrable_exp_mul, h.mgf_le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Cumulant generating function bound for a `(ν, α)`-sub-exponential random variable. -/
theorem HasSubexponentialMGF.cgf_le (h : HasSubexponentialMGF X ν α μ) {t : ℝ}
    (ht : (α : ℝ) * |t| ≤ 1) :
    cgf X μ t ≤ (ν : ℝ) ^ 2 * t ^ 2 / 2 := by
  rw [cgf]
  rcases eq_or_lt_of_le (mgf_nonneg (X := X) (μ := μ) (t := t)) with h0 | hpos
  · rw [← h0, Real.log_zero]
    positivity
  · exact (Real.log_le_log hpos (h.mgf_le t ht)).trans (by rw [Real.log_exp])

/-- Almost everywhere equal random variables share the same `HasSubexponentialMGF` parameters. -/
theorem HasSubexponentialMGF.congr (h : HasSubexponentialMGF X ν α μ) (hXY : X =ᵐ[μ] Y) :
    HasSubexponentialMGF Y ν α μ where
  integrable_exp_mul t ht := (h.integrable_exp_mul t ht).congr <| by
    filter_upwards [hXY] with ω hω
    rw [hω]
  mgf_le t ht := by
    rw [← mgf_congr hXY]
    exact h.mgf_le t ht

/-- Congruence equivalence for `HasSubexponentialMGF` under almost everywhere equality. -/
theorem hasSubexponentialMGF_congr (hXY : X =ᵐ[μ] Y) :
    HasSubexponentialMGF X ν α μ ↔ HasSubexponentialMGF Y ν α μ :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩

/-- Monotonicity of `HasSubexponentialMGF` in both parameters `ν` and `α`. -/
theorem HasSubexponentialMGF.mono (h : HasSubexponentialMGF X ν α μ)
    (hν : ν ≤ ν') (hα : α ≤ α') :
    HasSubexponentialMGF X ν' α' μ where
  integrable_exp_mul t ht :=
    h.integrable_exp_mul t ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hα)
      (abs_nonneg t)).trans ht)
  mgf_le t ht := by
    have ht' : (α : ℝ) * |t| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hα) (abs_nonneg t)).trans ht
    refine (h.mgf_le t ht').trans (Real.exp_le_exp.mpr ?_)
    have hν' : (ν : ℝ) ≤ (ν' : ℝ) := NNReal.coe_le_coe.mpr hν
    gcongr

/-- Negation preserves `(ν, α)`-sub-exponential parameters. -/
theorem HasSubexponentialMGF.neg (h : HasSubexponentialMGF X ν α μ) :
    HasSubexponentialMGF (-X) ν α μ where
  integrable_exp_mul t ht := by
    have ht' : (α : ℝ) * |-t| ≤ 1 := by simpa [abs_neg] using ht
    simpa [mul_neg, neg_mul] using h.integrable_exp_mul (-t) ht'
  mgf_le t ht := by
    have ht' : (α : ℝ) * |-t| ≤ 1 := by simpa [abs_neg] using ht
    rw [mgf_neg]
    simpa [neg_sq] using h.mgf_le (-t) ht'

/-- Scaling `X` by `r : ℝ` scales both sub-exponential parameters by `‖r‖₊`. -/
theorem HasSubexponentialMGF.const_mul (h : HasSubexponentialMGF X ν α μ) (r : ℝ) :
    HasSubexponentialMGF (fun ω ↦ r * X ω) (‖r‖₊ * ν) (‖r‖₊ * α) μ where
  integrable_exp_mul t ht := by
    have ht' : (α : ℝ) * |t * r| ≤ 1 := by
      rw [abs_mul]
      have : (α : ℝ) * (|t| * |r|) = ((‖r‖₊ * α : ℝ≥0) : ℝ) * |t| := by
        simp [NNReal.coe_mul, Real.norm_eq_abs]
        ring
      linarith
    simpa [mul_assoc, mul_left_comm] using h.integrable_exp_mul (t * r) ht'
  mgf_le t ht := by
    have ht' : (α : ℝ) * |t * r| ≤ 1 := by
      rw [abs_mul]
      have : (α : ℝ) * (|t| * |r|) = ((‖r‖₊ * α : ℝ≥0) : ℝ) * |t| := by
        simp [NNReal.coe_mul, Real.norm_eq_abs]
        ring
      linarith
    have hmgf : mgf (fun ω ↦ r * X ω) μ t = mgf X μ (t * r) := by
      simp [mgf, mul_assoc, mul_left_comm]
    rw [hmgf]
    refine (h.mgf_le (t * r) ht').trans_eq ?_
    congr 1
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]
    ring

/-- The constant zero function is `(0, 0)`-sub-exponential under any zero or probability measure. -/
theorem HasSubexponentialMGF.fun_zero [IsZeroOrProbabilityMeasure μ] :
    HasSubexponentialMGF (fun _ : Ω ↦ (0 : ℝ)) 0 0 μ where
  integrable_exp_mul _ _ := by simp
  mgf_le t _ := by
    change mgf (0 : Ω → ℝ) μ t ≤ Real.exp ((0 : ℝ≥0) ^ 2 * t ^ 2 / 2)
    rw [mgf_zero_fun]
    simp [measureReal_le_one]

/-- The zero random variable `0` is `(0, 0)`-sub-exponential under any zero or probability
measure. -/
theorem HasSubexponentialMGF.zero [IsZeroOrProbabilityMeasure μ] :
    HasSubexponentialMGF (0 : Ω → ℝ) 0 0 μ :=
  HasSubexponentialMGF.fun_zero (μ := μ)

/-- Every random variable is `(ν, α)`-sub-exponential under the zero measure. -/
theorem HasSubexponentialMGF.zero_measure :
    HasSubexponentialMGF X ν α (0 : Measure Ω) where
  integrable_exp_mul _ _ := integrable_zero_measure
  mgf_le _ _ := by
    simp only [mgf_zero_measure]
    exact (Real.exp_pos _).le

/-- Pulling back a `(ν, α)`-sub-exponential random variable along a measurable map preserves the
parameters. -/
theorem HasSubexponentialMGF.of_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {νm : Measure Ω'}
    {T : Ω' → Ω} (hT : AEMeasurable T νm) (h : HasSubexponentialMGF X ν α (νm.map T)) :
    HasSubexponentialMGF (X ∘ T) ν α νm where
  integrable_exp_mul t ht := by
    have hint := h.integrable_exp_mul t ht
    exact (integrable_map_measure hint.aestronglyMeasurable hT).mp hint
  mgf_le t ht := by
    have hint := h.integrable_exp_mul t ht
    rw [← mgf_map hT hint.aestronglyMeasurable]
    exact h.mgf_le t ht

/-- A random variable is `(ν, α)`-sub-exponential if and only if `id` is `(ν, α)`-sub-exponential
under its pushforward law `μ.map X`. -/
theorem HasSubexponentialMGF.id_map_iff (hX : AEMeasurable X μ) :
    HasSubexponentialMGF id ν α (μ.map X) ↔ HasSubexponentialMGF X ν α μ := by
  refine ⟨fun h ↦ h.of_map (X := id) hX, fun h ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · exact (integrable_map_measure
      (Real.measurable_exp.comp (measurable_id.const_mul t)).aestronglyMeasurable hX).mpr
      (h.integrable_exp_mul t ht)
  · rw [mgf_id_map hX]
    exact h.mgf_le t ht

/-- Every `(ν, α)`-sub-exponential random variable has a two-sided sub-gamma MGF with variance
proxy `ν ^ 2` and scale parameter `α`. -/
theorem HasSubexponentialMGF.hasTwoSidedSubGammaMGF (h : HasSubexponentialMGF X ν α μ) :
    HasTwoSidedSubGammaMGF X (ν ^ 2) α μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t ht ↦ h.integrable_exp_mul t ht.le, fun t ht ↦ ?_⟩
  refine (h.mgf_le t ht.le).trans (Real.exp_le_exp.mpr ?_)
  have h1 : 0 < 1 - (α : ℝ) * |t| := sub_pos.mpr ht
  have h2 : 1 - (α : ℝ) * |t| ≤ 1 := sub_le_self 1 (by positivity)
  rw [NNReal.coe_pow]
  have hnum : 0 ≤ (ν : ℝ) ^ 2 * t ^ 2 := by positivity
  exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith)

/-- Every two-sided `(v, c)`-sub-gamma random variable is `(√(2v), 2c)`-sub-exponential. -/
theorem hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF X v c μ) :
    HasSubexponentialMGF X (2 * v).sqrt (2 * c) μ where
  integrable_exp_mul t ht := by
    have hct : (c : ℝ) * |t| < 1 := by
      have : 2 * ((c : ℝ) * |t|) ≤ 1 := by
        simpa [NNReal.coe_mul, mul_assoc] using ht
      linarith
    exact h.integrable_exp_mul hct
  mgf_le t ht := by
    have h2ct : 2 * ((c : ℝ) * |t|) ≤ 1 := by
      simpa [NNReal.coe_mul, mul_assoc] using ht
    have hct : (c : ℝ) * |t| < 1 := by linarith
    refine (h.mgf_le hct).trans (Real.exp_le_exp.mpr ?_)
    have hden : (1 : ℝ) ≤ 2 * (1 - (c : ℝ) * |t|) := by linarith
    have hsq : (((2 * v).sqrt : ℝ≥0) : ℝ) ^ 2 = 2 * (v : ℝ) := by
      norm_cast
      exact NNReal.sq_sqrt (2 * v)
    rw [hsq]
    have hnum : 0 ≤ (v : ℝ) * t ^ 2 := by positivity
    calc
      (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))
          ≤ (v : ℝ) * t ^ 2 / 1 := div_le_div_of_nonneg_left hnum one_pos hden
      _ = 2 * (v : ℝ) * t ^ 2 / 2 := by ring

/-- Every `c`-sub-Gaussian random variable is `(√c, 0)`-sub-exponential. -/
theorem hasSubexponentialMGF_of_hasSubgaussianMGF {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    HasSubexponentialMGF X c.sqrt 0 μ where
  integrable_exp_mul t _ := h.integrable_exp_mul t
  mgf_le t _ := by
    have hsq : ((c.sqrt : ℝ≥0) : ℝ) ^ 2 = (c : ℝ) := by
      norm_cast
      exact NNReal.sq_sqrt c
    rw [hsq]
    exact h.mgf_le t

/-- Having `(ν, 0)`-sub-exponential MGF is equivalent to having `ν ^ 2`-sub-Gaussian MGF. -/
@[simp, grind =]
theorem hasSubexponentialMGF_zero_right_iff :
    HasSubexponentialMGF X ν 0 μ ↔ HasSubgaussianMGF X (ν ^ 2) μ := by
  constructor
  · intro h
    refine ⟨fun t ↦ h.integrable_exp_mul t (by simp), fun t ↦ ?_⟩
    simpa [NNReal.coe_pow] using h.mgf_le t (by simp)
  · intro h
    refine ⟨fun t _ ↦ h.integrable_exp_mul t, fun t _ ↦ ?_⟩
    simpa [NNReal.coe_pow] using h.mgf_le t

/-- A measure supporting a `(ν, α)`-sub-exponential random variable is finite. -/
theorem HasSubexponentialMGF.isFiniteMeasure (h : HasSubexponentialMGF X ν α μ) :
    IsFiniteMeasure μ :=
  h.hasTwoSidedSubGammaMGF.right.isFiniteMeasure

/-- A measure supporting a `(ν, α)`-sub-exponential random variable has total mass at most `1`. -/
theorem HasSubexponentialMGF.measure_univ_le_one (h : HasSubexponentialMGF X ν α μ) :
    μ Set.univ ≤ 1 :=
  h.hasTwoSidedSubGammaMGF.right.measure_univ_le_one

/-- A `(ν, α)`-sub-exponential random variable is almost everywhere measurable. -/
theorem HasSubexponentialMGF.aemeasurable (h : HasSubexponentialMGF X ν α μ) :
    AEMeasurable X μ :=
  h.hasTwoSidedSubGammaMGF.right.aemeasurable

/-- A `(ν, α)`-sub-exponential random variable is almost everywhere strongly measurable. -/
theorem HasSubexponentialMGF.aestronglyMeasurable (h : HasSubexponentialMGF X ν α μ) :
    AEStronglyMeasurable X μ :=
  h.hasTwoSidedSubGammaMGF.right.aestronglyMeasurable

/-- A `(ν, α)`-sub-exponential random variable belongs to `L^p` for every finite `p : ℝ≥0`. -/
theorem HasSubexponentialMGF.memLp (h : HasSubexponentialMGF X ν α μ) (p : ℝ≥0) :
    MemLp X p μ :=
  h.hasTwoSidedSubGammaMGF.memLp p

/-- A `(ν, α)`-sub-exponential random variable is integrable. -/
theorem HasSubexponentialMGF.integrable (h : HasSubexponentialMGF X ν α μ) :
    Integrable X μ :=
  h.hasTwoSidedSubGammaMGF.integrable

/-- Under a probability measure, every `(ν, α)`-sub-exponential random variable has mean zero. -/
theorem HasSubexponentialMGF.integral_eq_zero [IsProbabilityMeasure μ]
    (h : HasSubexponentialMGF X ν α μ) :
    μ[X] = 0 :=
  h.hasTwoSidedSubGammaMGF.integral_eq_zero

/-- The sum of two independent sub-exponential random variables is sub-exponential with parameters
`(√(νX ^ 2 + νY ^ 2), max αX αY)`. -/
theorem HasSubexponentialMGF.add_of_indepFun {νX αX νY αY : ℝ≥0}
    (hX : HasSubexponentialMGF X νX αX μ) (hY : HasSubexponentialMGF Y νY αY μ)
    (hindep : X ⟂ᵢ[μ] Y) :
    HasSubexponentialMGF (fun ω ↦ X ω + Y ω) (νX ^ 2 + νY ^ 2).sqrt (max αX αY) μ where
  integrable_exp_mul t ht := by
    have htX : (αX : ℝ) * |t| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left αX αY))
        (abs_nonneg t)).trans ht
    have htY : (αY : ℝ) * |t| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right αX αY))
        (abs_nonneg t)).trans ht
    have hind_exp : (fun ω ↦ Real.exp (t * X ω)) ⟂ᵢ[μ] (fun ω ↦ Real.exp (t * Y ω)) :=
      hindep.comp (Real.measurable_exp.comp (measurable_id.const_mul t))
        (Real.measurable_exp.comp (measurable_id.const_mul t))
    have hmul : Integrable ((fun ω ↦ Real.exp (t * X ω)) * (fun ω ↦ Real.exp (t * Y ω))) μ :=
      hind_exp.integrable_mul (hX.integrable_exp_mul t htX) (hY.integrable_exp_mul t htY)
    refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    change Real.exp (t * X ω) * Real.exp (t * Y ω) = Real.exp (t * (X ω + Y ω))
    rw [mul_add, Real.exp_add]
  mgf_le t ht := by
    have htX : (αX : ℝ) * |t| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left αX αY))
        (abs_nonneg t)).trans ht
    have htY : (αY : ℝ) * |t| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right αX αY))
        (abs_nonneg t)).trans ht
    have hmgf : mgf (fun ω ↦ X ω + Y ω) μ t = mgf X μ t * mgf Y μ t :=
      hindep.mgf_add (hX.integrable_exp_mul t htX).aestronglyMeasurable
        (hY.integrable_exp_mul t htY).aestronglyMeasurable
    rw [hmgf]
    have hprod :
        mgf X μ t * mgf Y μ t ≤
          Real.exp ((νX : ℝ) ^ 2 * t ^ 2 / 2) * Real.exp ((νY : ℝ) ^ 2 * t ^ 2 / 2) :=
      mul_le_mul (hX.mgf_le t htX) (hY.mgf_le t htY) mgf_nonneg (Real.exp_pos _).le
    refine hprod.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    have hsq : (((νX ^ 2 + νY ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = (νX : ℝ) ^ 2 + (νY : ℝ) ^ 2 := by
      norm_cast
      exact NNReal.sq_sqrt (νX ^ 2 + νY ^ 2)
    rw [hsq]
    ring

/-- A finite sum of independent `(ν i, α i)`-sub-exponential random variables is sub-exponential
with parameters `(√(∑ i ∈ s, ν i ^ 2), s.sup α)`. -/
theorem HasSubexponentialMGF.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν α : ι → ℝ≥0} {s : Finset ι}
    (hX : ∀ i ∈ s, HasSubexponentialMGF (X i) (ν i) (α i) μ) :
    HasSubexponentialMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, ν i ^ 2).sqrt (s.sup α) μ := by
  classical
  let Y : s → Ω → ℝ := fun i ↦ X i.1
  have hY_indep : iIndepFun Y μ := h_indep.precomp Subtype.val_injective
  have hY_meas : ∀ i : s, AEMeasurable (Y i) μ := fun i ↦ (hX i.1 i.2).aemeasurable
  have haux : ∀ t : Finset s,
      HasSubexponentialMGF (fun ω ↦ ∑ i ∈ t, Y i ω)
        (∑ i ∈ t, ν i.1 ^ 2).sqrt (t.sup fun i ↦ α i.1) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp
    | @insert a t ha ih =>
      have hYa : HasSubexponentialMGF (Y a) (ν a.1) (α a.1) μ := hX a.1 a.2
      have hind : (Y a) ⟂ᵢ[μ] (fun ω ↦ ∑ i ∈ t, Y i ω) := by
        have h1 := (hY_indep.indepFun_finsetSum_of_notMem₀ hY_meas ha).symm
        have hsum_eq : (∑ j ∈ t, Y j) = fun ω ↦ ∑ j ∈ t, Y j ω := by
          ext ω
          exact Finset.sum_apply ω t Y
        rwa [hsum_eq] at h1
      have hadd := hYa.add_of_indepFun ih hind
      have hfun : (fun ω ↦ ∑ i ∈ insert a t, Y i ω) = fun ω ↦ Y a ω + ∑ i ∈ t, Y i ω := by
        ext ω
        exact Finset.sum_insert ha
      have hν : (ν a.1 ^ 2 + ((∑ i ∈ t, ν i.1 ^ 2).sqrt) ^ 2).sqrt =
          (∑ i ∈ insert a t, ν i.1 ^ 2).sqrt := by
        rw [NNReal.sq_sqrt, Finset.sum_insert ha]
      have hα : max (α a.1) (t.sup fun i ↦ α i.1) = (insert a t).sup (fun i ↦ α i.1) := by
        rw [Finset.sup_insert]
      rw [hfun, ← hν, ← hα]
      exact hadd
  have huniv := haux Finset.univ
  have hfun_eq : (fun ω ↦ ∑ i ∈ (Finset.univ : Finset s), Y i ω) = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω
    exact Finset.sum_coe_sort s (fun i ↦ X i ω)
  have hν_eq : ∑ i ∈ (Finset.univ : Finset s), ν i.1 ^ 2 = ∑ i ∈ s, ν i ^ 2 :=
    Finset.sum_coe_sort s (fun i ↦ ν i ^ 2)
  have hα_eq : (Finset.univ : Finset s).sup (fun i ↦ α i.1) = s.sup α := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun i _ ↦ Finset.le_sup i.2
    · exact Finset.sup_le fun i hi ↦ Finset.le_sup (f := fun j : s ↦ α j.1)
        (Finset.mem_univ ⟨i, hi⟩)
  rwa [hfun_eq, hν_eq, hα_eq] at huniv

/-- The centered product `X * Y - E[X * Y]` of two sub-Gaussian random variables (not assumed
independent) is sub-exponential with parameters `(16 * √(cX * cY), 8 * √(cX * cY))`. -/
theorem hasSubexponentialMGF_mul_sub_integral_of_hasSubgaussianMGF [IsProbabilityMeasure μ]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ) (hY : HasSubgaussianMGF Y cY μ) :
    HasSubexponentialMGF (fun ω ↦ X ω * Y ω - μ[fun ω ↦ X ω * Y ω])
      (16 * (cX * cY).sqrt) (8 * (cX * cY).sqrt) μ := by
  by_cases hcX : cX = 0
  · subst hcX
    have hX0 : X =ᵐ[μ] 0 := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hXY0 : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 := by
      filter_upwards [hX0] with ω hω
      simp [hω]
    have hint0 : μ[fun ω ↦ X ω * Y ω] = 0 := by
      rw [integral_congr_ae hXY0]
      simp
    have hsub0 : (fun ω ↦ X ω * Y ω - μ[fun ω ↦ X ω * Y ω]) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hXY0] with ω hω
      simp [hω, hint0]
    simpa using (HasSubexponentialMGF.fun_zero (Ω := Ω) (μ := μ)).congr hsub0.symm
  · by_cases hcY : cY = 0
    · subst hcY
      have hY0 : Y =ᵐ[μ] 0 := hY.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hXY0 : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 := by
        filter_upwards [hY0] with ω hω
        simp [hω]
      have hint0 : μ[fun ω ↦ X ω * Y ω] = 0 := by
        rw [integral_congr_ae hXY0]
        simp
      have hsub0 : (fun ω ↦ X ω * Y ω - μ[fun ω ↦ X ω * Y ω]) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hXY0] with ω hω
        simp [hω, hint0]
      simpa using (HasSubexponentialMGF.fun_zero (Ω := Ω) (μ := μ)).congr hsub0.symm
    · have hcX_pos : 0 < cX := pos_iff_ne_zero.mpr hcX
      have hcY_pos : 0 < cY := pos_iff_ne_zero.mpr hcY
      have hwX : HasSubWeibullTail X μ 2 √(2 * (cX : ℝ)) 2 := hX.hasSubWeibullTail hcX_pos
      have hwY : HasSubWeibullTail Y μ 2 √(2 * (cY : ℝ)) 2 := hY.hasSubWeibullTail hcY_pos
      have hwXY := hwX.mul hwY
      have hmom := hwXY.hasBernsteinMomentBound_sub_mean
        (hX.aemeasurable.mul hY.aemeasurable) (by norm_num)
      have hint_XY : Integrable (fun ω ↦ X ω * Y ω) μ :=
        hwXY.integrable (hX.aemeasurable.mul hY.aemeasurable)
      have hmean_sub : μ[fun ω ↦ X ω * Y ω - μ[fun ω ↦ X ω * Y ω]] = 0 := by
        rw [integral_sub hint_XY (integrable_const _)]
        simp [integral_const]
      have hsubG : HasTwoSidedSubGammaMGF (fun ω ↦ X ω * Y ω - μ[fun ω ↦ X ω * Y ω])
          (8 * (2 + 2) * (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ))) ^ 2).toNNReal
          (2 * (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ)))).toNNReal μ :=
        hmom.hasTwoSidedSubGammaMGF
          ((hX.aemeasurable.mul hY.aemeasurable).sub aemeasurable_const) hmean_sub
      have hse := hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF hsubG
      have hK_sq : (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ))) ^ 2 = 4 * ((cX : ℝ) * (cY : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hν_eq :
          ((2 : ℝ≥0) * (8 * (2 + 2) * (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ))) ^ 2).toNNReal).sqrt =
            16 * (cX * cY).sqrt := by
        rw [NNReal.sqrt_eq_iff_eq_sq]
        apply NNReal.eq
        push_cast
        rw [Real.coe_toNNReal _ (by positivity), hK_sq, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hα_eq :
          (2 : ℝ≥0) * (2 * (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ)))).toNNReal =
            8 * (cX * cY).sqrt := by
        apply NNReal.eq
        have hsq :
            (((2 : ℝ≥0) * (2 * (√(2 * (cX : ℝ)) * √(2 * (cY : ℝ)))).toNNReal : ℝ≥0) : ℝ) ^ 2 =
              ((8 * (cX * cY).sqrt : ℝ≥0) : ℝ) ^ 2 := by
          push_cast
          rw [Real.coe_toNNReal _ (by positivity), mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          ring
        exact (sq_eq_sq₀ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp hsq
      rwa [hν_eq, hα_eq] at hse

/-- The product `X * Y` of two independent sub-Gaussian random variables is centered and
sub-exponential with parameters `(16 * √(cX * cY), 8 * √(cX * cY))`. -/
theorem hasSubexponentialMGF_mul_of_hasSubgaussianMGF_of_indepFun [IsProbabilityMeasure μ]
    {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ) (hY : HasSubgaussianMGF Y cY μ)
    (hindep : X ⟂ᵢ[μ] Y) :
    HasSubexponentialMGF (fun ω ↦ X ω * Y ω)
      (16 * (cX * cY).sqrt) (8 * (cX * cY).sqrt) μ := by
  have hmean_prod : μ[fun ω ↦ X ω * Y ω] = 0 := by
    rw [hindep.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable,
      hX.hasTwoSidedSubGammaMGF.integral_eq_zero, zero_mul]
  have hsub := hasSubexponentialMGF_mul_sub_integral_of_hasSubgaussianMGF hX hY
  simpa [hmean_prod] using hsub

/-- The centered square `X ^ 2 - E[X ^ 2]` of a `c`-sub-Gaussian random variable is
`(16 * c, 8 * c)`-sub-exponential. -/
theorem hasSubexponentialMGF_sq_sub_integral_of_hasSubgaussianMGF [IsProbabilityMeasure μ]
    {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    HasSubexponentialMGF (fun ω ↦ X ω ^ 2 - μ[fun ω ↦ X ω ^ 2]) (16 * c) (8 * c) μ := by
  have h := hasSubexponentialMGF_mul_sub_integral_of_hasSubgaussianMGF hX hX
  rw [NNReal.sqrt_mul_self] at h
  simpa [sq] using h

/-- A centered random variable satisfying `|X| ≤ b` almost surely is sub-exponential with
parameters `(√(2 * Var(X)), 2 * b / 3)`. -/
theorem hasSubexponentialMGF_of_ae_abs_le [IsProbabilityMeasure μ] {b : ℝ≥0}
    (hX : AEMeasurable X μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ (b : ℝ)) :
    HasSubexponentialMGF X (2 * (variance X μ).toNNReal).sqrt (2 * b / 3) μ := by
  have hsubG := hasTwoSidedSubGammaMGF_of_ae_abs_le hX hmean hb
  rw [← variance_of_integral_eq_zero hX hmean] at hsubG
  have hse := hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF hsubG
  rwa [← mul_div_assoc] at hse

/-- Under `TauCeti.Probability.laplaceMeasure m b` with `0 < b`, the centered identity
`x ↦ x - m` is `(2 * b, 2 * b)`-sub-exponential. -/
theorem hasSubexponentialMGF_sub_laplaceMeasure (m : ℝ) {b : ℝ≥0} (hb : 0 < b) :
    HasSubexponentialMGF (fun x : ℝ ↦ x - m) (2 * b) (2 * b)
      (TauCeti.Probability.laplaceMeasure m b) := by
  have hsubG := hasTwoSidedSubGammaMGF_sub_laplaceMeasure m hb
  have hse := hasSubexponentialMGF_of_hasTwoSidedSubGammaMGF hsubG
  have hν : (2 * (2 * b ^ 2)).sqrt = 2 * b := NNReal.sqrt_eq_iff_eq_sq.mpr (by ring)
  rwa [hν] at hse

end SubexponentialAPI

/-! ### Part 4: Sub-Exponential Bernstein Two-Regime Tail Bounds and Confidence Intervals -/

section SubexponentialTail

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {ν α : ℝ≥0}

private lemma HasSubexponentialMGF.chernoff_le (h : HasSubexponentialMGF X ν α μ)
    {lam t : ℝ} (hlam : 0 ≤ lam) (hα : (α : ℝ) * lam ≤ 1) :
    μ.real {ω | t ≤ X ω} ≤ Real.exp (-lam * t + (ν : ℝ) ^ 2 * lam ^ 2 / 2) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have hα' : (α : ℝ) * |lam| ≤ 1 := by rwa [abs_of_nonneg hlam]
  have hint := h.integrable_exp_mul lam hα'
  have hmarkov :
      Real.exp (lam * t) * μ.real {ω | t ≤ X ω} ≤ ∫ ω, Real.exp (lam * X ω) ∂μ := by
    have hsub : {ω | t ≤ X ω} ⊆ {ω | Real.exp (lam * t) ≤ Real.exp (lam * X ω)} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
    calc
      Real.exp (lam * t) * μ.real {ω | t ≤ X ω}
          ≤ Real.exp (lam * t) * μ.real {ω | Real.exp (lam * t) ≤ Real.exp (lam * X ω)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ ω, Real.exp (lam * X ω) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          hint (Real.exp (lam * t))
  have hmgf : ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp ((ν : ℝ) ^ 2 * lam ^ 2 / 2) :=
    h.mgf_le lam hα'
  have h1 : Real.exp (lam * t) * μ.real {ω | t ≤ X ω} ≤
      Real.exp ((ν : ℝ) ^ 2 * lam ^ 2 / 2) := hmarkov.trans hmgf
  calc
    μ.real {ω | t ≤ X ω}
        = Real.exp (-(lam * t)) * (Real.exp (lam * t) * μ.real {ω | t ≤ X ω}) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(lam * t)) * Real.exp ((ν : ℝ) ^ 2 * lam ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-lam * t + (ν : ℝ) ^ 2 * lam ^ 2 / 2) := by
      rw [← Real.exp_add, neg_mul]

/-- One-sided two-regime sub-exponential Bernstein tail bound: Gaussian decay for
`t ≤ ν ^ 2 / α` and exponential decay for `t ≥ ν ^ 2 / α`. -/
theorem HasSubexponentialMGF.measureReal_ge_le (h : HasSubexponentialMGF X ν α μ)
    (hν : 0 < ν) (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω} ≤
      Real.exp (-min (t ^ 2 / (2 * (ν : ℝ) ^ 2)) (t / (2 * (α : ℝ)))) := by
  have hν' : (0 : ℝ) < (ν : ℝ) := NNReal.coe_pos.mpr hν
  have hα' : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  by_cases hreg : t ≤ (ν : ℝ) ^ 2 / (α : ℝ)
  · have hlam0 : 0 ≤ t / (ν : ℝ) ^ 2 := by positivity
    have hlamα : (α : ℝ) * (t / (ν : ℝ) ^ 2) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      exact (le_div_iff₀ hα').mp hreg |> fun h1 ↦ by linarith
    have hmin :
        min (t ^ 2 / (2 * (ν : ℝ) ^ 2)) (t / (2 * (α : ℝ))) = t ^ 2 / (2 * (ν : ℝ) ^ 2) := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : t * (α : ℝ) ≤ (ν : ℝ) ^ 2 := (le_div_iff₀ hα').mp hreg
      nlinarith
    rw [hmin]
    refine (h.chernoff_le hlam0 hlamα).trans_eq ?_
    congr 1
    field_simp
    ring
  · push Not at hreg
    have hlam0 : 0 ≤ 1 / (α : ℝ) := by positivity
    have hlamα : (α : ℝ) * (1 / (α : ℝ)) ≤ 1 := by
      rw [mul_one_div_cancel hα'.ne']
    have hmin :
        min (t ^ 2 / (2 * (ν : ℝ) ^ 2)) (t / (2 * (α : ℝ))) = t / (2 * (α : ℝ)) := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (ν : ℝ) ^ 2 < t * (α : ℝ) := (div_lt_iff₀ hα').mp hreg
      nlinarith
    rw [hmin]
    refine (h.chernoff_le hlam0 hlamα).trans (Real.exp_le_exp.mpr ?_)
    have h1 : (ν : ℝ) ^ 2 < t * (α : ℝ) := (div_lt_iff₀ hα').mp hreg
    have h2 : (ν : ℝ) ^ 2 / (2 * (α : ℝ) ^ 2) ≤ t / (2 * (α : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have heq : -(1 / (α : ℝ)) * t + (ν : ℝ) ^ 2 * (1 / (α : ℝ)) ^ 2 / 2 =
        -t / (α : ℝ) + (ν : ℝ) ^ 2 / (2 * (α : ℝ) ^ 2) := by
      field_simp
    rw [heq]
    have hhalf : -t / (α : ℝ) + t / (2 * (α : ℝ)) = -(t / (2 * (α : ℝ))) := by
      field_simp
      ring
    linarith

/-- Two-sided two-regime sub-exponential Bernstein tail bound. -/
theorem HasSubexponentialMGF.measureReal_abs_ge_le (h : HasSubexponentialMGF X ν α μ)
    (hν : 0 < ν) (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (2 * (ν : ℝ) ^ 2)) (t / (2 * (α : ℝ)))) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := by
    intro ω hω
    rcases le_or_gt 0 (X ω) with h0 | h0
    · left
      simpa [abs_of_nonneg h0] using hω
    · right
      simpa [abs_of_neg h0] using hω
  have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hpos := h.measureReal_ge_le hν hα ht
  have hneg := h.neg.measureReal_ge_le hν hα ht
  linarith

/-- Pure sub-Gaussian boundary case `α = 0` of the sub-exponential tail bound. -/
theorem HasSubexponentialMGF.measureReal_ge_le_of_zero_right (h : HasSubexponentialMGF X ν 0 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (ν : ℝ) ^ 2)) := by
  have hG := hasSubexponentialMGF_zero_right_iff.mp h
  simpa [NNReal.coe_pow] using hG.measure_ge_le ht

/-- Pure exponential boundary case `ν = 0, α > 0` of the sub-exponential tail bound. -/
theorem HasSubexponentialMGF.measureReal_ge_le_of_zero_left (h : HasSubexponentialMGF X 0 α μ)
    (hα : 0 < α) {t : ℝ} :
    μ.real {ω | t ≤ X ω} ≤ Real.exp (-t / (α : ℝ)) := by
  have hα' : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hlam0 : 0 ≤ 1 / (α : ℝ) := by positivity
  have hlamα : (α : ℝ) * (1 / (α : ℝ)) ≤ 1 := by
    rw [mul_one_div_cancel hα'.ne']
  refine (h.chernoff_le hlam0 hlamα).trans_eq ?_
  congr 1
  simp only [NNReal.coe_zero, zero_pow two_ne_zero, zero_mul, zero_div, add_zero]
  ring

private lemma HasSubexponentialMGF.measureReal_gt_max_le (h : HasSubexponentialMGF X ν α μ)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | max √(2 * (ν : ℝ) ^ 2 * u) (2 * (α : ℝ) * u) < X ω} ≤ Real.exp (-u) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  set R : ℝ := max √(2 * (ν : ℝ) ^ 2 * u) (2 * (α : ℝ) * u)
  have hR_nonneg : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hmono : μ.real {ω | R < X ω} ≤ μ.real {ω | R ≤ X ω} :=
    measureReal_mono fun _ (hω : R < X _) ↦ le_of_lt hω
  rcases eq_zero_or_pos ν with rfl | hν_pos
  · rcases eq_zero_or_pos α with rfl | hα_pos
    · have hG : HasSubgaussianMGF X 0 μ := by
        simpa using hasSubexponentialMGF_zero_right_iff.mp h
      have hX0 : X =ᵐ[μ] 0 := hG.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hnull : μ {ω | R < X ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hX0
        intro h0
        change X ω = 0 at h0
        change R < X ω at hω
        linarith
      simp only [Measure.real, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · refine hmono.trans ((h.measureReal_ge_le_of_zero_left hα_pos).trans ?_)
      refine Real.exp_le_exp.mpr ?_
      have hR2 : 2 * (α : ℝ) * u ≤ R := le_max_right _ _
      have hα' : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα_pos
      have hdiv : 2 * u ≤ R / (α : ℝ) := by
        rw [le_div_iff₀ hα']
        linarith
      linarith [show -R / (α : ℝ) = -(R / (α : ℝ)) from neg_div _ _]
  · rcases eq_zero_or_pos α with rfl | hα_pos
    · refine hmono.trans ((h.measureReal_ge_le_of_zero_right hR_nonneg).trans ?_)
      refine Real.exp_le_exp.mpr ?_
      have hR1 : √(2 * (ν : ℝ) ^ 2 * u) ≤ R := le_max_left _ _
      have hsq : 2 * (ν : ℝ) ^ 2 * u ≤ R ^ 2 := by
        have h1 : √(2 * (ν : ℝ) ^ 2 * u) ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hν' : (0 : ℝ) < (ν : ℝ) := NNReal.coe_pos.mpr hν_pos
      have hdiv : u ≤ R ^ 2 / (2 * (ν : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [show -R ^ 2 / (2 * (ν : ℝ) ^ 2) = -(R ^ 2 / (2 * (ν : ℝ) ^ 2)) from neg_div _ _]
    · refine hmono.trans ((h.measureReal_ge_le hν_pos hα_pos hR_nonneg).trans ?_)
      refine Real.exp_le_exp.mpr (neg_le_neg (le_min ?_ ?_))
      · have hR1 : √(2 * (ν : ℝ) ^ 2 * u) ≤ R := le_max_left _ _
        have hsq : 2 * (ν : ℝ) ^ 2 * u ≤ R ^ 2 := by
          have h1 : √(2 * (ν : ℝ) ^ 2 * u) ^ 2 ≤ R ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1 2
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hν' : (0 : ℝ) < (ν : ℝ) := NNReal.coe_pos.mpr hν_pos
        rw [le_div_iff₀ (by positivity)]
        linarith
      · have hR2 : 2 * (α : ℝ) * u ≤ R := le_max_right _ _
        have hα' : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα_pos
        rw [le_div_iff₀ (by positivity)]
        linarith

private lemma coe_sq_sqrt_sum_sq {ν : ι → ℝ≥0} {s : Finset ι} :
    (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = ∑ i ∈ s, (ν i : ℝ) ^ 2 := by
  rw [← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ NNReal.coe_pow (ν i) 2

/-- One-sided two-regime Bernstein inequality for a sum of independent sub-exponential random
variables. -/
theorem bernstein_subexp_sum_ge [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {ν α : ι → ℝ≥0}
    {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, HasSubexponentialMGF (X i) (ν i) (α i) μ)
    (hν : 0 < ∑ i ∈ s, (ν i : ℝ) ^ 2)
    (hα : 0 < s.sup α)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-min (t ^ 2 / (2 * ∑ i ∈ s, (ν i : ℝ) ^ 2))
        (t / (2 * ((s.sup α : ℝ≥0) : ℝ)))) := by
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun h_indep hX
  have hsq : (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = ∑ i ∈ s, (ν i : ℝ) ^ 2 :=
    coe_sq_sqrt_sum_sq
  have hν_pos : 0 < (∑ i ∈ s, ν i ^ 2).sqrt := by
    rw [← NNReal.coe_pos]
    have hsq_pos : 0 < (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 := hsq.symm ▸ hν
    exact lt_of_le_of_ne (NNReal.coe_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have h := hsum.measureReal_ge_le hν_pos hα ht
  rwa [hsq] at h

/-- Two-sided two-regime Bernstein inequality for a sum of independent sub-exponential random
variables. -/
theorem bernstein_subexp_abs_sum_ge [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {ν α : ι → ℝ≥0}
    {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, HasSubexponentialMGF (X i) (ν i) (α i) μ)
    (hν : 0 < ∑ i ∈ s, (ν i : ℝ) ^ 2)
    (hα : 0 < s.sup α)
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (2 * ∑ i ∈ s, (ν i : ℝ) ^ 2))
        (t / (2 * ((s.sup α : ℝ≥0) : ℝ)))) := by
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun h_indep hX
  have hsq : (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = ∑ i ∈ s, (ν i : ℝ) ^ 2 :=
    coe_sq_sqrt_sum_sq
  have hν_pos : 0 < (∑ i ∈ s, ν i ^ 2).sqrt := by
    rw [← NNReal.coe_pos]
    have hsq_pos : 0 < (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 := hsq.symm ▸ hν
    exact lt_of_le_of_ne (NNReal.coe_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have h := hsum.measureReal_abs_ge_le hν_pos hα ht
  rwa [hsq] at h

/-- One-sided `1 - δ` confidence bound for a sum of independent sub-exponential random variables,
valid for all `ν, α : ι → ℝ≥0` without positivity or division side conditions. -/
theorem bernstein_subexp_confidence_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {ν α : ι → ℝ≥0}
    {s : Finset ι} {δ : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, HasSubexponentialMGF (X i) (ν i) (α i) μ)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω | ∑ i ∈ s, X i ω ≤
        max √(2 * (∑ i ∈ s, (ν i : ℝ) ^ 2) * Real.log (1 / δ))
          (2 * ((s.sup α : ℝ≥0) : ℝ) * Real.log (1 / δ))} := by
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun h_indep hX
  have hsq : (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = ∑ i ∈ s, (ν i : ℝ) ^ 2 :=
    coe_sq_sqrt_sum_sq
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have htail := hsum.measureReal_gt_max_le hlog
  rw [hsq] at htail
  have hexp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ), one_div, inv_inv]
  rw [hexp] at htail
  set R : ℝ := max √(2 * (∑ i ∈ s, (ν i : ℝ) ^ 2) * Real.log (1 / δ))
    (2 * ((s.sup α : ℝ≥0) : ℝ) * Real.log (1 / δ))
  have hmeas : NullMeasurableSet {ω | R < ∑ i ∈ s, X i ω} μ :=
    hsum.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hcompl : {ω | ∑ i ∈ s, X i ω ≤ R} = {ω | R < ∑ i ∈ s, X i ω}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  linarith

/-- Two-sided `1 - δ` confidence bound for a sum of independent sub-exponential random variables,
valid for all `ν, α : ι → ℝ≥0` without positivity or division side conditions. -/
theorem bernstein_subexp_abs_confidence_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {ν α : ι → ℝ≥0} {s : Finset ι} {δ : ℝ}
    (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, HasSubexponentialMGF (X i) (ν i) (α i) μ)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤
      μ.real {ω | |∑ i ∈ s, X i ω| ≤
        max √(2 * (∑ i ∈ s, (ν i : ℝ) ^ 2) * Real.log (2 / δ))
          (2 * ((s.sup α : ℝ≥0) : ℝ) * Real.log (2 / δ))} := by
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun h_indep hX
  have hsq : (((∑ i ∈ s, ν i ^ 2).sqrt : ℝ≥0) : ℝ) ^ 2 = ∑ i ∈ s, (ν i : ℝ) ^ 2 :=
    coe_sq_sqrt_sum_sq
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hpos := hsum.measureReal_gt_max_le hlog
  have hneg := hsum.neg.measureReal_gt_max_le hlog
  rw [hsq] at hpos hneg
  set R : ℝ := max √(2 * (∑ i ∈ s, (ν i : ℝ) ^ 2) * Real.log (2 / δ))
    (2 * ((s.sup α : ℝ≥0) : ℝ) * Real.log (2 / δ))
  have hsub : {ω | R < |∑ i ∈ s, X i ω|} ⊆
      {ω | R < ∑ i ∈ s, X i ω} ∪ {ω | R < -(∑ i ∈ s, X i ω)} := by
    intro ω hω
    rcases le_or_gt 0 (∑ i ∈ s, X i ω) with h0 | h0
    · left
      simpa [abs_of_nonneg h0] using hω
    · right
      simpa [abs_of_neg h0] using hω
  have htail : μ.real {ω | R < |∑ i ∈ s, X i ω|} ≤ δ := by
    have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    have hneg' : μ.real {ω | R < -∑ i ∈ s, X i ω} ≤ Real.exp (-Real.log (2 / δ)) := hneg
    have hexp : 2 * Real.exp (-Real.log (2 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ), inv_div]
      ring
    linarith
  have hmeas : NullMeasurableSet {ω | R < |∑ i ∈ s, X i ω|} μ :=
    (continuous_abs.measurable.comp_aemeasurable
      hsum.aemeasurable).nullMeasurableSet_preimage measurableSet_Ioi
  have hcompl : {ω | |∑ i ∈ s, X i ω| ≤ R} = {ω | R < |∑ i ∈ s, X i ω|}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  linarith

end SubexponentialTail

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for Bennett's inequality and bounded Bernstein inequalities on
the product Rademacher space `Fin 2 → ℝ`, exhibiting positive total variance `V = 2`, strict
improvement of Bennett over Bernstein, a nontrivial tail bound `< 1`, and the bounded Bernstein
confidence bound. -/
theorem exists_nontrivial_bennett_bernstein_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → (Fin 2 → ℝ) → ℝ),
      μ = Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      X = (fun i ω ↦ ω i) ∧
      Nontrivial (Fin 2 → ℝ) ∧
      iIndepFun X μ ∧
      (∀ i : Fin 2, MemLp (X i) 2 μ) ∧
      (∀ i : Fin 2, μ[X i] = 0) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ)) ∧
      ∑ i : Fin 2, variance (X i) μ = 2 ∧
      0 < ∑ i : Fin 2, variance (X i) μ ∧
      Real.exp (-((∑ i : Fin 2, variance (X i) μ) / (1 : ℝ) ^ 2) *
          bennettFunc (1 * 1 / ∑ i : Fin 2, variance (X i) μ)) <
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (∑ i : Fin 2, variance (X i) μ + 1 * 1 / 3))) ∧
      μ.real {ω | (1 : ℝ) ≤ ∑ i : Fin 2, X i ω} ≤
        Real.exp (-((∑ i : Fin 2, variance (X i) μ) / (1 : ℝ) ^ 2) *
          bennettFunc (1 * 1 / ∑ i : Fin 2, variance (X i) μ)) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (∑ i : Fin 2, variance (X i) μ + 1 * 1 / 3))) < 1 ∧
      1 - (1 / 2 : ℝ) ≤
        μ.real {ω | ∑ i : Fin 2, X i ω ≤
          √(2 * (∑ i : Fin 2, variance (X i) μ) * Real.log (1 / (1 / 2 : ℝ))) +
            ((1 : ℝ) / 3) * Real.log (1 / (1 / 2 : ℝ))} := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmp : ∀ i : Fin 2, MeasurePreserving (X i) μ TauCeti.Probability.rademacherMeasure :=
    fun i ↦ measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
  have hmap : ∀ i : Fin 2, μ.map (X i) = TauCeti.Probability.rademacherMeasure :=
    fun i ↦ (hmp i).map_eq
  have hba : ∀ i : Fin 2, ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ) := by
    intro i
    have hrad := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap i)
    filter_upwards [hrad] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have hMem : ∀ i : Fin 2, MemLp (X i) 2 μ :=
    fun i ↦ memLp_two_of_ae_abs_le (measurable_pi_apply i).aemeasurable (hba i)
  have hmean : ∀ i : Fin 2, μ[X i] = 0 := by
    intro i
    have h1 : ∫ x, x ∂(μ.map (X i)) = ∫ ω, X i ω ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable aemeasurable_id.aestronglyMeasurable
    rw [← h1, hmap i]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : ∀ i : Fin 2, variance (X i) μ = 1 := by
    intro i
    have h1 := (hmp i).variance_fun_comp (f := id) aemeasurable_id
    simpa [X, TauCeti.Probability.variance_id_rademacherMeasure] using h1
  have hV_eq : ∑ i : Fin 2, variance (X i) μ = 2 := by
    simp [hvar]
  have hV_pos : 0 < ∑ i : Fin 2, variance (X i) μ := by linarith
  have hstrict :
      Real.exp (-((∑ i : Fin 2, variance (X i) μ) / (1 : ℝ) ^ 2) *
          bennettFunc (1 * 1 / ∑ i : Fin 2, variance (X i) μ)) <
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (∑ i : Fin 2, variance (X i) μ + 1 * 1 / 3))) := by
    rw [bennettFunc_eq_bennettRate]
    exact exp_neg_bennettRate_lt_exp_neg_bernstein one_pos hV_pos one_pos
  have htail := bennett_sum_ge (s := Finset.univ) hind (fun i _ ↦ hMem i) (fun i _ ↦ hmean i)
    (fun i _ ↦ (hba i).mono fun ω hω ↦ (le_abs_self _).trans hω) one_pos hV_pos zero_le_one
  have hlt1 :
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (∑ i : Fin 2, variance (X i) μ + 1 * 1 / 3))) < 1 := by
    rw [hV_eq, Real.exp_lt_one_iff]
    norm_num
  have hconf := bernstein_bounded_confidence_le (s := Finset.univ) hind (fun i _ ↦ hMem i)
    (fun i _ ↦ hmean i) (fun i _ ↦ (hba i).mono fun ω hω ↦ (le_abs_self _).trans hω)
    zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  exact ⟨μ, inferInstance, X, rfl, rfl, inferInstance, hind, hMem, hmean, hba, hV_eq, hV_pos,
    hstrict, htail, hlt1, hconf⟩

/-- Concrete non-vacuity witness for `HasSubexponentialMGF` under `laplaceMeasure 0 1`, showing
strict separation from `HasSubgaussianMGF` together with nontrivial Gaussian- and
exponential-regime tail bounds strictly less than `1`. -/
theorem exists_nontrivial_subexponential_witness :
    Nontrivial ℝ ∧
    IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) ∧
    HasSubexponentialMGF id 2 2 (TauCeti.Probability.laplaceMeasure 0 1) ∧
    (∀ c : ℝ≥0, ¬ HasSubgaussianMGF id c (TauCeti.Probability.laplaceMeasure 0 1)) ∧
    (TauCeti.Probability.laplaceMeasure 0 1).real {x : ℝ | 1 ≤ x} ≤
      Real.exp (-min ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((1 : ℝ) / (2 * (2 : ℝ)))) ∧
    Real.exp (-min ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((1 : ℝ) / (2 * (2 : ℝ)))) < 1 ∧
    (TauCeti.Probability.laplaceMeasure 0 1).real {x : ℝ | 4 ≤ |x|} ≤
      2 * Real.exp (-min ((4 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((4 : ℝ) / (2 * (2 : ℝ)))) ∧
    2 * Real.exp (-min ((4 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((4 : ℝ) / (2 * (2 : ℝ)))) < 1 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hid : (fun x : ℝ ↦ x - (0 : ℝ)) = id := by
    ext x
    simp
  have hse : HasSubexponentialMGF id 2 2 (TauCeti.Probability.laplaceMeasure 0 1) := by
    have h := hasSubexponentialMGF_sub_laplaceMeasure 0 (by norm_num : (0 : ℝ≥0) < 1)
    rw [hid] at h
    simpa using h
  have hnot : ∀ c : ℝ≥0, ¬ HasSubgaussianMGF id c (TauCeti.Probability.laplaceMeasure 0 1) := by
    intro c
    have h := not_hasSubgaussianMGF_sub_laplaceMeasure 0 (by norm_num : (0 : ℝ≥0) < 1) c
    rw [hid] at h
    simpa using h
  have htail1 := hse.measureReal_ge_le (by norm_num : (0 : ℝ≥0) < 2)
    (by norm_num : (0 : ℝ≥0) < 2) zero_le_one
  have hlt1 : Real.exp (-min ((1 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((1 : ℝ) / (2 * (2 : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have htail4 := hse.measureReal_abs_ge_le (by norm_num : (0 : ℝ≥0) < 2)
    (by norm_num : (0 : ℝ≥0) < 2) (by norm_num : (0 : ℝ) ≤ 4)
  have hlt4 :
      2 * Real.exp (-min ((4 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((4 : ℝ) / (2 * (2 : ℝ)))) < 1 := by
    have hmin : min ((4 : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 2)) ((4 : ℝ) / (2 * (2 : ℝ))) = 1 := by
      norm_num
    rw [hmin, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [← div_eq_mul_inv, div_lt_one hpos]
    exact he
  exact ⟨inferInstance, hprob, hse, hnot, htail1, hlt1, htail4, hlt4⟩

end ProbabilityTheory.FiniteConc
