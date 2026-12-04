module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite Weighted Chi-Squared Series, CDF Regularity, and Gaussian Squared-Norm Laws

This module develops the distributional and cumulative-distribution-function regularity theory of
infinite and finite nonnegative weighted sums of independent squared standard Gaussian variables,
together with the spectral representation of the squared Euclidean norm under a centered
multivariate Gaussian law:

1. **Standard Gaussian sequence space and weighted chi-squared series**: the countable product law
   `PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure` on `ℕ → ℝ`, the series observable
   `PaperLib.ProbabilityTheory.weightedChiSqSeries` (`ω ↦ ∑' i : ℕ, lam i * (ω i) ^ 2`),
   almost-sure summability for nonnegative summable weights, and the pushforward law
   `PaperLib.ProbabilityTheory.weightedChiSqSeriesLaw`.
2. **Coordinate splitting, CDF continuity, strict monotonicity, and quantile continuity**:
   splitting off any coordinate `i₀` with `0 < lam i₀` expresses `weightedChiSqSeriesLaw lam` as
   the convolution of a positively scaled `chiSquaredMeasure 1` law with the complementary
   series law. Combined with small-ball positivity at `0`, this yields `NullSingletonClass`,
   global continuity of `cdf`, vanishing of `cdf` on `(-∞, 0]`, strict monotonicity of `cdf` on
   `[0, ∞)` (with topological support `[0, ∞)`), and continuity and exact right-inverse behavior of
   `Measure.quantile` on `(0, 1)`.
3. **Finite-dimensional weighted chi-squared laws and centered multivariate Gaussian norms**:
   `PaperLib.ProbabilityTheory.weightedChiSqFin` and
   `PaperLib.ProbabilityTheory.weightedChiSqFinLaw`, zero-padding reduction to
   `weightedChiSqSeriesLaw`, the spectral pushforward identity identifying
   `(multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2)` with
   `weightedChiSqFinLaw hS.isHermitian.eigenvalues` for positive-semidefinite `S`, and
   non-degenerate CDF/quantile regularity whenever `S ≠ 0`.
4. **Non-vacuity and sharpness witnesses**: geometric weights `i ↦ (1 / 2) ^ i` with infinitely
   many strictly positive modes, and degenerate `lam = 0` / `S = 0` witnesses yielding
   `Measure.dirac 0` with a jump discontinuity of `cdf` at `0`.

## Main declarations

* `PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_natStdGaussianSeqMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_eval_natStdGaussianSeqMeasure`:
  canonical i.i.d. `N(0, 1)` sequence law.
* `PaperLib.ProbabilityTheory.weightedChiSqSeries`,
  `PaperLib.ProbabilityTheory.weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.measurable_weightedChiSqSeries`,
  `PaperLib.ProbabilityTheory.ae_summable_weightedChiSqSeries`,
  `PaperLib.ProbabilityTheory.weightedChiSqSeriesLaw_zero`,
  `PaperLib.ProbabilityTheory.ae_nonneg_weightedChiSqSeriesLaw`:
  infinite weighted chi-squared series API.
* `PaperLib.ProbabilityTheory.nullSingletonClass_conv_left`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_conv_right`,
  `PaperLib.ProbabilityTheory.weightedChiSqSeriesLaw_eq_conv_update`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.continuous_cdf_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.cdf_weightedChiSqSeriesLaw_of_nonpos`,
  `PaperLib.ProbabilityTheory.support_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.continuousOn_quantile_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.cdf_quantile_weightedChiSqSeriesLaw`:
  atomless convolution preservation, coordinate splitting, CDF regularity, support `[0, ∞)`, and
  interior quantile continuity.
* `PaperLib.ProbabilityTheory.weightedChiSqFin`,
  `PaperLib.ProbabilityTheory.weightedChiSqFinLaw`,
  `PaperLib.ProbabilityTheory.weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_weightedChiSqFinLaw`,
  `PaperLib.ProbabilityTheory.continuous_cdf_weightedChiSqFinLaw`,
  `PaperLib.ProbabilityTheory.cdf_weightedChiSqFinLaw_of_nonpos`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_weightedChiSqFinLaw`,
  `PaperLib.ProbabilityTheory.continuousOn_quantile_weightedChiSqFinLaw`,
  `PaperLib.ProbabilityTheory.cdf_quantile_weightedChiSqFinLaw`:
  finite-dimensional weighted chi-squared API.
* `PaperLib.ProbabilityTheory.exists_pos_eigenvalues_of_posSemidef`,
  `PaperLib.ProbabilityTheory.exists_pos_eigenvalues_iff_ne_zero`,
  `PaperLib.ProbabilityTheory.map_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.nullSingletonClass_map_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.continuous_cdf_map_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.cdf_map_norm_sq_multivariateGaussian_of_nonpos`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_map_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.continuousOn_quantile_map_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.cdf_quantile_map_norm_sq_multivariateGaussian`:
  spectral law and regularity of `‖x‖ ^ 2` under `multivariateGaussian 0 S`.
* `PaperLib.ProbabilityTheory.continuous_cdf_weightedChiSqSeriesLaw_geometric_half`,
  `PaperLib.ProbabilityTheory.strictMonoOn_cdf_weightedChiSqSeriesLaw_geometric_half`,
  `PaperLib.ProbabilityTheory.continuousOn_quantile_weightedChiSqSeriesLaw_geometric_half`,
  `PaperLib.ProbabilityTheory.not_nullSingletonClass_weightedChiSqSeriesLaw_zero`,
  `PaperLib.ProbabilityTheory.not_continuousAt_cdf_weightedChiSqSeriesLaw_zero`,
  `PaperLib.ProbabilityTheory.not_strictMonoOn_cdf_weightedChiSqSeriesLaw_zero`,
  `PaperLib.ProbabilityTheory.not_continuousAt_cdf_map_norm_sq_multivariateGaussian_zero`:
  non-vacuity and hypothesis-sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder MeasureTheory NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Atomless Measure Convolutions -/

section ConvNullSingleton

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSingletonClass G]

/-- If `μ` is atomless (`NullSingletonClass μ`), then the additive convolution `μ ∗ ν` is
atomless for every `SFinite` measure `ν`. -/
theorem nullSingletonClass_conv_left {μ ν : Measure G} [NullSingletonClass μ] [SFinite μ]
    [SFinite ν] : NullSingletonClass (μ ∗ ν) where
  measure_singleton z := by
    have hs : MeasurableSet ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {z}) :=
      measurable_add (measurableSet_singleton z)
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton z),
      ← Measure.prod_swap, Measure.map_apply measurable_swap hs,
      Measure.prod_apply (measurable_swap hs)]
    have hsec (y : G) :
        μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {z}))) = 0 := by
      refine Set.Subsingleton.measure_zero (fun x₁ hx₁ x₂ hx₂ ↦ ?_) μ
      simp only [mem_preimage, Prod.swap_prod_mk, mem_singleton_iff] at hx₁ hx₂
      exact add_right_cancel (hx₁.trans hx₂.symm)
    simp [hsec]

/-- If `ν` is atomless (`NullSingletonClass ν`), then the additive convolution `μ ∗ ν` is
atomless for every measure `μ`. -/
theorem nullSingletonClass_conv_right {μ ν : Measure G} [NullSingletonClass ν]
    [SFinite ν] : NullSingletonClass (μ ∗ ν) where
  measure_singleton z := by
    have hs : MeasurableSet ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {z}) :=
      measurable_add (measurableSet_singleton z)
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton z),
      Measure.prod_apply hs]
    have hsec (x : G) :
        ν (Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {z})) = 0 := by
      refine Set.Subsingleton.measure_zero (fun y₁ hy₁ y₂ hy₂ ↦ ?_) ν
      simp only [mem_preimage, mem_singleton_iff] at hy₁ hy₂
      exact add_left_cancel (hy₁.trans hy₂.symm)
    simp [hsec]

end ConvNullSingleton

/-! ### Standard Gaussian Sequence Space and Infinite Weighted Chi-Squared Series -/

/-- Canonical probability measure `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` on `ℕ → ℝ`,
realizing an i.i.d. sequence of standard normal random variables. -/
def natStdGaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure`. -/
theorem natStdGaussianSeqMeasure_def :
    natStdGaussianSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by
  rfl

/-- `PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure` is a probability measure on `ℕ → ℝ`.
-/
instance isProbabilityMeasure_natStdGaussianSeqMeasure :
    IsProbabilityMeasure natStdGaussianSeqMeasure := by
  rw [natStdGaussianSeqMeasure_def]
  infer_instance

/-- Coordinate projections `ω ↦ ω i` (`i : ℕ`) are mutually independent under
`PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure`. -/
theorem iIndepFun_eval_natStdGaussianSeqMeasure :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) natStdGaussianSeqMeasure := by
  rw [natStdGaussianSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal 0 1

/-- Each coordinate projection `ω ↦ ω i` has standard normal law `gaussianReal 0 1` under
`PaperLib.ProbabilityTheory.natStdGaussianSeqMeasure`. -/
theorem hasLaw_eval_natStdGaussianSeqMeasure (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal 0 1) natStdGaussianSeqMeasure := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [natStdGaussianSeqMeasure_def, Measure.infinitePi_map_eval]

/-- Infinite weighted chi-squared series observable `∑' i : ℕ, lam i * (ω i) ^ 2` on `ℕ → ℝ`. -/
def weightedChiSqSeries (lam : ℕ → ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, lam i * (ω i) ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightedChiSqSeries`. -/
theorem weightedChiSqSeries_def (lam : ℕ → ℝ) :
    weightedChiSqSeries lam = fun ω : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (ω i) ^ 2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weightedChiSqSeries`. -/
theorem weightedChiSqSeries_apply (lam : ℕ → ℝ) (ω : ℕ → ℝ) :
    weightedChiSqSeries lam ω = ∑' i : ℕ, lam i * (ω i) ^ 2 := by
  rfl

/-- For every weight sequence `lam : ℕ → ℝ`, `PaperLib.ProbabilityTheory.weightedChiSqSeries lam`
is Borel-measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_weightedChiSqSeries (lam : ℕ → ℝ) :
    Measurable (weightedChiSqSeries lam) := by
  rw [weightedChiSqSeries_def]
  exact Measurable.tsum fun i ↦ by fun_prop

private lemma lintegral_ofReal_mul_sq_eval_natStdGaussianSeqMeasure {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i : ℕ) :
    ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal (lam i * (ω i) ^ 2) ∂natStdGaussianSeqMeasure =
      ENNReal.ofReal (lam i) := by
  have hint : Integrable (fun x : ℝ ↦ lam i * x ^ 2) (gaussianReal 0 1) :=
    ((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq).const_mul (lam i)
  calc
    ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal (lam i * (ω i) ^ 2) ∂natStdGaussianSeqMeasure
        = ∫⁻ x : ℝ, ENNReal.ofReal (lam i * x ^ 2)
            ∂(natStdGaussianSeqMeasure.map fun ω : ℕ → ℝ ↦ ω i) :=
      (lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (lam i * x ^ 2))
        (by fun_prop) (measurable_pi_apply i)).symm
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (lam i * x ^ 2) ∂gaussianReal 0 1 := by
      rw [(hasLaw_eval_natStdGaussianSeqMeasure i).map_eq]
    _ = ENNReal.ofReal (lam i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x ↦ mul_nonneg (hlam i) (sq_nonneg x)),
        integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
      simp

private lemma lintegral_tsum_ofReal_weightedChiSqSeries {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : Summable lam) :
    ∫⁻ ω : ℕ → ℝ, (∑' i : ℕ, ENNReal.ofReal (lam i * (ω i) ^ 2)) ∂natStdGaussianSeqMeasure =
      ENNReal.ofReal (∑' i : ℕ, lam i) := by
  rw [lintegral_tsum fun i ↦ (by fun_prop : Measurable _).aemeasurable]
  simp_rw [lintegral_ofReal_mul_sq_eval_natStdGaussianSeqMeasure hlam]
  exact (ENNReal.ofReal_tsum_of_nonneg hlam hsum).symm

/-- If `0 ≤ lam i` for every `i : ℕ` and `Summable lam`, then the weighted squared-coordinate
series `i ↦ lam i * (ω i) ^ 2` is almost surely summable under `natStdGaussianSeqMeasure`. -/
theorem ae_summable_weightedChiSqSeries {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    ∀ᵐ ω ∂natStdGaussianSeqMeasure, Summable fun i : ℕ ↦ lam i * (ω i) ^ 2 := by
  have hm : Measurable fun ω : ℕ → ℝ ↦ ∑' i : ℕ, ENNReal.ofReal (lam i * (ω i) ^ 2) :=
    Measurable.tsum fun i ↦ by fun_prop
  have hlt :
      ∫⁻ ω : ℕ → ℝ, (∑' i : ℕ, ENNReal.ofReal (lam i * (ω i) ^ 2))
        ∂natStdGaussianSeqMeasure ≠ ⊤ := by
    rw [lintegral_tsum_ofReal_weightedChiSqSeries hlam hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hm hlt] with ω hω
  refine summable_of_sum_le (c := (∑' i : ℕ, ENNReal.ofReal (lam i * (ω i) ^ 2)).toReal)
    (fun i ↦ mul_nonneg (hlam i) (sq_nonneg (ω i))) fun s ↦ ?_
  have hle :
      ENNReal.ofReal (∑ i ∈ s, lam i * (ω i) ^ 2) ≤
        ∑' i : ℕ, ENNReal.ofReal (lam i * (ω i) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg (ω i))]
    exact sum_le_tsum s
  have hreal := ENNReal.toReal_mono hω.ne hle
  rwa [ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg (ω i)))] at hreal

/-- The probability law on `ℝ` of the infinite weighted chi-squared series
`weightedChiSqSeries lam` under `natStdGaussianSeqMeasure`. -/
def weightedChiSqSeriesLaw (lam : ℕ → ℝ) : Measure ℝ :=
  natStdGaussianSeqMeasure.map (weightedChiSqSeries lam)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightedChiSqSeriesLaw`. -/
theorem weightedChiSqSeriesLaw_def (lam : ℕ → ℝ) :
    weightedChiSqSeriesLaw lam = natStdGaussianSeqMeasure.map (weightedChiSqSeries lam) := by
  rfl

/-- For every `lam : ℕ → ℝ`, `weightedChiSqSeriesLaw lam` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_weightedChiSqSeriesLaw (lam : ℕ → ℝ) :
    IsProbabilityMeasure (weightedChiSqSeriesLaw lam) :=
  ⟨by rw [weightedChiSqSeriesLaw_def,
      Measure.map_apply (measurable_weightedChiSqSeries lam) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- At `lam = 0`, the weighted chi-squared series law is the Dirac point mass at `0`. -/
@[simp, grind =]
theorem weightedChiSqSeriesLaw_zero :
    weightedChiSqSeriesLaw 0 = Measure.dirac 0 := by
  have hzero : weightedChiSqSeries 0 = fun _ : ℕ → ℝ ↦ (0 : ℝ) := by
    ext ω
    simp [weightedChiSqSeries_apply]
  rw [weightedChiSqSeriesLaw_def, hzero, Measure.map_const, measure_univ, one_smul]

/-- When all weights `lam i` are nonnegative, `weightedChiSqSeriesLaw lam` is carried by `[0, ∞)`.
-/
theorem ae_nonneg_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∀ᵐ x ∂weightedChiSqSeriesLaw lam, 0 ≤ x := by
  rw [weightedChiSqSeriesLaw_def,
    ae_map_iff (measurable_weightedChiSqSeries lam).aemeasurable measurableSet_Ici]
  exact Eventually.of_forall fun ω ↦ tsum_nonneg fun i ↦ mul_nonneg (hlam i) (sq_nonneg (ω i))

/-! ### Coordinate Splitting, Support, CDF Regularity, and Quantile Continuity -/

/-- Coordinate-splitting convolution identity: for nonnegative summable weights `lam` and any index
`i₀ : ℕ`, `weightedChiSqSeriesLaw lam` factors as the additive convolution of the scaled
one-degree chi-squared law `(chiSquaredMeasure 1).map (lam i₀ * ·)` with the complementary series
law `weightedChiSqSeriesLaw (Function.update lam i₀ 0)`. -/
theorem weightedChiSqSeriesLaw_eq_conv_update {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (i₀ : ℕ) :
    weightedChiSqSeriesLaw lam =
      ((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·)) ∗
        weightedChiSqSeriesLaw (Function.update lam i₀ 0) := by
  let S : Set ℕ := {i₀}
  let T : Set ℕ := {i₀}ᶜ
  let emb : (T → ℝ) → (ℕ → ℝ) := fun u j ↦ if h : j = i₀ then 0 else u ⟨j, h⟩
  have hemb_meas : Measurable emb := by
    rw [measurable_pi_iff]
    intro j
    by_cases hj : j = i₀
    · simp [emb, hj, measurable_const]
    · simp [emb, hj, measurable_pi_apply]
  let X : (ℕ → ℝ) → ℝ := fun ω ↦ lam i₀ * (ω i₀) ^ 2
  let Y : (ℕ → ℝ) → ℝ := weightedChiSqSeries (Function.update lam i₀ 0)
  have hX_eq : X = (fun v : S → ℝ ↦ lam i₀ * (v ⟨i₀, rfl⟩) ^ 2) ∘ S.domRestrict := rfl
  have hY_eq : Y = (Y ∘ emb) ∘ T.domRestrict := by
    ext ω
    simp only [Y, Function.comp_apply, weightedChiSqSeries_apply]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      simp [emb]
    · simp [emb, hj]
  have hindep : IndepFun X Y natStdGaussianSeqMeasure := by
    rw [hX_eq, hY_eq, natStdGaussianSeqMeasure_def]
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ gaussianReal 0 1) disjoint_compl_right).comp
      (by fun_prop) ((measurable_weightedChiSqSeries _).comp hemb_meas)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let _ : IsProbabilityMeasure ((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul (lam i₀)) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
  have hX_law :
      HasLaw X ((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·))
        natStdGaussianSeqMeasure := by
    have hsq : HasLaw (fun ω : ℕ → ℝ ↦ (ω i₀) ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
        natStdGaussianSeqMeasure := by
      have h1 : HasLaw (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
          (gaussianReal 0 1) := ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
      simpa [Function.comp_def] using h1.comp (hasLaw_eval_natStdGaussianSeqMeasure i₀)
    have hmul : HasLaw (fun u : ℝ ↦ lam i₀ * u)
        ((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·))
        (TauCeti.Probability.chiSquaredMeasure 1) := ⟨by fun_prop, rfl⟩
    simpa [X, Function.comp_def] using hmul.comp hsq
  have hY_law : HasLaw Y (weightedChiSqSeriesLaw (Function.update lam i₀ 0))
      natStdGaussianSeqMeasure :=
    ⟨(measurable_weightedChiSqSeries _).aemeasurable, (weightedChiSqSeriesLaw_def _).symm⟩
  have hadd_law := hindep.hasLaw_add hX_law hY_law
  have hae_eq : weightedChiSqSeries lam =ᵐ[natStdGaussianSeqMeasure] X + Y := by
    filter_upwards [ae_summable_weightedChiSqSeries hlam hsum] with ω hω
    rw [Pi.add_apply, weightedChiSqSeries_apply, hω.tsum_eq_add_tsum_ite i₀]
    congr 1; dsimp only [Y]; rw [weightedChiSqSeries_apply]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : j = i₀
    · rw [hj]; simp
    · simp [hj]
  rw [weightedChiSqSeriesLaw_def, Measure.map_congr hae_eq, hadd_law.map_eq]

private lemma measure_weightedChiSqSeries_lt_pos {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) {ε : ℝ} (hε : 0 < ε) :
    0 < natStdGaussianSeqMeasure {ω : ℕ → ℝ | weightedChiSqSeries lam ω < ε} := by
  obtain ⟨N, hN⟩ :=
    ((tendsto_sum_nat_add lam).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let lamT : ℕ → ℝ := fun k ↦ lam (k + N)
  have hlamT_nonneg : ∀ k, 0 ≤ lamT k := fun k ↦ hlam (k + N)
  have hlamT_sum : Summable lamT := (summable_nat_add_iff N).mpr hsum
  let μP : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hpair :
      natStdGaussianSeqMeasure.map (fun ω : ℕ → ℝ ↦ (fun a : Fin N ↦ ω a, fun k : ℕ ↦ ω (k + N))) =
        μP.prod natStdGaussianSeqMeasure := by
    have hdisj : Disjoint (Set.range (Fin.val : Fin N → ℕ)) (Set.range fun k : ℕ ↦ k + N) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨k, hk⟩
      exact (not_le_of_gt a.is_lt) (hk ▸ Nat.le_add_left N k)
    rw [natStdGaussianSeqMeasure_def,
      TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ gaussianReal 0 1)
        (add_left_injective N) hdisj,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  let A : Set (Fin N → ℝ) := {u | ∑ a : Fin N, lam a * (u a) ^ 2 < ε / 2}
  let B : Set (ℕ → ℝ) := {v | weightedChiSqSeries lamT v < ε / 2}
  have hA_open : IsOpen A := isOpen_lt (by fun_prop) continuous_const
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_weightedChiSqSeries lamT) measurable_const
  have hA_pos : 0 < μP A := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hA_open 0 (by simp [A, half_pos hε])
    refine lt_of_lt_of_le ?_ (measure_mono hball)
    rw [Measure.pi_ball _ _ hr]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt ?_)
    refine (Measure.mem_support_iff_forall _).mp ?_ _ (Metric.ball_mem_nhds _ hr)
    simp [TauCeti.Probability.support_gaussianReal]
  have hB_pos : 0 < natStdGaussianSeqMeasure B := by
    have hlin_le :
        ∫⁻ v : ℕ → ℝ, ENNReal.ofReal (weightedChiSqSeries lamT v) ∂natStdGaussianSeqMeasure ≤
          ENNReal.ofReal (ε / 4) := by
      have hpt : ∀ᵐ v ∂natStdGaussianSeqMeasure, ENNReal.ofReal (weightedChiSqSeries lamT v) ≤
          ∑' k : ℕ, ENNReal.ofReal (lamT k * (v k) ^ 2) := by
        filter_upwards [ae_summable_weightedChiSqSeries hlamT_nonneg hlamT_sum] with v hv
        rw [weightedChiSqSeries_apply,
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hlamT_nonneg k) (sq_nonneg (v k))) hv]
      exact (lintegral_mono_ae hpt).trans
        ((lintegral_tsum_ofReal_weightedChiSqSeries hlamT_nonneg hlamT_sum).le.trans
          (ENNReal.ofReal_le_ofReal (le_of_lt hN)))
    have hmarkov :
        ENNReal.ofReal (ε / 2) * natStdGaussianSeqMeasure {v | ENNReal.ofReal (ε / 2) ≤
            ENNReal.ofReal (weightedChiSqSeries lamT v)} ≤ ENNReal.ofReal (ε / 4) :=
      (mul_meas_ge_le_lintegral₀ ((measurable_weightedChiSqSeries lamT).ennreal_ofReal).aemeasurable
        (ENNReal.ofReal (ε / 2))).trans hlin_le
    have hcompl_lt_one : natStdGaussianSeqMeasure Bᶜ < 1 := by
      have hsub : Bᶜ ⊆ {v | ENNReal.ofReal (ε / 2) ≤
          ENNReal.ofReal (weightedChiSqSeries lamT v)} := fun v hv ↦ by
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hv
        exact ENNReal.ofReal_le_ofReal hv
      by_contra! hge1
      have hle : ENNReal.ofReal (ε / 2) * 1 ≤ ENNReal.ofReal (ε / 4) :=
        (mul_le_mul_of_nonneg_left (hge1.trans (measure_mono hsub)) zero_le).trans hmarkov
      rw [mul_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
      linarith
    have hsum1 := measure_add_measure_compl hB_meas (μ := natStdGaussianSeqMeasure)
    rw [measure_univ] at hsum1
    by_contra! hB0
    rw [nonpos_iff_eq_zero.mp hB0, zero_add] at hsum1
    exact hcompl_lt_one.ne hsum1
  have hprod_pos : 0 < natStdGaussianSeqMeasure
      ((fun ω : ℕ → ℝ ↦ (fun a : Fin N ↦ ω a, fun k : ℕ ↦ ω (k + N))) ⁻¹' (A ×ˢ B)) := by
    have hmeas_pair :
        Measurable fun ω : ℕ → ℝ ↦ (fun a : Fin N ↦ ω a, fun k : ℕ ↦ ω (k + N)) :=
      (Measurable.of_eval fun a ↦ measurable_pi_apply _).prodMk
        (Measurable.of_eval fun k ↦ measurable_pi_apply _)
    rw [← Measure.map_apply hmeas_pair (hA_open.measurableSet.prod hB_meas), hpair,
      Measure.prod_prod]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  have hae_sub :
      ∀ᵐ ω ∂natStdGaussianSeqMeasure,
        ω ∈ (fun ω : ℕ → ℝ ↦ (fun a : Fin N ↦ ω a, fun k : ℕ ↦ ω (k + N))) ⁻¹' (A ×ˢ B) →
          weightedChiSqSeries lam ω < ε := by
    filter_upwards [ae_summable_weightedChiSqSeries hlam hsum] with ω hω ⟨hA_mem, hB_mem⟩
    simp only [A, B, mem_ofPred_eq] at hA_mem hB_mem
    rw [weightedChiSqSeries_apply, ← hω.sum_add_tsum_nat_add N, ← Fin.sum_univ_eq_sum_range]
    exact (add_lt_add hA_mem hB_mem).trans_eq (add_halves ε)
  exact hprod_pos.trans_le (measure_mono_ae hae_sub)

private lemma zero_mem_support_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) :
    (0 : ℝ) ∈ (weightedChiSqSeriesLaw lam).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsub : Set.Ico 0 ε ⊆ Metric.ball 0 ε := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [weightedChiSqSeriesLaw_def,
    Measure.map_apply (measurable_weightedChiSqSeries lam) measurableSet_Ico]
  have hset :
      weightedChiSqSeries lam ⁻¹' Set.Ico 0 ε =
        {ω : ℕ → ℝ | weightedChiSqSeries lam ω < ε} := by
    ext ω
    simp only [mem_preimage, mem_Ico, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun _ ↦ tsum_nonneg fun i ↦ mul_nonneg (hlam i) (sq_nonneg (ω i))
  rw [hset]
  exact measure_weightedChiSqSeries_lt_pos hlam hsum hε

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and at least one weight is strictly positive
(`∃ i, 0 < lam i`), the law `weightedChiSqSeriesLaw lam` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) :
    NullSingletonClass (weightedChiSqSeriesLaw lam) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure zero_lt_one
  let _ : NullSingletonClass ((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·)) :=
    Measure.nullSingletonClass_map_of_injective (measurable_const_mul (lam i₀))
      (mul_right_injective₀ hi₀.ne')
  rw [weightedChiSqSeriesLaw_eq_conv_update hlam hsum i₀]
  exact nullSingletonClass_conv_left

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the cumulative distribution
function `cdf (weightedChiSqSeriesLaw lam)` is continuous on all of `ℝ`. -/
theorem continuous_cdf_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) :
    Continuous (cdf (weightedChiSqSeriesLaw lam)) := by
  let _ : NullSingletonClass (weightedChiSqSeriesLaw lam) :=
    nullSingletonClass_weightedChiSqSeriesLaw hlam hsum hpos
  exact Measure.continuous_cdf_of_noAtoms (weightedChiSqSeriesLaw lam)

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the cumulative distribution
function `cdf (weightedChiSqSeriesLaw lam)` vanishes at every `x ≤ 0`. -/
theorem cdf_weightedChiSqSeriesLaw_of_nonpos {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) {x : ℝ} (hx : x ≤ 0) :
    cdf (weightedChiSqSeriesLaw lam) x = 0 := by
  let _ : NullSingletonClass (weightedChiSqSeriesLaw lam) :=
    nullSingletonClass_weightedChiSqSeriesLaw hlam hsum hpos
  have hIio : weightedChiSqSeriesLaw lam (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_nonneg_weightedChiSqSeriesLaw hlam] with y hy hylt
    exact not_lt_of_ge hy hylt
  have h0 : cdf (weightedChiSqSeriesLaw lam) 0 = 0 :=
    Measure.cdf_eq_zero_of_measure_Iio_eq_zero (weightedChiSqSeriesLaw lam) hIio
  exact le_antisymm ((monotone_cdf (weightedChiSqSeriesLaw lam) hx).trans_eq h0)
    (cdf_nonneg (weightedChiSqSeriesLaw lam) x)

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the topological support of
`weightedChiSqSeriesLaw lam` is `[0, ∞)`. -/
theorem support_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) :
    (weightedChiSqSeriesLaw lam).support = Set.Ici 0 := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_Ici (ae_nonneg_weightedChiSqSeriesLaw hlam)) ?_
  obtain ⟨i₀, hi₀⟩ := hpos
  intro x hx
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  let lam' : ℕ → ℝ := Function.update lam i₀ 0
  have hlam' : ∀ i, 0 ≤ lam' i := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp [lam']
    · simp [lam', hi, hlam i]
  have hsum' : Summable lam' := by
    refine Summable.of_nonneg_of_le hlam' (fun i ↦ ?_) hsum
    by_cases hi : i = i₀
    · rw [hi]
      simp [lam', hlam i₀]
    · simp [lam', hi]
  have hmem_pt : lam i₀ * (x / lam i₀) + 0 ∈ U := by
    rwa [mul_div_cancel₀ x hi₀.ne', add_zero]
  obtain ⟨V, W, hV_open, hW_open, hxV, h0W, hVW⟩ :=
    isOpen_prod_iff.mp (hU.preimage (by fun_prop : Continuous fun p : ℝ × ℝ ↦ lam i₀ * p.1 + p.2))
      (x / lam i₀) 0 hmem_pt
  have hV_pos : 0 < TauCeti.Probability.chiSquaredMeasure 1 V := by
    have hsupp1 : (TauCeti.Probability.chiSquaredMeasure 1).support = Set.Ici 0 := by
      simp [TauCeti.Probability.support_chiSquaredMeasure]
    have hx_supp : x / lam i₀ ∈ (TauCeti.Probability.chiSquaredMeasure 1).support := by
      rw [hsupp1]
      exact div_nonneg hx hi₀.le
    exact (Measure.mem_support_iff_forall _).mp hx_supp V (hV_open.mem_nhds hxV)
  have hW_pos : 0 < weightedChiSqSeriesLaw lam' W :=
    (Measure.mem_support_iff_forall _).mp (zero_mem_support_weightedChiSqSeriesLaw hlam' hsum') W
      (hW_open.mem_nhds h0W)
  rw [weightedChiSqSeriesLaw_eq_conv_update hlam hsum i₀, Measure.conv,
    Measure.map_apply measurable_add hU.measurableSet]
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hprod_eq :
      (((TauCeti.Probability.chiSquaredMeasure 1).map (lam i₀ * ·)).prod
        (weightedChiSqSeriesLaw lam')) =
      ((TauCeti.Probability.chiSquaredMeasure 1).prod (weightedChiSqSeriesLaw lam')).map
        (Prod.map (lam i₀ * ·) id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map (TauCeti.Probability.chiSquaredMeasure 1)
        (weightedChiSqSeriesLaw lam') (f := (lam i₀ * ·)) (g := id)
        (measurable_const_mul (lam i₀)) measurable_id
  rw [hprod_eq, Measure.map_apply (by fun_prop) (measurable_add hU.measurableSet)]
  have hsub : V ×ˢ W ⊆ Prod.map (lam i₀ * ·) id ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' U) :=
    fun p hp ↦ hVW hp
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hV_pos.ne' hW_pos.ne'

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the cumulative distribution
function `cdf (weightedChiSqSeriesLaw lam)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) :
    StrictMonoOn (cdf (weightedChiSqSeriesLaw lam)) (Set.Ici 0) :=
  Measure.strictMonoOn_cdf_of_subset_support (weightedChiSqSeriesLaw lam) ordConnected_Ici
    (support_weightedChiSqSeriesLaw hlam hsum hpos).symm.subset

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the quantile function
`(weightedChiSqSeriesLaw lam).quantile` is continuous on the open unit interval `(0, 1)`. -/
theorem continuousOn_quantile_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) :
    ContinuousOn (weightedChiSqSeriesLaw lam).quantile (Set.Ioo 0 1) :=
  Measure.continuousOn_quantile_of_strictMonoOn (weightedChiSqSeriesLaw lam) ordConnected_Ici
    (strictMonoOn_cdf_weightedChiSqSeriesLaw hlam hsum hpos) fun _ hα ↦
      ordConnected_Ici.quantile_mem (ae_nonneg_weightedChiSqSeriesLaw hlam) hα.1 hα.2

/-- When `0 ≤ lam i` for all `i`, `Summable lam`, and `∃ i, 0 < lam i`, the quantile function is an
exact right inverse of `cdf (weightedChiSqSeriesLaw lam)` at every interior level `α ∈ (0, 1)`. -/
theorem cdf_quantile_weightedChiSqSeriesLaw {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hpos : ∃ i, 0 < lam i) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    cdf (weightedChiSqSeriesLaw lam) ((weightedChiSqSeriesLaw lam).quantile α) = α :=
  Measure.cdf_quantile (weightedChiSqSeriesLaw lam)
    (continuous_cdf_weightedChiSqSeriesLaw hlam hsum hpos) hα.1 hα.2

/-! ### Finite-Dimensional Weighted Chi-Squared Laws and Centered Multivariate Gaussian Norms -/

/-- Finite-dimensional weighted chi-squared quadratic form `∑ i : Fin d, lam i * (ω i) ^ 2`. -/
def weightedChiSqFin {d : ℕ} (lam : Fin d → ℝ) (ω : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, lam i * (ω i) ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightedChiSqFin`. -/
theorem weightedChiSqFin_def {d : ℕ} (lam : Fin d → ℝ) :
    weightedChiSqFin lam = fun ω : Fin d → ℝ ↦ ∑ i : Fin d, lam i * (ω i) ^ 2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weightedChiSqFin`. -/
theorem weightedChiSqFin_apply {d : ℕ} (lam : Fin d → ℝ) (ω : Fin d → ℝ) :
    weightedChiSqFin lam ω = ∑ i : Fin d, lam i * (ω i) ^ 2 := by
  rfl

/-- `PaperLib.ProbabilityTheory.weightedChiSqFin lam` is Borel-measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_weightedChiSqFin {d : ℕ} (lam : Fin d → ℝ) :
    Measurable (weightedChiSqFin lam) := by
  rw [weightedChiSqFin_def]
  fun_prop

/-- Finite-dimensional weighted chi-squared law: pushforward of the `d`-fold standard Gaussian
product measure `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)` by `weightedChiSqFin lam`. -/
def weightedChiSqFinLaw {d : ℕ} (lam : Fin d → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (weightedChiSqFin lam)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weightedChiSqFinLaw`. -/
theorem weightedChiSqFinLaw_def {d : ℕ} (lam : Fin d → ℝ) :
    weightedChiSqFinLaw lam =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (weightedChiSqFin lam) := by
  rfl

/-- `PaperLib.ProbabilityTheory.weightedChiSqFinLaw lam` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_weightedChiSqFinLaw {d : ℕ} (lam : Fin d → ℝ) :
    IsProbabilityMeasure (weightedChiSqFinLaw lam) :=
  ⟨by rw [weightedChiSqFinLaw_def,
      Measure.map_apply (measurable_weightedChiSqFin lam) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- At `lam = 0`, `weightedChiSqFinLaw 0` is the Dirac point mass at `0`. -/
@[simp, grind =]
theorem weightedChiSqFinLaw_zero {d : ℕ} :
    weightedChiSqFinLaw (0 : Fin d → ℝ) = Measure.dirac 0 := by
  have hzero : weightedChiSqFin (0 : Fin d → ℝ) = fun _ : Fin d → ℝ ↦ (0 : ℝ) := by
    ext ω
    simp [weightedChiSqFin_apply]
  rw [weightedChiSqFinLaw_def, hzero, Measure.map_const, measure_univ, one_smul]

/-- Zero-padding a finite weight vector `lam : Fin d → ℝ` by `0` for indices `k ≥ d` identifies
`weightedChiSqFinLaw lam` with `weightedChiSqSeriesLaw`. -/
theorem weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw {d : ℕ} (lam : Fin d → ℝ) :
    weightedChiSqFinLaw lam =
      weightedChiSqSeriesLaw (fun k : ℕ ↦ if hk : k < d then lam ⟨k, hk⟩ else 0) := by
  let lamPad : ℕ → ℝ := fun k ↦ if hk : k < d then lam ⟨k, hk⟩ else 0
  let proj : (ℕ → ℝ) → (Fin d → ℝ) := fun ω i ↦ ω i
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hseries_eq : weightedChiSqSeries lamPad = weightedChiSqFin lam ∘ proj := by
    ext ω
    rw [weightedChiSqSeries_apply, Function.comp_apply, weightedChiSqFin_apply,
      tsum_eq_sum (s := Finset.range d) fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [lamPad, hk]]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lamPad, proj, i.is_lt]
  have hmap_proj :
      natStdGaussianSeqMeasure.map proj = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    rw [natStdGaussianSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  rw [weightedChiSqSeriesLaw_def, hseries_eq,
    ← Measure.map_map (measurable_weightedChiSqFin lam) hproj_meas, hmap_proj,
    weightedChiSqFinLaw_def]

private lemma pad_nonneg_and_summable {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (∀ k : ℕ, 0 ≤ (if hk : k < d then lam ⟨k, hk⟩ else 0)) ∧
      Summable (fun k : ℕ ↦ if hk : k < d then lam ⟨k, hk⟩ else 0) := by
  refine ⟨fun k ↦ ?_, summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_⟩
  · split_ifs with hk
    · exact hlam ⟨k, hk⟩
    · exact le_rfl
  · rw [Finset.mem_range] at hk
    simp [hk]

private lemma pad_exists_pos {d : ℕ} {lam : Fin d → ℝ} (hpos : ∃ i : Fin d, 0 < lam i) :
    ∃ k : ℕ, 0 < (if hk : k < d then lam ⟨k, hk⟩ else 0) := by
  obtain ⟨i, hi⟩ := hpos
  exact ⟨i.1, by simp [i.is_lt, hi]⟩

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `weightedChiSqFinLaw lam` has null
singletons. -/
theorem nullSingletonClass_weightedChiSqFinLaw {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    NullSingletonClass (weightedChiSqFinLaw lam) := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact nullSingletonClass_weightedChiSqSeriesLaw hpad0 hpad_sum (pad_exists_pos hpos)

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `cdf (weightedChiSqFinLaw lam)` is
continuous on `ℝ`. -/
theorem continuous_cdf_weightedChiSqFinLaw {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    Continuous (cdf (weightedChiSqFinLaw lam)) := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact continuous_cdf_weightedChiSqSeriesLaw hpad0 hpad_sum (pad_exists_pos hpos)

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `cdf (weightedChiSqFinLaw lam)`
vanishes on `(-∞, 0]`. -/
theorem cdf_weightedChiSqFinLaw_of_nonpos {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) {x : ℝ} (hx : x ≤ 0) :
    cdf (weightedChiSqFinLaw lam) x = 0 := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact cdf_weightedChiSqSeriesLaw_of_nonpos hpad0 hpad_sum (pad_exists_pos hpos) hx

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `cdf (weightedChiSqFinLaw lam)` is
strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_weightedChiSqFinLaw {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    StrictMonoOn (cdf (weightedChiSqFinLaw lam)) (Set.Ici 0) := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact strictMonoOn_cdf_weightedChiSqSeriesLaw hpad0 hpad_sum (pad_exists_pos hpos)

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `(weightedChiSqFinLaw lam).quantile`
is continuous on `(0, 1)`. -/
theorem continuousOn_quantile_weightedChiSqFinLaw {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    ContinuousOn (weightedChiSqFinLaw lam).quantile (Set.Ioo 0 1) := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact continuousOn_quantile_weightedChiSqSeriesLaw hpad0 hpad_sum (pad_exists_pos hpos)

/-- When `0 ≤ lam i` for all `i : Fin d` and `∃ i, 0 < lam i`, `cdf (weightedChiSqFinLaw lam)` is a
left inverse of `(weightedChiSqFinLaw lam).quantile` on `(0, 1)`. -/
theorem cdf_quantile_weightedChiSqFinLaw {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    cdf (weightedChiSqFinLaw lam) ((weightedChiSqFinLaw lam).quantile α) = α := by
  obtain ⟨hpad0, hpad_sum⟩ := pad_nonneg_and_summable hlam
  rw [weightedChiSqFinLaw_eq_weightedChiSqSeriesLaw]
  exact cdf_quantile_weightedChiSqSeriesLaw hpad0 hpad_sum (pad_exists_pos hpos) hα

/-- Every nonzero real positive-semidefinite `d × d` matrix `S` has at least one strictly positive
eigenvalue. -/
theorem exists_pos_eigenvalues_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hSne : S ≠ 0) :
    ∃ i : Fin d, 0 < hS.isHermitian.eigenvalues i := by
  by_contra! hall
  apply hSne
  ext i j
  rw [hS.isHermitian.apply_eq_sum_eigenvalues, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : hS.isHermitian.eigenvalues k = 0 :=
    le_antisymm (hall k) (hS.eigenvalues_nonneg k)
  simp [hk0]

/-- A real positive-semidefinite `d × d` matrix `S` is nonzero if and only if at least one of its
eigenvalues is strictly positive. -/
theorem exists_pos_eigenvalues_iff_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (∃ i : Fin d, 0 < hS.isHermitian.eigenvalues i) ↔ S ≠ 0 := by
  refine ⟨?_, exists_pos_eigenvalues_of_posSemidef hS⟩
  rintro ⟨i, hi⟩ h0
  have hmul : S.mulVec (hS.isHermitian.eigenvectorBasis i).ofLp = 0 :=
    (congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      M.mulVec (hS.isHermitian.eigenvectorBasis i).ofLp) h0).trans (Matrix.zero_mulVec _)
  have heig : hS.isHermitian.eigenvalues i = 0 := by
    rw [hS.isHermitian.eigenvalues_eq i, hmul]
    simp
  exact hi.ne' heig

/-- **Spectral law of the squared Euclidean norm of a centered multivariate Gaussian.** For any
positive-semidefinite covariance matrix `S : Matrix (Fin d) (Fin d) ℝ`, pushing
`multivariateGaussian 0 S` forward along `x ↦ ‖x‖ ^ 2` yields the finite weighted chi-squared law
with weights `hS.isHermitian.eigenvalues`. -/
theorem map_norm_sq_multivariateGaussian {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      weightedChiSqFinLaw hS.isHermitian.eigenvalues := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hquad :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, S.toEuclideanLin z⟫ := by
    ext z
    simp only [Function.comp_apply, ← real_inner_self_eq_norm_sq]
    have hid :
        (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) =
            Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z := by
      simp [Matrix.toEuclideanLin]
    nth_rw 2 [← hid]
    rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [hquad, stdGaussian_eq_map_pi_orthonormalBasis hS.isHermitian.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop), weightedChiSqFinLaw_def]
  congr 1
  ext c
  simp only [Function.comp_apply, hS.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs, weightedChiSqFin_apply]

/-- For a nonzero positive-semidefinite covariance matrix `S`, the law of `‖x‖ ^ 2` under
`multivariateGaussian 0 S` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_norm_sq_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) :
    NullSingletonClass
      ((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)) := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact nullSingletonClass_weightedChiSqFinLaw hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne)

/-- For a nonzero positive-semidefinite covariance matrix `S`, the CDF of `‖x‖ ^ 2` under
`multivariateGaussian 0 S` is continuous on `ℝ`. -/
theorem continuous_cdf_map_norm_sq_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) :
    Continuous
      (cdf ((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2))) := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact continuous_cdf_weightedChiSqFinLaw hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne)

/-- For a nonzero positive-semidefinite covariance matrix `S`, the CDF of `‖x‖ ^ 2` under
`multivariateGaussian 0 S` vanishes at every `x ≤ 0`. -/
theorem cdf_map_norm_sq_multivariateGaussian_of_nonpos {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    cdf ((multivariateGaussian 0 S).map (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)) x = 0 := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact cdf_weightedChiSqFinLaw_of_nonpos hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne) hx

/-- For a nonzero positive-semidefinite covariance matrix `S`, the CDF of `‖x‖ ^ 2` under
`multivariateGaussian 0 S` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_map_norm_sq_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) :
    StrictMonoOn
      (cdf ((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)))
      (Set.Ici 0) := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact strictMonoOn_cdf_weightedChiSqFinLaw hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne)

/-- For a nonzero positive-semidefinite covariance matrix `S`, the quantile function of the law of
`‖x‖ ^ 2` under `multivariateGaussian 0 S` is continuous on `(0, 1)`. -/
theorem continuousOn_quantile_map_norm_sq_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) :
    ContinuousOn
      ((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)).quantile
      (Set.Ioo 0 1) := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact continuousOn_quantile_weightedChiSqFinLaw hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne)

/-- For a nonzero positive-semidefinite covariance matrix `S`, the quantile function of the law of
`‖x‖ ^ 2` under `multivariateGaussian 0 S` is an exact right inverse of its CDF on `(0, 1)`. -/
theorem cdf_quantile_map_norm_sq_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hSne : S ≠ 0) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    cdf ((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2))
        (((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)).quantile
          α) =
      α := by
  rw [map_norm_sq_multivariateGaussian hS]
  exact cdf_quantile_weightedChiSqFinLaw hS.eigenvalues_nonneg
    (exists_pos_eigenvalues_of_posSemidef hS hSne) hα

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Infinite-mode geometric-weight witness `i ↦ (1 / 2) ^ i`: all weights are strictly positive,
the series is summable, and `cdf (weightedChiSqSeriesLaw (fun i ↦ (1 / 2) ^ i))` is continuous on
`ℝ`. -/
theorem continuous_cdf_weightedChiSqSeriesLaw_geometric_half :
    Continuous (cdf (weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i)) :=
  continuous_cdf_weightedChiSqSeriesLaw (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (by positivity) (by norm_num))
    ⟨0, by norm_num⟩

/-- Infinite-mode geometric-weight witness `i ↦ (1 / 2) ^ i`:
`cdf (weightedChiSqSeriesLaw (fun i ↦ (1 / 2) ^ i))` vanishes on `(-∞, 0]` and is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_weightedChiSqSeriesLaw_geometric_half :
    (∀ x ≤ 0, cdf (weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i) x = 0) ∧
      StrictMonoOn (cdf (weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i)) (Set.Ici 0) :=
  ⟨fun _ hx ↦ cdf_weightedChiSqSeriesLaw_of_nonpos (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) ⟨0, by norm_num⟩ hx,
    strictMonoOn_cdf_weightedChiSqSeriesLaw (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) ⟨0, by norm_num⟩⟩

/-- Infinite-mode geometric-weight witness `i ↦ (1 / 2) ^ i`: the quantile function is continuous
on `(0, 1)` and is an exact right inverse of the CDF there. -/
theorem continuousOn_quantile_weightedChiSqSeriesLaw_geometric_half :
    ContinuousOn (weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i).quantile (Set.Ioo 0 1) ∧
      ∀ α ∈ Set.Ioo 0 1,
        cdf (weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i)
            ((weightedChiSqSeriesLaw fun i : ℕ ↦ ((1 : ℝ) / 2) ^ i).quantile α) =
          α :=
  ⟨continuousOn_quantile_weightedChiSqSeriesLaw (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) ⟨0, by norm_num⟩,
    fun _ hα ↦ cdf_quantile_weightedChiSqSeriesLaw (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) ⟨0, by norm_num⟩ hα⟩

/-- Hypothesis-sharpness witness at `lam = 0`: `∀ i, 0 ≤ (0 : ℕ → ℝ) i` and `Summable (0 : ℕ → ℝ)`
both hold, yet omitting `∃ i, 0 < lam i` yields `Measure.dirac 0`, which fails
`NullSingletonClass`. -/
theorem not_nullSingletonClass_weightedChiSqSeriesLaw_zero :
    (∀ i : ℕ, 0 ≤ (0 : ℕ → ℝ) i) ∧ Summable (0 : ℕ → ℝ) ∧
      ¬ NullSingletonClass (weightedChiSqSeriesLaw 0) := by
  refine ⟨fun _ ↦ le_rfl, summable_zero, fun h ↦ ?_⟩
  have h0 : (weightedChiSqSeriesLaw 0) {0} = 0 := @measure_singleton _ _ _ h 0
  rw [weightedChiSqSeriesLaw_zero, Measure.dirac_apply_of_mem (mem_singleton 0)] at h0
  exact one_ne_zero h0

/-- Hypothesis-sharpness witness at `lam = 0`: `cdf (weightedChiSqSeriesLaw 0)` has a unit jump at
`0` and is therefore not continuous at `0` (hence not globally continuous). -/
theorem not_continuousAt_cdf_weightedChiSqSeriesLaw_zero :
    weightedChiSqSeriesLaw 0 = Measure.dirac 0 ∧
      ¬ ContinuousAt (cdf (weightedChiSqSeriesLaw 0)) 0 := by
  refine ⟨weightedChiSqSeriesLaw_zero, ?_⟩
  rw [Measure.continuousAt_cdf_iff (weightedChiSqSeriesLaw 0) 0, weightedChiSqSeriesLaw_zero,
    Measure.dirac_apply_of_mem (mem_singleton 0)]
  exact one_ne_zero

/-- Hypothesis-sharpness witness at `lam = 0`: `cdf (weightedChiSqSeriesLaw 0)` is constant equal
to `1` on `[0, ∞)` and is therefore not strictly increasing on `[0, ∞)`. -/
theorem not_strictMonoOn_cdf_weightedChiSqSeriesLaw_zero :
    ¬ StrictMonoOn (cdf (weightedChiSqSeriesLaw 0)) (Set.Ici 0) := by
  intro hmono
  have hlt := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  rw [weightedChiSqSeriesLaw_zero, TauCeti.Probability.cdf_dirac, TauCeti.Probability.cdf_dirac]
    at hlt
  norm_num at hlt

/-- Finite-dimensional hypothesis-sharpness witness at `S = 0`: `(0 : Matrix (Fin d) (Fin d) ℝ)` is
positive semidefinite, yet omitting `S ≠ 0` collapses the squared-norm law to `Measure.dirac 0`,
whose CDF is discontinuous at `0`. -/
theorem not_continuousAt_cdf_map_norm_sq_multivariateGaussian_zero (d : ℕ) :
    (0 : Matrix (Fin d) (Fin d) ℝ).PosSemidef ∧
      (multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)).map
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = Measure.dirac 0 ∧
      ¬ ContinuousAt
        (cdf ((multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)).map
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2))) 0 := by
  have hmap :
      (multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)).map
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = Measure.dirac 0 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right, Measure.map_dirac' (by fun_prop)]
    simp
  refine ⟨Matrix.PosSemidef.zero, hmap, ?_⟩
  rw [hmap, Measure.continuousAt_cdf_iff (Measure.dirac 0) 0,
    Measure.dirac_apply_of_mem (mem_singleton 0)]
  exact one_ne_zero

end PaperLib.ProbabilityTheory
