module

public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Gaussian.GaussianChannel.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Additive Gaussian Channel Output Density, Bayes Posterior Mean, and MMSE Representation

This module develops the universe-polymorphic Bayesian estimation calculus and integral minimum
mean-square error (MMSE) representation for a scalar additive Gaussian noise channel $Y = X + Z$
with input law $\mu_X$ independent of centered Gaussian noise $Z \sim \mathcal{N}(0, N)$
($N \ne 0$). All declarations are proved under standard Lean axioms.

## Main declarations

- **Channel output density, posterior numerator, and Bayes estimator**:
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_def`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_apply`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_nonneg`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_pos`,
  `PaperLib.ProbabilityTheory.measurable_gaussianChannelOutputDensity`,
  `PaperLib.ProbabilityTheory.integrable_gaussianChannelOutputDensity`,
  `PaperLib.ProbabilityTheory.integral_gaussianChannelOutputDensity`,
  `PaperLib.ProbabilityTheory.conv_gaussianReal_eq_withDensity`,
  `PaperLib.ProbabilityTheory.map_add_eq_withDensity_gaussianChannelOutputDensity`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_def`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_apply`,
  `PaperLib.ProbabilityTheory.measurable_gaussianChannelPosteriorNum`,
  `PaperLib.ProbabilityTheory.integrable_gaussianChannelPosteriorNum`,
  `PaperLib.ProbabilityTheory.integral_gaussianChannelPosteriorNum`,
  `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator`,
  `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator_def`,
  `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator_apply`,
  `PaperLib.ProbabilityTheory.measurable_gaussianChannelBayesEstimator`.
- **Lebesgue-density, Dirac, and Gaussian-prior specializations**:
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_withDensity`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_withDensity`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_dirac`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_dirac`,
  `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator_dirac`,
  `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity_gaussianReal`,
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_gaussianReal`,
  `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator_gaussianReal`.
- **Conditional expectation, Tweedie bridge, Bayes MMSE integral, and optimality**:
  `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum_sq_div_le`,
  `PaperLib.ProbabilityTheory.integrable_gaussianChannelPosteriorNum_sq_div`,
  `PaperLib.ProbabilityTheory.memLp_gaussianChannelBayesEstimator_two`,
  `PaperLib.ProbabilityTheory.memLp_gaussianChannelBayesEstimator_comp_add_two`,
  `PaperLib.ProbabilityTheory.integral_gaussianChannelBayesEstimator_sq_conv`,
  `PaperLib.ProbabilityTheory.condExp_add_gaussianReal_ae_eq_of_integrable`,
  `PaperLib.ProbabilityTheory.condExp_add_gaussianReal_ae_eq`,
  `PaperLib.ProbabilityTheory.tweedieEstimator_eq_toLp_gaussianChannelBayesEstimator`,
  `PaperLib.ProbabilityTheory.tweedieEstimator_ae_eq_gaussianChannelBayesEstimator`,
  `PaperLib.ProbabilityTheory.integral_condExp_add_gaussianReal_sq`,
  `PaperLib.ProbabilityTheory.integral_sub_condExp_add_gaussianReal_sq`,
  `PaperLib.ProbabilityTheory.gaussianMMSE_eq_sub_integral_posteriorNum_sq_div`,
  `PaperLib.ProbabilityTheory.integral_sub_condExp_add_gaussianReal_sq_eq_gaussianMMSE`,
  `PaperLib.ProbabilityTheory.mmseGiven_toLp_fin_one`,
  `PaperLib.ProbabilityTheory.mmseGiven_add_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_sub_condExp_add_gaussianReal_sq_le`,
  `PaperLib.ProbabilityTheory.lintegral_sub_condExp_add_gaussianReal_sq_le`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Private kernel measurability and integrability helpers -/

section Helpers

private lemma continuous_gaussianPDFReal_uncurry (N : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 N p.2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp_rw [gaussianPDFReal_zero_var, Pi.zero_apply]
    exact continuous_const
  · simp_rw [gaussianPDFReal_def]
    fun_prop

private lemma measurable_gaussianPDFReal_uncurry (N : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 N p.2) :=
  (continuous_gaussianPDFReal_uncurry N).measurable

private lemma gaussianPDFReal_le_inv_sqrt (x : ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianPDFReal x N y ≤ (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [gaussianPDFReal_zero_var]
  · rw [gaussianPDFReal_def]
    have hexp : Real.exp (-(y - x) ^ 2 / (2 * (N : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact mul_le_of_le_one_right (by positivity) hexp

private lemma integrable_gaussianPDFReal_left (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (N : ℝ≥0) (y : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal x N y) μ_X := by
  refine Integrable.of_bound
    (((continuous_gaussianPDFReal_uncurry N).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹ (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg x N y)]
  exact gaussianPDFReal_le_inv_sqrt x N y

private lemma integrable_pow_mul_gaussianPDFReal_left {μ_X : Measure ℝ} {k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ x ^ k) μ_X) (N : ℝ≥0) (y : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal x N y) μ_X := by
  refine (hk.norm.const_mul (Real.sqrt (2 * Real.pi * (N : ℝ)))⁻¹).mono'
    (hk.aestronglyMeasurable.mul
      (((continuous_gaussianPDFReal_uncurry N).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg x N y),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le_inv_sqrt x N y) (abs_nonneg (x ^ k))

private lemma integrable_mul_gaussianPDFReal_left {μ_X : Measure ℝ}
    (h1 : Integrable id μ_X) (N : ℝ≥0) (y : ℝ) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal x N y) μ_X := by
  have h1' : Integrable (fun x : ℝ ↦ x ^ 1) μ_X :=
    h1.congr (Filter.Eventually.of_forall fun x ↦ (pow_one x).symm)
  simpa only [pow_one] using integrable_pow_mul_gaussianPDFReal_left h1' N y

private lemma sigmaFinite_of_integrable_pos {μ : Measure ℝ} {f : ℝ → ℝ}
    (hpos : ∀ x, 0 < f x) (hf : Integrable f μ) : SigmaFinite μ := by
  refine ⟨⟨⟨fun n : ℕ ↦ {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖}, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (((n : ℝ) + 1)⁻¹) :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr hn1)
    have hmarkov : ENNReal.ofReal (((n : ℝ) + 1)⁻¹) * μ {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖} ≤
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
      have hsub : {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖} ⊆
          {x : ℝ | ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ ‖f x‖ₑ} := fun x hx ↦
        (ENNReal.ofReal_le_ofReal hx).trans_eq (ofReal_norm (f x))
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ hf.aestronglyMeasurable.eNorm _)
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, ENNReal.mul_top hε.ne'] at hmarkov
    exact hf.2.ne (top_unique hmarkov)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)⁻¹
    refine ⟨n, ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (f x)⁻¹ < (n : ℝ) + 1 := hn.trans (by linarith)
    exact (inv_le_comm₀ (hpos x) hn1).mp hlt.le

private lemma integrable_pow_mul_gaussianPDFReal_prod {μ_X : Measure ℝ}
    {k : ℕ} (hk : Integrable (fun x : ℝ ↦ x ^ k) μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ k * gaussianPDFReal p.1 N p.2) (μ_X.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ k * gaussianPDFReal p.1 N p.2)
      (μ_X.prod volume) :=
    ((continuous_fst.pow k).measurable.mul
      (measurable_gaussianPDFReal_uncurry N)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · exact (integrable_eval_mul_gaussianPDFReal (Polynomial.C (x ^ k)) x hN).congr
      (Filter.Eventually.of_forall fun y ↦ by simp)
  · refine hk.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg x N _),
      integral_const_mul, integral_gaussianPDFReal_eq_one x hN, mul_one]

private lemma aemeasurable_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : P.map Z = gaussianReal m v)
    (hv : v ≠ 0) : AEMeasurable Z P := by
  by_contra hZaem
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hZaem (IsProbabilityMeasure.ne_zero P)
  let c : ℝ := Classical.ofNonempty
  have h1 : (P.map Z) {c} = 1 := by
    rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton c)]
    exact Set.indicator_of_mem (Set.mem_singleton c) 1
  have h0 : (P.map Z) {c} = 0 := by
    rw [hZ, gaussianReal_of_var_ne_zero m hv, withDensity_apply _ (measurableSet_singleton c)]
    simp
  exact one_ne_zero (h1.symm.trans h0)

private lemma map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Z : Ω → ℝ} (hIndep : IndepFun X Z P)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) :
    P.map (fun ω ↦ X ω + Z ω) = (P.map X) ∗ (P.map Z) := by
  rw [Measure.conv, ← (indepFun_iff_map_prod_eq_prod_map_map hX hZ).mp hIndep,
    AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ)]
  rfl

end Helpers

/-! ### Channel output density, posterior numerator, and Bayes estimator -/

/-- Output Lebesgue density $f_Y(y) = \int \phi_{x, N}(y)\,\mathrm{d}\mu_X(x)$ of the additive
Gaussian channel $Y = X + Z$ with input law $\mu_X$ and noise variance $N$. -/
noncomputable def gaussianChannelOutputDensity (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ x, gaussianPDFReal x N y ∂μ_X

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity`. -/
theorem gaussianChannelOutputDensity_def (μ_X : Measure ℝ) (N : ℝ≥0) :
    gaussianChannelOutputDensity μ_X N = fun y ↦ ∫ x, gaussianPDFReal x N y ∂μ_X := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity`. -/
@[simp, grind =]
theorem gaussianChannelOutputDensity_apply (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelOutputDensity μ_X N y = ∫ x, gaussianPDFReal x N y ∂μ_X := by rfl

/-- `gaussianChannelOutputDensity` vanishes under the zero input measure. -/
theorem gaussianChannelOutputDensity_zero_measure (N : ℝ≥0) (y : ℝ) :
    gaussianChannelOutputDensity 0 N y = 0 := by simp

/-- `gaussianChannelOutputDensity` vanishes at zero noise variance $N = 0$. -/
theorem gaussianChannelOutputDensity_zero_var (μ_X : Measure ℝ) (y : ℝ) :
    gaussianChannelOutputDensity μ_X 0 y = 0 := by simp [gaussianPDFReal_zero_var]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.gaussianChannelOutputDensity`. -/
theorem gaussianChannelOutputDensity_nonneg (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) :
    0 ≤ gaussianChannelOutputDensity μ_X N y :=
  integral_nonneg fun x ↦ gaussianPDFReal_nonneg x N y

/-- Strict positivity of `gaussianChannelOutputDensity` everywhere on $\mathbb{R}$ for any input
probability measure $\mu_X$ and nonzero noise variance $N \ne 0$. -/
theorem gaussianChannelOutputDensity_pos (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X]
    {N : ℝ≥0} (hN : N ≠ 0) (y : ℝ) :
    0 < gaussianChannelOutputDensity μ_X N y := by
  rw [gaussianChannelOutputDensity_apply,
    integral_pos_iff_support_of_nonneg (fun x ↦ gaussianPDFReal_nonneg x N y)
      (integrable_gaussianPDFReal_left μ_X N y)]
  have hsupp : Function.support (fun x : ℝ ↦ gaussianPDFReal x N y) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (gaussianPDFReal_pos x N y hN).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Borel measurability of `gaussianChannelOutputDensity` for any measure $\mu_X$ and variance
$N$. -/
theorem measurable_gaussianChannelOutputDensity (μ_X : Measure ℝ) (N : ℝ≥0) :
    Measurable (gaussianChannelOutputDensity μ_X N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show gaussianChannelOutputDensity μ_X 0 = fun _ ↦ 0 from
      funext (gaussianChannelOutputDensity_zero_var μ_X)]
    exact measurable_const
  · by_cases hσ : SigmaFinite μ_X
    · exact ((measurable_gaussianPDFReal_uncurry
        N).stronglyMeasurable.integral_prod_left').measurable
    · have hzero : gaussianChannelOutputDensity μ_X N = fun _ ↦ 0 := by
        ext y
        rw [gaussianChannelOutputDensity_apply]
        exact integral_undef fun hint ↦
          hσ (sigmaFinite_of_integrable_pos (fun x ↦ gaussianPDFReal_pos x N y hN) hint)
      rw [hzero]
      exact measurable_const

/-- Global Lebesgue integrability of `gaussianChannelOutputDensity` for any finite input measure
$\mu_X$ and nonzero noise variance $N \ne 0$. -/
theorem integrable_gaussianChannelOutputDensity (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    {N : ℝ≥0} (hN : N ≠ 0) :
    Integrable (gaussianChannelOutputDensity μ_X N) volume := by
  simpa only [pow_zero, one_mul, gaussianChannelOutputDensity_def] using
    (integrable_pow_mul_gaussianPDFReal_prod (μ_X := μ_X) (k := 0)
      (by simp) hN).integral_prod_right

/-- Normalization $\int_{\mathbb{R}} f_Y(y)\,\mathrm{d}y = 1$ for any input probability measure
$\mu_X$ and nonzero noise variance $N \ne 0$. -/
theorem integral_gaussianChannelOutputDensity (μ_X : Measure ℝ) [IsProbabilityMeasure μ_X]
    {N : ℝ≥0} (hN : N ≠ 0) :
    ∫ y, gaussianChannelOutputDensity μ_X N y = 1 := by
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦ gaussianPDFReal x N y)
      (μ_X.prod volume) :=
    (integrable_pow_mul_gaussianPDFReal_prod (μ_X := μ_X) (k := 0) (by simp) hN).congr
      (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [Function.uncurry])
  simp_rw [gaussianChannelOutputDensity_apply]
  rw [← integral_integral_swap hprod]
  simp_rw [integral_gaussianPDFReal_eq_one _ hN]
  simp

/-- For any finite measure $\mu_X$ on $\mathbb{R}$ and $N \ne 0$, the Gaussian convolution
$\mu_X * \mathcal{N}(0, N)$ has Lebesgue density `gaussianChannelOutputDensity μ_X N`. -/
theorem conv_gaussianReal_eq_withDensity (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    {N : ℝ≥0} (hN : N ≠ 0) :
    μ_X ∗ gaussianReal 0 N =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianChannelOutputDensity μ_X N y)) := by
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (gaussianChannelOutputDensity μ_X N y)) :=
    (measurable_gaussianChannelOutputDensity μ_X N).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_conv hφ,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas.aemeasurable hφ.aemeasurable]
  have hinner (x : ℝ) : ∫⁻ z, φ (x + z) ∂gaussianReal 0 N =
      ∫⁻ y, ENNReal.ofReal (gaussianPDFReal x N y) * φ y ∂volume := by
    rw [← lintegral_map hφ (measurable_const_add x),
      show (gaussianReal 0 N).map (x + ·) = gaussianReal x N by
        rw [gaussianReal_map_const_add, zero_add],
      gaussianReal_of_var_ne_zero x hN,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF x N).aemeasurable
        hφ.aemeasurable]
    rfl
  have hpdf := measurable_gaussianPDFReal_uncurry N
  simp_rw [hinner]
  rw [lintegral_lintegral_swap ((hpdf.ennreal_ofReal.mul (hφ.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [Pi.mul_apply]
  have hpdf_y : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal x N y)) :=
    (hpdf.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_mul_const _ hpdf_y,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left μ_X N y)
      (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg x N y),
    ← gaussianChannelOutputDensity_apply]

/-- Law of $Y = X + Z$ for $X$ independent of $Z \sim \mathcal{N}(0, N)$ ($N \ne 0$): the
pushforward measure $P \circ (X + Z)^{-1}$ has Lebesgue density
`gaussianChannelOutputDensity (P.map X) N`. -/
theorem map_add_eq_withDensity_gaussianChannelOutputDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hIndep : IndepFun X Z P) (hX : AEMeasurable X P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hN : N ≠ 0) :
    P.map (fun ω ↦ X ω + Z ω) =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (gaussianChannelOutputDensity (P.map X) N y)) := by
  have hZaem : AEMeasurable Z P := aemeasurable_of_map_eq_gaussianReal hZ hN
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [map_add_eq_conv_of_indepFun hIndep hX hZaem, hZ,
    conv_gaussianReal_eq_withDensity (P.map X) hN]

/-- Unnormalized posterior first-moment numerator
$g_Y(y) = \int x\,\phi_{x, N}(y)\,\mathrm{d}\mu_X(x)$ of the additive Gaussian channel. -/
noncomputable def gaussianChannelPosteriorNum (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ x, x * gaussianPDFReal x N y ∂μ_X

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum`. -/
theorem gaussianChannelPosteriorNum_def (μ_X : Measure ℝ) (N : ℝ≥0) :
    gaussianChannelPosteriorNum μ_X N = fun y ↦ ∫ x, x * gaussianPDFReal x N y ∂μ_X := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianChannelPosteriorNum`. -/
@[simp, grind =]
theorem gaussianChannelPosteriorNum_apply (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelPosteriorNum μ_X N y = ∫ x, x * gaussianPDFReal x N y ∂μ_X := by rfl

/-- `gaussianChannelPosteriorNum` vanishes under the zero input measure. -/
theorem gaussianChannelPosteriorNum_zero_measure (N : ℝ≥0) (y : ℝ) :
    gaussianChannelPosteriorNum 0 N y = 0 := by simp

/-- `gaussianChannelPosteriorNum` vanishes at zero noise variance $N = 0$. -/
theorem gaussianChannelPosteriorNum_zero_var (μ_X : Measure ℝ) (y : ℝ) :
    gaussianChannelPosteriorNum μ_X 0 y = 0 := by simp [gaussianPDFReal_zero_var]

/-- Borel measurability of `gaussianChannelPosteriorNum` for any s-finite measure $\mu_X$. -/
theorem measurable_gaussianChannelPosteriorNum (μ_X : Measure ℝ) [SFinite μ_X] (N : ℝ≥0) :
    Measurable (gaussianChannelPosteriorNum μ_X N) :=
  ((continuous_fst.measurable.mul
    (measurable_gaussianPDFReal_uncurry N)).stronglyMeasurable.integral_prod_left').measurable

/-- Global Lebesgue integrability of `gaussianChannelPosteriorNum` when $\mu_X$ is finite with
integrable first moment and $N \ne 0$. -/
theorem integrable_gaussianChannelPosteriorNum (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (h1 : Integrable id μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    Integrable (gaussianChannelPosteriorNum μ_X N) volume := by
  have h1' : Integrable (fun x : ℝ ↦ x ^ 1) μ_X :=
    h1.congr (Filter.Eventually.of_forall fun x ↦ (pow_one x).symm)
  simpa only [pow_one, gaussianChannelPosteriorNum_def] using
    (integrable_pow_mul_gaussianPDFReal_prod h1' hN).integral_prod_right

/-- First-moment conservation $\int_{\mathbb{R}} g_Y(y)\,\mathrm{d}y = \int x\,\mathrm{d}\mu_X(x)$
for any finite measure $\mu_X$ with integrable identity and $N \ne 0$. -/
theorem integral_gaussianChannelPosteriorNum (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (h1 : Integrable id μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    ∫ y, gaussianChannelPosteriorNum μ_X N y = ∫ x, x ∂μ_X := by
  have h1' : Integrable (fun x : ℝ ↦ x ^ 1) μ_X :=
    h1.congr (Filter.Eventually.of_forall fun x ↦ (pow_one x).symm)
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦ x * gaussianPDFReal x N y)
      (μ_X.prod volume) :=
    (integrable_pow_mul_gaussianPDFReal_prod h1' hN).congr
      (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [Function.uncurry])
  simp_rw [gaussianChannelPosteriorNum_apply]
  rw [← integral_integral_swap hprod]
  simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hN, mul_one]

/-- Bayes posterior-mean estimator $\eta(y) = g_Y(y) / f_Y(y)$ for the additive Gaussian channel
with input law $\mu_X$ and noise variance $N$. -/
noncomputable def gaussianChannelBayesEstimator (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) : ℝ :=
  gaussianChannelPosteriorNum μ_X N y / gaussianChannelOutputDensity μ_X N y

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator`. -/
theorem gaussianChannelBayesEstimator_def (μ_X : Measure ℝ) (N : ℝ≥0) :
    gaussianChannelBayesEstimator μ_X N =
      fun y ↦ gaussianChannelPosteriorNum μ_X N y / gaussianChannelOutputDensity μ_X N y := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussianChannelBayesEstimator`. -/
@[simp, grind =]
theorem gaussianChannelBayesEstimator_apply (μ_X : Measure ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelBayesEstimator μ_X N y =
      gaussianChannelPosteriorNum μ_X N y / gaussianChannelOutputDensity μ_X N y := by rfl

/-- `gaussianChannelBayesEstimator` vanishes under the zero input measure. -/
theorem gaussianChannelBayesEstimator_zero_measure (N : ℝ≥0) (y : ℝ) :
    gaussianChannelBayesEstimator 0 N y = 0 := by simp

/-- `gaussianChannelBayesEstimator` vanishes at zero noise variance $N = 0$. -/
theorem gaussianChannelBayesEstimator_zero_var (μ_X : Measure ℝ) (y : ℝ) :
    gaussianChannelBayesEstimator μ_X 0 y = 0 := by simp [gaussianPDFReal_zero_var]

/-- Borel measurability of `gaussianChannelBayesEstimator` for any measure $\mu_X$ and variance
$N$. -/
theorem measurable_gaussianChannelBayesEstimator (μ_X : Measure ℝ) (N : ℝ≥0) :
    Measurable (gaussianChannelBayesEstimator μ_X N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show gaussianChannelBayesEstimator μ_X 0 = fun _ ↦ 0 from
      funext (gaussianChannelBayesEstimator_zero_var μ_X)]
    exact measurable_const
  · by_cases hσ : SigmaFinite μ_X
    · exact (measurable_gaussianChannelPosteriorNum μ_X N).div
        (measurable_gaussianChannelOutputDensity μ_X N)
    · have hzero : gaussianChannelBayesEstimator μ_X N = fun _ ↦ 0 := by
        ext y
        rw [gaussianChannelBayesEstimator_apply, gaussianChannelOutputDensity_apply,
          integral_undef fun hint ↦
            hσ (sigmaFinite_of_integrable_pos (fun x ↦ gaussianPDFReal_pos x N y hN) hint),
          div_zero]
      rw [hzero]
      exact measurable_const

/-! ### Lebesgue-density, Dirac, and Gaussian-prior specializations -/

/-- Lebesgue-density specialization of `gaussianChannelOutputDensity`: when $\mu_X$ has a.e.
nonnegative Lebesgue density $f$, $f_Y(y) = \int f(x)\,\phi_{x, N}(y)\,\mathrm{d}x$. -/
theorem gaussianChannelOutputDensity_withDensity {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelOutputDensity (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) N y =
      ∫ x, f x * gaussianPDFReal x N y := by
  rw [gaussianChannelOutputDensity_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Lebesgue-density specialization of `gaussianChannelPosteriorNum`: when $\mu_X$ has a.e.
nonnegative Lebesgue density $f$, $g_Y(y) = \int x\,f(x)\,\phi_{x, N}(y)\,\mathrm{d}x$. -/
theorem gaussianChannelPosteriorNum_withDensity {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hf_nonneg : 0 ≤ᵐ[volume] f) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelPosteriorNum (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) N y =
      ∫ x, x * f x * gaussianPDFReal x N y := by
  rw [gaussianChannelPosteriorNum_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  ring

/-- Closed-form output density for a Dirac point mass $\delta_m$. -/
theorem gaussianChannelOutputDensity_dirac (m : ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelOutputDensity (Measure.dirac m) N y = gaussianPDFReal m N y := by
  rw [gaussianChannelOutputDensity_apply, integral_dirac]

/-- Closed-form posterior numerator for a Dirac point mass $\delta_m$. -/
theorem gaussianChannelPosteriorNum_dirac (m : ℝ) (N : ℝ≥0) (y : ℝ) :
    gaussianChannelPosteriorNum (Measure.dirac m) N y = m * gaussianPDFReal m N y := by
  rw [gaussianChannelPosteriorNum_apply, integral_dirac]

/-- Closed-form Bayes estimator for a Dirac point mass $\delta_m$ with $N \ne 0$: the posterior
mean is identically $m$. -/
theorem gaussianChannelBayesEstimator_dirac (m : ℝ) {N : ℝ≥0} (hN : N ≠ 0) (y : ℝ) :
    gaussianChannelBayesEstimator (Measure.dirac m) N y = m := by
  rw [gaussianChannelBayesEstimator_apply, gaussianChannelPosteriorNum_dirac,
    gaussianChannelOutputDensity_dirac,
    mul_div_cancel_right₀ m (gaussianPDFReal_pos m N y hN).ne']

/-- Closed-form output density for a Gaussian prior $\mathcal{N}(m_1, Q)$
($Q \ge 0$, $N \ne 0$). -/
theorem gaussianChannelOutputDensity_gaussianReal (m₁ : ℝ) (Q : ℝ≥0) {N : ℝ≥0} (hN : N ≠ 0)
    (y : ℝ) :
    gaussianChannelOutputDensity (gaussianReal m₁ Q) N y = gaussianPDFReal m₁ (Q + N) y := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [gaussianReal_zero_var, zero_add, gaussianChannelOutputDensity_dirac]
  · rw [gaussianReal_of_var_ne_zero m₁ hQ, gaussianPDF_def,
      gaussianChannelOutputDensity_withDensity
        (measurable_gaussianPDFReal m₁ Q).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg m₁ Q x),
      integral_gaussianPDFReal_mul_gaussianPDFReal m₁ y (pos_iff_ne_zero.mpr hQ)
        (pos_iff_ne_zero.mpr hN)]

/-- Closed-form posterior numerator for a Gaussian prior $\mathcal{N}(m_1, Q)$
($Q \ge 0$, $N \ne 0$). -/
theorem gaussianChannelPosteriorNum_gaussianReal (m₁ : ℝ) (Q : ℝ≥0) {N : ℝ≥0} (hN : N ≠ 0)
    (y : ℝ) :
    gaussianChannelPosteriorNum (gaussianReal m₁ Q) N y =
      ((m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N)) * gaussianPDFReal m₁ (Q + N) y := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · have hN' : (N : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hN
    rw [gaussianReal_zero_var, zero_add, NNReal.coe_zero, mul_zero, add_zero, zero_add,
      mul_div_cancel_right₀ _ hN', gaussianChannelPosteriorNum_dirac]
  · rw [gaussianReal_of_var_ne_zero m₁ hQ, gaussianPDF_def,
      gaussianChannelPosteriorNum_withDensity
        (measurable_gaussianPDFReal m₁ Q).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg m₁ Q x)]
    simp_rw [mul_assoc]
    exact integral_mul_gaussianPDFReal_mul_gaussianPDFReal m₁ y (pos_iff_ne_zero.mpr hQ)
      (pos_iff_ne_zero.mpr hN)

/-- Wiener linear MMSE formula for a Gaussian prior $\mathcal{N}(m_1, Q)$ ($Q \ge 0$, $N \ne 0$):
$\eta(y) = (m_1 N + Q y) / (Q + N)$. -/
theorem gaussianChannelBayesEstimator_gaussianReal (m₁ : ℝ) (Q : ℝ≥0) {N : ℝ≥0} (hN : N ≠ 0)
    (y : ℝ) :
    gaussianChannelBayesEstimator (gaussianReal m₁ Q) N y =
      (m₁ * (N : ℝ) + y * (Q : ℝ)) / ((Q : ℝ) + N) := by
  have hQN : Q + N ≠ 0 := fun h ↦ hN (add_eq_zero.mp h).2
  rw [gaussianChannelBayesEstimator_apply, gaussianChannelPosteriorNum_gaussianReal m₁ Q hN y,
    gaussianChannelOutputDensity_gaussianReal m₁ Q hN y,
    mul_div_cancel_right₀ _ (gaussianPDFReal_pos m₁ (Q + N) y hQN).ne']

/-! ### Conditional expectation, Tweedie bridge, Bayes MMSE integral, and optimality -/

/-- Pointwise Cauchy–Schwarz bound
$g_Y(y)^2 / f_Y(y) \le \int x^2 \phi_{x, N}(y)\,\mathrm{d}\mu_X(x)$ for any finite input measure
$\mu_X$ with finite second moment. -/
theorem gaussianChannelPosteriorNum_sq_div_le (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (h2 : MemLp id 2 μ_X) (N : ℝ≥0) (y : ℝ) :
    (gaussianChannelPosteriorNum μ_X N y) ^ 2 / gaussianChannelOutputDensity μ_X N y ≤
      ∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X := by
  set f := gaussianChannelOutputDensity μ_X N y
  set g := gaussianChannelPosteriorNum μ_X N y
  have hf_nonneg : 0 ≤ f := gaussianChannelOutputDensity_nonneg μ_X N y
  rcases hf_nonneg.eq_or_lt with h0 | hf_pos
  · rw [← h0, div_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (gaussianPDFReal_nonneg x N y)
  · rw [div_le_iff₀ hf_pos]
    have h1 : Integrable id μ_X := h2.integrable one_le_two
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ_X := h2.integrable_sq
    have hi0 : Integrable (fun x : ℝ ↦ g ^ 2 * gaussianPDFReal x N y) μ_X :=
      (integrable_gaussianPDFReal_left μ_X N y).const_mul (g ^ 2)
    have hi1 : Integrable (fun x : ℝ ↦ 2 * f * g * (x * gaussianPDFReal x N y)) μ_X :=
      (integrable_mul_gaussianPDFReal_left h1 N y).const_mul (2 * f * g)
    have hi2 : Integrable (fun x : ℝ ↦ f ^ 2 * (x ^ 2 * gaussianPDFReal x N y)) μ_X :=
      (integrable_pow_mul_gaussianPDFReal_left hsq N y).const_mul (f ^ 2)
    have hnonneg : 0 ≤ ∫ x, (x * f - g) ^ 2 * gaussianPDFReal x N y ∂μ_X :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg x N y)
    have hlin : ∫ x, (x * f - g) ^ 2 * gaussianPDFReal x N y ∂μ_X =
        f ^ 2 * (∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X) - 2 * f * g * g + g ^ 2 * f := by
      have hi21 : Integrable (fun x : ℝ ↦ f ^ 2 * (x ^ 2 * gaussianPDFReal x N y) -
          2 * f * g * (x * gaussianPDFReal x N y)) μ_X := hi2.sub hi1
      have hexpand : (fun x : ℝ ↦ (x * f - g) ^ 2 * gaussianPDFReal x N y) =
          fun x : ℝ ↦ (f ^ 2 * (x ^ 2 * gaussianPDFReal x N y) -
            2 * f * g * (x * gaussianPDFReal x N y)) + g ^ 2 * gaussianPDFReal x N y := by
        ext x
        ring
      rw [hexpand, integral_add hi21 hi0, integral_sub hi2 hi1, integral_const_mul,
        integral_const_mul, integral_const_mul]
      rfl
    rw [hlin] at hnonneg
    have hfac : f * ((∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X) * f - g ^ 2) =
        f ^ 2 * (∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X) - 2 * f * g * g + g ^ 2 * f := by ring
    have hsub_nonneg : 0 ≤ (∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X) * f - g ^ 2 :=
      nonneg_of_mul_nonneg_right (hfac.symm ▸ hnonneg) hf_pos
    linarith

/-- Global Lebesgue integrability of $y \mapsto g_Y(y)^2 / f_Y(y)$ for any finite input measure
$\mu_X$ with finite second moment. -/
theorem integrable_gaussianChannelPosteriorNum_sq_div (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (h2 : MemLp id 2 μ_X) (N : ℝ≥0) :
    Integrable
      (fun y ↦ (gaussianChannelPosteriorNum μ_X N y) ^ 2 / gaussianChannelOutputDensity μ_X N y)
      volume := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp_rw [gaussianChannelOutputDensity_zero_var, div_zero]
    exact integrable_zero _ _ _
  · have hmaj : Integrable (fun y ↦ ∫ x, x ^ 2 * gaussianPDFReal x N y ∂μ_X) volume :=
      (integrable_pow_mul_gaussianPDFReal_prod (μ_X := μ_X) (k := 2)
        h2.integrable_sq hN).integral_prod_right
    have hm : Measurable
        (fun y ↦ (gaussianChannelPosteriorNum μ_X N y) ^ 2 /
          gaussianChannelOutputDensity μ_X N y) :=
      ((measurable_gaussianChannelPosteriorNum μ_X N).pow_const 2).div
        (measurable_gaussianChannelOutputDensity μ_X N)
    refine hmaj.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ (gaussianChannelPosteriorNum μ_X N y) ^ 2 /
        gaussianChannelOutputDensity μ_X N y :=
      div_nonneg (sq_nonneg _) (gaussianChannelOutputDensity_nonneg μ_X N y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact gaussianChannelPosteriorNum_sq_div_le μ_X h2 N y

/-- Square-integrability of `gaussianChannelBayesEstimator μ_X N` under the convolved output law
$\mu_X * \mathcal{N}(0, N)$ when $\mu_X$ is finite with finite second moment. -/
theorem memLp_gaussianChannelBayesEstimator_two (μ_X : Measure ℝ) [IsFiniteMeasure μ_X]
    (h2 : MemLp id 2 μ_X) (N : ℝ≥0) :
    MemLp (gaussianChannelBayesEstimator μ_X N) 2 (μ_X ∗ gaussianReal 0 N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show gaussianChannelBayesEstimator μ_X 0 = fun _ ↦ 0 from
      funext (gaussianChannelBayesEstimator_zero_var μ_X)]
    exact MemLp.zero
  · rw [memLp_two_iff_integrable_sq
      (measurable_gaussianChannelBayesEstimator μ_X N).aestronglyMeasurable,
      conv_gaussianReal_eq_withDensity μ_X hN,
      integrable_withDensity_iff
        (measurable_gaussianChannelOutputDensity μ_X N).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_gaussianChannelPosteriorNum_sq_div μ_X h2 N).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianChannelOutputDensity_nonneg μ_X N y),
      gaussianChannelBayesEstimator_apply]
    rcases (gaussianChannelOutputDensity_nonneg μ_X N y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · field_simp [hpos.ne']

/-- Square-integrability of $\omega \mapsto \eta(X(\omega) + Z(\omega))$ under $P$ when
$X \in L^2(P)$ is independent of $Z \sim \mathcal{N}(0, N)$. -/
theorem memLp_gaussianChannelBayesEstimator_comp_add_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) :
    MemLp (fun ω ↦ gaussianChannelBayesEstimator (P.map X) N (X ω + Z ω)) 2 P := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp_rw [gaussianChannelBayesEstimator_zero_var]
    exact MemLp.zero
  · have hZaem : AEMeasurable Z P := aemeasurable_of_map_eq_gaussianReal hZ hN
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
    have h2_map : MemLp id 2 (P.map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
    have hconv := memLp_gaussianChannelBayesEstimator_two (P.map X) h2_map N
    rw [← hZ, ← map_add_eq_conv_of_indepFun hIndep hX.aemeasurable hZaem] at hconv
    exact (memLp_map_measure_iff
      (measurable_gaussianChannelBayesEstimator (P.map X) N).aestronglyMeasurable
      (hX.aemeasurable.add hZaem)).mp hconv

/-- Second moment of `gaussianChannelBayesEstimator μ_X N` under $\mu_X * \mathcal{N}(0, N)$
equals the Lebesgue integral $\int_{\mathbb{R}} g_Y(y)^2 / f_Y(y)\,\mathrm{d}y$. -/
theorem integral_gaussianChannelBayesEstimator_sq_conv (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] {N : ℝ≥0} (hN : N ≠ 0) :
    ∫ y, (gaussianChannelBayesEstimator μ_X N y) ^ 2 ∂(μ_X ∗ gaussianReal 0 N) =
      ∫ y, (gaussianChannelPosteriorNum μ_X N y) ^ 2 / gaussianChannelOutputDensity μ_X N y := by
  rw [conv_gaussianReal_eq_withDensity μ_X hN,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianChannelOutputDensity μ_X N).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpos := gaussianChannelOutputDensity_pos μ_X hN y
  dsimp only
  rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, gaussianChannelBayesEstimator_apply]
  field_simp [hpos.ne']

/-- Almost-everywhere posterior-mean representation of the conditional expectation
$P[X \mid \sigma(X + Z)]$ for any integrable input $X \in L^1(P)$ independent of
$Z \sim \mathcal{N}(0, N)$ ($N \ne 0$) with measurable channel output $X + Z$. -/
theorem condExp_add_gaussianReal_ae_eq_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : Integrable X P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ gaussianChannelBayesEstimator (P.map X) N (X ω + Z ω) := by
  set Y : Ω → ℝ := fun ω ↦ X ω + Z ω
  set f : ℝ → ℝ := gaussianChannelOutputDensity (P.map X) N
  set g : ℝ → ℝ := gaussianChannelPosteriorNum (P.map X) N
  set η : ℝ → ℝ := gaussianChannelBayesEstimator (P.map X) N
  have hZaem : AEMeasurable Z P := aemeasurable_of_map_eq_gaussianReal hZ hN
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have h1_map : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hmY : MeasurableSpace.comap Y inferInstance ≤ ‹MeasurableSpace Ω› := hYZ.comap_le
  have : IsFiniteMeasure (P.trim hmY) := isFiniteMeasure_trim hmY
  have hY_law : P.map Y = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) :=
    map_add_eq_withDensity_gaussianChannelOutputDensity hIndep hX.aemeasurable hZ hN
  have hη_meas : Measurable η := measurable_gaussianChannelBayesEstimator (P.map X) N
  have hη_int_map : Integrable η (P.map Y) := by
    rw [hY_law, integrable_withDensity_iff
      (measurable_gaussianChannelOutputDensity (P.map X) N).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_gaussianChannelPosteriorNum (P.map X) h1_map hN).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpos : 0 < f y := gaussianChannelOutputDensity_pos (P.map X) hN y
    dsimp only [η, f, g]
    rw [ENNReal.toReal_ofReal hpos.le, gaussianChannelBayesEstimator_apply,
      div_mul_cancel₀ _ hpos.ne']
  have hηY_int : Integrable (fun ω ↦ η (Y ω)) P :=
    (integrable_map_measure hη_meas.aestronglyMeasurable hYZ.aemeasurable).mp hη_int_map
  have hηY_mY : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω ↦ η (Y ω)) :=
    hη_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmY hX
    (fun s _ _ ↦ hηY_int.integrableOn) (fun s hs _ ↦ ?_) hηY_mY.aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have hlhs : ∫ ω in Y ⁻¹' B, η (Y ω) ∂P = ∫ y in B, g y ∂volume := by
    rw [← integral_indicator (hYZ hB)]
    have hind_eq (ω : Ω) : (Y ⁻¹' B).indicator (fun ω' ↦ η (Y ω')) ω = B.indicator η (Y ω) :=
      Set.indicator_comp_right Y (s := B) (g := η) (x := ω)
    simp_rw [hind_eq]
    rw [← integral_map hYZ.aemeasurable (hη_meas.indicator hB).aestronglyMeasurable,
      hY_law, integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianChannelOutputDensity (P.map X) N).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpos : 0 < f y := gaussianChannelOutputDensity_pos (P.map X) hN y
    dsimp only [η, f, g]
    rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy, gaussianChannelBayesEstimator_apply]
      exact mul_div_cancel₀ _ hpos.ne'
    · simp [hy]
  have hrhs : ∫ ω in Y ⁻¹' B, X ω ∂P = ∫ y in B, g y ∂volume := by
    rw [← integral_indicator (hYZ hB)]
    let Φ : Ω → ℝ × ℝ := fun ω ↦ (X ω, Z ω)
    let H : ℝ × ℝ → ℝ := ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' B).indicator Prod.fst
    have hΦ : AEMeasurable Φ P := hX.aemeasurable.prodMk hZaem
    have hH_meas : Measurable H := measurable_fst.indicator (measurable_add hB)
    have hcomp (ω : Ω) : (Y ⁻¹' B).indicator X ω = H (Φ ω) := by
      by_cases hω : X ω + Z ω ∈ B
      · simp [Y, Φ, H, hω]
      · simp [Y, Φ, H, hω]
    have hΦ_law : P.map Φ = (P.map X).prod (gaussianReal 0 N) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZaem).mp hIndep, hZ]
    have hH_int : Integrable H ((P.map X).prod (gaussianReal 0 N)) := by
      have hfst : Integrable (Prod.fst : ℝ × ℝ → ℝ) ((P.map X).prod (gaussianReal 0 N)) :=
        (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
          (by simpa using h1_map)
      exact hfst.indicator (measurable_add hB)
    simp_rw [hcomp]
    rw [← integral_map hΦ hH_meas.aestronglyMeasurable, hΦ_law, integral_prod _ hH_int]
    have hinner (x : ℝ) : ∫ z, H (x, z) ∂gaussianReal 0 N =
        ∫ y, B.indicator (fun y ↦ x * gaussianPDFReal x N y) y ∂volume := by
      have hH_xz : (fun z : ℝ ↦ H (x, z)) = fun z : ℝ ↦ B.indicator (fun _ ↦ x) (x + z) := by
        ext z
        by_cases hz : x + z ∈ B <;> simp [H, hz]
      rw [hH_xz, ← integral_map (measurable_const_add x).aemeasurable
          (measurable_const.indicator hB).aestronglyMeasurable,
        show (gaussianReal 0 N).map (x + ·) = gaussianReal x N by
          rw [gaussianReal_map_const_add, zero_add],
        gaussianReal_of_var_ne_zero x hN,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF x N)
          (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg x N y), smul_eq_mul]
      by_cases hy : y ∈ B <;> simp [hy, mul_comm]
    simp_rw [hinner]
    have hK_int : Integrable (Function.uncurry fun x y : ℝ ↦
        B.indicator (fun y' ↦ x * gaussianPDFReal x N y') y) ((P.map X).prod volume) := by
      have h1_pow : Integrable (fun x : ℝ ↦ x ^ 1) (P.map X) :=
        h1_map.congr (Filter.Eventually.of_forall fun x ↦ (pow_one x).symm)
      have hbase : Integrable (fun p : ℝ × ℝ ↦ p.1 * gaussianPDFReal p.1 N p.2)
          ((P.map X).prod volume) := by
        simpa only [pow_one] using integrable_pow_mul_gaussianPDFReal_prod h1_pow hN
      refine (hbase.indicator (measurable_snd hB)).congr
        (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
      by_cases hy : y ∈ B <;> simp [Function.uncurry, hy]
    rw [integral_integral_swap hK_int, ← integral_indicator hB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp [hy, g, gaussianChannelPosteriorNum_apply]
    · simp [hy]
  rw [hlhs, hrhs]

/-- Almost-everywhere posterior-mean representation of the conditional expectation
$P[X \mid \sigma(X + Z)]$ for $X \in L^2(P)$ independent of $Z \sim \mathcal{N}(0, N)$ ($N \ne 0$)
with measurable channel output $X + Z$. -/
theorem condExp_add_gaussianReal_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ gaussianChannelBayesEstimator (P.map X) N (X ω + Z ω) :=
  condExp_add_gaussianReal_ae_eq_of_integrable (hX.integrable one_le_two) hIndep hZ hYZ hN

/-- Equality in $L^2(\mu_X * \mathcal{N}(0, N))$ between `InformationTheory.tweedieEstimator` and
the $L^2$ class of `gaussianChannelBayesEstimator μ_X N`. -/
theorem tweedieEstimator_eq_toLp_gaussianChannelBayesEstimator (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] (h2 : MemLp id 2 μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    InformationTheory.tweedieEstimator μ_X h2 hN =
      (memLp_gaussianChannelBayesEstimator_two μ_X h2 N).toLp
        (gaussianChannelBayesEstimator μ_X N) := by
  set P : Measure (ℝ × ℝ) := μ_X.prod (gaussianReal 0 N)
  set tw := InformationTheory.tweedieEstimator μ_X h2 hN
  set η_Lp := (memLp_gaussianChannelBayesEstimator_two μ_X h2 N).toLp
    (gaussianChannelBayesEstimator μ_X N)
  set g : Lp ℝ 2 (μ_X ∗ gaussianReal 0 N) := tw - η_Lp
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := h2.comp_measurePreserving measurePreserving_fst
  have hIndep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  have hX_map : P.map Prod.fst = μ_X := by simp [P]
  have hZ_map : P.map Prod.snd = gaussianReal 0 N := by simp [P]
  have hcond := condExp_add_gaussianReal_ae_eq hX hIndep hZ_map measurable_add hN
  rw [hX_map] at hcond
  have hη_ae : (fun p : ℝ × ℝ ↦ η_Lp (p.1 + p.2)) =ᵐ[P]
      fun p : ℝ × ℝ ↦ gaussianChannelBayesEstimator μ_X N (p.1 + p.2) :=
    InformationTheory.ae_eq_comp_add_prod
      (memLp_gaussianChannelBayesEstimator_two μ_X h2 N).coeFn_toLp
  have hg_memLp : MemLp (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) 2 P :=
    (memLp_map_measure_iff (Lp.aestronglyMeasurable g) measurable_add.aemeasurable).mp
      (Lp.memLp g)
  have hg_meas : AEStronglyMeasurable[MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1 + p.2)
      inferInstance] (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) P := by
    obtain ⟨g₀, hg₀_meas, hg₀_ae⟩ := (Lp.aestronglyMeasurable g)
    refine ⟨fun p ↦ g₀ (p.1 + p.2),
      hg₀_meas.comp_measurable (Measurable.of_comap_le le_rfl), ?_⟩
    exact InformationTheory.ae_eq_comp_add_prod hg₀_ae
  have horth_cond := integral_inner_sub_condExp_eq_zero (μ := P)
    (hm := measurable_add.comap_le) hX hg_meas hg_memLp
  have horth_η : ∫ p, (p.1 - η_Lp (p.1 + p.2)) * g (p.1 + p.2) ∂P = 0 := by
    refine (integral_congr_ae ?_).trans horth_cond
    filter_upwards [hcond, hη_ae] with p hp1 hp2
    rw [hp1, ← hp2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  have horth_tw : ∫ p, (p.1 - tw (p.1 + p.2)) * g (p.1 + p.2) ∂P = 0 :=
    InformationTheory.integral_sub_tweedieEstimator_mul_eq_zero μ_X h2 hN g
  have hint_η : Integrable (fun p : ℝ × ℝ ↦ (p.1 - η_Lp (p.1 + p.2)) * g (p.1 + p.2)) P := by
    have hη_mem : MemLp (fun p : ℝ × ℝ ↦ η_Lp (p.1 + p.2)) 2 P :=
      (memLp_map_measure_iff (Lp.aestronglyMeasurable η_Lp) measurable_add.aemeasurable).mp
        (Lp.memLp η_Lp)
    exact (hX.sub hη_mem).integrable_mul hg_memLp
  have hint_tw : Integrable (fun p : ℝ × ℝ ↦ (p.1 - tw (p.1 + p.2)) * g (p.1 + p.2)) P := by
    have htw_mem : MemLp (fun p : ℝ × ℝ ↦ tw (p.1 + p.2)) 2 P :=
      (memLp_map_measure_iff (Lp.aestronglyMeasurable tw) measurable_add.aemeasurable).mp
        (Lp.memLp tw)
    exact (hX.sub htw_mem).integrable_mul hg_memLp
  have hdiff_zero : ∫ p, (tw (p.1 + p.2) - η_Lp (p.1 + p.2)) * g (p.1 + p.2) ∂P = 0 := by
    have hsub := congr_arg₂ (· - ·) horth_η horth_tw
    rw [sub_zero, ← integral_sub hint_η hint_tw] at hsub
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans hsub
    change (tw (p.1 + p.2) - η_Lp (p.1 + p.2)) * g (p.1 + p.2) =
      (p.1 - η_Lp (p.1 + p.2)) * g (p.1 + p.2) - (p.1 - tw (p.1 + p.2)) * g (p.1 + p.2)
    ring
  have hg_sub_ae : (fun p : ℝ × ℝ ↦ tw (p.1 + p.2) - η_Lp (p.1 + p.2)) =ᵐ[P]
      fun p : ℝ × ℝ ↦ g (p.1 + p.2) :=
    (InformationTheory.ae_eq_comp_add_prod (Lp.coeFn_sub tw η_Lp)).symm
  have hg_sq_prod : ∫ p, (g (p.1 + p.2)) ^ 2 ∂P = 0 := by
    refine (integral_congr_ae ?_).trans hdiff_zero
    filter_upwards [hg_sub_ae] with p hp
    rw [← hp, sq]
  have hg_sq_conv : ∫ y, (g y) ^ 2 ∂(μ_X ∗ gaussianReal 0 N) = 0 :=
    (integral_map measurable_add.aemeasurable
      ((Lp.aestronglyMeasurable g).pow 2)).trans hg_sq_prod
  have hnorm_zero : ‖g‖ ^ 2 = 0 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using hg_sq_conv
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

/-- Almost-everywhere equality under $\mu_X * \mathcal{N}(0, N)$ between
`InformationTheory.tweedieEstimator` and `gaussianChannelBayesEstimator`. -/
theorem tweedieEstimator_ae_eq_gaussianChannelBayesEstimator (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] (h2 : MemLp id 2 μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    (InformationTheory.tweedieEstimator μ_X h2 hN : ℝ → ℝ) =ᵐ[μ_X ∗ gaussianReal 0 N]
      gaussianChannelBayesEstimator μ_X N := by
  rw [tweedieEstimator_eq_toLp_gaussianChannelBayesEstimator μ_X h2 hN]
  exact (memLp_gaussianChannelBayesEstimator_two μ_X h2 N).coeFn_toLp

/-- Second moment of the conditional expectation $P[X \mid \sigma(X + Z)]$ expressed as the
Lebesgue integral $\int_{\mathbb{R}} g_Y(y)^2 / f_Y(y)\,\mathrm{d}y$. -/
theorem integral_condExp_add_gaussianReal_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    ∫ ω, (P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
      ∫ y, (gaussianChannelPosteriorNum (P.map X) N y) ^ 2 /
        gaussianChannelOutputDensity (P.map X) N y := by
  have hZaem : AEMeasurable Z P := aemeasurable_of_map_eq_gaussianReal hZ hN
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hcond := condExp_add_gaussianReal_ae_eq hX hIndep hZ hYZ hN
  have hsq_ae : (fun ω ↦ (P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω)
      inferInstance] ω) ^ 2) =ᵐ[P]
      fun ω ↦ (gaussianChannelBayesEstimator (P.map X) N (X ω + Z ω)) ^ 2 := by
    filter_upwards [hcond] with ω hω
    rw [hω]
  rw [integral_congr_ae hsq_ae,
    ← integral_map hYZ.aemeasurable
      ((measurable_gaussianChannelBayesEstimator (P.map X) N).pow_const 2).aestronglyMeasurable,
    map_add_eq_conv_of_indepFun hIndep hX.aemeasurable hZaem, hZ,
    integral_gaussianChannelBayesEstimator_sq_conv (P.map X) hN]

/-- Exact Bayes-integral MMSE representation on an arbitrary probability space $(\Omega, P)$:
$\mathbb{E}[(X - \mathbb{E}[X \mid X + Z])^2] =
\mathbb{E}[X^2] - \int g_Y(y)^2 / f_Y(y)\,\mathrm{d}y$. -/
theorem integral_sub_condExp_add_gaussianReal_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
      (∫ ω, X ω ^ 2 ∂P) -
        ∫ y, (gaussianChannelPosteriorNum (P.map X) N y) ^ 2 /
          gaussianChannelOutputDensity (P.map X) N y := by
  rw [integral_sub_condExp_sq hYZ.comap_le hX,
    integral_condExp_add_gaussianReal_sq hX hIndep hZ hYZ hN]

/-- Exact Bayes-integral representation of `InformationTheory.gaussianMMSE`. -/
theorem gaussianMMSE_eq_sub_integral_posteriorNum_sq_div (μ_X : Measure ℝ)
    [IsProbabilityMeasure μ_X] (h2 : MemLp id 2 μ_X) {N : ℝ≥0} (hN : N ≠ 0) :
    InformationTheory.gaussianMMSE μ_X h2 hN =
      (∫ x, x ^ 2 ∂μ_X) -
        ∫ y, (gaussianChannelPosteriorNum μ_X N y) ^ 2 /
          gaussianChannelOutputDensity μ_X N y := by
  set P : Measure (ℝ × ℝ) := μ_X.prod (gaussianReal 0 N)
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := h2.comp_measurePreserving measurePreserving_fst
  have hIndep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P])
  have hX_map : P.map Prod.fst = μ_X := by simp [P]
  have hZ_map : P.map Prod.snd = gaussianReal 0 N := by simp [P]
  have hcond := condExp_add_gaussianReal_ae_eq hX hIndep hZ_map measurable_add hN
  rw [hX_map] at hcond
  have htw_ae := InformationTheory.ae_eq_comp_add_prod
    (tweedieEstimator_ae_eq_gaussianChannelBayesEstimator μ_X h2 hN)
  rw [InformationTheory.gaussianMMSE_def]
  have hcongr : ∫ p, (p.1 - InformationTheory.tweedieEstimator μ_X h2 hN (p.1 + p.2)) ^ 2 ∂P =
      ∫ p, (p.1 - P[Prod.fst | MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1 + p.2)
        inferInstance] p) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [htw_ae, hcond] with p hp1 hp2
    rw [hp1, ← hp2]
  rw [hcongr, integral_sub_condExp_add_gaussianReal_sq hX hIndep hZ_map measurable_add hN, hX_map]
  congr 1
  have hsq_map : ∫ p, (p.1 : ℝ) ^ 2 ∂P = ∫ x, x ^ 2 ∂(P.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [hsq_map, hX_map]

/-- Identification of the conditional-expectation MMSE
$\mathbb{E}[(X - \mathbb{E}[X \mid X + Z])^2]$ with `InformationTheory.gaussianMMSE`. -/
theorem integral_sub_condExp_add_gaussianReal_sq_eq_gaussianMMSE {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    let _ : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
    ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
      InformationTheory.gaussianMMSE (P.map X)
        ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX) hN := by
  intro
  have h2_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [integral_sub_condExp_add_gaussianReal_sq hX hIndep hZ hYZ hN,
    gaussianMMSE_eq_sub_integral_posteriorNum_sq_div (P.map X) h2_map hN]
  congr 1
  exact (integral_map hX.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm

/-- Bridge between one-dimensional `ProbabilityTheory.mmseGiven` on `EuclideanSpace ℝ (Fin 1)` and
the scalar conditional-expectation mean-square error. -/
theorem mmseGiven_toLp_fin_one {Ω F : Type*} [MeasurableSpace Ω] [mF : MeasurableSpace F]
    (P : Measure Ω) {X : Ω → ℝ} (hX : Integrable X P) (Y : Ω → F) :
    mmseGiven P (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X ω)) Y =
      ∫ ω, (X ω - P[X | mF.comap Y] ω) ^ 2 ∂P := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toContinuousLinearMap
  have hL_apply (r : ℝ) : L r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) := by
    change WithLp.toLp 2 ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm r) = _
    congr 1
  have hL_norm_sq (r : ℝ) : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ ^ 2 = r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  have hcomp : (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X ω)) = L ∘ X :=
    funext fun ω ↦ (hL_apply (X ω)).symm
  have hcond_ae := L.comp_condExp_comm (m := mF.comap Y) hX
  rw [mmseGiven_def, mmse_def]
  simp only [Nat.cast_one, div_self one_ne_zero, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcond_ae] with ω hω
  have hω' : L (P[X | mF.comap Y] ω) =
      P[fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X ω') | mF.comap Y] ω := by
    simpa only [Function.comp_apply, hcomp] using hω
  rw [← hω', ← hL_apply (X ω), ← map_sub, hL_apply, hL_norm_sq]

/-- Exact Bayes-integral MMSE representation for one-dimensional `ProbabilityTheory.mmseGiven` on
an additive Gaussian channel $Y = X + Z$. -/
theorem mmseGiven_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hIndep : IndepFun X Z P) {N : ℝ≥0}
    (hZ : P.map Z = gaussianReal 0 N) (hYZ : Measurable (fun ω ↦ X ω + Z ω)) (hN : N ≠ 0) :
    mmseGiven P (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ X ω)) (fun ω ↦ X ω + Z ω) =
      (∫ ω, X ω ^ 2 ∂P) -
        ∫ y, (gaussianChannelPosteriorNum (P.map X) N y) ^ 2 /
          gaussianChannelOutputDensity (P.map X) N y := by
  rw [mmseGiven_toLp_fin_one P (hX.integrable one_le_two) (fun ω ↦ X ω + Z ω),
    integral_sub_condExp_add_gaussianReal_sq hX hIndep hZ hYZ hN]

/-- Bochner $L^2$ Bayes optimality of $P[X \mid \sigma(X + Z)]$ over all Borel-measurable
estimators $\gamma : \mathbb{R} \to \mathbb{R}$ with $\gamma(X + Z) \in L^2(P)$. -/
theorem integral_sub_condExp_add_gaussianReal_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hYZ : Measurable (fun ω ↦ X ω + Z ω))
    {γ : ℝ → ℝ} (hγ : Measurable γ) (hγ2 : MemLp (fun ω ↦ γ (X ω + Z ω)) 2 P) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] ω) ^ 2 ∂P ≤
      ∫ ω, (X ω - γ (X ω + Z ω)) ^ 2 ∂P :=
  integral_sub_condExp_sq_le hYZ.comap_le hX
    (hγ.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
    hγ2

/-- Extended $\mathbb{R}_{\ge 0}^\infty$ Bayes optimality of $P[X \mid \sigma(X + Z)]$ over all
Borel-measurable estimators $\gamma : \mathbb{R} \to \mathbb{R}$, without any square-integrability
assumption on $\gamma(X + Z)$. -/
theorem lintegral_sub_condExp_add_gaussianReal_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hYZ : Measurable (fun ω ↦ X ω + Z ω))
    {γ : ℝ → ℝ} (hγ : Measurable γ) :
    ∫⁻ ω, ENNReal.ofReal
        ((X ω - P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance] ω) ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((X ω - γ (X ω + Z ω)) ^ 2) ∂P := by
  by_cases htop : ∫⁻ ω, ENNReal.ofReal ((X ω - γ (X ω + Z ω)) ^ 2) ∂P = ⊤
  · rw [htop]
    exact le_top
  · have hsub_meas : AEStronglyMeasurable (fun ω ↦ X ω - γ (X ω + Z ω)) P :=
      hX.aestronglyMeasurable.sub (hγ.comp hYZ).aestronglyMeasurable
    have hsub_sq_int : Integrable (fun ω ↦ (X ω - γ (X ω + Z ω)) ^ 2) P := by
      refine ⟨hsub_meas.pow 2, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)]
      exact lt_top_iff_ne_top.mpr htop
    have hsub_memLp : MemLp (fun ω ↦ X ω - γ (X ω + Z ω)) 2 P :=
      (memLp_two_iff_integrable_sq hsub_meas).mpr hsub_sq_int
    have hγ2 : MemLp (fun ω ↦ γ (X ω + Z ω)) 2 P :=
      (hX.sub hsub_memLp).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
        change X ω - (X ω - γ (X ω + Z ω)) = γ (X ω + Z ω)
        ring)
    have hcond_sq_int : Integrable
        (fun ω ↦ (X ω - P[X | MeasurableSpace.comap (fun ω ↦ X ω + Z ω)
          inferInstance] ω) ^ 2) P :=
      (hX.sub (hX.condExp
        (m := MeasurableSpace.comap (fun ω ↦ X ω + Z ω) inferInstance) one_le_two)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hcond_sq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hsub_sq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sub_condExp_add_gaussianReal_sq_le hX hYZ hγ hγ2)

end PaperLib.ProbabilityTheory
