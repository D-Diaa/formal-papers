module

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Probability.Queueing.GaussianSmoothed
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Censoring
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Zero-Inflated Rectified Gaussians and Mixed-Poisson Generating Functions

This module develops the analytic and probabilistic infrastructure for lower-rectified Gaussian
distributions, conditional exponential-tilting MGF identities, stochastic monotonicity of
rectified compound Poisson-Exponential differences, and entire complex probability generating
functions for mixed-Poisson laws driven by rectified Gaussian rates.

## Main declarations

* `ProbabilityTheory.stdNormalCDFC`: entire complex standard normal cumulative distribution
  function defined via `Complex.erf`, together with `stdNormalCDFC_zero`, `stdNormalCDFC_neg`,
  `analyticAt_stdNormalCDFC`, `analyticOnNhd_stdNormalCDFC`, and `stdNormalCDFC_ofReal`.
* `ProbabilityTheory.mem_integrableExpSet_comp_of_exp_tilting`,
  `ProbabilityTheory.mgf_comp_of_exp_tilting`: general conditional exponential-tilting MGF
  identity for Markov kernel mixtures.
* `ProbabilityTheory.rectifiedGaussianMeasure`: zero-inflated lower-rectified Gaussian law
  `max(0, ·)_* N(m, v)`, with censoring decomposition `rectifiedGaussianMeasure_eq_add`, exact
  MGF `mgf_id_rectifiedGaussianMeasure`, mean `integral_id_rectifiedGaussianMeasure`, variance
  `variance_id_rectifiedGaussianMeasure`, and strict monotonicity in mean and variance
  (`strictMono_integral_id_rectifiedGaussianMeasure_mean`,
  `strictMono_integral_id_rectifiedGaussianMeasure_var`).
* `ProbabilityTheory.rectifiedCompoundPoissonDiffMean`: expectation of
  `max(0, c₀ + a * r / θ + I₁ - I₂)` for independent `CP(r, Exp(θ))` variables, with
  monotonicity in the Poisson rate `r` and antitonicity in the exponential rate `θ`
  (`monotone_rectifiedCompoundPoissonDiffMean_rate`,
  `antitoneOn_rectifiedCompoundPoissonDiffMean_param`).
* `ProbabilityTheory.rectifiedGaussianRateMeasure`,
  `ProbabilityTheory.rectifiedGaussianPoissonMeasure`,
  `ProbabilityTheory.rectifiedGaussianPoissonPGF`: mixed-Poisson count law driven by a scaled
  rectified Gaussian rate, with its entire closed-form complex PGF
  (`analyticOnNhd_rectifiedGaussianPoissonPGF`, `hasSum_rectifiedGaussianPoissonPGF`,
  `tsum_rectifiedGaussianPoissonPGF`), exponential integrability, mean, and variance.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### 1. Complex standard normal cumulative distribution -/

section ComplexErf

/-- Complex standard normal cumulative distribution function
$\Phi_{\mathbb{C}}(z) = \frac{1 + \mathrm{erf}(z/\sqrt{2})}{2}$. -/
def stdNormalCDFC (z : ℂ) : ℂ :=
  (1 + Complex.erf (z / (√2 : ℂ))) / 2

/-- Definitional equation for `ProbabilityTheory.stdNormalCDFC`. -/
lemma stdNormalCDFC_def (z : ℂ) :
    stdNormalCDFC z = (1 + Complex.erf (z / (√2 : ℂ))) / 2 := rfl

/-- Midpoint value $\Phi_{\mathbb{C}}(0) = 1/2$. -/
@[simp, grind =]
lemma stdNormalCDFC_zero : stdNormalCDFC 0 = 1 / 2 := by
  simp [stdNormalCDFC_def]

/-- Reflection identity $\Phi_{\mathbb{C}}(-z) = 1 - \Phi_{\mathbb{C}}(z)$. -/
lemma stdNormalCDFC_neg (z : ℂ) : stdNormalCDFC (-z) = 1 - stdNormalCDFC z := by
  simp only [stdNormalCDFC_def, neg_div, Complex.erf_neg]
  ring

/-- `ProbabilityTheory.stdNormalCDFC` is analytic at every complex point. -/
theorem analyticAt_stdNormalCDFC (z : ℂ) : AnalyticAt ℂ stdNormalCDFC z := by
  have hdiff : Differentiable ℂ stdNormalCDFC := by
    have hlin : Differentiable ℂ (fun w : ℂ ↦ w / (√2 : ℂ)) := by fun_prop
    have hcomp : Differentiable ℂ (fun w : ℂ ↦ Complex.erf (w / (√2 : ℂ))) :=
      Complex.differentiable_erf.comp hlin
    exact ((differentiable_const (1 : ℂ)).add hcomp).div_const 2
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff) z (Set.mem_univ z)

/-- `ProbabilityTheory.stdNormalCDFC` is entire on `ℂ`. -/
theorem analyticOnNhd_stdNormalCDFC : AnalyticOnNhd ℂ stdNormalCDFC Set.univ :=
  fun z _ ↦ analyticAt_stdNormalCDFC z

/-- Restriction of `ProbabilityTheory.stdNormalCDFC` to the real line agrees with the standard
normal cumulative distribution function `cdf (gaussianReal 0 1)`. -/
@[simp]
theorem stdNormalCDFC_ofReal (x : ℝ) :
    stdNormalCDFC (x : ℂ) = (cdf (gaussianReal 0 1) x : ℂ) := by
  rw [stdNormalCDFC_def, cdf_gaussianReal_zero_one]
  rw [show (x : ℂ) / (√2 : ℂ) = ((x / √2 : ℝ) : ℂ) by push_cast; rfl, Complex.erf_ofReal]
  push_cast
  rfl

end ComplexErf

/-! ### 2. Conditional exponential-tilting MGF identity -/

section ConditionalTilting

variable {α : Type*} [MeasurableSpace α]

/-- If the conditional moment-generating function of a Markov kernel `κ` takes the exponential
form `C₁ * exp (C₂ * f v)` almost surely under `ρ` and `C₂ ∈ integrableExpSet f ρ`, then
`t ∈ integrableExpSet id (κ ∘ₘ ρ)`. -/
theorem mem_integrableExpSet_comp_of_exp_tilting (ρ : Measure α) (κ : Kernel α ℝ)
    {f : α → ℝ} (hf : Measurable f) {t C₁ C₂ : ℝ}
    (hκ : ∀ᵐ v ∂ρ, t ∈ integrableExpSet id (κ v) ∧ mgf id (κ v) t = C₁ * Real.exp (C₂ * f v))
    (hρ : C₂ ∈ integrableExpSet f ρ) :
    t ∈ integrableExpSet id (κ ∘ₘ ρ) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp [integrableExpSet]
  have hC₁ : 0 ≤ C₁ := by
    have : NeBot (ae ρ) := ae_neBot.mpr hρ0
    obtain ⟨v₀, _, hmgf₀⟩ := hκ.exists
    have hnonneg : 0 ≤ C₁ * Real.exp (C₂ * f v₀) := hmgf₀ ▸ mgf_nonneg
    exact nonneg_of_mul_nonneg_left hnonneg (Real.exp_pos _)
  rw [Measure.mem_integrableExpSet_bind_iff ρ κ.measurable.aemeasurable measurable_id]
  simp only [id_eq]
  have hinner :
      (fun v ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂κ v) =ᵐ[ρ]
        fun v ↦ ENNReal.ofReal (C₁ * Real.exp (C₂ * f v)) := by
    filter_upwards [hκ] with v ⟨hint_v, hmgf_v⟩
    have hint_v' : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (κ v) := by
      simpa [integrableExpSet] using hint_v
    have hpos : 0 ≤ᵐ[κ v] fun x : ℝ ↦ Real.exp (t * x) :=
      Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_v' hpos]
    simpa [mgf] using congrArg ENNReal.ofReal hmgf_v
  rw [lintegral_congr_ae hinner]
  have hprod : ∀ v, ENNReal.ofReal (C₁ * Real.exp (C₂ * f v)) =
      ENNReal.ofReal C₁ * ENNReal.ofReal (Real.exp (C₂ * f v)) :=
    fun v ↦ ENNReal.ofReal_mul hC₁
  simp_rw [hprod]
  rw [lintegral_const_mul _ (by fun_prop)]
  have hfin : (∫⁻ v, ENNReal.ofReal (Real.exp (C₂ * f v)) ∂ρ) < ∞ := by
    have h := hρ.lintegral_lt_top
    simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using h
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Conditional exponential-tilting MGF identity: if `mgf id (κ v) t = C₁ * exp (C₂ * f v)`
almost surely under `ρ` and `C₂ ∈ integrableExpSet f ρ`, then
`mgf id (κ ∘ₘ ρ) t = C₁ * mgf f ρ C₂`. -/
theorem mgf_comp_of_exp_tilting (ρ : Measure α) (κ : Kernel α ℝ)
    {f : α → ℝ} (hf : Measurable f) {t C₁ C₂ : ℝ}
    (hκ : ∀ᵐ v ∂ρ, t ∈ integrableExpSet id (κ v) ∧ mgf id (κ v) t = C₁ * Real.exp (C₂ * f v))
    (hρ : C₂ ∈ integrableExpSet f ρ) :
    mgf id (κ ∘ₘ ρ) t = C₁ * mgf f ρ C₂ := by
  have ht := mem_integrableExpSet_comp_of_exp_tilting ρ κ hf hκ hρ
  rw [Measure.mgf_bind ρ κ.measurable.aemeasurable id t ht]
  rw [integral_congr_ae (hκ.mono fun v hv ↦ hv.2), integral_const_mul, mgf]

/-- Pushforward form of `ProbabilityTheory.mgf_comp_of_exp_tilting`:
`mgf id (κ ∘ₘ ρ) t = C₁ * mgf id (ρ.map f) C₂`. -/
theorem mgf_comp_of_exp_tilting_map (ρ : Measure α) (κ : Kernel α ℝ)
    {f : α → ℝ} (hf : Measurable f) {t C₁ C₂ : ℝ}
    (hκ : ∀ᵐ v ∂ρ, t ∈ integrableExpSet id (κ v) ∧ mgf id (κ v) t = C₁ * Real.exp (C₂ * f v))
    (hρ : C₂ ∈ integrableExpSet f ρ) :
    mgf id (κ ∘ₘ ρ) t = C₁ * mgf id (ρ.map f) C₂ := by
  rw [mgf_comp_of_exp_tilting ρ κ hf hκ hρ, mgf, mgf,
    integral_map hf.aemeasurable (by fun_prop)]
  rfl

end ConditionalTilting

/-! ### 3. Zero-inflated lower-rectified Gaussian law -/

section RectifiedGaussian

/-- Zero-inflated lower-rectified Gaussian distribution $\mathcal{N}_+(m, v)$, defined as the
pushforward of `gaussianReal m v` under `x ↦ max 0 x`. -/
def rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal m v).map (fun x : ℝ ↦ max (0 : ℝ) x)

/-- Definitional equation for `ProbabilityTheory.rectifiedGaussianMeasure`. -/
lemma rectifiedGaussianMeasure_def (m : ℝ) (v : ℝ≥0) :
    rectifiedGaussianMeasure m v = (gaussianReal m v).map (fun x : ℝ ↦ max (0 : ℝ) x) := rfl

private lemma rectifiedGaussianMeasure_eq_projIci (m : ℝ) (v : ℝ≥0) :
    rectifiedGaussianMeasure m v =
      (gaussianReal m v).map (fun x : ℝ ↦ (Set.projIci (0 : ℝ) x : ℝ)) := rfl

/-- `ProbabilityTheory.rectifiedGaussianMeasure` is a probability measure. -/
instance isProbabilityMeasure_rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (rectifiedGaussianMeasure m v) :=
  ⟨by rw [rectifiedGaussianMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Decomposition of `ProbabilityTheory.rectifiedGaussianMeasure` into its atom at `0` and its
Gaussian upper tail on `(0, ∞)`. -/
theorem rectifiedGaussianMeasure_eq_add (m : ℝ) (v : ℝ≥0) :
    rectifiedGaussianMeasure m v =
      (gaussianReal m v) (Iic 0) • Measure.dirac 0 + (gaussianReal m v).restrict (Ioi 0) := by
  rw [rectifiedGaussianMeasure_eq_projIci]
  exact Measure.map_coe_projIci (gaussianReal m v) 0

/-- At variance zero, `ProbabilityTheory.rectifiedGaussianMeasure` is the point mass at
`max 0 m`. -/
@[simp]
theorem rectifiedGaussianMeasure_zero_var (m : ℝ) :
    rectifiedGaussianMeasure m 0 = Measure.dirac (max 0 m) := by
  rw [rectifiedGaussianMeasure_def, gaussianReal_zero_var, Measure.map_dirac' (by fun_prop)]

/-- Every exponential function `x ↦ exp (t * x)` is integrable against
`ProbabilityTheory.rectifiedGaussianMeasure`. -/
theorem integrable_exp_mul_rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (rectifiedGaussianMeasure m v) := by
  rw [rectifiedGaussianMeasure_eq_projIci, Measure.integrable_map_coe_projIci_iff]
  exact (integrable_exp_mul_gaussianReal (μ := m) (v := v) t).integrableOn

/-- The exponential-integrability domain of `ProbabilityTheory.rectifiedGaussianMeasure` is
`Set.univ`. -/
@[simp]
theorem integrableExpSet_id_rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) :
    integrableExpSet id (rectifiedGaussianMeasure m v) = Set.univ := by
  ext t
  simpa [integrableExpSet] using integrable_exp_mul_rectifiedGaussianMeasure m v t

/-- Exact moment-generating function of `ProbabilityTheory.rectifiedGaussianMeasure` for positive
variance `v ≠ 0`. -/
theorem mgf_id_rectifiedGaussianMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    mgf id (rectifiedGaussianMeasure m v) t =
      cdf (gaussianReal 0 1) (-m / √(v : ℝ)) +
        Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) *
          (1 - cdf (gaussianReal 0 1) (-m / √(v : ℝ) - √(v : ℝ) * t)) := by
  simp only [mgf, id_eq]
  rw [rectifiedGaussianMeasure_eq_projIci,
    Measure.integral_map_coe_projIci (gaussianReal m v) 0
      (integrable_exp_mul_gaussianReal (μ := m) (v := v) t).integrableOn]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, mul_one]
  have hleft : (gaussianReal m v).real (Iic 0) = cdf (gaussianReal 0 1) (-m / √(v : ℝ)) := by
    rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m hv 0, zero_sub]
  have hright :
      ∫ x in Ioi 0, Real.exp (t * x) ∂gaussianReal m v =
        Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) *
          (1 - cdf (gaussianReal 0 1) (-m / √(v : ℝ) - √(v : ℝ) * t)) := by
    rw [setIntegral_exp_mul_gaussianReal m v t (Ioi 0),
      measureReal_Ioi_gaussianReal_eq_cdf (m + v * t) hv 0]
    have hv_pos : (0 : ℝ) < √(v : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hsq : (v : ℝ) = √(v : ℝ) ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
    have harg : (m + (v : ℝ) * t - 0) / √(v : ℝ) = -(-m / √(v : ℝ) - √(v : ℝ) * t) := by
      generalize √(v : ℝ) = σ at hv_pos hsq ⊢
      rw [hsq]
      field_simp [hv_pos.ne']
      ring
    rw [harg, cdf_gaussianReal_zero_one_neg]
  rw [hleft, hright]

/-- Moment-generating function of `ProbabilityTheory.rectifiedGaussianMeasure` at zero variance. -/
theorem mgf_id_rectifiedGaussianMeasure_zero_var (m t : ℝ) :
    mgf id (rectifiedGaussianMeasure m 0) t = Real.exp (t * max 0 m) := by
  simp [mgf, rectifiedGaussianMeasure_zero_var]

/-- Every finite-order $L^p$ moment of `ProbabilityTheory.rectifiedGaussianMeasure` is finite. -/
theorem memLp_id_rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) (p : ℝ≥0) :
    MemLp id p (rectifiedGaussianMeasure m v) := by
  rw [rectifiedGaussianMeasure_def]
  refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ?_
  have hgauss : MemLp id (p : ℝ≥0∞) (gaussianReal m v) := memLp_id_gaussianReal p
  refine hgauss.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_def, id_eq, Real.norm_eq_abs]
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_left hx, abs_zero]
    exact abs_nonneg x
  · rw [max_eq_right hx.le]

private lemma toEReal_preimage_Ioo_zero_top_subset :
    Real.toEReal ⁻¹' Ioo (0 : EReal) ⊤ ⊆ Ioi (0 : ℝ) := fun _ hx ↦
  EReal.coe_lt_coe_iff.mp (by simpa using hx.1)

private lemma Ioi_zero_subset_toEReal_preimage_Icc :
    Ioi (0 : ℝ) ⊆ Real.toEReal ⁻¹' Icc (0 : EReal) ⊤ := fun _ hx ↦
  ⟨EReal.coe_le_coe_iff.mpr (le_of_lt hx), le_top⟩

private lemma var_mul_gaussianPDFReal_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (v : ℝ) * gaussianPDFReal m v 0 = √(v : ℝ) * gaussianPDFReal 0 1 (-m / √(v : ℝ)) := by
  have hv_pos : (0 : ℝ) < √(v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hsq : (v : ℝ) = √(v : ℝ) ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  simp only [gaussianPDFReal_def, sub_zero, zero_sub, NNReal.coe_one, mul_one]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), div_pow, ← hsq]
  have h2pi : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hmul : (v : ℝ) * ((√(2 * π) * √(v : ℝ))⁻¹ * Real.exp (-(-m) ^ 2 / (2 * (v : ℝ)))) =
      √(v : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-((-m) ^ 2 / (v : ℝ)) / 2)) := by
    have hcoeff : (v : ℝ) * (√(2 * π) * √(v : ℝ))⁻¹ = √(v : ℝ) * (√(2 * π))⁻¹ := by
      generalize √(v : ℝ) = σ at hv_pos hsq ⊢
      rw [hsq]
      field_simp [hv_pos.ne', h2pi.ne']
    have hexp : -(-m) ^ 2 / (2 * (v : ℝ)) = -((-m) ^ 2 / (v : ℝ)) / 2 := by ring
    rw [← mul_assoc, hcoeff, hexp, mul_assoc]
  simpa using hmul

private lemma integral_Ioi_eq_real_mul_truncatedNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), f x ∂gaussianReal m v) =
      (gaussianReal m v).real (Ioi 0) * ∫ x, f x ∂truncatedNormalMeasure m v (Ioi 0) := by
  rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  have hpos : 0 < (gaussianReal m v).real (Ioi 0) :=
    measureReal_gaussianReal_pos m hv (by norm_num : (0 : EReal) < ⊤)
      toEReal_preimage_Ioo_zero_top_subset
  field_simp [hpos.ne']

/-- Exact mean of `ProbabilityTheory.rectifiedGaussianMeasure` for positive variance `v ≠ 0`:
$\mathbb{E}[\mathcal{N}_+(m, v)] = m\,\Phi(m/\sqrt{v}) + \sqrt{v}\,\phi(-m/\sqrt{v})$. -/
theorem integral_id_rectifiedGaussianMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x ∂rectifiedGaussianMeasure m v =
      m * cdf (gaussianReal 0 1) (m / √(v : ℝ)) +
        √(v : ℝ) * gaussianPDFReal 0 1 (-m / √(v : ℝ)) := by
  have hint : Integrable id ((gaussianReal m v).restrict (Ioi 0)) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).integrableOn
  rw [rectifiedGaussianMeasure_eq_projIci,
    Measure.integral_id_map_coe_projIci (gaussianReal m v) 0 hint,
    mul_zero, zero_add, integral_Ioi_eq_real_mul_truncatedNormal m hv]
  have htr := integral_id_truncatedNormalMeasure (m := m) (v := v) (l := (0 : EReal)) (r := ⊤)
    (s := Ioi 0) hv (by norm_num) toEReal_preimage_Ioo_zero_top_subset
    Ioi_zero_subset_toEReal_preimage_Icc
  rw [htr]
  have hZ : (gaussianReal m v).real (Ioi 0) = cdf (gaussianReal 0 1) (m / √(v : ℝ)) := by
    simpa [sub_zero] using measureReal_Ioi_gaussianReal_eq_cdf m hv 0
  have hZpos : 0 < (gaussianReal m v).real (Ioi 0) :=
    measureReal_gaussianReal_pos m hv (by norm_num : (0 : EReal) < ⊤)
      toEReal_preimage_Ioo_zero_top_subset
  have hpdf_ereal : gaussianPDFRealEReal m v (0 : EReal) = gaussianPDFReal m v 0 := by
    rw [← EReal.coe_zero, gaussianPDFRealEReal_coe]
  simp only [gaussianPDFRealEReal_top, sub_zero]
  rw [hpdf_ereal, mul_add, mul_div_cancel₀ _ hZpos.ne', hZ, var_mul_gaussianPDFReal_zero m hv,
    mul_comm _ m]

/-- Exact variance of `ProbabilityTheory.rectifiedGaussianMeasure` for positive variance `v ≠ 0`. -/
theorem variance_id_rectifiedGaussianMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    variance id (rectifiedGaussianMeasure m v) =
      m * √(v : ℝ) * gaussianPDFReal 0 1 (-m / √(v : ℝ)) +
        cdf (gaussianReal 0 1) (m / √(v : ℝ)) * (m ^ 2 + (v : ℝ)) -
        (∫ x, x ∂rectifiedGaussianMeasure m v) ^ 2 := by
  have hmem2 : MemLp id 2 (rectifiedGaussianMeasure m v) :=
    memLp_id_rectifiedGaussianMeasure m v 2
  rw [variance_eq_sub hmem2]
  simp only [Pi.pow_apply, id_eq]
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ((gaussianReal m v).restrict (Ioi 0)) :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal 2)).integrableOn
  rw [rectifiedGaussianMeasure_eq_projIci,
    Measure.integral_sq_map_coe_projIci (gaussianReal m v) 0 hint2,
    zero_pow two_ne_zero, mul_zero, zero_add,
    integral_Ioi_eq_real_mul_truncatedNormal m hv]
  have hlt : (0 : EReal) < ⊤ := by norm_num
  have : IsProbabilityMeasure (truncatedNormalMeasure m v (Ioi 0)) :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt hv hlt toEReal_preimage_Ioo_zero_top_subset
  have htr_mean := integral_id_truncatedNormalMeasure (m := m) (v := v) (l := (0 : EReal))
    (r := ⊤) (s := Ioi 0) hv hlt toEReal_preimage_Ioo_zero_top_subset
    Ioi_zero_subset_toEReal_preimage_Icc
  have htr_var := variance_id_truncatedNormalMeasure (m := m) (v := v) (l := (0 : EReal))
    (r := ⊤) (s := Ioi 0) hv hlt toEReal_preimage_Ioo_zero_top_subset
    Ioi_zero_subset_toEReal_preimage_Icc
  have htr_sq : ∫ x, x ^ 2 ∂truncatedNormalMeasure m v (Ioi 0) =
      variance id (truncatedNormalMeasure m v (Ioi 0)) +
        (∫ x, x ∂truncatedNormalMeasure m v (Ioi 0)) ^ 2 := by
    have h := variance_eq_sub (memLp_id_truncatedNormalMeasure m v (Ioi 0) 2)
    simp only [Pi.pow_apply, id_eq] at h
    linarith
  have hZ : (gaussianReal m v).real (Ioi 0) = cdf (gaussianReal 0 1) (m / √(v : ℝ)) := by
    simpa [sub_zero] using measureReal_Ioi_gaussianReal_eq_cdf m hv 0
  have hZpos : 0 < (gaussianReal m v).real (Ioi 0) :=
    measureReal_gaussianReal_pos m hv hlt toEReal_preimage_Ioo_zero_top_subset
  have hpdf_ereal : gaussianPDFRealEReal m v (0 : EReal) = gaussianPDFReal m v 0 := by
    rw [← EReal.coe_zero, gaussianPDFRealEReal_coe]
  rw [htr_sq, htr_var, htr_mean]
  simp only [gaussianPDFRealEReal_top, EReal.toReal_zero, zero_sub, mul_zero, sub_zero]
  rw [hpdf_ereal]
  have hcalc : (gaussianReal m v).real (Ioi 0) *
      ((v : ℝ) * (1 + -m * gaussianPDFReal m v 0 / (gaussianReal m v).real (Ioi 0) -
          (v : ℝ) * (gaussianPDFReal m v 0 / (gaussianReal m v).real (Ioi 0)) ^ 2) +
        (m + (v : ℝ) * gaussianPDFReal m v 0 / (gaussianReal m v).real (Ioi 0)) ^ 2) =
      m * ((v : ℝ) * gaussianPDFReal m v 0) +
        (gaussianReal m v).real (Ioi 0) * (m ^ 2 + (v : ℝ)) := by
    field_simp [hZpos.ne']
    ring
  rw [hcalc, var_mul_gaussianPDFReal_zero m hv, hZ, ← mul_assoc]

/-! ### 4. Monotonicity of rectified Gaussian and compound Poisson difference means -/

/-- Bridge between the mean of `ProbabilityTheory.rectifiedGaussianMeasure` and
`ProbabilityTheory.gaussianSmoothedMin`:
$\mathbb{E}[\mathcal{N}_+(m, v)] = m - G(0, m, v)$. -/
theorem integral_id_rectifiedGaussianMeasure_eq_sub_gaussianSmoothedMin (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ∂rectifiedGaussianMeasure m v = m - gaussianSmoothedMin 0 m v := by
  change ∫ x, id x ∂rectifiedGaussianMeasure m v = m - gaussianSmoothedMin 0 m v
  rw [rectifiedGaussianMeasure_def, integral_map (by fun_prop) aestronglyMeasurable_id]
  have hpt : (fun x : ℝ ↦ id (max (0 : ℝ) x)) = fun x : ℝ ↦ x - min x 0 := by
    ext x
    simp only [id_eq]
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_left hx, min_eq_left hx, sub_self]
    · rw [max_eq_right hx.le, min_eq_right hx.le, sub_zero]
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [hpt, integral_sub hid (integrable_min_gaussianReal 0 m v),
    integral_id_gaussianReal, integral_min_gaussianReal]

/-- For positive variance `v ≠ 0`, the mean $\mathbb{E}[\mathcal{N}_+(m, v)]$ is strictly
increasing in $m \in \mathbb{R}$. -/
theorem strictMono_integral_id_rectifiedGaussianMeasure_mean {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono (fun m : ℝ ↦ ∫ x, x ∂rectifiedGaussianMeasure m v) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hderiv : ∀ m : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ x, x ∂rectifiedGaussianMeasure y v)
      (1 - gaussianLocScaleCDF 0 m √(v : ℝ)) m := fun m ↦ by
    have h1 := (hasDerivAt_id' m).sub (hasDerivAt_gaussianSmoothedMin_mean hv_pos 0 m)
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        integral_id_rectifiedGaussianMeasure_eq_sub_gaussianSmoothedMin y v)
  refine strictMono_of_deriv_pos fun m ↦ ?_
  rw [(hderiv m).deriv]
  linarith [gaussianLocScaleCDF_lt_one (Real.sqrt_pos.mpr hv_pos) 0 m]

/-- For every variance `v : ℝ≥0`, the mean $\mathbb{E}[\mathcal{N}_+(m, v)]$ is nondecreasing in
$m \in \mathbb{R}$. -/
theorem monotone_integral_id_rectifiedGaussianMeasure_mean (v : ℝ≥0) :
    Monotone (fun m : ℝ ↦ ∫ x, x ∂rectifiedGaussianMeasure m v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · intro m₁ m₂ hm
    dsimp only
    simp only [rectifiedGaussianMeasure_zero_var, integral_dirac]
    exact max_le_max_left 0 hm
  · exact (strictMono_integral_id_rectifiedGaussianMeasure_mean hv).monotone

/-- For every mean `m : ℝ`, the mean $\mathbb{E}[\mathcal{N}_+(m, v)]$ is strictly increasing in
the variance `v : ℝ≥0`. -/
theorem strictMono_integral_id_rectifiedGaussianMeasure_var (m : ℝ) :
    StrictMono (fun v : ℝ≥0 ↦ ∫ x, x ∂rectifiedGaussianMeasure m v) := by
  intro v₁ v₂ hv
  dsimp only
  rw [integral_id_rectifiedGaussianMeasure_eq_sub_gaussianSmoothedMin,
    integral_id_rectifiedGaussianMeasure_eq_sub_gaussianSmoothedMin]
  have hanti := strictAntiOn_gaussianSmoothedMin_var 0 m
    (NNReal.coe_nonneg v₁) (NNReal.coe_nonneg v₂) (NNReal.coe_lt_coe.mpr hv)
  linarith

/-- Expected rectified compound Poisson-Exponential difference
$\psi(c_0, a, \theta, r) = \mathbb{E}[\max(0, c_0 + a r / \theta + I_1 - I_2)]$ where
$I_1, I_2 \sim \mathrm{CP}(r, \mathrm{Exp}(\theta))$ are independent. -/
def rectifiedCompoundPoissonDiffMean (c₀ a θ : ℝ) (r : ℝ≥0) : ℝ :=
  ∫ p : ℝ × ℝ, max 0 (c₀ + a * (r : ℝ) / θ + p.1 - p.2)
    ∂((compoundPoissonMeasure r (expMeasure θ)).prod (compoundPoissonMeasure r (expMeasure θ)))

/-- Definitional equation for `ProbabilityTheory.rectifiedCompoundPoissonDiffMean`. -/
lemma rectifiedCompoundPoissonDiffMean_def (c₀ a θ : ℝ) (r : ℝ≥0) :
    rectifiedCompoundPoissonDiffMean c₀ a θ r =
      ∫ p : ℝ × ℝ, max 0 (c₀ + a * (r : ℝ) / θ + p.1 - p.2)
        ∂((compoundPoissonMeasure r (expMeasure θ)).prod
          (compoundPoissonMeasure r (expMeasure θ))) := rfl

private lemma integrable_compoundPoisson_exp {θ : ℝ} (hθ : 0 < θ) (r : ℝ≥0) :
    Integrable id (compoundPoissonMeasure r (expMeasure θ)) := by
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  exact integrable_id_compoundPoissonMeasure ((memLp_id_expMeasure hθ).integrable one_le_two) r

private lemma integrable_max_zero_affine_diff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (c s : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ max 0 (c + s * (p.1 - p.2))) (μ.prod μ) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := hμ.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := hμ.comp_snd μ
  have hlin : Integrable (fun p : ℝ × ℝ ↦ c + s * (p.1 - p.2)) (μ.prod μ) :=
    (integrable_const c).add ((h1.sub h2).const_mul s)
  refine hlin.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

private lemma integral_diff_self_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ∂(μ.prod μ) = 0 := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := hμ.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := hμ.comp_snd μ
  rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp

/-- Monotonicity of `ProbabilityTheory.rectifiedCompoundPoissonDiffMean` in the Poisson
interruption rate `r : ℝ≥0` (for `a ≥ 0` and `θ > 0`). -/
theorem monotone_rectifiedCompoundPoissonDiffMean_rate {c₀ a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) :
    Monotone (fun r : ℝ≥0 ↦ rectifiedCompoundPoissonDiffMean c₀ a θ r) := by
  intro r₁ r₂ hr
  dsimp only
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  set d : ℝ≥0 := r₂ - r₁
  have hr₂ : r₁ + d = r₂ := add_tsub_cancel_of_le hr
  set μ₁ := compoundPoissonMeasure r₁ (expMeasure θ)
  set ν := compoundPoissonMeasure d (expMeasure θ)
  set μ₂ := compoundPoissonMeasure r₂ (expMeasure θ)
  have hconv : μ₁ ∗ ν = μ₂ := by
    change compoundPoissonMeasure r₁ (expMeasure θ) ∗ compoundPoissonMeasure d (expMeasure θ) =
      compoundPoissonMeasure r₂ (expMeasure θ)
    rw [← hr₂]
    exact compoundPoissonMeasure_conv_compoundPoissonMeasure r₁ d (expMeasure θ)
  have hμ₁ : Integrable id μ₁ := integrable_compoundPoisson_exp hθ r₁
  have hν : Integrable id ν := integrable_compoundPoisson_exp hθ d
  have hμ₂ : Integrable id μ₂ := integrable_compoundPoisson_exp hθ r₂
  let addPair : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2)
  have hmap : ((μ₁.prod μ₁).prod (ν.prod ν)).map addPair = μ₂.prod μ₂ := by
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    have hadd_meas : Measurable addPair := by fun_prop
    rw [Measure.map_apply hadd_meas (hs.prod ht),
      ← lintegral_indicator_one ((hs.prod ht).preimage hadd_meas)]
    have hind : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
        (addPair ⁻¹' (s ×ˢ t)).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) q =
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1 + q.2.1) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.2 + q.2.2) := fun q ↦ by
      by_cases h1 : q.1.1 + q.2.1 ∈ s <;> by_cases h2 : q.1.2 + q.2.2 ∈ t <;>
        simp [addPair, Set.mem_preimage, Set.mem_prod, h1, h2]
    simp_rw [hind]
    rw [lintegral_prod _ (by fun_prop)]
    have hinner (x : ℝ × ℝ) :
        (∫⁻ y : ℝ × ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1 + y.1) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2 + y.2) ∂(ν.prod ν)) =
          (∫⁻ y₁ : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1 + y₁) ∂ν) *
            (∫⁻ y₂ : ℝ, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2 + y₂) ∂ν) :=
      lintegral_prod_mul
        ((measurable_const.indicator hs).comp (measurable_const_add x.1)).aemeasurable
        ((measurable_const.indicator ht).comp (measurable_const_add x.2)).aemeasurable
    simp_rw [hinner]
    have hmeas1 : Measurable fun x₁ : ℝ ↦
        ∫⁻ y₁ : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₁ + y₁) ∂ν :=
      Measurable.lintegral_prod_right' ((measurable_const.indicator hs).comp measurable_add)
    have hmeas2 : Measurable fun x₂ : ℝ ↦
        ∫⁻ y₂ : ℝ, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₂ + y₂) ∂ν :=
      Measurable.lintegral_prod_right' ((measurable_const.indicator ht).comp measurable_add)
    rw [lintegral_prod_mul hmeas1.aemeasurable hmeas2.aemeasurable]
    have hconv_apply : ∀ u : Set ℝ, MeasurableSet u →
        (∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, u.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₁ + y₁) ∂ν ∂μ₁) = μ₂ u := by
      intro u hu
      have hind_u : Measurable ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' u |>.indicator
          (1 : ℝ × ℝ → ℝ≥0∞)) :=
        measurable_const.indicator (hu.preimage measurable_add)
      rw [← hconv, Measure.conv, Measure.map_apply measurable_add hu,
        ← lintegral_indicator_one (hu.preimage measurable_add),
        lintegral_prod _ hind_u.aemeasurable]
      rfl
    rw [hconv_apply s hs, hconv_apply t ht]
  rw [rectifiedCompoundPoissonDiffMean_def, rectifiedCompoundPoissonDiffMean_def, ← hmap]
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ max 0 (c₀ + a * (r₂ : ℝ) / θ + p.1 - p.2)
  have hint_f : Integrable f₂ (μ₂.prod μ₂) := by
    simpa [f₂, add_sub_assoc] using integrable_max_zero_affine_diff hμ₂ (c₀ + a * (r₂ : ℝ) / θ) 1
  have hint_f' : Integrable f₂ (((μ₁.prod μ₁).prod (ν.prod ν)).map addPair) := hmap.symm ▸ hint_f
  have hint_comp : Integrable (f₂ ∘ addPair) ((μ₁.prod μ₁).prod (ν.prod ν)) :=
    (integrable_map_measure hint_f'.aestronglyMeasurable (by fun_prop)).mp hint_f'
  change ∫ p, max 0 (c₀ + a * (r₁ : ℝ) / θ + p.1 - p.2) ∂(μ₁.prod μ₁) ≤
    ∫ p, f₂ p ∂(((μ₁.prod μ₁).prod (ν.prod ν)).map addPair)
  rw [integral_map (by fun_prop) hint_f'.aestronglyMeasurable]
  change ∫ p, max 0 (c₀ + a * (r₁ : ℝ) / θ + p.1 - p.2) ∂(μ₁.prod μ₁) ≤
    ∫ q, (f₂ ∘ addPair) q ∂((μ₁.prod μ₁).prod (ν.prod ν))
  rw [integral_prod _ hint_comp]
  have hint₁ : Integrable (fun p : ℝ × ℝ ↦ max 0 (c₀ + a * (r₁ : ℝ) / θ + p.1 - p.2))
      (μ₁.prod μ₁) := by
    simpa [add_sub_assoc] using integrable_max_zero_affine_diff hμ₁ (c₀ + a * (r₁ : ℝ) / θ) 1
  refine integral_mono hint₁ hint_comp.integral_prod_left fun x ↦ ?_
  change max 0 (c₀ + a * (r₁ : ℝ) / θ + x.1 - x.2) ≤
    ∫ y : ℝ × ℝ, max 0 (c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2)) ∂(ν.prod ν)
  have hinner_int : Integrable
      (fun y : ℝ × ℝ ↦ max 0 (c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2)))
      (ν.prod ν) := by
    have h := integrable_max_zero_affine_diff hν (c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2) 1
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    ring_nf
  have hge0 : 0 ≤ ∫ y : ℝ × ℝ,
      max 0 (c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2)) ∂(ν.prod ν) :=
    integral_nonneg fun _ ↦ le_max_left 0 _
  have hge_lin : c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2 ≤ ∫ y : ℝ × ℝ,
      max 0 (c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2)) ∂(ν.prod ν) := by
    have hdiff_int : Integrable (fun y : ℝ × ℝ ↦ y.1 - y.2) (ν.prod ν) :=
      (hν.comp_fst ν).sub (hν.comp_snd ν)
    have hlin_int : Integrable (fun y : ℝ × ℝ ↦
        (c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2) + (y.1 - y.2)) (ν.prod ν) :=
      (integrable_const _).add hdiff_int
    calc c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2
        = ∫ y : ℝ × ℝ, ((c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2) + (y.1 - y.2)) ∂(ν.prod ν) := by
          rw [integral_add (integrable_const _) hdiff_int,
            integral_const, probReal_univ, one_smul, integral_diff_self_prod hν, add_zero]
      _ ≤ ∫ y : ℝ × ℝ, max 0 (c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2)) ∂(ν.prod ν) := by
          refine integral_mono hlin_int hinner_int fun y ↦ ?_
          have heq : (c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2) + (y.1 - y.2) =
              c₀ + a * (r₂ : ℝ) / θ + (x.1 + y.1) - (x.2 + y.2) := by ring
          rw [heq]
          exact le_max_right 0 _
  have hmono_r : c₀ + a * (r₁ : ℝ) / θ + x.1 - x.2 ≤ c₀ + a * (r₂ : ℝ) / θ + x.1 - x.2 := by
    have hle : (r₁ : ℝ) ≤ (r₂ : ℝ) := NNReal.coe_le_coe.mpr hr
    have hmul : a * (r₁ : ℝ) / θ ≤ a * (r₂ : ℝ) / θ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle ha) hθ.le
    linarith
  exact max_le hge0 (hmono_r.trans hge_lin)

/-- Antitonicity of `ProbabilityTheory.rectifiedCompoundPoissonDiffMean` in the exponential
recovery rate `θ > 0` (equivalently, monotonicity in mean duration `1 / θ`), for `c₀ ≥ 0` and
`a ≥ 0`. -/
theorem antitoneOn_rectifiedCompoundPoissonDiffMean_param {c₀ a : ℝ} (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a)
    (r : ℝ≥0) :
    AntitoneOn (fun θ : ℝ ↦ rectifiedCompoundPoissonDiffMean c₀ a θ r) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ₁₂
  dsimp only
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set μ₀ := compoundPoissonMeasure r (expMeasure 1)
  have hμ₀ : Integrable id μ₀ := integrable_compoundPoisson_exp zero_lt_one r
  let g : ℝ → ℝ := fun u ↦ ∫ p : ℝ × ℝ, max 0 (c₀ + u * (a * (r : ℝ) + p.1 - p.2)) ∂(μ₀.prod μ₀)
  have hscale : ∀ {θ : ℝ}, 0 < θ → rectifiedCompoundPoissonDiffMean c₀ a θ r = g θ⁻¹ := by
    intro θ hθ
    have hinv_pos : 0 < θ⁻¹ := inv_pos.mpr hθ
    have hexp : (expMeasure 1).map (θ⁻¹ * ·) = expMeasure θ := by
      simpa [div_inv_eq_mul, one_mul] using expMeasure_map_const_mul (r := 1) hinv_pos
    have hcp : μ₀.map (θ⁻¹ * ·) = compoundPoissonMeasure r (expMeasure θ) := by
      have hm := map_compoundPoissonMeasure r (expMeasure 1) (AddMonoidHom.mulLeft θ⁻¹)
        (measurable_const_mul θ⁻¹)
      simpa [μ₀, hexp] using hm
    have hprod : (μ₀.prod μ₀).map (Prod.map (θ⁻¹ * ·) (θ⁻¹ * ·)) =
        (compoundPoissonMeasure r (expMeasure θ)).prod
          (compoundPoissonMeasure r (expMeasure θ)) := by
      rw [← hcp, Measure.map_prod_map _ _ (measurable_const_mul θ⁻¹) (measurable_const_mul θ⁻¹)]
    rw [rectifiedCompoundPoissonDiffMean_def, ← hprod]
    have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
    have hint : Integrable (fun p : ℝ × ℝ ↦ max 0 (c₀ + a * (r : ℝ) / θ + p.1 - p.2))
        ((compoundPoissonMeasure r (expMeasure θ)).prod
          (compoundPoissonMeasure r (expMeasure θ))) := by
      simpa [add_sub_assoc] using integrable_max_zero_affine_diff
        (integrable_compoundPoisson_exp hθ r) (c₀ + a * (r : ℝ) / θ) 1
    rw [integral_map (by fun_prop) (hprod.symm ▸ hint).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change max 0 (c₀ + a * (r : ℝ) / θ + θ⁻¹ * p.1 - θ⁻¹ * p.2) =
      max 0 (c₀ + θ⁻¹ * (a * (r : ℝ) + p.1 - p.2))
    congr 1
    rw [div_eq_mul_inv]
    ring
  rw [hscale hθ₁, hscale hθ₂]
  set u₁ : ℝ := θ₂⁻¹
  set u₂ : ℝ := θ₁⁻¹
  have hu₁ : 0 < u₁ := inv_pos.mpr hθ₂
  have hu₂ : 0 < u₂ := inv_pos.mpr hθ₁
  have hu₁₂ : u₁ ≤ u₂ := inv_anti₀ hθ₁ hθ₁₂
  have hint_g : ∀ u : ℝ, Integrable
      (fun p : ℝ × ℝ ↦ max 0 (c₀ + u * (a * (r : ℝ) + p.1 - p.2))) (μ₀.prod μ₀) := fun u ↦ by
    have h := integrable_max_zero_affine_diff hμ₀ (c₀ + u * (a * (r : ℝ))) u
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    ring_nf
  have hge_c₀ : c₀ ≤ g u₂ := by
    have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ u₂ * (p.1 - p.2)) (μ₀.prod μ₀) :=
      ((hμ₀.comp_fst μ₀).sub (hμ₀.comp_snd μ₀)).const_mul u₂
    have hlin : Integrable (fun p : ℝ × ℝ ↦ (c₀ + u₂ * (a * (r : ℝ))) + u₂ * (p.1 - p.2))
        (μ₀.prod μ₀) :=
      (integrable_const _).add hdiff_int
    calc c₀
        ≤ c₀ + u₂ * (a * (r : ℝ)) := by
          have : 0 ≤ u₂ * (a * (r : ℝ)) := by positivity
          linarith
      _ = ∫ p : ℝ × ℝ, ((c₀ + u₂ * (a * (r : ℝ))) + u₂ * (p.1 - p.2)) ∂(μ₀.prod μ₀) := by
          rw [integral_add (integrable_const _) hdiff_int,
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_diff_self_prod hμ₀, mul_zero, add_zero]
      _ ≤ g u₂ := by
          refine integral_mono hlin (hint_g u₂) fun p ↦ ?_
          have heq : (c₀ + u₂ * (a * (r : ℝ))) + u₂ * (p.1 - p.2) =
              c₀ + u₂ * (a * (r : ℝ) + p.1 - p.2) := by ring
          rw [heq]
          exact le_max_right 0 _
  set t : ℝ := u₁ / u₂
  have ht0 : 0 ≤ t := div_nonneg hu₁.le hu₂.le
  have ht1 : t ≤ 1 := (div_le_one hu₂).mpr hu₁₂
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have htu₂ : t * u₂ = u₁ := div_mul_cancel₀ u₁ hu₂.ne'
  have hpt : ∀ p : ℝ × ℝ,
      max 0 (c₀ + u₁ * (a * (r : ℝ) + p.1 - p.2)) ≤
        (1 - t) * c₀ + t * max 0 (c₀ + u₂ * (a * (r : ℝ) + p.1 - p.2)) := fun p ↦ by
    refine max_le (add_nonneg (mul_nonneg h1mt hc₀) (mul_nonneg ht0 (le_max_left 0 _))) ?_
    calc c₀ + u₁ * (a * (r : ℝ) + p.1 - p.2)
        = (1 - t) * c₀ + t * (c₀ + u₂ * (a * (r : ℝ) + p.1 - p.2)) := by
          rw [← htu₂]
          ring
      _ ≤ (1 - t) * c₀ + t * max 0 (c₀ + u₂ * (a * (r : ℝ) + p.1 - p.2)) := by
          gcongr
          exact le_max_right 0 _
  calc g u₁
      ≤ ∫ p : ℝ × ℝ, ((1 - t) * c₀ + t * max 0 (c₀ + u₂ * (a * (r : ℝ) + p.1 - p.2)))
          ∂(μ₀.prod μ₀) :=
        integral_mono (hint_g u₁) ((integrable_const _).add ((hint_g u₂).const_mul t)) hpt
    _ = (1 - t) * c₀ + t * g u₂ := by
        rw [integral_add (integrable_const _) ((hint_g u₂).const_mul t),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ (1 - t) * g u₂ + t * g u₂ := by gcongr
    _ = g u₂ := by ring

end RectifiedGaussian

/-! ### 5. Mixed-Poisson law driven by a rectified Gaussian rate -/

section MixedPoissonRectifiedGaussian

/-- Random nonnegative Poisson rate law $(\lambda \cdot \max(0, \cdot))_* \mathcal{N}(m, v)$ on
`ℝ≥0`. -/
def rectifiedGaussianRateMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) : Measure ℝ≥0 :=
  (rectifiedGaussianMeasure m v).map (fun x : ℝ ↦ (lam * x).toNNReal)

/-- Definitional equation for `ProbabilityTheory.rectifiedGaussianRateMeasure`. -/
lemma rectifiedGaussianRateMeasure_def (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    rectifiedGaussianRateMeasure lam m v =
      (rectifiedGaussianMeasure m v).map (fun x : ℝ ↦ (lam * x).toNNReal) := rfl

/-- `ProbabilityTheory.rectifiedGaussianRateMeasure` is a probability measure. -/
instance isProbabilityMeasure_rectifiedGaussianRateMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (rectifiedGaussianRateMeasure lam m v) :=
  ⟨by rw [rectifiedGaussianRateMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Mixed-Poisson count distribution on `ℕ` whose random rate is distributed as
`rectifiedGaussianRateMeasure lam m v`. -/
def rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) : Measure ℕ :=
  mixedPoissonMeasure (rectifiedGaussianRateMeasure lam m v)

/-- Definitional equation for `ProbabilityTheory.rectifiedGaussianPoissonMeasure`. -/
lemma rectifiedGaussianPoissonMeasure_def (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    rectifiedGaussianPoissonMeasure lam m v =
      mixedPoissonMeasure (rectifiedGaussianRateMeasure lam m v) := rfl

/-- `ProbabilityTheory.rectifiedGaussianPoissonMeasure` is a probability measure. -/
instance isProbabilityMeasure_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (rectifiedGaussianPoissonMeasure lam m v) := by
  rw [rectifiedGaussianPoissonMeasure_def]
  infer_instance

/-- The zero-arrival probability of `ProbabilityTheory.rectifiedGaussianPoissonMeasure` is
strictly positive. -/
theorem rectifiedGaussianPoissonMeasure_real_singleton_zero_pos (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    0 < (rectifiedGaussianPoissonMeasure lam m v).real {0} := by
  rw [rectifiedGaussianPoissonMeasure_def]
  exact mixedPoissonMeasure_real_singleton_zero_pos _

/-- Closed-form entire complex PGF of `ProbabilityTheory.rectifiedGaussianPoissonMeasure`. -/
def rectifiedGaussianPoissonPGF (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) (z : ℂ) : ℂ :=
  if v = 0 then
    Complex.exp ((lam : ℂ) * ((max (0 : ℝ) m : ℝ) : ℂ) * (z - 1))
  else
    stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ)) +
      Complex.exp ((m : ℂ) * (lam : ℂ) * (z - 1) +
          (v : ℂ) * (lam : ℂ) ^ 2 * (z - 1) ^ 2 / 2) *
        (1 - stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ) -
          (√(v : ℝ) : ℂ) * (lam : ℂ) * (z - 1)))

/-- Definitional equation for `ProbabilityTheory.rectifiedGaussianPoissonPGF` when `v ≠ 0`. -/
lemma rectifiedGaussianPoissonPGF_of_var_ne_zero (lam : ℝ≥0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (z : ℂ) :
    rectifiedGaussianPoissonPGF lam m v z =
      stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ)) +
        Complex.exp ((m : ℂ) * (lam : ℂ) * (z - 1) +
            (v : ℂ) * (lam : ℂ) ^ 2 * (z - 1) ^ 2 / 2) *
          (1 - stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ) -
            (√(v : ℝ) : ℂ) * (lam : ℂ) * (z - 1))) := by
  simp [rectifiedGaussianPoissonPGF, hv]

/-- Definitional equation for `ProbabilityTheory.rectifiedGaussianPoissonPGF` when `v = 0`. -/
@[simp]
lemma rectifiedGaussianPoissonPGF_zero_var (lam : ℝ≥0) (m : ℝ) (z : ℂ) :
    rectifiedGaussianPoissonPGF lam m 0 z =
      Complex.exp ((lam : ℂ) * ((max (0 : ℝ) m : ℝ) : ℂ) * (z - 1)) := by
  simp [rectifiedGaussianPoissonPGF]

/-- `ProbabilityTheory.rectifiedGaussianPoissonPGF` is entire on `ℂ`. -/
theorem analyticOnNhd_rectifiedGaussianPoissonPGF (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    AnalyticOnNhd ℂ (rectifiedGaussianPoissonPGF lam m v) Set.univ := by
  rw [Complex.analyticOnNhd_univ_iff_differentiable]
  by_cases hv : v = 0
  · subst hv
    have heq : rectifiedGaussianPoissonPGF lam m 0 = fun w : ℂ ↦
        Complex.exp ((lam : ℂ) * ((max (0 : ℝ) m : ℝ) : ℂ) * (w - 1)) :=
      funext (rectifiedGaussianPoissonPGF_zero_var lam m)
    rw [heq]
    fun_prop
  · have heq : rectifiedGaussianPoissonPGF lam m v = fun w : ℂ ↦
        stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ)) +
          Complex.exp ((m : ℂ) * (lam : ℂ) * (w - 1) +
              (v : ℂ) * (lam : ℂ) ^ 2 * (w - 1) ^ 2 / 2) *
            (1 - stdNormalCDFC (-(m : ℂ) / (√(v : ℝ) : ℂ) -
              (√(v : ℝ) : ℂ) * (lam : ℂ) * (w - 1))) :=
      funext (rectifiedGaussianPoissonPGF_of_var_ne_zero lam m hv)
    rw [heq]
    have hcdf_diff : Differentiable ℂ stdNormalCDFC :=
      Complex.analyticOnNhd_univ_iff_differentiable.mp analyticOnNhd_stdNormalCDFC
    have harg_diff : Differentiable ℂ (fun w : ℂ ↦
        -(m : ℂ) / (√(v : ℝ) : ℂ) - (√(v : ℝ) : ℂ) * (lam : ℂ) * (w - 1)) := by fun_prop
    have hexp_diff : Differentiable ℂ (fun w : ℂ ↦
        Complex.exp ((m : ℂ) * (lam : ℂ) * (w - 1) +
          (v : ℂ) * (lam : ℂ) ^ 2 * (w - 1) ^ 2 / 2)) := by fun_prop
    exact (differentiable_const _).add
      (hexp_diff.mul ((differentiable_const (1 : ℂ)).sub (hcdf_diff.comp harg_diff)))

private lemma ae_nonneg_rectifiedGaussianMeasure (m : ℝ) (v : ℝ≥0) :
    ∀ᵐ x ∂rectifiedGaussianMeasure m v, 0 ≤ x := by
  rw [rectifiedGaussianMeasure_def, ae_map_iff (by fun_prop) measurableSet_Ici]
  exact Filter.Eventually.of_forall fun x ↦ le_max_left 0 x

private lemma mgf_rectifiedGaussianRateMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    mgf (fun x : ℝ≥0 ↦ (x : ℝ)) (rectifiedGaussianRateMeasure lam m v) t =
      mgf id (rectifiedGaussianMeasure m v) (t * lam) := by
  rw [mgf, mgf, rectifiedGaussianRateMeasure_def,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_rectifiedGaussianMeasure m v] with x hx
  simp only [id_eq, Real.coe_toNNReal _ (mul_nonneg lam.coe_nonneg hx)]
  ring_nf

private lemma integrable_exp_mul_rectifiedGaussianRateMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0)
    (t : ℝ) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (t * (x : ℝ))) (rectifiedGaussianRateMeasure lam m v) := by
  rw [rectifiedGaussianRateMeasure_def,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hint := integrable_exp_mul_rectifiedGaussianMeasure m v (t * lam)
  refine hint.congr ?_
  filter_upwards [ae_nonneg_rectifiedGaussianMeasure m v] with x hx
  simp only [Function.comp_def, Real.coe_toNNReal _ (mul_nonneg lam.coe_nonneg hx)]
  ring_nf

/-- Every exponential moment of `ProbabilityTheory.rectifiedGaussianPoissonMeasure` is finite. -/
@[simp]
theorem integrableExpSet_natCast_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    integrableExpSet (fun k : ℕ ↦ (k : ℝ)) (rectifiedGaussianPoissonMeasure lam m v) =
      Set.univ := by
  rw [rectifiedGaussianPoissonMeasure_def, integrableExpSet_natCast_mixedPoissonMeasure]
  ext t
  simpa [integrableExpSet] using
    integrable_exp_mul_rectifiedGaussianRateMeasure lam m v (Real.exp t - 1)

private lemma integrable_pow_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun k : ℕ ↦ r ^ k) (rectifiedGaussianPoissonMeasure lam m v) := by
  set μ := rectifiedGaussianPoissonMeasure lam m v
  have hr1 : 0 < r + 1 := by linarith
  have ht : Real.log (r + 1) ∈ integrableExpSet (fun k : ℕ ↦ (k : ℝ)) μ := by
    simp [μ]
  have hint : Integrable (fun k : ℕ ↦ (r + 1) ^ k) μ := by
    refine ht.congr (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr1]
  refine hint.mono' AEStronglyMeasurable.of_discrete (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hr k)]
  exact pow_le_pow_left₀ hr (by linarith) k

private lemma summable_real_pow_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k : ℕ ↦ (rectifiedGaussianPoissonMeasure lam m v).real {k} * r ^ k) := by
  set μ := rectifiedGaussianPoissonMeasure lam m v
  have hint_r : Integrable (fun k : ℕ ↦ r ^ k) μ :=
    integrable_pow_rectifiedGaussianPoissonMeasure lam m v hr
  rw [← Measure.sum_smul_dirac μ] at hint_r
  have hs := hasSum_integral_measure hint_r
  refine hs.summable.congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]

private lemma hasSum_real_pow_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun k : ℕ ↦ (rectifiedGaussianPoissonMeasure lam m v).real {k} * r ^ k)
      (mgf id (rectifiedGaussianMeasure m v) ((r - 1) * lam)) := by
  set μ := rectifiedGaussianPoissonMeasure lam m v
  have hint : Integrable (fun k : ℕ ↦ r ^ k) μ :=
    integrable_pow_rectifiedGaussianPoissonMeasure lam m v hr
  have hpgf : ∫ k : ℕ, r ^ k ∂μ = mgf id (rectifiedGaussianMeasure m v) ((r - 1) * lam) := by
    have h1 := pgf_mixedPoissonMeasure (rectifiedGaussianRateMeasure lam m v) hr
    rw [pgf_def] at h1
    simpa [μ, rectifiedGaussianPoissonMeasure_def, mgf_rectifiedGaussianRateMeasure] using h1
  rw [← hpgf]
  have hs := hasSum_integral_measure (by rwa [Measure.sum_smul_dirac μ])
  rw [Measure.sum_smul_dirac μ] at hs
  exact hs.congr_fun fun k ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]

/-- The power series $\sum_{k=0}^\infty \mathbb{P}(Y = k) z^k$ of
`ProbabilityTheory.rectifiedGaussianPoissonMeasure` converges for every $z \in \mathbb{C}$ to
`ProbabilityTheory.rectifiedGaussianPoissonPGF`. -/
theorem hasSum_rectifiedGaussianPoissonPGF (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) (z : ℂ) :
    HasSum (fun k : ℕ ↦ ((rectifiedGaussianPoissonMeasure lam m v).real {k} : ℂ) * z ^ k)
      (rectifiedGaussianPoissonPGF lam m v z) := by
  set c : ℕ → ℂ := fun k ↦ ((rectifiedGaussianPoissonMeasure lam m v).real {k} : ℂ)
  have hsumm : ∀ w : ℂ, Summable (fun k : ℕ ↦ c k * w ^ k) := fun w ↦ by
    refine Summable.of_norm ?_
    have h := summable_real_pow_rectifiedGaussianPoissonMeasure lam m v (norm_nonneg w)
    refine h.congr fun k ↦ ?_
    simp [c, norm_pow, Complex.norm_real, abs_of_nonneg measureReal_nonneg]
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ∞ := by
    rw [eq_top_iff]
    refine ENNReal.le_of_forall_nnreal_lt fun R _ ↦ ?_
    have hsumR := summable_real_pow_rectifiedGaussianPoissonMeasure lam m v R.coe_nonneg
    obtain ⟨B, hB⟩ := hsumR.tendsto_atTop_zero.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound p (max B 0) fun k ↦ ?_
    have hnorm : ‖p k‖ ≤ ‖c k‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c k)) fun f ↦ ?_
      simp only [p, FormalMultilinearSeries.ofScalars, _root_.smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul]
      gcongr
      calc ‖(List.ofFn f).prod‖ ≤ ((List.ofFn f).map norm).prod :=
            List.norm_prod_le _
        _ = ∏ i : Fin k, ‖f i‖ := by rw [List.map_ofFn, List.prod_ofFn]; rfl
    have hck : ‖c k‖ = (rectifiedGaussianPoissonMeasure lam m v).real {k} := by
      simp [c, Complex.norm_real, abs_of_nonneg measureReal_nonneg]
    calc ‖p k‖ * (R : ℝ) ^ k
        ≤ (rectifiedGaussianPoissonMeasure lam m v).real {k} * (R : ℝ) ^ k := by
          gcongr; exact hnorm.trans_eq hck
      _ ≤ B := hB ⟨k, rfl⟩
      _ ≤ max B 0 := le_max_left B 0
  have hfps : HasFPowerSeriesOnBall (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ k) p 0 ∞ := by
    have h := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h
    have hsum_eq : p.sum = fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ k := by
      simpa [p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
        FormalMultilinearSeries.ofScalarsSum_eq_tsum (E := ℂ) c
    rwa [hsum_eq] at h
  have hana_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ k) Set.univ :=
    fun w _ ↦ hfps.analyticAt_of_mem (by simp)
  have hana_rhs : AnalyticOnNhd ℂ (rectifiedGaussianPoissonPGF lam m v) Set.univ :=
    analyticOnNhd_rectifiedGaussianPoissonPGF lam m v
  have hreal_eq : ∀ x : ℝ, 0 ≤ x →
      (∑' k : ℕ, c k * (x : ℂ) ^ k) = rectifiedGaussianPoissonPGF lam m v (x : ℂ) := by
    intro x hx
    have hs_real := hasSum_real_pow_rectifiedGaussianPoissonMeasure lam m v hx
    have hs_complex : HasSum (fun k : ℕ ↦ c k * (x : ℂ) ^ k)
        ((mgf id (rectifiedGaussianMeasure m v) ((x - 1) * lam) : ℝ) : ℂ) := by
      simpa [c] using Complex.ofRealCLM.hasSum hs_real
    rw [hs_complex.tsum_eq]
    by_cases hv : v = 0
    · subst hv
      rw [mgf_id_rectifiedGaussianMeasure_zero_var, rectifiedGaussianPoissonPGF_zero_var]
      push_cast
      congr 1
      ring
    · rw [mgf_id_rectifiedGaussianMeasure m hv,
        rectifiedGaussianPoissonPGF_of_var_ne_zero lam m hv]
      have harg1 : -(m : ℂ) / (√(v : ℝ) : ℂ) = ((-m / √(v : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      have harg2 : ((-m / √(v : ℝ) : ℝ) : ℂ) - (√(v : ℝ) : ℂ) * (lam : ℂ) * ((x : ℂ) - 1) =
          ((-m / √(v : ℝ) - √(v : ℝ) * ((x - 1) * (lam : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg1, harg2, stdNormalCDFC_ofReal, stdNormalCDFC_ofReal]
      push_cast
      have hexp :
          (m : ℂ) * (((x : ℂ) - 1) * (lam : ℂ)) +
              (v : ℂ) * (((x : ℂ) - 1) * (lam : ℂ)) ^ 2 / 2 =
            (m : ℂ) * (lam : ℂ) * ((x : ℂ) - 1) +
              (v : ℂ) * (lam : ℂ) ^ 2 * ((x : ℂ) - 1) ^ 2 / 2 := by
        ring
      rw [hexp]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      (∑' k : ℕ, c k * w ^ k) = rectifiedGaussianPoissonPGF lam m v w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, h1V, hVU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen 1 h1V
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hreal_eq (1 + ε / 2) (by linarith)⟩
    · simp only [Metric.mem_ball, Complex.dist_eq]
      rw [show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have heq : EqOn (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ k)
      (rectifiedGaussianPoissonPGF lam m v) Set.univ :=
    hana_lhs.eqOn_of_preconnected_of_frequently_eq hana_rhs isPreconnected_univ (Set.mem_univ 1)
      hfreq
  rw [← heq (Set.mem_univ z)]
  exact (hsumm z).hasSum

/-- Value of the complex PGF series of `ProbabilityTheory.rectifiedGaussianPoissonMeasure`. -/
theorem tsum_rectifiedGaussianPoissonPGF (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) (z : ℂ) :
    ∑' k : ℕ, ((rectifiedGaussianPoissonMeasure lam m v).real {k} : ℂ) * z ^ k =
      rectifiedGaussianPoissonPGF lam m v z :=
  (hasSum_rectifiedGaussianPoissonPGF lam m v z).tsum_eq

/-- Mean of `ProbabilityTheory.rectifiedGaussianPoissonMeasure`:
$\mathbb{E}[Y] = \lambda\,\mathbb{E}[\mathcal{N}_+(m, v)]$. -/
theorem integral_natCast_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂rectifiedGaussianPoissonMeasure lam m v =
      (lam : ℝ) * ∫ x, x ∂rectifiedGaussianMeasure m v := by
  rw [rectifiedGaussianPoissonMeasure_def, integral_natCast_mixedPoissonMeasure,
    rectifiedGaussianRateMeasure_def, integral_map (by fun_prop) (by fun_prop),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_rectifiedGaussianMeasure m v] with x hx
  exact Real.coe_toNNReal _ (mul_nonneg lam.coe_nonneg hx)

/-- Closed-form mean of `ProbabilityTheory.rectifiedGaussianPoissonMeasure` for positive variance
`v ≠ 0`. -/
theorem integral_natCast_rectifiedGaussianPoissonMeasure_of_var_ne_zero (lam : ℝ≥0) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂rectifiedGaussianPoissonMeasure lam m v =
      (lam : ℝ) * (m * cdf (gaussianReal 0 1) (m / √(v : ℝ)) +
        √(v : ℝ) * gaussianPDFReal 0 1 (-m / √(v : ℝ))) := by
  rw [integral_natCast_rectifiedGaussianPoissonMeasure,
    integral_id_rectifiedGaussianMeasure m hv]

/-- Variance of `ProbabilityTheory.rectifiedGaussianPoissonMeasure`:
$\mathrm{Var}[Y] = \lambda\,\mathbb{E}[\mathcal{N}_+(m, v)] +
\lambda^2\,\mathrm{Var}[\mathcal{N}_+(m, v)]$. -/
theorem variance_rectifiedGaussianPoissonMeasure (lam : ℝ≥0) (m : ℝ) (v : ℝ≥0) :
    variance (fun k : ℕ ↦ (k : ℝ)) (rectifiedGaussianPoissonMeasure lam m v) =
      (lam : ℝ) * (∫ x, x ∂rectifiedGaussianMeasure m v) +
        (lam : ℝ) ^ 2 * variance id (rectifiedGaussianMeasure m v) := by
  have hmem_rect : MemLp id 2 (rectifiedGaussianMeasure m v) :=
    memLp_id_rectifiedGaussianMeasure m v 2
  have hmem_rate : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2 (rectifiedGaussianRateMeasure lam m v) := by
    rw [rectifiedGaussianRateMeasure_def,
      memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    refine (hmem_rect.const_mul (lam : ℝ)).ae_eq ?_
    filter_upwards [ae_nonneg_rectifiedGaussianMeasure m v] with x hx
    exact (Real.coe_toNNReal _ (mul_nonneg lam.coe_nonneg hx)).symm
  rw [rectifiedGaussianPoissonMeasure_def, variance_mixedPoissonMeasure _ hmem_rate]
  have hmean : ∫ x : ℝ≥0, (x : ℝ) ∂rectifiedGaussianRateMeasure lam m v =
      (lam : ℝ) * ∫ x, x ∂rectifiedGaussianMeasure m v := by
    rw [← integral_natCast_mixedPoissonMeasure]
    exact integral_natCast_rectifiedGaussianPoissonMeasure lam m v
  have hvar : variance (fun x : ℝ≥0 ↦ (x : ℝ)) (rectifiedGaussianRateMeasure lam m v) =
      (lam : ℝ) ^ 2 * variance id (rectifiedGaussianMeasure m v) := by
    rw [rectifiedGaussianRateMeasure_def, variance_map (by fun_prop) (by fun_prop)]
    have hae : ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ fun x : ℝ ↦ (lam * x).toNNReal)
        =ᵐ[rectifiedGaussianMeasure m v] fun x : ℝ ↦ (lam : ℝ) * id x := by
      filter_upwards [ae_nonneg_rectifiedGaussianMeasure m v] with x hx
      exact Real.coe_toNNReal _ (mul_nonneg lam.coe_nonneg hx)
    rw [variance_congr hae, variance_const_mul]
  rw [hmean, hvar]

end MixedPoissonRectifiedGaussian

end ProbabilityTheory
