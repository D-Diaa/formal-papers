module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Semicircular Flow, Poisson Regularization, and Complex Burgers' Equation

Analytic foundations for the semicircular (free Ornstein--Uhlenbeck) flow on spectral measures on
`ℝ` via the Pastur equation for `MeasureTheory.resolventTransform`: Poisson convolution and
regularization (`poissonConv`, `cauchyPDFReal_conv_add`, `resolventTransform_poissonRegularized`),
the Pastur equation, a priori bounds, and witnesses (`semicircularFlowScale`,
`rescaledResolventTransform`, `IsSemicircularFlowTransform`, `norm_le_inv_sqrt_scale`,
`semicircleReal_isSemicircularFlowTransform`, `not_const_dirac_isSemicircularFlowTransform`),
complex Burgers' equation (`hasDerivAt_semicircularFlow_burgers`), short-time stability
(`semicircularFlowDomain`, `semicircularFlow_shortTime_bounds`), and Hölder smoothing bounds
(`semicircularFlow_hoelder_norm_le`, `semicircularFlow_hoelder_sub_le`,
`semicircularFlow_hoelder_iteratedDeriv_le`, `semicircularFlow_hoelder_deriv_le`).

## Main declarations

* `poissonConv`, `cauchyPDFReal_conv_add`, `resolventTransform_poissonRegularized`: Poisson
  convolution and regularization of `MeasureTheory.resolventTransform`.
* `semicircularFlowScale`, `rescaledResolventTransform`, `IsSemicircularFlowTransform`,
  `IsSemicircularFlowTransform.norm_le_inv_sqrt_scale`: Pastur functional equation and a priori
  upper-half-plane bounds, with witnesses `semicircleReal_isSemicircularFlowTransform` and
  `not_const_dirac_isSemicircularFlowTransform`.
* `hasDerivAt_semicircularFlow_burgers`: complex Burgers' equation along the semicircular flow.
* `semicircularFlowDomain`, `semicircularFlow_shortTime_bounds`: short-time stability on spectral
  strip domains.
* `semicircularFlow_hoelder_norm_le`, `semicircularFlow_hoelder_sub_le`,
  `semicircularFlow_hoelder_iteratedDeriv_le`, `semicircularFlow_hoelder_deriv_le`: Hölder
  smoothing and Cauchy derivative bounds.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma im_real_mul (c : ℝ) (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by simp

private lemma im_add_real_mul (z w : ℂ) (c : ℝ) : (z + (c : ℂ) * w).im = z.im + c * w.im := by simp

private lemma norm_ofReal_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma exp_mul_exp_neg_half (t : ℝ) :
    (Real.exp (t / 2) : ℂ) * (Real.exp (-t / 2) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, ofReal_one]

private lemma notMem_support_of_im_pos (ρ : Measure ℝ) {w : ℂ} (hw : 0 < w.im) :
    w ∉ algebraMap ℝ ℂ '' ρ.support := by
  rintro ⟨x, -, hx⟩; exact hw.ne' (by simpa using (congrArg Complex.im hx).symm)

private lemma analyticOnNhd_resolventTransform (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    AnalyticOnNhd ℂ (resolventTransform ρ) {w : ℂ | 0 < w.im} :=
  DifferentiableOn.analyticOnNhd (fun w hw ↦ (hasDerivAt_resolventTransform w
    (notMem_support_of_im_pos ρ hw)).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_im)

private abbrev scaledRes (t : ℝ) (ζ : ℂ) (y : ℝ) : ℂ := (((Real.exp (-t / 2) * y : ℝ) : ℂ) - ζ)⁻¹

/-! ### Poisson convolution and Stieltjes--Poisson identities -/

/-- The Poisson convolution `(P_η * ρ)(E) = ∫ P_η(E - y) dρ(y)` of a measure `ρ` on `ℝ`
with the Cauchy--Poisson kernel `ProbabilityTheory.cauchyPDFReal 0 η.toNNReal`. -/
def poissonConv (η : ℝ) (ρ : Measure ℝ) (E : ℝ) : ℝ :=
  ∫ y, cauchyPDFReal 0 η.toNNReal (E - y) ∂ρ

/-- Definitional expansion of `ProbabilityTheory.poissonConv`. -/
theorem poissonConv_def (η : ℝ) (ρ : Measure ℝ) (E : ℝ) :
    poissonConv η ρ E = ∫ y, cauchyPDFReal 0 η.toNNReal (E - y) ∂ρ := by rfl

private lemma toNNReal_ne_zero_of_pos {η : ℝ} (hη : 0 < η) : η.toNNReal ≠ 0 := fun h ↦
  hη.ne' (by simpa [Real.coe_toNNReal η hη.le] using congrArg NNReal.toReal h)

private lemma cauchyPDFReal_zero_nonneg (γ : ℝ≥0) (t : ℝ) : 0 ≤ cauchyPDFReal 0 γ t := by
  rw [cauchyPDFReal_def]; positivity

private lemma cauchyPDFReal_zero_le {η : ℝ} (hη : 0 < η) (t : ℝ) :
    cauchyPDFReal 0 η.toNNReal t ≤ (Real.pi * η)⁻¹ := by
  rw [cauchyPDFReal_def, Real.coe_toNNReal η hη.le, sub_zero]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hη) (by nlinarith [sq_nonneg t]))
    (by positivity)).trans_eq (by have := Real.pi_ne_zero; have := hη.ne'; field_simp)

private lemma continuous_cauchyPDFReal_zero (γ : ℝ≥0) : Continuous (cauchyPDFReal 0 γ) :=
  (TauCeti.Probability.contDiff_cauchyPDFReal (n := 0) 0 γ).continuous

/-- `poissonConv η ρ E` is nonnegative for every `η : ℝ`, `ρ`, and `E`. -/
theorem poissonConv_nonneg (η : ℝ) (ρ : Measure ℝ) (E : ℝ) : 0 ≤ poissonConv η ρ E :=
  integral_nonneg fun _ ↦ cauchyPDFReal_zero_nonneg _ _

/-- For `η > 0`, the shifted Poisson kernel is integrable against any finite measure `ρ`. -/
theorem integrable_cauchyPDFReal_sub {η : ℝ} (hη : 0 < η) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (E : ℝ) : Integrable (fun y ↦ cauchyPDFReal 0 η.toNNReal (E - y)) ρ :=
  Integrable.of_bound ((continuous_cauchyPDFReal_zero _).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (Real.pi * η)⁻¹
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cauchyPDFReal_zero_nonneg _ _)]
      exact cauchyPDFReal_zero_le hη _)

/-- For `η > 0` and a nonzero finite measure `ρ`, `poissonConv η ρ E` is strictly positive. -/
theorem poissonConv_pos {η : ℝ} (hη : 0 < η) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) (E : ℝ) : 0 < poissonConv η ρ E := by
  rw [poissonConv_def, integral_pos_iff_support_of_nonneg (fun _ ↦ cauchyPDFReal_zero_nonneg _ _)
    (integrable_cauchyPDFReal_sub hη ρ E)]
  simpa [Function.support, ne_of_gt (cauchyPDF_pos 0 (toNNReal_ne_zero_of_pos hη) _)] using
    Measure.measure_univ_pos.mpr hρ

/-- Imaginary part of the resolvent transform in terms of the Poisson convolution:
`(resolventTransform ρ (E + η * I)).im = π * poissonConv η ρ E` for `0 ≤ η`. -/
theorem im_resolventTransform_eq_pi_mul_poissonConv (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (E : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (resolventTransform ρ ((E : ℂ) + (η : ℂ) * I)).im = Real.pi * poissonConv η ρ E := by
  rw [im_resolventTransform, poissonConv_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [show ((E : ℂ) + (η : ℂ) * I).re = E by simp, show ((E : ℂ) + (η : ℂ) * I).im = η by simp,
    cauchyPDFReal_def, Real.coe_toNNReal η hη, sub_zero, show (E - y) ^ 2 = (y - E) ^ 2 by ring]
  have := Real.pi_ne_zero; field_simp

/-- Normalized Stieltjes--Poisson identity:
`π⁻¹ * (resolventTransform ρ (E + η * I)).im = poissonConv η ρ E` for `0 ≤ η`. -/
theorem inv_pi_mul_im_resolventTransform_eq_poissonConv (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (E : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    Real.pi⁻¹ * (resolventTransform ρ ((E : ℂ) + (η : ℂ) * I)).im = poissonConv η ρ E := by
  rw [im_resolventTransform_eq_pi_mul_poissonConv ρ E hη, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- Poisson semigroup convolution law: for `η₁, η₂ > 0` and all `E : ℝ`,
`∫ y, P_{η₁}(E - y) * P_{η₂}(y) dy = P_{η₁ + η₂}(E)`. -/
theorem cauchyPDFReal_conv_add {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (E : ℝ) :
    ∫ y : ℝ, cauchyPDFReal 0 η₁.toNNReal (E - y) * cauchyPDFReal 0 η₂.toNNReal y =
      cauchyPDFReal 0 (η₁ + η₂).toNNReal E := by
  set γ₁ : ℝ≥0 := η₁.toNNReal; set γ₂ : ℝ≥0 := η₂.toNNReal
  let g : ℝ → ℝ := fun u ↦ ∫ y : ℝ, cauchyPDFReal 0 γ₁ (u - y) * cauchyPDFReal 0 γ₂ y
  have hbd (u y : ℝ) : ‖cauchyPDFReal 0 γ₁ (u - y) * cauchyPDFReal 0 γ₂ y‖ ≤
      (Real.pi * η₁)⁻¹ * cauchyPDFReal 0 γ₂ y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cauchyPDFReal_zero_nonneg _ _)
      (cauchyPDFReal_zero_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right (cauchyPDFReal_zero_le hη₁ _) (cauchyPDFReal_zero_nonneg _ _)
  have hmg (u : ℝ) : AEStronglyMeasurable
      (fun y ↦ cauchyPDFReal 0 γ₁ (u - y) * cauchyPDFReal 0 γ₂ y) volume :=
    (((continuous_cauchyPDFReal_zero γ₁).comp (continuous_const.sub continuous_id)).mul
      (continuous_cauchyPDFReal_zero γ₂)).aestronglyMeasurable
  have hg_cont : Continuous g := continuous_of_dominated hmg (fun u ↦ ae_of_all _ (hbd u))
    ((integrable_cauchyPDFReal 0 (γ := γ₂)).const_mul (Real.pi * η₁)⁻¹) (ae_of_all _ fun _ ↦
      ((continuous_cauchyPDFReal_zero γ₁).comp (continuous_id.sub continuous_const)).mul
        continuous_const)
  have hg_eq (u : ℝ) : ENNReal.ofReal (g u) = ∫⁻ y, cauchyPDF 0 γ₁ (u - y) * cauchyPDF 0 γ₂ y := by
    rw [ofReal_integral_eq_lintegral_ofReal (((integrable_cauchyPDFReal 0 (γ := γ₂)).const_mul
      _).mono' (hmg u) (ae_of_all _ (hbd u))) (ae_of_all _ fun _ ↦
        mul_nonneg (cauchyPDFReal_zero_nonneg _ _) (cauchyPDFReal_zero_nonneg _ _))]
    exact lintegral_congr fun _ ↦ by
      rw [cauchyPDF_def, cauchyPDF_def, ENNReal.ofReal_mul (cauchyPDFReal_zero_nonneg _ _)]
  have hmeas_eq : volume.withDensity (fun u ↦ ENNReal.ofReal (g u)) =
      volume.withDensity (cauchyPDF 0 (γ₁ + γ₂)) := by
    have hconv := TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure 0 0 γ₁ γ₂
    have hγ₁ := toNNReal_ne_zero_of_pos hη₁; have hγ₂ := toNNReal_ne_zero_of_pos hη₂
    rw [add_zero, cauchyMeasure_of_scale_ne_zero (γ := γ₁ + γ₂) 0 (by positivity),
      cauchyMeasure_of_scale_ne_zero 0 hγ₁, cauchyMeasure_of_scale_ne_zero 0 hγ₂] at hconv
    rw [← hconv]; ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs,
      Measure.lintegral_conv (measurable_one.indicator hs),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 γ₁)
        (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ s.indicator 1 (p.1 + p.2))
          ((measurable_one.indicator hs).comp measurable_add))]
    dsimp only [Pi.mul_apply]; symm
    calc _ = ∫⁻ x, ∫⁻ y, cauchyPDF 0 γ₁ x * (cauchyPDF 0 γ₂ y * s.indicator 1 (x + y)) :=
          lintegral_congr fun x ↦ by
            rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_cauchyPDF 0 γ₂)
              (g := fun y ↦ s.indicator 1 (x + y)) ((measurable_one.indicator hs).comp
                (by fun_prop)), ← lintegral_const_mul _ (by fun_prop)]; rfl
      _ = ∫⁻ y, ∫⁻ x, cauchyPDF 0 γ₁ x * (cauchyPDF 0 γ₂ y * s.indicator 1 (x + y)) :=
          lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ y, ∫⁻ u, cauchyPDF 0 γ₁ (u - y) * (cauchyPDF 0 γ₂ y * s.indicator 1 u) :=
          lintegral_congr fun y ↦ by
            rw [← lintegral_sub_right_eq_self _ y]; simp_rw [sub_add_cancel]
      _ = ∫⁻ u, ∫⁻ y, cauchyPDF 0 γ₁ (u - y) * (cauchyPDF 0 γ₂ y * s.indicator 1 u) :=
          lintegral_lintegral_swap (by fun_prop)
      _ = _ := lintegral_congr fun u ↦ by by_cases hu : u ∈ s <;> simp [hu, hg_eq]
  have h1 := Measure.rnDeriv_withDensity volume hg_cont.measurable.ennreal_ofReal
  rw [hmeas_eq] at h1; rw [Real.toNNReal_add hη₁.le hη₂.le]
  exact congrFun ((hg_cont.ae_eq_iff_eq volume (continuous_cauchyPDFReal_zero _)).1
    ((h1.symm.trans (Measure.rnDeriv_withDensity volume (measurable_cauchyPDF 0 _))).mono
      fun _ hu ↦ (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
        mul_nonneg (cauchyPDFReal_zero_nonneg _ _) (cauchyPDFReal_zero_nonneg _ _))
        (cauchyPDFReal_zero_nonneg _ _)).1 (by rwa [cauchyPDF_def] at hu))) E

private lemma integrable_prod_cauchyPDFReal {η : ℝ} (hη : 0 < η) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] :
    Integrable (fun p : ℝ × ℝ ↦ cauchyPDFReal 0 η.toNNReal (p.1 - p.2)) (volume.prod ρ) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ cauchyPDFReal 0 η.toNNReal (p.1 - p.2)) :=
    (continuous_cauchyPDFReal_zero _).comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ (integrable_cauchyPDFReal 0 (γ := η.toNNReal)).comp_sub_right y, ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (cauchyPDFReal_zero_nonneg _ _),
    integral_sub_right_eq_self, integral_cauchyPDFReal_eq_one 0 (toNNReal_ne_zero_of_pos hη)] using
    integrable_const (1 : ℝ)

/-- For `η > 0` and a finite measure `ρ`, `poissonConv η ρ` is Lebesgue integrable. -/
theorem integrable_poissonConv {η : ℝ} (hη : 0 < η) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Integrable (poissonConv η ρ) volume := (integrable_prod_cauchyPDFReal hη ρ).integral_prod_left

/-- Total mass of the Poisson convolution: `∫ E, poissonConv η ρ E = ρ.real Set.univ`. -/
theorem integral_poissonConv {η : ℝ} (hη : 0 < η) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∫ E : ℝ, poissonConv η ρ E = ρ.real Set.univ := by
  rw [show (∫ E, poissonConv η ρ E) = ∫ E, ∫ y, cauchyPDFReal 0 η.toNNReal (E - y) ∂ρ from rfl,
    integral_integral_swap (integrable_prod_cauchyPDFReal hη ρ)]
  simp [integral_sub_right_eq_self (cauchyPDFReal 0 η.toNNReal),
    integral_cauchyPDFReal_eq_one 0 (toNNReal_ne_zero_of_pos hη)]

private lemma deriv_eq_zero_of_im_eq_zero_on_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hf : DifferentiableAt ℂ f z) (him : ∀ u ∈ U, (f u).im = 0) :
    deriv f z = 0 := by
  have hz0 (c : ℂ) : (deriv f z * c).im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * c) c 0 := by
      simpa only [ofReal_one, one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const c).const_add z
    have h2 : HasDerivAt (fun t : ℝ ↦ (f (z + (t : ℂ) * c)).im) (deriv f z * c).im 0 := by
      have hfd := Complex.imCLM.hasFDerivAt.comp z (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      rw [show z = z + ((0 : ℝ) : ℂ) * c by simp] at hfd
      simpa [Function.comp_def, mul_comm] using hfd.comp_hasDerivAt (0 : ℝ) h1
    have hev : (fun t : ℝ ↦ (f (z + (t : ℂ) * c)).im) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0 |>.eventually
        (by simpa using hU.mem_nhds hz)).mono fun t ht ↦ him _ ht
    exact (h2.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact Complex.ext (by simpa using hz0 I) (by simpa using hz0 1)

/-- Poisson regularization identity: replacing `ρ` by the smoothed measure with density
`poissonConv η₀ ρ` shifts the spectral argument of the resolvent transform by `η₀ * I`. -/
theorem resolventTransform_poissonRegularized {η₀ : ℝ} (hη : 0 < η₀) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (volume.withDensity (fun y ↦ ENNReal.ofReal (poissonConv η₀ ρ y))) z =
      resolventTransform ρ (z + (η₀ : ℂ) * I) := by
  set μ : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (poissonConv η₀ ρ y))
  have hmeas_p : AEMeasurable (fun y ↦ ENNReal.ofReal (poissonConv η₀ ρ y)) volume :=
    (integrable_poissonConv hη ρ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonConv hη ρ)
        (ae_of_all _ (poissonConv_nonneg η₀ ρ))]
    exact ENNReal.ofReal_lt_top⟩
  let U : Set ℂ := {u : ℂ | 0 < u.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let f : ℂ → ℂ := fun u ↦ resolventTransform μ u - resolventTransform ρ (u + (η₀ : ℂ) * I)
  have hf_im : ∀ u ∈ U, (f u).im = 0 := fun u hu ↦ by
    have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
    have h1 : (resolventTransform μ u).im = Real.pi * poissonConv u.im μ u.re := by
      conv_lhs => rw [hu']; exact im_resolventTransform_eq_pi_mul_poissonConv μ u.re hu.le
    have h2 : (resolventTransform ρ (u + (η₀ : ℂ) * I)).im =
        Real.pi * poissonConv (u.im + η₀) ρ u.re := by
      rw [show u + (η₀ : ℂ) * I = (u.re : ℂ) + ((u.im + η₀ : ℝ) : ℂ) * I by
        rw [ofReal_add]; conv_lhs => rw [hu']
        ring]
      exact im_resolventTransform_eq_pi_mul_poissonConv ρ u.re (by linarith [hu.out])
    rw [show (f u).im = (resolventTransform μ u).im - (resolventTransform ρ (u + (η₀ : ℂ) * I)).im
      from rfl, h1, h2, sub_eq_zero]; congr 1
    rw [poissonConv_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas_p
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (poissonConv_nonneg η₀ ρ _), smul_eq_mul,
      mul_comm (poissonConv η₀ ρ _), poissonConv_def, ← integral_const_mul]
    have hprod : Integrable (fun p : ℝ × ℝ ↦ cauchyPDFReal 0 u.im.toNNReal (u.re - p.1) *
        cauchyPDFReal 0 η₀.toNNReal (p.1 - p.2)) (volume.prod ρ) :=
      ((integrable_prod_cauchyPDFReal hη ρ).const_mul (Real.pi * u.im)⁻¹).mono'
        (((continuous_cauchyPDFReal_zero _).comp (continuous_const.sub continuous_fst)).mul
          ((continuous_cauchyPDFReal_zero _).comp
            (continuous_fst.sub continuous_snd))).aestronglyMeasurable (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cauchyPDFReal_zero_nonneg _ _)
            (cauchyPDFReal_zero_nonneg _ _))]
          exact mul_le_mul_of_nonneg_right (cauchyPDFReal_zero_le hu _)
            (cauchyPDFReal_zero_nonneg _ _))
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [← integral_add_right_eq_self _ y]
    simpa [sub_sub, add_comm] using cauchyPDFReal_conv_add hu hη (u.re - y)
  have hf_diff : ∀ u ∈ U, DifferentiableAt ℂ f u := fun u hu ↦
    (analyticOnNhd_resolventTransform μ u hu).differentiableAt.sub
      (((analyticOnNhd_resolventTransform ρ (u + (η₀ : ℂ) * I)
        (by simp; linarith [hu.out])).differentiableAt.hasDerivAt.comp u
          ((hasDerivAt_id u).add_const _)).differentiableAt)
  have hconst (y : ℝ) (hy : 0 < y) : f z = f ((y : ℂ) * I) :=
    hU_open.is_const_of_deriv_eq_zero
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
      (fun u hu ↦ (hf_diff u hu).differentiableWithinAt)
      (fun u hu ↦ deriv_eq_zero_of_im_eq_zero_on_open hU_open hu (hf_diff u hu) hf_im)
      hz (by simpa [U] using hy)
  have htend : Tendsto (fun y : ℝ ↦ ‖f ((y : ℂ) * I)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
        have h1 := norm_resolventTransform_le (μ := μ) (z := (y : ℂ) * I) (by simpa using hy.ne')
        have h2 := norm_resolventTransform_le (μ := ρ) (z := (y : ℂ) * I + (η₀ : ℂ) * I)
          (by simp; linarith)
        simp only [im_real_mul, I_im, mul_one, add_im, abs_of_pos hy,
          abs_of_pos (add_pos hy hη)] at h1 h2
        exact (norm_sub_le _ _).trans (add_le_add h1 h2))
      (show Tendsto (fun y : ℝ ↦ y⁻¹ * μ.real Set.univ + (y + η₀)⁻¹ * ρ.real Set.univ)
        atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.mul_const (μ.real Set.univ)).add
          ((tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).mul_const
            (ρ.real Set.univ)))
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
      congrArg norm (hconst y hy))) htend))

/-! ### Semicircular flow Pastur equation, a priori bounds, and witnesses -/

/-- The semicircular flow variance scale `σ_t = 1 - exp (-t)`. -/
def semicircularFlowScale (t : ℝ) : ℝ := 1 - Real.exp (-t)

/-- Definitional expansion of `ProbabilityTheory.semicircularFlowScale`. -/
theorem semicircularFlowScale_def (t : ℝ) : semicircularFlowScale t = 1 - Real.exp (-t) := by rfl

@[simp] theorem semicircularFlowScale_zero : semicircularFlowScale 0 = 0 := by
  simp [semicircularFlowScale_def]

/-- `semicircularFlowScale t` is strictly positive whenever `0 < t`. -/
theorem semicircularFlowScale_pos {t : ℝ} (ht : 0 < t) : 0 < semicircularFlowScale t := by
  rw [semicircularFlowScale_def]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]

/-- `semicircularFlowScale t` is nonnegative whenever `0 ≤ t`. -/
theorem semicircularFlowScale_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ semicircularFlowScale t := by
  rw [semicircularFlowScale_def]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

/-- `semicircularFlowScale t < 1` for every real `t`. -/
theorem semicircularFlowScale_lt_one (t : ℝ) : semicircularFlowScale t < 1 := by
  rw [semicircularFlowScale_def]; linarith [Real.exp_pos (-t)]

/-- Elementary upper bound `semicircularFlowScale t ≤ t` for all `t : ℝ`. -/
theorem semicircularFlowScale_le_self (t : ℝ) : semicircularFlowScale t ≤ t := by
  rw [semicircularFlowScale_def]; linarith [Real.add_one_le_exp (-t)]

/-- The rescaled resolvent transform `\tilde m_t(z) = exp (t / 2) * m_ρ(exp (t / 2) * z)`. -/
def rescaledResolventTransform (ρ : Measure ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (t / 2) : ℂ) * resolventTransform ρ ((Real.exp (t / 2) : ℂ) * z)

/-- Definitional expansion of `ProbabilityTheory.rescaledResolventTransform`. -/
theorem rescaledResolventTransform_def (ρ : Measure ℝ) (t : ℝ) (z : ℂ) :
    rescaledResolventTransform ρ t z =
      (Real.exp (t / 2) : ℂ) * resolventTransform ρ ((Real.exp (t / 2) : ℂ) * z) := by rfl

@[simp] theorem rescaledResolventTransform_zero (ρ : Measure ℝ) (z : ℂ) :
    rescaledResolventTransform ρ 0 z = resolventTransform ρ z := by
  simp [rescaledResolventTransform_def]

/-- Integral representation `\tilde m_t(z) = ∫ (exp (-t / 2) * y - z)⁻¹ dρ(y)`. -/
theorem rescaledResolventTransform_eq_integral (ρ : Measure ℝ) (t : ℝ) (z : ℂ) :
    rescaledResolventTransform ρ t z = ∫ y, (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z)⁻¹ ∂ρ := by
  rw [rescaledResolventTransform_def, resolventTransform_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap,
    show (y : ℂ) - (Real.exp (t / 2) : ℂ) * z =
      (Real.exp (t / 2) : ℂ) * (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z) by
      rw [ofReal_mul]; linear_combination -(y : ℂ) * exp_mul_exp_neg_half t,
    mul_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr (Real.exp_ne_zero _))]

/-- Predicate asserting that `m : ℝ → ℂ → ℂ` solves the semicircular flow Pastur equation
started from `ρ` on the upper half-plane `ℂ⁺`. -/
def IsSemicircularFlowTransform (ρ : Measure ℝ) (m : ℝ → ℂ → ℂ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃z : ℂ⦄, 0 < z.im → 0 < (m t z).im ∧
    m t z = ∫ y, (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z -
      (semicircularFlowScale t : ℂ) * m t z)⁻¹ ∂ρ

@[simp] theorem isSemicircularFlowTransform_iff (ρ : Measure ℝ) (m : ℝ → ℂ → ℂ) :
    IsSemicircularFlowTransform ρ m ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃z : ℂ⦄, 0 < z.im → 0 < (m t z).im ∧
        m t z = ∫ y, (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z -
          (semicircularFlowScale t : ℂ) * m t z)⁻¹ ∂ρ := Iff.rfl

/-- Strict positivity of `(m t z).im` on the upper half-plane. -/
theorem IsSemicircularFlowTransform.im_pos {ρ : Measure ℝ} {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    0 < (m t z).im := (hm ht hz).1

/-- Pastur integral equation satisfied by a semicircular flow transform. -/
theorem IsSemicircularFlowTransform.eq_integral {ρ : Measure ℝ} {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    m t z = ∫ y, (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z -
      (semicircularFlowScale t : ℂ) * m t z)⁻¹ ∂ρ := (hm ht hz).2

/-- At `t = 0`, a semicircular flow transform coincides with `resolventTransform ρ` on `ℂ⁺`. -/
theorem IsSemicircularFlowTransform.at_zero {ρ : Measure ℝ} {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {z : ℂ} (hz : 0 < z.im) :
    m 0 z = resolventTransform ρ z := by
  rw [hm.eq_integral le_rfl hz, resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- Rescaled Pastur identity:
`m t z = rescaledResolventTransform ρ t (z + semicircularFlowScale t * m t z)`. -/
theorem IsSemicircularFlowTransform.eq_rescaled {ρ : Measure ℝ} {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    m t z = rescaledResolventTransform ρ t (z + (semicircularFlowScale t : ℂ) * m t z) := by
  conv_lhs => rw [hm.eq_integral ht hz]
  rw [rescaledResolventTransform_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [sub_add_eq_sub_sub])

private lemma sub_scaled_ne_zero (t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) (y : ℝ) :
    ((Real.exp (-t / 2) * y : ℝ) : ℂ) - ζ ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  rw [sub_im, ofReal_im, zero_im, zero_sub, neg_eq_zero] at this; exact hζ.ne' this

private lemma norm_scaledRes_le (t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) (y : ℝ) :
    ‖scaledRes t ζ y‖ ≤ ζ.im⁻¹ := by
  rw [norm_inv]; refine inv_anti₀ hζ ?_
  have h1 := Complex.abs_im_le_norm (((Real.exp (-t / 2) * y : ℝ) : ℂ) - ζ)
  rwa [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hζ] at h1

private lemma memLp_scaledRes {ρ : Measure ℝ} [IsFiniteMeasure ρ] {t : ℝ} {ζ : ℂ}
    (hζ : 0 < ζ.im) : MemLp (scaledRes t ζ) (ENNReal.ofReal 2) ρ :=
  MemLp.of_bound (((continuous_ofReal.comp (continuous_const.mul continuous_id)).sub
    continuous_const).inv₀ (sub_scaled_ne_zero t hζ)).aestronglyMeasurable ζ.im⁻¹
    (ae_of_all _ (norm_scaledRes_le t hζ))

private lemma integrable_scaledRes {ρ : Measure ℝ} [IsFiniteMeasure ρ] {t : ℝ} {ζ : ℂ}
    (hζ : 0 < ζ.im) : Integrable (scaledRes t ζ) ρ :=
  (memLp_scaledRes hζ).integrable (by norm_num)

private lemma integral_norm_sq_scaledRes {ρ : Measure ℝ} [IsFiniteMeasure ρ] {t : ℝ} {ζ : ℂ}
    (hζ : 0 < ζ.im) :
    ∫ y, ‖scaledRes t ζ y‖ ^ 2 ∂ρ = (rescaledResolventTransform ρ t ζ).im / ζ.im := by
  rw [rescaledResolventTransform_eq_integral, ← RCLike.im_eq_complex_im,
    ← integral_im (integrable_scaledRes hζ), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [scaledRes]
  rw [RCLike.im_eq_complex_im, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_inv, inv_pow,
    sub_im, ofReal_im, zero_sub, neg_neg, div_div, mul_comm, div_mul_cancel_right₀ hζ.ne']

/-- Cauchy--Schwarz quadratic bound for the semicircular flow transform of a probability measure:
`‖m t z‖ ^ 2 ≤ (m t z).im / (z.im + semicircularFlowScale t * (m t z).im)`. -/
theorem IsSemicircularFlowTransform.norm_sq_le_im_div {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 < z.im) :
    ‖m t z‖ ^ 2 ≤ (m t z).im / (z.im + semicircularFlowScale t * (m t z).im) := by
  set ζ : ℂ := z + (semicircularFlowScale t : ℂ) * m t z
  have hζ : 0 < ζ.im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_nonneg ht; have := hm.im_pos ht hz
    positivity
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_scaledRes (ρ := ρ) (t := t) hζ) (memLp_const (1 : ℂ))
  simp only [norm_one, mul_one, Real.rpow_two, one_pow, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, ← Real.sqrt_eq_rpow, Real.sqrt_one,
    integral_norm_sq_scaledRes hζ] at h
  rw [← hm.eq_rescaled ht hz, show ζ.im = z.im + semicircularFlowScale t * (m t z).im from
    im_add_real_mul _ _ _] at h
  have hnorm : ‖m t z‖ ≤
      Real.sqrt ((m t z).im / (z.im + semicircularFlowScale t * (m t z).im)) := by
    conv_lhs => rw [hm.eq_rescaled ht hz, rescaledResolventTransform_eq_integral]
    exact (norm_integral_le_integral_norm _).trans h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
    (Real.sq_sqrt (div_nonneg (hm.im_pos ht hz).le (by
      have := semicircularFlowScale_nonneg ht; have := hm.im_pos ht hz; positivity)))

/-- A priori bound: `‖m t z‖ ≤ √((semicircularFlowScale t)⁻¹)` for `t > 0`, `z ∈ ℂ⁺`. -/
theorem IsSemicircularFlowTransform.norm_le_inv_sqrt_scale {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) :
    ‖m t z‖ ≤ Real.sqrt (semicircularFlowScale t)⁻¹ := by
  have hσ := semicircularFlowScale_pos ht; have him := hm.im_pos ht.le hz
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
    ((hm.norm_sq_le_im_div ht.le hz).trans
      ((div_le_div_of_nonneg_left him.le (by positivity) (by linarith)).trans_eq
        (div_mul_cancel_right₀ him.ne' _)))

/-- Positive witness: `TauCeti.Probability.semicircleReal 0 1` is a fixed point of the flow. -/
theorem semicircleReal_isSemicircularFlowTransform :
    IsSemicircularFlowTransform (TauCeti.Probability.semicircleReal 0 1)
      (fun _ z ↦ resolventTransform (TauCeti.Probability.semicircleReal 0 1) z) := by
  intro t ht z hz
  set μ := TauCeti.Probability.semicircleReal 0 1; set w := resolventTransform μ z
  have hw_im : 0 < w.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero μ) hz
  have hquad : (1 : ℂ) * (w * w) + (z - (0 : ℝ)) * w + 1 = 0 :=
    ((TauCeti.Probability.eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).1 rfl).2
  set ζ : ℂ := (Real.exp (t / 2) : ℂ) * (z + (semicircularFlowScale t : ℂ) * w)
  have hζ_im : 0 < ζ.im := by
    rw [im_real_mul, im_add_real_mul]
    exact mul_pos (Real.exp_pos _) (by nlinarith [semicircularFlowScale_nonneg ht])
  set u : ℂ := (Real.exp (-t / 2) : ℂ) * w
  have hu_eq : u = resolventTransform μ ζ :=
    (TauCeti.Probability.eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hζ_im).2
      ⟨by rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hw_im, by
        have he1 : (Real.exp (-t / 2) : ℂ) * (Real.exp (-t / 2) : ℂ) = (Real.exp (-t) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, show -t / 2 + -t / 2 = -t by ring]
        simp only [u, ζ, semicircularFlowScale_def, NNReal.coe_one, ofReal_sub, ofReal_one,
          ofReal_zero, sub_zero] at hquad ⊢
        linear_combination hquad + (w * w) * he1 +
          (z * w + (1 - (Real.exp (-t) : ℂ)) * (w * w)) * exp_mul_exp_neg_half t⟩
  have hres : w = rescaledResolventTransform μ t (z + (semicircularFlowScale t : ℂ) * w) := by
    rw [rescaledResolventTransform_def, ← hu_eq]; simp only [u]
    linear_combination -w * exp_mul_exp_neg_half t
  refine ⟨hw_im, ?_⟩
  change w = ∫ y, (((Real.exp (-t / 2) * y : ℝ) : ℂ) - z - (semicircularFlowScale t : ℂ) * w)⁻¹ ∂μ
  conv_lhs => rw [hres]; rw [rescaledResolventTransform_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [sub_add_eq_sub_sub])

/-- Negative witness: the time-constant resolvent transform of `Measure.dirac 0` does NOT satisfy
`IsSemicircularFlowTransform (Measure.dirac 0)`. -/
theorem not_const_dirac_isSemicircularFlowTransform :
    ¬ IsSemicircularFlowTransform (Measure.dirac (0 : ℝ))
      (fun _ z ↦ resolventTransform (Measure.dirac (0 : ℝ)) z) := by
  intro h; have h1 := (h zero_le_one (z := I) (by simp)).2; dsimp only at h1
  rw [show resolventTransform (Measure.dirac (0 : ℝ)) I = I by
    simp [resolvent, Ring.inverse_eq_inv'], integral_dirac] at h1
  have hne : -I - (semicircularFlowScale 1 : ℂ) * I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith [semicircularFlowScale_pos zero_lt_one]
  have hre := congrArg Complex.re
    (congrArg (fun w : ℂ ↦ w * (-I - (semicircularFlowScale 1 : ℂ) * I)) (by simpa using h1))
  rw [inv_mul_cancel₀ hne] at hre
  simp [mul_sub, mul_comm I ((semicircularFlowScale 1 : ℂ) * I), mul_assoc] at hre
  linarith [semicircularFlowScale_pos zero_lt_one]

/-! ### Holomorphicity, spatial derivative, and complex Burgers' equation -/

private lemma hasDerivAt_rescaledResolventTransform {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    HasDerivAt (rescaledResolventTransform ρ t) (∫ y, scaledRes t ζ y ^ 2 ∂ρ) ζ := by
  have hd0 := hasDerivAt_resolventTransform ((Real.exp (t / 2) : ℂ) * ζ)
    (notMem_support_of_im_pos ρ (by rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hζ))
  have hd1 : HasDerivAt (fun w : ℂ ↦ (Real.exp (t / 2) : ℂ) * w) (Real.exp (t / 2) : ℂ) ζ := by
    simpa only [mul_one] using (hasDerivAt_id' ζ).const_mul (Real.exp (t / 2) : ℂ)
  convert (hd0.comp ζ hd1).const_mul (Real.exp (t / 2) : ℂ) using 1
  · ext w; rfl
  · rw [mul_comm _ (Real.exp (t / 2) : ℂ), ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [scaledRes]
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap,
      show (y : ℂ) - (Real.exp (t / 2) : ℂ) * ζ =
        (Real.exp (t / 2) : ℂ) * (((Real.exp (-t / 2) * y : ℝ) : ℂ) - ζ) by
        rw [ofReal_mul]; linear_combination -(y : ℂ) * exp_mul_exp_neg_half t, mul_inv, mul_pow,
      inv_pow]
    field_simp [ofReal_ne_zero.mpr (Real.exp_ne_zero (t / 2))]

private lemma norm_integral_mul_scaledRes_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {t₁ t₂ : ℝ} {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < ζ₁.im) (hζ₂ : 0 < ζ₂.im) :
    ‖∫ y, scaledRes t₁ ζ₁ y * scaledRes t₂ ζ₂ y ∂ρ‖ ≤
      Real.sqrt ((rescaledResolventTransform ρ t₁ ζ₁).im / ζ₁.im) *
        Real.sqrt ((rescaledResolventTransform ρ t₂ ζ₂).im / ζ₂.im) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_scaledRes (ρ := ρ) (t := t₁) hζ₁) (memLp_scaledRes (ρ := ρ) (t := t₂) hζ₂)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, integral_norm_sq_scaledRes hζ₁,
    integral_norm_sq_scaledRes hζ₂] at h
  exact (show ‖∫ y, scaledRes t₁ ζ₁ y * scaledRes t₂ ζ₂ y ∂ρ‖ ≤
      ∫ y, ‖scaledRes t₁ ζ₁ y‖ * ‖scaledRes t₂ ζ₂ y‖ ∂ρ by
    simpa only [norm_mul] using
      norm_integral_le_integral_norm (fun y ↦ scaledRes t₁ ζ₁ y * scaledRes t₂ ζ₂ y)).trans h

private lemma one_sub_scale_mul_deriv_ne_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 < z.im) :
    1 - (semicircularFlowScale t : ℂ) * deriv (rescaledResolventTransform ρ t)
      (z + (semicircularFlowScale t : ℂ) * m t z) ≠ 0 := by
  set σ : ℝ := semicircularFlowScale t; have hσ := semicircularFlowScale_nonneg ht
  set ζ₀ : ℂ := z + (σ : ℂ) * m t z
  have hζ₀ : 0 < ζ₀.im := by rw [im_add_real_mul]; have := hm.im_pos ht hz; positivity
  have hlt : ‖(σ : ℂ) * deriv (rescaledResolventTransform ρ t) ζ₀‖ < 1 := by
    rw [norm_ofReal_mul_nonneg hσ, (hasDerivAt_rescaledResolventTransform t hζ₀).deriv,
      show (∫ y, scaledRes t ζ₀ y ^ 2 ∂ρ) = ∫ y, scaledRes t ζ₀ y * scaledRes t ζ₀ y ∂ρ from
        integral_congr_ae (ae_of_all _ fun _ ↦ sq _)]
    have hbd := norm_integral_mul_scaledRes_le (ρ := ρ) (t₁ := t) (t₂ := t) hζ₀ hζ₀
    rw [← hm.eq_rescaled ht hz, Real.mul_self_sqrt (div_nonneg (hm.im_pos ht hz).le hζ₀.le),
      im_add_real_mul] at hbd
    calc σ * _ ≤ (σ * (m t z).im) / (z.im + σ * (m t z).im) :=
          (mul_le_mul_of_nonneg_left hbd hσ).trans_eq (by ring)
      _ < 1 := (div_lt_one (by have := hm.im_pos ht hz; positivity)).2 (by linarith)
  exact fun h0 ↦ lt_irrefl (1 : ℝ) (by rwa [(sub_eq_zero.1 h0).symm, norm_one] at hlt)

private lemma inv_sub_inv_zero {t : ℝ} {ζ z : ℂ} (hζ : 0 < ζ.im) (hz : 0 < z.im) (y : ℝ) :
    scaledRes t ζ y - scaledRes 0 z y =
      (((1 - Real.exp (-t / 2) : ℝ) : ℂ) * (y : ℂ) + (ζ - z)) *
        (scaledRes t ζ y * scaledRes 0 z y) := by
  have h1' := mul_inv_cancel₀ (sub_scaled_ne_zero t hζ y)
  have h2' := mul_inv_cancel₀ (sub_scaled_ne_zero 0 hz y)
  simp only [scaledRes, neg_zero, zero_div, Real.exp_zero, one_mul, ofReal_sub, ofReal_one,
    ofReal_mul] at h1' h2' ⊢
  linear_combination -(((Real.exp (-t / 2) : ℂ) * y - ζ)⁻¹) * h2' + ((y : ℂ) - z)⁻¹ * h1'

private lemma semicircularFlow_diff {ρ : Measure ℝ} [IsFiniteMeasure ρ] {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {u z : ℂ} (hu : 0 < u.im) (hz : 0 < z.im) :
    let σ := semicircularFlowScale; let c := Real.exp ((s - t) / 2)
    let J := ∫ y, scaledRes s (u + (σ s : ℂ) * m s u) y *
      scaledRes t (z + (σ t : ℂ) * m t z) y ∂ρ
    (1 - ((c * σ s : ℝ) : ℂ) * J) * (m s u - m t z) =
      ((c - 1 : ℝ) : ℂ) * m t z +
        (((c : ℂ) * u - z) + ((c * σ s - σ t : ℝ) : ℂ) * m t z) * J := by
  intro σ c J
  set ζs := u + (σ s : ℂ) * m s u; set ζt := z + (σ t : ℂ) * m t z
  have hζs : 0 < ζs.im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_nonneg hs; have := hm.im_pos hs hu
    positivity
  have hζt : 0 < ζt.im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_nonneg ht; have := hm.im_pos ht hz
    positivity
  have hc : (c : ℂ) * (Real.exp (-s / 2) : ℂ) = (Real.exp (-t / 2) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add, show (s - t) / 2 + -s / 2 = -t / 2 by ring]
  have halg (y : ℝ) : scaledRes s ζs y - (c : ℂ) * scaledRes t ζt y =
      ((c : ℂ) * ζs - ζt) * (scaledRes s ζs y * scaledRes t ζt y) := by
    have h1 := mul_inv_cancel₀ (sub_scaled_ne_zero s hζs y)
    have h2 := mul_inv_cancel₀ (sub_scaled_ne_zero t hζt y)
    simp only [scaledRes, ofReal_mul] at h1 h2 ⊢
    linear_combination -((Real.exp (-s / 2) : ℂ) * y - ζs)⁻¹ * h2 +
      (c : ℂ) * ((Real.exp (-t / 2) : ℂ) * y - ζt)⁻¹ * h1 -
      (y : ℂ) * ((Real.exp (-s / 2) : ℂ) * y - ζs)⁻¹ * ((Real.exp (-t / 2) : ℂ) * y - ζt)⁻¹ * hc
  have hsub : m s u - (c : ℂ) * m t z = ((c : ℂ) * ζs - ζt) * J := by
    conv_lhs => rw [hm.eq_rescaled hs hu, hm.eq_rescaled ht hz]
    rw [rescaledResolventTransform_eq_integral, rescaledResolventTransform_eq_integral,
      ← integral_const_mul, ← integral_sub (integrable_scaledRes hζs)
        ((integrable_scaledRes hζt).const_mul _)]
    simp_rw [halg, integral_const_mul]; rfl
  rw [show (c : ℂ) * ζs - ζt = ((c : ℂ) * u - z) + ((c * σ s - σ t : ℝ) : ℂ) * m t z +
      ((c * σ s : ℝ) : ℂ) * (m s u - m t z) by
    simp only [ζs, ζt, ofReal_sub, ofReal_mul]; ring] at hsub
  simp only [ofReal_sub, ofReal_one] at hsub ⊢; linear_combination hsub

private lemma continuousAt_semicircularFlow_prod {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun p : ℝ × ℂ ↦ m p.1 p.2) (t, z) := by
  set σ : ℝ → ℝ := semicircularFlowScale; set c : ℝ → ℝ := fun s ↦ Real.exp ((s - t) / 2)
  have hσt : 0 < σ t := semicircularFlowScale_pos ht; have hmt_im := hm.im_pos ht.le hz
  set η₀ : ℝ := z.im / 2 with hη₀_def; have hη₀ : 0 < η₀ := half_pos hz
  set K : ℝ := η₀⁻¹ * z.im⁻¹ * ρ.real Set.univ
  set q₀ : ℝ := (σ t * (m t z).im) / (z.im + σ t * (m t z).im)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_lt : q₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set q : ℝ := Real.sqrt ((1 + q₀) / 2)
  have hq_lt : q < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hnhds : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, z),
      (0 < p.1 ∧ c p.1 ^ 2 * σ p.1 < ((1 + q₀) / (2 * q₀)) * σ t) ∧ p.2 ∈ ball z η₀ := by
    rw [nhds_prod_eq]
    have hcont : Continuous (fun s ↦ c s ^ 2 * (1 - Real.exp (-s))) := by dsimp [c]; fun_prop
    have h1 : 1 < (1 + q₀) / (2 * q₀) := by rw [one_lt_div (by positivity)]; linarith
    exact (Filter.Eventually.and (Ioi_mem_nhds ht) ((hcont.tendsto t).eventually
      (Iio_mem_nhds (by simpa [c, σ, semicircularFlowScale_def] using
        mul_lt_mul_of_pos_right h1 hσt)))).prod_mk (ball_mem_nhds z hη₀)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun p : ℝ × ℂ ↦ (1 - q)⁻¹ * (|c p.1 - 1| * ‖m t z‖ +
      (‖(c p.1 : ℂ) * p.2 - z‖ + |c p.1 * σ p.1 - σ t| * ‖m t z‖) * K)) (𝓝 (t, z)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℂ ↦ (1 - q)⁻¹ * (|c p.1 - 1| * ‖m t z‖ +
        (‖(c p.1 : ℂ) * p.2 - z‖ + |c p.1 * (1 - Real.exp (-p.1)) - σ t| * ‖m t z‖) * K)) := by
      dsimp [c]; fun_prop
    convert hc.tendsto (t, z) using 1
    · ext p; simp [σ, semicircularFlowScale_def]
    · congr 1; simp [c, σ, semicircularFlowScale_def]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hnhds] with ⟨s, u⟩ ⟨⟨hs, hcσ_lt⟩, hu⟩
  have hu_im : η₀ < u.im := by
    rw [mem_ball, dist_eq_norm] at hu
    have h1 := (Complex.abs_im_le_norm (u - z)).trans_lt hu; rw [sub_im, abs_lt] at h1; linarith
  have hcs : 0 < c s := Real.exp_pos _; have hσs : 0 < σ s := semicircularFlowScale_pos hs
  set ζs := u + (σ s : ℂ) * m s u; set ζt := z + (σ t : ℂ) * m t z
  have hζs_im : η₀ ≤ ζs.im := by rw [im_add_real_mul]; nlinarith [hm.im_pos hs.le (hη₀.trans hu_im)]
  have hζt_im : z.im ≤ ζt.im := by rw [im_add_real_mul]; nlinarith
  have hζs : 0 < ζs.im := hη₀.trans_le hζs_im; have hζt : 0 < ζt.im := hz.trans_le hζt_im
  set J : ℂ := ∫ y, scaledRes s ζs y * scaledRes t ζt y ∂ρ
  have hσJ : ‖((c s * σ s : ℝ) : ℂ) * J‖ ≤ q := by
    have hbd := norm_integral_mul_scaledRes_le (ρ := ρ) (t₁ := s) (t₂ := t) hζs hζt
    rw [← hm.eq_rescaled hs.le (hη₀.trans hu_im), ← hm.eq_rescaled ht.le hz,
      im_add_real_mul, im_add_real_mul] at hbd
    rw [norm_ofReal_mul_nonneg (mul_nonneg hcs.le hσs.le)]
    have hmul : c s * σ s * (Real.sqrt ((m s u).im / (u.im + σ s * (m s u).im)) *
        Real.sqrt ((m t z).im / (z.im + σ t * (m t z).im))) =
        Real.sqrt ((σ s * (m s u).im) / (u.im + σ s * (m s u).im)) *
          Real.sqrt ((c s ^ 2 * σ s * (m t z).im) / (z.im + σ t * (m t z).im)) := by
      rw [mul_div_assoc (σ s), mul_div_assoc (c s ^ 2 * σ s), Real.sqrt_mul hσs.le,
        Real.sqrt_mul (mul_nonneg (sq_nonneg _) hσs.le), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hcs.le]
      calc c s * σ s * _ = c s * (Real.sqrt (σ s) * Real.sqrt (σ s)) * _ := by
            rw [Real.mul_self_sqrt hσs.le]
        _ = _ := by ring
    have hf1 : Real.sqrt ((σ s * (m s u).im) / (u.im + σ s * (m s u).im)) ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one (by
        have hu0 := hη₀.trans hu_im; have := hm.im_pos hs.le hu0; positivity)).2 (by linarith))
    have hf2 : (c s ^ 2 * σ s * (m t z).im) / (z.im + σ t * (m t z).im) ≤ (1 + q₀) / 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcσ_lt.le hmt_im.le)
        (by positivity)).trans_eq (by
          have : z.im + σ t * (m t z).im ≠ 0 := by positivity
          dsimp only [q₀]; field_simp [hq₀_pos.ne', hσt.ne'])
    exact ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq hmul).trans
      ((mul_le_mul hf1 (Real.sqrt_le_sqrt hf2) (Real.sqrt_nonneg _) zero_le_one).trans_eq
        (one_mul q))
  have hJ : ‖J‖ ≤ K := norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
    rw [norm_mul]; exact mul_le_mul ((norm_scaledRes_le s hζs y).trans (inv_anti₀ hη₀ hζs_im))
      ((norm_scaledRes_le t hζt y).trans (inv_anti₀ hz hζt_im)) (norm_nonneg _) (by positivity))
  have hlow : 1 - q ≤ ‖1 - ((c s * σ s : ℝ) : ℂ) * J‖ := by
    have := norm_sub_norm_le (1 : ℂ) (((c s * σ s : ℝ) : ℂ) * J); rw [norm_one] at this; linarith
  have hrhs := congrArg norm (semicircularFlow_diff hm hs.le ht.le (hη₀.trans hu_im) hz)
  rw [norm_mul] at hrhs; rw [inv_mul_eq_div, le_div_iff₀' (sub_pos.mpr hq_lt)]
  refine ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrhs.le).trans
    ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · simp only [norm_mul, norm_real, Real.norm_eq_abs]; exact le_rfl
  · rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hJ
      (norm_nonneg _) (by positivity)
    simp only [norm_mul, norm_real, Real.norm_eq_abs]; exact le_rfl

/-- Spatial complex differentiability of `m t` on the upper half-plane, derived directly from
`IsSemicircularFlowTransform ρ m` with no extra regularity assumptions. -/
theorem IsSemicircularFlowTransform.hasDerivAt_space {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (m t)
      (deriv (rescaledResolventTransform ρ t) (z + (semicircularFlowScale t : ℂ) * m t z) /
        (1 - (semicircularFlowScale t : ℂ) *
          deriv (rescaledResolventTransform ρ t)
            (z + (semicircularFlowScale t : ℂ) * m t z))) z := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [semicircularFlowScale_zero, ofReal_zero, zero_mul, add_zero, sub_zero, div_one]
    rw [show rescaledResolventTransform ρ 0 = resolventTransform ρ by ext w; simp]
    exact (analyticOnNhd_resolventTransform ρ z hz).differentiableAt.hasDerivAt
      |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) fun u hu ↦ hm.at_zero hu)
  · set σ : ℝ := semicircularFlowScale t
    have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (semicircularFlowScale_pos htpos).ne'
    set ζ₀ : ℂ := z + (σ : ℂ) * m t z; set J₀ : ℂ := deriv (rescaledResolventTransform ρ t) ζ₀
    have hζ₀ : 0 < ζ₀.im := by
      rw [im_add_real_mul]; have := semicircularFlowScale_pos htpos; have := hm.im_pos ht hz
      positivity
    have hden : 1 - (σ : ℂ) * J₀ ≠ 0 := one_sub_scale_mul_deriv_ne_zero hm ht hz
    have hF : HasDerivAt (fun ζ ↦ ζ - (σ : ℂ) * rescaledResolventTransform ρ t ζ)
        (1 - (σ : ℂ) * J₀) ζ₀ := (hasDerivAt_id' ζ₀).sub
      ((hasDerivAt_rescaledResolventTransform (ρ := ρ) t hζ₀).differentiableAt.hasDerivAt.const_mul
        (σ : ℂ))
    have hdZ : HasDerivAt (fun u ↦ u + (σ : ℂ) * m t u) (1 - (σ : ℂ) * J₀)⁻¹ z :=
      hF.of_local_left_inverse (continuousAt_id.add (continuousAt_const.mul
        ((continuousAt_semicircularFlow_prod hm htpos hz).comp (f := fun u : ℂ ↦ (t, u))
          (continuousAt_const.prodMk continuousAt_id)))) hden
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
          fun u hu ↦ by rw [← hm.eq_rescaled ht hu, add_sub_cancel_right])
    convert ((hdZ.sub (hasDerivAt_id' z)).const_mul (σ : ℂ)⁻¹) using 1
    · ext u; simp only [Pi.sub_apply, add_sub_cancel_left, inv_mul_cancel_left₀ hσC]
    · have hden' : 1 - J₀ * (σ : ℂ) ≠ 0 := by rwa [mul_comm]
      field_simp [hσC, hden, hden']; ring

/-- Every semicircular flow transform `m t` of a finite measure is complex-analytic on `ℂ⁺`. -/
theorem IsSemicircularFlowTransform.analyticOnNhd {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticOnNhd ℂ (m t) {z : ℂ | 0 < z.im} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hm.hasDerivAt_space ht hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_im)

/-- **Complex Burgers' equation**: for every `t > 0` and `z ∈ ℂ⁺`, a semicircular flow
transform satisfies `∂_t m_t(z) = (1 / 2) * (m_t'(z) * (2 * m_t(z) + z) + m_t(z))`. -/
theorem hasDerivAt_semicircularFlow_burgers {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun s ↦ m s z)
      ((1 / 2 : ℂ) * (deriv (m t) z * (2 * m t z + z) + m t z)) t := by
  set σ : ℝ → ℝ := semicircularFlowScale; set E : ℂ := (Real.exp (t / 2) : ℂ)
  set ζ₀ : ℂ := z + (σ t : ℂ) * m t z; set w₀ : ℂ := E * ζ₀
  have hζ₀ : 0 < ζ₀.im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_pos ht; have := hm.im_pos ht.le hz
    positivity
  have hw₀ : 0 < w₀.im := by rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hζ₀
  set M₀ : ℂ := resolventTransform ρ w₀; set M₀' : ℂ := deriv (resolventTransform ρ) w₀
  set J₀ : ℂ := deriv (rescaledResolventTransform ρ t) ζ₀
  have hEM₀ : E * M₀ = m t z := (hm.eq_rescaled ht.le hz).symm
  have hE2M₀' : E * (E * M₀') = J₀ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ E * w) E ζ₀ := by
      simpa only [mul_one] using (hasDerivAt_id' ζ₀).const_mul E
    have h2 : J₀ = E * (M₀' * E) :=
      (((analyticOnNhd_resolventTransform ρ w₀ hw₀).differentiableAt.hasDerivAt.comp ζ₀
        h1).const_mul E).deriv
    rw [h2]; ring
  have hden : 1 - (σ t : ℂ) * J₀ ≠ 0 := one_sub_scale_mul_deriv_ne_zero hm ht.le hz
  have hde : HasDerivAt (fun s : ℝ ↦ (Real.exp (s / 2) : ℂ)) ((1 / 2 : ℂ) * E) t := by
    convert (HasDerivAt.exp ((hasDerivAt_id' t).div_const 2)).ofReal_comp using 1
    simp [E, mul_comm]
  have hdσ : HasDerivAt (fun s : ℝ ↦ (σ s : ℂ)) (Real.exp (-t) : ℂ) t :=
    (by convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp using 1; ring :
      HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t).ofReal_comp
  have hfe := hde.hasFDerivAt.comp (t, m t z) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have hfσ := hdσ.hasFDerivAt.comp (t, m t z) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have hfm := ((analyticOnNhd_resolventTransform ρ w₀ hw₀).differentiableAt.hasDerivAt.hasFDerivAt
    |>.restrictScalars ℝ).comp (t, m t z)
    (hfe.mul ((hasFDerivAt_const z (t, m t z)).add (hfσ.mul hasFDerivAt_snd)))
  set A : ℂ := (1 / 2 : ℂ) * m t z + ((1 / 2 : ℂ) * ζ₀ + (Real.exp (-t) : ℂ) * m t z) * J₀
  let L_inv : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (((LinearMap.mulLeft ℂ (1 - (σ t : ℂ) * J₀)⁻¹).toContinuousLinearMap.restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ + (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight A))
  have hdg := (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hfe.mul hfm))).of_comp_of_leftInverse
    (f'symm := L_inv) (continuousAt_id.prodMk ((continuousAt_semicircularFlow_prod hm ht hz).comp
      (f := fun s : ℝ ↦ (s, z)) (continuousAt_id.prodMk continuousAt_const)))
    (hasFDerivAt_id t |>.prodMk (hasFDerivAt_const 0 t))
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      Prod.ext rfl (sub_eq_zero.2 (hm.eq_rescaled hs.le hz))) fun ⟨ds, dw⟩ ↦ by
      apply Prod.ext
      · simp [L_inv]
      · simp only [L_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          add_apply, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
          LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, zero_add,
          Complex.real_smul, smul_eq_mul, Function.comp_apply, Pi.mul_apply, Pi.add_apply,
          ContinuousLinearMap.toSpanSingleton_apply]
        simp only [M₀, M₀', w₀, E, ζ₀] at hEM₀ hE2M₀' ⊢
        linear_combination -(1 - (σ t : ℂ) * J₀)⁻¹ * ((ds : ℂ) * (1 / 2) * hEM₀ +
          ((ds : ℂ) * (1 / 2) * (z + (σ t : ℂ) * m t z) + (ds : ℂ) * (Real.exp (-t) : ℂ) * m t z +
            (σ t : ℂ) * dw) * hE2M₀') + dw * inv_mul_cancel₀ hden
  have hdm : HasDerivAt (fun s ↦ m s z) (A / (1 - (σ t : ℂ) * J₀)) t := by
    convert (hasFDerivAt_snd.comp t hdg).hasDerivAt using 1
    · rfl
    · simp [L_inv, div_eq_inv_mul]
  convert hdm using 1
  rw [show deriv (m t) z = J₀ / (1 - (σ t : ℂ) * J₀) from (hm.hasDerivAt_space ht.le hz).deriv]
  apply mul_right_cancel₀ hden; rw [div_mul_cancel₀ _ hden]
  calc _ = (1 / 2 : ℂ) * ((J₀ / (1 - (σ t : ℂ) * J₀) * (1 - (σ t : ℂ) * J₀)) *
              (2 * m t z + z) + m t z * (1 - (σ t : ℂ) * J₀)) := by ring
    _ = _ := by
        rw [div_mul_cancel₀ _ hden]
        simp only [A, ζ₀, σ, semicircularFlowScale_def, ofReal_sub, ofReal_one]; ring

/-! ### Spectral domain and short-time regularity stability -/

/-- Spectral strip domain `D_S(E₀) = {z ∈ ℂ : Re z ∈ [E₀ - S, E₀ + S], Im z ≥ 0}`. -/
def semicircularFlowDomain (E₀ S : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc (E₀ - S) (E₀ + S) ∧ 0 ≤ z.im}

@[simp] theorem mem_semicircularFlowDomain_iff {E₀ S : ℝ} {z : ℂ} :
    z ∈ semicircularFlowDomain E₀ S ↔ z.re ∈ Set.Icc (E₀ - S) (E₀ + S) ∧ 0 ≤ z.im := Iff.rfl

/-- Positive witness: `E₀` lies in `semicircularFlowDomain E₀ S` whenever `0 ≤ S`. -/
theorem mem_semicircularFlowDomain_self {E₀ S : ℝ} (hS : 0 ≤ S) :
    (E₀ : ℂ) ∈ semicircularFlowDomain E₀ S := by simp [hS]

/-- Negative witness: points in the open lower half-plane are outside `semicircularFlowDomain`. -/
theorem notMem_semicircularFlowDomain_of_im_neg {E₀ S : ℝ} {z : ℂ} (hz : z.im < 0) :
    z ∉ semicircularFlowDomain E₀ S := by simp [not_le.mpr hz]

private lemma exp_half_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.exp (t / 2) - 1 ∧ Real.exp (t / 2) - 1 ≤ t ∧ Real.exp (t / 2) ≤ 2 ∧
      Real.exp t ≤ 4 ∧ Real.exp (3 * t / 2) ≤ 8 := by
  have hpos : (0 : ℝ) < 1 - t / 2 := by linarith
  have hinv : Real.exp (t / 2) ≤ (1 - t / 2)⁻¹ := by
    rw [show Real.exp (t / 2) = (Real.exp (-(t / 2)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-(t / 2))])
  have hlin : (1 - t / 2)⁻¹ ≤ 1 + t := by rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  have he2 : Real.exp (t / 2) ≤ 2 := by linarith
  have het : Real.exp t ≤ 4 := by
    rw [show t = t / 2 + t / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (t / 2)]
  exact ⟨by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t / 2)], by linarith, he2, het,
    by rw [show 3 * t / 2 = t + t / 2 by ring, Real.exp_add]
       nlinarith [Real.exp_pos t, Real.exp_pos (t / 2)]⟩

private lemma deriv_rescaledResolventTransform_eq {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    deriv (rescaledResolventTransform ρ t) ζ =
      (Real.exp t : ℂ) * deriv (resolventTransform ρ) ((Real.exp (t / 2) : ℂ) * ζ) ∧
    deriv (deriv (rescaledResolventTransform ρ t)) ζ =
      (Real.exp (3 * t / 2) : ℂ) *
        deriv (deriv (resolventTransform ρ)) ((Real.exp (t / 2) : ℂ) * ζ) := by
  have hana := analyticOnNhd_resolventTransform ρ
  have hmul (u : ℂ) (hu : 0 < u.im) : 0 < ((Real.exp (t / 2) : ℂ) * u).im := by
    rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hu
  have hdm (u : ℂ) : HasDerivAt (fun w : ℂ ↦ (Real.exp (t / 2) : ℂ) * w)
      (Real.exp (t / 2) : ℂ) u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul (Real.exp (t / 2) : ℂ)
  have hd1 (u : ℂ) (hu : 0 < u.im) : deriv (rescaledResolventTransform ρ t) u =
      (Real.exp t : ℂ) * deriv (resolventTransform ρ) ((Real.exp (t / 2) : ℂ) * u) := by
    have h1 : HasDerivAt (rescaledResolventTransform ρ t)
        ((Real.exp (t / 2) : ℂ) * (deriv (resolventTransform ρ) ((Real.exp (t / 2) : ℂ) * u) *
          (Real.exp (t / 2) : ℂ))) u :=
      ((hana _ (hmul u hu)).differentiableAt.hasDerivAt.comp u (hdm u)).const_mul _
    rw [h1.deriv, mul_comm _ (Real.exp (t / 2) : ℂ), ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
      show t / 2 + t / 2 = t by ring]
  refine ⟨hd1 ζ hζ, ?_⟩
  have hev : deriv (rescaledResolventTransform ρ t) =ᶠ[𝓝 ζ]
      fun u ↦ (Real.exp t : ℂ) * deriv (resolventTransform ρ) ((Real.exp (t / 2) : ℂ) * u) :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ) hd1
  have h2 : HasDerivAt (fun u ↦ (Real.exp t : ℂ) * deriv (resolventTransform ρ)
      ((Real.exp (t / 2) : ℂ) * u)) ((Real.exp t : ℂ) * (deriv (deriv (resolventTransform ρ))
        ((Real.exp (t / 2) : ℂ) * ζ) * (Real.exp (t / 2) : ℂ))) ζ :=
    ((hana.deriv _ (hmul ζ hζ)).differentiableAt.hasDerivAt.comp ζ (hdm ζ)).const_mul _
  rw [hev.deriv_eq, h2.deriv, mul_comm _ (Real.exp (t / 2) : ℂ), ← mul_assoc, ← ofReal_mul,
    ← Real.exp_add, show t + t / 2 = 3 * t / 2 by ring]

private lemma deriv_deriv_flow_eq {ρ : Measure ℝ} [IsFiniteMeasure ρ] {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    let σ := semicircularFlowScale t; let ζ := z + (σ : ℂ) * m t z
    deriv (deriv (m t)) z = deriv (deriv (rescaledResolventTransform ρ t)) ζ /
      (1 - (σ : ℂ) * deriv (rescaledResolventTransform ρ t) ζ) ^ 3 := by
  intro σ ζ
  have hana : AnalyticOnNhd ℂ (rescaledResolventTransform ρ t) {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd (fun _ hw ↦ (hasDerivAt_rescaledResolventTransform t hw)
      |>.differentiableAt.differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_im)
  let g : ℂ → ℂ := deriv (rescaledResolventTransform ρ t) ∘ fun u ↦ u + (σ : ℂ) * m t u
  have hev : deriv (m t) =ᶠ[𝓝 z] fun u ↦ g u / (1 - (σ : ℂ) * g u) :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun u hu ↦ (hm.hasDerivAt_space ht hu).deriv
  have hζ : 0 < ζ.im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_nonneg ht; have := hm.im_pos ht hz
    positivity
  have hden : 1 - (σ : ℂ) * g z ≠ 0 := one_sub_scale_mul_deriv_ne_zero hm ht hz
  have hdζ : HasDerivAt (fun u ↦ u + (σ : ℂ) * m t u)
      (1 + (σ : ℂ) * (g z / (1 - (σ : ℂ) * g z))) z :=
    (hasDerivAt_id' z).add ((hm.hasDerivAt_space ht hz).const_mul (σ : ℂ))
  have hdg : HasDerivAt g (deriv (deriv (rescaledResolventTransform ρ t)) ζ *
      (1 + (σ : ℂ) * (g z / (1 - (σ : ℂ) * g z)))) z :=
    (hana.deriv ζ hζ).differentiableAt.hasDerivAt.comp z hdζ
  have hdq : HasDerivAt (fun u ↦ g u / (1 - (σ : ℂ) * g u)) _ z :=
    hdg.div ((hasDerivAt_const z (1 : ℂ)).sub (hdg.const_mul (σ : ℂ))) hden
  rw [hev.deriv_eq, hdq.deriv]
  dsimp only [g, Function.comp_def] at hden ⊢; simp only [ζ]; field_simp [hden]; ring

private lemma im_ge_of_mem_closedBall {z₀ u : ℂ} {r : ℝ} (hu : u ∈ closedBall z₀ r) :
    z₀.im - r ≤ u.im := by
  rw [mem_closedBall, dist_eq_norm] at hu
  have h1 := (Complex.abs_im_le_norm (u - z₀)).trans hu; rw [sub_im, abs_le] at h1; linarith

private lemma half_rpow_sub_one_le {x α : ℝ} (hx : 0 < x) (hα0 : 0 < α) :
    (x / 2) ^ (α - 1) ≤ 2 * x ^ (α - 1) := by
  rw [div_eq_mul_inv, Real.mul_rpow hx.le (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), show -(α - 1) = 1 - α by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2))
    (by positivity)

private lemma norm_exp_mul_shift_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z m : ℂ) :
    ‖(Real.exp (t / 2) : ℂ) * (z + (semicircularFlowScale t : ℂ) * m) - z‖ ≤
      (Real.exp (t / 2) - 1) * ‖z‖ + Real.exp (t / 2) * semicircularFlowScale t * ‖m‖ := by
  have ⟨hpos_e, _, _, _, _⟩ := exp_half_bounds ht0 ht1
  have hσ0 := semicircularFlowScale_nonneg ht0
  rw [show (Real.exp (t / 2) : ℂ) * (z + (semicircularFlowScale t : ℂ) * m) - z =
      ((Real.exp (t / 2) - 1 : ℝ) : ℂ) * z +
        ((Real.exp (t / 2) * semicircularFlowScale t : ℝ) : ℂ) * m by
    simp only [ofReal_sub, ofReal_one, ofReal_mul]; ring]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_ofReal_mul_nonneg hpos_e,
      norm_ofReal_mul_nonneg (mul_nonneg (Real.exp_pos _).le hσ0)])

private lemma flow_sub_zero_eq_integral {ρ : Measure ℝ} [IsFiniteMeasure ρ] {m : ℝ → ℂ → ℂ}
    (hm : IsSemicircularFlowTransform ρ m) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    m t z - m 0 z = ∫ y, (scaledRes t (z + (semicircularFlowScale t : ℂ) * m t z) y -
      scaledRes 0 z y) ∂ρ := by
  have hζ : 0 < (z + (semicircularFlowScale t : ℂ) * m t z).im := by
    rw [im_add_real_mul]; have := semicircularFlowScale_nonneg ht; have := hm.im_pos ht hz
    positivity
  conv_lhs =>
    rw [hm.at_zero hz, hm.eq_rescaled ht hz, rescaledResolventTransform_eq_integral,
      ← rescaledResolventTransform_zero ρ z, rescaledResolventTransform_eq_integral]
  exact (integral_sub (integrable_scaledRes hζ) (integrable_scaledRes hz)).symm

private lemma norm_flow_num_le {t : ℝ} (ht0 : 0 ≤ t) (y : ℝ) (m : ℂ) :
    ‖((1 - Real.exp (-t / 2) : ℝ) : ℂ) * (y : ℂ) + (semicircularFlowScale t : ℂ) * m‖ ≤
      (t / 2) * |y| + semicircularFlowScale t * ‖m‖ := by
  have h1e : 0 ≤ 1 - Real.exp (-t / 2) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t / 2 ≤ 0)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_ofReal_mul_nonneg h1e, norm_ofReal_mul_nonneg (semicircularFlowScale_nonneg ht0),
    norm_real, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t / 2)] :
    1 - Real.exp (-t / 2) ≤ t / 2) (abs_nonneg y)
  linarith

/-- **Short-time regularity stability**: uniform bounds on `m₀`, `m₀'`, `m₀''` on
`semicircularFlowDomain E₀ S` are preserved on `semicircularFlowDomain E₀ (S / 2)` for all
`0 ≤ t ≤ C' * Λ⁻¹ ^ 2`, together with `‖m t z - m 0 z‖ ≤ C₁ * t * Λ`. -/
theorem semicircularFlow_shortTime_bounds {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) (hint : Integrable id ρ)
    {E₀ S C₀ Λ : ℝ} (hS : 0 < S) (hC₀ : 0 < C₀) (hΛ : 1 ≤ Λ)
    (hm0 : ∀ z ∈ semicircularFlowDomain E₀ S, 0 < z.im → ‖resolventTransform ρ z‖ ≤ C₀)
    (hm1 : ∀ z ∈ semicircularFlowDomain E₀ S, 0 < z.im → ‖deriv (resolventTransform ρ) z‖ ≤ C₀ * Λ)
    (hm2 : ∀ z ∈ semicircularFlowDomain E₀ S, 0 < z.im →
      ‖deriv (deriv (resolventTransform ρ)) z‖ ≤ C₀ * Λ ^ 2) :
    ∃ C₁ > 0, ∃ C' > 0, ∀ t ∈ Set.Icc (0 : ℝ) (C' * Λ⁻¹ ^ 2),
      ∀ z ∈ semicircularFlowDomain E₀ (S / 2), 0 < z.im →
        ‖m t z‖ ≤ C₁ ∧ ‖m t z - m 0 z‖ ≤ C₁ * t * Λ ∧
        ‖deriv (m t) z‖ ≤ C₁ * Λ ∧ ‖deriv (deriv (m t)) z‖ ≤ C₁ * Λ ^ 2 := by
  set I₁ : ℝ := ∫ y : ℝ, |y| ∂ρ; have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set C' : ℝ := min 1 (min (S / (4 * (|E₀| + S / 2 + 1))) (min ((S / 8) ^ 2) (8 * C₀)⁻¹))
  set C₁ : ℝ := max (64 * C₀) (max (C₀ * (|E₀| + S / 2 + 2 + 4 * C₀)) (2 * C₀ + I₁))
  have hC' : 0 < C' := by positivity
  refine ⟨C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), C', hC',
    fun t ⟨ht0, ht_le⟩ z hzD hz ↦ ?_⟩
  have hΛpos : 0 < Λ := by linarith
  have htC : t ≤ C' := ht_le.trans
    (mul_le_of_le_one_right hC'.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hΛ)))
  have ht1 : t ≤ 1 := htC.trans (min_le_left _ _)
  have ⟨hpos_e, hexp_sub, hexp_half, hexp_t, hexp_3⟩ := exp_half_bounds ht0 ht1
  set σ : ℝ := semicircularFlowScale t; have hσ0 := semicircularFlowScale_nonneg ht0
  have hσ_le := semicircularFlowScale_le_self t; set ζ : ℂ := z + (σ : ℂ) * m t z
  have hζ_im : 0 < ζ.im := by rw [im_add_real_mul]; have := hm.im_pos ht0 hz; positivity
  set w : ℂ := (Real.exp (t / 2) : ℂ) * ζ
  have hw_im : 0 < w.im := by rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hζ_im
  have hσm : σ * ‖m t z‖ ≤ Real.sqrt t := by
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp [σ]
    · calc σ * ‖m t z‖ ≤ σ * Real.sqrt σ⁻¹ :=
            mul_le_mul_of_nonneg_left (hm.norm_le_inv_sqrt_scale htpos hz) hσ0
        _ = Real.sqrt σ := by
            rw [Real.sqrt_inv, ← div_eq_mul_inv,
              div_eq_iff (Real.sqrt_ne_zero'.mpr (semicircularFlowScale_pos htpos)),
              Real.mul_self_sqrt hσ0]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hσ_le
  have hzre : |z.re| ≤ |E₀| + S / 2 :=
    abs_le.2 ⟨by linarith [hzD.1.1, neg_abs_le E₀], by linarith [hzD.1.2, le_abs_self E₀]⟩
  have hwD : w ∈ semicircularFlowDomain E₀ S := by
    have h1 : t * (|E₀| + S / 2) ≤ S / 4 := by
      have hne : |E₀| + S / 2 + 1 ≠ 0 := by positivity
      calc t * (|E₀| + S / 2) ≤ (S / (4 * (|E₀| + S / 2 + 1))) * (|E₀| + S / 2 + 1) :=
            mul_le_mul (htC.trans ((min_le_right _ _).trans (min_le_left _ _)))
              (by linarith) (by positivity) (by positivity)
        _ = S / 4 := by field_simp [hne]
    have h2 : 2 * Real.sqrt t ≤ S / 4 := by
      have := Real.sqrt_le_sqrt
        (htC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      rw [Real.sqrt_sq (by positivity)] at this; linarith
    have hdiff : |w.re - z.re| ≤ S / 2 := by
      rw [show w.re - z.re = (Real.exp (t / 2) - 1) * z.re + Real.exp (t / 2) * (σ * (m t z).re) by
        simp only [w, ζ, mul_re, add_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos_e, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hσ0]
      have := mul_le_mul hexp_sub hzre (abs_nonneg _) ht0
      have := mul_le_mul hexp_half
        ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hσ0).trans hσm)
        (by positivity) (by positivity)
      linarith
    have ⟨ha, hb⟩ := abs_le.1 hdiff
    exact ⟨⟨by linarith [hzD.1.1], by linarith [hzD.1.2]⟩, hw_im.le⟩
  have hmt_bd : ‖m t z‖ ≤ 2 * C₀ := by
    rw [hm.eq_rescaled ht0 hz, rescaledResolventTransform_def,
      norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hexp_half (hm0 w hwD hw_im) (norm_nonneg _) (by positivity)
  have hsub_bd : ‖m t z - m 0 z‖ ≤ C₁ * t * Λ := by
    by_cases hzim : 1 ≤ z.im
    · rw [flow_sub_zero_eq_integral hm ht0 hz]
      have hζ1 : 1 ≤ ζ.im := by rw [im_add_real_mul]; nlinarith [hm.im_pos ht0 hz]
      have hbd (y : ℝ) : ‖scaledRes t ζ y - scaledRes 0 z y‖ ≤ (|y| + 2 * C₀) * t := by
        rw [inv_sub_inv_zero hζ_im hz y, show ζ - z = (σ : ℂ) * m t z by simp only [ζ]; ring,
          norm_mul, norm_mul]
        have hnum : ‖((1 - Real.exp (-t / 2) : ℝ) : ℂ) * (y : ℂ) + (σ : ℂ) * m t z‖ ≤
            (|y| + 2 * C₀) * t := by
          have := norm_flow_num_le ht0 y (m t z)
          have := mul_le_mul hσ_le hmt_bd (norm_nonneg _) ht0; nlinarith [abs_nonneg y]
        have := (norm_scaledRes_le t hζ_im y).trans (inv_le_one_of_one_le₀ hζ1)
        have := (norm_scaledRes_le 0 hz y).trans (inv_le_one_of_one_le₀ hzim)
        exact (show _ ≤ ((|y| + 2 * C₀) * t) * (1 * 1) by gcongr).trans_eq (by ring)
      have habs : Integrable (fun y : ℝ ↦ |y|) ρ := by
        simpa only [Real.norm_eq_abs, id_eq] using hint.norm
      have hInt : ∫ y : ℝ, (|y| + 2 * C₀) * t ∂ρ = (2 * C₀ + I₁) * t := by
        rw [integral_mul_const, integral_add habs (integrable_const _), integral_const,
          Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring
      exact ((norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        norm_nonneg _) ((habs.add (integrable_const _)).mul_const t) (ae_of_all _ hbd)).trans_eq
          hInt)).trans ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            ht0).trans (le_mul_of_one_le_right (by positivity) hΛ))
    · rw [hm.at_zero hz]
      have hz_norm : ‖z‖ ≤ |E₀| + S / 2 + 1 := (Complex.norm_le_abs_re_add_abs_im z).trans
        (by rw [abs_of_pos hz]; linarith [not_le.1 hzim])
      have hw_sub : ‖w - z‖ ≤ (|E₀| + S / 2 + 1 + 4 * C₀) * t := by
        have := norm_exp_mul_shift_sub_le ht0 ht1 z (m t z)
        have := mul_le_mul hexp_sub hz_norm (norm_nonneg _) ht0
        have : Real.exp (t / 2) * σ * ‖m t z‖ ≤ 2 * t * (2 * C₀) := by gcongr
        linarith
      let Dpos : Set ℂ := {u : ℂ | u.re ∈ Icc (E₀ - S) (E₀ + S) ∧ 0 < u.im}
      have hmvt : ‖resolventTransform ρ w - resolventTransform ρ z‖ ≤ (C₀ * Λ) * ‖w - z‖ :=
        (((convex_Icc (E₀ - S) (E₀ + S)).linear_preimage Complex.reCLM.toLinearMap).inter
          ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap) : Convex ℝ Dpos)
          |>.norm_image_sub_le_of_norm_deriv_le
            (fun u (hu : u ∈ Dpos) ↦ (analyticOnNhd_resolventTransform ρ u hu.2).differentiableAt)
            (fun u (hu : u ∈ Dpos) ↦ hm1 u ⟨hu.1, hu.2.le⟩ hu.2)
            ⟨⟨by linarith [hzD.1.1], by linarith [hzD.1.2]⟩, hz⟩ ⟨hwD.1, hw_im⟩
      rw [show m t z - resolventTransform ρ z = ((Real.exp (t / 2) - 1 : ℝ) : ℂ) *
          resolventTransform ρ w + (resolventTransform ρ w - resolventTransform ρ z) by
        rw [hm.eq_rescaled ht0 hz, rescaledResolventTransform_def, ofReal_sub, ofReal_one]; ring]
      have ht1' : ‖((Real.exp (t / 2) - 1 : ℝ) : ℂ) * resolventTransform ρ w‖ ≤ C₀ * t := by
        rw [norm_ofReal_mul_nonneg hpos_e]
        exact (mul_le_mul hexp_sub (hm0 w hwD hw_im) (norm_nonneg _) ht0).trans_eq (by ring)
      have hC1' : C₀ * (|E₀| + S / 2 + 2 + 4 * C₀) ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ C₀ * t + (C₀ * Λ) * ((|E₀| + S / 2 + 1 + 4 * C₀) * t) :=
            (norm_add_le _ _).trans (add_le_add ht1'
              (hmvt.trans (mul_le_mul_of_nonneg_left hw_sub (by positivity))))
        _ ≤ C₀ * (|E₀| + S / 2 + 2 + 4 * C₀) * t * Λ := by nlinarith [mul_nonneg hC₀.le ht0]
        _ ≤ C₁ * t * Λ := by gcongr
  have ⟨hd1_eq, hd2_eq⟩ := deriv_rescaledResolventTransform_eq (ρ := ρ) t hζ_im
  have hd1_res : ‖deriv (rescaledResolventTransform ρ t) ζ‖ ≤ 4 * C₀ * Λ := by
    rw [hd1_eq, norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hexp_t (hm1 w hwD hw_im) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hd2_res : ‖deriv (deriv (rescaledResolventTransform ρ t)) ζ‖ ≤ 8 * C₀ * Λ ^ 2 := by
    rw [hd2_eq, norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hexp_3 (hm2 w hwD hw_im) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hden_ge : 1 / 2 ≤ ‖1 - (σ : ℂ) * deriv (rescaledResolventTransform ρ t) ζ‖ := by
    have htΛ : t * Λ ≤ (8 * C₀)⁻¹ :=
      ((mul_le_mul_of_nonneg_right ht_le hΛpos.le).trans_eq (by field_simp [hΛpos.ne'])).trans
        ((mul_le_of_le_one_right hC'.le (inv_le_one_of_one_le₀ hΛ)).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hσd : ‖(σ : ℂ) * deriv (rescaledResolventTransform ρ t) ζ‖ ≤ 1 / 2 := by
      rw [norm_ofReal_mul_nonneg hσ0]
      calc σ * _ ≤ 4 * C₀ * (t * Λ) :=
            (mul_le_mul hσ_le hd1_res (norm_nonneg _) ht0).trans_eq (by ring)
        _ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left htΛ (by positivity)).trans_eq
            (by field_simp [hC₀.ne']; ring)
    have := norm_sub_norm_le (1 : ℂ) ((σ : ℂ) * deriv (rescaledResolventTransform ρ t) ζ)
    rw [norm_one] at this; linarith
  have h64 : 64 * C₀ ≤ C₁ := le_max_left _ _
  refine ⟨hmt_bd.trans (by linarith), hsub_bd, ?_, ?_⟩
  · rw [(hm.hasDerivAt_space ht0 hz).deriv, norm_div]
    calc _ ≤ 8 * C₀ * Λ :=
          (div_le_div₀ (by positivity) hd1_res (by norm_num) hden_ge).trans_eq (by ring)
      _ ≤ C₁ * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛpos.le
  · rw [deriv_deriv_flow_eq hm ht0 hz, norm_div, norm_pow]
    calc _ ≤ 64 * C₀ * Λ ^ 2 :=
          (div_le_div₀ (by positivity) hd2_res (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hden_ge 3)).trans_eq (by ring)
      _ ≤ C₁ * Λ ^ 2 := mul_le_mul_of_nonneg_right h64 (sq_nonneg _)

/-! ### Hölder smoothing and Cauchy derivative bounds -/

/-- Uniform bound on `m t z` for all `t ≥ 0` and `z ∈ ℂ⁺` whenever `resolventTransform ρ` is
uniformly bounded on `ℂ⁺`. -/
theorem semicircularFlow_hoelder_norm_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {M : ℝ}
    (hM : ∀ z : ℂ, 0 < z.im → ‖resolventTransform ρ z‖ ≤ M) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 < z.im) :
    ‖m t z‖ ≤ max (Real.exp (1 / 2) * M) (Real.sqrt (semicircularFlowScale 1)⁻¹) := by
  by_cases ht1 : t ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    rw [hm.eq_rescaled ht hz, rescaledResolventTransform_def,
      norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hM _ (by
      rw [im_real_mul, im_add_real_mul]
      exact mul_pos (Real.exp_pos _)
        (by nlinarith [semicircularFlowScale_nonneg ht, hm.im_pos ht hz])))
      (norm_nonneg _) (Real.exp_pos _).le
  · exact (hm.norm_le_inv_sqrt_scale (by linarith) hz).trans ((Real.sqrt_le_sqrt (inv_anti₀
      (semicircularFlowScale_pos zero_lt_one) (by
        rw [semicircularFlowScale_def, semicircularFlowScale_def]
        linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ -1)]))).trans (le_max_right _ _))

/-- **Uniform `α`-Hölder time stability**: for a compactly supported
probability measure whose resolvent transform is uniformly bounded and `α`-Hölder on `ℂ⁺`,
`‖m t z - m 0 z‖ ≤ C * (semicircularFlowScale t) ^ α` uniformly for `t ∈ [0, 1]` and `z ∈ ℂ⁺`. -/
theorem semicircularFlow_hoelder_sub_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {R α M K : ℝ}
    (hR : 0 < R) (hsupp : ∀ᵐ y ∂ρ, |y| ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hM : ∀ z : ℂ, 0 < z.im → ‖resolventTransform ρ z‖ ≤ M)
    (hH : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖resolventTransform ρ z - resolventTransform ρ w‖ ≤ K * ‖z - w‖ ^ α) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, 0 < z.im →
      ‖m t z - m 0 z‖ ≤ C * (semicircularFlowScale t) ^ α := by
  set R' : ℝ := 2 * R + 4 * M; have hR' : 0 < R' := by positivity
  set C₁ : ℝ := 4 * M + K * (4 * R' + 4 * M) ^ α; set C₂ : ℝ := (2 * R + 2 * M) * R⁻¹ ^ 2
  refine ⟨max 1 (max C₁ C₂), by positivity, fun t ⟨ht0, ht1⟩ z hz ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [Real.zero_rpow hα0.ne']
  set σ : ℝ := semicircularFlowScale t; have hσ_pos : 0 < σ := semicircularFlowScale_pos htpos
  have hσ_lt1 : σ < 1 := semicircularFlowScale_lt_one t
  have ⟨hpos_e, hexp_sub, hexp_half, hexp_t, _⟩ := exp_half_bounds ht0 ht1
  have ht_le_4σ : t ≤ 4 * σ := by
    have h1 : Real.exp t * σ = Real.exp t - 1 := by
      simp only [σ, semicircularFlowScale_def]
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp t]
  have hσ_le_rpow : σ ≤ σ ^ α := by
    conv_lhs => rw [← Real.rpow_one σ]
    exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_lt1.le hα1
  set ζ : ℂ := z + (σ : ℂ) * m t z
  have hζ_im : 0 < ζ.im := by rw [im_add_real_mul]; have := hm.im_pos ht0 hz; positivity
  set w : ℂ := (Real.exp (t / 2) : ℂ) * ζ
  have hw_im : 0 < w.im := by rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hζ_im
  have hmt_bd : ‖m t z‖ ≤ 2 * M := by
    rw [hm.eq_rescaled ht0 hz, rescaledResolventTransform_def,
      norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hexp_half (hM w hw_im) (norm_nonneg _) (by positivity)
  by_cases hzR : ‖z‖ ≤ R'
  · rw [hm.at_zero hz]
    have hw_sub : ‖w - z‖ ≤ (4 * R' + 4 * M) * σ := by
      have := norm_exp_mul_shift_sub_le ht0 ht1 z (m t z)
      have : (Real.exp (t / 2) - 1) * ‖z‖ ≤ 4 * R' * σ :=
        ((mul_le_mul hexp_sub hzR (norm_nonneg _) ht0).trans
          (mul_le_mul_of_nonneg_right ht_le_4σ hR'.le)).trans_eq (by ring)
      have : Real.exp (t / 2) * σ * ‖m t z‖ ≤ 2 * σ * (2 * M) := by gcongr
      linarith
    rw [show m t z - resolventTransform ρ z = ((Real.exp (t / 2) - 1 : ℝ) : ℂ) *
        resolventTransform ρ w + (resolventTransform ρ w - resolventTransform ρ z) by
      rw [hm.eq_rescaled ht0 hz, rescaledResolventTransform_def, ofReal_sub, ofReal_one]; ring]
    have ht1' : ‖((Real.exp (t / 2) - 1 : ℝ) : ℂ) * resolventTransform ρ w‖ ≤ 4 * M * σ ^ α := by
      rw [norm_ofReal_mul_nonneg hpos_e]
      exact (((mul_le_mul hexp_sub (hM w hw_im) (norm_nonneg _) ht0).trans
        (mul_le_mul_of_nonneg_right ht_le_4σ hM0)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hσ_le_rpow (by positivity))
    have ht2' : ‖resolventTransform ρ w - resolventTransform ρ z‖ ≤
        K * (4 * R' + 4 * M) ^ α * σ ^ α :=
      (hH w z hw_im hz).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hw_sub hα0.le) hK0).trans_eq
          (by rw [Real.mul_rpow (by positivity) hσ_pos.le, mul_assoc]))
    exact ((norm_add_le _ _).trans (by linarith)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · have hzR' : R' < ‖z‖ := not_le.1 hzR
    rw [flow_sub_zero_eq_integral hm ht0 hz]
    have hbd : ∀ᵐ y ∂ρ, ‖scaledRes t ζ y - scaledRes 0 z y‖ ≤ C₂ * σ := hsupp.mono fun y hy ↦ by
      have hna : R ≤ ‖((Real.exp (-t / 2) * y : ℝ) : ℂ) - ζ‖ := by
        have : ‖((Real.exp (-t / 2) * y : ℝ) : ℂ)‖ ≤ R := by
          rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hy (abs_nonneg _)
            zero_le_one).trans_eq (one_mul R)
        have hsub := norm_sub_norm_le z (-((σ : ℂ) * m t z))
        rw [sub_neg_eq_add, norm_neg, norm_ofReal_mul_nonneg hσ_pos.le] at hsub
        have : σ * ‖m t z‖ ≤ 2 * M :=
          (mul_le_mul hσ_lt1.le hmt_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have := norm_sub_norm_le ζ ((Real.exp (-t / 2) * y : ℝ) : ℂ)
        rw [norm_sub_rev] at this; linarith [show z + (σ : ℂ) * m t z = ζ from rfl]
      have hnb : R ≤ ‖((Real.exp (-0 / 2) * y : ℝ) : ℂ) - z‖ := by
        rw [neg_zero, zero_div, Real.exp_zero, one_mul]
        have := norm_sub_norm_le z (y : ℂ); rw [norm_sub_rev, norm_real, Real.norm_eq_abs] at this
        linarith
      rw [inv_sub_inv_zero hζ_im hz y, show ζ - z = (σ : ℂ) * m t z by simp only [ζ]; ring,
        norm_mul, norm_mul, norm_inv, norm_inv]
      have hnum : ‖((1 - Real.exp (-t / 2) : ℝ) : ℂ) * (y : ℂ) + (σ : ℂ) * m t z‖ ≤
          (2 * R + 2 * M) * σ := by
        have := norm_flow_num_le ht0 y (m t z)
        have := mul_le_mul_of_nonneg_left hmt_bd hσ_pos.le
        have := mul_le_mul (by linarith : t / 2 ≤ 2 * σ) hy (abs_nonneg _) (by positivity)
        linarith
      exact (mul_le_mul hnum (mul_le_mul (inv_anti₀ hR hna) (inv_anti₀ hR hnb)
        (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq
        (by simp only [C₂]; ring)
    exact (by simpa [Measure.real, measure_univ] using norm_integral_le_of_norm_le_const hbd :
      ‖∫ y, (scaledRes t ζ y - scaledRes 0 z y) ∂ρ‖ ≤ C₂ * σ).trans (mul_le_mul
        ((le_max_right _ _).trans (le_max_right _ _)) hσ_le_rpow hσ_pos.le (by positivity))

private lemma norm_deriv_rescaled_hoelder {ρ : Measure ℝ} [IsFiniteMeasure ρ] {α K : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (hH : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖resolventTransform ρ z - resolventTransform ρ w‖ ≤ K * ‖z - w‖ ^ α)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖deriv (rescaledResolventTransform ρ t) ζ‖ ≤ 8 * K * ζ.im ^ (α - 1) := by
  have ⟨_, _, hexp_half, _, _⟩ := exp_half_bounds ht0 ht1
  set r : ℝ := ζ.im / 2 with hr_def; have hr : 0 < r := half_pos hζ
  have him : ∀ u ∈ closedBall ζ r, 0 < u.im := fun u hu ↦ by linarith [im_ge_of_mem_closedBall hu]
  have hda (u : ℂ) (hu : u ∈ closedBall ζ r) :=
    (hasDerivAt_rescaledResolventTransform (ρ := ρ) t (him u hu)).differentiableAt.sub_const
      (rescaledResolventTransform ρ t ζ)
  have hbd : ∀ u ∈ sphere ζ r, ‖rescaledResolventTransform ρ t u -
      rescaledResolventTransform ρ t ζ‖ ≤ 4 * K * r ^ α := fun u hu ↦ by
    have hmu (v : ℂ) (hv : 0 < v.im) : 0 < ((Real.exp (t / 2) : ℂ) * v).im := by
      rw [im_real_mul]; exact mul_pos (Real.exp_pos _) hv
    rw [rescaledResolventTransform_def, rescaledResolventTransform_def, ← mul_sub,
      norm_ofReal_mul_nonneg (Real.exp_pos _).le]
    have h1 := hH _ _ (hmu u (him u (sphere_subset_closedBall hu))) (hmu ζ hζ)
    rw [← mul_sub, norm_ofReal_mul_nonneg (Real.exp_pos _).le, mem_sphere_iff_norm.1 hu,
      Real.mul_rpow (Real.exp_pos _).le hr.le] at h1
    have h2 : Real.exp (t / 2) ^ α ≤ 2 := (Real.rpow_le_rpow (Real.exp_pos _).le hexp_half hα0.le)
      |>.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (Real.rpow_one 2))
    exact (mul_le_mul hexp_half (h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (by positivity)) hK.le)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ⟨fun u hu ↦ (hda u (ball_subset_closedBall hu)).differentiableWithinAt,
      fun u hu ↦ (hda u (closure_ball_subset_closedBall hu)).continuousAt.continuousWithinAt⟩ hbd
  rw [deriv_sub_const, mul_div_assoc, ← Real.rpow_sub_one hr.ne'] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left (half_rpow_sub_one_le hζ hα0)
    (by positivity)).trans_eq (by ring))

/-- **Higher-order Cauchy derivative bounds under Hölder regularity**:
for `0 < α ≤ 1` and `α`-Hölder `resolventTransform ρ` on `ℂ⁺`, there exists `δ > 0` such that
for every order `n ≥ 1`, whenever `t ∈ (0, 1]` and
`(semicircularFlowScale t) ^ α ≤ δ * (m t z).im ^ (1 - α)`,
`‖iteratedDeriv n (m t) z‖ ≤ C_n * (semicircularFlowScale t * (m t z).im) ^ (α - n)`. -/
theorem semicircularFlow_hoelder_iteratedDeriv_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {α K : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (hH : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖resolventTransform ρ z - resolventTransform ρ w‖ ≤ K * ‖z - w‖ ^ α) :
    ∃ δ > 0, ∀ n ≥ 1, ∃ C > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, 0 < z.im →
      (semicircularFlowScale t) ^ α ≤ δ * (m t z).im ^ (1 - α) →
        ‖iteratedDeriv n (m t) z‖ ≤
          C * (semicircularFlowScale t * (m t z).im) ^ (α - (n : ℝ)) := by
  refine ⟨(32 * K)⁻¹, by positivity, fun n hn ↦
    ⟨(n.factorial : ℝ) * (8 * K) * 4 ^ n, by positivity, fun t ⟨ht0, ht1⟩ z hz hbulk ↦ ?_⟩⟩
  set σ : ℝ := semicircularFlowScale t; have hσ : 0 < σ := semicircularFlowScale_pos ht0
  have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  set w₀ : ℂ := m t z; have hw₀_im := hm.im_pos ht0.le hz
  set η : ℝ := σ * w₀.im; have hη : 0 < η := mul_pos hσ hw₀_im
  set ζ₀ : ℂ := z + (σ : ℂ) * w₀; have hζ₀_im : ζ₀.im = z.im + η := im_add_real_mul _ _ _
  set r : ℝ := η / 4 with hr_def; have hr : 0 < r := by positivity
  set R₀ : ℝ := η / (4 * σ); have hR₀ : 0 < R₀ := by positivity
  set L : ℝ := 16 * K * η ^ (α - 1); have hL : 0 < L := by positivity
  set mr := rescaledResolventTransform ρ t
  have hσL : σ * L ≤ 1 / 2 := by
    have hpow : σ * η ^ (α - 1) = σ ^ α * (w₀.im ^ (1 - α))⁻¹ := by
      rw [Real.mul_rpow hσ.le hw₀_im.le, ← mul_assoc, ← Real.rpow_one_add' hσ.le (by linarith),
        add_sub_cancel, ← Real.rpow_neg hw₀_im.le, neg_sub]
    calc σ * L = 16 * K * (σ ^ α * (w₀.im ^ (1 - α))⁻¹) := by simp only [L]; rw [← hpow]; ring
      _ ≤ 16 * K * ((32 * K)⁻¹ * w₀.im ^ (1 - α) * (w₀.im ^ (1 - α))⁻¹) := by gcongr
      _ = 1 / 2 := by
          have hwne : w₀.im ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hw₀_im _).ne'
          field_simp [hK.ne', hwne]; ring
  have hζ_im : ∀ ζ ∈ closedBall ζ₀ (η / 2), η / 2 ≤ ζ.im := fun ζ hζ ↦ by
    linarith [im_ge_of_mem_closedBall hζ]
  have hderiv_bd : ∀ ζ ∈ closedBall ζ₀ (η / 2), ‖deriv mr ζ‖ ≤ L := fun ζ hζ ↦
    ((norm_deriv_rescaled_hoelder hα0 hα1 hK hH ht0.le ht1 (by linarith [hζ_im ζ hζ])).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by positivity) (hζ_im ζ hζ)
        (by linarith : α - 1 ≤ 0)).trans (half_rpow_sub_one_le hη hα0)) (by positivity)))
      |>.trans_eq (by simp only [L]; ring)
  have hlip_res : ∀ ζ₁ ∈ closedBall ζ₀ (η / 2), ∀ ζ₂ ∈ closedBall ζ₀ (η / 2),
      ‖mr ζ₁ - mr ζ₂‖ ≤ L * ‖ζ₁ - ζ₂‖ := fun ζ₁ h₁ ζ₂ h₂ ↦
    (convex_closedBall ζ₀ (η / 2)).norm_image_sub_le_of_norm_deriv_le (fun ζ hζ ↦
      (hasDerivAt_rescaledResolventTransform t (by linarith [hζ_im ζ hζ])).differentiableAt)
      hderiv_bd h₂ h₁
  have hmem_ζ : ∀ u ∈ closedBall z r, ∀ w ∈ closedBall w₀ R₀,
      u + (σ : ℂ) * w ∈ closedBall ζ₀ (η / 2) := fun u hu w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hu hw ⊢
    rw [show u + (σ : ℂ) * w - ζ₀ = (u - z) + (σ : ℂ) * (w - w₀) by simp only [ζ₀]; ring]
    have hσR : σ * R₀ = r := by simp only [r, R₀]; field_simp [hσ.ne']
    exact (norm_add_le _ _).trans (by rw [norm_ofReal_mul_nonneg hσ.le]; nlinarith [hr_def])
  have hex : ∀ u ∈ closedBall z r, ∃ w ∈ closedBall w₀ R₀, mr (u + (σ : ℂ) * w) = w := fun u hu ↦ by
    let Φ : ℂ → ℂ := fun w ↦ mr (u + (σ : ℂ) * w)
    have hmaps : MapsTo Φ (closedBall w₀ R₀) (closedBall w₀ R₀) := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hlip_res _ (hmem_ζ u hu w hw) ζ₀ (mem_closedBall_self (by positivity))
      rw [show mr ζ₀ = w₀ from (hm.eq_rescaled ht0.le hz).symm] at h1
      have hdiff : ‖u + (σ : ℂ) * w - ζ₀‖ ≤ η / 2 := by
        simpa [mem_closedBall, dist_eq_norm] using hmem_ζ u hu w hw
      calc ‖Φ w - w₀‖ ≤ (σ * L) * (2 * R₀) :=
            (h1.trans (mul_le_mul_of_nonneg_left hdiff hL.le)).trans_eq
              (by simp only [R₀]; field_simp [hσ.ne']; ring)
        _ ≤ R₀ := (mul_le_mul_of_nonneg_right hσL (by positivity)).trans_eq (by ring)
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ _ _) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        change dist (Φ w₁.1) (Φ w₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁.1 w₂.1
        rw [dist_eq_norm, dist_eq_norm]; norm_num
        have h1 := hlip_res _ (hmem_ζ u hu w₁.1 w₁.2) _ (hmem_ζ u hu w₂.1 w₂.2)
        rw [show u + (σ : ℂ) * w₁.1 - (u + (σ : ℂ) * w₂.1) = (σ : ℂ) * (w₁.1 - w₂.1) by ring,
          norm_ofReal_mul_nonneg hσ.le, ← mul_assoc, mul_comm L σ] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hσL (norm_nonneg _))⟩
    obtain ⟨w, hw, hfix, _, _⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self hR₀.le) (edist_ne_top _ _)
    exact ⟨w, hw, hfix⟩
  choose g hg_mem hg_fix using hex
  let G : ℂ → ℂ := Function.extend Subtype.val (fun u : closedBall z r ↦ g u.1 u.2) (fun _ ↦ 0)
  have hG_eq (u : ℂ) (hu : u ∈ closedBall z r) : G u = g u hu :=
    Subtype.val_injective.extend_apply _ _ ⟨u, hu⟩
  have hG_mem (u : ℂ) (hu : u ∈ closedBall z r) : G u ∈ closedBall w₀ R₀ := hG_eq u hu ▸ hg_mem u hu
  have hG_fix (u : ℂ) (hu : u ∈ closedBall z r) : mr (u + (σ : ℂ) * G u) = G u :=
    hG_eq u hu ▸ hg_fix u hu
  have hG_lip : ∀ u ∈ closedBall z r, ∀ v ∈ closedBall z r, ‖G u - G v‖ ≤ (2 * L) * ‖u - v‖ :=
    fun u hu v hv ↦ by
      have h1 := hlip_res _ (hmem_ζ u hu _ (hG_mem u hu)) _ (hmem_ζ v hv _ (hG_mem v hv))
      rw [hG_fix u hu, hG_fix v hv, show u + (σ : ℂ) * G u - (v + (σ : ℂ) * G v) =
        (u - v) + (σ : ℂ) * (G u - G v) by ring] at h1
      have h2 := (norm_add_le (u - v) ((σ : ℂ) * (G u - G v))).trans_eq
        (by rw [norm_ofReal_mul_nonneg hσ.le])
      nlinarith [mul_le_mul_of_nonneg_left h2 hL.le,
        mul_le_mul_of_nonneg_right hσL (norm_nonneg (G u - G v))]
  have hG_contOn : ContinuousOn G (closedBall z r) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * L, by positivity⟩) fun u hu v hv ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hG_lip u hu v hv).continuousOn
  have hG_uniq (u : ℂ) (hu : u ∈ closedBall z r) (w : ℂ) (hw : w ∈ closedBall w₀ R₀)
      (hfw : mr (u + (σ : ℂ) * w) = w) : w = G u := by
    have h1 := hlip_res _ (hmem_ζ u hu w hw) _ (hmem_ζ u hu _ (hG_mem u hu))
    rw [hfw, hG_fix u hu, show u + (σ : ℂ) * w - (u + (σ : ℂ) * G u) = (σ : ℂ) * (w - G u) by ring,
      norm_ofReal_mul_nonneg hσ.le, ← mul_assoc, mul_comm L σ] at h1
    have := h1.trans (mul_le_mul_of_nonneg_right hσL (norm_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  have hGz : G z = w₀ := (hG_uniq z (mem_closedBall_self hr.le) w₀ (mem_closedBall_self hR₀.le)
    (hm.eq_rescaled ht0.le hz).symm).symm
  have hG_eq_m : G =ᶠ[𝓝 z] m t := by
    filter_upwards [closedBall_mem_nhds z hr,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      (hm.hasDerivAt_space ht0.le hz).continuousAt.eventually
        (closedBall_mem_nhds w₀ hR₀)] with u hu1 hu2 hu3
    exact (hG_uniq u hu1 (m t u) hu3 (hm.eq_rescaled ht0.le hu2).symm).symm
  have hG_diff : ∀ u₀ ∈ ball z r, DifferentiableAt ℂ G u₀ := fun u₀ hu₀ ↦ by
    set ζ₁ : ℂ := u₀ + (σ : ℂ) * G u₀
    have hζ₁ := hmem_ζ u₀ (ball_subset_closedBall hu₀) _ (hG_mem u₀ (ball_subset_closedBall hu₀))
    have hσA : ‖(σ : ℂ) * deriv mr ζ₁‖ ≤ 1 / 2 := by
      rw [norm_ofReal_mul_nonneg hσ.le]
      exact (mul_le_mul_of_nonneg_left (hderiv_bd ζ₁ hζ₁) hσ.le).trans hσL
    have hden : 1 - (σ : ℂ) * deriv mr ζ₁ ≠ 0 := fun h0 ↦ by
      rw [(sub_eq_zero.1 h0).symm, norm_one] at hσA; linarith
    have hbn : closedBall z r ∈ 𝓝 u₀ :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hu₀) ball_subset_closedBall
    have hF : HasDerivAt (fun ζ ↦ ζ - (σ : ℂ) * mr ζ) (1 - (σ : ℂ) * deriv mr ζ₁) ζ₁ :=
      (hasDerivAt_id' ζ₁).sub ((hasDerivAt_rescaledResolventTransform (ρ := ρ) t
        (by linarith [hζ_im ζ₁ hζ₁])).differentiableAt.hasDerivAt.const_mul (σ : ℂ))
    have hdZ : HasDerivAt (fun u ↦ u + (σ : ℂ) * G u) (1 - (σ : ℂ) * deriv mr ζ₁)⁻¹ u₀ :=
      hF.of_local_left_inverse (continuousAt_id.add (continuousAt_const.mul
        (hG_contOn.continuousAt hbn))) hden (Filter.eventually_of_mem hbn fun u hu ↦ by
          simp only [hG_fix u hu, add_sub_cancel_right])
    have hdG : DifferentiableAt ℂ (fun u ↦ (σ : ℂ)⁻¹ * (u + (σ : ℂ) * G u - u)) u₀ :=
      ((hdZ.sub (hasDerivAt_id' u₀)).const_mul (σ : ℂ)⁻¹).differentiableAt
    convert hdG using 1; ext u; rw [add_sub_cancel_left, inv_mul_cancel_left₀ hσC]
  have hbd_sph : ∀ u ∈ sphere z r, ‖G u - w₀‖ ≤ 8 * K * η ^ α := fun u hu ↦ by
    rw [← hGz]
    have h1 := hG_lip u (sphere_subset_closedBall hu) z (mem_closedBall_self hr.le)
    rw [mem_sphere_iff_norm.1 hu] at h1
    exact h1.trans_eq (by rw [show 2 * L * r = 8 * K * (η ^ (α - 1) * η) by simp only [L, r]; ring,
      ← Real.rpow_add_one hη.ne', sub_add_cancel])
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ⟨fun u hu ↦ (hG_diff u hu).differentiableWithinAt.sub_const w₀,
      (hG_contOn.mono closure_ball_subset_closedBall).sub continuousOn_const⟩ hbd_sph
  have hiter : iteratedDeriv n (fun u ↦ G u - w₀) z = iteratedDeriv n (m t) z := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← hG_eq_m.iteratedDeriv_eq (k + 1), iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1; ext u; exact deriv_sub_const w₀
  rw [hiter] at hc
  calc ‖iteratedDeriv n (m t) z‖ ≤ (n.factorial : ℝ) * (8 * K) * 4 ^ n * (η ^ α / η ^ n) :=
        hc.trans_eq (by simp only [r, div_pow]; field_simp)
    _ = _ := by rw [Real.rpow_sub hη, Real.rpow_natCast]

/-- First-order specialization of `semicircularFlow_hoelder_iteratedDeriv_le`:
`‖deriv (m t) z‖ ≤ C * (semicircularFlowScale t * (m t z).im) ^ (α - 1)`. -/
theorem semicircularFlow_hoelder_deriv_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {m : ℝ → ℂ → ℂ} (hm : IsSemicircularFlowTransform ρ m) {α K : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
    (hH : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖resolventTransform ρ z - resolventTransform ρ w‖ ≤ K * ‖z - w‖ ^ α) :
    ∃ δ > 0, ∃ C > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, 0 < z.im →
      (semicircularFlowScale t) ^ α ≤ δ * (m t z).im ^ (1 - α) →
        ‖deriv (m t) z‖ ≤ C * (semicircularFlowScale t * (m t z).im) ^ (α - 1) := by
  obtain ⟨δ, hδ, h⟩ := semicircularFlow_hoelder_iteratedDeriv_le hm hα0 hα1 hK hH
  obtain ⟨C, hC, h1⟩ := h 1 le_rfl
  exact ⟨δ, hδ, C, hC, fun t ht z hz hb ↦ by simpa [iteratedDeriv_one] using h1 t ht z hz hb⟩

end ProbabilityTheory

end
end
