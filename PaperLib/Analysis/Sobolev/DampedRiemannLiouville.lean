module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Damped Riemann–Liouville Kernel, Fourier Multiplier, and Causal Convolution

Develops the damped left-sided Riemann–Liouville convolution kernel
$k_\alpha(t) = \mathbf{1}_{(0, \infty)}(t)\, t^{\alpha - 1} e^{-t} / \Gamma(\alpha)$ ($\alpha > 0$)
on $\mathbb{R}$, its $L^1$ normalization, its explicit Fourier transform
$\widehat{k_\alpha}(\xi) = (1 + 2\pi i \xi)^{-\alpha}$, almost-everywhere Riemann–Liouville
integrability and $L^1(0, T)$ mapping on finite intervals $(0, T)$, and its $L^p$ convolution
properties on normed spaces over $\mathbb{C}$ (Young contraction, support preservation on
$(-\infty, 0)$, and identification of $k_\alpha * H$ with $e^{-t} I_{0^+}^\alpha(e^\cdot H)(t)$ on
$(0, T)$ for causal $H$).

## Main definitions

- `PaperLib.MeasureTheory.dampedRLKernel`, `PaperLib.MeasureTheory.dampedRLKernel_def`,
  `PaperLib.MeasureTheory.dampedRLKernel_apply`, `PaperLib.MeasureTheory.dampedRLKernel_of_nonpos`,
  `PaperLib.MeasureTheory.dampedRLKernel_pos`, `PaperLib.MeasureTheory.norm_dampedRLKernel_of_pos`:
  damped Riemann–Liouville kernel and pointwise evaluation formulas.

## Main results

- `PaperLib.MeasureTheory.integrable_dampedRLKernel`,
  `PaperLib.MeasureTheory.integral_norm_dampedRLKernel`: $L^1(\mathbb{R})$ integrability and
  unit $L^1$ norm for $\alpha > 0$.
- `PaperLib.MeasureTheory.fourier_dampedRLKernel`:
  $\mathcal{F}(k_\alpha)(\xi) = (1 + 2\pi i \xi)^{-\alpha}$ via parametric differentiation under
  the integral sign and analytic continuation from $(0, \infty)$ to $\{\mathrm{Re}\,z > 0\}$.
- `PaperLib.MeasureTheory.ae_riemannLiouvilleIntegrable_Ioo`,
  `PaperLib.MeasureTheory.integrableOn_riemannLiouvilleIntegral_of_integrableOn`:
  almost-everywhere Riemann–Liouville integrability and $L^1((0, T); X)$ boundedness for
  $f \in L^1((0, T); X)$.
- `PaperLib.MeasureTheory.eLpNorm_dampedRLKernel_convolution_le`,
  `PaperLib.MeasureTheory.dampedRLKernel_convolution_eq_zero_of_neg`,
  `PaperLib.MeasureTheory.dampedRLKernel_convolution_eq_exp_neg_riemannLiouvilleIntegral`:
  $L^p$ Young contraction, negative half-line vanishing, and causal damped Riemann–Liouville
  representation on $(0, T)$.

## References

- R. Zacher, *Maximal regularity of type $L_p$ for abstract parabolic Volterra equations*,
  J. Evol. Equ. 5 (2005), no. 1, 79–103, Section 2.
- J. Prüss, *Evolutionary Integral Equations and Applications*, Monographs in Mathematics,
  vol. 87, Birkhäuser, Basel, 1993, Chapter I.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### Damped Riemann–Liouville Kernel and Basic Estimates -/

/-- Damped left-sided Riemann–Liouville convolution kernel
$k_\alpha(t) = \mathbf{1}_{(0, \infty)}(t)\, t^{\alpha - 1} e^{-t} / \Gamma(\alpha)$. -/
@[expose] def dampedRLKernel (α t : ℝ) : ℂ :=
  if 0 < t then ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ) else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.dampedRLKernel`. -/
theorem dampedRLKernel_def (α : ℝ) :
    dampedRLKernel α = fun t : ℝ ↦
      if 0 < t then ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ) else 0 := rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.dampedRLKernel`. -/
theorem dampedRLKernel_apply (α t : ℝ) :
    dampedRLKernel α t =
      if 0 < t then ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ) else 0 := rfl

/-- `dampedRLKernel α t` vanishes for `t ≤ 0`. -/
theorem dampedRLKernel_of_nonpos {α t : ℝ} (ht : t ≤ 0) : dampedRLKernel α t = 0 := by
  simp [dampedRLKernel_apply, not_lt.mpr ht]

/-- Explicit value of `dampedRLKernel α t` for `0 < t`. -/
theorem dampedRLKernel_pos {α t : ℝ} (ht : 0 < t) :
    dampedRLKernel α t = ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ) := by
  simp [dampedRLKernel_apply, ht]

/-- Pointwise norm of `dampedRLKernel α t` for `0 < α` and `0 < t`. -/
theorem norm_dampedRLKernel_of_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ‖dampedRLKernel α t‖ = t ^ (α - 1) * Real.exp (-t) / Real.Gamma α := by
  rw [dampedRLKernel_pos ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  have : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-r * t)) (Ioi 0) volume := by
  have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hβ
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * (r * t) ^ (β - 1))
      (Ioi 0) volume := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) 0 hr,
      mul_zero]
    exact h0
  have h2 : IntegrableOn (fun t : ℝ ↦ r ^ (1 - β) * (Real.exp (-(r * t)) * (r * t) ^ (β - 1)))
      (Ioi 0) volume := h1.const_mul (r ^ (1 - β))
  refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have htr : 0 < t := mem_Ioi.mp ht
  dsimp only
  rw [Real.mul_rpow hr.le htr.le, ← mul_assoc (r ^ (1 - β)), ← mul_assoc,
    mul_comm (r ^ (1 - β)) _, mul_assoc (Real.exp (-(r * t))) (r ^ (1 - β)) _,
    ← Real.rpow_add hr, show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero, mul_one,
    neg_mul, mul_comm]

/-- For `0 < α`, `dampedRLKernel α` is Lebesgue integrable on `ℝ`. -/
theorem integrable_dampedRLKernel {α : ℝ} (hα : 0 < α) :
    Integrable (dampedRLKernel α) volume := by
  have hreal0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (α - 1) / Real.Gamma α)
      (Ioi 0) volume := (Real.GammaIntegral_convergent hα).div_const (Real.Gamma α)
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t) / Real.Gamma α)
      (Ioi 0) volume := hreal0.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hint : IntegrableOn
      (fun t : ℝ ↦ ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ)) (Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp hreal
  rw [← integrable_indicator_iff measurableSet_Ioi] at hint
  refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), dampedRLKernel_pos ht]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 by simpa using ht),
      dampedRLKernel_of_nonpos (not_lt.mp ht)]

/-- For `0 < α`, `∫ t, ‖dampedRLKernel α t‖ = 1`. -/
theorem integral_norm_dampedRLKernel {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, ‖dampedRLKernel α t‖ = 1 := by
  have heq : (fun t : ℝ ↦ ‖dampedRLKernel α t‖) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-t) * t ^ (α - 1) / Real.Gamma α) := by
    ext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht), norm_dampedRLKernel_of_pos hα ht,
        mul_comm (t ^ (α - 1)) _]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 by simpa using ht),
        dampedRLKernel_of_nonpos (not_lt.mp ht), norm_zero]
  rw [heq, integral_indicator measurableSet_Ioi, integral_div, ← Real.Gamma_eq_integral hα,
    div_self (Real.Gamma_pos_of_pos hα).ne']

/-! ### Fourier Transform of the Damped Kernel -/

private lemma differentiableOn_laplace_dampedRLKernel {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), ((t ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let r₀ : ℝ := z₀.re / 2
  have hr₀ : 0 < r₀ := half_pos hz₀_pos
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℂ → ℝ → ℂ := fun z t ↦ ((t ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    ((t ^ (α - 1) : ℝ) : ℂ) * (-(t : ℂ) * Complex.exp (-z * (t : ℂ)))
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by
    refine ((Complex.continuous_ofReal.measurable.comp
      (measurable_id.pow_const _)).mul ?_).aestronglyMeasurable
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hF_int : Integrable (F z₀) μ := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_Ioi hα hz₀_pos
    refine hdom.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    refine ((Complex.continuous_ofReal.measurable.comp
      (measurable_id.pow_const _)).mul ?_).aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.neg).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r₀, ‖F' z t‖ ≤ t ^ α * Real.exp (-r₀ * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hre : r₀ < z.re := by
      have hdist : |(z - z₀).re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      have hmem : ‖z - z₀‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      rw [Complex.sub_re] at hdist
      have hlt : |z.re - z₀.re| < r₀ := hdist.trans_lt hmem
      dsimp only [r₀] at *
      linarith [(abs_lt.mp hlt).1]
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      abs_of_pos ht0, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul, ← mul_assoc,
      show t ^ (α - 1) * t = t ^ α by
        calc t ^ (α - 1) * t = t ^ (α - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((α - 1) + 1) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ α := by ring_nf]
    gcongr
  have h_bound_int : Integrable (fun t : ℝ ↦ t ^ α * Real.exp (-r₀ * t)) μ :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α + 1) hr₀).congr_fun
      (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r₀, HasDerivAt (F · t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t z _ ↦ ?_
    have hd : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
    have hd_exp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) z := hd.cexp
    simpa only [F, F', mul_comm (Complex.exp _) _] using
      hd_exp.const_mul ((t ^ (α - 1) : ℝ) : ℂ)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr₀) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas h_bound h_bound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Fourier transform of the damped Riemann–Liouville kernel: for `0 < α` and `ξ : ℝ`,
$\mathcal{F}(k_\alpha)(\xi) = (1 + 2\pi i \xi)^{-\alpha}$. -/
theorem fourier_dampedRLKernel {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    𝓕 (dampedRLKernel α) ξ = (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(α : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F₁ : ℂ → ℂ := fun z ↦
    ∫ t in Ioi (0 : ℝ), ((t ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  let F₂ : ℂ → ℂ := fun z ↦ z ^ (-(α : ℂ)) * (Real.Gamma α : ℂ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hF₁_diff : DifferentiableOn ℂ F₁ U := differentiableOn_laplace_dampedRLKernel hα
  have hF₂_diff : DifferentiableOn ℂ F₂ U := fun z hz ↦ by
    have hslit : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (show 0 < z.re from hz))
    exact (((differentiableAt_id.cpow_const hslit).mul_const
      (Real.Gamma α : ℂ))).differentiableWithinAt
  have hF₁_an : AnalyticOnNhd ℂ F₁ U := DifferentiableOn.analyticOnNhd hF₁_diff hU_open
  have hF₂_an : AnalyticOnNhd ℂ F₂ U := DifferentiableOn.analyticOnNhd hF₂_diff hU_open
  have h_real : ∀ r : ℝ, 0 < r → F₁ (r : ℂ) = F₂ (r : ℂ) := fun r hr ↦ by
    have hcongr : F₁ (r : ℂ) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [Complex.ofReal_cpow ht0 (α - 1), Complex.ofReal_sub, Complex.ofReal_one, neg_mul]
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simpa using hα) hr,
      Complex.Gamma_ofReal, one_div, Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F₁ z = F₂ z := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re, r] at this
      linarith
    have hr_ball : (r : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      simp only [r, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    exact ⟨(r : ℂ), hsub ⟨hr_ball, hr_ne⟩, h_real r hr_pos⟩
  have heqOn : EqOn F₁ F₂ U :=
    hF₁_an.eqOn_of_preconnected_of_frequently_eq hF₂_an hU_pre
      (by simp [U] : (1 : ℂ) ∈ U) hfreq
  let z : ℂ := 1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  have hzU : z ∈ U := by
    simp [U, z, Complex.add_re, Complex.mul_re]
  have hFz := heqOn hzU
  have hfour : 𝓕 (dampedRLKernel α) ξ = ((Real.Gamma α : ℂ)⁻¹) * F₁ z := by
    rw [Real.fourier_eq']
    have hcompl : ∀ t : ℝ, t ∉ Ioi (0 : ℝ) →
        Complex.exp ((↑(-2 * Real.pi * ⟪t, ξ⟫) * Complex.I)) • dampedRLKernel α t = 0 :=
      fun t ht ↦ by
        rw [dampedRLKernel_of_nonpos (not_lt.mp (by simpa using ht)), smul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [dampedRLKernel_pos ht0, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm ξ t]
    have hexp : Complex.exp ((↑(-2 * Real.pi * (t * ξ)) * Complex.I)) *
        ((Real.exp (-t) : ℝ) : ℂ) = Complex.exp (-z * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast [z]
      ring
    calc Complex.exp ((↑(-2 * Real.pi * (t * ξ)) * Complex.I)) *
          ((t ^ (α - 1) * Real.exp (-t) / Real.Gamma α : ℝ) : ℂ)
        = (Real.Gamma α : ℂ)⁻¹ * (((t ^ (α - 1) : ℝ) : ℂ) *
            (Complex.exp ((↑(-2 * Real.pi * (t * ξ)) * Complex.I)) *
              ((Real.exp (-t) : ℝ) : ℂ))) := by
          push_cast; ring
      _ = (Real.Gamma α : ℂ)⁻¹ * (((t ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) := by
          rw [hexp]
  have hG_ne : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'
  rw [hfour, hFz]
  dsimp only [F₂, z]
  field_simp [hG_ne]

/-! ### Finite-Interval Riemann–Liouville Integrability and Convolution -/

private lemma integrable_rlKernel_prod_norm {X : Type*} [NormedAddCommGroup X]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {f : ℝ → X}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    Integrable
      (fun p : ℝ × ℝ ↦
        if p.1 < p.2 then ((p.2 - p.1) ^ (α - 1) / Real.Gamma α) * ‖f p.1‖ else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < p.2 then ((p.2 - p.1) ^ (α - 1) / Real.Gamma α) * ‖f p.1‖ else 0
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hIoo_ker : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (α - 1) / Real.Gamma α) * ‖f p.1‖) (μ.prod μ) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (α - 1) / Real.Gamma α) :=
        ((measurable_snd.sub measurable_fst).pow_const _).div_const _
      exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.norm.comp_fst
    have hK_eq : K = {p : ℝ × ℝ | p.1 < p.2}.indicator
        (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (α - 1) / Real.Gamma α) * ‖f p.1‖) := by
      ext p
      simp [K, indicator]
    rw [hK_eq]
    exact hbase.indicator hS
  rw [integrable_prod_iff hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 (T - τ)) volume :=
      hIoo_ker.mono_set (Ioo_subset_Ioo_right (sub_le_self T hτ.1.le))
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - τ) ^ (α - 1)) volume τ T := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hτ.2.le)).mpr h0
      simpa [sub_self] using hi.comp_sub_right τ
    have hint_pow : IntegrableOn (fun t : ℝ ↦ (t - τ) ^ (α - 1)) (Ioo τ T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.2.le).mp h1
    have hint_ind : Integrable
        ((Ioo τ T).indicator fun t : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖) μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact (hint_pow.div_const (Real.Gamma α)).mul_const ‖f τ‖
    refine hint_ind.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [K]
    split_ifs with hlt
    · rw [indicator_of_mem (show t ∈ Ioo τ T from ⟨hlt, ht.2⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioo τ T from fun h ↦ hlt h.1)]
  · have hdom : Integrable (fun τ : ℝ ↦ (T ^ α / Real.Gamma (α + 1)) * ‖f τ‖) μ :=
      hf.norm.const_mul _
    refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    have hnn : 0 ≤ ∫ t, ‖K (τ, t)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hcongr : ∫ t, ‖K (τ, t)‖ ∂μ =
        ∫ t in Ioo τ T, ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ := by
      calc ∫ t, ‖K (τ, t)‖ ∂μ
          = ∫ t, (Ioo τ T).indicator
              (fun t : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖) t ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            dsimp only [K]
            split_ifs with hlt
            · have hpos : 0 ≤ ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ :=
                mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hlt).le _) hG.le)
                  (norm_nonneg _)
              rw [indicator_of_mem (show t ∈ Ioo τ T from ⟨hlt, ht.2⟩),
                Real.norm_eq_abs, abs_of_nonneg hpos]
            · rw [norm_zero, indicator_of_notMem (show t ∉ Ioo τ T from fun h ↦ hlt h.1)]
        _ = ∫ t in Ioo τ T, ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have heval : ∫ t in Ioo τ T, (t - τ) ^ (α - 1) = (T - τ) ^ α / α := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (α - 1)) τ, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
    have hcalc : ∫ t in Ioo τ T, ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ =
        ((T - τ) ^ α / Real.Gamma (α + 1)) * ‖f τ‖ := by
      rw [integral_mul_const, integral_div, heval, Real.Gamma_add_one hα.ne']
      ring
    rw [hcongr, hcalc]
    have : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hpow : (T - τ) ^ α ≤ T ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hτ.2.le) (by linarith [hτ.1]) hα.le
    have : 0 ≤ ‖f τ‖ := norm_nonneg _
    gcongr

/-- For `0 < α`, `0 < T`, and `f` integrable on `(0, T)`, `f` is Riemann–Liouville integrable at
`0` of order `α` for almost every `t ∈ (0, T)`. -/
theorem ae_riemannLiouvilleIntegrable_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {f : ℝ → X}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), RiemannLiouvilleIntegrable α 0 f t := by
  have hK := (integrable_rlKernel_prod_norm hα hT hf).swap.prod_right_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hK] with t ht hint
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hint_on : IntegrableOn
      (fun τ : ℝ ↦ if τ < t then ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ else 0)
      (Ioo 0 T) volume := hint
  have hint_sub : IntegrableOn
      (fun τ : ℝ ↦ if τ < t then ((t - τ) ^ (α - 1) / Real.Gamma α) * ‖f τ‖ else 0)
      (Ioo 0 t) volume := hint_on.mono_set hsub
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • f τ) (volume.restrict (Ioo 0 t)) := by
    have hm : Measurable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) / Real.Gamma α) :=
      ((measurable_const.sub measurable_id).pow_const _).div_const _
    exact hm.aestronglyMeasurable.smul (hf.mono_set hsub).aestronglyMeasurable
  rw [riemannLiouvilleIntegrable_iff, IntegrableOn, ← integrable_norm_iff hmeas]
  refine hint_sub.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  have hτt : τ < t := (mem_Ioo.mp hτ).2
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hnn : 0 ≤ (t - τ) ^ (α - 1) / Real.Gamma α :=
    div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτt).le _) hG.le
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hτt h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- For `0 < α`, `0 < T`, and `f` integrable on `(0, T)` with values in a real normed space `X`,
`riemannLiouvilleIntegral α 0 f` is integrable on `(0, T)`. -/
theorem integrableOn_riemannLiouvilleIntegral_of_integrableOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {α T : ℝ} (hα : 0 < α)
    (hT : 0 < T) {f : ℝ → X} (hf : IntegrableOn f (Ioo 0 T) volume) :
    IntegrableOn (riemannLiouvilleIntegral α 0 f) (Ioo 0 T) volume := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let F : ℝ × ℝ → X := fun p ↦
    if p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2 else 0
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2) (μ.prod μ) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1) / Real.Gamma α) :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact hm.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_snd
    have hF_eq : F = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f p.2) := by
      ext p
      simp [F, indicator]
    rw [hF_eq]
    exact hbase.indicator hS
  have hK := (integrable_rlKernel_prod_norm hα hT hf).swap
  have hF_int : Integrable F (μ.prod μ) := by
    refine hK.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F, Function.comp_apply, Prod.swap]
    split_ifs with hlt
    · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hnn : 0 ≤ (p.1 - p.2) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr hlt).le _) hG.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    · rw [norm_zero]
  refine hF_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have heq : ∫ τ, F (t, τ) ∂μ =
      ∫ τ, (Ioo 0 t).indicator (fun τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • f τ) τ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [F]
    split_ifs with hlt
    · rw [indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hlt⟩)]
    · rw [indicator_of_notMem (show τ ∉ Ioo 0 t from fun h ↦ hlt h.2)]
  rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    riemannLiouvilleIntegral_def]

/-! ### $L^p$ Convolution Estimates and Causal Representation -/

section ComplexNormedConvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Young's $L^p$ contraction inequality for convolution with `dampedRLKernel α` (`0 < α`). -/
theorem eLpNorm_dampedRLKernel_convolution_le {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (H : Lp X p (volume : Measure ℝ)) :
    eLpNorm (dampedRLKernel α ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (H : ℝ → X)) p volume ≤
      eLpNorm (H : ℝ → X) p volume := by
  have hk_int := integrable_dampedRLKernel hα
  have hy := eLpNorm_convolution_le (L := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X))
    hk_int.aestronglyMeasurable (Lp.aestronglyMeasurable H) hp
  have hlsmul : ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℂ) (R := ℂ) (E := X)
  have hk_norm : eLpNorm (dampedRLKernel α) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hk_int, integral_norm_dampedRLKernel hα,
      ENNReal.ofReal_one]
  refine hy.trans ?_
  calc ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ *
        eLpNorm (dampedRLKernel α) 1 volume * eLpNorm (H : ℝ → X) p volume
      ≤ 1 * 1 * eLpNorm (H : ℝ → X) p volume := by
        rw [hk_norm]
        gcongr
    _ = eLpNorm (H : ℝ → X) p volume := by simp

/-- If `H ∈ L^p(ℝ; X)` vanishes almost everywhere on `(-∞, 0)`, then
`(dampedRLKernel α ⋆ H) t = 0` for every `t < 0`. -/
theorem dampedRLKernel_convolution_eq_zero_of_neg {α : ℝ} {p : ℝ≥0∞}
    {H : Lp X p (volume : Measure ℝ)} (hH : ∀ᵐ t ∂volume.restrict (Iio 0), H t = 0)
    {t : ℝ} (ht : t < 0) :
    (dampedRLKernel α ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (H : ℝ → X)) t = 0 := by
  rw [_root_.MeasureTheory.convolution_lsmul]
  have hH' : ∀ᵐ u ∂volume, u < 0 → (H : ℝ → X) u = 0 := by
    rw [ae_restrict_iff' measurableSet_Iio] at hH
    exact hH
  have hmp : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hsub : ∀ᵐ s ∂volume, t - s < 0 → (H : ℝ → X) (t - s) = 0 :=
    hmp.quasiMeasurePreserving.ae hH'
  have hae : (fun s : ℝ ↦ dampedRLKernel α s • (H : ℝ → X) (t - s)) =ᵐ[volume]
      fun _ ↦ (0 : X) := by
    filter_upwards [hsub] with s hs
    by_cases hs0 : s ≤ 0
    · rw [dampedRLKernel_of_nonpos hs0, zero_smul]
    · have hts : t - s < 0 := by linarith
      rw [hs hts, smul_zero]
  rw [integral_congr_ae hae, integral_zero]

/-- On `(0, T)`, the convolution of `dampedRLKernel α` with a causal `H ∈ L^p(ℝ; X)` agrees
almost everywhere with
`t ↦ Real.exp (-t) • riemannLiouvilleIntegral α 0 (fun τ ↦ Real.exp τ • H τ) t`. -/
theorem dampedRLKernel_convolution_eq_exp_neg_riemannLiouvilleIntegral {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {H : Lp X p (volume : Measure ℝ)}
    (hH : ∀ᵐ t ∂volume.restrict (Iio 0), H t = 0) :
    (dampedRLKernel α ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (H : ℝ → X))
      =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Real.exp (-t) •
        riemannLiouvilleIntegral α 0 (fun τ ↦ Real.exp τ • (H : ℝ → X) τ) t := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hH_int : IntegrableOn (H : ℝ → X) (Ioo 0 T) volume :=
    ((Lp.memLp H).restrict (Ioo 0 T)).integrable Fact.out
  have hexp_int : IntegrableOn (fun τ : ℝ ↦ Real.exp τ • (H : ℝ → X) τ) (Ioo 0 T) volume := by
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ Real.exp τ • (H : ℝ → X) τ)
        (volume.restrict (Ioo 0 T)) :=
      Real.continuous_exp.measurable.aestronglyMeasurable.smul hH_int.aestronglyMeasurable
    refine (hH_int.norm.const_mul (Real.exp T)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos τ)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hτ.2.le) (norm_nonneg _)
  have hrl := ae_riemannLiouvilleIntegrable_Ioo hα hT hexp_int
  have hH' : ∀ᵐ u ∂volume, u < 0 → (H : ℝ → X) u = 0 := by
    rw [ae_restrict_iff' measurableSet_Iio] at hH
    exact hH
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hrl] with t _ht hrl_t
  rw [_root_.MeasureTheory.convolution_lsmul]
  have hmp : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hsub : ∀ᵐ s ∂volume, t - s < 0 → (H : ℝ → X) (t - s) = 0 :=
    hmp.quasiMeasurePreserving.ae hH'
  have hne : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]
    simp
  let g : ℝ → X := fun s ↦
    (s ^ (α - 1) * Real.exp (-s) / Real.Gamma α) • (H : ℝ → X) (t - s)
  have hae : (fun s : ℝ ↦ dampedRLKernel α s • (H : ℝ → X) (t - s)) =ᵐ[volume]
      (Ioo 0 t).indicator g := by
    filter_upwards [hsub, hne] with s hs hst
    by_cases hs0 : 0 < s
    · by_cases hlt : s < t
      · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs0, hlt⟩), dampedRLKernel_pos hs0,
          Complex.coe_smul]
      · have hgt : t < s := lt_of_le_of_ne (not_lt.mp hlt) hst.symm
        have hneg : t - s < 0 := sub_neg.mpr hgt
        rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun h ↦ hlt h.2), hs hneg, smul_zero]
    · rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun h ↦ hs0 h.1),
        dampedRLKernel_of_nonpos (not_lt.mp hs0), zero_smul]
  have hcomp : ∫ s : ℝ, (Ioo 0 t).indicator g s =
      ∫ τ : ℝ, (Ioo 0 t).indicator (fun τ ↦ g (t - τ)) τ := by
    have hme : MeasurableEmbedding (fun τ : ℝ ↦ t - τ) :=
      (Homeomorph.subLeft t).measurableEmbedding
    rw [← hmp.integral_comp hme ((Ioo 0 t).indicator g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hmem_iff : t - τ ∈ Ioo 0 t ↔ τ ∈ Ioo 0 t := by
      simp only [mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    dsimp only
    by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem (hmem_iff.mpr hτ), indicator_of_mem hτ]
    · rw [indicator_of_notMem (fun h ↦ hτ (hmem_iff.mp h)), indicator_of_notMem hτ]
  rw [integral_congr_ae hae, hcomp, integral_indicator measurableSet_Ioo,
    riemannLiouvilleIntegral_def, ← hrl_t.integral_smul (Real.exp (-t))]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  dsimp only [g]
  rw [sub_sub_cancel, smul_smul, smul_smul]
  congr 1
  rw [show Real.exp (-(t - τ)) = Real.exp (-t) * Real.exp τ by
    rw [← Real.exp_add]; congr 1; ring]
  ring

end ComplexNormedConvolution

end PaperLib.MeasureTheory
