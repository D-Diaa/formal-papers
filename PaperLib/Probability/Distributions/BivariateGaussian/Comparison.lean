module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Plackett's Identity and Li–Shao Normal Comparison Inequalities

This module develops Plackett's differential identity for the standard bivariate normal cumulative
distribution function `ProbabilityTheory.bivariateStdGaussianCDF` with respect to the correlation
parameter `ρ`, and derives the two-sided tail covariance bounds (Li–Shao normal comparison):

1. **Plackett's identity**: for `|ρ| < 1`, differentiating `r ↦ Φ₂(x, y; r)` at `ρ` gives the
   bivariate density `φ₂(x, y; ρ)`, yielding the integral representation
   `Φ₂(x, y; ρ) - Φ(x) * Φ(y) = ∫ r in 0..ρ, φ₂(x, y; r)`.
2. **Two-sided tail covariance inequality for standard bivariate Gaussians**: for `|ρ| ≤ 1` and
   `t ∈ ℝ`, the indicator covariance `cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ]` is
   nonnegative, and for `t ≥ 0` satisfies
   `cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ] ≤ |ρ| * exp (-t ^ 2 / 2)`.
3. **Multivariate Gaussian two-sided tail covariance inequality**: extension to any pair of unit-
   variance coordinates of a centered multivariate normal vector `W ~ N(0, S)`.

## Main declarations

* `ProbabilityTheory.hasDerivAt_bivariateStdGaussianCDF_rho`: Plackett's derivative identity
  `∂_ρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)` for `|ρ| < 1`.
* `ProbabilityTheory.bivariateStdGaussianCDF_sub_mul_cdf_eq_integral`: integral form of
  Plackett's identity `Φ₂(x, y; ρ) - Φ(x) * Φ(y) = ∫ r in 0..ρ, φ₂(x, y; r)`.
* `ProbabilityTheory.cov_abs_gt_bivariateStdNormal_nonneg`: nonnegativity of
  `cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ]` for all `|ρ| ≤ 1` and `t : ℝ`.
* `ProbabilityTheory.cov_abs_gt_bivariateStdNormal_le`: Li–Shao bound
  `cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ] ≤ |ρ| * exp (-t ^ 2 / 2)` for `t ≥ 0`.
* `ProbabilityTheory.cov_abs_gt_multivariateGaussian_le`: multivariate Gaussian two-sided tail
  covariance bound `cov[1{t < |W i|}, 1{t < |W j|}; P] ≤ |S i j| * exp (-t ^ 2 / 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Plackett's Identity -/

section Plackett

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg ρ]

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_zero_one]
  have hpi : (1 : ℝ) ≤ √(2 * π) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hinv : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) ≤ 1 * 1 :=
      mul_le_mul hinv hexp (by positivity) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_abs_mul_gaussianPDFReal :
    Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 1 u) := by
  have h := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
    (integrable_abs_gaussianReal 0 1)
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma hasDerivAt_condCDF_rho (y u : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt
      (fun s : ℝ ↦
        gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - s * u) / √(1 - s ^ 2)))
      ((r * y - u) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r) r := by
  have hs2 : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one hr
  have hs2_ne : 1 - r ^ 2 ≠ 0 := hs2.ne'
  have hsqrt_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr hs2
  have hsqrt_ne : √(1 - r ^ 2) ≠ 0 := hsqrt_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
    convert (hasDerivAt_pow 2 r).const_sub (1 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ √(1 - s ^ 2)) ((-2 * r) / (2 * √(1 - r ^ 2))) r :=
    h1.sqrt hs2_ne
  have hnum : HasDerivAt (fun s : ℝ ↦ y - s * u) (-u) r := by
    convert (hasDerivAt_const r y).sub ((hasDerivAt_id' r).mul_const u) using 1
    ring
  have harg : HasDerivAt (fun s : ℝ ↦ (y - s * u) / √(1 - s ^ 2))
      ((r * y - u) / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
    convert hnum.div h2 hsqrt_ne using 1
    have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hs2.le
    field_simp
    rw [hsq]
    ring
  have hcdf : HasDerivAt
      (fun s : ℝ ↦ cdf (gaussianReal 0 1) ((y - s * u) / √(1 - s ^ 2)))
      (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) *
        ((r * y - u) / ((1 - r ^ 2) * √(1 - r ^ 2)))) r :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r harg
  convert hcdf.const_mul (gaussianPDFReal 0 1 u) using 1
  rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr]
  field_simp [hs2_ne, hsqrt_ne]

private lemma tendsto_bivariateStdGaussianPDF_atBot (y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) atBot (𝓝 0) := by
  have hs2 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr hs2
  have h_upper : ∀ u : ℝ,
      bivariateStdGaussianPDF u y ρ ≤ (√(1 - ρ ^ 2))⁻¹ * gaussianPDFReal 0 1 u := by
    intro u
    rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hρ, div_eq_mul_inv]
    calc
      gaussianPDFReal 0 1 u *
          (gaussianPDFReal 0 1 ((y - ρ * u) / √(1 - ρ ^ 2)) * (√(1 - ρ ^ 2))⁻¹)
          ≤ gaussianPDFReal 0 1 u * (1 * (√(1 - ρ ^ 2))⁻¹) := by
        gcongr
        · exact gaussianPDFReal_nonneg 0 1 u
        · exact gaussianPDFReal_zero_one_le_one _
      _ = (√(1 - ρ ^ 2))⁻¹ * gaussianPDFReal 0 1 u := by ring
  have h_sq_top : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
    have hneg : Tendsto (fun u : ℝ ↦ (-u) ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    simpa [neg_sq] using hneg
  have h_exp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (h_sq_top.atTop_div_const zero_lt_two))
  have h_pdf_lim : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 u) atBot (𝓝 0) := by
    simp_rw [gaussianPDFReal_zero_one]
    simpa using h_exp_lim.const_mul (√(2 * π))⁻¹
  have h_bound_lim :
      Tendsto (fun u : ℝ ↦ (√(1 - ρ ^ 2))⁻¹ * gaussianPDFReal 0 1 u) atBot (𝓝 0) := by
    simpa using h_pdf_lim.const_mul (√(1 - ρ ^ 2))⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_bound_lim
    (fun u ↦ bivariateStdGaussianPDF_nonneg u y ρ) h_upper

private lemma measurable_bivariateStdGaussianPDF_left (y ρ : ℝ) :
    Measurable (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) := by
  have h : (fun u : ℝ ↦ bivariateStdGaussianPDF u y ρ) =
      (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ) ∘ (fun u : ℝ ↦ (u, y)) := rfl
  rw [h]
  exact (measurable_bivariateStdGaussianPDF ρ).comp (measurable_id.prodMk measurable_const)

private lemma abs_lt_one_of_mem_uIcc {ρ r : ℝ} (hρ : |ρ| < 1) (hr : r ∈ uIcc (0 : ℝ) ρ) :
    |r| < 1 := by
  have hρ' := abs_lt.mp hρ
  rw [mem_uIcc] at hr
  rcases hr with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Plackett's identity (differential form)**: for `|ρ| < 1`, the partial derivative of
`bivariateStdGaussianCDF x y ρ` with respect to `ρ` equals `bivariateStdGaussianPDF x y ρ`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_rho (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasDerivAt (fun r ↦ bivariateStdGaussianCDF x y r) (bivariateStdGaussianPDF x y ρ) ρ := by
  let r₀ : ℝ := (|ρ| + 1) / 2
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp [r₀]; positivity
  let δ : ℝ := (1 - |ρ|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hball_lt : ∀ r ∈ Metric.ball ρ δ, |r| ≤ r₀ := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have htri : |r| ≤ |r - ρ| + |ρ| := by
      calc |r| = |(r - ρ) + ρ| := by ring_nf
        _ ≤ |r - ρ| + |ρ| := abs_add_le _ _
    dsimp [r₀, δ] at *
    linarith
  have hball_abs : ∀ r ∈ Metric.ball ρ δ, |r| < 1 := fun r hr ↦ (hball_lt r hr).trans_lt hr₀_lt
  let s₀ : ℝ := 1 - r₀ ^ 2
  have hr₀_abs : |r₀| < 1 := abs_lt.mpr ⟨by linarith, hr₀_lt⟩
  have hs₀ : 0 < s₀ := one_sub_sq_pos_of_abs_lt_one hr₀_abs
  have hsqrt_s₀ : 0 < √s₀ := Real.sqrt_pos.mpr hs₀
  let F : ℝ → ℝ → ℝ := fun r u ↦
    gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - r * u) / √(1 - r ^ 2))
  let F' : ℝ → ℝ → ℝ := fun r u ↦
    (r * y - u) / (1 - r ^ 2) * bivariateStdGaussianPDF u y r
  let C : ℝ := (s₀ * √s₀)⁻¹
  let bound : ℝ → ℝ := fun u ↦ C * (|y| * gaussianPDFReal 0 1 u + |u| * gaussianPDFReal 0 1 u)
  have hs : Metric.ball ρ δ ∈ 𝓝 ρ := Metric.ball_mem_nhds ρ hδ
  have hF_meas : ∀ᶠ r in 𝓝 ρ, AEStronglyMeasurable (F r) (volume.restrict (Iic x)) := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    exact ((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F ρ) (volume.restrict (Iic x)) := by
    refine ((integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun u ↦ ?_)).integrableOn
    · exact ((measurable_gaussianPDFReal 0 1).mul
        ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 u) (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Iic x)) :=
    ((by fun_prop : Measurable fun u : ℝ ↦ (ρ * y - u) / (1 - ρ ^ 2)).mul
      (measurable_bivariateStdGaussianPDF_left y ρ)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume.restrict (Iic x), ∀ r ∈ Metric.ball ρ δ, ‖F' r u‖ ≤ bound u := by
    refine ae_of_all _ fun u r hr ↦ ?_
    have hr_abs : |r| < 1 := hball_abs r hr
    have hr_le : |r| ≤ r₀ := hball_lt r hr
    have hr2_ge : s₀ ≤ 1 - r ^ 2 := by
      dsimp [s₀]
      have hsq : r ^ 2 ≤ r₀ ^ 2 := by
        rw [← sq_abs r, ← sq_abs r₀, abs_of_nonneg hr₀_nonneg]
        nlinarith [abs_nonneg r]
      linarith
    have hsqrt_ge : √s₀ ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt hr2_ge
    have hpdf_le :
        bivariateStdGaussianPDF u y r ≤ (√s₀)⁻¹ * gaussianPDFReal 0 1 u := by
      rw [bivariateStdGaussianPDF_eq_std_conditional_mul u y hr_abs, div_eq_mul_inv]
      calc
        gaussianPDFReal 0 1 u *
            (gaussianPDFReal 0 1 ((y - r * u) / √(1 - r ^ 2)) * (√(1 - r ^ 2))⁻¹)
            ≤ gaussianPDFReal 0 1 u * (1 * (√s₀)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 u)
          exact mul_le_mul (gaussianPDFReal_zero_one_le_one _) (inv_anti₀ hsqrt_s₀ hsqrt_ge)
            (by positivity) zero_le_one
        _ = (√s₀)⁻¹ * gaussianPDFReal 0 1 u := by ring
    have hfac_le : |(r * y - u) / (1 - r ^ 2)| ≤ (|y| + |u|) / s₀ := by
      have h1r : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one hr_abs
      rw [abs_div, abs_of_pos h1r]
      have hnum : |r * y - u| ≤ |y| + |u| := by
        calc
          |r * y - u| ≤ |r * y| + |u| := abs_sub _ _
          _ = |r| * |y| + |u| := by rw [abs_mul]
          _ ≤ 1 * |y| + |u| :=
            add_le_add (mul_le_mul_of_nonneg_right hr_abs.le (abs_nonneg y)) le_rfl
          _ = |y| + |u| := by ring
      exact div_le_div₀ (by positivity) hnum hs₀ hr2_ge
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bivariateStdGaussianPDF_nonneg u y r)]
    calc
      |(r * y - u) / (1 - r ^ 2)| * bivariateStdGaussianPDF u y r
          ≤ ((|y| + |u|) / s₀) * ((√s₀)⁻¹ * gaussianPDFReal 0 1 u) :=
        mul_le_mul hfac_le hpdf_le (bivariateStdGaussianPDF_nonneg u y r) (by positivity)
      _ = bound u := by
        dsimp only [bound, C]
        rw [mul_inv, div_eq_mul_inv]
        ring
  have bound_integrable : Integrable bound (volume.restrict (Iic x)) := by
    have h1 : Integrable (fun u : ℝ ↦ |y| * gaussianPDFReal 0 1 u) volume :=
      (integrable_gaussianPDFReal 0 1).const_mul |y|
    have h2 : Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 1 u) volume :=
      integrable_abs_mul_gaussianPDFReal
    exact ((h1.add h2).const_mul C).integrableOn
  have h_diff : ∀ᵐ u ∂volume.restrict (Iic x),
      ∀ r ∈ Metric.ball ρ δ, HasDerivAt (F · u) (F' r u) r :=
    ae_of_all _ fun u r hr ↦ hasDerivAt_condCDF_rho y u (hball_abs r hr)
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound bound_integrable h_diff)
  have hev : (fun r ↦ bivariateStdGaussianCDF x y r) =ᶠ[𝓝 ρ]
      (fun r ↦ ∫ u in Iic x, F r u) := by
    filter_upwards [hs] with r hr
    exact bivariateStdGaussianCDF_eq_integral_cdf x y (hball_abs r hr)
  have h_eval : ∫ u in Iic x, F' ρ u = bivariateStdGaussianPDF x y ρ := by
    have h_deriv_u : ∀ u ∈ Iic x,
        HasDerivAt (fun t : ℝ ↦ bivariateStdGaussianPDF t y ρ) (F' ρ u) u := by
      intro u _
      convert hasDerivAt_bivariateStdGaussianPDF_left u y hρ using 1
      dsimp only [F']
      ring
    have h_ftc := integral_Iic_of_hasDerivAt_of_tendsto' h_deriv_u h_main.1
      (tendsto_bivariateStdGaussianPDF_atBot y hρ)
    simpa using h_ftc
  rw [h_eval] at h_main
  exact h_main.2.congr_of_eventuallyEq hev

/-- **Plackett's identity (integral form)**: for `|ρ| < 1`,
`Φ₂(x, y; ρ) - Φ(x) * Φ(y) = ∫ r in 0..ρ, φ₂(x, y; r)`. -/
theorem bivariateStdGaussianCDF_sub_mul_cdf_eq_integral (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianCDF x y ρ - cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y =
      ∫ r in (0 : ℝ)..ρ, bivariateStdGaussianPDF x y r := by
  have h_uIcc : ∀ r ∈ uIcc (0 : ℝ) ρ, |r| < 1 := fun _ hr ↦ abs_lt_one_of_mem_uIcc hρ hr
  have h_deriv : ∀ r ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun t ↦ bivariateStdGaussianCDF x y t) (bivariateStdGaussianPDF x y r) r :=
    fun r hr ↦ hasDerivAt_bivariateStdGaussianCDF_rho x y (h_uIcc r hr)
  have h_cont : ContinuousOn (fun r : ℝ ↦ bivariateStdGaussianPDF x y r) (uIcc 0 ρ) := by
    have h_eq : Set.EqOn (fun r : ℝ ↦ bivariateStdGaussianPDF x y r)
        (fun r : ℝ ↦ (2 * π * √(1 - r ^ 2))⁻¹ *
          Real.exp (-(x ^ 2 - 2 * r * x * y + y ^ 2) / (2 * (1 - r ^ 2)))) (uIcc 0 ρ) :=
      fun r hr ↦ bivariateStdGaussianPDF_of_abs_lt_one (h_uIcc r hr)
    refine ContinuousOn.congr ?_ h_eq
    intro r hr
    have hs2 : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one (h_uIcc r hr)
    have hne : 2 * (1 - r ^ 2) ≠ 0 := by linarith
    have hsqrt_ne : 2 * π * √(1 - r ^ 2) ≠ 0 := by positivity
    have hcont_at : ContinuousAt (fun t : ℝ ↦ (2 * π * √(1 - t ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)))) r := by
      fun_prop (disch := assumption)
    exact hcont_at.continuousWithinAt
  rw [← bivariateStdGaussianCDF_zero x y,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable]

end Plackett

/-! ### 2. Li–Shao Two-Sided Tail Covariance Bounds -/

section LiShao

private lemma bivariateStdGaussian_map_neg_snd {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateStdNormal ρ).map (fun z : ℝ × ℝ ↦ (z.1, -z.2)) = bivariateStdNormal (-ρ) := by
  have hρ' : |-ρ| ≤ 1 := by simpa using hρ
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
    bivariateStdGaussian_eq_map_prod_gaussianReal hρ',
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hprod_map :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map id (fun x : ℝ ↦ -x)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      (measurable_id : Measurable (id : ℝ → ℝ)) (by fun_prop : Measurable fun x : ℝ ↦ -x),
      Measure.map_id]
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [hneg]
  conv_rhs => rw [← hprod_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
  ext p
  · rfl
  · dsimp [Prod.map]
    rw [neg_sq]
    ring

private lemma covariance_abs_gt_bivariateStdNormal_neg {ρ : ℝ} (hρ : |ρ| ≤ 1) (t : ℝ) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal (-ρ)] =
      cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal ρ] := by
  let g₁ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < |z.1|} 1 z
  let g₂ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < |z.2|} 1 z
  have hg₁ : AEStronglyMeasurable g₁ (bivariateStdNormal (-ρ)) :=
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst))
      ).aestronglyMeasurable
  have hg₂ : AEStronglyMeasurable g₂ (bivariateStdNormal (-ρ)) :=
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
      ).aestronglyMeasurable
  have hmap : AEMeasurable (fun z : ℝ × ℝ ↦ (z.1, -z.2)) (bivariateStdNormal ρ) := by fun_prop
  rw [← bivariateStdGaussian_map_neg_snd hρ,
    covariance_map_fun (hg₁.mono_measure (by rw [bivariateStdGaussian_map_neg_snd hρ]))
      (hg₂.mono_measure (by rw [bivariateStdGaussian_map_neg_snd hρ])) hmap]
  congr 1
  ext z
  by_cases hz : t < |z.2| <;> simp [g₂, hz]

private lemma covariance_abs_gt_bivariateStdNormal_abs {ρ : ℝ} (hρ : |ρ| ≤ 1) (t : ℝ) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal ρ] =
      cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal |ρ|] := by
  rcases le_total 0 ρ with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, covariance_abs_gt_bivariateStdNormal_neg hρ t]

private lemma cov_abs_gt_bivariateStdNormal_eq_integral {ρ : ℝ} (hρ : |ρ| < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal ρ] =
      2 * ∫ r in (0 : ℝ)..ρ,
        (bivariateStdGaussianPDF (-t) (-t) r - bivariateStdGaussianPDF (-t) (-t) (-r)) := by
  let μ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let A₁ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < z.1} 1 z
  let B₁ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | z.1 < -t} 1 z
  let A₂ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < z.2} 1 z
  let B₂ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | z.2 < -t} 1 z
  have h_split₁ : (fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z) = A₁ + B₁ := by
    ext z
    dsimp [A₁, B₁]
    by_cases hz1 : t < z.1 <;> by_cases hz2 : z.1 < -t
    · exfalso; linarith
    · have h : t < |z.1| := lt_abs.mpr (Or.inl hz1)
      simp [h, hz1, hz2]
    · have h : t < |z.1| := lt_abs.mpr (Or.inr (by linarith))
      simp [h, hz1, hz2]
    · have h : ¬ (t < |z.1|) := fun h' ↦ by
        rcases lt_abs.mp h' with h1 | h2
        · exact hz1 h1
        · exact hz2 (by linarith)
      simp [h, hz1, hz2]
  have h_split₂ : (fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z) = A₂ + B₂ := by
    ext z
    dsimp [A₂, B₂]
    by_cases hz1 : t < z.2 <;> by_cases hz2 : z.2 < -t
    · exfalso; linarith
    · have h : t < |z.2| := lt_abs.mpr (Or.inl hz1)
      simp [h, hz1, hz2]
    · have h : t < |z.2| := lt_abs.mpr (Or.inr (by linarith))
      simp [h, hz1, hz2]
    · have h : ¬ (t < |z.2|) := fun h' ↦ by
        rcases lt_abs.mp h' with h1 | h2
        · exact hz1 h1
        · exact hz2 (by linarith)
      simp [h, hz1, hz2]
  have hA₁_meas : Measurable A₁ :=
    measurable_const.indicator (measurableSet_lt measurable_const measurable_fst)
  have hB₁_meas : Measurable B₁ :=
    measurable_const.indicator (measurableSet_lt measurable_fst measurable_const)
  have hA₂_meas : Measurable A₂ :=
    measurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
  have hB₂_meas : Measurable B₂ :=
    measurable_const.indicator (measurableSet_lt measurable_snd measurable_const)
  have hmem_ind : ∀ {s : Set (ℝ × ℝ)} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν],
      Measurable (fun z : ℝ × ℝ ↦ Set.indicator s (1 : ℝ × ℝ → ℝ) z) →
      MemLp (fun z : ℝ × ℝ ↦ Set.indicator s (1 : ℝ × ℝ → ℝ) z) 2 ν := by
    intro s ν _ hm
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ s <;> simp [hz])
  have hA₁_lp : MemLp A₁ 2 μ := hmem_ind hA₁_meas
  have hB₁_lp : MemLp B₁ 2 μ := hmem_ind hB₁_meas
  have hA₂_lp : MemLp A₂ 2 μ := hmem_ind hA₂_meas
  have hB₂_lp : MemLp B₂ 2 μ := hmem_ind hB₂_meas
  have h_expand : cov[A₁ + B₁, A₂ + B₂; μ] =
      cov[A₁, A₂; μ] + cov[A₁, B₂; μ] + cov[B₁, A₂; μ] + cov[B₁, B₂; μ] := by
    rw [covariance_add_left hA₁_lp hB₁_lp (hA₂_lp.add hB₂_lp),
      covariance_add_right hA₁_lp hA₂_lp hB₂_lp,
      covariance_add_right hB₁_lp hA₂_lp hB₂_lp]
    ring
  have h_cov_AA : ∀ {r : ℝ}, |r| ≤ 1 →
      cov[A₁, A₂; bivariateStdNormal r] =
        bivariateStdGaussianCDF (-t) (-t) r -
          cdf (gaussianReal 0 1) (-t) * cdf (gaussianReal 0 1) (-t) := by
    intro r hr
    have hA₁' : MemLp A₁ 2 (bivariateStdNormal r) := hmem_ind hA₁_meas
    have hA₂' : MemLp A₂ 2 (bivariateStdNormal r) := hmem_ind hA₂_meas
    rw [covariance_eq_sub hA₁' hA₂']
    have hmul : A₁ * A₂ = (Ioi t ×ˢ Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      simp only [Pi.mul_apply, A₁, A₂]
      by_cases h1 : t < z.1 <;> by_cases h2 : t < z.2 <;> simp [h1, h2]
    have hfst : (bivariateStdNormal r).map Prod.fst = gaussianReal 0 1 := by
      rw [bivariateStdGaussian_eq_map_prod_gaussianReal hr,
        Measure.map_map measurable_fst (by fun_prop)]
      simp [Function.comp_def]
    have hsnd : (bivariateStdNormal r).map Prod.snd = gaussianReal 0 1 := by
      rw [← bivariateStdGaussian_map_swap r, Measure.map_map measurable_snd measurable_swap]
      simpa [Function.comp_def] using hfst
    have hI1 : ∫ z, A₁ z ∂bivariateStdNormal r = cdf (gaussianReal 0 1) (-t) := by
      have h1 : ∀ z : ℝ × ℝ, A₁ z = (Ioi t).indicator (fun _ ↦ (1 : ℝ)) z.1 := fun z ↦ by
        by_cases h : t < z.1 <;> simp [A₁, h]
      simp_rw [h1]
      rw [← integral_map measurable_fst.aemeasurable
        (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable, hfst,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
      simp
    have hI2 : ∫ z, A₂ z ∂bivariateStdNormal r = cdf (gaussianReal 0 1) (-t) := by
      have h2 : ∀ z : ℝ × ℝ, A₂ z = (Ioi t).indicator (fun _ ↦ (1 : ℝ)) z.2 := fun z ↦ by
        by_cases h : t < z.2 <;> simp [A₂, h]
      simp_rw [h2]
      rw [← integral_map measurable_snd.aemeasurable
        (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable, hsnd,
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
      simp
    rw [hmul, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), setIntegral_const,
      smul_eq_mul, mul_one, ← bivariateStdGaussianCDF_eq_measureReal_Ioi t t hr, hI1, hI2]
  have h_S_neg : AEMeasurable (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) μ := by fun_prop
  have h_S2_neg : AEMeasurable (fun p : ℝ × ℝ ↦ (p.1, -p.2)) μ := by fun_prop
  have h_BB : cov[B₁, B₂; μ] = cov[A₁, A₂; μ] := by
    have hc := covariance_map_fun
      (hA₁_meas.aestronglyMeasurable.mono_measure (by rw [bivariateStdGaussian_map_neg ρ]))
      (hA₂_meas.aestronglyMeasurable.mono_measure (by rw [bivariateStdGaussian_map_neg ρ]))
      h_S_neg
    rw [bivariateStdGaussian_map_neg ρ] at hc
    rw [hc]
    congr 1 <;> ext p
    · by_cases hp : p.1 < -t <;> simp [A₁, B₁, hp, show t < -p.1 ↔ p.1 < -t from lt_neg]
    · by_cases hp : p.2 < -t <;> simp [A₂, B₂, hp, show t < -p.2 ↔ p.2 < -t from lt_neg]
  have h_AB : cov[A₁, B₂; μ] = cov[A₁, A₂; bivariateStdNormal (-ρ)] := by
    have hc := covariance_map_fun
      (hA₁_meas.aestronglyMeasurable.mono_measure
        (by rw [bivariateStdGaussian_map_neg_snd hρ.le]))
      (hA₂_meas.aestronglyMeasurable.mono_measure
        (by rw [bivariateStdGaussian_map_neg_snd hρ.le]))
      h_S2_neg
    rw [bivariateStdGaussian_map_neg_snd hρ.le] at hc
    rw [hc]
    congr 1
    ext p
    by_cases hp : p.2 < -t <;> simp [A₂, B₂, hp, show t < -p.2 ↔ p.2 < -t from lt_neg]
  have h_BA : cov[B₁, A₂; μ] = cov[A₁, B₂; μ] := by
    have hc := covariance_map_fun
      (hA₁_meas.aestronglyMeasurable.mono_measure (by rw [bivariateStdGaussian_map_neg ρ]))
      (hB₂_meas.aestronglyMeasurable.mono_measure (by rw [bivariateStdGaussian_map_neg ρ]))
      h_S_neg
    rw [bivariateStdGaussian_map_neg ρ] at hc
    rw [hc]
    congr 1 <;> ext p
    · by_cases hp : p.1 < -t <;> simp [A₁, B₁, hp, show t < -p.1 ↔ p.1 < -t from lt_neg]
    · by_cases hp : t < p.2 <;> simp [A₂, B₂, hp, show -p.2 < -t ↔ t < p.2 from neg_lt_neg_iff]
  have h_cdf_pos := bivariateStdGaussianCDF_sub_mul_cdf_eq_integral (-t) (-t) hρ
  have h_cdf_neg :=
    bivariateStdGaussianCDF_sub_mul_cdf_eq_integral (-t) (-t) (ρ := -ρ) (by simpa using hρ)
  have h_neg_int :
      (∫ r in (0 : ℝ)..(-ρ), bivariateStdGaussianPDF (-t) (-t) r) =
        -∫ r in (0 : ℝ)..ρ, bivariateStdGaussianPDF (-t) (-t) (-r) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ρ)
      (fun r ↦ bivariateStdGaussianPDF (-t) (-t) r)
    rw [neg_zero] at hc
    rw [intervalIntegral.integral_symm (-ρ) 0, ← hc]
  have h_int_pos :
      IntervalIntegrable (fun r ↦ bivariateStdGaussianPDF (-t) (-t) r) volume 0 ρ := by
    have h_uIcc : ∀ r ∈ uIcc (0 : ℝ) ρ, |r| < 1 := fun _ hr ↦ abs_lt_one_of_mem_uIcc hρ hr
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.congr (fun r hr ↦ ?_) (fun r hr ↦
      bivariateStdGaussianPDF_of_abs_lt_one (h_uIcc r hr))
    have hs2 : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_abs_lt_one (h_uIcc r hr)
    have hne : 2 * (1 - r ^ 2) ≠ 0 := by linarith
    have hsqrt_ne : 2 * π * √(1 - r ^ 2) ≠ 0 := by positivity
    exact (by fun_prop (disch := assumption) : ContinuousAt (fun s : ℝ ↦
      (2 * π * √(1 - s ^ 2))⁻¹ * Real.exp (-((-t) ^ 2 - 2 * s * (-t) * (-t) + (-t) ^ 2) /
        (2 * (1 - s ^ 2)))) r).continuousWithinAt
  have h_int_neg :
      IntervalIntegrable (fun r ↦ bivariateStdGaussianPDF (-t) (-t) (-r)) volume 0 ρ := by
    have h_uIcc : ∀ r ∈ uIcc (0 : ℝ) ρ, |-r| < 1 := fun r hr ↦ by
      rw [abs_neg]
      exact abs_lt_one_of_mem_uIcc hρ hr
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.congr (fun r hr ↦ ?_) (fun r hr ↦
      bivariateStdGaussianPDF_of_abs_lt_one (h_uIcc r hr))
    have hsr := one_sub_sq_pos_of_abs_lt_one (h_uIcc r hr)
    have hne : 2 * (1 - (-r) ^ 2) ≠ 0 := by linarith
    have hsqrt_ne : 2 * π * √(1 - (-r) ^ 2) ≠ 0 := by positivity
    exact (by fun_prop (disch := assumption) : ContinuousAt (fun s : ℝ ↦
      (2 * π * √(1 - (-s) ^ 2))⁻¹ * Real.exp (-((-t) ^ 2 - 2 * (-s) * (-t) * (-t) + (-t) ^ 2) /
        (2 * (1 - (-s) ^ 2)))) r).continuousWithinAt
  rw [h_split₁, h_split₂, h_expand, h_BB, h_BA, h_AB,
    h_cov_AA hρ.le, h_cov_AA (by simpa using hρ.le), h_cdf_pos, h_cdf_neg, h_neg_int]
  linarith [intervalIntegral.integral_sub h_int_pos h_int_neg]

private lemma bivariateStdGaussianPDF_neg_diag_sub_nonneg {t r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ bivariateStdGaussianPDF (-t) (-t) r - bivariateStdGaussianPDF (-t) (-t) (-r) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hr_neg_abs : |-r| < 1 := by simpa using hr_abs
  rw [bivariateStdGaussianPDF_of_abs_lt_one hr_abs,
    bivariateStdGaussianPDF_of_abs_lt_one hr_neg_abs]
  have h1r_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hsq : 1 - (-r) ^ 2 = 1 - r ^ 2 := by ring
  have h_exp_pos : -((-t) ^ 2 - 2 * r * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2)) =
      -(t ^ 2 / (1 + r)) := by
    field_simp [h1r2_ne, h1pr_pos.ne']
    ring
  have h_exp_neg : -((-t) ^ 2 - 2 * (-r) * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - (-r) ^ 2)) =
      -(t ^ 2 / (1 - r)) := by
    rw [hsq]
    field_simp [h1r2_ne, h1r_pos.ne']
    ring
  rw [h_exp_pos, h_exp_neg, hsq, ← mul_sub]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) h1r_pos (by linarith)

private lemma bivariateStdGaussianPDF_neg_diag_sub_le {t r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bivariateStdGaussianPDF (-t) (-t) r - bivariateStdGaussianPDF (-t) (-t) (-r) ≤
      (2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * (√(1 - r ^ 2))⁻¹ := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hr_neg_abs : |-r| < 1 := by simpa using hr_abs
  rw [bivariateStdGaussianPDF_of_abs_lt_one hr_abs,
    bivariateStdGaussianPDF_of_abs_lt_one hr_neg_abs]
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hsq : 1 - (-r) ^ 2 = 1 - r ^ 2 := by ring
  have h_exp_pos : -((-t) ^ 2 - 2 * r * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2)) =
      -(t ^ 2 / (1 + r)) := by
    field_simp [h1r2_ne, h1pr_pos.ne']
    ring
  rw [hsq, h_exp_pos, ← mul_sub]
  have hexp_le : Real.exp (-(t ^ 2 / (1 + r))) -
      Real.exp (-((-t) ^ 2 - 2 * (-r) * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2))) ≤
      Real.exp (-t ^ 2 / 2) := by
    calc
      Real.exp (-(t ^ 2 / (1 + r))) -
          Real.exp (-((-t) ^ 2 - 2 * (-r) * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2)))
          ≤ Real.exp (-(t ^ 2 / (1 + r))) := sub_le_self _ (Real.exp_pos _).le
      _ ≤ Real.exp (-t ^ 2 / 2) := by
        rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg t) h1pr_pos (by linarith)
  calc
    (2 * π * √(1 - r ^ 2))⁻¹ * (Real.exp (-(t ^ 2 / (1 + r))) -
        Real.exp (-((-t) ^ 2 - 2 * (-r) * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2))))
        ≤ (2 * π * √(1 - r ^ 2))⁻¹ * Real.exp (-t ^ 2 / 2) := by
      gcongr
    _ = (2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * (√(1 - r ^ 2))⁻¹ := by
      rw [mul_inv]; ring

private lemma two_mul_measureReal_Ioi_gaussianReal_le_exp {t : ℝ} (ht : 0 ≤ t) :
    2 * (gaussianReal 0 1).real (Ioi t) ≤ Real.exp (-t ^ 2 / 2) := by
  have h_eq : (gaussianReal 0 1).real (Ioi t) = ∫ u in Ioi t, gaussianPDFReal 0 1 u := by
    rw [measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t,
      integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t]
  have h_shift : ∫ u in Ioi t, gaussianPDFReal 0 1 u =
      ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (μ := volume)
        (fun x ↦ (Ioi t).indicator (gaussianPDFReal 0 1) x) t]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · have htu : t < t + u := by linarith
      simp [hu, htu]
    · have htu : ¬ (t < t + u) := by linarith
      simp [hu, htu]
  have h_mono : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u hu ↦ ?_
    · have hshift_int : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 (t + u)) volume :=
        (integrable_gaussianPDFReal 0 1).comp_add_left t
      exact hshift_int.integrableOn
    · exact ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
    · rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
      have hu0 : 0 ≤ u := hu.le
      have hsq : t ^ 2 / 2 + u ^ 2 / 2 ≤ (t + u) ^ 2 / 2 := by nlinarith
      calc
        (√(2 * π))⁻¹ * Real.exp (-((t + u) ^ 2 / 2))
            ≤ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2 + u ^ 2 / 2)) := by
          gcongr
        _ = Real.exp (-t ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-(u ^ 2 / 2))) := by
          rw [neg_add, Real.exp_add, neg_div]
          ring
  have h_half : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    rw [integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 0]
    simp
  rw [h_eq, h_shift]
  calc
    2 * ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (t + u)
        ≤ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u := by
      gcongr
    _ = 2 * (Real.exp (-t ^ 2 / 2) * (1 / 2)) := by
      rw [integral_const_mul, h_half]
    _ = Real.exp (-t ^ 2 / 2) := by ring

private lemma cov_abs_gt_bivariateStdNormal_one_eq_variance (t : ℝ) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal 1] =
      Var[fun x : ℝ ↦ Set.indicator {x | t < |x|} 1 x; gaussianReal 0 1] := by
  have h1_le : |(1 : ℝ)| ≤ 1 := by norm_num
  have h_map : bivariateStdNormal 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ (x, x)) := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal h1_le]
    have hsimp : (fun p : ℝ × ℝ ↦ (p.1, 1 * p.1 + √(1 - (1 : ℝ) ^ 2) * p.2)) =
        (fun x : ℝ ↦ (x, x)) ∘ Prod.fst := by
      ext p <;> simp
    rw [hsimp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]
    simp
  let f : ℝ → ℝ := fun x ↦ Set.indicator {x | t < |x|} 1 x
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  have hc := covariance_map_fun (μ := gaussianReal 0 1)
    (X := fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z)
    (Y := fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z)
    (Z := fun x : ℝ ↦ (x, x))
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst))
      ).aestronglyMeasurable
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
      ).aestronglyMeasurable
    (measurable_id.prodMk measurable_id).aemeasurable
  rw [← h_map] at hc
  rw [← covariance_self hf_meas.aemeasurable, hc]
  congr 1

private lemma cov_abs_gt_bivariateStdNormal_one_le {t : ℝ} (ht : 0 ≤ t) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal 1] ≤
      Real.exp (-t ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x ↦ Set.indicator {x | t < |x|} 1 x
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  have hf_lp : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      by_cases hx : t < |x| <;> simp [f, hx])
  have h_var_le : Var[f; gaussianReal 0 1] ≤ (gaussianReal 0 1).real {x | t < |x|} := by
    rw [variance_eq_sub hf_lp]
    have hsq_eq : f ^ 2 = f := by
      ext x
      simp only [Pi.pow_apply, f]
      by_cases hx : t < |x| <;> simp [hx]
    have hint_eq : ∫ x, f x ∂gaussianReal 0 1 = (gaussianReal 0 1).real {x | t < |x|} := by
      rw [integral_indicator_one (measurableSet_lt measurable_const continuous_abs.measurable),
        measureReal_def]
    rw [hsq_eq, hint_eq]
    linarith [sq_nonneg ((gaussianReal 0 1).real {x | t < |x|})]
  have h_union : {x : ℝ | t < |x|} = Iio (-t) ∪ Ioi t := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have h_neg_eq : (gaussianReal 0 1).real (Iio (-t)) = (gaussianReal 0 1).real (Ioi t) := by
    have hmap_neg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_lhs => rw [← hmap_neg, map_measureReal_apply measurable_neg measurableSet_Iio]
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Iio (-t) : Set ℝ) = Ioi t := by
      ext x
      simp
    rw [hpre]
  calc
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal 1]
        = Var[f; gaussianReal 0 1] := cov_abs_gt_bivariateStdNormal_one_eq_variance t
    _ ≤ (gaussianReal 0 1).real {x | t < |x|} := h_var_le
    _ ≤ (gaussianReal 0 1).real (Iio (-t)) + (gaussianReal 0 1).real (Ioi t) := by
      rw [h_union]
      exact measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real (Ioi t) := by rw [h_neg_eq]; ring
    _ ≤ Real.exp (-t ^ 2 / 2) := two_mul_measureReal_Ioi_gaussianReal_le_exp ht

/-- **Nonnegativity of two-sided Gaussian tail indicator covariance**: for every `|ρ| ≤ 1` and
every `t : ℝ`, `0 ≤ cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ]`. -/
theorem cov_abs_gt_bivariateStdNormal_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (t : ℝ) :
    0 ≤ cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
      fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal ρ] := by
  rw [covariance_abs_gt_bivariateStdNormal_abs hρ t]
  rcases lt_or_ge t 0 with ht | ht
  · have h_univ₁ : (fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} (1 : ℝ × ℝ → ℝ) z) =
        fun _ ↦ 1 := by ext z; simp [lt_of_lt_of_le ht (abs_nonneg z.1)]
    have h_univ₂ : (fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} (1 : ℝ × ℝ → ℝ) z) =
        fun _ ↦ 1 := by ext z; simp [lt_of_lt_of_le ht (abs_nonneg z.2)]
    rw [h_univ₁, h_univ₂, covariance_const_left]
  · have h_abs_le : |(|ρ|)| ≤ 1 := by simpa using hρ
    rcases eq_or_lt_of_le h_abs_le with h1 | hlt
    · have hr1 : |ρ| = 1 := by simpa using h1
      rw [hr1, cov_abs_gt_bivariateStdNormal_one_eq_variance t]
      exact variance_nonneg _ _
    · rw [cov_abs_gt_bivariateStdNormal_eq_integral hlt ht]
      refine mul_nonneg (by norm_num) ?_
      refine intervalIntegral.integral_nonneg (abs_nonneg ρ) fun r hr ↦ ?_
      exact bivariateStdGaussianPDF_neg_diag_sub_nonneg hr.1 (hr.2.trans_lt (by simpa using hlt))

/-- **Li–Shao two-sided normal tail covariance bound**: for `|ρ| ≤ 1` and `0 ≤ t`,
`cov[1{t < |Z₁|}, 1{t < |Z₂|}; bivariateStdNormal ρ] ≤ |ρ| * exp (-t ^ 2 / 2)`. -/
theorem cov_abs_gt_bivariateStdNormal_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    cov[fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.1|} 1 z,
        fun z : ℝ × ℝ ↦ Set.indicator {z | t < |z.2|} 1 z; bivariateStdNormal ρ] ≤
      |ρ| * Real.exp (-t ^ 2 / 2) := by
  rw [covariance_abs_gt_bivariateStdNormal_abs hρ t]
  have h_abs_le : |(|ρ|)| ≤ 1 := by simpa using hρ
  rcases eq_or_lt_of_le h_abs_le with h1 | hlt
  · have hr1 : |ρ| = 1 := by simpa using h1
    rw [hr1, one_mul]
    exact cov_abs_gt_bivariateStdNormal_one_le ht
  · have hlt' : |ρ| < 1 := by simpa using hlt
    rw [cov_abs_gt_bivariateStdNormal_eq_integral hlt ht]
    have hr0 : 0 ≤ |ρ| := abs_nonneg ρ
    have h_mono :
        ∫ r in (0 : ℝ)..|ρ|,
          (bivariateStdGaussianPDF (-t) (-t) r - bivariateStdGaussianPDF (-t) (-t) (-r)) ≤
        ∫ r in (0 : ℝ)..|ρ|,
          (2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * (√(1 - r ^ 2))⁻¹ := by
      refine intervalIntegral.integral_mono_on hr0 ?_ ?_ fun r hr ↦
        bivariateStdGaussianPDF_neg_diag_sub_le hr.1 (hr.2.trans_lt hlt')
      · refine ContinuousOn.intervalIntegrable ?_
        have h_eq : Set.EqOn
            (fun r : ℝ ↦ bivariateStdGaussianPDF (-t) (-t) r -
              bivariateStdGaussianPDF (-t) (-t) (-r))
            (fun r : ℝ ↦ (2 * π * √(1 - r ^ 2))⁻¹ *
              Real.exp (-((-t) ^ 2 - 2 * r * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - r ^ 2))) -
              (2 * π * √(1 - (-r) ^ 2))⁻¹ *
              Real.exp (-((-t) ^ 2 - 2 * (-r) * (-t) * (-t) + (-t) ^ 2) /
                (2 * (1 - (-r) ^ 2)))) (uIcc 0 |ρ|) := by
          intro r hr
          rw [uIcc_of_le hr0] at hr
          have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hlt'⟩
          have hr_neg_abs : |-r| < 1 := by simpa using hr_abs
          dsimp only
          rw [bivariateStdGaussianPDF_of_abs_lt_one hr_abs,
            bivariateStdGaussianPDF_of_abs_lt_one hr_neg_abs]
        refine ContinuousOn.congr (fun r hr ↦ ?_) h_eq
        rw [uIcc_of_le hr0] at hr
        have hs2 : 0 < 1 - r ^ 2 :=
          one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hlt'⟩)
        have hs2' : 0 < 1 - (-r) ^ 2 := by simpa using hs2
        have h1 : 2 * (1 - r ^ 2) ≠ 0 := by linarith
        have h2 : 2 * π * √(1 - r ^ 2) ≠ 0 := by positivity
        have h3 : 2 * (1 - (-r) ^ 2) ≠ 0 := by linarith
        have h4 : 2 * π * √(1 - (-r) ^ 2) ≠ 0 := by positivity
        exact (by fun_prop (disch := assumption) : ContinuousAt (fun s : ℝ ↦
          (2 * π * √(1 - s ^ 2))⁻¹ *
            Real.exp (-((-t) ^ 2 - 2 * s * (-t) * (-t) + (-t) ^ 2) / (2 * (1 - s ^ 2))) -
            (2 * π * √(1 - (-s) ^ 2))⁻¹ *
            Real.exp (-((-t) ^ 2 - 2 * (-s) * (-t) * (-t) + (-t) ^ 2) /
              (2 * (1 - (-s) ^ 2)))) r).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable fun r hr ↦ ?_
        rw [uIcc_of_le hr0] at hr
        have hs2 : 0 < 1 - r ^ 2 :=
          one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hlt'⟩)
        have hne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
        exact (by fun_prop (disch := assumption) : ContinuousAt (fun s : ℝ ↦
          (2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * (√(1 - s ^ 2))⁻¹) r).continuousWithinAt
    have h_arcsin_int : ∫ r in (0 : ℝ)..|ρ|, (√(1 - r ^ 2))⁻¹ = Real.arcsin |ρ| := by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) |ρ|, HasDerivAt Real.arcsin (√(1 - r ^ 2))⁻¹ r := by
        intro r hr
        rw [uIcc_of_le hr0] at hr
        have hne1 : r ≠ -1 := by linarith [hr.1]
        have hne2 : r ≠ 1 := (hr.2.trans_lt hlt').ne
        simpa [one_div] using hasDerivAt_arcsin hne1 hne2
      have hcont : ContinuousOn (fun r : ℝ ↦ (√(1 - r ^ 2))⁻¹) (uIcc 0 |ρ|) := by
        intro r hr
        rw [uIcc_of_le hr0] at hr
        have hs2 : 0 < 1 - r ^ 2 :=
          one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], hr.2.trans_lt hlt'⟩)
        have hne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs2).ne'
        exact (by fun_prop (disch := assumption) : ContinuousAt
          (fun s : ℝ ↦ (√(1 - s ^ 2))⁻¹) r).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.arcsin_zero, sub_zero]
    have h_arcsin_le : Real.arcsin |ρ| ≤ (π / 2) * |ρ| := by
      have hsin := Real.mul_le_sin (Real.arcsin_nonneg.mpr hr0) (Real.arcsin_le_pi_div_two |ρ|)
      rw [Real.sin_arcsin (by linarith) hlt'.le] at hsin
      have hpi : 0 < π := Real.pi_pos
      calc
        Real.arcsin |ρ| = (π / 2) * ((2 / π) * Real.arcsin |ρ|) := by
          field_simp [hpi.ne']
        _ ≤ (π / 2) * |ρ| := mul_le_mul_of_nonneg_left hsin (by positivity)
    calc
      2 * ∫ r in (0 : ℝ)..|ρ|,
          (bivariateStdGaussianPDF (-t) (-t) r - bivariateStdGaussianPDF (-t) (-t) (-r))
          ≤ 2 * ∫ r in (0 : ℝ)..|ρ|, (2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * (√(1 - r ^ 2))⁻¹ := by
        gcongr
      _ = 2 * ((2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * Real.arcsin |ρ|) := by
        rw [intervalIntegral.integral_const_mul, h_arcsin_int]
      _ ≤ 2 * ((2 * π)⁻¹ * Real.exp (-t ^ 2 / 2) * ((π / 2) * |ρ|)) := by
        gcongr
      _ = (1 / 2) * (|ρ| * Real.exp (-t ^ 2 / 2)) := by
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      _ ≤ |ρ| * Real.exp (-t ^ 2 / 2) := by
        have hnonneg : 0 ≤ |ρ| * Real.exp (-t ^ 2 / 2) := by positivity
        linarith

/-- **Multivariate Gaussian two-sided tail covariance bound**: for a centered multivariate normal
vector `W ~ N(0, S)` with positive-semidefinite covariance matrix `S` having unit diagonal
`S k k = 1`, for all `i j` and `0 ≤ t`,
`cov[1{t < |W i|}, 1{t < |W j|}; P] ≤ |S i j| * exp (-t ^ 2 / 2)`. -/
theorem cov_abs_gt_multivariateGaussian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    (hdiag : ∀ k, S k k = 1) (i j : ι) {t : ℝ} (ht : 0 ≤ t) :
    cov[fun ω ↦ Set.indicator {ω | t < |W ω i|} 1 ω,
      fun ω ↦ Set.indicator {ω | t < |W ω j|} 1 ω; P] ≤ |S i j| * Real.exp (-t ^ 2 / 2) := by
  have hi : 0 < S i i := by rw [hdiag i]; norm_num
  have hj : 0 < S j j := by rw [hdiag j]; norm_num
  have hpair_raw := hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj
  have hpair_eq : (fun ω ↦ ((W ω i - (0 : EuclideanSpace ℝ ι) i) / √(S i i),
      (W ω j - (0 : EuclideanSpace ℝ ι) j) / √(S j j))) = fun ω ↦ (W ω i, W ω j) := by
    ext ω <;> simp [hdiag i, hdiag j]
  have hcorr_eq : S i j / (√(S i i) * √(S j j)) = S i j := by
    simp [hdiag i, hdiag j]
  have hρ : |S i j| ≤ 1 := by
    simpa [hcorr_eq] using abs_corr_le_one_of_posSemidef hS i j hi hj
  rw [hpair_eq, hcorr_eq] at hpair_raw
  let g₁ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < |z.1|} 1 z
  let g₂ : ℝ × ℝ → ℝ := fun z ↦ Set.indicator {z | t < |z.2|} 1 z
  have hg₁ : AEStronglyMeasurable g₁ (P.map (fun ω ↦ (W ω i, W ω j))) :=
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst))
      ).aestronglyMeasurable
  have hg₂ : AEStronglyMeasurable g₂ (P.map (fun ω ↦ (W ω i, W ω j))) :=
    (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
      ).aestronglyMeasurable
  have hc := covariance_map_fun hg₁ hg₂ hpair_raw.aemeasurable
  rw [hpair_raw.map_eq] at hc
  have hcov_eq :
      cov[fun ω ↦ Set.indicator {ω | t < |W ω i|} 1 ω,
          fun ω ↦ Set.indicator {ω | t < |W ω j|} 1 ω; P] =
        cov[g₁, g₂; bivariateStdNormal (S i j)] := by
    rw [hc]
    congr 1
  rw [hcov_eq]
  exact cov_abs_gt_bivariateStdNormal_le hρ ht

end LiShao

end ProbabilityTheory
