module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Smooth
public import TauCeti.Probability.Distributions.SkewNormal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Standard Gaussian Tail Calculus, Inverse Mills Ratio, and Extended Skew-Normal Laws

Standard Gaussian density `stdGaussianPDF`, CDF `stdGaussianCDF`, tail integral
`gaussianTailIntegral`, Sampford's 1-Lipschitz bound on `inverseMillsRatio`, one-sided truncated
Gaussian first moments, Azzalini's extended skew-normal density `extendedSkewNormalPDF` (bridged to
`TauCeti.Probability.skewNormalPDFReal`) and measure `extendedSkewNormalMeasure`, weak Dirac limits,
and bivariate Gaussian hidden truncation.

## Main declarations

- `ProbabilityTheory.stdGaussianPDF`, `stdGaussianCDF`, `gaussianTailIntegral`: Gaussian density,
  CDF, and unnormalized lower tail integral with derivative, analyticity, symmetry, and limits.
- `ProbabilityTheory.inverseMillsRatio`, `add_inverseMillsRatio_pos`,
  `inverseMillsRatio_mul_add_lt_one`, `lipschitzWith_one_inverseMillsRatio`: $r(x) = \phi/\Phi$,
  positivity of $x + r(x)$, Sampford's bound $r(x)(x + r(x)) < 1$, and global 1-Lipschitzness.
- `ProbabilityTheory.setIntegral_id_mul_gaussianPDFReal_Iic`,
  `setIntegral_id_mul_gaussianPDFReal_Ioi`: one-sided truncated Gaussian first moments.
- `ProbabilityTheory.extendedSkewNormalPDF`, `extendedSkewNormalPDF_zero_tau`,
  `integral_extendedSkewNormalPDF_eq_one`, `extendedSkewNormalMeasure`,
  `isProbabilityMeasure_extendedSkewNormalMeasure`, `tendsto_integral_extendedSkewNormalPDF_mul`,
  `bivariateGaussian_hiddenTruncation_density`: Azzalini extended skew-normal laws and limits.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### Standard Gaussian PDF, CDF, and lower tail integral -/

/-- Standard Gaussian probability density function $\phi(x) = (2\pi)^{-1/2} e^{-x^2/2}$. -/
def stdGaussianPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Definitional formula for `ProbabilityTheory.stdGaussianPDF`. -/
theorem stdGaussianPDF_def (x : ℝ) :
    stdGaussianPDF x = gaussianPDFReal 0 1 x :=
  rfl

/-- Explicit exponential formula for `ProbabilityTheory.stdGaussianPDF`. -/
theorem stdGaussianPDF_eq (x : ℝ) :
    stdGaussianPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdGaussianPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one,
    show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]

/-- Value of the standard Gaussian density at the origin. -/
@[simp, grind =]
theorem stdGaussianPDF_zero : stdGaussianPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdGaussianPDF_eq]
  simp

/-- Evenness of the standard Gaussian density. -/
@[simp]
theorem stdGaussianPDF_neg (x : ℝ) : stdGaussianPDF (-x) = stdGaussianPDF x := by
  rw [stdGaussianPDF_def, stdGaussianPDF_def, TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- The standard Gaussian density is strictly positive everywhere. -/
theorem stdGaussianPDF_pos (x : ℝ) : 0 < stdGaussianPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard Gaussian density is nonnegative everywhere. -/
theorem stdGaussianPDF_nonneg (x : ℝ) : 0 ≤ stdGaussianPDF x :=
  (stdGaussianPDF_pos x).le

/-- The standard Gaussian density is nowhere zero on $\mathbb{R}$. -/
theorem stdGaussianPDF_ne_zero (x : ℝ) : stdGaussianPDF x ≠ 0 :=
  (stdGaussianPDF_pos x).ne'

/-- Measurability of `ProbabilityTheory.stdGaussianPDF`. -/
@[fun_prop]
theorem measurable_stdGaussianPDF : Measurable stdGaussianPDF := by
  rw [funext stdGaussianPDF_def]
  exact measurable_gaussianPDFReal 0 1

/-- Lebesgue integrability of `ProbabilityTheory.stdGaussianPDF`. -/
@[fun_prop]
theorem integrable_stdGaussianPDF : Integrable stdGaussianPDF := by
  rw [funext stdGaussianPDF_def]
  exact integrable_gaussianPDFReal 0 1

/-- Total integral of `ProbabilityTheory.stdGaussianPDF` over $\mathbb{R}$ equals $1$. -/
theorem integral_stdGaussianPDF : ∫ x, stdGaussianPDF x = 1 := by
  rw [funext stdGaussianPDF_def]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- `ProbabilityTheory.stdGaussianPDF` has derivative $-x\,\phi(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt stdGaussianPDF (-x * stdGaussianPDF x) x := by
  rw [show stdGaussianPDF = gaussianPDFReal 0 1 from funext stdGaussianPDF_def]
  simpa only [sub_zero, NNReal.coe_one, div_one] using
    TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x

/-- Pointwise `deriv` formula for `ProbabilityTheory.stdGaussianPDF`. -/
@[simp]
theorem deriv_stdGaussianPDF (x : ℝ) :
    deriv stdGaussianPDF x = -x * stdGaussianPDF x :=
  (hasDerivAt_stdGaussianPDF x).deriv

/-- Differentiability of `ProbabilityTheory.stdGaussianPDF`. -/
theorem differentiable_stdGaussianPDF : Differentiable ℝ stdGaussianPDF :=
  fun x ↦ (hasDerivAt_stdGaussianPDF x).differentiableAt

/-- Analyticity and $C^n$ regularity of `ProbabilityTheory.stdGaussianPDF` for all
$n \in \mathbb{N}_\infty^\omega$. -/
@[fun_prop]
theorem contDiff_stdGaussianPDF {n : WithTop ℕ∞} : ContDiff ℝ n stdGaussianPDF := by
  rw [funext stdGaussianPDF_def]
  exact TauCeti.Probability.contDiff_gaussianPDFReal 0 1

/-- Continuity of `ProbabilityTheory.stdGaussianPDF`. -/
@[fun_prop]
theorem continuous_stdGaussianPDF : Continuous stdGaussianPDF :=
  differentiable_stdGaussianPDF.continuous

private theorem tendsto_mul_stdGaussianPDF_atBot :
    Tendsto (fun x : ℝ ↦ x * stdGaussianPDF x) atBot (𝓝 0) := by
  rw [show (fun x : ℝ ↦ x * stdGaussianPDF x) = fun x ↦ x * gaussianPDFReal 0 1 x from rfl]
  exact TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atBot_le_cocompact

private theorem tendsto_stdGaussianPDF_atBot :
    Tendsto stdGaussianPDF atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [norm_zero] using tendsto_mul_stdGaussianPDF_atBot.norm)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have h1 : 1 ≤ |x| := by
    rw [abs_of_neg (by linarith)]
    linarith
  rw [Real.norm_of_nonneg (stdGaussianPDF_nonneg x), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (stdGaussianPDF_nonneg x)]
  exact le_mul_of_one_le_left (stdGaussianPDF_nonneg x) h1

/-- Standard Gaussian cumulative distribution function
$\Phi(x) = \mathbb{P}_{Z \sim \mathcal{N}(0,1)}(Z \le x)$. -/
def stdGaussianCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

/-- Definitional formula for `ProbabilityTheory.stdGaussianCDF`. -/
theorem stdGaussianCDF_def (x : ℝ) :
    stdGaussianCDF x = ProbabilityTheory.cdf (gaussianReal 0 1) x :=
  rfl

/-- Error-function formula $\Phi(x) = (1 + \mathrm{erf}(x / \sqrt{2})) / 2$ for the standard
Gaussian cumulative distribution function. -/
theorem stdGaussianCDF_eq_one_add_erf_div_two (x : ℝ) :
    stdGaussianCDF x = (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  rw [stdGaussianCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one]

/-- Improper-integral formula $\Phi(x) = \int_{-\infty}^x \phi(s)\,ds$. -/
theorem stdGaussianCDF_eq_integral_Iic (x : ℝ) :
    stdGaussianCDF x = ∫ s in Set.Iic x, stdGaussianPDF s := by
  rw [stdGaussianCDF_def, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun s _ ↦
      gaussianPDFReal_nonneg 0 1 s)]
  rfl

/-- Strict positivity of `ProbabilityTheory.stdGaussianCDF`. -/
theorem stdGaussianCDF_pos (x : ℝ) : 0 < stdGaussianCDF x := by
  rw [stdGaussianCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Nonnegativity of `ProbabilityTheory.stdGaussianCDF`. -/
theorem stdGaussianCDF_nonneg (x : ℝ) : 0 ≤ stdGaussianCDF x :=
  (stdGaussianCDF_pos x).le

/-- `ProbabilityTheory.stdGaussianCDF` is nowhere zero on $\mathbb{R}$. -/
theorem stdGaussianCDF_ne_zero (x : ℝ) : stdGaussianCDF x ≠ 0 :=
  (stdGaussianCDF_pos x).ne'

/-- Strict upper bound `stdGaussianCDF x < 1` on $\mathbb{R}$. -/
theorem stdGaussianCDF_lt_one (x : ℝ) : stdGaussianCDF x < 1 := by
  rw [stdGaussianCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Non-strict upper bound `stdGaussianCDF x ≤ 1` on $\mathbb{R}$. -/
theorem stdGaussianCDF_le_one (x : ℝ) : stdGaussianCDF x ≤ 1 :=
  (stdGaussianCDF_lt_one x).le

/-- Strict monotonicity of `ProbabilityTheory.stdGaussianCDF` on $\mathbb{R}$. -/
theorem strictMono_stdGaussianCDF : StrictMono stdGaussianCDF := by
  intro x y hxy
  rw [stdGaussianCDF_def, stdGaussianCDF_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy

/-- Monotonicity of `ProbabilityTheory.stdGaussianCDF` on $\mathbb{R}$. -/
theorem monotone_stdGaussianCDF : Monotone stdGaussianCDF :=
  strictMono_stdGaussianCDF.monotone

/-- Reflection identity $\Phi(-x) = 1 - \Phi(x)$ for the standard Gaussian CDF. -/
theorem stdGaussianCDF_neg (x : ℝ) : stdGaussianCDF (-x) = 1 - stdGaussianCDF x := by
  rw [stdGaussianCDF_def, stdGaussianCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Complementary sum $\Phi(x) + \Phi(-x) = 1$ for the standard Gaussian CDF. -/
theorem stdGaussianCDF_add_neg (x : ℝ) : stdGaussianCDF x + stdGaussianCDF (-x) = 1 := by
  rw [stdGaussianCDF_neg]
  ring

/-- Value of the standard Gaussian CDF at the origin: $\Phi(0) = 1 / 2$. -/
@[simp, grind =]
theorem stdGaussianCDF_zero : stdGaussianCDF 0 = 1 / 2 := by
  rw [stdGaussianCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- `ProbabilityTheory.stdGaussianCDF` has derivative `stdGaussianPDF x` at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_stdGaussianCDF (x : ℝ) :
    HasDerivAt stdGaussianCDF (stdGaussianPDF x) x := by
  rw [funext stdGaussianCDF_def, stdGaussianPDF_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Pointwise `deriv` formula for `ProbabilityTheory.stdGaussianCDF`. -/
@[simp]
theorem deriv_stdGaussianCDF (x : ℝ) : deriv stdGaussianCDF x = stdGaussianPDF x :=
  (hasDerivAt_stdGaussianCDF x).deriv

/-- Differentiability of `ProbabilityTheory.stdGaussianCDF`. -/
theorem differentiable_stdGaussianCDF : Differentiable ℝ stdGaussianCDF :=
  fun x ↦ (hasDerivAt_stdGaussianCDF x).differentiableAt

private theorem differentiable_complexGaussianUnitIntegral :
    Differentiable ℂ (fun z : ℂ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-(z * u) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z u ↦ -(2 * z * (u : ℂ) ^ 2) * Complex.exp (-(z * u) ^ 2)
  let B : ℝ := 2 * (‖z₀‖ + 1) * Real.exp ((‖z₀‖ + 1) ^ 2)
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine Eventually.of_forall fun z ↦ ?_
    exact (by fun_prop : Continuous fun u : ℝ ↦ F z u).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ F z₀ u).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun u : ℝ ↦ F' z₀ u).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z u‖ ≤ B := by
    refine ae_of_all _ fun u hu z hz ↦ ?_
    have hu01 : u ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le (zero_le_one' ℝ)] using hu
    have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu01.1.le]
      exact hu01.2
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc
        ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hzu : ‖z * u‖ ≤ ‖z₀‖ + 1 := by
      rw [norm_mul]
      calc
        ‖z‖ * ‖(u : ℂ)‖ ≤ (‖z₀‖ + 1) * 1 :=
          mul_le_mul hz_norm hu_norm (norm_nonneg _) (by positivity)
        _ = ‖z₀‖ + 1 := mul_one _
    have hexp : ‖Complex.exp (-(z * u) ^ 2)‖ ≤ Real.exp ((‖z₀‖ + 1) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc
        (-(z * u) ^ 2).re ≤ ‖-(z * u) ^ 2‖ := Complex.re_le_norm _
        _ = ‖z * u‖ ^ 2 := by rw [norm_neg, norm_pow]
        _ ≤ (‖z₀‖ + 1) ^ 2 := by nlinarith [norm_nonneg (z * u)]
    have hcoeff : ‖-(2 * z * (u : ℂ) ^ 2)‖ ≤ 2 * (‖z₀‖ + 1) := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_neg, norm_mul, norm_mul, h2, norm_pow]
      have hu2 : ‖(u : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : ℂ)]
      calc
        2 * ‖z‖ * ‖(u : ℂ)‖ ^ 2 ≤ 2 * (‖z₀‖ + 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_norm (by norm_num)) hu2 (by positivity)
            (by positivity)
        _ = 2 * (‖z₀‖ + 1) := mul_one _
    rw [show F' z u = -(2 * z * (u : ℂ) ^ 2) * Complex.exp (-(z * u) ^ 2) from rfl, norm_mul]
    exact mul_le_mul hcoeff hexp (norm_nonneg _) (by positivity)
  have hdiff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w u) (F' z u) z := by
    refine ae_of_all _ fun u _ z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ)) ^ 2) (-(2 * z * (u : ℂ) ^ 2)) z := by
      convert ((h1.pow 2).neg) using 1
      ring
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w * (u : ℂ)) ^ 2))
        (Complex.exp (-(z * (u : ℂ)) ^ 2) * -(2 * z * (u : ℂ) ^ 2)) z :=
      (Complex.hasDerivAt_exp (-(z * (u : ℂ)) ^ 2)).comp z h2
    simpa [F, F', mul_comm] using hexp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas hbound intervalIntegrable_const hdiff).2.differentiableAt

/-- Analyticity and $C^n$ regularity of `ProbabilityTheory.stdGaussianCDF` for all
$n \in \mathbb{N}_\infty^\omega$. -/
@[fun_prop]
theorem contDiff_stdGaussianCDF {n : WithTop ℕ∞} : ContDiff ℝ n stdGaussianCDF := by
  have hfun : stdGaussianCDF = fun x : ℝ ↦
      (1 + (2 / Real.sqrt Real.pi) * ((x * (Real.sqrt 2)⁻¹) *
        (∫ u in (0 : ℝ)..1,
          Complex.exp (-((x * (Real.sqrt 2)⁻¹ : ℝ) * u : ℂ) ^ 2)).re)) * 2⁻¹ := by
    ext x
    set y : ℝ := x * (Real.sqrt 2)⁻¹
    have hcomp :
        (∫ u in (0 : ℝ)..1, Complex.exp (-((y : ℂ) * u) ^ 2)).re =
          ∫ u in (0 : ℝ)..1, Real.exp (-(y * u) ^ 2) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-((y : ℂ) * u) ^ 2)).intervalIntegrable
          0 1)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hscale :
        y * ∫ u in (0 : ℝ)..1, Real.exp (-(y * u) ^ 2) =
          ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) := by
      by_cases hy : y = 0
      · simp [hy]
      · have hmul := intervalIntegral.smul_integral_comp_mul_left
          (fun t : ℝ ↦ Real.exp (-t ^ 2)) y (a := 0) (b := 1)
        simpa [smul_eq_mul, mul_zero, mul_one] using hmul
    rw [stdGaussianCDF_eq_one_add_erf_div_two, TauCeti.Real.erf_def, hcomp, hscale]
    dsimp only [y]
    rw [div_eq_mul_inv x (Real.sqrt 2)]
    ring
  have hG : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2)) univ := by
    intro z _
    exact differentiable_complexGaussianUnitIntegral.analyticAt z
  have hre : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ (∫ u in (0 : ℝ)..1, Complex.exp (-((t : ℂ) * u) ^ 2)).re) univ := by
    intro t _
    have h1 : AnalyticAt ℝ
        (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (-((s : ℂ) * u) ^ 2)) t :=
      ((hG (t : ℂ) (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
        ((contDiff_omega_iff_analyticOnNhd.mp Complex.ofRealCLM.contDiff) t (mem_univ _))
    exact ((contDiff_omega_iff_analyticOnNhd.mp Complex.reCLM.contDiff) _ (mem_univ _)).comp h1
  have hcdf_an : AnalyticOnNhd ℝ stdGaussianCDF univ := by
    rw [hfun]
    intro x _
    have hy : AnalyticAt ℝ (fun t : ℝ ↦ t * (Real.sqrt 2)⁻¹) x :=
      analyticAt_id.mul analyticAt_const
    have hcomp_an : AnalyticAt ℝ
        (fun t : ℝ ↦
          (∫ u in (0 : ℝ)..1,
            Complex.exp (-(((t * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u) ^ 2)).re) x :=
      AnalyticAt.comp
        (g := fun s : ℝ ↦ (∫ u in (0 : ℝ)..1, Complex.exp (-((s : ℂ) * u) ^ 2)).re)
        (hre (x * (Real.sqrt 2)⁻¹) (mem_univ _)) hy
    exact (analyticAt_const.add (analyticAt_const.mul (hy.mul hcomp_an))).mul analyticAt_const
  exact (contDiff_omega_iff_analyticOnNhd.mpr hcdf_an).of_le le_top

/-- Continuity of `ProbabilityTheory.stdGaussianCDF`. -/
@[fun_prop]
theorem continuous_stdGaussianCDF : Continuous stdGaussianCDF :=
  differentiable_stdGaussianCDF.continuous

/-- Measurability of `ProbabilityTheory.stdGaussianCDF`. -/
@[fun_prop]
theorem measurable_stdGaussianCDF : Measurable stdGaussianCDF :=
  continuous_stdGaussianCDF.measurable

/-- The standard Gaussian CDF tends to $1$ at $+\infty$. -/
theorem tendsto_stdGaussianCDF_atTop :
    Tendsto stdGaussianCDF atTop (𝓝 1) := by
  rw [funext stdGaussianCDF_def]
  exact tendsto_cdf_atTop (gaussianReal 0 1)

/-- The standard Gaussian CDF tends to $0$ at $-\infty$. -/
theorem tendsto_stdGaussianCDF_atBot :
    Tendsto stdGaussianCDF atBot (𝓝 0) := by
  rw [funext stdGaussianCDF_def]
  exact tendsto_cdf_atBot (gaussianReal 0 1)

/-- Unnormalized standard Gaussian lower tail integral
$\int_{-\infty}^x e^{-s^2 / 2}\,ds$. -/
def gaussianTailIntegral (x : ℝ) : ℝ :=
  ∫ s in Set.Iic x, Real.exp (-s ^ 2 / 2)

/-- Definitional formula for `ProbabilityTheory.gaussianTailIntegral`. -/
theorem gaussianTailIntegral_def (x : ℝ) :
    gaussianTailIntegral x = ∫ s in Set.Iic x, Real.exp (-s ^ 2 / 2) :=
  rfl

/-- Bridge identity relating `gaussianTailIntegral` to `stdGaussianCDF`:
$\int_{-\infty}^x e^{-s^2 / 2}\,ds = \sqrt{2\pi}\,\Phi(x)$. -/
theorem gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF (x : ℝ) :
    gaussianTailIntegral x = Real.sqrt (2 * Real.pi) * stdGaussianCDF x := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hcdf : stdGaussianCDF x = (Real.sqrt (2 * Real.pi))⁻¹ * gaussianTailIntegral x := by
    rw [stdGaussianCDF_eq_integral_Iic, gaussianTailIntegral_def,
      show (fun s : ℝ ↦ stdGaussianPDF s) =
        fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) from
        funext stdGaussianPDF_eq, integral_const_mul]
  rw [hcdf, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Strict positivity of `ProbabilityTheory.gaussianTailIntegral`. -/
theorem gaussianTailIntegral_pos (x : ℝ) : 0 < gaussianTailIntegral x := by
  rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (stdGaussianCDF_pos x)

/-- Nonnegativity of `ProbabilityTheory.gaussianTailIntegral`. -/
theorem gaussianTailIntegral_nonneg (x : ℝ) : 0 ≤ gaussianTailIntegral x :=
  (gaussianTailIntegral_pos x).le

/-- `ProbabilityTheory.gaussianTailIntegral` is nowhere zero on $\mathbb{R}$. -/
theorem gaussianTailIntegral_ne_zero (x : ℝ) : gaussianTailIntegral x ≠ 0 :=
  (gaussianTailIntegral_pos x).ne'

/-- Strict upper bound `gaussianTailIntegral x < √(2 * π)` on $\mathbb{R}$. -/
theorem gaussianTailIntegral_lt_sqrt_two_pi (x : ℝ) :
    gaussianTailIntegral x < Real.sqrt (2 * Real.pi) := by
  rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  exact (mul_lt_mul_of_pos_left (stdGaussianCDF_lt_one x)
    (Real.sqrt_pos.mpr (by positivity))).trans_eq (mul_one _)

/-- Complementary reflection sum for `ProbabilityTheory.gaussianTailIntegral`:
$\int_{-\infty}^{-x} e^{-s^2/2}\,ds + \int_{-\infty}^x e^{-s^2/2}\,ds = \sqrt{2\pi}$. -/
theorem gaussianTailIntegral_neg_add (x : ℝ) :
    gaussianTailIntegral (-x) + gaussianTailIntegral x = Real.sqrt (2 * Real.pi) := by
  simp only [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  rw [← mul_add, stdGaussianCDF_neg]
  ring

/-- Value of `ProbabilityTheory.gaussianTailIntegral` at the origin: $\sqrt{\pi / 2}$. -/
@[simp, grind =]
theorem gaussianTailIntegral_zero : gaussianTailIntegral 0 = Real.sqrt (Real.pi / 2) := by
  rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF, stdGaussianCDF_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le, mul_one_div,
    div_eq_div_iff two_ne_zero hs2, mul_right_comm, ← pow_two, Real.sq_sqrt zero_le_two]
  ring

/-- `ProbabilityTheory.gaussianTailIntegral` has derivative $e^{-x^2 / 2}$ at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianTailIntegral (x : ℝ) :
    HasDerivAt gaussianTailIntegral (Real.exp (-x ^ 2 / 2)) x := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [funext gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  refine ((hasDerivAt_stdGaussianCDF x).const_mul (Real.sqrt (2 * Real.pi))).congr_deriv ?_
  rw [stdGaussianPDF_eq, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Pointwise `deriv` formula for `ProbabilityTheory.gaussianTailIntegral`. -/
@[simp]
theorem deriv_gaussianTailIntegral (x : ℝ) :
    deriv gaussianTailIntegral x = Real.exp (-x ^ 2 / 2) :=
  (hasDerivAt_gaussianTailIntegral x).deriv

/-- Differentiability of `ProbabilityTheory.gaussianTailIntegral`. -/
theorem differentiable_gaussianTailIntegral : Differentiable ℝ gaussianTailIntegral :=
  fun x ↦ (hasDerivAt_gaussianTailIntegral x).differentiableAt

/-- Continuity of `ProbabilityTheory.gaussianTailIntegral`. -/
@[fun_prop]
theorem continuous_gaussianTailIntegral : Continuous gaussianTailIntegral :=
  differentiable_gaussianTailIntegral.continuous

/-- Analyticity and $C^n$ regularity of `ProbabilityTheory.gaussianTailIntegral`. -/
@[fun_prop]
theorem contDiff_gaussianTailIntegral {n : WithTop ℕ∞} :
    ContDiff ℝ n gaussianTailIntegral := by
  rw [funext gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  exact contDiff_const.mul contDiff_stdGaussianCDF

/-- Strict monotonicity of `ProbabilityTheory.gaussianTailIntegral`. -/
theorem strictMono_gaussianTailIntegral : StrictMono gaussianTailIntegral :=
  strictMono_of_hasDerivAt_pos hasDerivAt_gaussianTailIntegral fun _ ↦ Real.exp_pos _

/-! ### Inverse Mills ratio and Sampford's global Lipschitz bound -/

/-- The inverse Mills ratio $r(x) = \phi(x) / \Phi(x)$ of the standard Gaussian law. -/
def inverseMillsRatio (x : ℝ) : ℝ :=
  stdGaussianPDF x / stdGaussianCDF x

/-- Definitional formula for `ProbabilityTheory.inverseMillsRatio`. -/
theorem inverseMillsRatio_def (x : ℝ) :
    inverseMillsRatio x = stdGaussianPDF x / stdGaussianCDF x :=
  rfl

/-- Unnormalized integral ratio representation
$r(x) = e^{-x^2/2} / \int_{-\infty}^x e^{-s^2/2}\,ds$. -/
theorem inverseMillsRatio_eq_exp_div_gaussianTailIntegral (x : ℝ) :
    inverseMillsRatio x = Real.exp (-x ^ 2 / 2) / gaussianTailIntegral x := by
  have hc_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [inverseMillsRatio_def, stdGaussianPDF_eq,
    gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  field_simp [hc_ne, stdGaussianCDF_ne_zero x]

/-- Strict positivity of `ProbabilityTheory.inverseMillsRatio` everywhere on $\mathbb{R}$. -/
theorem inverseMillsRatio_pos (x : ℝ) : 0 < inverseMillsRatio x :=
  div_pos (stdGaussianPDF_pos x) (stdGaussianCDF_pos x)

/-- Nonnegativity of `ProbabilityTheory.inverseMillsRatio`. -/
theorem inverseMillsRatio_nonneg (x : ℝ) : 0 ≤ inverseMillsRatio x :=
  (inverseMillsRatio_pos x).le

/-- `ProbabilityTheory.inverseMillsRatio` is nowhere zero on $\mathbb{R}$. -/
theorem inverseMillsRatio_ne_zero (x : ℝ) : inverseMillsRatio x ≠ 0 :=
  (inverseMillsRatio_pos x).ne'

/-- Value of `ProbabilityTheory.inverseMillsRatio` at the origin: $\sqrt{2 / \pi}$. -/
@[simp, grind =]
theorem inverseMillsRatio_zero : inverseMillsRatio 0 = Real.sqrt (2 / Real.pi) := by
  rw [inverseMillsRatio_def, stdGaussianPDF_zero, stdGaussianCDF_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  field_simp [hs2, hspi]
  exact (Real.sq_sqrt zero_le_two).symm

/-- Derivative of `ProbabilityTheory.inverseMillsRatio`:
$r'(x) = -r(x) (x + r(x))$ for every $x \in \mathbb{R}$. -/
theorem hasDerivAt_inverseMillsRatio (x : ℝ) :
    HasDerivAt inverseMillsRatio (-inverseMillsRatio x * (x + inverseMillsRatio x)) x := by
  have hcdf_ne : stdGaussianCDF x ≠ 0 := stdGaussianCDF_ne_zero x
  rw [show inverseMillsRatio = fun t ↦ stdGaussianPDF t / stdGaussianCDF t from
    funext inverseMillsRatio_def]
  refine ((hasDerivAt_stdGaussianPDF x).fun_div (hasDerivAt_stdGaussianCDF x) hcdf_ne).congr_deriv
    ?_
  dsimp only
  field_simp [hcdf_ne]
  ring

/-- Pointwise `deriv` formula for `ProbabilityTheory.inverseMillsRatio`. -/
@[simp]
theorem deriv_inverseMillsRatio (x : ℝ) :
    deriv inverseMillsRatio x = -inverseMillsRatio x * (x + inverseMillsRatio x) :=
  (hasDerivAt_inverseMillsRatio x).deriv

/-- Differentiability of `ProbabilityTheory.inverseMillsRatio`. -/
theorem differentiable_inverseMillsRatio : Differentiable ℝ inverseMillsRatio :=
  fun x ↦ (hasDerivAt_inverseMillsRatio x).differentiableAt

/-- Analyticity and $C^n$ regularity of `ProbabilityTheory.inverseMillsRatio` for all
$n \in \mathbb{N}_\infty^\omega$. -/
@[fun_prop]
theorem contDiff_inverseMillsRatio {n : WithTop ℕ∞} : ContDiff ℝ n inverseMillsRatio := by
  rw [funext inverseMillsRatio_def]
  exact contDiff_stdGaussianPDF.div contDiff_stdGaussianCDF stdGaussianCDF_ne_zero

/-- Continuity of `ProbabilityTheory.inverseMillsRatio`. -/
@[fun_prop]
theorem continuous_inverseMillsRatio : Continuous inverseMillsRatio :=
  differentiable_inverseMillsRatio.continuous

private theorem integrable_mul_stdGaussianPDF :
    Integrable (fun s : ℝ ↦ s * stdGaussianPDF s) := by
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hid : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    habs.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hid
  exact hsmul.congr (ae_of_all _ fun s ↦ by simp [stdGaussianPDF_def, smul_eq_mul, mul_comm])

private theorem integrable_sq_mul_stdGaussianPDF :
    Integrable (fun s : ℝ ↦ s ^ 2 * stdGaussianPDF s) := by
  have hsq : Integrable (fun s : ℝ ↦ s ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hsq
  exact hsmul.congr (ae_of_all _ fun s ↦ by simp [stdGaussianPDF_def, smul_eq_mul, mul_comm])

/-- Lower-tail first moment of the standard Gaussian density:
$\int_{-\infty}^x s\,\phi(s)\,ds = -\phi(x)$. -/
theorem setIntegral_Iic_mul_stdGaussianPDF (x : ℝ) :
    ∫ s in Set.Iic x, s * stdGaussianPDF s = -stdGaussianPDF x := by
  have hd : ∀ s ∈ Set.Iic x,
      HasDerivAt (fun t ↦ -stdGaussianPDF t) (s * stdGaussianPDF s) s := fun s _ ↦ by
    convert (hasDerivAt_stdGaussianPDF s).neg using 1
    ring
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hd integrable_mul_stdGaussianPDF.integrableOn
    tendsto_stdGaussianPDF_atBot.neg

/-- Lower-tail second moment of the standard Gaussian density:
$\int_{-\infty}^x s^2\,\phi(s)\,ds = \Phi(x) - x\,\phi(x)$. -/
theorem setIntegral_Iic_sq_mul_stdGaussianPDF (x : ℝ) :
    ∫ s in Set.Iic x, s ^ 2 * stdGaussianPDF s = stdGaussianCDF x - x * stdGaussianPDF x := by
  have hd : ∀ s ∈ Set.Iic x,
      HasDerivAt (fun t ↦ -t * stdGaussianPDF t) ((s ^ 2 - 1) * stdGaussianPDF s) s := by
    intro s _
    convert ((hasDerivAt_id' s).fun_neg.mul (hasDerivAt_stdGaussianPDF s)).congr_deriv ?_
    ring
  have hint : Integrable (fun s : ℝ ↦ (s ^ 2 - 1) * stdGaussianPDF s) := by
    have heq : (fun s : ℝ ↦ (s ^ 2 - 1) * stdGaussianPDF s) =
        fun s ↦ s ^ 2 * stdGaussianPDF s - stdGaussianPDF s := funext fun _ ↦ by ring
    rw [heq]
    exact integrable_sq_mul_stdGaussianPDF.sub integrable_stdGaussianPDF
  have hlim : Tendsto (fun t : ℝ ↦ -t * stdGaussianPDF t) atBot (𝓝 0) := by
    simpa [neg_mul] using tendsto_mul_stdGaussianPDF_atBot.neg
  have hsub := integral_Iic_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim
  rw [sub_zero,
    show (fun s : ℝ ↦ (s ^ 2 - 1) * stdGaussianPDF s) =
      fun s ↦ s ^ 2 * stdGaussianPDF s - stdGaussianPDF s from funext fun _ ↦ by ring,
    integral_sub integrable_sq_mul_stdGaussianPDF.integrableOn
      integrable_stdGaussianPDF.integrableOn,
    ← stdGaussianCDF_eq_integral_Iic] at hsub
  linarith

private theorem setIntegral_Iic_mul_exp_neg_sq_div_two (x : ℝ) :
    ∫ s in Set.Iic x, s * Real.exp (-s ^ 2 / 2) = -Real.exp (-x ^ 2 / 2) := by
  have hc_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 := setIntegral_Iic_mul_stdGaussianPDF x
  rw [show (fun s : ℝ ↦ s * stdGaussianPDF s) =
      fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (s * Real.exp (-s ^ 2 / 2)) from
      funext fun s ↦ by rw [stdGaussianPDF_eq]; ring,
    integral_const_mul, stdGaussianPDF_eq] at h1
  exact mul_left_cancel₀ hc_ne (by linarith)

/-- Strict upper tail comparison for negative arguments $x < 0$:
$\int_{-\infty}^x e^{-s^2 / 2}\,ds < (-x)^{-1} e^{-x^2 / 2}$. -/
theorem gaussianTailIntegral_lt_neg_inv_mul_exp {x : ℝ} (hx : x < 0) :
    gaussianTailIntegral x < (-x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (Set.Iic x) := by
    have h1 := integrable_stdGaussianPDF.const_mul (Real.sqrt (2 * Real.pi))
    have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact (h1.congr (ae_of_all _ fun s ↦ by
      dsimp only
      rw [stdGaussianPDF_eq, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul])).integrableOn
  have hs_int : IntegrableOn (fun s : ℝ ↦ (s / x) * Real.exp (-s ^ 2 / 2)) (Set.Iic x) := by
    have h1 := integrable_mul_stdGaussianPDF.const_mul (Real.sqrt (2 * Real.pi) * x⁻¹)
    have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact (h1.congr (ae_of_all _ fun s ↦ by
      dsimp only
      rw [stdGaussianPDF_eq]
      field_simp [hc_pos.ne', hx.ne])).integrableOn
  have hle : ∀ s ∈ Set.Iic x,
      Real.exp (-s ^ 2 / 2) ≤ (s / x) * Real.exp (-s ^ 2 / 2) := by
    intro s hs
    have hdiv : 1 ≤ s / x := (one_le_div_of_neg hx).mpr hs
    exact le_mul_of_one_le_left (Real.exp_nonneg _) hdiv
  have hlt_sub :
      0 < ∫ s in Set.Iic x, ((s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2)) := by
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Set.Iic x)]
        fun s : ℝ ↦ (s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      exact sub_nonneg.mpr (hle s hs)
    have hIoo : Set.Ioo (x - 2) (x - 1) ⊆ Set.Iic x := fun s hs ↦ by
      rw [Set.mem_Ioo] at hs
      rw [Set.mem_Iic]
      linarith [hs.2]
    have hxpos : 0 < -x := neg_pos.mpr hx
    have hmin_pos :
        0 < (1 / (-x)) * Real.exp (-(x - 2) ^ 2 / 2) * volume.real (Set.Ioo (x - 2) (x - 1)) := by
      have hvol : volume.real (Set.Ioo (x - 2) (x - 1)) = 1 := by
        rw [Real.volume_real_Ioo]
        norm_num
      rw [hvol, mul_one]
      positivity
    have hstep :
        (1 / (-x)) * Real.exp (-(x - 2) ^ 2 / 2) * volume.real (Set.Ioo (x - 2) (x - 1)) ≤
          ∫ s in Set.Ioo (x - 2) (x - 1),
            ((s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2)) := by
      have hc : ∫ _ in Set.Ioo (x - 2) (x - 1),
          (1 / (-x)) * Real.exp (-(x - 2) ^ 2 / 2) =
          (1 / (-x)) * Real.exp (-(x - 2) ^ 2 / 2) * volume.real (Set.Ioo (x - 2) (x - 1)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((hs_int.sub hexp_int).mono_set hIoo) measurableSet_Ioo fun s hs ↦ ?_
      rw [Set.mem_Ioo] at hs
      have hsx : (s / x) - 1 = (x - s) / (-x) := by
        field_simp [hx.ne]
        ring
      have hs1 : 1 ≤ x - s := by linarith [hs.2]
      have hfrac : 1 / (-x) ≤ (x - s) / (-x) := div_le_div_of_nonneg_right hs1 hxpos.le
      have hexp_ge : Real.exp (-(x - 2) ^ 2 / 2) ≤ Real.exp (-s ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hs_neg : s < 0 := by linarith [hs.2, hx]
        have hs_ge : x - 2 < s := hs.1
        nlinarith [hs_neg, hs_ge]
      rw [show (s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2) =
        ((s / x) - 1) * Real.exp (-s ^ 2 / 2) by ring, hsx]
      exact mul_le_mul hfrac hexp_ge (Real.exp_nonneg _) (by positivity)
    have hmono :
        ∫ s in Set.Ioo (x - 2) (x - 1),
            ((s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2)) ≤
          ∫ s in Set.Iic x, ((s / x) * Real.exp (-s ^ 2 / 2) - Real.exp (-s ^ 2 / 2)) :=
      setIntegral_mono_set (hs_int.sub hexp_int) hdiff_nn hIoo.eventuallySubset
    exact hmin_pos.trans_le (hstep.trans hmono)
  have hrhs :
      ∫ s in Set.Iic x, (s / x) * Real.exp (-s ^ 2 / 2) = (-x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [show (fun s : ℝ ↦ (s / x) * Real.exp (-s ^ 2 / 2)) =
        fun s : ℝ ↦ x⁻¹ * (s * Real.exp (-s ^ 2 / 2)) from funext fun _ ↦ by ring,
      integral_const_mul, setIntegral_Iic_mul_exp_neg_sq_div_two]
    ring
  rw [integral_sub hs_int hexp_int, hrhs, ← gaussianTailIntegral_def] at hlt_sub
  linarith

/-- Global strict positivity $0 < x + r(x)$ for the inverse Mills ratio. -/
theorem add_inverseMillsRatio_pos (x : ℝ) : 0 < x + inverseMillsRatio x := by
  rcases le_or_gt 0 x with hx | hx
  · exact add_pos_of_nonneg_of_pos hx (inverseMillsRatio_pos x)
  · have hlt := gaussianTailIntegral_lt_neg_inv_mul_exp hx
    have hgt : -x < Real.exp (-x ^ 2 / 2) / gaussianTailIntegral x := by
      rw [lt_div_iff₀ (gaussianTailIntegral_pos x)]
      have hmul := mul_lt_mul_of_pos_left hlt (neg_pos.mpr hx)
      rw [← mul_assoc, mul_inv_cancel₀ (neg_pos.mpr hx).ne', one_mul] at hmul
      simpa only [mul_comm] using hmul
    rw [← inverseMillsRatio_eq_exp_div_gaussianTailIntegral] at hgt
    linarith

/-- Centered truncated second-moment identity on $(-\infty, x]$:
$\int_{-\infty}^x (s + r(x))^2 \phi(s)\,ds = \Phi(x)\,(1 - r(x)(x + r(x)))$. -/
theorem setIntegral_Iic_add_inverseMillsRatio_sq_mul_stdGaussianPDF (x : ℝ) :
    ∫ s in Set.Iic x, (s + inverseMillsRatio x) ^ 2 * stdGaussianPDF s =
      stdGaussianCDF x * (1 - inverseMillsRatio x * (x + inverseMillsRatio x)) := by
  set r : ℝ := inverseMillsRatio x
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * stdGaussianPDF s) (Set.Iic x) :=
    integrable_sq_mul_stdGaussianPDF.integrableOn
  have h2 : IntegrableOn (fun s : ℝ ↦ (2 * r) * (s * stdGaussianPDF s)) (Set.Iic x) :=
    (integrable_mul_stdGaussianPDF.const_mul (2 * r)).integrableOn
  have h3 : IntegrableOn (fun s : ℝ ↦ r ^ 2 * stdGaussianPDF s) (Set.Iic x) :=
    (integrable_stdGaussianPDF.const_mul (r ^ 2)).integrableOn
  have h12 : IntegrableOn
      (fun s : ℝ ↦ s ^ 2 * stdGaussianPDF s + (2 * r) * (s * stdGaussianPDF s)) (Set.Iic x) :=
    h1.add h2
  have hexpand :
      (fun s : ℝ ↦ (s + r) ^ 2 * stdGaussianPDF s) =
        fun s : ℝ ↦ s ^ 2 * stdGaussianPDF s + (2 * r) * (s * stdGaussianPDF s) +
          r ^ 2 * stdGaussianPDF s := by
    ext s
    ring
  rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, setIntegral_Iic_sq_mul_stdGaussianPDF, setIntegral_Iic_mul_stdGaussianPDF,
    ← stdGaussianCDF_eq_integral_Iic]
  have hr : stdGaussianPDF x = r * stdGaussianCDF x := by
    dsimp only [r]
    rw [inverseMillsRatio_def, div_mul_cancel₀ _ (stdGaussianCDF_ne_zero x)]
  rw [hr]
  ring

/-- **Sampford's inequality** in inverse Mills ratio form:
$r(x)(x + r(x)) < 1$ for every $x \in \mathbb{R}$. -/
theorem inverseMillsRatio_mul_add_lt_one (x : ℝ) :
    inverseMillsRatio x * (x + inverseMillsRatio x) < 1 := by
  set r : ℝ := inverseMillsRatio x
  set b : ℝ := min x (-r) - 1
  have hIoo : Set.Ioo (b - 1) b ⊆ Set.Iic x := fun s hs ↦ by
    rw [Set.mem_Ioo] at hs
    rw [Set.mem_Iic]
    have := min_le_left x (-r)
    linarith [hs.2]
  have hint : IntegrableOn (fun s : ℝ ↦ (s + r) ^ 2 * stdGaussianPDF s) (Set.Iic x) := by
    have h1 := integrable_sq_mul_stdGaussianPDF.integrableOn (s := Set.Iic x)
    have h2 := (integrable_mul_stdGaussianPDF.const_mul (2 * r)).integrableOn (s := Set.Iic x)
    have h3 := (integrable_stdGaussianPDF.const_mul (r ^ 2)).integrableOn (s := Set.Iic x)
    have heq : (fun s : ℝ ↦ (s + r) ^ 2 * stdGaussianPDF s) =
        fun s ↦ s ^ 2 * stdGaussianPDF s + (2 * r) * (s * stdGaussianPDF s) +
          r ^ 2 * stdGaussianPDF s := funext fun _ ↦ by ring
    rw [heq]
    exact (h1.add h2).add h3
  have hlb_pos : 0 < stdGaussianPDF (b - 1) * volume.real (Set.Ioo (b - 1) b) := by
    have hvol : volume.real (Set.Ioo (b - 1) b) = 1 := by
      rw [Real.volume_real_Ioo]
      norm_num
    rw [hvol, mul_one]
    exact stdGaussianPDF_pos _
  have hstep :
      stdGaussianPDF (b - 1) * volume.real (Set.Ioo (b - 1) b) ≤
        ∫ s in Set.Ioo (b - 1) b, (s + r) ^ 2 * stdGaussianPDF s := by
    have hc : ∫ _ in Set.Ioo (b - 1) b, stdGaussianPDF (b - 1) =
        stdGaussianPDF (b - 1) * volume.real (Set.Ioo (b - 1) b) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint.mono_set hIoo) measurableSet_Ioo fun s hs ↦ ?_
    rw [Set.mem_Ioo] at hs
    have hs_lt : s + r < -1 := by
      have := min_le_right x (-r)
      linarith [hs.2]
    have hsq : 1 ≤ (s + r) ^ 2 := by nlinarith
    have hpdf : stdGaussianPDF (b - 1) ≤ stdGaussianPDF s := by
      have hb_neg : b < 0 := by
        have := min_le_right x (-r)
        have hr_pos : 0 < r := inverseMillsRatio_pos x
        linarith
      have hsq_le : s ^ 2 ≤ (b - 1) ^ 2 := by nlinarith [hs.1, hs.2, hb_neg]
      rw [stdGaussianPDF_eq, stdGaussianPDF_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact calc
      stdGaussianPDF (b - 1) ≤ stdGaussianPDF s := hpdf
      _ = 1 * stdGaussianPDF s := (one_mul _).symm
      _ ≤ (s + r) ^ 2 * stdGaussianPDF s :=
        mul_le_mul_of_nonneg_right hsq (stdGaussianPDF_nonneg s)
  have hmono :
      ∫ s in Set.Ioo (b - 1) b, (s + r) ^ 2 * stdGaussianPDF s ≤
        ∫ s in Set.Iic x, (s + r) ^ 2 * stdGaussianPDF s :=
    setIntegral_mono_set hint
      (ae_of_all _ fun s ↦ mul_nonneg (sq_nonneg _) (stdGaussianPDF_nonneg s))
      hIoo.eventuallySubset
  have hpos_int : 0 < ∫ s in Set.Iic x, (s + r) ^ 2 * stdGaussianPDF s :=
    hlb_pos.trans_le (hstep.trans hmono)
  rw [setIntegral_Iic_add_inverseMillsRatio_sq_mul_stdGaussianPDF] at hpos_int
  have hcdf_pos : 0 < stdGaussianCDF x := stdGaussianCDF_pos x
  have hfac : 0 < 1 - r * (x + r) := by nlinarith
  linarith

/-- Strict lower bound `-1 < deriv inverseMillsRatio x` for every $x \in \mathbb{R}$. -/
theorem neg_one_lt_deriv_inverseMillsRatio (x : ℝ) : -1 < deriv inverseMillsRatio x := by
  rw [deriv_inverseMillsRatio]
  linarith [inverseMillsRatio_mul_add_lt_one x]

/-- Strict negativity `deriv inverseMillsRatio x < 0` for every $x \in \mathbb{R}$. -/
theorem deriv_inverseMillsRatio_neg (x : ℝ) : deriv inverseMillsRatio x < 0 := by
  rw [deriv_inverseMillsRatio, neg_mul, neg_lt_zero]
  exact mul_pos (inverseMillsRatio_pos x) (add_inverseMillsRatio_pos x)

/-- Open unit-interval enclosure `-1 < deriv inverseMillsRatio x ∧ deriv inverseMillsRatio x < 0`
for every $x \in \mathbb{R}$. -/
theorem deriv_inverseMillsRatio_mem_Ioo (x : ℝ) :
    -1 < deriv inverseMillsRatio x ∧ deriv inverseMillsRatio x < 0 :=
  ⟨neg_one_lt_deriv_inverseMillsRatio x, deriv_inverseMillsRatio_neg x⟩

/-- Strict decrease of `ProbabilityTheory.inverseMillsRatio` on $\mathbb{R}$. -/
theorem strictAnti_inverseMillsRatio : StrictAnti inverseMillsRatio := by
  have hmono : StrictMono (fun x ↦ -inverseMillsRatio x) :=
    strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_inverseMillsRatio x).neg) fun x ↦ by
      have hneg := deriv_inverseMillsRatio_neg x
      rw [deriv_inverseMillsRatio] at hneg
      linarith
  intro x y hxy
  exact neg_lt_neg_iff.mp (hmono hxy)

/-- Antitonicity of `ProbabilityTheory.inverseMillsRatio` on $\mathbb{R}$. -/
theorem antitone_inverseMillsRatio : Antitone inverseMillsRatio :=
  strictAnti_inverseMillsRatio.antitone

/-- **Sampford's global 1-Lipschitz bound**: `inverseMillsRatio` is 1-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_inverseMillsRatio : LipschitzWith 1 inverseMillsRatio := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_inverseMillsRatio fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_le]
  have h := deriv_inverseMillsRatio_mem_Ioo x
  exact ⟨h.1.le, h.2.le.trans zero_le_one⟩

/-- Pointwise 1-Lipschitz inequality $|r(x) - r(y)| \le |x - y|$ for `inverseMillsRatio`. -/
theorem abs_inverseMillsRatio_sub_le (x y : ℝ) :
    |inverseMillsRatio x - inverseMillsRatio y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_one_inverseMillsRatio.dist_le_mul x y

/-! ### Truncated Gaussian first moments -/

private theorem integrable_id_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal m v x) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    hv).mp hid
  exact hsmul.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])

private theorem tendsto_gaussianPDFReal_atBot (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) atBot (𝓝 0) := by
  have hv_pos : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hscale : Tendsto (fun x : ℝ ↦ (x - m) / Real.sqrt (v : ℝ)) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-m) tendsto_id).atBot_div_const hv_pos
  have hlim : Tendsto (fun x : ℝ ↦ stdGaussianPDF ((x - m) / Real.sqrt (v : ℝ)) / Real.sqrt (v : ℝ))
      atBot (𝓝 (0 / Real.sqrt (v : ℝ))) :=
    (tendsto_stdGaussianPDF_atBot.comp hscale).div_const _
  rw [zero_div] at hlim
  exact hlim.congr fun x ↦
    (TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v x).symm

private theorem tendsto_gaussianPDFReal_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) atTop (𝓝 0) := by
  have hcomp := (tendsto_gaussianPDFReal_atBot (-m) hv).comp tendsto_neg_atTop_atBot
  refine hcomp.congr fun x ↦ ?_
  simp only [Function.comp_apply, TauCeti.Probability.gaussianPDFReal_neg, neg_neg]

private theorem setIntegral_Iic_sub_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : ℝ) :
    ∫ x in Set.Iic a, (x - m) * gaussianPDFReal m v x = -(v : ℝ) * gaussianPDFReal m v a := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hd : ∀ x ∈ Set.Iic a,
      HasDerivAt (fun t ↦ -(v : ℝ) * gaussianPDFReal m v t)
        ((x - m) * gaussianPDFReal m v x) x := fun x _ ↦ by
    refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x).const_mul
      (-(v : ℝ))).congr_deriv ?_
    field_simp [hv_ne]
  have hint : Integrable (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) := by
    have heq : (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) =
        fun x ↦ x * gaussianPDFReal m v x - m * gaussianPDFReal m v x := funext fun _ ↦ by ring
    rw [heq]
    exact (integrable_id_mul_gaussianPDFReal m hv).sub
      ((integrable_gaussianPDFReal m v).const_mul m)
  have hlim : Tendsto (fun t : ℝ ↦ -(v : ℝ) * gaussianPDFReal m v t) atBot (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atBot m hv).const_mul (-(v : ℝ))
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim

/-- Lower one-sided truncated Gaussian first moment for positive variance `v ≠ 0`:
$\int_{-\infty}^a x\,\phi_{m,v}(x)\,dx = m\,\Phi_{m,v}(a) - \sqrt{v}\,\phi((a - m)/\sqrt{v})$. -/
theorem setIntegral_id_mul_gaussianPDFReal_Iic (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ x in Set.Iic a, x * gaussianPDFReal m v x =
      m * cdf (gaussianReal m v) a -
        Real.sqrt (v : ℝ) * stdGaussianPDF ((a - m) / Real.sqrt (v : ℝ)) := by
  have hv_pos : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have h1 := setIntegral_Iic_sub_mul_gaussianPDFReal m hv a
  have hsplit : (fun x : ℝ ↦ x * gaussianPDFReal m v x) =
      fun x ↦ (x - m) * gaussianPDFReal m v x + m * gaussianPDFReal m v x := funext fun _ ↦ by ring
  have hint1 : IntegrableOn (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) (Set.Iic a) := by
    have heq : (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) =
        fun x ↦ x * gaussianPDFReal m v x - m * gaussianPDFReal m v x := funext fun _ ↦ by ring
    rw [heq]
    exact ((integrable_id_mul_gaussianPDFReal m hv).sub
      ((integrable_gaussianPDFReal m v).const_mul m)).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ m * gaussianPDFReal m v x) (Set.Iic a) :=
    ((integrable_gaussianPDFReal m v).const_mul m).integrableOn
  have hmass : ∫ x in Set.Iic a, gaussianPDFReal m v x = cdf (gaussianReal m v) a := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
        gaussianPDFReal_nonneg m v x)]
  have hv_eq : (v : ℝ) * gaussianPDFReal m v a =
      Real.sqrt (v : ℝ) * stdGaussianPDF ((a - m) / Real.sqrt (v : ℝ)) := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v a, stdGaussianPDF_def]
    have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    field_simp [hv_pos.ne']
    rw [hsq]
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, hmass, h1, ← hv_eq]
  ring

/-- Upper one-sided truncated Gaussian first moment for positive variance `v ≠ 0`:
$\int_a^\infty x\,\phi_{m,v}(x)\,dx = m\,(1 - \Phi_{m,v}(a)) + \sqrt{v}\,\phi((a - m)/\sqrt{v})$. -/
theorem setIntegral_id_mul_gaussianPDFReal_Ioi (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ x in Set.Ioi a, x * gaussianPDFReal m v x =
      m * (1 - cdf (gaussianReal m v) a) +
        Real.sqrt (v : ℝ) * stdGaussianPDF ((a - m) / Real.sqrt (v : ℝ)) := by
  have hint := integrable_id_mul_gaussianPDFReal m hv
  have hsum := integral_add_compl (s := Set.Iic a) measurableSet_Iic hint
  have htot : ∫ x, x * gaussianPDFReal m v x = m := by
    rw [show (fun x : ℝ ↦ x * gaussianPDFReal m v x) =
        fun x ↦ gaussianPDFReal m v x • x from funext fun _ ↦ by simp [mul_comm],
      ← integral_gaussianReal_eq_integral_smul hv, integral_id_gaussianReal]
  rw [compl_Iic, htot, setIntegral_id_mul_gaussianPDFReal_Iic m hv a] at hsum
  linarith

/-- Lower one-sided truncated Gaussian conditional expectation for positive variance `v ≠ 0`:
$\mathbb{E}[X \mid X \le a] = m - \sqrt{v}\,r((a - m)/\sqrt{v})$. -/
theorem setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (∫ x in Set.Iic a, x * gaussianPDFReal m v x) / cdf (gaussianReal m v) a =
      m - Real.sqrt (v : ℝ) * inverseMillsRatio ((a - m) / Real.sqrt (v : ℝ)) := by
  have hcdf : cdf (gaussianReal m v) a = stdGaussianCDF ((a - m) / Real.sqrt (v : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv a, stdGaussianCDF_def]
  have hne : stdGaussianCDF ((a - m) / Real.sqrt (v : ℝ)) ≠ 0 := stdGaussianCDF_ne_zero _
  rw [setIntegral_id_mul_gaussianPDFReal_Iic m hv a, hcdf, inverseMillsRatio_def]
  field_simp [hne]

/-- Upper one-sided truncated Gaussian conditional expectation for positive variance `v ≠ 0`:
$\mathbb{E}[X \mid X > a] = m + \sqrt{v}\,r((m - a)/\sqrt{v})$. -/
theorem setIntegral_id_mul_gaussianPDFReal_Ioi_div_one_sub_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : ℝ) :
    (∫ x in Set.Ioi a, x * gaussianPDFReal m v x) / (1 - cdf (gaussianReal m v) a) =
      m + Real.sqrt (v : ℝ) * inverseMillsRatio ((m - a) / Real.sqrt (v : ℝ)) := by
  have hcdf : 1 - cdf (gaussianReal m v) a = stdGaussianCDF ((m - a) / Real.sqrt (v : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv a, ← stdGaussianCDF_def,
      ← stdGaussianCDF_neg]
    congr 1
    ring
  have hpdf : stdGaussianPDF ((a - m) / Real.sqrt (v : ℝ)) =
      stdGaussianPDF ((m - a) / Real.sqrt (v : ℝ)) := by
    rw [← stdGaussianPDF_neg]
    congr 1
    ring
  have hne : stdGaussianCDF ((m - a) / Real.sqrt (v : ℝ)) ≠ 0 := stdGaussianCDF_ne_zero _
  rw [setIntegral_id_mul_gaussianPDFReal_Ioi m hv a, hcdf, hpdf, inverseMillsRatio_def]
  field_simp [hne]

/-! ### Azzalini's extended skew-normal and skew-normal distributions -/

/-- Azzalini's extended skew-normal probability density function with location $\xi$, scale
$\omega > 0$, shape $\alpha$, and extension parameter $\tau$, vanishing for $\omega \le 0$. -/
def extendedSkewNormalPDF (ξ ω α τ x : ℝ) : ℝ :=
  if ω ≤ 0 then 0
  else
    (1 / ω) * stdGaussianPDF ((x - ξ) / ω) *
      (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ)

/-- Definitional formula for `ProbabilityTheory.extendedSkewNormalPDF`. -/
theorem extendedSkewNormalPDF_def (ξ ω α τ x : ℝ) :
    extendedSkewNormalPDF ξ ω α τ x =
      if ω ≤ 0 then 0
      else
        (1 / ω) * stdGaussianPDF ((x - ξ) / ω) *
          (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ) :=
  rfl

/-- Outside the positive scale range, `extendedSkewNormalPDF` vanishes. -/
@[simp]
theorem extendedSkewNormalPDF_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (ξ α τ x : ℝ) :
    extendedSkewNormalPDF ξ ω α τ x = 0 := by
  rw [extendedSkewNormalPDF_def, ite_eq_left hω]

/-- On the positive scale range $\omega > 0$, `extendedSkewNormalPDF` simplifies to the normalized
product formula. -/
@[simp]
theorem extendedSkewNormalPDF_of_pos {ω : ℝ} (hω : 0 < ω) (ξ α τ x : ℝ) :
    extendedSkewNormalPDF ξ ω α τ x =
      (1 / ω) * stdGaussianPDF ((x - ξ) / ω) *
        (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ) := by
  rw [extendedSkewNormalPDF_def, ite_eq_right (not_le.mpr hω)]

/-- Nonnegativity of `ProbabilityTheory.extendedSkewNormalPDF` for all parameters. -/
theorem extendedSkewNormalPDF_nonneg (ξ ω α τ x : ℝ) :
    0 ≤ extendedSkewNormalPDF ξ ω α τ x := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [extendedSkewNormalPDF_of_nonpos hω]
  · rw [extendedSkewNormalPDF_of_pos hω]
    have h1 : 0 ≤ stdGaussianPDF ((x - ξ) / ω) := stdGaussianPDF_nonneg _
    have h2 : 0 ≤ stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) :=
      stdGaussianCDF_nonneg _
    have h3 : 0 ≤ stdGaussianCDF τ := stdGaussianCDF_nonneg _
    positivity

/-- Strict positivity of `ProbabilityTheory.extendedSkewNormalPDF` for $\omega > 0$. -/
theorem extendedSkewNormalPDF_pos {ω : ℝ} (hω : 0 < ω) (ξ α τ x : ℝ) :
    0 < extendedSkewNormalPDF ξ ω α τ x := by
  rw [extendedSkewNormalPDF_of_pos hω]
  have h1 : 0 < stdGaussianPDF ((x - ξ) / ω) := stdGaussianPDF_pos _
  have h2 : 0 < stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) :=
    stdGaussianCDF_pos _
  have h3 : 0 < stdGaussianCDF τ := stdGaussianCDF_pos _
  positivity

/-- At zero shape $\alpha = 0$ and $\omega > 0$, `extendedSkewNormalPDF` reduces to the Gaussian
density $\mathcal{N}(\xi, \omega^2)$. -/
theorem extendedSkewNormalPDF_zero_shape {ω : ℝ} (hω : 0 < ω) (ξ τ x : ℝ) :
    extendedSkewNormalPDF ξ ω 0 τ x = gaussianPDFReal ξ (NNReal.mk (ω ^ 2) (sq_nonneg ω)) x := by
  let v : ℝ≥0 := NNReal.mk (ω ^ 2) (sq_nonneg ω)
  rw [extendedSkewNormalPDF_of_pos hω, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_one,
    mul_one, zero_add, div_self (stdGaussianCDF_ne_zero τ), mul_one,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one ξ v x, stdGaussianPDF_def]
  have hv_sqrt : Real.sqrt (v : ℝ) = ω := Real.sqrt_sq hω.le
  rw [hv_sqrt]
  ring

/-- Measurability of `ProbabilityTheory.extendedSkewNormalPDF` in the sample point. -/
@[fun_prop]
theorem measurable_extendedSkewNormalPDF (ξ ω α τ : ℝ) :
    Measurable (extendedSkewNormalPDF ξ ω α τ) := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [show extendedSkewNormalPDF ξ ω α τ = fun _ ↦ 0 from
      funext (extendedSkewNormalPDF_of_nonpos hω ξ α τ)]
    exact measurable_const
  · rw [show extendedSkewNormalPDF ξ ω α τ = fun x ↦
      (1 / ω) * stdGaussianPDF ((x - ξ) / ω) *
        (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ) from
      funext (extendedSkewNormalPDF_of_pos hω ξ α τ)]
    fun_prop

/-- Lebesgue integrability of `ProbabilityTheory.extendedSkewNormalPDF` for all parameters. -/
theorem integrable_extendedSkewNormalPDF (ξ ω α τ : ℝ) :
    Integrable (extendedSkewNormalPDF ξ ω α τ) := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [show extendedSkewNormalPDF ξ ω α τ = fun _ ↦ 0 from
      funext (extendedSkewNormalPDF_of_nonpos hω ξ α τ)]
    exact integrable_zero ℝ ℝ volume
  · let v : ℝ≥0 := NNReal.mk (ω ^ 2) (sq_nonneg ω)
    have hgauss : Integrable (fun x : ℝ ↦ (stdGaussianCDF τ)⁻¹ * gaussianPDFReal ξ v x) :=
      (integrable_gaussianPDFReal ξ v).const_mul _
    refine hgauss.mono' (measurable_extendedSkewNormalPDF ξ ω α τ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (extendedSkewNormalPDF_nonneg ξ ω α τ x),
      extendedSkewNormalPDF_of_pos hω,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one ξ v x,
      show Real.sqrt (v : ℝ) = ω from Real.sqrt_sq hω.le, stdGaussianPDF_def]
    have hle : stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) ≤ 1 :=
      stdGaussianCDF_le_one _
    have h1 : 0 ≤ (1 / ω) * gaussianPDFReal 0 1 ((x - ξ) / ω) :=
      mul_nonneg (div_nonneg zero_le_one hω.le) (gaussianPDFReal_nonneg 0 1 _)
    calc
      (1 / ω) * gaussianPDFReal 0 1 ((x - ξ) / ω) *
          (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ)
        ≤ (1 / ω) * gaussianPDFReal 0 1 ((x - ξ) / ω) * (1 / stdGaussianCDF τ) := by
          gcongr
          exact stdGaussianCDF_nonneg τ
      _ = (stdGaussianCDF τ)⁻¹ * (gaussianPDFReal 0 1 ((x - ξ) / ω) / ω) := by ring

private theorem integral_stdGaussianPDF_mul_stdGaussianCDF (α τ : ℝ) :
    ∫ y : ℝ, stdGaussianPDF y * stdGaussianCDF (α * y + τ * Real.sqrt (1 + α ^ 2)) =
      stdGaussianCDF τ := by
  set r : ℝ := Real.sqrt (1 + α ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hab : (1 / r) ^ 2 + (-(α / r)) ^ 2 = 1 := by
    rw [neg_sq, div_pow, div_pow, hr_sq]
    field_simp
  have hlaw := TauCeti.Probability.gaussianReal_map_linear_combination (1 / r) (-(α / r)) hab
  let μ : Measure ℝ := gaussianReal 0 1
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 / r) * p.1 + (-(α / r)) * p.2 ≤ τ}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (by fun_prop) measurable_const
  have hS_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ≤ α * p.2 + τ * r := fun p ↦ by
    simp only [S, Set.mem_ofPred_eq]
    have heq : (1 / r) * p.1 + (-(α / r)) * p.2 = (p.1 - α * p.2) / r := by ring
    rw [heq, div_le_iff₀ hr_pos]
    constructor <;> intro h <;> linarith
  have hmap : stdGaussianCDF τ = (μ.prod μ).real S := by
    rw [stdGaussianCDF_def, cdf_eq_real, ← hlaw,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hFubini :
      (μ.prod μ).real S = ∫ y : ℝ, stdGaussianCDF (α * y + τ * r) ∂μ := by
    rw [← integral_indicator_one hS_meas]
    have hint : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hslice : (fun z : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (z, y)) =
        (Set.Iic (α * y + τ * r)).indicator (1 : ℝ → ℝ) := by
      ext z
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Iic, hS_iff]
    rw [hslice, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← stdGaussianCDF_def]
  have hdens :
      ∫ y : ℝ, stdGaussianCDF (α * y + τ * r) ∂μ =
        ∫ y : ℝ, stdGaussianPDF y * stdGaussianCDF (α * y + τ * r) := by
    rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
    rfl
  rw [hmap, hFubini, hdens]

/-- **Normalization of the extended skew-normal density**: for every $\omega > 0$,
$\int_{\mathbb{R}} f_{\mathrm{ESN}}(x; \xi, \omega, \alpha, \tau)\,dx = 1$. -/
theorem integral_extendedSkewNormalPDF_eq_one {ξ ω α τ : ℝ} (hω : 0 < ω) :
    ∫ x, extendedSkewNormalPDF ξ ω α τ x = 1 := by
  simp_rw [extendedSkewNormalPDF_of_pos hω]
  let g : ℝ → ℝ := fun y ↦ stdGaussianPDF y * stdGaussianCDF (α * y + τ * Real.sqrt (1 + α ^ 2))
  have hfun : (fun x : ℝ ↦
      (1 / ω) * stdGaussianPDF ((x - ξ) / ω) *
        (stdGaussianCDF (α * ((x - ξ) / ω) + τ * Real.sqrt (1 + α ^ 2)) / stdGaussianCDF τ)) =
      fun x ↦ ((1 / ω) * (stdGaussianCDF τ)⁻¹) * g (ω⁻¹ * (x - ξ)) := by
    ext x
    simp only [g, div_eq_inv_mul]
    ring
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun z ↦ g (ω⁻¹ * z)) ξ,
    Measure.integral_comp_mul_left g ω⁻¹, smul_eq_mul]
  simp only [inv_inv, abs_of_pos hω]
  have hg : ∫ y, g y = stdGaussianCDF τ := integral_stdGaussianPDF_mul_stdGaussianCDF α τ
  rw [hg]
  field_simp [hω.ne', stdGaussianCDF_ne_zero τ]

/-- At $\tau = 0$, `extendedSkewNormalPDF` reduces to `TauCeti.Probability.skewNormalPDFReal`. -/
theorem extendedSkewNormalPDF_zero_tau (ξ ω α x : ℝ) :
    extendedSkewNormalPDF ξ ω α 0 x = TauCeti.Probability.skewNormalPDFReal ξ ω α x := by
  rcases le_or_gt ω 0 with hω | hω
  · rw [extendedSkewNormalPDF_of_nonpos hω, TauCeti.Probability.skewNormalPDFReal_of_nonpos hω]
  · rw [extendedSkewNormalPDF_of_pos hω, TauCeti.Probability.skewNormalPDFReal_of_pos hω,
      zero_mul, add_zero, stdGaussianCDF_zero, stdGaussianPDF_def, stdGaussianCDF_def]
    ring

/-- Azzalini's extended skew-normal measure on $\mathbb{R}$; for $\omega \le 0$ this is the zero
measure, and for $\omega > 0$ it is a probability measure
(`isProbabilityMeasure_extendedSkewNormalMeasure`). -/
def extendedSkewNormalMeasure (ξ ω α τ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (extendedSkewNormalPDF ξ ω α τ x))

/-- Definitional formula for `ProbabilityTheory.extendedSkewNormalMeasure`. -/
theorem extendedSkewNormalMeasure_def (ξ ω α τ : ℝ) :
    extendedSkewNormalMeasure ξ ω α τ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (extendedSkewNormalPDF ξ ω α τ x)) :=
  rfl

/-- Outside the positive scale range, `extendedSkewNormalMeasure` is the zero measure. -/
@[simp]
theorem extendedSkewNormalMeasure_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (ξ α τ : ℝ) :
    extendedSkewNormalMeasure ξ ω α τ = 0 := by
  have h : (fun x ↦ ENNReal.ofReal (extendedSkewNormalPDF ξ ω α τ x)) = 0 :=
    funext fun x ↦ by rw [extendedSkewNormalPDF_of_nonpos hω, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [extendedSkewNormalMeasure_def, h, withDensity_zero]

/-- Evaluation of `ProbabilityTheory.extendedSkewNormalMeasure` on measurable sets. -/
theorem extendedSkewNormalMeasure_apply (ξ ω α τ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    extendedSkewNormalMeasure ξ ω α τ s =
      ENNReal.ofReal (∫ x in s, extendedSkewNormalPDF ξ ω α τ x) := by
  rw [extendedSkewNormalMeasure_def, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal (integrable_extendedSkewNormalPDF ξ ω α τ).integrableOn
      (ae_of_all _ (extendedSkewNormalPDF_nonneg ξ ω α τ))]

/-- For every $\omega > 0$, `extendedSkewNormalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_extendedSkewNormalMeasure {ω : ℝ} (hω : 0 < ω) (ξ α τ : ℝ) :
    IsProbabilityMeasure (extendedSkewNormalMeasure ξ ω α τ) where
  measure_univ := by
    rw [extendedSkewNormalMeasure_apply ξ ω α τ MeasurableSet.univ, Measure.restrict_univ,
      integral_extendedSkewNormalPDF_eq_one hω, ENNReal.ofReal_one]

/-- At zero shape $\alpha = 0$ and $\omega > 0$, `extendedSkewNormalMeasure` reduces to the
Gaussian law $\mathcal{N}(\xi, \omega^2)$. -/
theorem extendedSkewNormalMeasure_zero_shape {ω : ℝ} (hω : 0 < ω) (ξ τ : ℝ) :
    extendedSkewNormalMeasure ξ ω 0 τ =
      gaussianReal ξ (NNReal.mk (ω ^ 2) (sq_nonneg ω)) := by
  let v : ℝ≥0 := NNReal.mk (ω ^ 2) (sq_nonneg ω)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hω).ne'
  rw [extendedSkewNormalMeasure_def, gaussianReal_of_var_ne_zero ξ hv]
  congr 1
  ext x
  rw [extendedSkewNormalPDF_zero_shape hω, gaussianPDF_def]

/-- At $\tau = 0$, `extendedSkewNormalMeasure` coincides with
`TauCeti.Probability.skewNormalMeasure` at every parameter. -/
theorem extendedSkewNormalMeasure_zero_tau (ξ ω α : ℝ) :
    extendedSkewNormalMeasure ξ ω α 0 = TauCeti.Probability.skewNormalMeasure ξ ω α := by
  rw [extendedSkewNormalMeasure_def, TauCeti.Probability.skewNormalMeasure_eq_withDensity]
  congr 1
  ext x
  rw [TauCeti.Probability.skewNormalPDF_eq_ofReal, extendedSkewNormalPDF_zero_tau]

/-- **Extended hidden-truncation identity** for a centered bivariate Gaussian vector with variances
$v_1, v_2 > 0$ and correlation $|\rho| < 1$: conditioning on $Y \ge -\tau \sqrt{v_2}$ produces
Azzalini's extended skew-normal density with location $0$, scale $\sqrt{v_1}$, shape
$\rho / \sqrt{1 - \rho^2}$, and extension parameter $\tau$. -/
theorem bivariateGaussian_hiddenTruncation_extended_density {v₁ v₂ ρ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hρ : |ρ| < 1) (τ x : ℝ) :
    (stdGaussianCDF τ)⁻¹ *
      ∫ y in Set.Ici (-τ * Real.sqrt v₂),
        (2 * Real.pi * Real.sqrt (v₁ * v₂ * (1 - ρ ^ 2)))⁻¹ *
          Real.exp
            (-(x ^ 2 / v₁ - 2 * ρ * x * y / Real.sqrt (v₁ * v₂) + y ^ 2 / v₂) /
              (2 * (1 - ρ ^ 2))) =
      extendedSkewNormalPDF 0 (Real.sqrt v₁) (ρ / Real.sqrt (1 - ρ ^ 2)) τ x := by
  have hρ' := abs_lt.mp hρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ'.1, hρ'.2]
  set σ₁ : ℝ := Real.sqrt v₁
  set σ₂ : ℝ := Real.sqrt v₂
  set c : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hv₁
  have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr hv₂
  have hc : 0 < c := Real.sqrt_pos.mpr h1ρ
  have hσ₁_sq : σ₁ ^ 2 = v₁ := Real.sq_sqrt hv₁.le
  have hσ₂_sq : σ₂ ^ 2 = v₂ := Real.sq_sqrt hv₂.le
  have hc_sq : c ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hv₁₂ : Real.sqrt (v₁ * v₂) = σ₁ * σ₂ := Real.sqrt_mul hv₁.le v₂
  have hv₁₂c : Real.sqrt (v₁ * v₂ * (1 - ρ ^ 2)) = σ₁ * σ₂ * c := by
    rw [Real.sqrt_mul (by positivity), hv₁₂]
  set m : ℝ := ρ * (σ₂ / σ₁) * x
  let w : ℝ≥0 := NNReal.mk (v₂ * (1 - ρ ^ 2)) (by positivity)
  have hw_ne : w ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (mul_pos hv₂ h1ρ).ne'
  have hw_sqrt : Real.sqrt (w : ℝ) = σ₂ * c := Real.sqrt_mul hv₂.le (1 - ρ ^ 2)
  have hsplit : ∀ y : ℝ,
      (2 * Real.pi * Real.sqrt (v₁ * v₂ * (1 - ρ ^ 2)))⁻¹ *
          Real.exp
            (-(x ^ 2 / v₁ - 2 * ρ * x * y / Real.sqrt (v₁ * v₂) + y ^ 2 / v₂) /
              (2 * (1 - ρ ^ 2))) =
        ((1 / σ₁) * stdGaussianPDF (x / σ₁)) * gaussianPDFReal m w y := by
    intro y
    have hpref :
        (2 * Real.pi * Real.sqrt (v₁ * v₂ * (1 - ρ ^ 2)))⁻¹ =
          (1 / σ₁) * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ := by
      have h2π : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      rw [hv₁₂c, Real.sqrt_mul (by positivity) (w : ℝ), hw_sqrt]
      have hs2π : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [div_eq_mul_inv, one_mul, ← mul_inv, ← mul_inv,
        show σ₁ * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * (σ₂ * c)) =
          (Real.sqrt (2 * Real.pi)) ^ 2 * (σ₁ * σ₂ * c) by ring, h2π, mul_comm (2 * Real.pi)]
    have hexp :
        -(x ^ 2 / v₁ - 2 * ρ * x * y / Real.sqrt (v₁ * v₂) + y ^ 2 / v₂) /
            (2 * (1 - ρ ^ 2)) =
          -(x / σ₁) ^ 2 / 2 + -(y - m) ^ 2 / (2 * (w : ℝ)) := by
      have hw_eq : (w : ℝ) = σ₂ ^ 2 * (1 - ρ ^ 2) := by
        dsimp only [w]
        rw [NNReal.coe_mk, ← hσ₂_sq]
      rw [hv₁₂, ← hσ₁_sq, ← hσ₂_sq, hw_eq]
      dsimp only [m]
      field_simp [hσ₁.ne', hσ₂.ne', h1ρ.ne']
      ring
    rw [hpref, hexp, Real.exp_add, stdGaussianPDF_eq, gaussianPDFReal_def]
    ring
  have hIci :
      ∫ y in Set.Ici (-τ * σ₂), gaussianPDFReal m w y =
        stdGaussianCDF ((m - (-τ * σ₂)) / (σ₂ * c)) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m hw_ne (-τ * σ₂),
      hw_sqrt, stdGaussianCDF_def]
  have harg : (m - (-τ * σ₂)) / (σ₂ * c) =
      (ρ / c) * ((x - 0) / σ₁) + τ * Real.sqrt (1 + (ρ / c) ^ 2) := by
    have hrad : Real.sqrt (1 + (ρ / c) ^ 2) = c⁻¹ := by
      rw [div_pow, hc_sq,
        show 1 + ρ ^ 2 / (1 - ρ ^ 2) = (c ^ 2)⁻¹ by
          rw [hc_sq]
          field_simp [h1ρ.ne']
          ring,
        Real.sqrt_inv, Real.sqrt_sq hc.le]
    rw [hrad]
    dsimp only [m]
    field_simp [hσ₁.ne', hσ₂.ne', hc.ne']
    ring
  simp_rw [hsplit]
  rw [integral_const_mul, hIci, harg, extendedSkewNormalPDF_of_pos hσ₁]
  simp only [sub_zero, div_eq_inv_mul]
  ring

/-- **Bivariate Gaussian hidden-truncation identity**: for variances $v_1, v_2 > 0$ and
correlation $|\rho| < 1$, integrating out $Y \ge 0$ in the normalized conditional density yields
Azzalini's skew-normal density `TauCeti.Probability.skewNormalPDFReal` with location $0$,
scale $\sqrt{v_1}$, and shape $\rho / \sqrt{1 - \rho^2}$. -/
theorem bivariateGaussian_hiddenTruncation_density {v₁ v₂ ρ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hρ : |ρ| < 1) (x : ℝ) :
    2 * ∫ y in Set.Ici 0,
        (2 * Real.pi * Real.sqrt (v₁ * v₂ * (1 - ρ ^ 2)))⁻¹ *
          Real.exp
            (-(x ^ 2 / v₁ - 2 * ρ * x * y / Real.sqrt (v₁ * v₂) + y ^ 2 / v₂) /
              (2 * (1 - ρ ^ 2))) =
      TauCeti.Probability.skewNormalPDFReal 0 (Real.sqrt v₁) (ρ / Real.sqrt (1 - ρ ^ 2)) x := by
  have h := bivariateGaussian_hiddenTruncation_extended_density hv₁ hv₂ hρ 0 x
  rw [stdGaussianCDF_zero, one_div, inv_inv, neg_zero, zero_mul,
    extendedSkewNormalPDF_zero_tau] at h
  exact h

/-- **Weak Dirac small-scale convergence for extended skew-normal densities**: whenever
$\xi_t \to x_0$, $\omega_t \to 0^+$, and $\tau_t$ is eventually bounded below (with arbitrary shape
$\alpha_t$), the extended skew-normal densities converge weakly to the Dirac mass $\delta_{x_0}$
against every bounded continuous test function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_integral_extendedSkewNormalPDF_mul {ι : Type*} {l : Filter ι}
    {ξ ω α τ : ι → ℝ} {x₀ : ℝ}
    (hξ : Tendsto ξ l (𝓝 x₀)) (hω : Tendsto ω l (𝓝 0)) (hω_pos : ∀ᶠ t in l, 0 < ω t)
    (hτ : ∃ M : ℝ, ∀ᶠ t in l, M ≤ τ t) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t ↦ ∫ x, extendedSkewNormalPDF (ξ t) (ω t) (α t) (τ t) x * f x) l (𝓝 (f x₀)) := by
  obtain ⟨M, hM⟩ := hτ; obtain ⟨B, hB⟩ := hf_bdd
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hB' : ∀ x, |f x| ≤ B' := fun x ↦ (hB x).trans (le_max_left B 0)
  have hΦM_pos : 0 < stdGaussianCDF M := stdGaussianCDF_pos M
  let c : ℝ := (stdGaussianCDF M)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hΦM_pos
  have hsq_std_int : Integrable (fun y : ℝ ↦ y ^ 2 * stdGaussianPDF y) volume := by
    have hvar : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hvar
    exact hvar.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        stdGaussianPDF_def])
  have hsq_std_val : ∫ y : ℝ, y ^ 2 * stdGaussianPDF y = 1 := by
    have hvar : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [integral_id_gaussianReal] using hv
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hvar
    rw [← hvar]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      stdGaussianPDF_def]; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
  have hξ_ev : ∀ᶠ t in l, |ξ t - x₀| < δ / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hξ (δ / 2) (half_pos hδ_pos)
  let K : ℝ := 2 * B' * (2 / δ) ^ 2 * c
  have hK_nn : 0 ≤ K := by positivity
  have hω_ev : ∀ᶠ t in l, K * (ω t) ^ 2 < ε / 2 :=
    (by simpa only [zero_pow two_ne_zero, mul_zero] using (hω.pow 2).const_mul K :
      Tendsto (fun t ↦ K * (ω t) ^ 2) l (𝓝 0)).eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hω_pos, hM, hξ_ev, hω_ev] with t hωt hMt hξt hKω
  let p : ℝ → ℝ := extendedSkewNormalPDF (ξ t) (ω t) (α t) (τ t)
  have hp_nn : ∀ x, 0 ≤ p x := extendedSkewNormalPDF_nonneg _ _ _ _
  have hp_int : Integrable p volume := integrable_extendedSkewNormalPDF _ _ _ _
  have hp_one : ∫ x, p x = 1 := integral_extendedSkewNormalPDF_eq_one hωt
  have hpf_int : Integrable (fun x ↦ p x * f x) volume :=
    (hp_int.const_mul B').mono'
      ((measurable_extendedSkewNormalPDF _ _ _ _).mul hf_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB' x) (hp_nn x))
  have hp_sub_int : Integrable (fun x ↦ p x * (f x - f x₀)) volume := by
    have heq : (fun x ↦ p x * (f x - f x₀)) = fun x ↦ p x * f x - p x * f x₀ :=
      funext fun x ↦ mul_sub _ _ _
    rw [heq]; exact hpf_int.sub (hp_int.mul_const (f x₀))
  have hdom_sq_int : Integrable (fun x ↦ (x - ξ t) ^ 2 * ((1 / ω t) *
      stdGaussianPDF ((x - ξ t) / ω t))) volume :=
    ((((hsq_std_int.comp_div hωt.ne').comp_sub_right (ξ t)).const_mul ((ω t) ^ 2)).const_mul
      (1 / ω t)).congr (ae_of_all _ fun x ↦ by dsimp only; field_simp [hωt.ne'])
  have hdom_sq_val : ∫ x : ℝ, (x - ξ t) ^ 2 * ((1 / ω t) *
      stdGaussianPDF ((x - ξ t) / ω t)) = (ω t) ^ 2 := by
    have hfun : (fun x : ℝ ↦ (x - ξ t) ^ 2 * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t))) =
        fun x ↦ ω t * (((ω t)⁻¹ * (x - ξ t)) ^ 2 * stdGaussianPDF ((ω t)⁻¹ * (x - ξ t))) := by
      ext x; field_simp [hωt.ne']
    rw [hfun, integral_const_mul,
      integral_sub_right_eq_self
        (fun z ↦ ((ω t)⁻¹ * z) ^ 2 * stdGaussianPDF ((ω t)⁻¹ * z)) (ξ t),
      Measure.integral_comp_mul_left (fun y ↦ y ^ 2 * stdGaussianPDF y) (ω t)⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos hωt, hsq_std_val, mul_one, sq]
  have hp_le : ∀ x : ℝ, p x ≤ c * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t)) := fun x ↦ by
    dsimp only [p]; rw [extendedSkewNormalPDF_of_pos hωt]
    have hratio : stdGaussianCDF (α t * ((x - ξ t) / ω t) + τ t * Real.sqrt (1 + (α t) ^ 2)) /
        stdGaussianCDF (τ t) ≤ c :=
      (div_le_div_of_nonneg_right (stdGaussianCDF_lt_one _).le (stdGaussianCDF_pos _).le).trans <|
        (one_div_le_one_div_of_le hΦM_pos (monotone_stdGaussianCDF hMt)).trans_eq (one_div _)
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hratio
      (mul_nonneg (one_div_nonneg.mpr hωt.le) (stdGaussianPDF_nonneg _))
  have hpt : ∀ x : ℝ, p x * |f x - f x₀| ≤ (ε / 2) * p x +
      K * ((x - ξ t) ^ 2 * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t))) := fun x ↦ by
    by_cases hx : |x - x₀| < δ
    · have hfx : |f x - f x₀| < ε / 2 := by simpa only [Real.dist_eq] using hδ hx
      have hterm_nn : 0 ≤ K * ((x - ξ t) ^ 2 * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t))) :=
        mul_nonneg hK_nn (mul_nonneg (sq_nonneg _)
          (mul_nonneg (one_div_nonneg.mpr hωt.le) (stdGaussianPDF_nonneg _)))
      exact ((mul_le_mul_of_nonneg_left hfx.le (hp_nn x)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right hterm_nn)
    · push Not at hx
      have hdist : δ / 2 ≤ |x - ξ t| := by
        have htri : |x - x₀| ≤ |x - ξ t| + |ξ t - x₀| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (x - ξ t) (ξ t - x₀)
        linarith
      have h1_le : 1 ≤ (2 / δ) ^ 2 * (x - ξ t) ^ 2 := by
        have hmul : 1 ≤ (2 / δ) * |x - ξ t| :=
          (by field_simp [hδ_pos.ne'] : (1 : ℝ) = (2 / δ) * (δ / 2)).trans_le
            (mul_le_mul_of_nonneg_left hdist (by positivity))
        have hsq := mul_le_mul hmul hmul zero_le_one (zero_le_one.trans hmul)
        rw [one_mul, ← sq, mul_pow, sq_abs] at hsq; exact hsq
      have hfx_sq : |f x - f x₀| ≤ 2 * B' * ((2 / δ) ^ 2 * (x - ξ t) ^ 2) :=
        ((abs_sub _ _).trans ((add_le_add (hB' x) (hB' x₀)).trans_eq (by ring))).trans
          (le_mul_of_one_le_right (by positivity) h1_le)
      calc p x * |f x - f x₀|
          ≤ c * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t)) *
              (2 * B' * ((2 / δ) ^ 2 * (x - ξ t) ^ 2)) :=
            mul_le_mul (hp_le x) hfx_sq (abs_nonneg _)
              (mul_nonneg hc_pos.le (mul_nonneg (one_div_nonneg.mpr hωt.le)
                (stdGaussianPDF_nonneg _)))
        _ = K * ((x - ξ t) ^ 2 * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t))) := by
            dsimp only [K]; ring
        _ ≤ (ε / 2) * p x + K * ((x - ξ t) ^ 2 * ((1 / ω t) * stdGaussianPDF ((x - ξ t) / ω t))) :=
            le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hp_nn x))
  have hdiff : (∫ x, p x * f x) - f x₀ = ∫ x, p x * (f x - f x₀) := by
    have hmul_sub : (fun x ↦ p x * (f x - f x₀)) = fun x ↦ p x * f x - p x * f x₀ :=
      funext fun x ↦ mul_sub _ _ _
    rw [hmul_sub, integral_sub hpf_int (hp_int.mul_const (f x₀)), integral_mul_const, hp_one,
      one_mul]
  rw [Real.dist_eq, hdiff]
  calc |∫ x, p x * (f x - f x₀)|
      ≤ ∫ x, |p x * (f x - f x₀)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ p x * (f x - f x₀))
    _ = ∫ x, p x * |f x - f x₀| :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [abs_mul, abs_of_nonneg (hp_nn x)])
    _ ≤ ∫ x, ((ε / 2) * p x + K * ((x - ξ t) ^ 2 * ((1 / ω t) *
          stdGaussianPDF ((x - ξ t) / ω t)))) :=
        integral_mono (hp_sub_int.norm.congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn x)]))
          ((hp_int.const_mul (ε / 2)).add (hdom_sq_int.const_mul K)) hpt
    _ = (ε / 2) * (∫ x, p x) + K * (∫ x, (x - ξ t) ^ 2 * ((1 / ω t) *
          stdGaussianPDF ((x - ξ t) / ω t))) := by
        rw [integral_add (hp_int.const_mul (ε / 2)) (hdom_sq_int.const_mul K),
          integral_const_mul, integral_const_mul]
    _ = ε / 2 + K * (ω t) ^ 2 := by rw [hp_one, mul_one, hdom_sq_val]
    _ < ε := by linarith

end ProbabilityTheory

end
