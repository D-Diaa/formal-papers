module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# One-Dimensional Gaussian Density Smoothing, Heat PDE, and Plancherel Monotonicity

Under standard Lean axioms, this module develops one-dimensional Gaussian density kernel smoothing
`gaussianSmoothing` and its spatial derivative `gaussianSmoothingDeriv` for finite Borel measures
on `ℝ`, including:
* Pointwise nonnegativity, parity, continuity, integrability, uniform bounds, and scaling laws for
  `gaussianDensityKernel` and `gaussianDensityKernelDeriv`.
* Derivative exchange `HasDerivAt (gaussianSmoothing μ h) (gaussianSmoothingDeriv μ h x) x`,
  continuity, `L¹`/`L²` integrability, and uniform bounds for `gaussianSmoothing` and
  `gaussianSmoothingDeriv`.
* Gaussian convolution semigroup identities (`gaussianDensityKernel_conv`,
  `gaussianSmoothing_conv_gaussianKernel`, `gaussianSmoothingDeriv_conv_gaussianKernel`) and
  affine pushforward scaling (`gaussianSmoothing_map_affine`,
  `gaussianSmoothingDeriv_map_affine`, `integral_gaussianSmoothingDeriv_map_mul_sq`).
* Smoothness (`ContDiffOn ℝ ⊤`) on `(−∞, h₀²) × ℝ` and the backward heat equation
  `∂_t u + (1 / 2) ∂_x^2 u = 0` for `u(t, x) = gaussianSmoothing μ (√(h₀² - t)) x`.
* Plancherel representation `integral_gaussianSmoothingDeriv_sq_eq_fourier` and `L²` scale
  monotonicity `integral_gaussianSmoothingDeriv_sq_mono`.

## Main declarations

* `MeasureTheory.gaussianDensityKernel`, `MeasureTheory.gaussianDensityKernelDeriv`,
  `MeasureTheory.gaussianSmoothing`, `MeasureTheory.gaussianSmoothingDeriv`: Gaussian density
  kernel and measure smoothing operators on `ℝ`.
* `MeasureTheory.hasDerivAt_gaussianSmoothing`,
  `MeasureTheory.gaussianSmoothing_conv_gaussianKernel`,
  `MeasureTheory.gaussianSmoothingDeriv_conv_gaussianKernel`,
  `MeasureTheory.integral_gaussianSmoothingDeriv_map_mul_sq`,
  `MeasureTheory.contDiffOn_gaussianSmoothing_heat`, `MeasureTheory.gaussianSmoothing_heat_eq`,
  `MeasureTheory.integral_gaussianSmoothingDeriv_sq_eq_fourier`,
  `MeasureTheory.integral_gaussianSmoothingDeriv_sq_mono`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Gaussian Heat Kernel and Measure Smoothing on `ℝ` -/

/-- One-dimensional normalized Gaussian heat kernel at scale `h` and point `x`:
`(√(2π) * h)⁻¹ * exp(-x² / (2 h²))`. -/
@[pp_nodot]
def gaussianDensityKernel (h x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-x ^ 2 / (2 * h ^ 2))

/-- Spatial derivative of `gaussianDensityKernel h`: `-(x / h²) * gaussianDensityKernel h x`. -/
@[pp_nodot]
def gaussianDensityKernelDeriv (h x : ℝ) : ℝ :=
  -(x / h ^ 2) * gaussianDensityKernel h x

/-- Gaussian smoothing of a measure `μ` on `ℝ` at scale `h`:
`(μ * gaussianDensityKernel h) x = ∫ y, gaussianDensityKernel h (x - y) ∂μ`. -/
@[pp_nodot]
def gaussianSmoothing (μ : Measure ℝ) (h x : ℝ) : ℝ :=
  ∫ y, gaussianDensityKernel h (x - y) ∂μ

/-- Spatial derivative of Gaussian smoothing of a measure `μ` on `ℝ` at scale `h`:
`∫ y, gaussianDensityKernelDeriv h (x - y) ∂μ`. -/
@[pp_nodot]
def gaussianSmoothingDeriv (μ : Measure ℝ) (h x : ℝ) : ℝ :=
  ∫ y, gaussianDensityKernelDeriv h (x - y) ∂μ

/-- Definitional unfolding for `gaussianDensityKernel`. -/
theorem gaussianDensityKernel_def (h x : ℝ) :
    gaussianDensityKernel h x =
      (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-x ^ 2 / (2 * h ^ 2)) := by rfl

/-- Definitional unfolding for `gaussianDensityKernelDeriv`. -/
theorem gaussianDensityKernelDeriv_def (h x : ℝ) :
    gaussianDensityKernelDeriv h x = -(x / h ^ 2) * gaussianDensityKernel h x := by rfl

/-- Definitional unfolding for `gaussianSmoothing`. -/
theorem gaussianSmoothing_def (μ : Measure ℝ) (h x : ℝ) :
    gaussianSmoothing μ h x = ∫ y, gaussianDensityKernel h (x - y) ∂μ := by rfl

/-- Definitional unfolding for `gaussianSmoothingDeriv`. -/
theorem gaussianSmoothingDeriv_def (μ : Measure ℝ) (h x : ℝ) :
    gaussianSmoothingDeriv μ h x = ∫ y, gaussianDensityKernelDeriv h (x - y) ∂μ := by rfl

/-- For `0 ≤ h`, `gaussianDensityKernel h x` is nonnegative. -/
theorem gaussianDensityKernel_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ gaussianDensityKernel h x := by
  rw [gaussianDensityKernel_def]; positivity

/-- For `0 < h`, `gaussianDensityKernel h x` is strictly positive. -/
theorem gaussianDensityKernel_pos {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 < gaussianDensityKernel h x := by
  rw [gaussianDensityKernel_def]; positivity

/-- `gaussianDensityKernel h` is an even function. -/
@[simp, grind =]
theorem gaussianDensityKernel_neg (h x : ℝ) :
    gaussianDensityKernel h (-x) = gaussianDensityKernel h x := by
  simp [gaussianDensityKernel_def]

/-- `gaussianDensityKernelDeriv h` is an odd function. -/
@[simp, grind =]
theorem gaussianDensityKernelDeriv_neg (h x : ℝ) :
    gaussianDensityKernelDeriv h (-x) = -gaussianDensityKernelDeriv h x := by
  rw [gaussianDensityKernelDeriv_def, gaussianDensityKernelDeriv_def, gaussianDensityKernel_neg]
  ring

/-- `gaussianDensityKernel h` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_gaussianDensityKernel (h : ℝ) : Continuous (gaussianDensityKernel h) := by
  rw [show gaussianDensityKernel h =
    fun x ↦ (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-x ^ 2 / (2 * h ^ 2)) from
      funext (gaussianDensityKernel_def h)]
  fun_prop

/-- `gaussianDensityKernelDeriv h` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_gaussianDensityKernelDeriv (h : ℝ) :
    Continuous (gaussianDensityKernelDeriv h) := by
  rw [show gaussianDensityKernelDeriv h = fun x ↦ -(x / h ^ 2) * gaussianDensityKernel h x from
    funext (gaussianDensityKernelDeriv_def h)]
  fun_prop

/-- Pointwise upper bound `gaussianDensityKernel h x ≤ (√(2π) * h)⁻¹` for `0 ≤ h`. -/
theorem gaussianDensityKernel_le {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    gaussianDensityKernel h x ≤ (Real.sqrt (2 * Real.pi) * h)⁻¹ := by
  rw [gaussianDensityKernel_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity)))

private lemma abs_mul_exp_neg_half_sq_le_one (t : ℝ) : |t| * Real.exp (-t ^ 2 / 2) ≤ 1 := by
  have h1 : |t| ≤ 1 + t ^ 2 / 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have hexp : Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact h1.trans h2

/-- Pointwise bound `|gaussianDensityKernelDeriv h x| ≤ (√(2π) * h²)⁻¹` for `0 < h`. -/
theorem abs_gaussianDensityKernelDeriv_le {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |gaussianDensityKernelDeriv h x| ≤ (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ := by
  rw [gaussianDensityKernelDeriv_def, gaussianDensityKernel_def, abs_mul, abs_neg, abs_div,
    abs_of_pos (sq_pos_of_pos hh), abs_mul, abs_inv,
    abs_of_pos (mul_pos (Real.sqrt_pos.mpr Real.two_pi_pos) hh), abs_of_pos (Real.exp_pos _)]
  have hrew : |x| / h ^ 2 * ((Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-x ^ 2 / (2 * h ^ 2))) =
      (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ * (|x / h| * Real.exp (-(x / h) ^ 2 / 2)) := by
    rw [abs_div, abs_of_pos hh]
    have hex : -(x / h) ^ 2 / 2 = -x ^ 2 / (2 * h ^ 2) := by ring
    rw [hex]; field_simp
  rw [hrew]
  exact mul_le_of_le_one_right (by positivity) (abs_mul_exp_neg_half_sq_le_one (x / h))

/-- Derivative of `gaussianDensityKernel h` at `x` for `0 < h`. -/
theorem hasDerivAt_gaussianDensityKernel {h : ℝ} (_hh : 0 < h) (x : ℝ) :
    HasDerivAt (gaussianDensityKernel h) (gaussianDensityKernelDeriv h x) x := by
  have hfn : gaussianDensityKernel h =
      fun u ↦ (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-u ^ 2 / (2 * h ^ 2)) :=
    funext (gaussianDensityKernel_def h)
  rw [hfn, gaussianDensityKernelDeriv_def, gaussianDensityKernel_def]
  have hd : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * h ^ 2)) (-(x / h ^ 2)) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const (2 * h ^ 2)) using 1
    ring
  convert (hd.exp.const_mul (Real.sqrt (2 * Real.pi) * h)⁻¹) using 1
  ring

/-- `gaussianDensityKernel h` is integrable on `ℝ` for every `h : ℝ`. -/
theorem integrable_gaussianDensityKernel (h : ℝ) : Integrable (gaussianDensityKernel h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · have h0 : gaussianDensityKernel 0 = 0 := by ext x; simp [gaussianDensityKernel_def]
    rw [h0]; exact integrable_zero ℝ ℝ volume
  · have hfn : gaussianDensityKernel h =
        fun x ↦ (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-(1 / (2 * h ^ 2)) * x ^ 2) := by
      ext x; rw [gaussianDensityKernel_def]; ring_nf
    rw [hfn]
    exact (integrable_exp_neg_mul_sq (div_pos one_pos (mul_pos two_pos (sq_pos_of_ne_zero hh))))
      |>.const_mul _

/-- For `0 < h`, `∫ x, gaussianDensityKernel h x = 1`. -/
theorem integral_gaussianDensityKernel {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, gaussianDensityKernel h x = 1 := by
  have hfn : gaussianDensityKernel h =
      fun x ↦ (Real.sqrt (2 * Real.pi) * h)⁻¹ * Real.exp (-(1 / (2 * h ^ 2)) * x ^ 2) := by
    ext x; rw [gaussianDensityKernel_def]; ring_nf
  rw [hfn, integral_const_mul, integral_gaussian (1 / (2 * h ^ 2))]
  have hsq : Real.sqrt (Real.pi / (1 / (2 * h ^ 2))) = Real.sqrt (2 * Real.pi) * h := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * h ^ 2) = 2 * Real.pi * h ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
  rw [hsq, inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr Real.two_pi_pos) hh).ne']

/-- `gaussianDensityKernelDeriv h` is integrable on `ℝ` for every `h : ℝ`. -/
theorem integrable_gaussianDensityKernelDeriv (h : ℝ) :
    Integrable (gaussianDensityKernelDeriv h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · have h0 : gaussianDensityKernelDeriv 0 = 0 := by
      ext x; simp [gaussianDensityKernelDeriv_def, gaussianDensityKernel_def]
    rw [h0]; exact integrable_zero ℝ ℝ volume
  · refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * h ^ 2))).const_mul
        ((Real.sqrt (2 * Real.pi) * |h| ^ 2)⁻¹ * 2))
      (continuous_gaussianDensityKernelDeriv h).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h4 : |x / h| * Real.exp (-(x / h) ^ 2 / 4) ≤ 2 := by
      have h1 : |x / h| ≤ 2 * (1 + (x / h) ^ 2 / 4) := by
        nlinarith [sq_nonneg (|x / h| - 2), sq_abs (x / h)]
      have h2 : 1 + (x / h) ^ 2 / 4 ≤ Real.exp ((x / h) ^ 2 / 4) := by
        linarith [Real.add_one_le_exp ((x / h) ^ 2 / 4)]
      have hexp : Real.exp (-(x / h) ^ 2 / 4) = (Real.exp ((x / h) ^ 2 / 4))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hexp, mul_inv_le_iff₀ (Real.exp_pos _)]
      nlinarith
    rw [Real.norm_eq_abs, gaussianDensityKernelDeriv_def, gaussianDensityKernel_def,
      abs_mul, abs_neg, abs_div, abs_mul, abs_inv, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-x ^ 2 / (2 * h ^ 2)) =
        Real.exp (-(x / h) ^ 2 / 4) * Real.exp (-(1 / (4 * h ^ 2)) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : |Real.sqrt (2 * Real.pi) * h| = Real.sqrt (2 * Real.pi) * |h| := by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr Real.two_pi_pos)]
    have h2 : |h ^ 2| = |h| ^ 2 := by rw [abs_pow]
    rw [h1, h2, hsplit]
    have hrew : |x| / |h| ^ 2 * ((Real.sqrt (2 * Real.pi) * |h|)⁻¹ *
          (Real.exp (-(x / h) ^ 2 / 4) * Real.exp (-(1 / (4 * h ^ 2)) * x ^ 2))) =
        (Real.sqrt (2 * Real.pi) * |h| ^ 2)⁻¹ * (|x / h| * Real.exp (-(x / h) ^ 2 / 4)) *
          Real.exp (-(1 / (4 * h ^ 2)) * x ^ 2) := by
      rw [abs_div]; field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4
        (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))))
      (Real.exp_pos _).le

/-- Positive scaling law for `gaussianDensityKernel`: for `0 < ρ`,
`gaussianDensityKernel h (ρ * u) = ρ⁻¹ * gaussianDensityKernel (h / ρ) u`. -/
theorem gaussianDensityKernel_mul_left {ρ : ℝ} (hρ : 0 < ρ) (h u : ℝ) :
    gaussianDensityKernel h (ρ * u) = ρ⁻¹ * gaussianDensityKernel (h / ρ) u := by
  rw [gaussianDensityKernel_def, gaussianDensityKernel_def]
  have hex : -(ρ * u) ^ 2 / (2 * h ^ 2) = -u ^ 2 / (2 * (h / ρ) ^ 2) := by
    field_simp [hρ.ne']
  rw [hex]; field_simp [hρ.ne']

/-- Positive scaling law for `gaussianDensityKernelDeriv`: for `0 < ρ`,
`gaussianDensityKernelDeriv h (ρ * u) = ρ⁻¹ ^ 2 * gaussianDensityKernelDeriv (h / ρ) u`. -/
theorem gaussianDensityKernelDeriv_mul_left {ρ : ℝ} (hρ : 0 < ρ) (h u : ℝ) :
    gaussianDensityKernelDeriv h (ρ * u) = ρ⁻¹ ^ 2 * gaussianDensityKernelDeriv (h / ρ) u := by
  rw [gaussianDensityKernelDeriv_def, gaussianDensityKernelDeriv_def,
    gaussianDensityKernel_mul_left hρ]
  field_simp [hρ.ne']

private lemma integrable_gaussianDensityKernel_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h x : ℝ) : Integrable (fun y ↦ gaussianDensityKernel h (x - y)) μ := by
  rcases le_or_gt h 0 with hh | hh
  · rcases eq_or_lt_of_le hh with rfl | hlt
    · simp [gaussianDensityKernel_def]
    · refine Integrable.of_bound ((continuous_gaussianDensityKernel h).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
        (|Real.sqrt (2 * Real.pi) * h|⁻¹) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, gaussianDensityKernel_def, abs_mul, abs_inv,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
  · refine Integrable.of_bound ((continuous_gaussianDensityKernel h).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Real.sqrt (2 * Real.pi) * h)⁻¹ (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianDensityKernel_nonneg hh.le _)]
    exact gaussianDensityKernel_le hh.le _

private lemma integrable_gaussianDensityKernelDeriv_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Integrable (fun y ↦ gaussianDensityKernelDeriv h (x - y)) μ := by
  refine Integrable.of_bound ((continuous_gaussianDensityKernelDeriv h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_gaussianDensityKernelDeriv_le hh (x - y)

/-- `gaussianSmoothing μ h x` is nonnegative for `0 ≤ h`. -/
theorem gaussianSmoothing_nonneg (μ : Measure ℝ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ gaussianSmoothing μ h x :=
  integral_nonneg fun _ ↦ gaussianDensityKernel_nonneg hh _

/-- Uniform upper bound on `gaussianSmoothing μ h x` for finite `μ` and `0 ≤ h`. -/
theorem gaussianSmoothing_le (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h)
    (x : ℝ) : gaussianSmoothing μ h x ≤ μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h) := by
  rw [gaussianSmoothing_def]
  calc ∫ y, gaussianDensityKernel h (x - y) ∂μ
      ≤ ∫ _y, (Real.sqrt (2 * Real.pi) * h)⁻¹ ∂μ :=
        integral_mono (integrable_gaussianDensityKernel_sub μ h x) (integrable_const _)
          (fun y ↦ gaussianDensityKernel_le hh (x - y))
    _ = μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h) := by
        rw [integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Uniform upper bound on `|gaussianSmoothingDeriv μ h x|` for finite `μ` and `0 < h`. -/
theorem abs_gaussianSmoothingDeriv_le (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) (x : ℝ) :
    |gaussianSmoothingDeriv μ h x| ≤ μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h ^ 2) := by
  rw [gaussianSmoothingDeriv_def]
  calc |∫ y, gaussianDensityKernelDeriv h (x - y) ∂μ|
      ≤ ∫ y, |gaussianDensityKernelDeriv h (x - y)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ ∂μ :=
        integral_mono (integrable_gaussianDensityKernelDeriv_sub μ hh x).abs (integrable_const _)
          (fun y ↦ abs_gaussianDensityKernelDeriv_le hh (x - y))
    _ = μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h ^ 2) := by
        rw [integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Differentiating `gaussianSmoothing μ h` yields `gaussianSmoothingDeriv μ h`. -/
theorem hasDerivAt_gaussianSmoothing (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) (x : ℝ) :
    HasDerivAt (gaussianSmoothing μ h) (gaussianSmoothingDeriv μ h x) x := by
  have hF_meas : ∀ᶠ u in 𝓝 x,
      AEStronglyMeasurable (fun y : ℝ ↦ gaussianDensityKernel h (u - y)) μ :=
    Eventually.of_forall fun u ↦ ((continuous_gaussianDensityKernel h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun y : ℝ ↦ gaussianDensityKernelDeriv h (x - y)) μ :=
    ((continuous_gaussianDensityKernelDeriv h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      ‖gaussianDensityKernelDeriv h (u - y)‖ ≤ (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ :=
    ae_of_all _ fun y u _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_gaussianDensityKernelDeriv_le hh (u - y)
  have hdiff : ∀ᵐ y ∂μ, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun v : ℝ ↦ gaussianDensityKernel h (v - y))
        (gaussianDensityKernelDeriv h (u - y)) u :=
    ae_of_all _ fun y u _ ↦ by
      convert (hasDerivAt_gaussianDensityKernel hh (u - y)).comp u
        ((hasDerivAt_id' u).sub_const y) using 1
      all_goals simp [Function.comp_def, sub_eq_add_neg]
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u y ↦ gaussianDensityKernel h (u - y))
    (F' := fun u y ↦ gaussianDensityKernelDeriv h (u - y))
    (x₀ := x) (s := Set.univ) Filter.univ_mem hF_meas
    (integrable_gaussianDensityKernel_sub μ h x) hF'_meas hbound (integrable_const _) hdiff
  rw [show gaussianSmoothing μ h = fun u ↦ ∫ y, gaussianDensityKernel h (u - y) ∂μ from
    funext (gaussianSmoothing_def μ h), gaussianSmoothingDeriv_def]
  exact hD.2

/-- `gaussianSmoothing μ h` is continuous on `ℝ` for finite `μ` and `0 < h`. -/
@[fun_prop]
theorem continuous_gaussianSmoothing (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) : Continuous (gaussianSmoothing μ h) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gaussianSmoothing μ hh x).continuousAt

/-- `gaussianSmoothingDeriv μ h` is continuous on `ℝ` for finite `μ` and `0 < h`. -/
@[fun_prop]
theorem continuous_gaussianSmoothingDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) : Continuous (gaussianSmoothingDeriv μ h) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hF_meas : ∀ᶠ u in 𝓝 x₀, AEStronglyMeasurable
      (fun y : ℝ ↦ gaussianDensityKernelDeriv h (u - y)) μ :=
    Eventually.of_forall fun u ↦ ((continuous_gaussianDensityKernelDeriv h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᶠ u in 𝓝 x₀, ∀ᵐ y ∂μ,
      ‖gaussianDensityKernelDeriv h (u - y)‖ ≤ (Real.sqrt (2 * Real.pi) * h ^ 2)⁻¹ :=
    Eventually.of_forall fun u ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_gaussianDensityKernelDeriv_le hh (u - y)
  have hcont : ∀ᵐ y ∂μ, ContinuousAt (fun u : ℝ ↦ gaussianDensityKernelDeriv h (u - y)) x₀ :=
    ae_of_all _ fun y ↦ (continuous_gaussianDensityKernelDeriv h).continuousAt.comp
      (continuousAt_id.sub continuousAt_const)
  rw [show gaussianSmoothingDeriv μ h = fun u ↦ ∫ y, gaussianDensityKernelDeriv h (u - y) ∂μ from
    funext (gaussianSmoothingDeriv_def μ h)]
  exact continuousAt_of_dominated hF_meas hbound (integrable_const _) hcont

/-- `gaussianSmoothingDeriv μ h` is integrable on `ℝ` for finite `μ` and `0 < h`. -/
theorem integrable_gaussianSmoothingDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (_hh : 0 < h) : Integrable (gaussianSmoothingDeriv μ h) := by
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ gaussianDensityKernelDeriv h (p.1 - p.2))
      (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ gaussianDensityKernelDeriv h (p.1 - p.2))
        (volume.prod μ) :=
      ((continuous_gaussianDensityKernelDeriv h).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · simpa [sub_eq_add_neg] using
        (integrable_gaussianDensityKernelDeriv h).comp_add_right (-y)
    · have hconst : (fun y : ℝ ↦ ∫ x : ℝ, ‖gaussianDensityKernelDeriv h (x - y)‖) =
          fun _ ↦ ∫ u : ℝ, ‖gaussianDensityKernelDeriv h u‖ := by
        ext y
        simpa [sub_eq_add_neg] using
          integral_add_right_eq_self (fun u ↦ ‖gaussianDensityKernelDeriv h u‖) (-y)
      rw [hconst]
      exact integrable_const _
  exact hint_prod.integral_prod_left

/-- `gaussianSmoothingDeriv μ h` belongs to `L²(ℝ)` for finite `μ` and `0 < h`. -/
theorem memLp_gaussianSmoothingDeriv_two (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) : MemLp (gaussianSmoothingDeriv μ h) 2 := by
  have hint := integrable_gaussianSmoothingDeriv μ hh
  let C : ℝ := μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h ^ 2)
  have hsq : Integrable (fun x : ℝ ↦ gaussianSmoothingDeriv μ h x ^ 2) := by
    refine Integrable.mono' (hint.norm.const_mul C)
      (hint.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_right (abs_gaussianSmoothingDeriv_le μ hh x) (abs_nonneg _)
  exact (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr hsq

/-- Gaussian kernel convolution semigroup identity: for `0 < h₁, h₂`,
`∫ y, gaussianDensityKernel h₁ (x - y) * gaussianDensityKernel h₂ y =
gaussianDensityKernel (√(h₁² + h₂²)) x`. -/
theorem gaussianDensityKernel_conv {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (x : ℝ) :
    ∫ y : ℝ, gaussianDensityKernel h₁ (x - y) * gaussianDensityKernel h₂ y =
      gaussianDensityKernel (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) x := by
  set r : ℝ := Real.sqrt (h₁ ^ 2 + h₂ ^ 2)
  have hr2 : r ^ 2 = h₁ ^ 2 + h₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set A : ℝ := r ^ 2 / (2 * h₁ ^ 2 * h₂ ^ 2)
  set B : ℝ := h₂ ^ 2 * x / r ^ 2
  have hA : 0 < A := by positivity
  have hrew : (fun y : ℝ ↦ gaussianDensityKernel h₁ (x - y) * gaussianDensityKernel h₂ y) =
      fun y ↦ ((Real.sqrt (2 * Real.pi) * h₁)⁻¹ * (Real.sqrt (2 * Real.pi) * h₂)⁻¹ *
        Real.exp (-x ^ 2 / (2 * r ^ 2))) * Real.exp (-A * (y - B) ^ 2) := by
    ext y
    rw [gaussianDensityKernel_def, gaussianDensityKernel_def]
    have hexp : -(x - y) ^ 2 / (2 * h₁ ^ 2) + -y ^ 2 / (2 * h₂ ^ 2) =
        -x ^ 2 / (2 * r ^ 2) + -A * (y - B) ^ 2 := by
      dsimp only [A, B]
      rw [hr2]
      field_simp [hh₁.ne', hh₂.ne', hr.ne']
      ring
    calc ((Real.sqrt (2 * Real.pi) * h₁)⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * h₁ ^ 2))) *
          ((Real.sqrt (2 * Real.pi) * h₂)⁻¹ * Real.exp (-y ^ 2 / (2 * h₂ ^ 2)))
        = ((Real.sqrt (2 * Real.pi) * h₁)⁻¹ * (Real.sqrt (2 * Real.pi) * h₂)⁻¹) *
            (Real.exp (-(x - y) ^ 2 / (2 * h₁ ^ 2) + -y ^ 2 / (2 * h₂ ^ 2))) := by
          rw [Real.exp_add]; ring
      _ = ((Real.sqrt (2 * Real.pi) * h₁)⁻¹ * (Real.sqrt (2 * Real.pi) * h₂)⁻¹ *
            Real.exp (-x ^ 2 / (2 * r ^ 2))) * Real.exp (-A * (y - B) ^ 2) := by
          rw [hexp, Real.exp_add]; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun u ↦ Real.exp (-A * u ^ 2)) B,
    integral_gaussian A, gaussianDensityKernel_def]
  have hsq : Real.sqrt (Real.pi / A) = Real.sqrt (2 * Real.pi) * h₁ * h₂ / r := by
    dsimp only [A]
    rw [div_div_eq_mul_div,
      show Real.pi * (2 * h₁ ^ 2 * h₂ ^ 2) / r ^ 2 = (2 * Real.pi) * (h₁ * h₂ / r) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [hsq]
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  field_simp [h2pi, hh₁.ne', hh₂.ne', hr.ne']

/-- Gaussian smoothing semigroup identity: for finite `μ` and `0 < h₁, h₂`,
`∫ z, gaussianSmoothing μ h₁ (x - z) * gaussianDensityKernel h₂ z =
gaussianSmoothing μ (√(h₁² + h₂²)) x`. -/
theorem gaussianSmoothing_conv_gaussianKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (x : ℝ) :
    ∫ z : ℝ, gaussianSmoothing μ h₁ (x - z) * gaussianDensityKernel h₂ z =
      gaussianSmoothing μ (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) x := by
  let g : ℝ → ℝ → ℝ := fun z y ↦ gaussianDensityKernel h₁ (x - z - y) * gaussianDensityKernel h₂ z
  have hmeas : AEStronglyMeasurable (Function.uncurry g) (volume.prod μ) :=
    (((continuous_gaussianDensityKernel h₁).comp
      ((continuous_const.sub continuous_fst).sub continuous_snd)).mul
      ((continuous_gaussianDensityKernel h₂).comp continuous_fst)).aestronglyMeasurable
  have hint_prod : Integrable (Function.uncurry g) (volume.prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · exact (integrable_gaussianDensityKernel_sub μ h₁ (x - z)).mul_const
        (gaussianDensityKernel h₂ z)
    · refine Integrable.mono'
        (((integrable_gaussianDensityKernel h₂).const_mul
          (Real.sqrt (2 * Real.pi) * h₁)⁻¹).const_mul (μ.real Set.univ))
        hmeas.norm.integral_prod_right' (ae_of_all _ fun z ↦ ?_)
      dsimp only [Function.uncurry_apply_pair, g]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ y, ‖gaussianDensityKernel h₁ (x - z - y) * gaussianDensityKernel h₂ z‖ ∂μ
          ≤ ∫ _y, (Real.sqrt (2 * Real.pi) * h₁)⁻¹ * gaussianDensityKernel h₂ z ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensityKernel_nonneg hh₁.le _),
              abs_of_nonneg (gaussianDensityKernel_nonneg hh₂.le _)]
            exact mul_le_mul_of_nonneg_right (gaussianDensityKernel_le hh₁.le _)
              (gaussianDensityKernel_nonneg hh₂.le _)
        _ = μ.real Set.univ *
            ((Real.sqrt (2 * Real.pi) * h₁)⁻¹ * gaussianDensityKernel h₂ z) := by
            rw [integral_const, smul_eq_mul]
  have hswap := integral_integral_swap hint_prod
  simp_rw [gaussianSmoothing_def]
  calc ∫ z : ℝ, (∫ y : ℝ, gaussianDensityKernel h₁ (x - z - y) ∂μ) * gaussianDensityKernel h₂ z
      = ∫ z : ℝ, ∫ y : ℝ,
          gaussianDensityKernel h₁ (x - z - y) * gaussianDensityKernel h₂ z ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [integral_mul_const]
    _ = ∫ y : ℝ,
          (∫ z : ℝ, gaussianDensityKernel h₁ (x - z - y) * gaussianDensityKernel h₂ z) ∂μ := by
        simpa only [Function.uncurry_apply_pair, g] using hswap
    _ = ∫ y : ℝ, gaussianDensityKernel (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) (x - y) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        have hrew :
            (fun z : ℝ ↦ gaussianDensityKernel h₁ (x - z - y) * gaussianDensityKernel h₂ z) =
            fun z ↦ gaussianDensityKernel h₁ ((x - y) - z) * gaussianDensityKernel h₂ z := by
          ext z; ring_nf
        rw [hrew, gaussianDensityKernel_conv hh₁ hh₂ (x - y)]

/-- Gaussian smoothing derivative semigroup identity: for finite `μ` and `0 < h₁, h₂`,
`∫ z, gaussianSmoothingDeriv μ h₁ (x - z) * gaussianDensityKernel h₂ z =
gaussianSmoothingDeriv μ (√(h₁² + h₂²)) x`. -/
theorem gaussianSmoothingDeriv_conv_gaussianKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (x : ℝ) :
    ∫ z : ℝ, gaussianSmoothingDeriv μ h₁ (x - z) * gaussianDensityKernel h₂ z =
      gaussianSmoothingDeriv μ (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) x := by
  have hr : 0 < Real.sqrt (h₁ ^ 2 + h₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR : HasDerivAt
      (fun u ↦ ∫ z : ℝ, gaussianSmoothing μ h₁ (u - z) * gaussianDensityKernel h₂ z)
      (gaussianSmoothingDeriv μ (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) x) x := by
    have hfun : (fun u ↦ ∫ z : ℝ, gaussianSmoothing μ h₁ (u - z) * gaussianDensityKernel h₂ z) =
        gaussianSmoothing μ (Real.sqrt (h₁ ^ 2 + h₂ ^ 2)) :=
      funext (gaussianSmoothing_conv_gaussianKernel μ hh₁ hh₂)
    rw [hfun]
    exact hasDerivAt_gaussianSmoothing μ hr x
  have hL := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun u z ↦ gaussianSmoothing μ h₁ (u - z) * gaussianDensityKernel h₂ z)
    (F' := fun u z ↦ gaussianSmoothingDeriv μ h₁ (u - z) * gaussianDensityKernel h₂ z)
    (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun u ↦
      (((continuous_gaussianSmoothing μ hh₁).comp
        (continuous_const.sub continuous_id)).mul
        (continuous_gaussianDensityKernel h₂)).aestronglyMeasurable)
    (Integrable.mono'
      ((integrable_gaussianDensityKernel h₂).const_mul
        (μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h₁)))
      (((continuous_gaussianSmoothing μ hh₁).comp
        (continuous_const.sub continuous_id)).mul
        (continuous_gaussianDensityKernel h₂)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianSmoothing_nonneg μ hh₁.le _),
          abs_of_nonneg (gaussianDensityKernel_nonneg hh₂.le _)]
        exact mul_le_mul_of_nonneg_right (gaussianSmoothing_le μ hh₁.le _)
          (gaussianDensityKernel_nonneg hh₂.le _)))
    (((continuous_gaussianSmoothingDeriv μ hh₁).comp
      (continuous_const.sub continuous_id)).mul
      (continuous_gaussianDensityKernel h₂)).aestronglyMeasurable
    (ae_of_all _ fun z u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensityKernel_nonneg hh₂.le _)]
      exact mul_le_mul_of_nonneg_right (abs_gaussianSmoothingDeriv_le μ hh₁ _)
        (gaussianDensityKernel_nonneg hh₂.le _))
    ((integrable_gaussianDensityKernel h₂).const_mul
      (μ.real Set.univ / (Real.sqrt (2 * Real.pi) * h₁ ^ 2)))
    (ae_of_all _ fun z u _ ↦ by
      convert ((hasDerivAt_gaussianSmoothing μ hh₁ (u - z)).comp u
        ((hasDerivAt_id' u).sub_const z)).mul_const (gaussianDensityKernel h₂ z) using 1
      all_goals simp [sub_eq_add_neg])
  exact hL.2.unique hR

/-- Affine pushforward scaling for `gaussianSmoothing`: for `0 < ρ`,
`gaussianSmoothing (μ.map (fun y ↦ b + ρ * y)) h x =
ρ⁻¹ * gaussianSmoothing μ (h / ρ) ((x - b) / ρ)`. -/
theorem gaussianSmoothing_map_affine (μ : Measure ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (b h x : ℝ) :
    gaussianSmoothing (μ.map (fun y ↦ b + ρ * y)) h x =
      ρ⁻¹ * gaussianSmoothing μ (h / ρ) ((x - b) / ρ) := by
  have hmeas : AEMeasurable (fun y : ℝ ↦ b + ρ * y) μ :=
    (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
  have hint : AEStronglyMeasurable (fun z : ℝ ↦ gaussianDensityKernel h (x - z))
      (μ.map (fun y ↦ b + ρ * y)) :=
    ((continuous_gaussianDensityKernel h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [gaussianSmoothing_def, gaussianSmoothing_def, integral_map hmeas hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hsub : x - (b + ρ * y) = ρ * ((x - b) / ρ - y) := by field_simp [hρ.ne']; ring
  dsimp only
  rw [hsub, gaussianDensityKernel_mul_left hρ]

/-- Affine pushforward scaling for `gaussianSmoothingDeriv`: for `0 < ρ`,
`gaussianSmoothingDeriv (μ.map (fun y ↦ b + ρ * y)) h x =
ρ⁻¹ ^ 2 * gaussianSmoothingDeriv μ (h / ρ) ((x - b) / ρ)`. -/
theorem gaussianSmoothingDeriv_map_affine (μ : Measure ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (b h x : ℝ) :
    gaussianSmoothingDeriv (μ.map (fun y ↦ b + ρ * y)) h x =
      ρ⁻¹ ^ 2 * gaussianSmoothingDeriv μ (h / ρ) ((x - b) / ρ) := by
  have hmeas : AEMeasurable (fun y : ℝ ↦ b + ρ * y) μ :=
    (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
  have hint : AEStronglyMeasurable (fun z : ℝ ↦ gaussianDensityKernelDeriv h (x - z))
      (μ.map (fun y ↦ b + ρ * y)) :=
    ((continuous_gaussianDensityKernelDeriv h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [gaussianSmoothingDeriv_def, gaussianSmoothingDeriv_def, integral_map hmeas hint,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hsub : x - (b + ρ * y) = ρ * ((x - b) / ρ - y) := by field_simp [hρ.ne']; ring
  dsimp only
  rw [hsub, gaussianDensityKernelDeriv_mul_left hρ]

/-- `L²` scaling of `gaussianSmoothingDeriv` under dilation pushforward `μ.map (ρ * ·)`:
for `0 < ρ`, `∫ x, (gaussianSmoothingDeriv (μ.map (ρ * ·)) h x) ^ 2 =
ρ⁻¹ ^ 3 * ∫ y, (gaussianSmoothingDeriv μ (h / ρ) y) ^ 2`. -/
theorem integral_gaussianSmoothingDeriv_map_mul_sq (μ : Measure ℝ)
    {ρ h : ℝ} (hρ : 0 < ρ) :
    ∫ x : ℝ, (gaussianSmoothingDeriv (μ.map (ρ * ·)) h x) ^ 2 =
      ρ⁻¹ ^ 3 * ∫ y : ℝ, (gaussianSmoothingDeriv μ (h / ρ) y) ^ 2 := by
  have hmap : (fun y : ℝ ↦ ρ * y) = fun y ↦ 0 + ρ * y := by ext y; ring
  have heq : (fun x : ℝ ↦ (gaussianSmoothingDeriv (μ.map (ρ * ·)) h x) ^ 2) =
      fun x ↦ ρ⁻¹ ^ 4 * (gaussianSmoothingDeriv μ (h / ρ) (ρ⁻¹ * x)) ^ 2 := by
    ext x
    rw [hmap, gaussianSmoothingDeriv_map_affine μ hρ 0 h x]
    have hsub : (x - 0) / ρ = ρ⁻¹ * x := by ring
    rw [hsub, mul_pow]
    ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_mul_left (fun y ↦ (gaussianSmoothingDeriv μ (h / ρ) y) ^ 2) ρ⁻¹,
    smul_eq_mul]
  simp only [inv_inv, abs_of_pos hρ, div_eq_mul_inv, mul_comm h ρ⁻¹]
  field_simp [hρ.ne']

/-! #### Heat Equation Regularity and PDE -/

private noncomputable def heatJet (h₀ : ℝ) (a k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (h₀ ^ 2 - p.1) ^ (-(k : ℝ) - 1 / 2) * p.2 ^ a *
    Real.exp (-p.2 ^ 2 / (2 * (h₀ ^ 2 - p.1)))

private lemma heatJet_zero_zero {h₀ t z : ℝ} (ht : t < h₀ ^ 2) :
    heatJet h₀ 0 0 (t, z) = gaussianDensityKernel (Real.sqrt (h₀ ^ 2 - t)) z := by
  have hv : 0 < h₀ ^ 2 - t := sub_pos.mpr ht
  rw [heatJet, gaussianDensityKernel_def, pow_zero, mul_one, Real.sq_sqrt hv.le]
  simp only [Nat.cast_zero, neg_zero, zero_sub]
  rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, mul_inv]

private lemma continuousOn_heatJet (h₀ : ℝ) (a k : ℕ) :
    ContinuousOn (heatJet h₀ a k) (Set.Iio (h₀ ^ 2) ×ˢ Set.univ) := by
  intro p hp
  have hv : 0 < h₀ ^ 2 - p.1 := sub_pos.mpr hp.1
  have hv_ne : h₀ ^ 2 - p.1 ≠ 0 := hv.ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold heatJet
  refine (((continuousAt_const.mul ((continuousAt_const.sub continuousAt_fst).rpow_const
    (Or.inl hv_ne))).mul (continuousAt_snd.pow a)).mul ?_)
  exact Real.continuous_exp.continuousAt.comp
    (((continuousAt_snd.pow 2).neg).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_fst))
      (mul_pos two_pos hv).ne')

private lemma abs_pow_mul_exp_neg_div_le (a : ℕ) {C : ℝ} (hC : 0 < C) (z : ℝ) :
    |z| ^ a * Real.exp (-z ^ 2 / (2 * C)) ≤ 1 + (4 * C) ^ a * (a.factorial : ℝ) := by
  have h1 : |z| ^ a ≤ 1 + |z| ^ (2 * a) := by
    rcases le_or_gt |z| 1 with hz | hz
    · exact le_trans (pow_le_one₀ (abs_nonneg z) hz) (le_add_of_nonneg_right (by positivity))
    · have ha : a ≤ 2 * a := by omega
      exact le_trans (pow_le_pow_right₀ hz.le ha) (le_add_of_nonneg_left zero_le_one)
  have hu : 0 ≤ z ^ 2 / (4 * C) := by positivity
  have h2 : (z ^ 2 / (4 * C)) ^ a / (a.factorial : ℝ) ≤ Real.exp (z ^ 2 / (4 * C)) :=
    Real.pow_div_factorial_le_exp _ hu a
  have h3 : |z| ^ (2 * a) ≤ (4 * C) ^ a * (a.factorial : ℝ) * Real.exp (z ^ 2 / (4 * C)) := by
    have hpow : |z| ^ (2 * a) = (4 * C) ^ a * (z ^ 2 / (4 * C)) ^ a := by
      rw [pow_mul, sq_abs, ← mul_pow]; field_simp [hC.ne']
    rw [hpow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < a.factorial)).mp h2 |>.trans_eq (mul_comm _ _)
  have h4 : |z| ^ a ≤ (1 + (4 * C) ^ a * (a.factorial : ℝ)) * Real.exp (z ^ 2 / (4 * C)) := by
    have hexp : 1 ≤ Real.exp (z ^ 2 / (4 * C)) := Real.one_le_exp hu
    nlinarith [show 0 ≤ (4 * C) ^ a * (a.factorial : ℝ) from by positivity]
  calc |z| ^ a * Real.exp (-z ^ 2 / (2 * C))
      ≤ ((1 + (4 * C) ^ a * (a.factorial : ℝ)) * Real.exp (z ^ 2 / (4 * C))) *
          Real.exp (-z ^ 2 / (2 * C)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = (1 + (4 * C) ^ a * (a.factorial : ℝ)) * Real.exp (-z ^ 2 / (4 * C)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 + (4 * C) ^ a * (a.factorial : ℝ) := by
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        rw [neg_div]
        exact neg_nonpos.mpr hu

private lemma heatJet_bound (h₀ : ℝ) (a k : ℕ) {t₀ : ℝ} (ht₀ : t₀ < h₀ ^ 2) :
    ∃ δ > 0, ∃ M : ℝ, t₀ + δ < h₀ ^ 2 ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ z : ℝ, |heatJet h₀ a k (t, z)| ≤ M := by
  let δ : ℝ := (h₀ ^ 2 - t₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let c : ℝ := h₀ ^ 2 - (t₀ + δ)
  let C : ℝ := h₀ ^ 2 - (t₀ - δ)
  have hc : 0 < c := by dsimp only [c, δ]; linarith
  have hC : 0 < C := by dsimp only [C, δ]; linarith
  refine ⟨δ, hδ, (Real.sqrt (2 * Real.pi))⁻¹ * c ^ (-(k : ℝ) - 1 / 2) *
      (1 + (4 * C) ^ a * (a.factorial : ℝ)), by dsimp only [δ]; linarith, fun t ht z ↦ ?_⟩
  have htc : c ≤ h₀ ^ 2 - t := by dsimp only [c]; linarith [ht.2]
  have htC : h₀ ^ 2 - t ≤ C := by dsimp only [C]; linarith [ht.1]
  have hv : 0 < h₀ ^ 2 - t := hc.trans_le htc
  have hrpow : (h₀ ^ 2 - t) ^ (-(k : ℝ) - 1 / 2) ≤ c ^ (-(k : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos hc htc (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hexp : Real.exp (-z ^ 2 / (2 * (h₀ ^ 2 - t))) ≤ Real.exp (-z ^ 2 / (2 * C)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity)
      (mul_le_mul_of_nonneg_left htC two_pos.le)
  rw [heatJet, abs_mul, abs_mul, abs_mul, abs_inv,
    abs_of_pos (Real.sqrt_pos.mpr Real.two_pi_pos),
    abs_of_pos (Real.rpow_pos_of_pos hv _), abs_pow, abs_of_pos (Real.exp_pos _)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (h₀ ^ 2 - t) ^ (-(k : ℝ) - 1 / 2) * |z| ^ a *
        Real.exp (-z ^ 2 / (2 * (h₀ ^ 2 - t)))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * c ^ (-(k : ℝ) - 1 / 2) *
          (|z| ^ a * Real.exp (-z ^ 2 / (2 * C))) := by
        rw [mul_assoc ((Real.sqrt (2 * Real.pi))⁻¹ * _)]
        gcongr
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * c ^ (-(k : ℝ) - 1 / 2) *
          (1 + (4 * C) ^ a * (a.factorial : ℝ)) := by
        gcongr
        exact abs_pow_mul_exp_neg_div_le a hC z

private lemma hasFDerivAt_heatJet (h₀ : ℝ) (a k : ℕ) {p : ℝ × ℝ} (hp : p.1 < h₀ ^ 2) (y : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ heatJet h₀ a k (q.1, q.2 - y))
      ((((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (p.1, p.2 - y) -
          (1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (p.1, p.2 - y)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a : ℝ) * heatJet h₀ (a - 1) k (p.1, p.2 - y) -
          heatJet h₀ (a + 1) (k + 1) (p.1, p.2 - y)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hv : 0 < h₀ ^ 2 - p.1 := sub_pos.mpr hp
  have hv_ne : h₀ ^ 2 - p.1 ≠ 0 := hv.ne'
  have hv_der : HasFDerivAt (fun q : ℝ × ℝ ↦ h₀ ^ 2 - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (p := p)).const_sub (h₀ ^ 2)
  have hz_der : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - y)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (p := p)).sub_const y
  have hrpow_der := (@Real.hasDerivAt_rpow_const (h₀ ^ 2 - p.1) (-(k : ℝ) - 1 / 2)
    (Or.inl hv_ne)).comp_hasFDerivAt p hv_der
  have hpow_der := (hasDerivAt_pow a (p.2 - y)).comp_hasFDerivAt p hz_der
  have hnum := ((hasDerivAt_pow 2 (p.2 - y)).comp_hasFDerivAt p hz_der).neg
  have hden := hv_der.const_mul 2
  have hinv := (hasDerivAt_inv (mul_pos two_pos hv).ne').comp_hasFDerivAt p hden
  have harg_der := hnum.mul hinv
  have hexp_der := harg_der.exp
  have hprod := (((hrpow_der.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul hpow_der).mul hexp_der)
  convert hprod using 1
  · ext q
    simp only [heatJet, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, div_eq_mul_inv]
  · ext
    all_goals
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        add_apply, smul_apply, neg_apply, smul_eq_mul,
        Pi.mul_apply, Pi.neg_apply, heatJet]
      have hr2 : (h₀ ^ 2 - p.1) ^ (-((k + 2 : ℕ) : ℝ) - 1 / 2) =
          (h₀ ^ 2 - p.1) ^ (-(k : ℝ) - 1 / 2) * (h₀ ^ 2 - p.1) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hv]; push_cast; ring_nf
      have hr3 : (h₀ ^ 2 - p.1) ^ (-((k + 1 : ℕ) : ℝ) - 1 / 2) =
          (h₀ ^ 2 - p.1) ^ (-(k : ℝ) - 1 / 2) * (h₀ ^ 2 - p.1)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hv]; push_cast; ring_nf
      have hp2 : (p.2 - y) ^ (a + 2) = (p.2 - y) ^ a * (p.2 - y) ^ 2 := by ring
      have hp1 : (p.2 - y) ^ (a + 1) = (p.2 - y) ^ a * (p.2 - y) := by ring
      rw [hr2, hr3, hp2, hp1]
      have hneg2 : (h₀ ^ 2 - p.1) ^ (-2 : ℝ) = ((h₀ ^ 2 - p.1) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hv.le]; norm_cast
      have hr1 : (h₀ ^ 2 - p.1) ^ (-(k : ℝ) - 1 / 2 - 1) =
          (h₀ ^ 2 - p.1) ^ (-(k : ℝ) - 1 / 2) * (h₀ ^ 2 - p.1)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hv]; ring_nf
      rw [hr1, hneg2]
      field_simp [hv_ne]
      ring

private noncomputable def heatJetIntegral (μ : Measure ℝ) (h₀ : ℝ) (a k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∫ y : ℝ, heatJet h₀ a k (p.1, p.2 - y) ∂μ

private lemma integrable_heatJet_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (h₀ : ℝ) (a k : ℕ)
    {p : ℝ × ℝ} (hp : p.1 < h₀ ^ 2) :
    Integrable (fun y : ℝ ↦ heatJet h₀ a k (p.1, p.2 - y)) μ := by
  obtain ⟨δ, hδ, M, _, hM⟩ := heatJet_bound h₀ a k hp
  refine Integrable.of_bound
    ((continuousOn_heatJet h₀ a k).comp_continuous
      (continuous_const.prodMk (continuous_const.sub continuous_id))
      (fun y ↦ ⟨hp, Set.mem_univ _⟩)).aestronglyMeasurable M
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM p.1 ⟨by linarith, by linarith⟩ (p.2 - y)

private lemma hasFDerivAt_heatJetIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (h₀ : ℝ)
    (a k : ℕ) {p : ℝ × ℝ} (hp : p.1 < h₀ ^ 2) :
    HasFDerivAt (heatJetIntegral μ h₀ a k)
      ((((k : ℝ) + 1 / 2) * heatJetIntegral μ h₀ a (k + 1) p -
          (1 / 2 : ℝ) * heatJetIntegral μ h₀ (a + 2) (k + 2) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a : ℝ) * heatJetIntegral μ h₀ (a - 1) k p -
          heatJetIntegral μ h₀ (a + 1) (k + 1) p) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨δ₁, hδ₁, M₁, h1, hM₁⟩ := heatJet_bound h₀ a (k + 1) hp
  obtain ⟨δ₂, hδ₂, M₂, h2, hM₂⟩ := heatJet_bound h₀ (a + 2) (k + 2) hp
  obtain ⟨δ₃, hδ₃, M₃, h3, hM₃⟩ := heatJet_bound h₀ (a - 1) k hp
  obtain ⟨δ₄, hδ₄, M₄, h4, hM₄⟩ := heatJet_bound h₀ (a + 1) (k + 1) hp
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have hδ₁_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂_le : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃_le : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄_le : δ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_lt : p.1 + δ < h₀ ^ 2 := by linarith
  let U : Set (ℝ × ℝ) := Set.Ioo (p.1 - δ) (p.1 + δ) ×ˢ Set.univ
  have hU_mem : U ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q y ↦ heatJet h₀ a k (q.1, q.2 - y)
  let F' : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q y ↦
    (((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (q.1, q.2 - y) -
        (1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (q.1, q.2 - y)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((a : ℝ) * heatJet h₀ (a - 1) k (q.1, q.2 - y) -
        heatJet h₀ (a + 1) (k + 1) (q.1, q.2 - y)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  let B : ℝ := (((k : ℝ) + 1 / 2) * M₁ + (1 / 2 : ℝ) * M₂) *
      ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    ((a : ℝ) * M₃ + M₄) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hF_meas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (F q) μ :=
    Eventually.mono hU_mem fun q hq ↦
      ((continuousOn_heatJet h₀ a k).comp_continuous
        (continuous_const.prodMk (continuous_const.sub continuous_id))
        (fun y ↦ ⟨hq.1.2.trans hδ_lt, Set.mem_univ _⟩)).aestronglyMeasurable
  have hF_int : Integrable (F p) μ := integrable_heatJet_sub μ h₀ a k hp
  have hF'_meas : AEStronglyMeasurable (F' p) μ := by
    have hm : ∀ a' k', AEStronglyMeasurable (fun y : ℝ ↦ heatJet h₀ a' k' (p.1, p.2 - y)) μ :=
      fun a' k' ↦ (integrable_heatJet_sub μ h₀ a' k' hp).aestronglyMeasurable
    exact (((((hm a (k + 1)).const_mul _).sub
      ((hm (a + 2) (k + 2)).const_mul _)).smul_const _).add
      ((((hm (a - 1) k).const_mul _).sub (hm (a + 1) (k + 1))).smul_const _))
  have hF'_bound : ∀ᵐ y ∂μ, ∀ q ∈ U, ‖F' q y‖ ≤ B := ae_of_all _ fun y q hq ↦ by
    have hq1 : q.1 ∈ Set.Ioo (p.1 - δ₁) (p.1 + δ₁) := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hq2 : q.1 ∈ Set.Ioo (p.1 - δ₂) (p.1 + δ₂) := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hq3 : q.1 ∈ Set.Ioo (p.1 - δ₃) (p.1 + δ₃) := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hq4 : q.1 ∈ Set.Ioo (p.1 - δ₄) (p.1 + δ₄) := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    calc ‖F' q y‖
        ≤ ‖(((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (q.1, q.2 - y) -
              (1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (q.1, q.2 - y)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖((a : ℝ) * heatJet h₀ (a - 1) k (q.1, q.2 - y) -
              heatJet h₀ (a + 1) (k + 1) (q.1, q.2 - y)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ B := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hb1 : |((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (q.1, q.2 - y) -
                (1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (q.1, q.2 - y)| ≤
              ((k : ℝ) + 1 / 2) * M₁ + (1 / 2 : ℝ) * M₂ := by
            calc _ ≤ |((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (q.1, q.2 - y)| +
                  |(1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (q.1, q.2 - y)| := abs_sub _ _
              _ ≤ ((k : ℝ) + 1 / 2) * M₁ + (1 / 2 : ℝ) * M₂ := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2),
                    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
                  gcongr
                  · exact hM₁ q.1 hq1 (q.2 - y)
                  · exact hM₂ q.1 hq2 (q.2 - y)
          have hb2 : |(a : ℝ) * heatJet h₀ (a - 1) k (q.1, q.2 - y) -
                heatJet h₀ (a + 1) (k + 1) (q.1, q.2 - y)| ≤ (a : ℝ) * M₃ + M₄ := by
            calc _ ≤ |(a : ℝ) * heatJet h₀ (a - 1) k (q.1, q.2 - y)| +
                  |heatJet h₀ (a + 1) (k + 1) (q.1, q.2 - y)| := abs_sub _ _
              _ ≤ (a : ℝ) * M₃ + M₄ := by
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
                  gcongr
                  · exact hM₃ q.1 hq3 (q.2 - y)
                  · exact hM₄ q.1 hq4 (q.2 - y)
          dsimp only [B]
          gcongr
  have hF_diff : ∀ᵐ y ∂μ, ∀ q ∈ U, HasFDerivAt (fun x ↦ F x y) (F' q y) q :=
    ae_of_all _ fun y q hq ↦ hasFDerivAt_heatJet h₀ a k (hq.1.2.trans hδ_lt) y
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    hU_mem hF_meas hF_int hF'_meas hF'_bound (integrable_const B) hF_diff
  have hint_eq : ∫ y : ℝ, F' p y ∂μ =
      (((k : ℝ) + 1 / 2) * heatJetIntegral μ h₀ a (k + 1) p -
          (1 / 2 : ℝ) * heatJetIntegral μ h₀ (a + 2) (k + 2) p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a : ℝ) * heatJetIntegral μ h₀ (a - 1) k p -
          heatJetIntegral μ h₀ (a + 1) (k + 1) p) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h1' := integrable_heatJet_sub μ h₀ a (k + 1) hp
    have h2' := integrable_heatJet_sub μ h₀ (a + 2) (k + 2) hp
    have h3' := integrable_heatJet_sub μ h₀ (a - 1) k hp
    have h4' := integrable_heatJet_sub μ h₀ (a + 1) (k + 1) hp
    have hL1 : Integrable (fun y : ℝ ↦
        (((k : ℝ) + 1 / 2) * heatJet h₀ a (k + 1) (p.1, p.2 - y) -
          (1 / 2 : ℝ) * heatJet h₀ (a + 2) (k + 2) (p.1, p.2 - y)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) μ :=
      ((h1'.const_mul _).sub (h2'.const_mul _)).smul_const _
    have hL2 : Integrable (fun y : ℝ ↦
        ((a : ℝ) * heatJet h₀ (a - 1) k (p.1, p.2 - y) -
          heatJet h₀ (a + 1) (k + 1) (p.1, p.2 - y)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) μ :=
      ((h3'.const_mul _).sub h4').smul_const _
    dsimp only [F', heatJetIntegral]
    rw [integral_add hL1 hL2, integral_smul_const, integral_smul_const,
      integral_sub (h1'.const_mul _) (h2'.const_mul _),
      integral_sub (h3'.const_mul _) h4',
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hint_eq] at hD
  exact hD

private lemma continuousOn_heatJetIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (h₀ : ℝ)
    (a k : ℕ) :
    ContinuousOn (heatJetIntegral μ h₀ a k) (Set.Iio (h₀ ^ 2) ×ˢ Set.univ) :=
  fun _ hp ↦ (hasFDerivAt_heatJetIntegral μ h₀ a k hp.1).continuousAt.continuousWithinAt

private lemma contDiffOn_heatJetIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (h₀ : ℝ) :
    ∀ (n : ℕ) (a k : ℕ),
      ContDiffOn ℝ n (heatJetIntegral μ h₀ a k) (Set.Iio (h₀ ^ 2) ×ˢ Set.univ)
  | 0, a, k => contDiffOn_zero.mpr (continuousOn_heatJetIntegral μ h₀ a k)
  | n + 1, a, k => by
      have hopen : IsOpen (Set.Iio (h₀ ^ 2) ×ˢ (Set.univ : Set ℝ)) :=
        isOpen_Iio.prod isOpen_univ
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun p hp ↦ (hasFDerivAt_heatJetIntegral μ h₀ a k hp.1).differentiableAt
        |>.differentiableWithinAt, fun hω ↦ by simp at hω, ?_⟩
      let L₁ : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      let L₂ : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      let g : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p ↦
        L₁ (((k : ℝ) + 1 / 2) * heatJetIntegral μ h₀ a (k + 1) p -
          (1 / 2 : ℝ) * heatJetIntegral μ h₀ (a + 2) (k + 2) p) +
        L₂ ((a : ℝ) * heatJetIntegral μ h₀ (a - 1) k p -
          heatJetIntegral μ h₀ (a + 1) (k + 1) p)
      have hg_eq : Set.EqOn (fderiv ℝ (heatJetIntegral μ h₀ a k)) g
          (Set.Iio (h₀ ^ 2) ×ˢ Set.univ) := fun p hp ↦ by
        rw [(hasFDerivAt_heatJetIntegral μ h₀ a k hp.1).fderiv]
        refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
        simp [g, L₁, L₂]
      refine ContDiffOn.congr ?_ hg_eq
      have ih₁ := contDiffOn_heatJetIntegral μ h₀ n a (k + 1)
      have ih₂ := contDiffOn_heatJetIntegral μ h₀ n (a + 2) (k + 2)
      have ih₃ := contDiffOn_heatJetIntegral μ h₀ n (a - 1) k
      have ih₄ := contDiffOn_heatJetIntegral μ h₀ n (a + 1) (k + 1)
      exact (L₁.contDiff.comp_contDiffOn
        ((contDiffOn_const.mul ih₁).sub (contDiffOn_const.mul ih₂))).add
        (L₂.contDiff.comp_contDiffOn ((contDiffOn_const.mul ih₃).sub ih₄))

/-- Smoothness of the Gaussian heat solution `u(t, x) = gaussianSmoothing μ (√(h₀² - t)) x`
on `Set.Iio (h₀ ^ 2) ×ˢ Set.univ`. -/
theorem contDiffOn_gaussianSmoothing_heat (μ : Measure ℝ) [IsFiniteMeasure μ] (h₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - p.1)) p.2)
      (Set.Iio (h₀ ^ 2) ×ˢ Set.univ) := by
  have heq : Set.EqOn
      (fun p : ℝ × ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - p.1)) p.2)
      (heatJetIntegral μ h₀ 0 0) (Set.Iio (h₀ ^ 2) ×ˢ Set.univ) := by
    intro p hp
    dsimp only
    rw [gaussianSmoothing_def, heatJetIntegral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (heatJet_zero_zero hp.1).symm
  refine (contDiffOn_infty.mpr fun n ↦ ?_).congr heq
  exact contDiffOn_heatJetIntegral μ h₀ n 0 0

private lemma hasDerivAt_gaussianSmoothing_heat_time_aux (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h₀ t : ℝ} (ht : t < h₀ ^ 2) (x : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t')) x)
      ((1 / 2 : ℝ) * heatJetIntegral μ h₀ 0 1 (t, x) -
        (1 / 2 : ℝ) * heatJetIntegral μ h₀ 2 2 (t, x)) t := by
  have hcomp := (hasFDerivAt_heatJetIntegral μ h₀ 0 0 ht (p := (t, x))).comp_hasDerivAt t
    ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt
  have heq : ∀ᶠ t' in 𝓝 t,
      gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t')) x = heatJetIntegral μ h₀ 0 0 (t', x) := by
    filter_upwards [(isOpen_Iio.mem_nhds ht)] with t' ht'
    rw [gaussianSmoothing_def, heatJetIntegral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (heatJet_zero_zero ht').symm)
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  simp

/-- Heat equation PDE for `u(t, x) = gaussianSmoothing μ (√(h₀² - t)) x`:
`∂_t u(t, x) + (1 / 2) ∂_x^2 u(t, x) = 0` on `t < h₀ ^ 2`. -/
theorem gaussianSmoothing_heat_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h₀ t : ℝ} (ht : t < h₀ ^ 2) (x : ℝ) :
    deriv (fun t' : ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t')) x) t +
      (1 / 2 : ℝ) * deriv (fun x' : ℝ ↦
        deriv (gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t))) x') x = 0 := by
  have hdt := (hasDerivAt_gaussianSmoothing_heat_time_aux μ ht x).deriv
  have hdx1 : (fun x' : ℝ ↦ deriv (gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t))) x') =
      fun x' ↦ -heatJetIntegral μ h₀ 1 1 (t, x') := by
    ext x'
    have hd := (hasFDerivAt_heatJetIntegral μ h₀ 0 0 ht (p := (t, x'))).comp_hasDerivAt x'
      ((hasDerivAt_const x' t).hasFDerivAt.prodMk (hasDerivAt_id' x').hasFDerivAt).hasDerivAt
    have heq : (fun z : ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t)) z) =
        fun z ↦ heatJetIntegral μ h₀ 0 0 (t, z) := by
      ext z
      rw [gaussianSmoothing_def, heatJetIntegral]
      refine integral_congr_ae (ae_of_all _ fun y ↦ (heatJet_zero_zero ht).symm)
    have h1 : deriv (fun z : ℝ ↦ gaussianSmoothing μ (Real.sqrt (h₀ ^ 2 - t)) z) x' =
        deriv (heatJetIntegral μ h₀ 0 0 ∘ Prod.mk t) x' := by
      rw [heq]; rfl
    rw [h1, hd.deriv]
    simp
  have hdx2 : deriv (fun x' : ℝ ↦ -heatJetIntegral μ h₀ 1 1 (t, x')) x =
      -(heatJetIntegral μ h₀ 0 1 (t, x) - heatJetIntegral μ h₀ 2 2 (t, x)) := by
    have hd := ((hasFDerivAt_heatJetIntegral μ h₀ 1 1 ht (p := (t, x))).comp_hasDerivAt x
      ((hasDerivAt_const x t).hasFDerivAt.prodMk
        (hasDerivAt_id' x).hasFDerivAt).hasDerivAt).neg
    have hneg : (fun x' : ℝ ↦ -heatJetIntegral μ h₀ 1 1 (t, x')) =
        -(heatJetIntegral μ h₀ 1 1 ∘ Prod.mk t) := rfl
    rw [hneg, hd.deriv]
    simp
  rw [hdt, hdx1, hdx2]
  ring

/-! #### Plancherel Identity and L² Monotonicity -/

private lemma integral_norm_sq_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have hnorm_sq_eq : ∀ u : Lp (α := E) ℂ 2 volume, ‖u‖ ^ 2 = ∫ x : E, ‖u x‖ ^ 2 := by
    intro u
    have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (u x)
  have heq : ‖(𝓕 (hg₂.toLp g) : Lp (α := E) ℂ 2 volume)‖ ^ 2 = ‖hg₂.toLp g‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  have h1 : ‖(𝓕 (hg₂.toLp g) : Lp (α := E) ℂ 2 volume)‖ ^ 2 = ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae
      ((hg.coeFn_fourier_toLp hg₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have h2 : ‖hg₂.toLp g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae (hg₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  linarith

private lemma fourier_gaussianDensityKernel {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (gaussianDensityKernel h u : ℂ)) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) := by
  let b : ℂ := ((1 / (2 * Real.pi * h ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by
    dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hfg := congrFun (fourier_gaussian_pi hb) ξ
  have hfun : (fun u : ℝ ↦ (gaussianDensityKernel h u : ℂ)) =
      fun u : ℝ ↦ ((Real.sqrt (2 * Real.pi) * h)⁻¹ : ℂ) *
        Complex.exp (-Real.pi * b * (u : ℂ) ^ 2) := by
    ext u
    rw [gaussianDensityKernel_def, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    · push_cast; rfl
    · congr 1
      dsimp only [b]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      field_simp [hpi, hh_c]
  rw [hfun, Real.fourier_eq']
  rw [Real.fourier_eq'] at hfg
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at hfg ⊢
  have hpull : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
        (((Real.sqrt (2 * Real.pi) * h)⁻¹ : ℂ) *
          Complex.exp (-Real.pi * b * (v : ℂ) ^ 2))) =
      ((Real.sqrt (2 * Real.pi) * h)⁻¹ : ℂ) *
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
          Complex.exp (-Real.pi * b * (v : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    ring
  rw [hpull]
  have hfg' : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (ξ * v)) * Complex.I) *
      Complex.exp (-Real.pi * b * (v : ℂ) ^ 2) =
      1 / b ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi / b * (ξ : ℂ) ^ 2) := hfg
  rw [hfg']
  have hsqrt : b ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * h)⁻¹ : ℂ) := by
    have hpos : 0 ≤ 1 / (2 * Real.pi * h ^ 2) := by positivity
    rw [show b = ((1 / (2 * Real.pi * h ^ 2) : ℝ) : ℂ) from rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow,
      one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
    push_cast; rfl
  have hne : ((Real.sqrt (2 * Real.pi) * h : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr Real.two_pi_pos) hh).ne'
  rw [hsqrt, one_div, inv_inv, ← mul_assoc, show ((Real.sqrt (2 * Real.pi) : ℂ) * (h : ℂ)) =
    ((Real.sqrt (2 * Real.pi) * h : ℝ) : ℂ) by push_cast; rfl, inv_mul_cancel₀ hne, one_mul]
  congr 1
  dsimp only [b]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hpi, hh_c]

private lemma fourier_gaussianDensityKernelDeriv {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (gaussianDensityKernelDeriv h u : ℂ)) ξ =
      (2 * Real.pi * Complex.I * ξ) * Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) := by
  let F : ℝ → ℂ := fun u ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
    (gaussianDensityKernel h u : ℂ)
  let F' : ℝ → ℂ := fun u ↦ (-2 * Real.pi * Complex.I * ξ) * F u +
    Complex.exp (-2 * Real.pi * Complex.I * ξ * u) * (gaussianDensityKernelDeriv h u : ℂ)
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * v))
        ((-2 * Real.pi * Complex.I * ξ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * u)) u := by
      have hl : HasDerivAt (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * ξ) * (v : ℂ))
          (-2 * Real.pi * Complex.I * ξ) u := by
        simpa [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-2 * Real.pi * Complex.I * ξ)
      convert hl.cexp using 1
      ring
    have h2 : HasDerivAt (fun v : ℝ ↦ (gaussianDensityKernel h v : ℂ))
        (gaussianDensityKernelDeriv h u : ℂ) u := by
      convert (Complex.ofRealCLM.hasFDerivAt (x := gaussianDensityKernel h u)).comp_hasDerivAt u
        (hasDerivAt_gaussianDensityKernel hh u) using 1
      · ext v; rfl
      · rfl
    convert h1.mul h2 using 1
    simp only [F, F']; ring
  have hnorm_cexp : ∀ u : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * ξ * u)‖ = 1 := fun u ↦ by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) =
      ((-2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_int : Integrable F := by
    refine Integrable.mono' (integrable_gaussianDensityKernel h).norm
      (((Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
        (continuous_gaussianDensityKernel h)))).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [F]
    rw [norm_mul, hnorm_cexp u, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2_int : Integrable (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
      (gaussianDensityKernelDeriv h u : ℂ)) :=
    Integrable.mono' (integrable_gaussianDensityKernelDeriv h).norm
      (((Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
        (continuous_gaussianDensityKernelDeriv h)))).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [norm_mul, hnorm_cexp u, one_mul, Complex.norm_real, Real.norm_eq_abs])
  have hF'_int : Integrable F' := (hF_int.const_mul _).add h2_int
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hadd : ∫ u : ℝ, F' u =
      (-2 * Real.pi * Complex.I * ξ) * (∫ u : ℝ, F u) +
        ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
          (gaussianDensityKernelDeriv h u : ℂ) := by
    dsimp only [F']
    rw [integral_add (hF_int.const_mul _) h2_int, integral_const_mul]
  have hF_eq : ∫ u : ℝ, F u = 𝓕 (fun u : ℝ ↦ (gaussianDensityKernel h u : ℂ)) ξ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [F, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) =
      ((-2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_comm]
  have hFd_eq : ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
      (gaussianDensityKernelDeriv h u : ℂ) =
      𝓕 (fun u : ℝ ↦ (gaussianDensityKernelDeriv h u : ℂ)) ξ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) =
      ((-2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_comm]
  rw [hzero] at hadd
  rw [← hFd_eq]
  have hcalc : ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
      (gaussianDensityKernelDeriv h u : ℂ) = (2 * Real.pi * Complex.I * ξ) * ∫ u : ℝ, F u := by
    calc ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
          (gaussianDensityKernelDeriv h u : ℂ)
        = 0 - (-2 * Real.pi * Complex.I * ξ) * (∫ u : ℝ, F u) :=
          eq_sub_of_add_eq' hadd.symm
      _ = (2 * Real.pi * Complex.I * ξ) * ∫ u : ℝ, F u := by ring
  rw [hcalc, hF_eq, fourier_gaussianDensityKernel hh ξ]

private lemma fourier_gaussianSmoothingDeriv_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (gaussianSmoothingDeriv μ h x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * ξ) * Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) *
        ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂μ := by
  rw [Real.fourier_eq']
  let g : ℝ → ℝ → ℂ := fun x y ↦
    Complex.exp (-2 * Real.pi * Complex.I * ξ * x) * (gaussianDensityKernelDeriv h (x - y) : ℂ)
  have hint_prod : Integrable (Function.uncurry g) (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry g) (volume.prod μ) :=
      (((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ξ * x)).comp continuous_fst).mul
        (Complex.continuous_ofReal.comp ((continuous_gaussianDensityKernelDeriv h).comp
          (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · refine Integrable.mono' ((integrable_gaussianDensityKernelDeriv h).norm.comp_add_right (-y))
        (((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ξ * x) *
            (gaussianDensityKernelDeriv h (x - y) : ℂ))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.uncurry_apply_pair, g]
      rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ) =
        ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, sub_eq_add_neg,
        Real.norm_eq_abs]
    · have hconst : (fun y : ℝ ↦ ∫ x : ℝ, ‖g x y‖) =
          fun _ ↦ ∫ u : ℝ, |gaussianDensityKernelDeriv h u| := by
        ext y
        have heq : (fun x : ℝ ↦ ‖g x y‖) = fun x ↦ |gaussianDensityKernelDeriv h (x + (-y))| := by
          ext x
          dsimp only [g]
          rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ) =
            ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            sub_eq_add_neg]
        rw [heq]
        exact integral_add_right_eq_self (fun u ↦ |gaussianDensityKernelDeriv h u|) (-y)
      simpa only [Function.uncurry_apply_pair] using
        (show Integrable (fun y : ℝ ↦ ∫ x : ℝ, ‖g x y‖) μ by rw [hconst]; exact integrable_const _)
  have hfx : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) •
        (gaussianSmoothingDeriv μ h x : ℂ)) =
      fun x ↦ ∫ y : ℝ, g x y ∂μ := by
    ext x
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, gaussianSmoothingDeriv_def]
    rw [← Complex.ofRealCLM_apply (∫ y : ℝ, gaussianDensityKernelDeriv h (x - y) ∂μ),
      ← Complex.ofRealCLM.integral_comp_comm (integrable_gaussianDensityKernelDeriv_sub μ hh x),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Complex.ofRealCLM_apply, g]
    rw [show ((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I =
      -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ) by push_cast; ring]
  rw [hfx]
  have hswap := integral_integral_swap hint_prod
  rw [hswap]
  have hinner : ∀ y : ℝ, (∫ x : ℝ, g x y) =
      Complex.exp (-2 * Real.pi * Complex.I * ξ * y) *
        ((2 * Real.pi * Complex.I * ξ) * Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2)) := by
    intro y
    have hshift : (fun x : ℝ ↦ g x y) = fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * y) *
        (Complex.exp (-2 * Real.pi * Complex.I * ξ * ((x - y : ℝ) : ℂ)) *
          (gaussianDensityKernelDeriv h (x - y) : ℂ)) := by
      ext x; dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hshift, integral_const_mul]
    congr 1
    have hsub := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
        (gaussianDensityKernelDeriv h u : ℂ)) (-y)
    have hsub' : ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * ((x - y : ℝ) : ℂ)) *
          (gaussianDensityKernelDeriv h (x - y) : ℂ) =
        ∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * u) *
          (gaussianDensityKernelDeriv h u : ℂ) := by
      simpa [sub_eq_add_neg] using hsub
    rw [hsub', ← fourier_gaussianDensityKernelDeriv hh ξ, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show ((-2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I =
      -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) by push_cast; ring, mul_comm]
  simp_rw [hinner]
  rw [integral_mul_const]
  ring

private lemma norm_sq_fourier_gaussianSmoothingDeriv (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ (gaussianSmoothingDeriv μ h x : ℂ)) ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * (ξ ^ 2 *
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂μ‖ ^ 2 *
          Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2)) := by
  rw [fourier_gaussianSmoothingDeriv_eq μ hh ξ, norm_mul, norm_mul, mul_pow, mul_pow]
  have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ξ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one,
      mul_pow, mul_pow, sq_abs]
    ring
  have h2 : ‖Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (ξ : ℂ) ^ 2)‖ ^ 2 =
      Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) := by
    rw [show (-2 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (ξ : ℂ) ^ 2) =
      ((-2 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
    congr 1; ring
  rw [h1, h2]
  ring

/-- **Plancherel Identity** for `gaussianSmoothingDeriv`: for finite `μ` on `ℝ` and `0 < h`,
`∫ x, (gaussianSmoothingDeriv μ h x) ^ 2 =
4 * π² * ∫ ξ, ξ² * ‖∫ y, exp(-2π i ξ y) ∂μ‖² * exp(-4 π² h² ξ²)`. -/
theorem integral_gaussianSmoothingDeriv_sq_eq_fourier (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) :
    ∫ x : ℝ, (gaussianSmoothingDeriv μ h x) ^ 2 =
      4 * Real.pi ^ 2 * ∫ ξ : ℝ, ξ ^ 2 *
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂μ‖ ^ 2 *
          Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) := by
  let f : ℝ → ℂ := fun x ↦ (gaussianSmoothingDeriv μ h x : ℂ)
  have hf_int : Integrable f :=
    Complex.ofRealCLM.integrable_comp (integrable_gaussianSmoothingDeriv μ hh)
  have hf_two : MemLp f 2 := Complex.ofRealCLM.comp_memLp' (memLp_gaussianSmoothingDeriv_two μ hh)
  have hpl := integral_norm_sq_fourier_eq hf_int hf_two
  have hL : ∫ x : ℝ, (gaussianSmoothingDeriv μ h x) ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL, ← hpl]
  dsimp only [f]
  simp_rw [norm_sq_fourier_gaussianSmoothingDeriv μ hh]
  rw [integral_const_mul]

/-- `L²` norm monotonicity of Gaussian smoothing derivatives: for `0 < h ≤ r`,
`∫ x, (gaussianSmoothingDeriv μ r x) ^ 2 ≤ ∫ x, (gaussianSmoothingDeriv μ h x) ^ 2`. -/
theorem integral_gaussianSmoothingDeriv_sq_mono (μ : Measure ℝ) [IsFiniteMeasure μ]
    {h r : ℝ} (hh : 0 < h) (hhr : h ≤ r) :
    ∫ x : ℝ, (gaussianSmoothingDeriv μ r x) ^ 2 ≤
      ∫ x : ℝ, (gaussianSmoothingDeriv μ h x) ^ 2 := by
  have hr : 0 < r := hh.trans_le hhr
  rw [integral_gaussianSmoothingDeriv_sq_eq_fourier μ hr,
    integral_gaussianSmoothingDeriv_sq_eq_fourier μ hh]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_fn (s : ℝ) (hs : 0 < s) : Integrable (fun ξ : ℝ ↦ ξ ^ 2 *
      ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂μ‖ ^ 2 *
        Real.exp (-4 * Real.pi ^ 2 * s ^ 2 * ξ ^ 2)) := by
    let f : ℝ → ℂ := fun x ↦ (gaussianSmoothingDeriv μ s x : ℂ)
    have hf_int : Integrable f :=
      Complex.ofRealCLM.integrable_comp (integrable_gaussianSmoothingDeriv μ hs)
    have hf_two : MemLp f 2 := Complex.ofRealCLM.comp_memLp' (memLp_gaussianSmoothingDeriv_two μ hs)
    have hfour_two : MemLp (𝓕 f) 2 := hf_int.memLp_fourier_two hf_two
    have hint_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq hfour_two.norm.aestronglyMeasurable).mp hfour_two.norm
    have heq : (fun ξ : ℝ ↦ ξ ^ 2 *
        ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂μ‖ ^ 2 *
          Real.exp (-4 * Real.pi ^ 2 * s ^ 2 * ξ ^ 2)) =
        fun ξ ↦ (4 * Real.pi ^ 2)⁻¹ * ‖𝓕 f ξ‖ ^ 2 := by
      ext ξ
      dsimp only [f]
      rw [norm_sq_fourier_gaussianSmoothingDeriv μ hs ξ]
      have hpi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    rw [heq]
    exact hint_sq.const_mul _
  refine integral_mono (hint_fn r hr) (hint_fn h hh) fun ξ ↦ ?_
  have hexp : Real.exp (-4 * Real.pi ^ 2 * r ^ 2 * ξ ^ 2) ≤
      Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2) := by
    have hsq : h ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hh.le hhr 2
    have hmul : 4 * Real.pi ^ 2 * h ^ 2 * ξ ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 * ξ ^ 2 := by gcongr
    rw [Real.exp_le_exp]
    linarith
  gcongr

end MeasureTheory


