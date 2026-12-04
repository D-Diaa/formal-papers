module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hyperbolic Secant Fourier Kernel, Moments, Antiderivative, and Poisson Shift

This module develops the scaled hyperbolic secant Fourier kernel
$$K_\eta(x) = \frac{1}{4\eta \cosh(\pi x / (2\eta))} \qquad (\eta > 0,\ x \in \mathbb{R})$$
and its holomorphic extension $K_\eta(z)$ to the horizontal strip $\{z \in \mathbb{C} :
|\mathrm{Im}(z)| < \eta\}$, establishing:

1. **Real and complex kernels**: positivity, evenness, continuity, exponential decay
   $|K_\eta(x)| \le (2\eta)^{-1} \exp(-\pi |x| / (2\eta))$, integrability of all moments
   $|x|^k K_\eta(x)$, nonvanishing and holomorphy on $\{|\mathrm{Im}(z)| < \eta\}$.
2. **Fourier integral identity**: for $\eta > 0$ and $|\mathrm{Im}(z)| < \eta$,
   $$\int_{-\infty}^{\infty} \frac{\mathrm{e}^{-2\pi \mathrm{i} z y}}{2\cosh(2\pi \eta y)} \,
     \mathrm{d}y = K_\eta(z),$$
   together with real and cosine specializations and the Fourier transform formula
   $\mathcal{F}(K_\eta)(y) = \bigl(2\cosh(2\pi \eta y)\bigr)^{-1}$.
3. **Exact moments**: $\int_{\mathbb{R}} K_\eta(x)\,\mathrm{d}x = \frac{1}{2}$,
   $\int_{\mathbb{R}} x K_\eta(x)\,\mathrm{d}x = 0$, and
   $\int_{\mathbb{R}} x^2 K_\eta(x)\,\mathrm{d}x = \frac{\eta^2}{2}$.
4. **Antiderivative**:
   $\int_{-\infty}^x K_\eta(t)\,\mathrm{d}t = \frac{1}{\pi}\arctan(\mathrm{e}^{\pi x / (2\eta)})$
   together with its complex-logarithmic reformulation.
5. **Non-vacuity witnesses** at $\eta = 1$.

## Main declarations

* `Real.sechFourierKernel`, `Real.sechFourierKernel_def`, `Real.sechFourierKernel_zero`,
  `Real.sechFourierKernel_pos`, `Real.sechFourierKernel_nonneg`, `Real.sechFourierKernel_neg`,
  `Real.even_sechFourierKernel`, `Real.continuous_sechFourierKernel`,
  `Real.measurable_sechFourierKernel`, `Real.norm_sechFourierKernel_le`,
  `Real.integrable_pow_abs_mul_sechFourierKernel`, `Real.integrable_sechFourierKernel`,
  `Real.integrable_mul_sechFourierKernel`, `Real.integrable_sq_mul_sechFourierKernel`.
* `Complex.sechFourierKernel`, `Complex.sechFourierKernel_def`, `Complex.sechFourierKernel_zero`,
  `Complex.sechFourierKernel_neg`, `Complex.sechFourierKernel_ofReal`,
  `Complex.sechFourierKernel_ne_zero`, `Complex.continuousOn_sechFourierKernel`,
  `Complex.differentiableOn_sechFourierKernel`, `Complex.analyticOnNhd_sechFourierKernel`.
* `Complex.integral_cexp_div_two_mul_cosh`, `Real.integral_cexp_div_two_mul_cosh`,
  `Real.integral_cos_div_two_mul_cosh`, `Real.fourier_sechFourierKernel`.
* `Real.integral_sechFourierKernel`, `Real.integral_mul_sechFourierKernel`,
  `Real.integral_sq_mul_sechFourierKernel`.
* `Real.hasDerivAt_arctan_exp_div_pi`, `Real.integral_Iic_sechFourierKernel`,
  `Complex.ofReal_arctan_div_pi_eq_log`, `Complex.ofReal_integral_Iic_sechFourierKernel_eq_log`.
* `Real.sechFourierKernel_one_zero`, `Real.sechFourierKernel_one_pos`,
  `Complex.sechFourierKernel_one_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Topology Interval

private theorem integrable_pow_abs_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(a * x))) (Ioi 0) :=
    TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha
  have hdom_Ioi : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) (Ioi 0) :=
    hIoi.congr_fun (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hdom_Iic : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) (Iic 0) := by
    have hIio : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) (Iio 0) := by
      have himg : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      have hcomp : IntegrableOn (fun x : ℝ ↦ |-x| ^ k * Real.exp (-(a * |-x|))) (Iio 0) := by
        rw [← himg]
        exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).mpr hdom_Ioi
      simpa only [abs_neg] using hcomp
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hdom_Iic.union hdom_Ioi

namespace Real

/-! ### Real Hyperbolic Secant Kernel: Definition, Positivity, Decay, and Integrability -/

/-- Scaled hyperbolic secant Fourier kernel
`K_η(x) = (4 * η * cosh (π * x / (2 * η)))⁻¹`. -/
noncomputable def sechFourierKernel (η x : ℝ) : ℝ :=
  (4 * η * Real.cosh (Real.pi * x / (2 * η)))⁻¹

/-- Definitional unfolding of `Real.sechFourierKernel`. -/
theorem sechFourierKernel_def (η x : ℝ) :
    sechFourierKernel η x = (4 * η * Real.cosh (Real.pi * x / (2 * η)))⁻¹ := by
  rw [sechFourierKernel]

/-- Evaluation of `Real.sechFourierKernel` at `x = 0`. -/
@[simp, grind =]
theorem sechFourierKernel_zero (η : ℝ) :
    sechFourierKernel η 0 = (4 * η)⁻¹ := by
  rw [sechFourierKernel_def]
  simp

/-- Strict positivity of `Real.sechFourierKernel η x` when `0 < η`. -/
theorem sechFourierKernel_pos {η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 < sechFourierKernel η x := by
  rw [sechFourierKernel_def]
  exact inv_pos.mpr (mul_pos (by positivity) (Real.cosh_pos _))

/-- Nonnegativity of `Real.sechFourierKernel η x` when `0 ≤ η`. -/
theorem sechFourierKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ sechFourierKernel η x := by
  rw [sechFourierKernel_def]
  exact inv_nonneg.mpr (mul_nonneg (by positivity) (Real.cosh_pos _).le)

/-- Evenness at the point level: `Real.sechFourierKernel η (-x) = Real.sechFourierKernel η x`. -/
@[simp, grind =]
theorem sechFourierKernel_neg (η x : ℝ) :
    sechFourierKernel η (-x) = sechFourierKernel η x := by
  simp [sechFourierKernel_def, mul_neg, neg_div]

/-- `Real.sechFourierKernel η` is an even function on `ℝ`. -/
theorem even_sechFourierKernel (η : ℝ) :
    Function.Even (sechFourierKernel η) :=
  fun x ↦ sechFourierKernel_neg η x

/-- Global continuity of `Real.sechFourierKernel η` when `η ≠ 0`. -/
theorem continuous_sechFourierKernel {η : ℝ} (hη : η ≠ 0) :
    Continuous (sechFourierKernel η) := by
  rw [funext (sechFourierKernel_def η)]
  refine Continuous.inv₀ ?_ fun x ↦
    mul_ne_zero (mul_ne_zero (by norm_num) hη) (Real.cosh_pos _).ne'
  exact continuous_const.mul
    (Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const _))

/-- Measurability of `Real.sechFourierKernel η`. -/
theorem measurable_sechFourierKernel (η : ℝ) :
    Measurable (sechFourierKernel η) := by
  rw [funext (sechFourierKernel_def η)]
  exact ((measurable_const.mul (Real.continuous_cosh.measurable.comp
    ((measurable_const.mul measurable_id).div_const _)))).inv

/-- Sharp exponential decay bound
`|sechFourierKernel η x| ≤ (2 * η)⁻¹ * exp (-π * |x| / (2 * η))` for `0 < η`. -/
theorem norm_sechFourierKernel_le {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ‖sechFourierKernel η x‖ ≤ (2 * η)⁻¹ * Real.exp (-Real.pi * |x| / (2 * η)) := by
  have hpos : 0 < sechFourierKernel η x := sechFourierKernel_pos hη x
  rw [Real.norm_of_nonneg hpos.le, sechFourierKernel_def]
  have hcosh : Real.exp (Real.pi * |x| / (2 * η)) / 2 ≤
      Real.cosh (Real.pi * x / (2 * η)) := by
    rw [← Real.cosh_abs (Real.pi * x / (2 * η)), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * η), Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |x| / (2 * η)))]
  have hden : 2 * η * Real.exp (Real.pi * |x| / (2 * η)) ≤
      4 * η * Real.cosh (Real.pi * x / (2 * η)) := by
    calc
      2 * η * Real.exp (Real.pi * |x| / (2 * η))
          = 4 * η * (Real.exp (Real.pi * |x| / (2 * η)) / 2) := by ring
      _ ≤ 4 * η * Real.cosh (Real.pi * x / (2 * η)) := by gcongr
  refine (inv_anti₀ (by positivity) hden).trans_eq ?_
  rw [mul_inv, ← Real.exp_neg]
  congr 2; ring

/-- Integrability of all polynomial moments `x ↦ |x| ^ k * sechFourierKernel η x` for `0 < η`. -/
theorem integrable_pow_abs_mul_sechFourierKernel {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * sechFourierKernel η x) := by
  let a : ℝ := Real.pi / (2 * η)
  have hdom : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(a * |x|))) :=
    integrable_pow_abs_mul_exp_neg_mul_abs (by positivity) k
  refine (hdom.const_mul (2 * η)⁻¹).mono' ?_ ?_
  · exact ((continuous_abs.pow k).mul (continuous_sechFourierKernel hη.ne')).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_pos (sechFourierKernel_pos hη x)]
    have hle := norm_sechFourierKernel_le hη x
    rw [Real.norm_of_nonneg (sechFourierKernel_pos hη x).le] at hle
    calc
      |x| ^ k * sechFourierKernel η x
          ≤ |x| ^ k * ((2 * η)⁻¹ * Real.exp (-Real.pi * |x| / (2 * η))) := by gcongr
      _ = (2 * η)⁻¹ * (|x| ^ k * Real.exp (-(a * |x|))) := by
          dsimp [a]; ring_nf

/-- Integrability of `Real.sechFourierKernel η` on `ℝ` for `0 < η`. -/
theorem integrable_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    Integrable (sechFourierKernel η) := by
  simpa using integrable_pow_abs_mul_sechFourierKernel hη 0

/-- Integrability of `x ↦ x * sechFourierKernel η x` on `ℝ` for `0 < η`. -/
theorem integrable_mul_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ x * sechFourierKernel η x) := by
  refine (integrable_pow_abs_mul_sechFourierKernel hη 1).mono' ?_ ?_
  · exact (continuous_id.mul (continuous_sechFourierKernel hη.ne')).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_pos (sechFourierKernel_pos hη x)]

/-- Integrability of `x ↦ x ^ 2 * sechFourierKernel η x` on `ℝ` for `0 < η`. -/
theorem integrable_sq_mul_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ x ^ 2 * sechFourierKernel η x) := by
  refine (integrable_pow_abs_mul_sechFourierKernel hη 2).mono' ?_ ?_
  · exact ((continuous_pow 2).mul (continuous_sechFourierKernel hη.ne')).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, sq_abs, abs_of_pos (sechFourierKernel_pos hη x)]
    rw [abs_of_nonneg (sq_nonneg x)]

end Real

namespace Complex

/-! ### Complex Strip Extension of the Hyperbolic Secant Kernel -/

/-- Complex extension of the scaled hyperbolic secant kernel to the horizontal strip
`{z : ℂ | |z.im| < η}`:
`K_η(z) = ((4 * η) * cosh (π * z / (2 * η)))⁻¹`. -/
noncomputable def sechFourierKernel (η : ℝ) (z : ℂ) : ℂ :=
  ((4 * (η : ℂ)) * Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ))))⁻¹

/-- Definitional unfolding of `Complex.sechFourierKernel`. -/
theorem sechFourierKernel_def (η : ℝ) (z : ℂ) :
    sechFourierKernel η z =
      ((4 * (η : ℂ)) * Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ))))⁻¹ := by
  rw [sechFourierKernel]

/-- Evaluation of `Complex.sechFourierKernel` at `z = 0`. -/
@[simp, grind =]
theorem sechFourierKernel_zero (η : ℝ) :
    sechFourierKernel η 0 = ((4 * (η : ℂ))⁻¹) := by
  rw [sechFourierKernel_def]
  simp

/-- Evenness of `Complex.sechFourierKernel η`. -/
@[simp, grind =]
theorem sechFourierKernel_neg (η : ℝ) (z : ℂ) :
    sechFourierKernel η (-z) = sechFourierKernel η z := by
  simp [sechFourierKernel_def, mul_neg, neg_div]

/-- Restriction of `Complex.sechFourierKernel η` to the real axis recovers
`Real.sechFourierKernel η`. -/
@[simp, grind =]
theorem sechFourierKernel_ofReal (η x : ℝ) :
    sechFourierKernel η (x : ℂ) = (Real.sechFourierKernel η x : ℂ) := by
  rw [sechFourierKernel_def, Real.sechFourierKernel_def]
  have hc : ((Real.pi : ℂ) * (x : ℂ) / (2 * (η : ℂ))) = ((Real.pi * x / (2 * η) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, ← Complex.ofReal_cosh]
  push_cast
  rfl

private theorem norm_sq_cosh_add_mul_I (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have hc : Complex.cosh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hc, Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cos_sq_add_sin_sq b]

private theorem cosh_strip_ne_zero {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : |z.im| < η) :
    Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ))) ≠ 0 := by
  have hsplit : (Real.pi : ℂ) * z / (2 * (η : ℂ)) =
      ((Real.pi * z.re / (2 * η) : ℝ) : ℂ) + ((Real.pi * z.im / (2 * η) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have hangle_lt : |Real.pi * z.im / (2 * η)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * η)]
    calc
      Real.pi * |z.im| / (2 * η) < Real.pi * η / (2 * η) := by gcongr
      _ = Real.pi / 2 := by field_simp [hη.ne']
  have hcos_pos : 0 < Real.cos (Real.pi * z.im / (2 * η)) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hangle_lt)
  intro h0
  have hns : ‖Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ ^ 2 = 0 := by simp [h0]
  rw [hsplit, norm_sq_cosh_add_mul_I] at hns
  nlinarith [sq_nonneg (Real.sinh (Real.pi * z.re / (2 * η))), sq_pos_of_pos hcos_pos]

/-- On the strip `{z : ℂ | |z.im| < η}` for `0 < η`, `Complex.sechFourierKernel η z ≠ 0`. -/
theorem sechFourierKernel_ne_zero {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : |z.im| < η) :
    sechFourierKernel η z ≠ 0 := by
  rw [sechFourierKernel_def]
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη.ne'))
    (cosh_strip_ne_zero hη hz))

private theorem isOpen_horizontalStrip (η : ℝ) :
    IsOpen {z : ℂ | |z.im| < η} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private theorem convex_horizontalStrip (η : ℝ) :
    Convex ℝ {z : ℂ | |z.im| < η} := by
  intro x hx y hy a b ha hb hab
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [Set.mem_ofPred_eq, him]
  have hle : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
    calc
      |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hsum : a * |x.im| + b * |y.im| < (a + b) * η := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx
      · calc
          a * |x.im| + b * |y.im| < a * η + b * η :=
            add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
          _ = (a + b) * η := by ring
  rw [hab, one_mul] at hsum
  exact hle.trans_lt hsum

/-- Continuity of `Complex.sechFourierKernel η` on the open horizontal strip
`{z : ℂ | |z.im| < η}` for `0 < η`. -/
theorem continuousOn_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    ContinuousOn (sechFourierKernel η) {z : ℂ | |z.im| < η} := by
  rw [show sechFourierKernel η = fun z ↦
      ((4 * (η : ℂ)) * Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ))))⁻¹ from
    funext (sechFourierKernel_def η)]
  refine ContinuousOn.inv₀ ?_ fun z hz ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη.ne'))
      (cosh_strip_ne_zero hη hz)
  exact continuousOn_const.mul
    (Complex.continuous_cosh.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).div_const _))

/-- Complex differentiability of `Complex.sechFourierKernel η` on `{z : ℂ | |z.im| < η}`
for `0 < η`. -/
theorem differentiableOn_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    DifferentiableOn ℂ (sechFourierKernel η) {z : ℂ | |z.im| < η} := by
  rw [show sechFourierKernel η = fun z ↦
      ((4 * (η : ℂ)) * Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ))))⁻¹ from
    funext (sechFourierKernel_def η)]
  refine DifferentiableOn.inv ?_ fun z hz ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη.ne'))
      (cosh_strip_ne_zero hη hz)
  refine (differentiableOn_const _).mul ?_
  intro z _
  exact ((Complex.differentiable_cosh _).comp z
    ((differentiableAt_const _).mul differentiableAt_id |>.div_const _)).differentiableWithinAt

/-- Analyticity of `Complex.sechFourierKernel η` on `{z : ℂ | |z.im| < η}` for `0 < η`. -/
theorem analyticOnNhd_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    AnalyticOnNhd ℂ (sechFourierKernel η) {z : ℂ | |z.im| < η} :=
  (differentiableOn_sechFourierKernel hη).analyticOnNhd (isOpen_horizontalStrip η)

end Complex

/-! ### Fourier Integral Identity on the Real Line and Horizontal Strip -/

section FourierIntegral

private theorem cosh_mul_real_ge_exp_abs_div_two (c y : ℝ) (hc : 0 ≤ c) :
    Real.exp (c * |y|) / 2 ≤ Real.cosh (c * y) := by
  rw [← Real.cosh_abs (c * y), abs_mul, abs_of_nonneg hc, Real.cosh_eq]
  linarith [Real.exp_pos (-(c * |y|))]

private theorem two_mul_cosh_ofReal' (η y : ℝ) :
    (2 : ℂ) * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)) =
      ((2 * Real.cosh (2 * Real.pi * η * y) : ℝ) : ℂ) := by
  have hc : 2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ) = ((2 * Real.pi * η * y : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, ← Complex.ofReal_cosh]
  push_cast; rfl

private theorem norm_cosh_ge_exp {η : ℝ} (hη : 0 < η) (y : ℝ) :
    Real.exp (2 * Real.pi * η * |y|) ≤
      ‖(2 : ℂ) * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ))‖ := by
  rw [two_mul_cosh_ofReal', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc := cosh_mul_real_ge_exp_abs_div_two (2 * Real.pi * η) y (by positivity)
  linarith [show (2 * Real.pi * η) * |y| = 2 * Real.pi * η * |y| by ring]

private theorem norm_cexp_cosh_le {η r : ℝ} (hη : 0 < η) {z : ℂ} (hz : |z.im| ≤ r) (y : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))‖ ≤
      Real.exp (-(2 * Real.pi * (η - r) * |y|)) := by
  have hnum : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ))‖ =
      Real.exp (2 * Real.pi * z.im * y) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_assoc]
  have hden := norm_cosh_ge_exp hη y
  rw [norm_div, hnum, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden)]
  have hexp_le : Real.exp (2 * Real.pi * z.im * y) ≤
      Real.exp (-(2 * Real.pi * (η - r) * |y|)) * Real.exp (2 * Real.pi * η * |y|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hzy : z.im * y ≤ |z.im| * |y| := (le_abs_self _).trans_eq (abs_mul z.im y)
    have hzy2 : |z.im| * |y| ≤ r * |y| := mul_le_mul_of_nonneg_right hz (abs_nonneg y)
    nlinarith [Real.pi_pos]
  exact hexp_le.trans (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)

private theorem integrable_cexp_div_two_mul_cosh {η : ℝ} (hη : 0 < η) {z : ℂ}
    (hz : |z.im| < η) :
    Integrable (fun y : ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))) := by
  have ha : 0 < 2 * Real.pi * (η - |z.im|) := mul_pos (by positivity) (sub_pos.mpr hz)
  have hcont : Continuous (fun y : ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))) := by
    refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (continuous_const.mul (Complex.continuous_cosh.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun y ↦ ?_
    rw [two_mul_cosh_ofReal', Complex.ofReal_ne_zero]
    exact (mul_pos two_pos (Real.cosh_pos _)).ne'
  refine (TauCeti.integrable_exp_neg_mul_abs ha).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  exact norm_cexp_cosh_le hη le_rfl y

private theorem integral_cexp_div_two_mul_cosh_real {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ))) =
      (Real.sechFourierKernel η x : ℂ) := by
  let num : ℂ → ℂ := fun u ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * u)
  let den : ℂ → ℂ := fun u ↦ 2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * u)
  let f : ℂ → ℂ := fun u ↦ num u / den u
  let p : ℂ := ((1 / (4 * η) : ℝ) : ℂ) * Complex.I
  let r : ℂ := Complex.exp (((Real.pi * x / (2 * η) : ℝ) : ℂ)) /
    (4 * (Real.pi : ℂ) * (η : ℂ) * Complex.I)
  have hp_val : 2 * (Real.pi : ℂ) * (η : ℂ) * p = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    simp [p]; field_simp [hη.ne']; ring
  have hden0 : den p = 0 := by
    dsimp [den]; rw [hp_val, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hnum_p : num p = Complex.exp (((Real.pi * x / (2 * η) : ℝ) : ℂ)) := by
    dsimp [num, p]; congr 1; push_cast; field_simp [hη.ne']; ring_nf; simp [Complex.I_sq]
  have hderiv_den : HasDerivAt den (4 * (Real.pi : ℂ) * (η : ℂ) * Complex.I) p := by
    have h1 : HasDerivAt den (2 * (Complex.sinh (2 * (Real.pi : ℂ) * (η : ℂ) * p) *
        (2 * (Real.pi : ℂ) * (η : ℂ) * 1))) p :=
      ((Complex.hasDerivAt_cosh _).comp p ((hasDerivAt_id p).const_mul _)).const_mul 2
    have hval : Complex.sinh (2 * (Real.pi : ℂ) * (η : ℂ) * p) = Complex.I := by
      rw [hp_val, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
    refine h1.congr_deriv ?_; rw [hval]; ring
  have hres_val : TauCeti.Contour.residue f p = r := by
    have hdne : deriv den p ≠ 0 := by
      rw [hderiv_den.deriv]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        (Complex.ofReal_ne_zero.mpr hη.ne')) Complex.I_ne_zero
    have hnum_an : AnalyticAt ℂ num p :=
      (Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id)).analyticAt p
    have hden_an : AnalyticAt ℂ den p :=
      ((differentiable_const (2 : ℂ)).mul
        (Complex.differentiable_cosh.comp
          ((differentiable_const _).mul differentiable_id))).analyticAt p
    rw [show f = fun u ↦ num u / den u from rfl,
      TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hnum_an hden_an hden0 hdne,
      hnum_p, hderiv_den.deriv]
  have hrect_eq (R : ℝ) (hR : 1 ≤ R) :
      ((1 : ℂ) + Complex.exp (((Real.pi * x / η : ℝ) : ℂ))) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)), f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)), f ((-R : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * r := by
    let z₀ : ℂ := (-R : ℂ); let w₀ : ℂ := (R : ℂ) + ((1 / (2 * η) : ℝ) : ℂ) * Complex.I
    let U : Set ℂ := {u : ℂ | -(1 / (4 * η)) < u.im ∧ u.im < 3 / (4 * η)}
    have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hz₀_im : z₀.im = 0 := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = 1 / (2 * η) := by simp [w₀]
    have hp_re : p.re = 0 := by simp [p]
    have hp_im : p.im = 1 / (4 * η) := by simp [p]
    have hp_in : p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
      refine ⟨⟨by linarith, by linarith⟩, ⟨by rw [hz₀_im, hp_im]; positivity, ?_⟩⟩
      rw [hp_im, hw₀_im, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hrect_sub : Complex.Rectangle z₀ w₀ ⊆ U := fun u hu ↦ by
      have hu2 : u.im ∈ Icc (0 : ℝ) (1 / (2 * η)) := by
        have him := hu.2
        rwa [hz₀_im, hw₀_im, uIcc_of_le (by positivity : (0 : ℝ) ≤ 1 / (2 * η))] at him
      have hlt : 1 / (2 * η) < 3 / (4 * η) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact ⟨by linarith [hu2.1, show (0 : ℝ) < 1 / (4 * η) by positivity],
        by linarith [hu2.2, hlt]⟩
    have hdiff_on : DifferentiableOn ℂ f (U \ ({p} : Finset ℂ)) := by
      intro u ⟨huU, hup⟩
      have hup' : u ≠ p := by simpa using hup
      have him_ne : Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * u) ≠ 0 := by
        intro h0
        have hsplit : 2 * (Real.pi : ℂ) * (η : ℂ) * u =
            ((2 * Real.pi * η * u.re : ℝ) : ℂ) +
              ((2 * Real.pi * η * u.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
        have hns : ‖Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * u)‖ ^ 2 = 0 := by simp [h0]
        rw [hsplit, Complex.norm_sq_cosh_add_mul_I] at hns
        have hsh : Real.sinh (2 * Real.pi * η * u.re) = 0 := by
          nlinarith [sq_nonneg (Real.sinh (2 * Real.pi * η * u.re)),
            sq_nonneg (Real.cos (2 * Real.pi * η * u.im))]
        have hcos : Real.cos (2 * Real.pi * η * u.im) = 0 := by
          nlinarith [sq_nonneg (Real.sinh (2 * Real.pi * η * u.re)),
            sq_nonneg (Real.cos (2 * Real.pi * η * u.im))]
        have hre0 : u.re = 0 :=
          (mul_eq_zero.mp (Real.sinh_eq_zero.mp hsh)).resolve_left (by positivity)
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
        have hk_eq : u.im = (2 * (k : ℝ) + 1) / (4 * η) := by
          field_simp [Real.pi_pos.ne', hη.ne'] at hk ⊢; linarith
        have h1 : -(1 : ℝ) < 2 * (k : ℝ) + 1 := by
          have : -(1 / (4 * η)) < (2 * (k : ℝ) + 1) / (4 * η) := hk_eq ▸ huU.1
          rwa [← neg_div, div_lt_div_iff_of_pos_right (by positivity)] at this
        have h2 : 2 * (k : ℝ) + 1 < 3 := by
          have : (2 * (k : ℝ) + 1) / (4 * η) < 3 / (4 * η) := hk_eq ▸ huU.2
          rwa [div_lt_div_iff_of_pos_right (by positivity)] at this
        have hk0 : k = 0 := by
          have hlt1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
          have hlt2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
          omega
        apply hup'; apply Complex.ext <;> simp [p, hre0, hk_eq, hk0]
      exact ((((differentiableAt_const _).mul differentiableAt_id).cexp).div
        (((Complex.differentiable_cosh _).comp u
          ((differentiableAt_const _).mul differentiableAt_id)).const_mul 2)
        (mul_ne_zero two_ne_zero him_ne)).differentiableWithinAt
    have hmero : ∀ s ∈ ({p} : Finset ℂ), s ∈ U → MeromorphicAt f s := fun s hs _ ↦ by
      rw [Finset.mem_singleton.mp hs]
      exact (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).meromorphicAt.div
        (analyticAt_const.mul
          (Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id))).meromorphicAt
    have hfront : ∀ u ∈ frontier (Complex.Rectangle z₀ w₀), u ≠ p := fun u hu hp_eq ↦
      disjoint_left.1 disjoint_interior_frontier (by
        rw [Complex.interior_rectangle (by linarith) (by rw [hz₀_im, hw₀_im]; positivity)]
        exact hp_in) (hp_eq ▸ hu)
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hdiff_on hmero
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
      (fun t _ ↦ by simpa using hfront _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary (hdiff_on.continuousOn.mono fun u hu ↦
        ⟨hrect_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hu), by
          simpa using hfront u hu⟩),
      Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one hp_in, one_mul,
      hres_val, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hres
    simp only [smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_neg] at hres
    have hbot : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + 0 * Complex.I)) =
        ∫ v : ℝ in (-R)..R, f (v : ℂ) := by congr 1; ext v; simp
    have htop : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + ((1 / (2 * η) : ℝ) : ℂ) * Complex.I)) =
        -Complex.exp (((Real.pi * x / η : ℝ) : ℂ)) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext v; simp only [f, num, den]
      have h1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) *
            ((v : ℂ) + ((1 / (2 * η) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((Real.pi * x / η : ℝ) : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hη.ne']; ring_nf
        simp [Complex.I_sq]
      have h2 : Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) *
            ((v : ℂ) + ((1 / (2 * η) : ℝ) : ℂ) * Complex.I)) =
          -Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (v : ℂ)) := by
        rw [show 2 * (Real.pi : ℂ) * (η : ℂ) * ((v : ℂ) + ((1 / (2 * η) : ℝ) : ℂ) * Complex.I) =
            2 * (Real.pi : ℂ) * (η : ℂ) * (v : ℂ) + (Real.pi : ℂ) * Complex.I by
          have heta : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
          push_cast; field_simp [heta], Complex.cosh_add_pi_mul_I]
      rw [h1, h2]; ring
    rw [hbot, htop] at hres; rw [← hres]; ring
  have hf_int : Integrable (fun v : ℝ ↦ f (v : ℂ)) := by
    simpa [f, num, den] using integrable_cexp_div_two_mul_cosh hη (by simp [hη] : |(0 : ℝ)| < η)
  have htend_sinh : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
        (tendsto_const_nhds (x := (-1 / 2 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
    rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
  have hvert_tend : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)),
        f (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := fun σ hσ ↦ by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
      (x := Real.exp (Real.pi * |x| / η) * (1 / (2 * η)) / 2)).div_atTop
      (htend_sinh.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi * η))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Real.exp (Real.pi * |x| / η) / (2 * Real.sinh (2 * Real.pi * η * R)))
      fun y hy ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos (by positivity : 0 < 1 / (2 * η))]; simp; ring)
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 1 / (2 * η))] at hy
    simp only [f, num, den, norm_div]
    have hnum : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) *
          (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤ Real.exp (Real.pi * |x| / η) := by
      rw [Complex.norm_exp, (by simp [mul_assoc] :
          (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) *
            (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = 2 * Real.pi * x * y)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * Real.pi * x * y ≤ 2 * Real.pi * |x| * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity))
          hy.1.le
      have h2 : 2 * Real.pi * |x| * y ≤ 2 * Real.pi * |x| * (1 / (2 * η)) :=
        mul_le_mul_of_nonneg_left hy.2 (by positivity)
      linarith [show 2 * Real.pi * |x| * (1 / (2 * η)) = Real.pi * |x| / η by ring]
    have hden : 2 * Real.sinh (2 * Real.pi * η * R) ≤
        ‖(2 : ℂ) * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) *
          (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
      have hsplit : 2 * (Real.pi : ℂ) * (η : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          ((2 * Real.pi * η * (σ * R) : ℝ) : ℂ) + ((2 * Real.pi * η * y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [norm_mul, hsplit, Complex.norm_two]
      have hsh_sq : Real.sinh (2 * Real.pi * η * R) ^ 2 ≤
          ‖Complex.cosh (((2 * Real.pi * η * (σ * R) : ℝ) : ℂ) +
            ((2 * Real.pi * η * y : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        rw [Complex.norm_sq_cosh_add_mul_I]
        have habs : |Real.sinh (2 * Real.pi * η * (σ * R))| = Real.sinh (2 * Real.pi * η * R) := by
          rcases abs_eq zero_le_one |>.mp hσ with rfl | rfl
          · rw [one_mul, abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))]
          · rw [show 2 * Real.pi * η * (-1 * R) = -(2 * Real.pi * η * R) by ring,
              Real.sinh_neg, abs_neg, abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))]
        rw [← habs, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
      nlinarith [Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * Real.pi * η * R),
        norm_nonneg (Complex.cosh (((2 * Real.pi * η * (σ * R) : ℝ) : ℂ) +
          ((2 * Real.pi * η * y : ℝ) : ℂ) * Complex.I))]
    exact div_le_div₀ (Real.exp_pos _).le hnum
      (mul_pos two_pos (Real.sinh_pos_iff.mpr (by positivity))) hden
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (((Real.pi * x / η : ℝ) : ℂ))) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)), f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)), f ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (((1 : ℂ) + Complex.exp (((Real.pi * x / η : ℝ) : ℂ))) *
        (∫ v : ℝ, f (v : ℂ)))) := by
    have hmain := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hr1 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)),
        f ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by simpa using hvert_tend 1 (by norm_num)
    have hr2 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..(1 / (2 * η)),
        f ((-R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using hvert_tend (-1) (by norm_num)
    simpa using ((hmain.const_mul _).add (hr1.const_mul Complex.I)).sub (hr2.const_mul Complex.I)
  have heq := tendsto_nhds_unique hlim_rhs (tendsto_const_nhds.congr'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR ↦ (hrect_eq R hR).symm))
  have h2pi_r : 2 * (Real.pi : ℂ) * Complex.I * r =
      Complex.exp (((Real.pi * x / (2 * η) : ℝ) : ℂ)) / (2 * (η : ℂ)) := by
    simp only [r]; field_simp [mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hη.ne']; ring
  have h1e_ne : (1 : ℂ) + Complex.exp (((Real.pi * x / η : ℝ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith [Real.exp_pos (Real.pi * x / η)]
  rw [h2pi_r] at heq
  apply mul_left_cancel₀ h1e_ne
  change ((1 : ℂ) + Complex.exp (((Real.pi * x / η : ℝ) : ℂ))) * ∫ v : ℝ, f (v : ℂ) = _
  rw [heq, Real.sechFourierKernel_def]
  have h_real : (1 + Real.exp (Real.pi * x / η)) *
      (4 * η * Real.cosh (Real.pi * x / (2 * η)))⁻¹ =
      Real.exp (Real.pi * x / (2 * η)) / (2 * η) := by
    rw [Real.cosh_eq]
    have he1 : Real.exp (Real.pi * x / (2 * η)) * Real.exp (-(Real.pi * x / (2 * η))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (Real.pi * x / (2 * η)) * Real.exp (Real.pi * x / (2 * η)) =
        Real.exp (Real.pi * x / η) := by rw [← Real.exp_add]; congr 1; ring
    have hden_pos : 0 < Real.exp (Real.pi * x / (2 * η)) + Real.exp (-(Real.pi * x / (2 * η))) := by
      positivity
    rw [inv_eq_one_div, show 4 * η * ((Real.exp (Real.pi * x / (2 * η)) +
        Real.exp (-(Real.pi * x / (2 * η)))) / 2) =
      2 * η * (Real.exp (Real.pi * x / (2 * η)) + Real.exp (-(Real.pi * x / (2 * η)))) by ring,
      mul_one_div, div_eq_div_iff (mul_ne_zero (by positivity) hden_pos.ne') (by positivity)]
    calc (1 + Real.exp (Real.pi * x / η)) * (2 * η) = 2 * η * (Real.exp (Real.pi * x / (2 * η)) *
          Real.exp (-(Real.pi * x / (2 * η))) +
          Real.exp (Real.pi * x / (2 * η)) * Real.exp (Real.pi * x / (2 * η))) := by
            rw [he1, he2]; ring
      _ = _ := by ring
  exact_mod_cast h_real.symm

private theorem analyticOnNhd_cexp_cosh_integral {η : ℝ} (hη : 0 < η) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ y : ℝ,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))) {z : ℂ | |z.im| < η} := by
  refine DifferentiableOn.analyticOnNhd ?_ (Complex.isOpen_horizontalStrip η)
  intro z₀ hz₀
  let ε : ℝ := (η - |z₀.im|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [show |z₀.im| < η from hz₀]
  let r : ℝ := |z₀.im| + ε
  have hr : r < η := by dsimp [r, ε]; linarith [show |z₀.im| < η from hz₀]
  have ha : 0 < 2 * Real.pi * (η - r) := mul_pos (by positivity) (sub_pos.mpr hr)
  let bound : ℝ → ℝ := fun y ↦ 2 * Real.pi * |y| * Real.exp (-(2 * Real.pi * (η - r) * |y|))
  let F : ℂ → ℝ → ℂ := fun z y ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
    (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun z y ↦ (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * F z y
  have hs_ball : Metric.ball z₀ ε ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε
  have hsub_strip : ∀ z ∈ Metric.ball z₀ ε, |z.im| < r := fun z hz ↦ by
    have him : |z.im - z₀.im| < ε :=
      (Complex.abs_im_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    linarith [show |z.im| ≤ |z.im - z₀.im| + |z₀.im| by
      simpa [sub_add_cancel] using abs_add_le (z.im - z₀.im) z₀.im]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [hs_ball] with z hz
    exact (integrable_cexp_div_two_mul_cosh hη ((hsub_strip z hz).trans hr)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) := integrable_cexp_div_two_mul_cosh hη hz₀
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ ε, ‖F' z y‖ ≤ bound y := by
    filter_upwards with y z hz
    rw [show F' z y = (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * F z y from rfl, norm_mul,
      (by simp [abs_of_pos Real.pi_pos] :
        ‖(-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ = 2 * Real.pi * |y|)]
    simpa only [bound, F, mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_cexp_cosh_le hη (hsub_strip z hz).le y)
        (by positivity : 0 ≤ 2 * Real.pi * |y|)
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (F · y) (F' z y) z := by
    filter_upwards with y z _
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * w * (y : ℂ)))
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) *
          (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * w * (y : ℂ))
          (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) z := by
        simpa [mul_assoc] using
          (((hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I)).mul_const (y : ℂ))
      exact hlin.cexp
    exact (hd.div_const (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))).congr_deriv
      (by simp only [F', F]; ring)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_ball hF_meas hF_int
    (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
      hF_int.aestronglyMeasurable) h_bound
    (by simpa [bound, mul_assoc] using
      (integrable_pow_abs_mul_exp_neg_mul_abs ha 1).const_mul (2 * Real.pi))
    h_diff).2.differentiableAt).differentiableWithinAt

/-- Complex-strip Fourier integral identity: for `0 < η` and `|z.im| < η`,
`∫ y, exp (-2 * π * I * z * y) / (2 * cosh (2 * π * η * y)) = sechFourierKernel η z`. -/
theorem Complex.integral_cexp_div_two_mul_cosh {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : |z.im| < η) :
    ∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ))) =
      Complex.sechFourierKernel η z := by
  let lhs : ℂ → ℂ := fun w ↦ ∫ y : ℝ,
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * w * (y : ℂ)) /
      (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ)))
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), lhs w = Complex.sechFourierKernel η w := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro U h0U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    refine ⟨((δ / 2 : ℝ) : ℂ), hball ?_, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_two, abs_of_pos hδ]; linarith
    · rw [Complex.sechFourierKernel_ofReal]
      simpa [lhs] using integral_cexp_div_two_mul_cosh_real hη (δ / 2)
    · simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using
        (div_pos hδ two_pos).ne'
  exact (analyticOnNhd_cexp_cosh_integral hη).eqOn_of_preconnected_of_frequently_eq
    (Complex.analyticOnNhd_sechFourierKernel hη) (Complex.convex_horizontalStrip η).isPreconnected
    (by simp [hη]) hfreq hz

/-- Real specialization of the complex Fourier integral identity: for `0 < η` and `x : ℝ`,
`∫ y, exp (-2 * π * I * x * y) / (2 * cosh (2 * π * η * y)) = sechFourierKernel η x`. -/
theorem Real.integral_cexp_div_two_mul_cosh {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (y : ℂ)) /
        (2 * Complex.cosh (2 * (Real.pi : ℂ) * (η : ℂ) * (y : ℂ))) =
      (Real.sechFourierKernel η x : ℂ) :=
  integral_cexp_div_two_mul_cosh_real hη x

/-- Real cosine integral identity: for `0 < η` and `x : ℝ`,
`∫ y, cos (2 * π * x * y) / (2 * cosh (2 * π * η * y)) = Real.sechFourierKernel η x`. -/
theorem Real.integral_cos_div_two_mul_cosh {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∫ y : ℝ, Real.cos (2 * Real.pi * x * y) / (2 * Real.cosh (2 * Real.pi * η * y)) =
      Real.sechFourierKernel η x := by
  have hre_int := integral_re
    (integrable_cexp_div_two_mul_cosh hη (by simp [hη] : |((x : ℂ)).im| < η))
  simp only [RCLike.re_eq_complex_re] at hre_int
  have hre_id := congrArg Complex.re (Real.integral_cexp_div_two_mul_cosh hη x)
  rw [Complex.ofReal_re] at hre_id
  rw [← hre_id, ← hre_int]
  congr 1; ext y
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (y : ℂ)) =
      ((Real.cos (2 * Real.pi * x * y) : ℝ) : ℂ) -
        ((Real.sin (2 * Real.pi * x * y) : ℝ) : ℂ) * Complex.I := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (y : ℂ) =
        ((-(2 * Real.pi * x * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp, two_mul_cosh_ofReal', Complex.div_ofReal_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_self, sub_zero]

/-- Fourier transform of `Real.sechFourierKernel η`: for `0 < η` and `y : ℝ`,
`𝓕 (Real.sechFourierKernel η) y = (2 * Real.cosh (2 * π * η * y) : ℂ)⁻¹`. -/
theorem Real.fourier_sechFourierKernel {η : ℝ} (hη : 0 < η) (y : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.sechFourierKernel η x : ℂ)) y =
      ((2 * Real.cosh (2 * Real.pi * η * y) : ℝ) : ℂ)⁻¹ := by
  let g : ℝ → ℂ := fun u ↦ ((2 * Real.cosh (2 * Real.pi * η * u) : ℝ) : ℂ)⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))))
      fun u ↦ ?_
    rw [Complex.ofReal_ne_zero]; exact (mul_pos two_pos (Real.cosh_pos _)).ne'
  have hg_int : Integrable g := by
    refine (integrable_cexp_div_two_mul_cosh hη (by simp [hη] : |(0 : ℂ).im| < η)).congr
      (Eventually.of_forall fun u ↦ ?_)
    simp only [g, two_mul_cosh_ofReal', mul_zero, zero_mul, Complex.exp_zero, one_div]
  have hg_fourier : 𝓕 g = fun x : ℝ ↦ (Real.sechFourierKernel η x : ℂ) := by
    ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans ?_ (Real.integral_cexp_div_two_mul_cosh hη x)
    congr 1; ext u; simp only [g, smul_eq_mul, div_eq_mul_inv, ← two_mul_cosh_ofReal']
    congr 1; congr 1; push_cast; ring
  have hinv := congrFun (hg_cont.fourier_fourierInv_eq hg_int (by
    rw [hg_fourier]; exact (Real.integrable_sechFourierKernel hη).ofReal)) y
  have hfinv_eq : 𝓕⁻ g = fun x : ℝ ↦ (Real.sechFourierKernel η x : ℂ) := by
    ext x; rw [Real.fourierInv_eq_fourier_neg, hg_fourier]; simp [Real.sechFourierKernel_neg]
  rwa [hfinv_eq] at hinv

end FourierIntegral

namespace Real

/-! ### Exact Moments of `Real.sechFourierKernel` -/

/-- Zeroth moment (total mass): `∫ x, sechFourierKernel η x = 1 / 2` for `0 < η`. -/
theorem integral_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, sechFourierKernel η x = 1 / 2 := by
  have hf0 := congrArg Complex.re (Real.fourier_sechFourierKernel hη 0)
  rw [Real.fourier_real_eq_integral_exp_smul] at hf0
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul,
    Real.cosh_zero, mul_one, ← Complex.ofReal_inv] at hf0
  have hi : (∫ v : ℝ, (sechFourierKernel η v : ℂ)) =
      ((∫ x : ℝ, sechFourierKernel η x : ℝ) : ℂ) := integral_ofReal
  rw [hi, Complex.ofReal_re] at hf0
  simpa using hf0

/-- First moment (by odd symmetry): `∫ x, x * sechFourierKernel η x = 0` for all `η : ℝ`. -/
theorem integral_mul_sechFourierKernel (η : ℝ) :
    ∫ x : ℝ, x * sechFourierKernel η x = 0 := by
  have hneg : ∫ x : ℝ, (-x) * sechFourierKernel η (-x) =
      ∫ x : ℝ, x * sechFourierKernel η x :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * sechFourierKernel η x) volume
  have hodd : ∫ x : ℝ, (-x) * sechFourierKernel η (-x) =
      -∫ x : ℝ, x * sechFourierKernel η x := by
    rw [← MeasureTheory.integral_neg]
    congr 1; ext x; simp [sechFourierKernel_neg]
  linarith

/-- Second moment: `∫ x, x ^ 2 * sechFourierKernel η x = η ^ 2 / 2` for `0 < η`. -/
theorem integral_sq_mul_sechFourierKernel {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, x ^ 2 * sechFourierKernel η x = η ^ 2 / 2 := by
  let f : ℝ → ℂ := fun x ↦ (sechFourierKernel η x : ℂ)
  let g : ℝ → ℂ := fun y ↦ ((2 * Real.cosh (2 * Real.pi * η * y) : ℝ) : ℂ)⁻¹
  have hmom : ∀ n : ℕ, n ≤ (2 : ℕ∞) → Integrable (fun x : ℝ ↦ x ^ n • f x) := by
    intro n _
    refine (integrable_pow_abs_mul_sechFourierKernel hη n).mono' ?_ ?_
    · exact ((continuous_pow n).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp
          (continuous_sechFourierKernel hη.ne')).aestronglyMeasurable)
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs, abs_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sechFourierKernel_pos hη x)]
  have hit := congrFun (Real.iteratedDeriv_fourier hmom (n := 2) le_rfl) 0
  have hfg : 𝓕 f = g := funext (Real.fourier_sechFourierKernel hη)
  rw [hfg, Real.fourier_real_eq_integral_exp_smul] at hit
  have hpow : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * 0) * Complex.I) •
      ((-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 • f v)) =
      ((-4 * Real.pi ^ 2 * ∫ x : ℝ, x ^ 2 * sechFourierKernel η x : ℝ) : ℂ) := by
    have hint_eq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * 0) * Complex.I) •
        ((-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 • f v)) =
        fun v : ℝ ↦ ((-4 * Real.pi ^ 2 : ℝ) : ℂ) *
          ((v ^ 2 * sechFourierKernel η v : ℝ) : ℂ) := by
      ext v
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, f, smul_eq_mul]
      push_cast
      rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]
      ring
    rw [hint_eq, integral_const_mul,
      show (∫ v : ℝ, ((v ^ 2 * sechFourierKernel η v : ℝ) : ℂ)) =
        ((∫ x : ℝ, x ^ 2 * sechFourierKernel η x : ℝ) : ℂ) from integral_ofReal]
    push_cast; rfl
  have hd1 : ∀ y : ℝ, HasDerivAt g
      ((-Real.pi * η * Real.sinh (2 * Real.pi * η * y) /
        Real.cosh (2 * Real.pi * η * y) ^ 2 : ℝ) : ℂ) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * η * t) (2 * Real.pi * η) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi * η)
    have hcosh : HasDerivAt (fun t : ℝ ↦ 2 * Real.cosh (2 * Real.pi * η * t))
        (2 * (Real.sinh (2 * Real.pi * η * y) * (2 * Real.pi * η))) y :=
      (hlin.cosh).const_mul 2
    have hinv := (hcosh.inv (mul_pos two_pos (Real.cosh_pos _)).ne').ofReal_comp
    have hinv' : HasDerivAt g
        ((-(2 * (Real.sinh (2 * Real.pi * η * y) * (2 * Real.pi * η))) /
          (2 * Real.cosh (2 * Real.pi * η * y)) ^ 2 : ℝ) : ℂ) y :=
      hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        (Complex.ofReal_inv (2 * Real.cosh (2 * Real.pi * η * t))).symm)
    refine hinv'.congr_deriv ?_
    congr 1
    field_simp [(Real.cosh_pos _).ne']
  have hd2 : HasDerivAt (fun y : ℝ ↦
      ((-Real.pi * η * Real.sinh (2 * Real.pi * η * y) /
        Real.cosh (2 * Real.pi * η * y) ^ 2 : ℝ) : ℂ))
      ((-2 * Real.pi ^ 2 * η ^ 2 : ℝ) : ℂ) 0 := by
    have hnum : HasDerivAt (fun y : ℝ ↦ -Real.pi * η * Real.sinh (2 * Real.pi * η * y))
        (-2 * Real.pi ^ 2 * η ^ 2) 0 := by
      have hlin0 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * η * y) (2 * Real.pi * η) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * η)
      have h0 := (hlin0.sinh).const_mul (-Real.pi * η)
      simpa [mul_zero, Real.cosh_zero] using h0.congr_deriv (by simp [mul_zero]; ring)
    have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * Real.pi * η * y) ^ 2) 0 0 := by
      have hlin0 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * η * y) (2 * Real.pi * η) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * η)
      have h0 : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * Real.pi * η * y) ^ 2)
          (2 * Real.cosh (2 * Real.pi * η * 0) ^ (2 - 1) *
            (Real.sinh (2 * Real.pi * η * 0) * (2 * Real.pi * η))) 0 := (hlin0.cosh).pow 2
      simpa [mul_zero, Real.sinh_zero] using h0
    have hq := (hnum.div hden (by simp [mul_zero, Real.cosh_zero])).ofReal_comp
    simpa [mul_zero, Real.cosh_zero, Real.sinh_zero] using hq
  have hg2 : iteratedDeriv 2 g 0 = ((-2 * Real.pi ^ 2 * η ^ 2 : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_g : deriv g = fun y : ℝ ↦
        ((-Real.pi * η * Real.sinh (2 * Real.pi * η * y) /
          Real.cosh (2 * Real.pi * η * y) ^ 2 : ℝ) : ℂ) :=
      funext fun y ↦ (hd1 y).deriv
    rw [hderiv_g]
    exact hd2.deriv
  rw [hpow, hg2] at hit
  have hre := Complex.ofReal_inj.mp hit
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hmul : Real.pi ^ 2 * (-4 * ∫ x : ℝ, x ^ 2 * sechFourierKernel η x) =
      Real.pi ^ 2 * (-2 * η ^ 2) := by linarith
  have hcancel := mul_left_cancel₀ hpi2 hmul
  linarith

/-! ### Antiderivative and Complex Logarithmic Representation -/

/-- Derivative of `x ↦ Real.arctan (Real.exp (π * x / (2 * η))) / π` is
`Real.sechFourierKernel η x`. -/
theorem hasDerivAt_arctan_exp_div_pi {η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.exp (Real.pi * t / (2 * η))) / Real.pi)
      (sechFourierKernel η x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.pi * t / (2 * η)))
      (Real.exp (Real.pi * x / (2 * η)) * (Real.pi / (2 * η))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / (2 * η)) (Real.pi / (2 * η)) x := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
        ((hasDerivAt_id x).const_mul (Real.pi / (2 * η)))
    exact hlin.exp
  refine (hexp.arctan.div_const Real.pi).congr_deriv ?_
  rw [sechFourierKernel_def, Real.cosh_eq]
  set u := Real.exp (Real.pi * x / (2 * η))
  have hu : u ≠ 0 := (Real.exp_pos _).ne'
  have hneg : Real.exp (-(Real.pi * x / (2 * η))) = u⁻¹ := Real.exp_neg _
  rw [hneg]
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have hsum : u + u⁻¹ ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hη.ne', hu, hden, hsum]
  ring

/-- Antiderivative on `(-∞, x]`: for `0 < η`,
`∫ t in Iic x, sechFourierKernel η t = Real.arctan (Real.exp (π * x / (2 * η))) / π`. -/
theorem integral_Iic_sechFourierKernel {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∫ t in Iic x, sechFourierKernel η t =
      Real.arctan (Real.exp (Real.pi * x / (2 * η))) / Real.pi := by
  have htend_arg : Tendsto (fun t : ℝ ↦ Real.exp (Real.pi * t / (2 * η))) atBot (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hc : 0 < Real.pi / (2 * η) := by positivity
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using tendsto_id.const_mul_atBot hc
  have htend : Tendsto (fun t : ℝ ↦ Real.arctan (Real.exp (Real.pi * t / (2 * η))) / Real.pi)
      atBot (𝓝 0) := by
    have h0 : Real.arctan 0 / Real.pi = 0 := by simp
    simpa [h0] using
      ((Real.continuous_arctan.continuousAt.tendsto.comp htend_arg).div_const Real.pi)
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ ↦ hasDerivAt_arctan_exp_div_pi hη t)
    (integrable_sechFourierKernel hη).integrableOn htend
  simpa using hftc

end Real

namespace Complex

/-- Complex logarithmic representation of `Real.arctan w / π` for real `w`:
`(1 / (2 * π * I)) * log ((1 + I * w) / (1 - I * w)) = (Real.arctan w / π : ℂ)`. -/
theorem ofReal_arctan_div_pi_eq_log (w : ℝ) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        Complex.log ((1 + Complex.I * (w : ℂ)) / (1 - Complex.I * (w : ℂ))) =
      ((Real.arctan w / Real.pi : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_arctan, Complex.arctan]
  have hmul : (w : ℂ) * Complex.I = Complex.I * (w : ℂ) := mul_comm _ _
  rw [hmul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq]

/-- Complex logarithmic representation of the `Iic` integral of `sechFourierKernel`:
for `0 < η`, `∫ t in Iic x, sechFourierKernel η t` equals
`(1 / (2 * π * I)) * log ((1 + I * exp (π * x / (2 * η))) / (1 - I * exp (π * x / (2 * η))))`. -/
theorem ofReal_integral_Iic_sechFourierKernel_eq_log {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ((∫ t in Iic x, Real.sechFourierKernel η t : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        Complex.log ((1 + Complex.I * (Real.exp (Real.pi * x / (2 * η)) : ℂ)) /
          (1 - Complex.I * (Real.exp (Real.pi * x / (2 * η)) : ℂ))) := by
  rw [Real.integral_Iic_sechFourierKernel hη,
    ← ofReal_arctan_div_pi_eq_log (Real.exp (Real.pi * x / (2 * η)))]

/-! ### Non-Vacuity Witnesses at `η = 1` -/

end Complex

namespace Real

/-- Concrete evaluation at `η = 1`, `x = 0`: `sechFourierKernel 1 0 = 1 / 4`. -/
theorem sechFourierKernel_one_zero : sechFourierKernel 1 0 = 1 / 4 := by
  rw [sechFourierKernel_zero]; norm_num

/-- Positivity witness at `η = 1`: `0 < sechFourierKernel 1 x` for all `x : ℝ`. -/
theorem sechFourierKernel_one_pos (x : ℝ) : 0 < sechFourierKernel 1 x :=
  sechFourierKernel_pos one_pos x

end Real

namespace Complex

/-- Concrete complex evaluation at `η = 1`, `z = 0`: `sechFourierKernel 1 0 = 1 / 4`. -/
theorem sechFourierKernel_one_zero : sechFourierKernel 1 0 = (1 / 4 : ℂ) := by
  rw [sechFourierKernel_zero]; norm_num

end Complex
