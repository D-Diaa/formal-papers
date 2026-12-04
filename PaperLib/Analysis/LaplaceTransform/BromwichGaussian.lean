module

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bromwich Gaussian Inversion and Error Function Asymptotics

This module establishes the vertical-line Bromwich Laplace inversion identity for the Gaussian
multiplier $z \mapsto z^{-1} \exp(b z^2)$ ($b > 0$) along any vertical contour
$\mathrm{Re}(z) = c > 0$, together with sharp large-argument asymptotics for `TauCeti.Real.erfc`
and `TauCeti.Real.erf` at $\pm\infty$:

1. **Vertical integrability and Bromwich Gaussian inversion**:
   for $c > 0$, $b > 0$, and $y \in \mathbb{R}$, $z \mapsto e^{z y} z^{-1} e^{b z^2}$ is
   vertically integrable along $\mathrm{Re}(z) = c$, and
   $$\mathcal{B}_c(z \mapsto z^{-1} e^{b z^2})(y)
     = \frac{1 + \mathrm{erf}\bigl(y / \sqrt{4b}\bigr)}{2}.$$
   The proof differentiates under the Bromwich integral sign, evaluates the resulting shifted
   complex Gaussian integral by completing the square, identifies the derivative with that of
   $y \mapsto \frac{1}{2}\bigl(1 + \mathrm{erf}(y / \sqrt{4b})\bigr)$, and fixes the constant
   of integration by taking $y \to -\infty$.
2. **Sharp error-function asymptotics**:
   combining Komatsu's two-sided inequalities (`TauCeti.Real.lt_erfc_komatsu` and
   `TauCeti.Real.erfc_le_komatsu`) yields
   $\lim_{x \to +\infty} \mathrm{erfc}(x)\, x \sqrt{\pi} e^{x^2} = 1$,
   $\lim_{x \to +\infty} (1 - \mathrm{erf}(x))\, x \sqrt{\pi} e^{x^2} = 1$, and
   $\lim_{x \to -\infty} (1 + \mathrm{erf}(x))\, |x| \sqrt{\pi} e^{x^2} = 1$.

## Main declarations

- `LaplaceTransform.verticalIntegrable_inv_mul_cexp_add_sq`
- `LaplaceTransform.bromwichHalfPlane_inv_mul_exp_sq`
- `LaplaceTransform.bromwichHalfPlaneReal_inv_mul_exp_sq`
- `LaplaceTransform.tendsto_erfc_mul_exp_sq_atTop`
- `LaplaceTransform.tendsto_one_sub_erf_atTop`
- `LaplaceTransform.tendsto_one_add_erf_atBot`
-/

public section

namespace LaplaceTransform

open Filter MeasureTheory
open scoped Topology

private lemma vertical_line_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  exact hc.ne' hre

private lemma inv_vertical_line_norm_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖((c : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ ≤ c⁻¹ := by
  have hre : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h1 : |((c : ℂ) + (t : ℂ) * Complex.I).re| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ :=
      Complex.abs_re_le_norm _
    simpa [abs_of_pos hc] using h1
  rw [norm_inv]
  exact inv_anti₀ hc hre

private lemma norm_cexp_vertical_add_sq (c b y t : ℝ) :
    ‖Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
      (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ =
      Real.exp (c * y + b * c ^ 2) * Real.exp (-b * t ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma norm_inv_mul_cexp_vertical_le {c b : ℝ} (hc : 0 < c) (y t : ℝ) :
    ‖Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) *
        (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2))‖ ≤
      (c⁻¹ * Real.exp (c * y + b * c ^ 2)) * Real.exp (-b * t ^ 2) := by
  set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have h1 : ‖Complex.exp (z * (y : ℂ)) * (z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2))‖ =
      ‖z⁻¹‖ * ‖Complex.exp (z * (y : ℂ) + (b : ℂ) * z ^ 2)‖ := by
    rw [norm_mul, norm_mul, mul_left_comm, ← norm_mul, ← Complex.exp_add]
  rw [h1, norm_cexp_vertical_add_sq]
  have hnn : 0 ≤ Real.exp (c * y + b * c ^ 2) * Real.exp (-b * t ^ 2) := by positivity
  calc ‖z⁻¹‖ * (Real.exp (c * y + b * c ^ 2) * Real.exp (-b * t ^ 2))
      ≤ c⁻¹ * (Real.exp (c * y + b * c ^ 2) * Real.exp (-b * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (inv_vertical_line_norm_le hc t) hnn
    _ = (c⁻¹ * Real.exp (c * y + b * c ^ 2)) * Real.exp (-b * t ^ 2) := by ring

private lemma integrable_cexp_vertical_add_sq {c b : ℝ} (hb : 0 < b) (y : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
        (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
        (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
    fun_prop
  refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (c * y + b * c ^ 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_cexp_vertical_add_sq]

/-- Vertical integrability of $z \mapsto e^{z y} z^{-1} e^{b z^2}$ along
$\mathrm{Re}(z) = c > 0$ for every $b > 0$ and $y \in \mathbb{R}$. -/
theorem verticalIntegrable_inv_mul_cexp_add_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (y : ℝ) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (y : ℂ)) * (z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2))) c := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) *
        (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2))) := by
    refine Continuous.mul (by fun_prop) ?_
    refine Continuous.mul ?_ (by fun_prop)
    exact (Continuous.inv₀ (by fun_prop) fun t ↦ vertical_line_ne_zero hc t)
  refine ((integrable_exp_neg_mul_sq hb).const_mul
      (c⁻¹ * Real.exp (c * y + b * c ^ 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  exact norm_inv_mul_cexp_vertical_le hc y t

private lemma integral_cexp_vertical_add_sq {c b : ℝ} (hb : 0 < b) (y : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
          (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) =
      (((1 / (2 * Real.sqrt (Real.pi * b)) * Real.exp (-(y ^ 2 / (4 * b))) : ℝ) : ℂ)) := by
  have hsq : ∀ t : ℝ,
      ((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
          (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 =
        (-((y ^ 2 / (4 * b) : ℝ) : ℂ)) +
          (-(b : ℂ) * ((t : ℂ) + ((-(c + y / (2 * b)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro t
    push_cast
    field_simp [hb.ne']
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hcongr : (fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ) +
        (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) =
      fun t : ℝ ↦
        Complex.exp (-((y ^ 2 / (4 * b) : ℝ) : ℂ)) *
          Complex.exp
            (-(b : ℂ) * ((t : ℂ) + ((-(c + y / (2 * b)) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    ext t
    rw [hsq t, Complex.exp_add]
  rw [hcongr, integral_const_mul]
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := (b : ℂ)) (by simpa using hb) (-(c + y / (2 * b)))
  rw [hgauss]
  have hpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos hb).le, Real.sqrt_eq_rpow]
  rw [hpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hreal : (1 / (2 * Real.pi)) * (Real.exp (-(y ^ 2 / (4 * b))) * Real.sqrt (Real.pi / b)) =
      1 / (2 * Real.sqrt (Real.pi * b)) * Real.exp (-(y ^ 2 / (4 * b))) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hsqrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    rw [Real.sqrt_div hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    field_simp [hpi_pos.ne', hsqrt_pi.ne', hsqrt_b.ne']
    rw [Real.sq_sqrt hpi_pos.le]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    using congrArg Complex.ofReal hreal

private lemma hasDerivAt_bromwich_inv_mul_exp_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (y : ℝ) :
    HasDerivAt
      (bromwichHalfPlane c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)))
      (((1 / (2 * Real.sqrt (Real.pi * b)) * Real.exp (-(y ^ 2 / (4 * b))) : ℝ) : ℂ)) y := by
  let K : ℝ → ℝ → ℂ := fun s t ↦
    Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (s : ℂ)) *
      (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹ *
        Complex.exp ((b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2))
  let K' : ℝ → ℝ → ℂ := fun s t ↦
    Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (s : ℂ) +
      (b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := K) (F' := K')
    (bound := fun t : ℝ ↦ Real.exp (c * (y + 1) + b * c ^ 2) * Real.exp (-b * t ^ 2))
    (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall fun s ↦
      (verticalIntegrable_inv_mul_cexp_add_sq hc hb s).aestronglyMeasurable)
    (verticalIntegrable_inv_mul_cexp_add_sq hc hb y)
    (integrable_cexp_vertical_add_sq hb y).aestronglyMeasurable
    (Eventually.of_forall fun t s hs ↦ ?_)
    ((integrable_exp_neg_mul_sq hb).const_mul _)
    (Eventually.of_forall fun t s _ ↦ ?_)
  · have heq : bromwichHalfPlane c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)) =
        fun s : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, K s t := by
      ext s
      simp [bromwichHalfPlane_def, verticalLineIntegral_def, K]
    rw [heq, ← integral_cexp_vertical_add_sq (c := c) hb y]
    exact hdiff.2.const_mul (1 / (2 * (Real.pi : ℂ)))
  · have hsy : s ≤ y + 1 := by
      have hd : |s - y| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
      linarith [abs_lt.mp hd]
    have hnorm : ‖K' s t‖ = Real.exp (c * s + b * c ^ 2) * Real.exp (-b * t ^ 2) :=
      norm_cexp_vertical_add_sq c b s t
    rw [hnorm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by nlinarith [hc.le])
  · set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := vertical_line_ne_zero hc t
    have hlin : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
    have hmul := (hlin.cexp.mul_const (z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)))
    refine hmul.congr_deriv ?_
    calc Complex.exp (z * (s : ℂ)) * z * (z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2))
        = (z * z⁻¹) * (Complex.exp (z * (s : ℂ)) * Complex.exp ((b : ℂ) * z ^ 2)) := by ring
      _ = 1 * Complex.exp (z * (s : ℂ) + (b : ℂ) * z ^ 2) := by
          rw [mul_inv_cancel₀ hz_ne, Complex.exp_add]
      _ = K' s t := by simp [K', z]

private lemma hasDerivAt_ofReal_one_add_erf_div_two {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (((1 + TauCeti.Real.erf (s / Real.sqrt (4 * b))) / 2 : ℝ) : ℂ))
      (((1 / (2 * Real.sqrt (Real.pi * b)) * Real.exp (-(y ^ 2 / (4 * b))) : ℝ) : ℂ)) y := by
  let a : ℝ := Real.sqrt (4 * b)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hlin : HasDerivAt (fun s : ℝ ↦ s / a) a⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const a⁻¹
  have herf := (TauCeti.Real.hasDerivAt_erf (y / a)).comp y hlin
  have hreal : HasDerivAt
      (fun s : ℝ ↦ (1 + TauCeti.Real.erf (s / a)) / 2)
      ((2 / Real.sqrt Real.pi * Real.exp (-(y / a) ^ 2) * a⁻¹) / 2) y :=
    ((herf.const_add 1).div_const 2)
  have hderiv_eq : (2 / Real.sqrt Real.pi * Real.exp (-(y / a) ^ 2) * a⁻¹) / 2 =
      1 / (2 * Real.sqrt (Real.pi * b)) * Real.exp (-(y ^ 2 / (4 * b))) := by
    have h4b : a ^ 2 = 4 * b := Real.sq_sqrt (by positivity)
    have hexp_arg : -(y / a) ^ 2 = -(y ^ 2 / (4 * b)) := by
      rw [div_pow, h4b]
    have ha_eq : a = 2 * Real.sqrt b := by
      dsimp only [a]
      rw [show (4 : ℝ) * b = 2 ^ 2 * b by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    rw [hexp_arg, ha_eq, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hsqrt_pi.ne', hsqrt_b.ne']
  rw [hderiv_eq] at hreal
  exact hreal.ofReal_comp

private lemma tendsto_bromwich_inv_mul_exp_sq_atBot {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (bromwichHalfPlane c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)))
      atBot (𝓝 0) := by
  have hG : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) := integrable_exp_neg_mul_sq hb
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * (c⁻¹ * Real.exp (b * c ^ 2) * ∫ t : ℝ, Real.exp (-b * t ^ 2))
  have htend_bound : Tendsto (fun y : ℝ ↦ C₀ * Real.exp (c * y)) atBot (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ c * y) atBot atBot :=
      Tendsto.const_mul_atBot hc tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) htend_bound
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ t : ℝ,
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (y : ℂ)) *
        (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹ *
          Complex.exp ((b : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2))‖ ≤
      (c⁻¹ * Real.exp (c * y + b * c ^ 2)) * ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
    calc ‖∫ t : ℝ, _‖
        ≤ ∫ t : ℝ, (c⁻¹ * Real.exp (c * y + b * c ^ 2)) * Real.exp (-b * t ^ 2) :=
          norm_integral_le_of_norm_le (hG.const_mul _)
            (Eventually.of_forall fun t ↦ norm_inv_mul_cexp_vertical_le hc y t)
      _ = (c⁻¹ * Real.exp (c * y + b * c ^ 2)) * ∫ t : ℝ, Real.exp (-b * t ^ 2) :=
          integral_const_mul _ _
  rw [hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * ((c⁻¹ * Real.exp (c * y + b * c ^ 2)) *
          ∫ t : ℝ, Real.exp (-b * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C₀ * Real.exp (c * y) := by
        simp only [C₀, Real.exp_add]
        ring

private lemma tendsto_ofReal_one_add_erf_div_two_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto
      (fun y : ℝ ↦ (((1 + TauCeti.Real.erf (y / Real.sqrt (4 * b))) / 2 : ℝ) : ℂ))
      atBot (𝓝 0) := by
  have ha_pos : 0 < Real.sqrt (4 * b) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : Tendsto (fun y : ℝ ↦ y / Real.sqrt (4 * b)) atBot atBot := by
    simpa [div_eq_mul_inv] using tendsto_id.atBot_mul_const (inv_pos.mpr ha_pos)
  have hreal : Tendsto (fun y : ℝ ↦ (1 + TauCeti.Real.erf (y / Real.sqrt (4 * b))) / 2)
      atBot (𝓝 0) := by
    have h1 := ((TauCeti.Real.tendsto_erf_atBot.comp hdiv).const_add 1).div_const 2
    have h0 : (1 + (-1 : ℝ)) / 2 = 0 := by norm_num
    rwa [h0] at h1
  exact (Complex.continuous_ofReal.tendsto 0).comp hreal

/-- **Bromwich Gaussian inversion formula (complex form)**: for every $c > 0$, $b > 0$, and
$y \in \mathbb{R}$,
$$\mathcal{B}_c(z \mapsto z^{-1} e^{b z^2})(y)
  = \frac{1 + \mathrm{erf}\bigl(y / \sqrt{4 b}\bigr)}{2}.$$ -/
theorem bromwichHalfPlane_inv_mul_exp_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (y : ℝ) :
    bromwichHalfPlane c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)) y =
      (((1 + TauCeti.Real.erf (y / Real.sqrt (4 * b))) / 2 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := bromwichHalfPlane c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2))
  let h : ℝ → ℂ := fun s ↦ (((1 + TauCeti.Real.erf (s / Real.sqrt (4 * b))) / 2 : ℝ) : ℂ)
  let D : ℝ → ℂ := fun s ↦ g s - h s
  have hD_deriv : ∀ s : ℝ, HasDerivAt D 0 s := fun s ↦ by
    simpa only [D, Pi.sub_def, sub_self] using (hasDerivAt_bromwich_inv_mul_exp_sq hc hb s).sub
      (hasDerivAt_ofReal_one_add_erf_div_two hb s)
  have hD_const : ∀ s : ℝ, D s = D y := fun s ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hD_deriv u).differentiableAt)
      (fun u ↦ (hD_deriv u).deriv) s y
  have hD_tend0 : Tendsto D atBot (𝓝 0) := by
    simpa only [sub_self] using (tendsto_bromwich_inv_mul_exp_sq_atBot hc hb).sub
      (tendsto_ofReal_one_add_erf_div_two_atBot hb)
  have hD_tendy : Tendsto D atBot (𝓝 (D y)) :=
    (tendsto_const_nhds (x := D y)).congr (fun s ↦ (hD_const s).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hD_tendy hD_tend0)

/-- **Bromwich Gaussian inversion formula (real form)**: for every $c > 0$, $b > 0$, and
$y \in \mathbb{R}$,
$$\mathcal{B}_c^{\mathbb{R}}(z \mapsto z^{-1} e^{b z^2})(y)
  = \frac{1 + \mathrm{erf}\bigl(y / \sqrt{4 b}\bigr)}{2}.$$ -/
theorem bromwichHalfPlaneReal_inv_mul_exp_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (y : ℝ) :
    bromwichHalfPlaneReal c (fun z : ℂ ↦ z⁻¹ * Complex.exp ((b : ℂ) * z ^ 2)) y =
      (1 + TauCeti.Real.erf (y / Real.sqrt (4 * b))) / 2 := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_inv_mul_exp_sq hc hb y, Complex.ofReal_re]

private lemma tendsto_two_mul_div_add_sqrt_sq_add_atTop (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ ↦ 2 * x / (x + Real.sqrt (x ^ 2 + a))) atTop (𝓝 1) := by
  have ha_div : Tendsto (fun x : ℝ ↦ 1 + a / x ^ 2) atTop (𝓝 1) := by
    have hpow : Tendsto (fun x : ℝ ↦ a / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpow
  have hsqrt : Tendsto (fun x : ℝ ↦ 1 + Real.sqrt (1 + a / x ^ 2)) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_sqrt.tendsto 1).comp ha_div)
    norm_num at h
    exact h
  have hquot : Tendsto (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 + a / x ^ 2))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hsqrt (by norm_num)
    norm_num at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsqrt_eq : Real.sqrt (x ^ 2 + a) = x * Real.sqrt (1 + a / x ^ 2) := by
    have h1 : x ^ 2 + a = x ^ 2 * (1 + a / x ^ 2) := by
      field_simp [hx.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  rw [hsqrt_eq]
  have hden_pos : 0 < 1 + Real.sqrt (1 + a / x ^ 2) := by positivity
  field_simp [hx.ne', hden_pos.ne']

/-- **Asymptotic equivalence for `erfc` at $+\infty$**:
$$\lim_{x \to +\infty} \mathrm{erfc}(x)\, x \sqrt{\pi} e^{x^2} = 1.$$ -/
theorem tendsto_erfc_mul_exp_sq_atTop :
    Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.Real.erfc x * x * Real.sqrt Real.pi * Real.exp (x ^ 2))
      Filter.atTop (𝓝 1) := by
  have hlow := tendsto_two_mul_div_add_sqrt_sq_add_atTop 2 (by norm_num)
  have hhigh := tendsto_two_mul_div_add_sqrt_sq_add_atTop (4 / Real.pi) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt := TauCeti.Real.lt_erfc_komatsu hx.le
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    have hden : 0 < x + Real.sqrt (x ^ 2 + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlt.le
      (by positivity : 0 ≤ x * Real.sqrt Real.pi * Real.exp (x ^ 2))
    refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
    · rw [Real.exp_neg]
      field_simp [hpi.ne', hden.ne', hexp.ne']
    · ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hle := TauCeti.Real.erfc_le_komatsu hx.le
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    have hden : 0 < x + Real.sqrt (x ^ 2 + 4 / Real.pi) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ x * Real.sqrt Real.pi * Real.exp (x ^ 2))
    refine (le_trans (le_of_eq ?_) hmul).trans (le_of_eq ?_)
    · ring
    · rw [Real.exp_neg]
      field_simp [hpi.ne', hden.ne', hexp.ne']

/-- **Asymptotic equivalence for `1 - erf x` at $+\infty$**:
$$\lim_{x \to +\infty} (1 - \mathrm{erf}(x))\, x \sqrt{\pi} e^{x^2} = 1.$$ -/
theorem tendsto_one_sub_erf_atTop :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 - TauCeti.Real.erf x) * x * Real.sqrt Real.pi * Real.exp (x ^ 2))
      Filter.atTop (𝓝 1) := by
  simpa only [← TauCeti.Real.erfc_def] using tendsto_erfc_mul_exp_sq_atTop

/-- **Asymptotic equivalence for `1 + erf x` at $-\infty$**:
$$\lim_{x \to -\infty} (1 + \mathrm{erf}(x))\, |x| \sqrt{\pi} e^{x^2} = 1.$$ -/
theorem tendsto_one_add_erf_atBot :
    Filter.Tendsto
      (fun x : ℝ ↦ (1 + TauCeti.Real.erf x) * |x| * Real.sqrt Real.pi * Real.exp (x ^ 2))
      Filter.atBot (𝓝 1) := by
  refine (tendsto_one_sub_erf_atTop.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  simp only [Function.comp_apply, TauCeti.Real.erf_neg, sub_neg_eq_add, abs_of_neg hx, neg_sq]

end LaplaceTransform
