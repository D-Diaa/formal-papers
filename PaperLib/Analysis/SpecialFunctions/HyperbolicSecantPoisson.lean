module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecantFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousOn
import TauCeti.MeasureTheory.Integral.Kernel.Potential

/-!
# Hyperbolic Secant Poisson-Type Integral, Shift Kernel, and Convolution

This module extends `PaperLib.Analysis.SpecialFunctions.HyperbolicSecantFourier` with the
Poisson-type integral operator, boundary shift approximate identity, and real convolution
associated to the scaled hyperbolic secant kernel
$$K_\eta(x) = \frac{1}{4\eta \cosh(\pi x / (2\eta))} \qquad (\eta > 0).$$

1. **Complex Poisson-type integral (`Complex.sechPoissonIntegral`)**:
   holomorphy and analyticity on the open horizontal strip $\{z \in \mathbb{C} :
   |\mathrm{Im}(z)| < \eta\}$ for every measurable $g : \mathbb{R} \to \mathbb{C}$ satisfying
   $\int_{\mathbb{R}} e^{-\pi |t| / (2\eta)} \|g(t)\|\,\mathrm{d}t < \infty$, and in particular
   for all $g \in L^1(\mathbb{R})$.
2. **Boundary shift kernel (`Real.sechPoissonShiftKernel`) and approximate identity**:
   explicit formula for $K_\eta(u + \mathrm{i}\delta) + K_\eta(u - \mathrm{i}\delta)$,
   positivity, evenness, tail domination by $K_\eta$, unit total mass
   $\int_{\mathbb{R}} P_{\eta,\delta}(y)\,\mathrm{d}y = 1$ for $|\delta| < \eta$, and boundary
   convergence of
   $P_\eta^{\mathbb{C}} g(x + \mathrm{i}\delta) + P_\eta^{\mathbb{C}} g(x - \mathrm{i}\delta)$
   to $g(x)$ as $\delta \to \eta^-$ at continuity points of $g$.
3. **Real convolution (`Real.sechConvolution`) and exact moments**:
   $L^1$ integrability, zeroth/first/second moment identities
   $\int (K_\eta * g) = \frac{1}{2}\int g$, $\int x(K_\eta * g) = \frac{1}{2}\int t g(t)$,
   $\int x^2(K_\eta * g) = \frac{\eta^2}{2}\int g + \frac{1}{2}\int t^2 g(t)$, and the cumulative
   integral $\int_{-\infty}^x (K_\eta * g)(u)\,\mathrm{d}u$.
4. **Non-vacuity witnesses** at $\eta = 1$.

## Main declarations

* `Complex.sechPoissonIntegral`, `Complex.sechPoissonIntegral_def`,
  `Complex.sechPoissonIntegral_apply`, `Complex.sechFourierKernel_conj`,
  `Complex.integrable_sechFourierKernel_sub_mul`,
  `Complex.differentiableOn_sechPoissonIntegral_of_integrable_mul`,
  `Complex.analyticOnNhd_sechPoissonIntegral_of_integrable_mul`,
  `Complex.differentiableOn_sechPoissonIntegral`, `Complex.analyticOnNhd_sechPoissonIntegral`.
* `Real.sechPoissonShiftKernel`, `Real.sechPoissonShiftKernel_def`,
  `Real.sechPoissonShiftKernel_apply`, `Real.sechPoissonShiftKernel_pos`,
  `Real.sechPoissonShiftKernel_nonneg`, `Real.sechPoissonShiftKernel_neg`,
  `Real.even_sechPoissonShiftKernel`, `Real.continuous_sechPoissonShiftKernel`,
  `Real.sechPoissonShiftKernel_le_mul_sechFourierKernel`,
  `Real.norm_sechPoissonShiftKernel_le_mul_sechFourierKernel`,
  `Real.integrable_sechPoissonShiftKernel`, `Real.hasDerivAt_arctan_sinh_div_sin_div_pi`,
  `Real.integral_sechPoissonShiftKernel`.
* `Complex.sechFourierKernel_add_sub_mul_I`, `Complex.sechPoissonIntegral_add_sub_mul_I`,
  `Complex.tendsto_sechPoissonIntegral_add_sub_mul_I`,
  `Complex.tendsto_sechPoissonIntegral_add_sub_mul_I_of_integrable`,
  `Complex.tendsto_sechPoissonIntegral_ofReal_add_sub_mul_I`,
  `Real.tendsto_integral_sechPoissonShiftKernel_mul`,
  `Real.tendsto_two_mul_re_sechPoissonIntegral`.
* `Real.sechConvolution`, `Real.sechConvolution_def`, `Real.sechConvolution_apply`,
  `Real.sechConvolution_nonneg`, `Complex.sechPoissonIntegral_ofReal_eq`,
  `Real.integrable_sechConvolution`, `Real.integral_sechConvolution`,
  `Real.integrable_mul_sechConvolution`, `Real.integral_mul_sechConvolution`,
  `Real.integrable_sq_mul_sechConvolution`, `Real.integral_sq_mul_sechConvolution`,
  `Real.integral_Iic_sechConvolution`.
* Non-vacuity witnesses at $\eta = 1$: `Real.sechPoissonShiftKernel_one_zero_zero`,
  `Real.sechPoissonShiftKernel_one_zero_pos`,
  `Real.integral_sechConvolution_sechFourierKernel_one`,
  `Real.integral_mul_sechConvolution_sechFourierKernel_one`,
  `Real.integral_sq_mul_sechConvolution_sechFourierKernel_one`,
  `Complex.differentiableOn_sechPoissonIntegral_sechFourierKernel_one`,
  `Complex.tendsto_sechPoissonIntegral_sechFourierKernel_one_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

private theorem isOpen_horizontalStrip (η : ℝ) :
    IsOpen {z : ℂ | |z.im| < η} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

namespace Complex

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
  intro h0
  have hk := sechFourierKernel_ne_zero hη hz
  rw [sechFourierKernel_def, h0, mul_zero, inv_zero] at hk
  exact hk rfl

private theorem cos_mul_cosh_le_norm_cosh_add_mul_I (a : ℝ) {b : ℝ} (hb : 0 ≤ Real.cos b) :
    Real.cos b * Real.cosh a ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := by
  refine (sq_le_sq₀ (mul_nonneg hb (Real.cosh_pos a).le) (norm_nonneg _)).mp ?_
  rw [norm_sq_cosh_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cos_sq_add_sin_sq b,
    sq_nonneg (Real.sin b * Real.sinh a)]

private theorem norm_sinh_add_mul_I_le (a b : ℝ) :
    ‖Complex.sinh ((a : ℂ) + (b : ℂ) * I)‖ ≤ Real.cosh a := by
  refine (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos a).le).mp ?_
  have hs : Complex.sinh ((a : ℂ) + (b : ℂ) * I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) +
        ((Real.cosh a * Real.sin b : ℝ) : ℂ) * I := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hs, Complex.sq_norm, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.cos_sq_add_sin_sq b, sq_nonneg (Real.cos b)]

private theorem norm_tanh_add_mul_I_le {a b : ℝ} (hb : 0 < Real.cos b) :
    ‖Complex.tanh ((a : ℂ) + (b : ℂ) * I)‖ ≤ (Real.cos b)⁻¹ := by
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div]
  calc
    ‖Complex.sinh ((a : ℂ) + (b : ℂ) * I)‖ / ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖
        ≤ Real.cosh a / (Real.cos b * Real.cosh a) :=
      div_le_div₀ (Real.cosh_pos a).le (norm_sinh_add_mul_I_le a b)
        (mul_pos hb (Real.cosh_pos a)) (cos_mul_cosh_le_norm_cosh_add_mul_I a hb.le)
    _ = (Real.cos b)⁻¹ := by field_simp [(Real.cosh_pos a).ne']

private theorem cos_pi_div_pos_and_le {η r y : ℝ} (hη : 0 < η) (hr : r < η) (hy : |y| ≤ r) :
    0 < Real.cos (Real.pi * r / (2 * η)) ∧
      Real.cos (Real.pi * r / (2 * η)) ≤ Real.cos (Real.pi * y / (2 * η)) := by
  have hr0 : 0 ≤ r := (abs_nonneg y).trans hy
  have hnn : 0 ≤ Real.pi * |y| / (2 * η) := by positivity
  have harg : Real.pi * |y| / (2 * η) ≤ Real.pi * r / (2 * η) := by gcongr
  have hlt : Real.pi * r / (2 * η) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (Real.pi * r / (2 * η)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hnn, harg], hlt⟩
  have hcos_le : Real.cos (Real.pi * r / (2 * η)) ≤ Real.cos (Real.pi * y / (2 * η)) := by
    rw [← Real.cos_abs (Real.pi * y / (2 * η)), abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * η)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hnn, (harg.trans_lt hlt).le.trans (half_le_self Real.pi_pos.le)⟩
      ⟨by positivity, hlt.le.trans (half_le_self Real.pi_pos.le)⟩ harg
  exact ⟨hcos_pos, hcos_le⟩

private theorem norm_sechFourierKernel_strip_decay {η r : ℝ} (hη : 0 < η) (hr : r < η)
    {z : ℂ} (hz : |z.im| ≤ r) :
    ‖sechFourierKernel η z‖ ≤
      (2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
        Real.exp (-Real.pi * |z.re| / (2 * η)) := by
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_div_pos_and_le hη hr hz
  have hsplit : (Real.pi : ℂ) * z / (2 * (η : ℂ)) =
      ((Real.pi * z.re / (2 * η) : ℝ) : ℂ) +
        ((Real.pi * z.im / (2 * η) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have hcosh_ge : Real.cos (Real.pi * r / (2 * η)) *
      (Real.exp (Real.pi * |z.re| / (2 * η)) / 2) ≤
      ‖Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ := by
    rw [hsplit]
    have h1 := cos_mul_cosh_le_norm_cosh_add_mul_I (Real.pi * z.re / (2 * η))
      (hcos_pos.le.trans hcos_le)
    have h2 : Real.exp (Real.pi * |z.re| / (2 * η)) / 2 ≤
        Real.cosh (Real.pi * z.re / (2 * η)) := by
      rw [← Real.cosh_abs (Real.pi * z.re / (2 * η)), abs_div, abs_mul,
        abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * η), Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi * |z.re| / (2 * η)))]
    exact (mul_le_mul hcos_le h2 (by positivity) (hcos_pos.le.trans hcos_le)).trans h1
  rw [sechFourierKernel_def, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hden : 2 * η * Real.cos (Real.pi * r / (2 * η)) *
      Real.exp (Real.pi * |z.re| / (2 * η)) ≤
      4 * η * ‖Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ := by
    calc 2 * η * Real.cos (Real.pi * r / (2 * η)) *
          Real.exp (Real.pi * |z.re| / (2 * η))
        = 4 * η * (Real.cos (Real.pi * r / (2 * η)) *
            (Real.exp (Real.pi * |z.re| / (2 * η)) / 2)) := by ring
      _ ≤ 4 * η * ‖Complex.cosh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ := by gcongr
  refine (inv_anti₀ (by positivity) hden).trans_eq ?_
  rw [mul_inv, ← Real.exp_neg]
  congr 2; ring

private theorem norm_deriv_sechFourierKernel_strip_decay {η r : ℝ} (hη : 0 < η) (hr : r < η)
    {z : ℂ} (hz : |z.im| ≤ r) :
    ‖-(Real.pi : ℂ) / (2 * (η : ℂ)) * sechFourierKernel η z *
        Complex.tanh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ ≤
      (Real.pi / (2 * η)) * (2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
        (Real.cos (Real.pi * r / (2 * η)))⁻¹ *
        Real.exp (-Real.pi * |z.re| / (2 * η)) := by
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_div_pos_and_le hη hr hz
  have hsplit : (Real.pi : ℂ) * z / (2 * (η : ℂ)) =
      ((Real.pi * z.re / (2 * η) : ℝ) : ℂ) +
        ((Real.pi * z.im / (2 * η) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have htanh_le : ‖Complex.tanh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖ ≤
      (Real.cos (Real.pi * r / (2 * η)))⁻¹ := by
    rw [hsplit]
    exact (norm_tanh_add_mul_I_le (hcos_pos.trans_le hcos_le)).trans
      (inv_anti₀ hcos_pos hcos_le)
  have h1 : ‖-(Real.pi : ℂ) / (2 * (η : ℂ))‖ = Real.pi / (2 * η) := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hη.le]
  rw [norm_mul, norm_mul, h1]
  have hk := norm_sechFourierKernel_strip_decay hη hr hz
  calc
    Real.pi / (2 * η) * ‖sechFourierKernel η z‖ *
        ‖Complex.tanh ((Real.pi : ℂ) * z / (2 * (η : ℂ)))‖
        ≤ Real.pi / (2 * η) * ((2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
            Real.exp (-Real.pi * |z.re| / (2 * η))) *
          (Real.cos (Real.pi * r / (2 * η)))⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) htanh_le (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private theorem exp_neg_abs_sub_le {c : ℝ} (hc : 0 ≤ c) (u t : ℝ) :
    Real.exp (-c * |u - t|) ≤ Real.exp (c * |u|) * Real.exp (-c * |t|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : |t| ≤ |u - t| + |u| := by
    rw [abs_sub_comm]
    simpa [sub_add_cancel] using abs_add_le (t - u) u
  nlinarith

private theorem integrable_exp_neg_mul_norm_of_integrable {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ}
    (hg : Integrable g) :
    Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η))) :=
    Real.continuous_exp.comp (((continuous_const.mul continuous_abs)).div_const _)
  refine hg.norm.bdd_mul (c := (1 : ℝ)) hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg t)) (by positivity)

/-! ### Complex Poisson-Type Integral and Strip Holomorphy -/

/-- Poisson-type convolution of `g : ℝ → ℂ` with `Complex.sechFourierKernel η`:
`sechPoissonIntegral η g z = ∫ t : ℝ, Complex.sechFourierKernel η (z - t) * g t`. -/
noncomputable def sechPoissonIntegral (η : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, sechFourierKernel η (z - (t : ℂ)) * g t

/-- Unapplied definitional equality for `Complex.sechPoissonIntegral`. -/
theorem sechPoissonIntegral_def :
    sechPoissonIntegral = fun η g z ↦ ∫ t : ℝ, sechFourierKernel η (z - (t : ℂ)) * g t := by
  ext η g z; rw [sechPoissonIntegral]

/-- Pointwise evaluation formula for `Complex.sechPoissonIntegral`. -/
@[simp]
theorem sechPoissonIntegral_apply (η : ℝ) (g : ℝ → ℂ) (z : ℂ) :
    sechPoissonIntegral η g z = ∫ t : ℝ, sechFourierKernel η (z - (t : ℂ)) * g t := by
  rw [sechPoissonIntegral]

/-- Conjugation symmetry of the complex hyperbolic secant kernel:
`sechFourierKernel η (star z) = star (sechFourierKernel η z)`. -/
theorem sechFourierKernel_conj (η : ℝ) (z : ℂ) :
    sechFourierKernel η (starRingEnd ℂ z) = starRingEnd ℂ (sechFourierKernel η z) := by
  simp only [sechFourierKernel_def, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  congr 2
  rw [← Complex.cosh_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]

/-- Strip integrability of `t ↦ sechFourierKernel η (z - t) * g t` when `|z.im| < η` and
`t ↦ exp (-π * |t| / (2 * η)) * ‖g t‖` is integrable. -/
theorem integrable_sechFourierKernel_sub_mul {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖))
    {z : ℂ} (hz : |z.im| < η) :
    Integrable (fun t : ℝ ↦ sechFourierKernel η (z - (t : ℂ)) * g t) := by
  have hcont : Continuous (fun t : ℝ ↦ sechFourierKernel η (z - (t : ℂ))) :=
    (continuousOn_sechFourierKernel hη).comp_continuous
      (continuous_const.sub Complex.continuous_ofReal) fun t ↦ by simpa using hz
  have hcos_pos := (cos_pi_div_pos_and_le hη hz le_rfl).1
  let C : ℝ := (2 * η * Real.cos (Real.pi * |z.im| / (2 * η)))⁻¹ *
    Real.exp (Real.pi * |z.re| / (2 * η))
  refine (hg.const_mul C).mono' (hcont.aestronglyMeasurable.mul hg_meas)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  have hk := norm_sechFourierKernel_strip_decay hη hz (z := z - (t : ℂ)) (by simp)
  have hexp : Real.exp (-Real.pi * |(z - (t : ℂ)).re| / (2 * η)) ≤
      Real.exp (Real.pi * |z.re| / (2 * η)) * Real.exp (-Real.pi * |t| / (2 * η)) := by
    have h1 := exp_neg_abs_sub_le (by positivity : 0 ≤ Real.pi / (2 * η)) z.re t
    have hexp1 : -Real.pi * |(z - (t : ℂ)).re| / (2 * η) =
        -(Real.pi / (2 * η)) * |z.re - t| := by simp; ring
    have hexp2 : Real.pi * |z.re| / (2 * η) = (Real.pi / (2 * η)) * |z.re| := by ring
    have hexp3 : -Real.pi * |t| / (2 * η) = -(Real.pi / (2 * η)) * |t| := by ring
    rw [hexp1, hexp2, hexp3]
    exact h1
  calc
    ‖sechFourierKernel η (z - (t : ℂ))‖ * ‖g t‖
        ≤ ((2 * η * Real.cos (Real.pi * |z.im| / (2 * η)))⁻¹ *
            (Real.exp (Real.pi * |z.re| / (2 * η)) *
              Real.exp (-Real.pi * |t| / (2 * η)))) * ‖g t‖ :=
      mul_le_mul_of_nonneg_right
        (hk.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (norm_nonneg _)
    _ = C * (Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖) := by dsimp [C]; ring

/-- Holomorphy of `Complex.sechPoissonIntegral η g` on `{z : ℂ | |z.im| < η}` for
`0 < η` and measurable `g` satisfying `∫ ‖g t‖ * exp (-π * |t| / (2 * η)) < ∞`. -/
theorem differentiableOn_sechPoissonIntegral_of_integrable_mul {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖)) :
    DifferentiableOn ℂ (sechPoissonIntegral η g) {z : ℂ | |z.im| < η} := by
  intro z₀ hz₀
  let ε : ℝ := (η - |z₀.im|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [show |z₀.im| < η from hz₀]
  let r : ℝ := |z₀.im| + ε
  have hr : r < η := by dsimp [r, ε]; linarith [show |z₀.im| < η from hz₀]
  have hs_ball : Metric.ball z₀ ε ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε
  have hsub_strip : ∀ z ∈ Metric.ball z₀ ε, |z.im| ≤ r := fun z hz ↦ by
    have him : |z.im - z₀.im| < ε :=
      (Complex.abs_im_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    linarith [show |z.im| ≤ |z.im - z₀.im| + |z₀.im| by
      simpa [sub_add_cancel] using abs_add_le (z.im - z₀.im) z₀.im]
  have hsub_re : ∀ z ∈ Metric.ball z₀ ε, |z.re| ≤ |z₀.re| + ε := fun z hz ↦ by
    have hre : |z.re - z₀.re| < ε :=
      (Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    linarith [show |z.re| ≤ |z.re - z₀.re| + |z₀.re| by
      simpa [sub_add_cancel] using abs_add_le (z.re - z₀.re) z₀.re]
  let F : ℂ → ℝ → ℂ := fun z t ↦ sechFourierKernel η (z - (t : ℂ)) * g t
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (-(Real.pi : ℂ) / (2 * (η : ℂ)) * sechFourierKernel η (z - (t : ℂ)) *
      Complex.tanh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ)))) * g t
  let C : ℝ := (Real.pi / (2 * η)) * (2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
    (Real.cos (Real.pi * r / (2 * η)))⁻¹ * Real.exp (Real.pi * (|z₀.re| + ε) / (2 * η))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [hs_ball] with z hz
    exact (integrable_sechFourierKernel_sub_mul hη hg_meas hg
      ((hsub_strip z hz).trans_lt hr)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) := integrable_sechFourierKernel_sub_mul hη hg_meas hg hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hcont : Continuous (fun t : ℝ ↦
        -(Real.pi : ℂ) / (2 * (η : ℂ)) * sechFourierKernel η (z₀ - (t : ℂ)) *
          Complex.tanh ((Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (η : ℂ)))) := by
      refine (continuous_const.mul ((continuousOn_sechFourierKernel hη).comp_continuous
        (continuous_const.sub Complex.continuous_ofReal) fun t ↦ by simpa using hz₀)).mul ?_
      have harg : Continuous (fun t : ℝ ↦ (Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (η : ℂ))) :=
        (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).div_const _
      have htanh : (fun t : ℝ ↦
            Complex.tanh ((Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (η : ℂ)))) =
          fun t : ℝ ↦
            Complex.sinh ((Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (η : ℂ))) /
              Complex.cosh ((Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (η : ℂ))) :=
        funext fun t ↦ Complex.tanh_eq_sinh_div_cosh _
      rw [htanh]
      exact (Complex.continuous_sinh.comp harg).div (Complex.continuous_cosh.comp harg)
        fun t ↦ cosh_strip_ne_zero hη (by simpa using hz₀)
    exact hcont.aestronglyMeasurable.mul hg_meas
  have h_bound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ ε,
      ‖F' z t‖ ≤ C * (Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖) := by
    filter_upwards with t z hz
    rw [show F' z t = _ * g t from rfl, norm_mul]
    have hd := norm_deriv_sechFourierKernel_strip_decay hη hr (z := z - (t : ℂ))
      (by simpa using hsub_strip z hz)
    have hexp : Real.exp (-Real.pi * |(z - (t : ℂ)).re| / (2 * η)) ≤
        Real.exp (Real.pi * (|z₀.re| + ε) / (2 * η)) *
          Real.exp (-Real.pi * |t| / (2 * η)) := by
      have h1 : Real.exp (-Real.pi * |z.re - t| / (2 * η)) ≤
          Real.exp (Real.pi * |z.re| / (2 * η)) * Real.exp (-Real.pi * |t| / (2 * η)) := by
        have h1' := exp_neg_abs_sub_le (by positivity : 0 ≤ Real.pi / (2 * η)) z.re t
        have hexp1 : -Real.pi * |z.re - t| / (2 * η) =
            -(Real.pi / (2 * η)) * |z.re - t| := by ring
        have hexp2 : Real.pi * |z.re| / (2 * η) = (Real.pi / (2 * η)) * |z.re| := by ring
        have hexp3 : -Real.pi * |t| / (2 * η) = -(Real.pi / (2 * η)) * |t| := by ring
        rw [hexp1, hexp2, hexp3]; exact h1'
      have h2 : Real.exp (Real.pi * |z.re| / (2 * η)) ≤
          Real.exp (Real.pi * (|z₀.re| + ε) / (2 * η)) := by
        refine Real.exp_le_exp.mpr ?_
        have := hsub_re z hz
        gcongr
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have hcos_pos := (cos_pi_div_pos_and_le hη hr (by simpa using hsub_strip z hz)).1
    have hpref : 0 ≤ (Real.pi / (2 * η)) *
        (2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
        (Real.cos (Real.pi * r / (2 * η)))⁻¹ := by positivity
    calc
      ‖-(Real.pi : ℂ) / (2 * (η : ℂ)) * sechFourierKernel η (z - (t : ℂ)) *
          Complex.tanh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ)))‖ * ‖g t‖
          ≤ ((Real.pi / (2 * η)) * (2 * η * Real.cos (Real.pi * r / (2 * η)))⁻¹ *
              (Real.cos (Real.pi * r / (2 * η)))⁻¹ *
              (Real.exp (Real.pi * (|z₀.re| + ε) / (2 * η)) *
                Real.exp (-Real.pi * |t| / (2 * η)))) * ‖g t‖ :=
        mul_le_mul_of_nonneg_right
          (hd.trans (mul_le_mul_of_nonneg_left hexp hpref)) (norm_nonneg _)
      _ = C * (Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖) := by dsimp [C]; ring
  have h_diff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards with t z hz
    have hstrip : |(z - (t : ℂ)).im| < η := by
      simpa using (hsub_strip z hz).trans_lt hr
    have hk_deriv : HasDerivAt (fun w : ℂ ↦ sechFourierKernel η (w - (t : ℂ)))
        (-(Real.pi : ℂ) / (2 * (η : ℂ)) * sechFourierKernel η (z - (t : ℂ)) *
          Complex.tanh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ)))) z := by
      have hsub : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * (w - (t : ℂ)) / (2 * (η : ℂ)))
          ((Real.pi : ℂ) / (2 * (η : ℂ))) z := by
        simpa using
          (((hasDerivAt_id z).sub_const (t : ℂ)).const_mul (Real.pi : ℂ)).div_const _
      have hcosh : HasDerivAt (fun w : ℂ ↦
            (4 * (η : ℂ)) * Complex.cosh ((Real.pi : ℂ) * (w - (t : ℂ)) / (2 * (η : ℂ))))
          ((4 * (η : ℂ)) * (Complex.sinh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ))) *
            ((Real.pi : ℂ) / (2 * (η : ℂ))))) z :=
        ((Complex.hasDerivAt_cosh _).comp z hsub).const_mul _
      have hne : (4 * (η : ℂ)) *
          Complex.cosh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ))) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη.ne'))
          (cosh_strip_ne_zero hη hstrip)
      refine ((hcosh.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
        sechFourierKernel_def η (w - (t : ℂ)))).congr_deriv ?_
      rw [sechFourierKernel_def, Complex.tanh_eq_sinh_div_cosh]
      have heta : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
      have hcne : Complex.cosh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (η : ℂ))) ≠ 0 :=
        cosh_strip_ne_zero hη hstrip
      field_simp [heta, hcne]
    exact (hk_deriv.mul_const (g t)).congr_deriv rfl
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_ball hF_meas hF_int hF'_meas
    h_bound (hg.const_mul C) h_diff).2
  simpa only [sechPoissonIntegral_def] using hderiv.differentiableAt.differentiableWithinAt

/-- Analyticity of `Complex.sechPoissonIntegral η g` on `{z : ℂ | |z.im| < η}` for
`0 < η` and measurable `g` satisfying `∫ ‖g t‖ * exp (-π * |t| / (2 * η)) < ∞`. -/
theorem analyticOnNhd_sechPoissonIntegral_of_integrable_mul {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖)) :
    AnalyticOnNhd ℂ (sechPoissonIntegral η g) {z : ℂ | |z.im| < η} :=
  (differentiableOn_sechPoissonIntegral_of_integrable_mul hη hg_meas hg).analyticOnNhd
    (isOpen_horizontalStrip η)

/-- Holomorphy of `Complex.sechPoissonIntegral η g` on `{z : ℂ | |z.im| < η}` for
`0 < η` and `g ∈ L¹(ℝ)`. -/
theorem differentiableOn_sechPoissonIntegral {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ}
    (hg : Integrable g) :
    DifferentiableOn ℂ (sechPoissonIntegral η g) {z : ℂ | |z.im| < η} :=
  differentiableOn_sechPoissonIntegral_of_integrable_mul hη hg.aestronglyMeasurable
    (integrable_exp_neg_mul_norm_of_integrable hη hg)

/-- Analyticity of `Complex.sechPoissonIntegral η g` on `{z : ℂ | |z.im| < η}` for
`0 < η` and `g ∈ L¹(ℝ)`. -/
theorem analyticOnNhd_sechPoissonIntegral {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ}
    (hg : Integrable g) :
    AnalyticOnNhd ℂ (sechPoissonIntegral η g) {z : ℂ | |z.im| < η} :=
  (differentiableOn_sechPoissonIntegral hη hg).analyticOnNhd (isOpen_horizontalStrip η)

end Complex

namespace Real

/-! ### Boundary Shift Kernel and Unit Mass -/

/-- Real boundary shift kernel arising from `K_η(y + iδ) + K_η(y - iδ)`:
`(2 * η)⁻¹ * (sin (π * (η - δ) / (2 * η)) * cosh (π * y / (2 * η))) /`
`(sin (π * (η - δ) / (2 * η)) ^ 2 + sinh (π * y / (2 * η)) ^ 2)`. -/
noncomputable def sechPoissonShiftKernel (η δ y : ℝ) : ℝ :=
  (2 * η)⁻¹ *
    (Real.sin (Real.pi * (η - δ) / (2 * η)) * Real.cosh (Real.pi * y / (2 * η))) /
    (Real.sin (Real.pi * (η - δ) / (2 * η)) ^ 2 + Real.sinh (Real.pi * y / (2 * η)) ^ 2)

/-- Unapplied definitional equality for `Real.sechPoissonShiftKernel`. -/
theorem sechPoissonShiftKernel_def :
    sechPoissonShiftKernel = fun η δ y ↦
      (2 * η)⁻¹ *
        (Real.sin (Real.pi * (η - δ) / (2 * η)) * Real.cosh (Real.pi * y / (2 * η))) /
        (Real.sin (Real.pi * (η - δ) / (2 * η)) ^ 2 + Real.sinh (Real.pi * y / (2 * η)) ^ 2) := by
  ext η δ y; rw [sechPoissonShiftKernel]

/-- Pointwise evaluation formula for `Real.sechPoissonShiftKernel`. -/
theorem sechPoissonShiftKernel_apply (η δ y : ℝ) :
    sechPoissonShiftKernel η δ y =
      (2 * η)⁻¹ *
        (Real.sin (Real.pi * (η - δ) / (2 * η)) * Real.cosh (Real.pi * y / (2 * η))) /
        (Real.sin (Real.pi * (η - δ) / (2 * η)) ^ 2 + Real.sinh (Real.pi * y / (2 * η)) ^ 2) := by
  rw [sechPoissonShiftKernel]

private theorem sin_shift_pos {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) :
    0 < Real.sin (Real.pi * (η - δ) / (2 * η)) := by
  have hδ' := abs_lt.mp hδ
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · exact div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

private theorem sin_shift_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : |δ| ≤ η) :
    0 ≤ Real.sin (Real.pi * (η - δ) / (2 * η)) := by
  have hδ' := abs_le.mp hδ
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

/-- Strict positivity of `Real.sechPoissonShiftKernel η δ y` when `0 < η` and `|δ| < η`. -/
theorem sechPoissonShiftKernel_pos {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) (y : ℝ) :
    0 < sechPoissonShiftKernel η δ y := by
  rw [sechPoissonShiftKernel_apply]
  have hs := sin_shift_pos hη hδ
  have hc := Real.cosh_pos (Real.pi * y / (2 * η))
  have hden : 0 < Real.sin (Real.pi * (η - δ) / (2 * η)) ^ 2 +
      Real.sinh (Real.pi * y / (2 * η)) ^ 2 := by positivity
  exact div_pos (mul_pos (by positivity) (mul_pos hs hc)) hden

/-- Nonnegativity of `Real.sechPoissonShiftKernel η δ y` when `0 ≤ η` and `|δ| ≤ η`. -/
theorem sechPoissonShiftKernel_nonneg {η δ : ℝ} (hη : 0 ≤ η) (hδ : |δ| ≤ η) (y : ℝ) :
    0 ≤ sechPoissonShiftKernel η δ y := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · simp [sechPoissonShiftKernel_apply]
  · rw [sechPoissonShiftKernel_apply]
    have hs := sin_shift_nonneg hη_pos hδ
    have hc := (Real.cosh_pos (Real.pi * y / (2 * η))).le
    have hden : 0 ≤ Real.sin (Real.pi * (η - δ) / (2 * η)) ^ 2 +
        Real.sinh (Real.pi * y / (2 * η)) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg hs hc)) hden

/-- Evenness in `y`: `sechPoissonShiftKernel η δ (-y) = sechPoissonShiftKernel η δ y`. -/
@[simp, grind =]
theorem sechPoissonShiftKernel_neg (η δ y : ℝ) :
    sechPoissonShiftKernel η δ (-y) = sechPoissonShiftKernel η δ y := by
  simp [sechPoissonShiftKernel_apply, mul_neg, neg_div]

/-- `Real.sechPoissonShiftKernel η δ` is an even function on `ℝ`. -/
theorem even_sechPoissonShiftKernel (η δ : ℝ) :
    Function.Even (sechPoissonShiftKernel η δ) :=
  fun y ↦ sechPoissonShiftKernel_neg η δ y

/-- Continuity of `Real.sechPoissonShiftKernel η δ` on `ℝ` when `0 < η` and `|δ| < η`. -/
theorem continuous_sechPoissonShiftKernel {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) :
    Continuous (sechPoissonShiftKernel η δ) := by
  rw [sechPoissonShiftKernel_def]
  have hs := sin_shift_pos hη hδ
  refine Continuous.div ?_ ?_ fun y ↦ ?_
  · exact continuous_const.mul (continuous_const.mul
      (Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const _)))
  · exact continuous_const.add
      ((Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const _)).pow 2)
  · positivity

private theorem cosh_le_cosh_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have h2 : 0 ≤ 1 - Real.exp (-(b + a)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hexp1 : Real.exp b * Real.exp (-(b + a)) = Real.exp (-a) := by rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp a * Real.exp (-(b + a)) = Real.exp (-b) := by rw [← Real.exp_add]; ring_nf
  nlinarith [mul_nonneg h1 h2]

private theorem tanh_sq_mul_cosh_sq_le_sinh_sq {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ |x|) :
    Real.tanh x₀ ^ 2 * Real.cosh x ^ 2 ≤ Real.sinh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos (Real.cosh_pos x₀) 2)]
  have hcosh : Real.cosh x₀ ≤ Real.cosh x := by
    rw [← Real.cosh_abs x]
    exact cosh_le_cosh_of_nonneg_le hx₀ hx
  have hcosh_sq : Real.cosh x₀ ^ 2 ≤ Real.cosh x ^ 2 :=
    sq_le_sq₀ (Real.cosh_pos x₀).le (Real.cosh_pos x).le |>.mpr hcosh
  nlinarith [Real.cosh_sq_sub_sinh_sq x₀, Real.cosh_sq_sub_sinh_sq x]

/-- Tail domination on `|y| ≥ r > 0`: `sechPoissonShiftKernel η δ y` is bounded by a
decaying multiple of `sechFourierKernel η y`. -/
theorem sechPoissonShiftKernel_le_mul_sechFourierKernel {η δ r y : ℝ} (hη : 0 < η)
    (hδ : |δ| ≤ η) (hr : 0 < r) (hy : r ≤ |y|) :
    sechPoissonShiftKernel η δ y ≤
      (2 * Real.sin (Real.pi * (η - δ) / (2 * η)) / Real.tanh (Real.pi * r / (2 * η)) ^ 2) *
        sechFourierKernel η y := by
  rw [sechPoissonShiftKernel_apply, sechFourierKernel_def]
  set s := Real.sin (Real.pi * (η - δ) / (2 * η))
  set x₀ := Real.pi * r / (2 * η)
  set x := Real.pi * y / (2 * η)
  have hs : 0 ≤ s := sin_shift_nonneg hη hδ
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hx_abs : x₀ ≤ |x| := by
    dsimp [x₀, x]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * η)]
    gcongr
  have htanh_pos : 0 < Real.tanh x₀ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx₀) (Real.cosh_pos x₀)
  have hden_le : Real.tanh x₀ ^ 2 * Real.cosh x ^ 2 ≤ s ^ 2 + Real.sinh x ^ 2 := by
    have h1 := tanh_sq_mul_cosh_sq_le_sinh_sq hx₀.le hx_abs
    linarith [sq_nonneg s]
  have hden_pos : 0 < Real.tanh x₀ ^ 2 * Real.cosh x ^ 2 :=
    mul_pos (pow_pos htanh_pos 2) (pow_pos (Real.cosh_pos x) 2)
  have hnum : 0 ≤ (2 * η)⁻¹ * (s * Real.cosh x) :=
    mul_nonneg (by positivity) (mul_nonneg hs (Real.cosh_pos x).le)
  calc
    (2 * η)⁻¹ * (s * Real.cosh x) / (s ^ 2 + Real.sinh x ^ 2)
        ≤ (2 * η)⁻¹ * (s * Real.cosh x) / (Real.tanh x₀ ^ 2 * Real.cosh x ^ 2) :=
      div_le_div_of_nonneg_left hnum hden_pos hden_le
    _ = (2 * s / Real.tanh x₀ ^ 2) * (4 * η * Real.cosh x)⁻¹ := by
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      field_simp [hη.ne', htanh_pos.ne', hch]
      ring

/-- Norm tail domination on `|y| ≥ r > 0` for `Real.sechPoissonShiftKernel`. -/
theorem norm_sechPoissonShiftKernel_le_mul_sechFourierKernel {η δ r y : ℝ} (hη : 0 < η)
    (hδ : |δ| ≤ η) (hr : 0 < r) (hy : r ≤ |y|) :
    ‖sechPoissonShiftKernel η δ y‖ ≤
      (2 * Real.sin (Real.pi * (η - δ) / (2 * η)) / Real.tanh (Real.pi * r / (2 * η)) ^ 2) *
        sechFourierKernel η y := by
  rw [Real.norm_of_nonneg (sechPoissonShiftKernel_nonneg hη.le hδ y)]
  exact sechPoissonShiftKernel_le_mul_sechFourierKernel hη hδ hr hy

private theorem sechPoissonShiftKernel_le_global {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η)
    (y : ℝ) :
    sechPoissonShiftKernel η δ y ≤
      (2 / Real.sin (Real.pi * (η - δ) / (2 * η))) * sechFourierKernel η y := by
  rw [sechPoissonShiftKernel_apply, sechFourierKernel_def]
  set s := Real.sin (Real.pi * (η - δ) / (2 * η))
  set x := Real.pi * y / (2 * η)
  have hs : 0 < s := sin_shift_pos hη hδ
  have hs_le : s ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hden_le : s ^ 2 * Real.cosh x ^ 2 ≤ s ^ 2 + Real.sinh x ^ 2 := by
    have hch : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hmul : s ^ 2 * Real.sinh x ^ 2 ≤ 1 * Real.sinh x ^ 2 :=
      mul_le_mul_of_nonneg_right hs_le (sq_nonneg _)
    nlinarith
  have hden_pos : 0 < s ^ 2 * Real.cosh x ^ 2 :=
    mul_pos (pow_pos hs 2) (pow_pos (Real.cosh_pos x) 2)
  have hnum : 0 ≤ (2 * η)⁻¹ * (s * Real.cosh x) :=
    mul_nonneg (by positivity) (mul_nonneg hs.le (Real.cosh_pos x).le)
  calc
    (2 * η)⁻¹ * (s * Real.cosh x) / (s ^ 2 + Real.sinh x ^ 2)
        ≤ (2 * η)⁻¹ * (s * Real.cosh x) / (s ^ 2 * Real.cosh x ^ 2) :=
      div_le_div_of_nonneg_left hnum hden_pos hden_le
    _ = (2 / s) * (4 * η * Real.cosh x)⁻¹ := by
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      field_simp [hη.ne', hs.ne', hch]
      ring

/-- Integrability of `Real.sechPoissonShiftKernel η δ` on `ℝ` for `0 < η` and `|δ| < η`. -/
theorem integrable_sechPoissonShiftKernel {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) :
    Integrable (sechPoissonShiftKernel η δ) := by
  let C : ℝ := 2 / Real.sin (Real.pi * (η - δ) / (2 * η))
  refine ((integrable_sechFourierKernel hη).const_mul C).mono'
    (continuous_sechPoissonShiftKernel hη hδ).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (sechPoissonShiftKernel_pos hη hδ y).le]
  exact sechPoissonShiftKernel_le_global hη hδ y

/-- Derivative of the antiderivative `y ↦ arctan (sinh (π * y / (2 * η)) / sin (...)) / π`
is `Real.sechPoissonShiftKernel η δ y`. -/
theorem hasDerivAt_arctan_sinh_div_sin_div_pi {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        Real.arctan (Real.sinh (Real.pi * t / (2 * η)) /
          Real.sin (Real.pi * (η - δ) / (2 * η))) / Real.pi)
      (sechPoissonShiftKernel η δ y) y := by
  have hs : Real.sin (Real.pi * (η - δ) / (2 * η)) ≠ 0 := (sin_shift_pos hη hδ).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / (2 * η)) (Real.pi / (2 * η)) y := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
      ((hasDerivAt_id y).const_mul (Real.pi / (2 * η)))
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ Real.sinh (Real.pi * t / (2 * η)) /
        Real.sin (Real.pi * (η - δ) / (2 * η)))
      (Real.cosh (Real.pi * y / (2 * η)) * (Real.pi / (2 * η)) /
        Real.sin (Real.pi * (η - δ) / (2 * η))) y :=
    hlin.sinh.div_const _
  refine (hdiv.arctan.div_const Real.pi).congr_deriv ?_
  rw [sechPoissonShiftKernel_apply]
  have halg (s sh ch : ℝ) (hs0 : s ≠ 0) (h1 : s ^ 2 + sh ^ 2 ≠ 0)
      (h2 : 1 + (sh / s) ^ 2 ≠ 0) :
      1 / (1 + (sh / s) ^ 2) * (ch * (Real.pi / (2 * η)) / s) / Real.pi =
        (2 * η)⁻¹ * (s * ch) / (s ^ 2 + sh ^ 2) := by
    field_simp [Real.pi_ne_zero, hη.ne', hs0, h1, h2]
  exact halg (Real.sin (Real.pi * (η - δ) / (2 * η))) (Real.sinh (Real.pi * y / (2 * η)))
    (Real.cosh (Real.pi * y / (2 * η))) hs (by positivity) (by positivity)

/-- Unit total mass of the boundary shift kernel:
`∫ y : ℝ, sechPoissonShiftKernel η δ y = 1` for `0 < η` and `|δ| < η`. -/
theorem integral_sechPoissonShiftKernel {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) :
    ∫ y : ℝ, sechPoissonShiftKernel η δ y = 1 := by
  have hs : 0 < Real.sin (Real.pi * (η - δ) / (2 * η)) := sin_shift_pos hη hδ
  have hc : 0 < Real.pi / (2 * η) := by positivity
  have htend_sinh_top : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
        (tendsto_const_nhds (x := (-1 / 2 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
    rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
  have htend_sinh_bot : Tendsto Real.sinh atBot atBot := by
    have heq : Real.sinh = fun y : ℝ ↦ -Real.sinh (-y) := funext fun y ↦ by simp
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp (htend_sinh_top.comp tendsto_neg_atBot_atTop)
  have htend_arg_top : Tendsto (fun t : ℝ ↦
      Real.sinh (Real.pi * t / (2 * η)) / Real.sin (Real.pi * (η - δ) / (2 * η)))
      atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.pi * t / (2 * η)) atTop atTop := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using tendsto_id.const_mul_atTop hc
    simpa [div_eq_mul_inv] using
      (htend_sinh_top.comp h1).atTop_mul_const (inv_pos.mpr hs)
  have htend_arg_bot : Tendsto (fun t : ℝ ↦
      Real.sinh (Real.pi * t / (2 * η)) / Real.sin (Real.pi * (η - δ) / (2 * η)))
      atBot atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.pi * t / (2 * η)) atBot atBot := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using tendsto_id.const_mul_atBot hc
    simpa [div_eq_mul_inv] using
      (htend_sinh_bot.comp h1).atBot_mul_const (inv_pos.mpr hs)
  have htop : Tendsto (fun t : ℝ ↦
      Real.arctan (Real.sinh (Real.pi * t / (2 * η)) /
        Real.sin (Real.pi * (η - δ) / (2 * η))) / Real.pi) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlim : (Real.pi / 2) / Real.pi = (1 / 2 : ℝ) := by field_simp [Real.pi_ne_zero]
    rw [← hlim]
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      htend_arg_top).div_const Real.pi
  have hbot : Tendsto (fun t : ℝ ↦
      Real.arctan (Real.sinh (Real.pi * t / (2 * η)) /
        Real.sin (Real.pi * (η - δ) / (2 * η))) / Real.pi) atBot (𝓝 (-(1 / 2 : ℝ))) := by
    have hlim : (-(Real.pi / 2)) / Real.pi = -(1 / 2 : ℝ) := by field_simp [Real.pi_ne_zero]
    rw [← hlim]
    exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      htend_arg_bot).div_const Real.pi
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun y ↦ hasDerivAt_arctan_sinh_div_sin_div_pi hη hδ y)
    (integrable_sechPoissonShiftKernel hη hδ) hbot htop
  linarith

end Real

namespace Complex

/-! ### Boundary Shift Functional Equation and Approximate-Identity Limit -/

private theorem complex_sech_sum_identity (η C H a b S : ℝ) (hη : η ≠ 0)
    (hp : ((C * a : ℝ) : ℂ) + ((H * b : ℝ) : ℂ) * I ≠ 0)
    (hm : ((C * a : ℝ) : ℂ) - ((H * b : ℝ) : ℂ) * I ≠ 0)
    (hden : C ^ 2 * a ^ 2 + H ^ 2 * b ^ 2 = S ^ 2 + H ^ 2)
    (hpos : S ^ 2 + H ^ 2 ≠ 0) (ha : a = S) :
    ((4 * (η : ℂ)) * (((C * a : ℝ) : ℂ) + ((H * b : ℝ) : ℂ) * I))⁻¹ +
        ((4 * (η : ℂ)) * (((C * a : ℝ) : ℂ) - ((H * b : ℝ) : ℂ) * I))⁻¹ =
      (((2 * η)⁻¹ * (S * C) / (S ^ 2 + H ^ 2) : ℝ) : ℂ) := by
  let z₁ : ℂ := ((C * a : ℝ) : ℂ) + ((H * b : ℝ) : ℂ) * I
  let z₂ : ℂ := ((C * a : ℝ) : ℂ) - ((H * b : ℝ) : ℂ) * I
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hsum : z₂ + z₁ = 2 * ((S * C : ℝ) : ℂ) := by
    dsimp [z₁, z₂]; rw [ha]; push_cast; ring
  have hprod : z₁ * z₂ = ((S ^ 2 + H ^ 2 : ℝ) : ℂ) := by
    dsimp [z₁, z₂]
    have h1 : (((C * a : ℝ) : ℂ) + ((H * b : ℝ) : ℂ) * I) *
        (((C * a : ℝ) : ℂ) - ((H * b : ℝ) : ℂ) * I) =
        ((C ^ 2 * a ^ 2 + H ^ 2 * b ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination -((H : ℂ) * (b : ℂ)) ^ 2 * Complex.I_sq
    rw [h1, hden]
  have hfrac : (4 * (η : ℂ) * z₁)⁻¹ + (4 * (η : ℂ) * z₂)⁻¹ =
      (z₂ + z₁) / (4 * (η : ℂ) * (z₁ * z₂)) := by
    have hz₁ : z₁ ≠ 0 := hp
    have hz₂ : z₂ ≠ 0 := hm
    field_simp [hηc, hz₁, hz₂]
  rw [hfrac, hsum, hprod]
  push_cast
  have hden_c : ((S : ℂ) ^ 2 + (H : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
  field_simp [hηc, hden_c]
  ring

/-- Boundary shift functional equation: for `0 < η`, `|δ| < η`, and `u : ℝ`,
`sechFourierKernel η (u + δ * I) + sechFourierKernel η (u - δ * I)` equals
`Real.sechPoissonShiftKernel η δ u`. -/
theorem sechFourierKernel_add_sub_mul_I {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) (u : ℝ) :
    sechFourierKernel η ((u : ℂ) + (δ : ℂ) * I) +
        sechFourierKernel η ((u : ℂ) - (δ : ℂ) * I) =
      (Real.sechPoissonShiftKernel η δ u : ℂ) := by
  let x : ℝ := Real.pi * u / (2 * η)
  let α : ℝ := Real.pi * δ / (2 * η)
  let β : ℝ := Real.pi * (η - δ) / (2 * η)
  have hβ : β = Real.pi / 2 - α := by dsimp [α, β]; field_simp [hη.ne']
  have hsin_eq : Real.sin β = Real.cos α := by rw [hβ, Real.sin_pi_div_two_sub]
  have hp_im : |((u : ℂ) + (δ : ℂ) * I).im| < η := by simpa using hδ
  have hm_im : |((u : ℂ) - (δ : ℂ) * I).im| < η := by simpa using hδ
  have harg_p : (Real.pi : ℂ) * ((u : ℂ) + (δ : ℂ) * I) / (2 * (η : ℂ)) =
      (x : ℂ) + (α : ℂ) * I := by apply Complex.ext <;> simp [x, α, div_eq_mul_inv]
  have harg_m : (Real.pi : ℂ) * ((u : ℂ) - (δ : ℂ) * I) / (2 * (η : ℂ)) =
      (x : ℂ) - (α : ℂ) * I := by apply Complex.ext <;> simp [x, α, div_eq_mul_inv]
  have hp_ne : Complex.cosh ((x : ℂ) + (α : ℂ) * I) ≠ 0 := by
    rw [← harg_p]; exact cosh_strip_ne_zero hη hp_im
  have hm_ne : Complex.cosh ((x : ℂ) - (α : ℂ) * I) ≠ 0 := by
    rw [← harg_m]; exact cosh_strip_ne_zero hη hm_im
  have hcp : Complex.cosh ((x : ℂ) + (α : ℂ) * I) =
      ((Real.cosh x * Real.cos α : ℝ) : ℂ) + ((Real.sinh x * Real.sin α : ℝ) : ℂ) * I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hcm : Complex.cosh ((x : ℂ) - (α : ℂ) * I) =
      ((Real.cosh x * Real.cos α : ℝ) : ℂ) - ((Real.sinh x * Real.sin α : ℝ) : ℂ) * I := by
    rw [Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hden_eq : Real.cosh x ^ 2 * Real.cos α ^ 2 + Real.sinh x ^ 2 * Real.sin α ^ 2 =
      Real.sin β ^ 2 + Real.sinh x ^ 2 := by
    rw [hsin_eq]; nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cos_sq_add_sin_sq α]
  have hden_pos : 0 < Real.sin β ^ 2 + Real.sinh x ^ 2 := by
    have hδ' := abs_lt.mp hδ
    have hβ_lt : β < Real.pi := by
      dsimp [β]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi
      (by dsimp [β]; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hδ'.2)) (by positivity))
      hβ_lt
    positivity
  rw [sechFourierKernel_def, sechFourierKernel_def, harg_p, harg_m,
    Real.sechPoissonShiftKernel_apply, hcp, hcm]
  exact complex_sech_sum_identity η (Real.cosh x) (Real.sinh x) (Real.cos α) (Real.sin α)
    (Real.sin β) hη.ne' (hcp ▸ hp_ne) (hcm ▸ hm_ne) hden_eq hden_pos.ne' hsin_eq.symm

/-- Representation of `sechPoissonIntegral η g (x + δ * I) + sechPoissonIntegral η g (x - δ * I)`
as a convolution against `Real.sechPoissonShiftKernel η δ` for `|δ| < η`. -/
theorem sechPoissonIntegral_add_sub_mul_I {η δ : ℝ} (hη : 0 < η) (hδ : |δ| < η) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖)) (x : ℝ) :
    sechPoissonIntegral η g ((x : ℂ) + (δ : ℂ) * I) +
        sechPoissonIntegral η g ((x : ℂ) - (δ : ℂ) * I) =
      ∫ y : ℝ, (Real.sechPoissonShiftKernel η δ y : ℂ) * g (x - y) := by
  have hp_int : Integrable (fun t : ℝ ↦
      sechFourierKernel η (((x : ℂ) + (δ : ℂ) * I) - (t : ℂ)) * g t) :=
    integrable_sechFourierKernel_sub_mul hη hg_meas hg (by simpa using hδ)
  have hm_int : Integrable (fun t : ℝ ↦
      sechFourierKernel η (((x : ℂ) - (δ : ℂ) * I) - (t : ℂ)) * g t) :=
    integrable_sechFourierKernel_sub_mul hη hg_meas hg (by simpa using hδ)
  rw [sechPoissonIntegral_apply, sechPoissonIntegral_apply, ← integral_add hp_int hm_int]
  have hcomb : (fun t : ℝ ↦
      sechFourierKernel η (((x : ℂ) + (δ : ℂ) * I) - (t : ℂ)) * g t +
        sechFourierKernel η (((x : ℂ) - (δ : ℂ) * I) - (t : ℂ)) * g t) =
      fun t : ℝ ↦ (Real.sechPoissonShiftKernel η δ (x - t) : ℂ) * g t := by
    ext t
    have h1 : ((x : ℂ) + (δ : ℂ) * I) - (t : ℂ) = (((x - t : ℝ) : ℂ) + (δ : ℂ) * I) := by
      push_cast; ring
    have h2 : ((x : ℂ) - (δ : ℂ) * I) - (t : ℂ) = (((x - t : ℝ) : ℂ) - (δ : ℂ) * I) := by
      push_cast; ring
    rw [← add_mul, h1, h2, sechFourierKernel_add_sub_mul_I hη hδ (x - t)]
  rw [hcomb]
  simpa only [sub_sub_cancel] using
    MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ (Real.sechPoissonShiftKernel η δ y : ℂ) * g (x - y)) volume x

/-- Approximate-identity boundary limit: for `0 < η`, measurable `g` with
`∫ exp (-π * |t| / (2 * η)) * ‖g t‖ < ∞`, and `g` continuous at `x`,
`sechPoissonIntegral η g (x + δ * I) + sechPoissonIntegral η g (x - δ * I) → g x` as `δ → η⁻`. -/
theorem tendsto_sechPoissonIntegral_add_sub_mul_I {η : ℝ} (hη : 0 < η) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖))
    {x : ℝ} (hgx : ContinuousAt g x) :
    Tendsto (fun δ : ℝ ↦
        sechPoissonIntegral η g ((x : ℂ) + (δ : ℂ) * I) +
          sechPoissonIntegral η g ((x : ℂ) - (δ : ℂ) * I))
      (nhdsWithin η (Set.Iio η)) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hgx (ε / 2) (half_pos hε)
  let c0 : ℝ := (2 * η)⁻¹ * Real.exp (Real.pi * |x| / (2 * η))
  let I0 : ℝ := ∫ t : ℝ, Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖
  let M : ℝ := c0 * I0 + (1 / 2) * ‖g x‖
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun t ↦ by positivity
  have hM_nonneg : 0 ≤ M := by positivity
  let K : ℝ := 2 / Real.tanh (Real.pi * r / (2 * η)) ^ 2 * M
  have hK_tend : Tendsto (fun δ : ℝ ↦ Real.sin (Real.pi * (η - δ) / (2 * η)) * K)
      (𝓝 η) (𝓝 0) := by
    have harg : Tendsto (fun δ : ℝ ↦ Real.pi * (η - δ) / (2 * η)) (𝓝 η) (𝓝 0) := by
      have h0 : Real.pi * (η - η) / (2 * η) = 0 := by simp
      rw [← h0]
      exact ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _).continuousAt
    simpa using ((Real.continuous_sin.continuousAt.tendsto.comp harg).mul_const K)
  have hK_ev : ∀ᶠ δ in nhdsWithin η (Set.Iio η),
      Real.sin (Real.pi * (η - δ) / (2 * η)) * K < ε / 2 :=
    (hK_tend.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hε))
  have hIoo_ev : ∀ᶠ δ in nhdsWithin η (Set.Iio η), δ ∈ Set.Ioo 0 η := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hη), self_mem_nhdsWithin] with δ h0 hlt
    exact ⟨h0, hlt⟩
  filter_upwards [hIoo_ev, hK_ev] with δ hδ_mem hδ_small
  have hδ : |δ| < η := abs_lt.mpr ⟨by linarith [hδ_mem.1], hδ_mem.2⟩
  rw [sechPoissonIntegral_add_sub_mul_I hη hδ hg_meas hg x, dist_eq_norm]
  have hp_int : Integrable (fun t : ℝ ↦
      sechFourierKernel η (((x : ℂ) + (δ : ℂ) * I) - (t : ℂ)) * g t) :=
    integrable_sechFourierKernel_sub_mul hη hg_meas hg (by simpa using hδ)
  have hm_int : Integrable (fun t : ℝ ↦
      sechFourierKernel η (((x : ℂ) - (δ : ℂ) * I) - (t : ℂ)) * g t) :=
    integrable_sechFourierKernel_sub_mul hη hg_meas hg (by simpa using hδ)
  have hshift_g :
      Integrable (fun y : ℝ ↦ (Real.sechPoissonShiftKernel η δ y : ℂ) * g (x - y)) := by
    have hsum :
        Integrable (fun t : ℝ ↦ (Real.sechPoissonShiftKernel η δ (x - t) : ℂ) * g t) := by
      refine (hp_int.add hm_int).congr (Eventually.of_forall fun t ↦ ?_)
      have h1 : ((x : ℂ) + (δ : ℂ) * I) - (t : ℂ) = (((x - t : ℝ) : ℂ) + (δ : ℂ) * I) := by
        push_cast; ring
      have h2 : ((x : ℂ) - (δ : ℂ) * I) - (t : ℂ) = (((x - t : ℝ) : ℂ) - (δ : ℂ) * I) := by
        push_cast; ring
      dsimp only [Pi.add_apply]
      rw [← add_mul, h1, h2, sechFourierKernel_add_sub_mul_I hη hδ (x - t)]
    simpa only [sub_sub_cancel] using hsum.comp_sub_left x
  have hshift_const : Integrable (fun y : ℝ ↦ (Real.sechPoissonShiftKernel η δ y : ℂ) * g x) :=
    (Real.integrable_sechPoissonShiftKernel hη hδ).ofReal.mul_const (g x)
  have hgx_eq : g x = ∫ y : ℝ, (Real.sechPoissonShiftKernel η δ y : ℂ) * g x := by
    have hi : (∫ y : ℝ, (Real.sechPoissonShiftKernel η δ y : ℂ)) =
        ((∫ y : ℝ, Real.sechPoissonShiftKernel η δ y : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, hi, Real.integral_sechPoissonShiftKernel hη hδ]; simp
  rw [hgx_eq, ← integral_sub hshift_g hshift_const]
  have hdiff_eq : (fun y : ℝ ↦
      (Real.sechPoissonShiftKernel η δ y : ℂ) * g (x - y) -
        (Real.sechPoissonShiftKernel η δ y : ℂ) * g x) =
      fun y : ℝ ↦ (Real.sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) - g x) := by ext y; ring
  rw [hdiff_eq]
  have hnorm_diff : (∫ y : ℝ, ‖(Real.sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) - g x)‖) =
      ∫ y : ℝ, Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖ := by
    congr 1; ext y
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sechPoissonShiftKernel_pos hη hδ y).le]
  let Cδ : ℝ :=
    2 * Real.sin (Real.pi * (η - δ) / (2 * η)) / Real.tanh (Real.pi * r / (2 * η)) ^ 2
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (η - δ) / (2 * η)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hδ_mem.2.le)) (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hδ_mem.1]
  have hCδ_nonneg : 0 ≤ Cδ := div_nonneg (mul_nonneg zero_le_two hsin_nn) (sq_nonneg _)
  let b1 : ℝ → ℝ := fun y ↦ (ε / 2) * Real.sechPoissonShiftKernel η δ y
  let b21 : ℝ → ℝ := fun y ↦ c0 * (Real.exp (-Real.pi * |x - y| / (2 * η)) * ‖g (x - y)‖)
  let b22 : ℝ → ℝ := fun y ↦ Real.sechFourierKernel η y * ‖g x‖
  let b2 : ℝ → ℝ := fun y ↦ Cδ * (b21 y + b22 y)
  let bound : ℝ → ℝ := fun y ↦ b1 y + b2 y
  have h_exp_shift : Integrable (fun y : ℝ ↦
      Real.exp (-Real.pi * |x - y| / (2 * η)) * ‖g (x - y)‖) := hg.comp_sub_left x
  have hb1 : Integrable b1 := (Real.integrable_sechPoissonShiftKernel hη hδ).const_mul (ε / 2)
  have hb21 : Integrable b21 := h_exp_shift.const_mul c0
  have hb22 : Integrable b22 := (Real.integrable_sechFourierKernel hη).mul_const ‖g x‖
  have hb2 : Integrable b2 := (hb21.add hb22).const_mul Cδ
  have hbound_int : Integrable bound := hb1.add hb2
  have hbound_le : ∀ y : ℝ, Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖ ≤ bound y := by
    intro y
    have hP := (Real.sechPoissonShiftKernel_pos hη hδ y).le
    rcases lt_or_ge |y| r with hy_lt | hy_ge
    · have hg_lt : ‖g (x - y) - g x‖ < ε / 2 := by
        rw [← dist_eq_norm]; refine hr_ball ?_
        simpa [dist_eq_norm, sub_sub_cancel_left] using hy_lt
      have h1 : Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖ ≤ b1 y := by
        dsimp [b1]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hg_lt.le hP
      have h2 : 0 ≤ b2 y := by
        dsimp [b2, b21, b22]; have := (Real.sechFourierKernel_pos hη y).le; positivity
      exact h1.trans (le_add_of_nonneg_right h2)
    · have htail := Real.sechPoissonShiftKernel_le_mul_sechFourierKernel hη hδ.le hr_pos hy_ge
      have htri : ‖g (x - y) - g x‖ ≤ ‖g (x - y)‖ + ‖g x‖ := norm_sub_le _ _
      have hk_bound : Real.sechFourierKernel η y ≤
          c0 * Real.exp (-Real.pi * |x - y| / (2 * η)) := by
        have hk := Real.norm_sechFourierKernel_le hη y
        rw [Real.norm_of_nonneg (Real.sechFourierKernel_pos hη y).le] at hk
        have hexp : Real.exp (-Real.pi * |y| / (2 * η)) ≤
            Real.exp (Real.pi * |x| / (2 * η)) * Real.exp (-Real.pi * |x - y| / (2 * η)) := by
          have h1 := exp_neg_abs_sub_le (by positivity : 0 ≤ Real.pi / (2 * η)) x (x - y)
          rw [sub_sub_cancel] at h1
          have hexp1 : -Real.pi * |y| / (2 * η) = -(Real.pi / (2 * η)) * |y| := by ring
          have hexp2 : Real.pi * |x| / (2 * η) = (Real.pi / (2 * η)) * |x| := by ring
          have hexp3 : -Real.pi * |x - y| / (2 * η) = -(Real.pi / (2 * η)) * |x - y| := by ring
          rw [hexp1, hexp2, hexp3]; exact h1
        calc Real.sechFourierKernel η y ≤ (2 * η)⁻¹ * Real.exp (-Real.pi * |y| / (2 * η)) := hk
          _ ≤ (2 * η)⁻¹ *
              (Real.exp (Real.pi * |x| / (2 * η)) * Real.exp (-Real.pi * |x - y| / (2 * η))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = c0 * Real.exp (-Real.pi * |x - y| / (2 * η)) := by dsimp [c0]; ring
      have hmain : Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖ ≤ b2 y := by
        dsimp [b2, b21, b22]
        calc Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖
            ≤ (Cδ * Real.sechFourierKernel η y) * (‖g (x - y)‖ + ‖g x‖) :=
              mul_le_mul htail htri (norm_nonneg _)
                (mul_nonneg hCδ_nonneg (Real.sechFourierKernel_pos hη y).le)
          _ = Cδ * (Real.sechFourierKernel η y * ‖g (x - y)‖ +
              Real.sechFourierKernel η y * ‖g x‖) := by ring
          _ ≤ Cδ * (c0 * (Real.exp (-Real.pi * |x - y| / (2 * η)) * ‖g (x - y)‖) +
              Real.sechFourierKernel η y * ‖g x‖) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCδ_nonneg
            calc Real.sechFourierKernel η y * ‖g (x - y)‖
                ≤ (c0 * Real.exp (-Real.pi * |x - y| / (2 * η))) * ‖g (x - y)‖ :=
                  mul_le_mul_of_nonneg_right hk_bound (norm_nonneg _)
              _ = c0 * (Real.exp (-Real.pi * |x - y| / (2 * η)) * ‖g (x - y)‖) := by ring
      exact hmain.trans (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hP))
  have hint_norm : Integrable (fun y : ℝ ↦
      ‖(Real.sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) - g x)‖) :=
    (hshift_g.sub hshift_const).norm.congr (Eventually.of_forall fun y ↦ by dsimp; rw [mul_sub])
  have hint_real :
      Integrable (fun y : ℝ ↦ Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖) :=
    hint_norm.congr (Eventually.of_forall fun y ↦ by
      dsimp only
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sechPoissonShiftKernel_pos hη hδ y).le])
  have hbound_val : ∫ y : ℝ, bound y = ε / 2 + Cδ * M := by
    rw [show bound = fun y ↦ b1 y + b2 y from rfl, integral_add hb1 hb2]
    have hb1_val : ∫ y : ℝ, b1 y = ε / 2 := by
      dsimp [b1]; rw [integral_const_mul, Real.integral_sechPoissonShiftKernel hη hδ, mul_one]
    have hb2_val : ∫ y : ℝ, b2 y = Cδ * M := by
      dsimp [b2]
      rw [integral_const_mul, show (fun y : ℝ ↦ b21 y + b22 y) = fun y ↦ b21 y + b22 y from rfl,
        integral_add hb21 hb22]
      have h1 : ∫ y : ℝ, b21 y = c0 * I0 := by
        dsimp [b21]; rw [integral_const_mul]
        congr 1; exact MeasureTheory.integral_sub_left_eq_self
          (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * ‖g t‖) volume x
      have h2 : ∫ y : ℝ, b22 y = (1 / 2) * ‖g x‖ := by
        dsimp [b22]; rw [integral_mul_const, Real.integral_sechFourierKernel hη]
      rw [h1, h2]
    rw [hb1_val, hb2_val]
  calc
    ‖∫ y : ℝ, (Real.sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) - g x)‖
        ≤ ∫ y : ℝ, ‖(Real.sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) - g x)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, Real.sechPoissonShiftKernel η δ y * ‖g (x - y) - g x‖ := hnorm_diff
    _ ≤ ∫ y : ℝ, bound y := integral_mono hint_real hbound_int hbound_le
    _ = ε / 2 + Cδ * M := hbound_val
    _ = ε / 2 + Real.sin (Real.pi * (η - δ) / (2 * η)) * K := by
      congr 1; dsimp [Cδ, K]; ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Approximate-identity boundary limit for `L¹` functions `g : ℝ → ℂ`. -/
theorem tendsto_sechPoissonIntegral_add_sub_mul_I_of_integrable {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℂ} (hg : Integrable g) {x : ℝ} (hgx : ContinuousAt g x) :
    Tendsto (fun δ : ℝ ↦
        sechPoissonIntegral η g ((x : ℂ) + (δ : ℂ) * I) +
          sechPoissonIntegral η g ((x : ℂ) - (δ : ℂ) * I))
      (nhdsWithin η (Set.Iio η)) (𝓝 (g x)) :=
  tendsto_sechPoissonIntegral_add_sub_mul_I hη hg.aestronglyMeasurable
    (integrable_exp_neg_mul_norm_of_integrable hη hg) hgx

/-- Real-valued specialization of the approximate-identity boundary limit in `ℂ`. -/
theorem tendsto_sechPoissonIntegral_ofReal_add_sub_mul_I {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * |g t|))
    {x : ℝ} (hgx : ContinuousAt g x) :
    Tendsto (fun δ : ℝ ↦
        sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ)) ((x : ℂ) + (δ : ℂ) * I) +
          sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ)) ((x : ℂ) - (δ : ℂ) * I))
      (nhdsWithin η (Set.Iio η)) (𝓝 ((g x : ℝ) : ℂ)) :=
  tendsto_sechPoissonIntegral_add_sub_mul_I hη
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hg)
    (Complex.continuous_ofReal.continuousAt.comp hgx)

end Complex

namespace Real

/-- Real approximate-identity boundary limit for `sechPoissonShiftKernel`:
`∫ t, sechPoissonShiftKernel η δ (x - t) * g t → g x` as `δ → η⁻` at continuity points of `g`. -/
theorem tendsto_integral_sechPoissonShiftKernel_mul {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * |g t|))
    {x : ℝ} (hgx : ContinuousAt g x) :
    Tendsto (fun δ : ℝ ↦ ∫ t : ℝ, sechPoissonShiftKernel η δ (x - t) * g t)
      (nhdsWithin η (Set.Iio η)) (𝓝 (g x)) := by
  have ht := Complex.tendsto_sechPoissonIntegral_ofReal_add_sub_mul_I hη hg_meas hg hgx
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  have hIoo : ∀ᶠ δ in nhdsWithin η (Set.Iio η), δ ∈ Set.Ioo 0 η := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hη), self_mem_nhdsWithin] with δ h0 hlt
    exact ⟨h0, hlt⟩
  filter_upwards [hIoo] with δ hδ_mem
  have hδ : |δ| < η := abs_lt.mpr ⟨by linarith [hδ_mem.1], hδ_mem.2⟩
  have hid := Complex.sechPoissonIntegral_add_sub_mul_I hη hδ
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hg) x
  have hsub : (∫ y : ℝ, (sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) : ℂ)) =
      ((∫ t : ℝ, sechPoissonShiftKernel η δ (x - t) * g t : ℝ) : ℂ) := by
    have hshift : (∫ y : ℝ, sechPoissonShiftKernel η δ y * g (x - y)) =
        ∫ t : ℝ, sechPoissonShiftKernel η δ (x - t) * g t := by
      simpa only [sub_sub_cancel] using
        MeasureTheory.integral_sub_left_eq_self
          (fun t : ℝ ↦ sechPoissonShiftKernel η δ (x - t) * g t) volume x
    have hcast : (fun y : ℝ ↦ (sechPoissonShiftKernel η δ y : ℂ) * (g (x - y) : ℂ)) =
        fun y : ℝ ↦ ((sechPoissonShiftKernel η δ y * g (x - y) : ℝ) : ℂ) := by
      ext y; push_cast; rfl
    have hi : (∫ y : ℝ, ((sechPoissonShiftKernel η δ y * g (x - y) : ℝ) : ℂ)) =
        ((∫ y : ℝ, sechPoissonShiftKernel η δ y * g (x - y) : ℝ) : ℂ) := integral_ofReal
    rw [hcast, hi, hshift]
  simp only [Function.comp_def]
  rw [hid, hsub, Complex.ofReal_re]

/-- For real-valued `g`, twice the real part of `Complex.sechPoissonIntegral η g (x + δ * I)`
converges to `g x` as `δ → η⁻` at continuity points of `g`. -/
theorem tendsto_two_mul_re_sechPoissonIntegral {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * |t| / (2 * η)) * |g t|))
    {x : ℝ} (hgx : ContinuousAt g x) :
    Tendsto (fun δ : ℝ ↦
        2 * (Complex.sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ))
          ((x : ℂ) + (δ : ℂ) * Complex.I)).re)
      (nhdsWithin η (Set.Iio η)) (𝓝 (g x)) := by
  have ht := Complex.tendsto_sechPoissonIntegral_ofReal_add_sub_mul_I hη hg_meas hg hgx
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Complex.ofReal_re] at hre
  refine hre.congr fun δ ↦ ?_
  have hconj : Complex.sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ))
        ((x : ℂ) - (δ : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ))
        ((x : ℂ) + (δ : ℂ) * Complex.I)) := by
    rw [Complex.sechPoissonIntegral_apply, Complex.sechPoissonIntegral_apply, ← integral_conj]
    congr 1; ext t
    have hz : ((x : ℂ) - (δ : ℂ) * Complex.I - (t : ℂ)) =
        starRingEnd ℂ ((x : ℂ) + (δ : ℂ) * Complex.I - (t : ℂ)) := by
      simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [map_mul, Complex.conj_ofReal, hz, Complex.sechFourierKernel_conj]
  simp only [Function.comp_def, Complex.add_re, hconj, Complex.conj_re]
  ring

/-! ### Real Convolution and Exact Moments -/

/-- Real convolution with `Real.sechFourierKernel η`:
`sechConvolution η g x = ∫ t : ℝ, Real.sechFourierKernel η (x - t) * g t`. -/
noncomputable def sechConvolution (η : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, sechFourierKernel η (x - t) * g t

/-- Unapplied definitional equality for `Real.sechConvolution`. -/
theorem sechConvolution_def :
    sechConvolution = fun η g x ↦ ∫ t : ℝ, sechFourierKernel η (x - t) * g t := by
  ext η g x; rw [sechConvolution]

/-- Pointwise evaluation formula for `Real.sechConvolution`. -/
@[simp]
theorem sechConvolution_apply (η : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    sechConvolution η g x = ∫ t : ℝ, sechFourierKernel η (x - t) * g t := by
  rw [sechConvolution]

/-- Nonnegativity of `Real.sechConvolution η g` when `0 ≤ η` and `g ≥ 0`. -/
theorem sechConvolution_nonneg {η : ℝ} (hη : 0 ≤ η) {g : ℝ → ℝ} (hg : ∀ t : ℝ, 0 ≤ g t)
    (x : ℝ) :
    0 ≤ sechConvolution η g x := by
  rw [sechConvolution_apply]
  exact integral_nonneg fun t ↦ mul_nonneg (sechFourierKernel_nonneg hη _) (hg t)

end Real

namespace Complex

/-- On the real axis, `Complex.sechPoissonIntegral` of a real-valued function reduces to
`Real.sechConvolution`. -/
theorem sechPoissonIntegral_ofReal_eq (η : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    sechPoissonIntegral η (fun t : ℝ ↦ (g t : ℂ)) (x : ℂ) =
      (Real.sechConvolution η g x : ℂ) := by
  rw [sechPoissonIntegral_apply, Real.sechConvolution_apply]
  have heq : (fun t : ℝ ↦ sechFourierKernel η ((x : ℂ) - (t : ℂ)) * (g t : ℂ)) =
      fun t : ℝ ↦ ((Real.sechFourierKernel η (x - t) * g t : ℝ) : ℂ) := by
    ext t
    have hsub : (x : ℂ) - (t : ℂ) = ((x - t : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, sechFourierKernel_ofReal]; push_cast; rfl
  rw [heq]; exact integral_ofReal

end Complex

namespace Real

private theorem integrable_prod_sechFourierKernel_sub_mul {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ sechFourierKernel η (p.2 - p.1) * g p.1)
      (volume.prod volume) :=
  (integrable_sechFourierKernel hη).integrable_prod_comp_sub_mul measurable_id.aemeasurable hg

private theorem integrable_prod_mul_sechFourierKernel_sub_mul {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg : Integrable g) (hg1 : Integrable (fun t : ℝ ↦ t * g t)) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * (sechFourierKernel η (p.2 - p.1) * g p.1))
      (volume.prod volume) := by
  have hk1 : Integrable (fun u : ℝ ↦ |u| * sechFourierKernel η u) := by
    simpa using integrable_pow_abs_mul_sechFourierKernel hη 1
  have h1 := hk1.integrable_prod_comp_sub_mul measurable_id.aemeasurable hg.norm
  have h2 := (integrable_sechFourierKernel hη).integrable_prod_comp_sub_mul
    measurable_id.aemeasurable hg1.norm
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * (sechFourierKernel η (p.2 - p.1) * g p.1))
      (volume.prod volume) :=
    continuous_snd.aestronglyMeasurable.mul
      (integrable_prod_sechFourierKernel_sub_mul hη hg).aestronglyMeasurable
  refine (h1.add h2).mono' hm (Eventually.of_forall fun p ↦ ?_)
  have hP := (sechFourierKernel_pos hη (p.2 - p.1)).le
  have htri : |p.2| ≤ |p.2 - p.1| + |p.1| := by
    simpa [sub_add_cancel] using abs_add_le (p.2 - p.1) p.1
  dsimp only [Pi.add_apply, id_eq]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
  calc
    |p.2| * (sechFourierKernel η (p.2 - p.1) * |g p.1|)
        ≤ (|p.2 - p.1| + |p.1|) * (sechFourierKernel η (p.2 - p.1) * |g p.1|) :=
      mul_le_mul_of_nonneg_right htri (mul_nonneg hP (abs_nonneg _))
    _ = |p.2 - p.1| * sechFourierKernel η (p.2 - p.1) * |g p.1| +
        sechFourierKernel η (p.2 - p.1) * (|p.1| * |g p.1|) := by ring

private theorem integrable_prod_sq_mul_sechFourierKernel_sub_mul {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg : Integrable g) (hg2 : Integrable (fun t : ℝ ↦ t ^ 2 * g t)) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * (sechFourierKernel η (p.2 - p.1) * g p.1))
      (volume.prod volume) := by
  have h1 := (integrable_sq_mul_sechFourierKernel hη).integrable_prod_comp_sub_mul
    measurable_id.aemeasurable hg.norm
  have h2 := (integrable_sechFourierKernel hη).integrable_prod_comp_sub_mul
    measurable_id.aemeasurable hg2.norm
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.2 ^ 2 * (sechFourierKernel η (p.2 - p.1) * g p.1))
      (volume.prod volume) :=
    (continuous_snd.pow 2).aestronglyMeasurable.mul
      (integrable_prod_sechFourierKernel_sub_mul hη hg).aestronglyMeasurable
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hm (Eventually.of_forall fun p ↦ ?_)
  have hP := (sechFourierKernel_pos hη (p.2 - p.1)).le
  have hsq : p.2 ^ 2 ≤ 2 * (p.2 - p.1) ^ 2 + 2 * p.1 ^ 2 := by
    nlinarith [sq_nonneg (p.2 - 2 * p.1)]
  dsimp only [Pi.add_apply, id_eq]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.2),
    abs_of_nonneg (sq_nonneg p.1), abs_of_nonneg hP]
  calc
    p.2 ^ 2 * (sechFourierKernel η (p.2 - p.1) * |g p.1|)
        ≤ (2 * (p.2 - p.1) ^ 2 + 2 * p.1 ^ 2) * (sechFourierKernel η (p.2 - p.1) * |g p.1|) :=
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hP (abs_nonneg _))
    _ = 2 * ((p.2 - p.1) ^ 2 * sechFourierKernel η (p.2 - p.1) * |g p.1|) +
        2 * (sechFourierKernel η (p.2 - p.1) * (p.1 ^ 2 * |g p.1|)) := by ring

/-- `L¹` integrability of `Real.sechConvolution η g` for `0 < η` and `g ∈ L¹(ℝ)`. -/
theorem integrable_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (sechConvolution η g) := by
  simpa only [sechConvolution_def, id_eq] using
    (integrable_sechFourierKernel hη).integral_comp_sub_mul measurable_id.aemeasurable hg

/-- Zeroth moment of `Real.sechConvolution`:
`∫ x, sechConvolution η g x = (1 / 2) * ∫ t, g t` for `0 < η` and `g ∈ L¹(ℝ)`. -/
theorem integral_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x : ℝ, sechConvolution η g x = (1 / 2) * ∫ t : ℝ, g t := by
  have hswap : Integrable
      (Function.uncurry fun x t : ℝ ↦ sechFourierKernel η (x - t) * g t)
      (volume.prod volume) :=
    (integrable_prod_sechFourierKernel_sub_mul hη hg).swap
  simp only [sechConvolution_apply]
  rw [MeasureTheory.integral_integral_swap hswap]
  calc
    ∫ t : ℝ, ∫ x : ℝ, sechFourierKernel η (x - t) * g t
        = ∫ t : ℝ, (∫ x : ℝ, sechFourierKernel η (x - t)) * g t := by
          congr 1; ext t; exact integral_mul_const _ _
    _ = ∫ t : ℝ, (1 / 2) * g t := by
          congr 1; ext t
          rw [MeasureTheory.integral_sub_right_eq_self (sechFourierKernel η) t,
            integral_sechFourierKernel hη]
    _ = (1 / 2) * ∫ t : ℝ, g t := integral_const_mul _ _

/-- Integrability of `x ↦ x * sechConvolution η g x` when `g` and `t ↦ t * g t` are in `L¹(ℝ)`. -/
theorem integrable_mul_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g)
    (hg1 : Integrable (fun t : ℝ ↦ t * g t)) :
    Integrable (fun x : ℝ ↦ x * sechConvolution η g x) := by
  have hint := (integrable_prod_mul_sechFourierKernel_sub_mul hη hg hg1).integral_prod_right
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp; rw [sechConvolution_apply, ← integral_const_mul]

/-- First moment of `Real.sechConvolution`:
`∫ x, x * sechConvolution η g x = (1 / 2) * ∫ t, t * g t` for `0 < η`. -/
theorem integral_mul_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g)
    (hg1 : Integrable (fun t : ℝ ↦ t * g t)) :
    ∫ x : ℝ, x * sechConvolution η g x = (1 / 2) * ∫ t : ℝ, t * g t := by
  have hswap : Integrable
      (Function.uncurry fun x t : ℝ ↦ x * (sechFourierKernel η (x - t) * g t))
      (volume.prod volume) :=
    (integrable_prod_mul_sechFourierKernel_sub_mul hη hg hg1).swap
  have heq : (fun x : ℝ ↦ x * sechConvolution η g x) =
      fun x : ℝ ↦ ∫ t : ℝ, x * (sechFourierKernel η (x - t) * g t) := by
    ext x; rw [sechConvolution_apply, ← integral_const_mul]
  rw [heq, MeasureTheory.integral_integral_swap hswap]
  have hinner : ∀ t : ℝ, ∫ x : ℝ, x * (sechFourierKernel η (x - t) * g t) =
      (1 / 2) * (t * g t) := fun t ↦ by
    have hsplit : (fun x : ℝ ↦ x * (sechFourierKernel η (x - t) * g t)) =
        fun x : ℝ ↦ ((x - t) * sechFourierKernel η (x - t)) * g t +
          (t * sechFourierKernel η (x - t)) * g t := by
      ext x; ring
    have hi1 : Integrable (fun x : ℝ ↦ ((x - t) * sechFourierKernel η (x - t)) * g t) :=
      ((integrable_mul_sechFourierKernel hη).comp_sub_right t).mul_const (g t)
    have hi2 : Integrable (fun x : ℝ ↦ (t * sechFourierKernel η (x - t)) * g t) :=
      (((integrable_sechFourierKernel hη).comp_sub_right t).const_mul t).mul_const (g t)
    rw [hsplit, integral_add hi1 hi2, integral_mul_const, integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ u * sechFourierKernel η u) t,
      integral_mul_sechFourierKernel η, zero_mul, zero_add,
      integral_const_mul, MeasureTheory.integral_sub_right_eq_self (sechFourierKernel η) t,
      integral_sechFourierKernel hη]
    ring
  simp_rw [hinner]
  exact integral_const_mul _ _

/-- Integrability of `x ↦ x ^ 2 * sechConvolution η g x` when `g` and `t ↦ t ^ 2 * g t` are in
`L¹(ℝ)`. -/
theorem integrable_sq_mul_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g)
    (hg2 : Integrable (fun t : ℝ ↦ t ^ 2 * g t)) :
    Integrable (fun x : ℝ ↦ x ^ 2 * sechConvolution η g x) := by
  have hint := (integrable_prod_sq_mul_sechFourierKernel_sub_mul hη hg hg2).integral_prod_right
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp; rw [sechConvolution_apply, ← integral_const_mul]

/-- Second moment of `Real.sechConvolution`:
`∫ x, x ^ 2 * sechConvolution η g x = (η ^ 2 / 2) * ∫ t, g t + (1 / 2) * ∫ t, t ^ 2 * g t`. -/
theorem integral_sq_mul_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g)
    (hg2 : Integrable (fun t : ℝ ↦ t ^ 2 * g t)) :
    ∫ x : ℝ, x ^ 2 * sechConvolution η g x =
      (η ^ 2 / 2) * (∫ t : ℝ, g t) + (1 / 2) * (∫ t : ℝ, t ^ 2 * g t) := by
  have hswap : Integrable
      (Function.uncurry fun x t : ℝ ↦ x ^ 2 * (sechFourierKernel η (x - t) * g t))
      (volume.prod volume) :=
    (integrable_prod_sq_mul_sechFourierKernel_sub_mul hη hg hg2).swap
  have heq : (fun x : ℝ ↦ x ^ 2 * sechConvolution η g x) =
      fun x : ℝ ↦ ∫ t : ℝ, x ^ 2 * (sechFourierKernel η (x - t) * g t) := by
    ext x; rw [sechConvolution_apply, ← integral_const_mul]
  rw [heq, MeasureTheory.integral_integral_swap hswap]
  have hinner : ∀ t : ℝ, ∫ x : ℝ, x ^ 2 * (sechFourierKernel η (x - t) * g t) =
      (η ^ 2 / 2) * g t + (1 / 2) * (t ^ 2 * g t) := fun t ↦ by
    have hsplit : (fun x : ℝ ↦ x ^ 2 * (sechFourierKernel η (x - t) * g t)) =
        fun x : ℝ ↦ ((x - t) ^ 2 * sechFourierKernel η (x - t)) * g t +
          (((2 * t) * ((x - t) * sechFourierKernel η (x - t))) * g t +
            (t ^ 2 * sechFourierKernel η (x - t)) * g t) := by
      ext x; ring
    have hi1 : Integrable (fun x : ℝ ↦ ((x - t) ^ 2 * sechFourierKernel η (x - t)) * g t) :=
      ((integrable_sq_mul_sechFourierKernel hη).comp_sub_right t).mul_const (g t)
    have hi2 : Integrable
        (fun x : ℝ ↦ ((2 * t) * ((x - t) * sechFourierKernel η (x - t))) * g t) :=
      (((integrable_mul_sechFourierKernel hη).comp_sub_right t).const_mul (2 * t)).mul_const (g t)
    have hi3 : Integrable (fun x : ℝ ↦ (t ^ 2 * sechFourierKernel η (x - t)) * g t) :=
      (((integrable_sechFourierKernel hη).comp_sub_right t).const_mul (t ^ 2)).mul_const (g t)
    have hi23 : Integrable (fun x : ℝ ↦
        (2 * t) * ((x - t) * sechFourierKernel η (x - t)) * g t +
          (t ^ 2 * sechFourierKernel η (x - t)) * g t) :=
      hi2.add hi3
    rw [hsplit, integral_add hi1 hi23, integral_add hi2 hi3,
      integral_mul_const, integral_mul_const, integral_mul_const,
      integral_const_mul, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ u ^ 2 * sechFourierKernel η u) t,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ u * sechFourierKernel η u) t,
      MeasureTheory.integral_sub_right_eq_self (sechFourierKernel η) t,
      integral_sq_mul_sechFourierKernel hη, integral_mul_sechFourierKernel η,
      integral_sechFourierKernel hη]
    ring
  simp_rw [hinner]
  rw [integral_add (hg.const_mul (η ^ 2 / 2)) (hg2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul]

/-- Cumulative left-tail integral of `Real.sechConvolution`:
`∫ u in Iic x, sechConvolution η g u = ∫ t, (arctan (exp (π * (x - t) / (2 * η))) / π) * g t`. -/
theorem integral_Iic_sechConvolution {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hg : Integrable g)
    (x : ℝ) :
    ∫ u in Set.Iic x, sechConvolution η g u =
      ∫ t : ℝ, (Real.arctan (Real.exp (Real.pi * (x - t) / (2 * η))) / Real.pi) * g t := by
  have hswap : Integrable
      (Function.uncurry fun u t : ℝ ↦ sechFourierKernel η (u - t) * g t)
      ((volume.restrict (Set.Iic x)).prod volume) :=
    ((integrable_prod_sechFourierKernel_sub_mul hη hg).swap).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  simp only [sechConvolution_apply]
  rw [MeasureTheory.integral_integral_swap hswap]
  congr 1; ext t
  rw [MeasureTheory.integral_mul_const]
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Iic]
  have hind : (fun u : ℝ ↦ (Set.Iic x).indicator (fun u ↦ sechFourierKernel η (u - t)) u) =
      fun u : ℝ ↦ (Set.Iic (x - t)).indicator (sechFourierKernel η) (u - t) := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Iic, sub_le_sub_iff_right]
  rw [hind, MeasureTheory.integral_sub_right_eq_self
    (fun v : ℝ ↦ (Set.Iic (x - t)).indicator (sechFourierKernel η) v) t,
    MeasureTheory.integral_indicator measurableSet_Iic,
    integral_Iic_sechFourierKernel hη (x - t)]

/-! ### Non-Vacuity Witnesses at `η = 1` -/

/-- Concrete evaluation at unit scale: `sechPoissonShiftKernel 1 0 0 = 1 / 2`. -/
theorem sechPoissonShiftKernel_one_zero_zero : sechPoissonShiftKernel 1 0 0 = 1 / 2 := by
  rw [sechPoissonShiftKernel_apply]
  simp only [mul_one, sub_zero, mul_zero, zero_div, Real.cosh_zero, Real.sinh_zero,
    Real.sin_pi_div_two]
  norm_num

/-- Positivity witness at unit scale: `0 < sechPoissonShiftKernel 1 0 y` for all `y : ℝ`. -/
theorem sechPoissonShiftKernel_one_zero_pos (y : ℝ) : 0 < sechPoissonShiftKernel 1 0 y :=
  sechPoissonShiftKernel_pos one_pos (by norm_num) y

/-- Concrete zeroth moment witness at `η = 1` for `g = sechFourierKernel 1`:
`∫ x, sechConvolution 1 (sechFourierKernel 1) x = 1 / 4`. -/
theorem integral_sechConvolution_sechFourierKernel_one :
    ∫ x : ℝ, sechConvolution 1 (sechFourierKernel 1) x = 1 / 4 := by
  rw [integral_sechConvolution (η := 1) one_pos (integrable_sechFourierKernel (η := 1) one_pos),
    integral_sechFourierKernel (η := 1) one_pos]
  norm_num

/-- Concrete first moment witness at `η = 1` for `g = sechFourierKernel 1`:
`∫ x, x * sechConvolution 1 (sechFourierKernel 1) x = 0`. -/
theorem integral_mul_sechConvolution_sechFourierKernel_one :
    ∫ x : ℝ, x * sechConvolution 1 (sechFourierKernel 1) x = 0 := by
  rw [integral_mul_sechConvolution (η := 1) one_pos
      (integrable_sechFourierKernel (η := 1) one_pos)
      (integrable_mul_sechFourierKernel (η := 1) one_pos),
    integral_mul_sechFourierKernel 1, mul_zero]

/-- Concrete second moment witness at `η = 1` for `g = sechFourierKernel 1`:
`∫ x, x ^ 2 * sechConvolution 1 (sechFourierKernel 1) x = 1 / 2`. -/
theorem integral_sq_mul_sechConvolution_sechFourierKernel_one :
    ∫ x : ℝ, x ^ 2 * sechConvolution 1 (sechFourierKernel 1) x = 1 / 2 := by
  rw [integral_sq_mul_sechConvolution (η := 1) one_pos
      (integrable_sechFourierKernel (η := 1) one_pos)
      (integrable_sq_mul_sechFourierKernel (η := 1) one_pos),
    integral_sechFourierKernel (η := 1) one_pos,
    integral_sq_mul_sechFourierKernel (η := 1) one_pos]
  norm_num

end Real

namespace Complex

/-- Holomorphy witness at `η = 1` for `g = Real.sechFourierKernel 1`. -/
theorem differentiableOn_sechPoissonIntegral_sechFourierKernel_one :
    DifferentiableOn ℂ (sechPoissonIntegral 1 (fun t : ℝ ↦ (Real.sechFourierKernel 1 t : ℂ)))
      {z : ℂ | |z.im| < 1} :=
  differentiableOn_sechPoissonIntegral one_pos (Real.integrable_sechFourierKernel one_pos).ofReal

/-- Boundary limit witness at `η = 1`, `x = 0` for `g = Real.sechFourierKernel 1`. -/
theorem tendsto_sechPoissonIntegral_sechFourierKernel_one_zero :
    Tendsto (fun δ : ℝ ↦
        sechPoissonIntegral 1 (fun t : ℝ ↦ (Real.sechFourierKernel 1 t : ℂ))
          ((0 : ℂ) + (δ : ℂ) * I) +
          sechPoissonIntegral 1 (fun t : ℝ ↦ (Real.sechFourierKernel 1 t : ℂ))
            ((0 : ℂ) - (δ : ℂ) * I))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((1 / 4 : ℝ) : ℂ)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (Real.sechFourierKernel 1 t : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sechFourierKernel one_ne_zero)).continuousAt
  simpa [Real.sechFourierKernel_one_zero] using
    tendsto_sechPoissonIntegral_add_sub_mul_I_of_integrable one_pos
      (Real.integrable_sechFourierKernel one_pos).ofReal hcont

end Complex
