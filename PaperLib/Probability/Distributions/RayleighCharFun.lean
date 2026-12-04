/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Characteristic Function of the Rayleigh Distribution

This module defines the entire holomorphic extension `ProbabilityTheory.complexNormalCDF` of the
standard normal cumulative distribution function `Φ(x) = ProbabilityTheory.cdf (gaussianReal 0 1) x`
and establishes the exact closed-form characteristic function of the Rayleigh distribution
`ProbabilityTheory.rayleighMeasure σ` for every positive scale `σ > 0`.

To avoid contour integration in the definition while keeping `complexNormalCDF` manifestly entire on
`ℂ`, we parameterize the complex line segment from `0` to `z` by `u ∈ [0, 1]`:
`complexNormalCDF z = 1 / 2 + (z / √(2 * π)) * ∫ u in 0..1, exp (-(z * u) ^ 2 / 2)`.
For real arguments `z = x`, the substitution `s = (x / √2) * u` identifies `complexNormalCDF x`
with `(1 + erf (x / √2)) / 2 = cdf (gaussianReal 0 1) x`. For purely imaginary arguments
`z = I * w` (`w ∈ ℝ`), the integrand becomes `exp ((w * u) ^ 2 / 2)`, relating
`complexNormalCDF (I * w)` to Dawson's integral `exp (-w ^ 2 / 2) * ∫ u in 0..w, exp (u ^ 2 / 2)`.

For the unit Rayleigh law `rayleighMeasure 1`, integration by parts and Fourier-cosine evaluation
express the imaginary part of `charFun (rayleighMeasure 1) w` as
`w * √(π / 2) * exp (-w ^ 2 / 2)`, while integration by parts and linear ODE uniqueness identify
its real part with `1 - w * exp (-w ^ 2 / 2) * ∫ u in 0..w, exp (u ^ 2 / 2)`. Combining both
components yields
`charFun (rayleighMeasure 1) w =`
`  1 + I * w * √(2 * π) * exp (-w ^ 2 / 2) * complexNormalCDF (I * w)`,
and positive scaling `rayleighMeasure_map_const_mul` extends the formula to all `σ > 0`.

## Main declarations

* `ProbabilityTheory.complexNormalCDF`, `ProbabilityTheory.complexNormalCDF_def`,
  `ProbabilityTheory.complexNormalCDF_zero`: holomorphic extension of the standard normal
  cumulative distribution function to `ℂ` and its value at the origin.
* `ProbabilityTheory.complexNormalCDF_ofReal`: agreement of `complexNormalCDF` on `ℝ` with
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`.
* `ProbabilityTheory.charFun_rayleighMeasure`: closed-form characteristic function of
  `ProbabilityTheory.rayleighMeasure σ` for `0 < σ`.
* `ProbabilityTheory.charFun_rayleighMeasure_mul`: closed-form characteristic function of the
  positively scaled unit Rayleigh pushforward `(ProbabilityTheory.rayleighMeasure 1).map (c * ·)`
  for `0 < c`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Holomorphic extension of the standard normal CDF -/

/-- Entire holomorphic extension of the standard normal cumulative distribution function `Φ` to `ℂ`,
defined via the line-segment parametrization `w = z * u` (`u ∈ [0, 1]`):
`complexNormalCDF z = 1 / 2 + (z / √(2 * π)) * ∫ u in 0..1, exp (-(z * u) ^ 2 / 2)`. -/
def complexNormalCDF (z : ℂ) : ℂ :=
  1 / 2 + (z / Complex.ofReal (Real.sqrt (2 * Real.pi))) *
    ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2 / 2)

/-- Unfolding formula for `ProbabilityTheory.complexNormalCDF`. -/
theorem complexNormalCDF_def (z : ℂ) :
    complexNormalCDF z =
      1 / 2 + (z / Complex.ofReal (Real.sqrt (2 * Real.pi))) *
        ∫ u in (0 : ℝ)..1, Complex.exp (-(z * u) ^ 2 / 2) := by rfl

/-- At the origin, `complexNormalCDF 0 = 1 / 2`. -/
@[simp]
theorem complexNormalCDF_zero : complexNormalCDF 0 = 1 / 2 := by
  simp [complexNormalCDF_def]

/-- On the real axis, `ProbabilityTheory.complexNormalCDF` agrees with the standard normal
cumulative distribution function `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`. -/
theorem complexNormalCDF_ofReal (x : ℝ) :
    complexNormalCDF (x : ℂ) = cdf (gaussianReal 0 1) x := by
  rw [complexNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Real.erf_def]
  have hexp :
      (∫ u in (0 : ℝ)..1, Complex.exp (-((x : ℂ) * (u : ℂ)) ^ 2 / 2)) =
        Complex.ofReal (∫ u in (0 : ℝ)..1, Real.exp (-(x * u) ^ 2 / 2)) := by
    have hpt :
        (fun u : ℝ ↦ Complex.exp (-((x : ℂ) * (u : ℂ)) ^ 2 / 2)) =
          fun u : ℝ ↦ Complex.ofReal (Real.exp (-(x * u) ^ 2 / 2)) := by
      ext u
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hpt, intervalIntegral.integral_ofReal]
  have hsubst :
      (x / Real.sqrt 2) * ∫ u in (0 : ℝ)..1, Real.exp (-(x * u) ^ 2 / 2) =
        ∫ s in (0 : ℝ)..(x / Real.sqrt 2), Real.exp (-s ^ 2) := by
    have hpt :
        (fun u : ℝ ↦ Real.exp (-(x * u) ^ 2 / 2)) =
          fun u : ℝ ↦ Real.exp (-((x / Real.sqrt 2) * u) ^ 2) := by
      ext u
      have harg : -(x * u) ^ 2 / 2 = -((x / Real.sqrt 2) * u) ^ 2 := by
        rw [mul_pow (x / Real.sqrt 2) u 2, div_pow x (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two]
        ring
      rw [harg]
    rw [hpt, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
      (f := fun s : ℝ ↦ Real.exp (-s ^ 2)) (x / Real.sqrt 2) (a := 0) (b := 1),
      mul_zero, mul_one]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [hexp, hsqrt]
  have hre :
      1 / 2 + (x / (Real.sqrt 2 * Real.sqrt Real.pi)) *
        ∫ u in (0 : ℝ)..1, Real.exp (-(x * u) ^ 2 / 2) =
      (1 + (2 / Real.sqrt Real.pi) *
        ∫ s in (0 : ℝ)..(x / Real.sqrt 2), Real.exp (-s ^ 2)) / 2 := by
    rw [← hsubst]
    field_simp [hsqrt2_ne, hsqrtpi_ne]
  have hcast := congrArg Complex.ofReal hre
  push_cast at hcast ⊢
  exact hcast

/-! ### 2. Characteristic function of the Rayleigh distribution -/

private theorem integrable_exp_neg_half_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) one_half_pos).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  ring_nf

private theorem integrableOn_Ioi_mul_exp_neg_half_sq :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) (Ioi 0) := by
  refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) one_half_pos).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)).integrableOn
  ring_nf

private theorem tendsto_exp_neg_half_sq_atTop :
    Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hneg : Tendsto (fun x : ℝ ↦ -x ^ 2) atTop atBot :=
    (tendsto_neg_atTop_atBot (G := ℝ)).comp hpow
  exact Real.tendsto_exp_atBot.comp (hneg.atBot_div_const two_pos)

private theorem tendsto_trig_mul_exp_neg_half_sq_atTop {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    Tendsto (fun x : ℝ ↦ g x * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) tendsto_exp_neg_half_sq_atTop
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hg x)

private theorem hasDerivAt_neg_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1
    ring
  have h2 := ((Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x h1).fun_neg
  simpa [Function.comp_def, mul_comm] using h2

private theorem integral_cos_mul_exp_neg_half_sq_Ioi (w : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.cos (w * x) * Real.exp (-x ^ 2 / 2) =
      Real.sqrt (Real.pi / 2) * Real.exp (-w ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x ↦ Real.cos (w * x) * Real.exp (-x ^ 2 / 2)
  have hf_int : Integrable f := by
    refine integrable_exp_neg_half_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hgauss :
      ∫ x, f x = Real.sqrt (2 * Real.pi) * Real.exp (-w ^ 2 / 2) := by
    have hcos := TauCeti.Probability.integral_cos_gaussianReal w
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      at hcos
    have hsmul :
        (∫ x, (gaussianPDF 0 1 x).toReal • Real.cos (w * x)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, f x := by
      have hpt :
          (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • Real.cos (w * x)) =
            fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * f x := by
        ext x
        rw [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
          gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, f]
        ring
      rw [hpt, integral_const_mul]
    rw [hsmul] at hcos
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    calc
      ∫ x, f x = Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, f x) := by
        field_simp [hsqrt_ne]
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-w ^ 2 / 2) := by rw [hcos]
  have hsplit : ∫ x, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf_int.integrableOn hf_int.integrableOn]
    have hIic : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ) f
      rw [neg_zero] at hneg
      rw [← hneg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [f, Real.cos_neg]
    rw [hIic, two_mul]
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_half : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [div_eq_iff two_ne_zero]
    calc
      Real.sqrt (2 * Real.pi) = Real.sqrt (4 * (Real.pi / 2)) := by congr 1; ring
      _ = Real.sqrt 4 * Real.sqrt (Real.pi / 2) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (Real.pi / 2)
      _ = Real.sqrt (Real.pi / 2) * 2 := by rw [← htwo, mul_comm]
  have hmul : 2 * ∫ x in Ioi (0 : ℝ), f x = Real.sqrt (2 * Real.pi) * Real.exp (-w ^ 2 / 2) := by
    rw [← hsplit, hgauss]
  calc
    ∫ x in Ioi (0 : ℝ), f x = (Real.sqrt (2 * Real.pi) / 2) * Real.exp (-w ^ 2 / 2) := by
      linarith
    _ = Real.sqrt (Real.pi / 2) * Real.exp (-w ^ 2 / 2) := by rw [hsqrt_half]

private theorem integral_sin_mul_x_exp_neg_half_sq_Ioi (w : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.sin (w * x) * (x * Real.exp (-x ^ 2 / 2)) =
      w * ∫ x in Ioi (0 : ℝ), Real.cos (w * x) * Real.exp (-x ^ 2 / 2) := by
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.sin (w * t)) (w * Real.cos (w * x)) x :=
    fun x _ ↦ by simpa [mul_comm] using (((hasDerivAt_id x).const_mul w).sin)
  have hv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x :=
    fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x
  have huv' :
      IntegrableOn (fun x : ℝ ↦ Real.sin (w * x) * (x * Real.exp (-x ^ 2 / 2))) (Ioi 0) := by
    refine integrableOn_Ioi_mul_exp_neg_half_sq.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hx (Real.exp_pos _))]
    exact mul_le_of_le_one_left (mul_pos hx (Real.exp_pos _)).le (Real.abs_sin_le_one _)
  have hu'v :
      IntegrableOn
        (fun x : ℝ ↦ (w * Real.cos (w * x)) * (-Real.exp (-x ^ 2 / 2))) (Ioi 0) := by
    refine (integrable_exp_neg_half_sq.integrableOn.const_mul |w|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc
      |w| * |Real.cos (w * x)| * Real.exp (-x ^ 2 / 2)
          ≤ |w| * 1 * Real.exp (-x ^ 2 / 2) := by
            gcongr
            exact Real.abs_cos_le_one _
      _ = |w| * Real.exp (-x ^ 2 / 2) := by ring
  have hzero :
      Tendsto (fun x : ℝ ↦ Real.sin (w * x) * (-Real.exp (-x ^ 2 / 2))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.sin (w * x) * (-Real.exp (-x ^ 2 / 2))) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hinfty :
      Tendsto (fun x : ℝ ↦ Real.sin (w * x) * (-Real.exp (-x ^ 2 / 2))) atTop (𝓝 0) := by
    have hpt :
        (fun x : ℝ ↦ Real.sin (w * x) * (-Real.exp (-x ^ 2 / 2))) =
          fun x : ℝ ↦ (-Real.sin (w * x)) * Real.exp (-x ^ 2 / 2) := by
      ext x; ring
    rw [hpt]
    exact tendsto_trig_mul_exp_neg_half_sq_atTop fun x ↦ by
      rw [abs_neg]; exact Real.abs_sin_le_one _
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinfty
  have hneg :
      ∫ x in Ioi (0 : ℝ), (w * Real.cos (w * x)) * (-Real.exp (-x ^ 2 / 2)) =
        -(w * ∫ x in Ioi (0 : ℝ), Real.cos (w * x) * Real.exp (-x ^ 2 / 2)) := by
    have hpt :
        (fun x : ℝ ↦ (w * Real.cos (w * x)) * (-Real.exp (-x ^ 2 / 2))) =
          fun x : ℝ ↦ (-w) * (Real.cos (w * x) * Real.exp (-x ^ 2 / 2)) := by
      ext x; ring
    rw [hpt, integral_const_mul, neg_mul]
  rw [hibp, hneg]
  ring

private theorem integral_cos_mul_x_exp_neg_half_sq_Ioi (w : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.cos (w * x) * (x * Real.exp (-x ^ 2 / 2)) =
      1 - w * ∫ x in Ioi (0 : ℝ), Real.sin (w * x) * Real.exp (-x ^ 2 / 2) := by
  have hu :
      ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.cos (w * t)) (-(w * Real.sin (w * x))) x :=
    fun x _ ↦ by simpa [mul_comm] using (((hasDerivAt_id x).const_mul w).cos)
  have hv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x :=
    fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x
  have huv' :
      IntegrableOn (fun x : ℝ ↦ Real.cos (w * x) * (x * Real.exp (-x ^ 2 / 2))) (Ioi 0) := by
    refine integrableOn_Ioi_mul_exp_neg_half_sq.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hx (Real.exp_pos _))]
    exact mul_le_of_le_one_left (mul_pos hx (Real.exp_pos _)).le (Real.abs_cos_le_one _)
  have hu'v :
      IntegrableOn
        (fun x : ℝ ↦ (-(w * Real.sin (w * x))) * (-Real.exp (-x ^ 2 / 2))) (Ioi 0) := by
    refine (integrable_exp_neg_half_sq.integrableOn.const_mul |w|).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc
      |w| * |Real.sin (w * x)| * Real.exp (-x ^ 2 / 2)
          ≤ |w| * 1 * Real.exp (-x ^ 2 / 2) := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = |w| * Real.exp (-x ^ 2 / 2) := by ring
  have hzero :
      Tendsto (fun x : ℝ ↦ Real.cos (w * x) * (-Real.exp (-x ^ 2 / 2))) (𝓝[>] 0) (𝓝 (-1)) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.cos (w * x) * (-Real.exp (-x ^ 2 / 2))) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hinfty :
      Tendsto (fun x : ℝ ↦ Real.cos (w * x) * (-Real.exp (-x ^ 2 / 2))) atTop (𝓝 0) := by
    have hpt :
        (fun x : ℝ ↦ Real.cos (w * x) * (-Real.exp (-x ^ 2 / 2))) =
          fun x : ℝ ↦ (-Real.cos (w * x)) * Real.exp (-x ^ 2 / 2) := by
      ext x; ring
    rw [hpt]
    exact tendsto_trig_mul_exp_neg_half_sq_atTop fun x ↦ by
      rw [abs_neg]; exact Real.abs_cos_le_one _
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinfty
  have hpos :
      ∫ x in Ioi (0 : ℝ), (-(w * Real.sin (w * x))) * (-Real.exp (-x ^ 2 / 2)) =
        w * ∫ x in Ioi (0 : ℝ), Real.sin (w * x) * Real.exp (-x ^ 2 / 2) := by
    have hpt :
        (fun x : ℝ ↦ (-(w * Real.sin (w * x))) * (-Real.exp (-x ^ 2 / 2))) =
          fun x : ℝ ↦ w * (Real.sin (w * x) * Real.exp (-x ^ 2 / 2)) := by
      ext x; ring
    rw [hpt, integral_const_mul]
  rw [hibp, hpos]
  ring

private theorem hasDerivAt_integral_sin_mul_exp_neg_half_sq_Ioi (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.sin (t * x) * Real.exp (-x ^ 2 / 2))
      (∫ x in Ioi (0 : ℝ), Real.cos (w * x) * (x * Real.exp (-x ^ 2 / 2))) w := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun t x ↦ Real.sin (t * x) * Real.exp (-x ^ 2 / 2))
    (F' := fun t x ↦ Real.cos (t * x) * (x * Real.exp (-x ^ 2 / 2)))
    (x₀ := w) (bound := fun x ↦ x * Real.exp (-x ^ 2 / 2)) (s := Set.univ) Filter.univ_mem
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  · refine integrable_exp_neg_half_sq.integrableOn.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hx (Real.exp_pos _))]
    exact mul_le_of_le_one_left (mul_pos hx (Real.exp_pos _)).le (Real.abs_cos_le_one _)
  · exact integrableOn_Ioi_mul_exp_neg_half_sq
  · refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * x)) (Real.cos (t * x) * x) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).mul_const x).sin
    convert h1.mul_const (Real.exp (-x ^ 2 / 2)) using 1
    ring

private theorem hasDerivAt_dawson_aux (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2 / 2))
      (1 - w * (Real.exp (-w ^ 2 / 2) * ∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2))) w := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-w * Real.exp (-w ^ 2 / 2)) w := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-w) w := by
      convert (((hasDerivAt_pow 2 w).neg).div_const 2) using 1
      ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-w ^ 2 / 2)).comp w h1
  have hcont : Continuous fun u : ℝ ↦ Real.exp (u ^ 2 / 2) := by fun_prop
  have hint :
      HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2 / 2)) (Real.exp (w ^ 2 / 2)) w :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 w)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hcancel : Real.exp (-w ^ 2 / 2) * Real.exp (w ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  convert hexp.mul hint using 1
  rw [← hcancel]
  ring

private theorem integral_sin_mul_exp_neg_half_sq_Ioi (w : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.sin (w * x) * Real.exp (-x ^ 2 / 2) =
      Real.exp (-w ^ 2 / 2) * ∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2) := by
  let s : ℝ → ℝ := fun t ↦ ∫ x in Ioi (0 : ℝ), Real.sin (t * x) * Real.exp (-x ^ 2 / 2)
  let d : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2 / 2)
  let q : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2) * (s t - d t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q 0 t := by
    intro t
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (t ^ 2 / 2)).comp t h1
    have hs : HasDerivAt s (1 - t * s t) t := by
      have h := hasDerivAt_integral_sin_mul_exp_neg_half_sq_Ioi t
      rw [integral_cos_mul_x_exp_neg_half_sq_Ioi t] at h
      exact h
    have hd : HasDerivAt d (1 - t * d t) t := hasDerivAt_dawson_aux t
    convert he.mul (hs.sub hd) using 1
    dsimp only [Pi.sub_apply]
    ring
  have hq_const : q w = q 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hq_deriv t).differentiableAt)
      (fun t ↦ (hq_deriv t).deriv) w 0
  have hq0 : q 0 = 0 := by simp [q, s, d]
  rw [hq0] at hq_const
  have hsub : s w - d w = 0 :=
    (mul_eq_zero.mp hq_const).resolve_left (Real.exp_ne_zero _)
  exact sub_eq_zero.mp hsub

private theorem charFun_rayleighMeasure_one (w : ℝ) :
    charFun (rayleighMeasure 1) w =
      1 + Complex.I * w * Complex.ofReal (Real.sqrt (2 * Real.pi)) *
        Complex.exp (-((w : ℂ) ^ 2 / 2)) * complexNormalCDF (Complex.I * w) := by
  let g : ℝ → ℂ := fun x ↦ ((x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (w * x * Complex.I)
  have hg_int_Ioi : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_mul_exp_neg_half_sq.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
    have hnorm_exp : ‖Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (w * x)
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul]
    rw [abs_of_pos hx, abs_of_pos (Real.exp_pos _), hnorm_exp, mul_one]
  have hchar : charFun (rayleighMeasure 1) w = ∫ x in Ioi (0 : ℝ), g x := by
    rw [charFun_apply_real, integral_rayleighMeasure_eq 1]
    have hfull_int :
        Integrable (fun x : ℝ ↦ rayleighPDFReal 1 x • Complex.exp (w * x * Complex.I)) := by
      refine (integrable_rayleighPDFReal 1).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnorm_exp : ‖Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
        simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (w * x)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rayleighPDFReal_nonneg 1 x),
        hnorm_exp, mul_one]
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      hfull_int.integrableOn hfull_int.integrableOn]
    have hIic :
        ∫ x in Iic (0 : ℝ), rayleighPDFReal 1 x • Complex.exp (w * x * Complex.I) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) ↦ ?_
      rw [rayleighPDFReal_of_nonpos hx, zero_smul]
    rw [hIic, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [rayleighPDFReal_of_pos zero_lt_one hx, Complex.real_smul]
    simp only [g, one_pow, div_one, mul_one]
  have hre_int :
      (∫ x in Ioi (0 : ℝ), g x).re =
        1 - w * (Real.exp (-w ^ 2 / 2) * ∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2)) := by
    change Complex.reCLM (∫ x in Ioi (0 : ℝ), g x) = _
    rw [← Complex.reCLM.integral_comp_comm hg_int_Ioi]
    have hpt :
        (fun x : ℝ ↦ Complex.reCLM (g x)) =
          fun x : ℝ ↦ Real.cos (w * x) * (x * Real.exp (-x ^ 2 / 2)) := by
      ext x
      change (g x).re = _
      simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcexp : (Complex.exp ((w * x : ℝ) * Complex.I)).re = Real.cos (w * x) :=
        Complex.exp_ofReal_mul_I_re (w * x)
      push_cast at hcexp
      rw [hcexp, mul_comm]
    rw [hpt, integral_cos_mul_x_exp_neg_half_sq_Ioi, integral_sin_mul_exp_neg_half_sq_Ioi]
  have him_int :
      (∫ x in Ioi (0 : ℝ), g x).im =
        w * (Real.sqrt (Real.pi / 2) * Real.exp (-w ^ 2 / 2)) := by
    change Complex.imCLM (∫ x in Ioi (0 : ℝ), g x) = _
    rw [← Complex.imCLM.integral_comp_comm hg_int_Ioi]
    have hpt :
        (fun x : ℝ ↦ Complex.imCLM (g x)) =
          fun x : ℝ ↦ Real.sin (w * x) * (x * Real.exp (-x ^ 2 / 2)) := by
      ext x
      change (g x).im = _
      simp only [g, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      have hcexp : (Complex.exp ((w * x : ℝ) * Complex.I)).im = Real.sin (w * x) :=
        Complex.exp_ofReal_mul_I_im (w * x)
      push_cast at hcexp
      rw [hcexp, mul_comm, add_zero]
    rw [hpt, integral_sin_mul_x_exp_neg_half_sq_Ioi, integral_cos_mul_exp_neg_half_sq_Ioi]
  have hcdf :
      complexNormalCDF (Complex.I * w) =
        Complex.ofReal (1 / 2) + Complex.I * Complex.ofReal
          ((∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
    rw [complexNormalCDF_def]
    have hexp :
        (∫ u in (0 : ℝ)..1, Complex.exp (-(Complex.I * (w : ℂ) * (u : ℂ)) ^ 2 / 2)) =
          Complex.ofReal (∫ u in (0 : ℝ)..1, Real.exp ((w * u) ^ 2 / 2)) := by
      have hpt :
          (fun u : ℝ ↦ Complex.exp (-(Complex.I * (w : ℂ) * (u : ℂ)) ^ 2 / 2)) =
            fun u : ℝ ↦ Complex.ofReal (Real.exp ((w * u) ^ 2 / 2)) := by
        ext u
        rw [Complex.ofReal_exp]
        congr 1
        have hI2 : (Complex.I * (w : ℂ) * (u : ℂ)) ^ 2 = -(((w * u) ^ 2 : ℝ) : ℂ) := by
          calc
            (Complex.I * (w : ℂ) * (u : ℂ)) ^ 2 = Complex.I ^ 2 * ((w : ℂ) * (u : ℂ)) ^ 2 := by
              ring
            _ = (-1) * ((w : ℂ) * (u : ℂ)) ^ 2 := by rw [Complex.I_sq]
            _ = -(((w * u) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hI2, neg_neg]
        push_cast
        ring
      rw [hpt, intervalIntegral.integral_ofReal]
    have hsubst :
        w * ∫ u in (0 : ℝ)..1, Real.exp ((w * u) ^ 2 / 2) =
          ∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2) := by
      rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
        (f := fun u : ℝ ↦ Real.exp (u ^ 2 / 2)) w (a := 0) (b := 1), mul_zero, mul_one]
    rw [hexp]
    have hmul_eq :
        Complex.I * (w : ℂ) / Complex.ofReal (Real.sqrt (2 * Real.pi)) *
          Complex.ofReal (∫ u in (0 : ℝ)..1, Real.exp ((w * u) ^ 2 / 2)) =
        Complex.I * Complex.ofReal
          ((∫ u in (0 : ℝ)..w, Real.exp (u ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
      rw [← hsubst]
      push_cast
      ring
    have hhalf : (1 : ℂ) / 2 = Complex.ofReal (1 / 2) := by push_cast; rfl
    rw [hmul_eq, hhalf]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_half : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [div_eq_iff two_ne_zero]
    calc
      Real.sqrt (2 * Real.pi) = Real.sqrt (4 * (Real.pi / 2)) := by congr 1; ring
      _ = Real.sqrt 4 * Real.sqrt (Real.pi / 2) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (Real.pi / 2)
      _ = Real.sqrt (Real.pi / 2) * 2 := by rw [← htwo, mul_comm]
  have hexp_c : Complex.exp (-((w : ℂ) ^ 2 / 2)) = Complex.ofReal (Real.exp (-w ^ 2 / 2)) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hchar, ← Complex.re_add_im (∫ x in Ioi (0 : ℝ), g x), hre_int, him_int, hcdf, hexp_c,
    ← hsqrt_half]
  push_cast
  calc
    (1 - ↑w * (Complex.exp (-↑w ^ 2 / 2) * ↑(∫ u in (0 : ℝ)..w, rexp (u ^ 2 / 2)))) +
        ↑w * (↑√(2 * π) / 2 * Complex.exp (-↑w ^ 2 / 2)) * Complex.I
        = 1 - (↑w * Complex.exp (-↑w ^ 2 / 2) * ↑(∫ u in (0 : ℝ)..w, rexp (u ^ 2 / 2))) *
            (↑√(2 * π) / ↑√(2 * π)) +
          Complex.I * (↑w * ((↑√(2 * π) / 2) * Complex.exp (-↑w ^ 2 / 2))) := by
          rw [div_self (Complex.ofReal_ne_zero.mpr hsqrt_ne)]
          ring
    _ = 1 + Complex.I * ↑w * ↑√(2 * π) * Complex.exp (-↑w ^ 2 / 2) *
          (1 / 2 + Complex.I * (↑(∫ u in (0 : ℝ)..w, rexp (u ^ 2 / 2)) / ↑√(2 * π))) := by
          linear_combination
            -(↑w * ↑√(2 * π) * Complex.exp (-↑w ^ 2 / 2) *
              (↑(∫ u in (0 : ℝ)..w, rexp (u ^ 2 / 2)) / ↑√(2 * π))) * Complex.I_sq

/-- The characteristic function of the Rayleigh distribution `rayleighMeasure σ` at positive scale
`0 < σ` and frequency `t : ℝ` is
`1 + I * t * σ * √(2 * π) * exp (-(σ ^ 2 * t ^ 2 / 2)) * complexNormalCDF (I * t * σ)`. -/
theorem charFun_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    charFun (rayleighMeasure σ) t =
      1 + Complex.I * t * σ * Complex.ofReal (Real.sqrt (2 * Real.pi)) *
        Complex.exp (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) *
        complexNormalCDF (Complex.I * t * σ) := by
  have hmap : (rayleighMeasure 1).map (fun x : ℝ ↦ σ * x) = rayleighMeasure σ := by
    rw [rayleighMeasure_map_const_mul hσ 1, mul_one]
  have haff : (fun x : ℝ ↦ σ * x) = fun x : ℝ ↦ 0 + σ * x := by
    ext x; ring
  rw [← hmap, haff, TauCeti.Probability.charFun_map_affine, charFun_rayleighMeasure_one]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hi : Complex.I * ((σ * t : ℝ) : ℂ) = Complex.I * (t : ℂ) * (σ : ℂ) := by
    push_cast
    ring
  have hsq : (((σ * t : ℝ) : ℂ) ^ 2 / 2) = ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by
    push_cast
    ring
  rw [hi, hsq]

/-- The characteristic function of the positively scaled unit Rayleigh pushforward
`(rayleighMeasure 1).map (fun x ↦ c * x)` (`0 < c`) at frequency `t : ℝ`. -/
theorem charFun_rayleighMeasure_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ((rayleighMeasure 1).map (fun x ↦ c * x)) t =
      1 + Complex.I * t * c * Complex.ofReal (Real.sqrt (2 * Real.pi)) *
        Complex.exp (-((c : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) *
        complexNormalCDF (Complex.I * t * c) := by
  rw [rayleighMeasure_map_const_mul hc 1, mul_one]
  exact charFun_rayleighMeasure hc t

end ProbabilityTheory
