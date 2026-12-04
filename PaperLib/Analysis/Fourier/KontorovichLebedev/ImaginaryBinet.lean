module

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Imaginary-Axis Binet Integral and Lebedev's Stirling Remainder Bound

This module develops the calculus and total variation of the real Binet kernel
`Real.binetKernel` on `(0, ∞)`, introduces the improper oscillatory Binet integral
`PaperLib.Complex.binetMuImag` and the multiplicative imaginary-axis Stirling remainder
`PaperLib.Complex.stirlingRemImag`, establishes Lebedev's explicit remainder bounds for `τ ≠ 0`
and `0 < τ`, and proves the canonical imaginary-axis Stirling representation for `Γ(i * τ)` and
`Γ(i * τ) * (x / 2) ^ (-i * τ)` (`0 < x`, `0 < τ`) by analytic continuation from `(0, ∞)` across
the right half-plane to the positive imaginary axis.

## Main declarations

* `PaperLib.Real.deriv_binetKernel_neg`, `PaperLib.Real.strictAntiOn_binetKernel`: strict
  negativity of `deriv Real.binetKernel` and strict antitone monotonicity of `Real.binetKernel`
  on `(0, ∞)`.
* `PaperLib.Real.tendsto_binetKernel_nhdsGT_zero`, `PaperLib.Real.tendsto_binetKernel_atTop`:
  endpoint limits `1 / 12` at `0+` and `0` at `+∞` for `Real.binetKernel`.
* `PaperLib.Real.integrableOn_deriv_binetKernel`, `PaperLib.Real.integral_neg_deriv_binetKernel`:
  integrability of `deriv Real.binetKernel` on `(0, ∞)` and total-variation identity
  `∫_{t > 0} -deriv Real.binetKernel t = 1 / 12`.
* `PaperLib.Complex.binetMuImag`, `PaperLib.Complex.binetMuImag_def`,
  `PaperLib.Complex.stirlingRemImag`, `PaperLib.Complex.stirlingRemImag_def`,
  `PaperLib.Complex.one_add_stirlingRemImag`: improper imaginary-axis Binet integral and
  multiplicative Stirling remainder.
* `PaperLib.Complex.tendsto_intervalIntegral_binetKernel`,
  `PaperLib.Complex.binetMuImag_eq_integral_deriv`,
  `PaperLib.Complex.tendsto_intervalIntegral_binetKernel_binetMuImag`: integration-by-parts
  convergence of the oscillatory Binet integral on `(0, T)` to `binetMuImag τ` as `T → +∞` and
  its absolutely convergent representation against `deriv Real.binetKernel` for `τ ≠ 0`.
* `PaperLib.Complex.norm_binetMuImag_le_of_ne_zero`, `PaperLib.Complex.norm_binetMuImag_le`,
  `PaperLib.Complex.norm_stirlingRemImag_le_exp_sub_one_of_ne_zero`,
  `PaperLib.Complex.norm_stirlingRemImag_le_exp_sub_one`,
  `PaperLib.Complex.norm_stirlingRemImag_le_div`: explicit upper bounds
  `‖binetMuImag τ‖ ≤ 1 / (6 * |τ|)`, `‖stirlingRemImag τ‖ ≤ exp (1 / (6 * |τ|)) - 1` (`τ ≠ 0`),
  their positive-`τ` specializations, and `‖stirlingRemImag τ‖ ≤ exp (1 / (6 * τ₀)) / (6 * τ)`
  (`0 < τ₀ ≤ τ`).
* `PaperLib.Complex.Gamma_I_mul_eq`, `PaperLib.Complex.Gamma_I_mul_cpow_neg_eq`: canonical
  imaginary-axis Stirling formula for `Γ(i * τ)` (`0 < τ`) and its Kontorovich-Lebedev form for
  `Γ(i * τ) * (x / 2) ^ (-i * τ)` (`0 < x`, `0 < τ`).
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Smoothness, strict monotonicity, and total variation of `Real.binetKernel` -/

private noncomputable def binetTerm (n : ℕ) (y : ℝ) : ℝ :=
  2 / (y ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)

private noncomputable def binetTermDeriv (n : ℕ) (y : ℝ) : ℝ :=
  -4 * y / (y ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2

private noncomputable def binetSeries (y : ℝ) : ℝ :=
  ∑' n : ℕ, binetTerm n y

private noncomputable def binetSeriesDeriv (y : ℝ) : ℝ :=
  ∑' n : ℕ, binetTermDeriv n y

private theorem binetSeries_eq_binetKernel {t : ℝ} (ht : 0 < t) :
    binetSeries t = binetKernel t :=
  (hasSum_binetKernel ht).tsum_eq

private theorem hasDerivAt_binetTerm (n : ℕ) (y : ℝ) :
    HasDerivAt (binetTerm n) (binetTermDeriv n y) y := by
  let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have hden_pos : 0 < y ^ 2 + a ^ 2 := by positivity
  have hden : HasDerivAt (fun z : ℝ ↦ z ^ 2 + a ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).add_const (a ^ 2)
  have hinv := (hden.inv hden_pos.ne').const_mul (2 : ℝ)
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp [binetTerm, a, div_eq_mul_inv]
  · dsimp only [binetTermDeriv, a]
    field_simp [hden_pos.ne']
    ring

private theorem norm_binetTermDeriv_le (n : ℕ) (y : ℝ) :
    ‖binetTermDeriv n y‖ ≤ 2 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 3 := by
  let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hden : 0 < y ^ 2 + a ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  dsimp only [binetTermDeriv]
  change |-4 * y / (y ^ 2 + a ^ 2) ^ 2| ≤ 2 / a ^ 3
  rw [abs_div, abs_mul, show |(-4 : ℝ)| = 4 by norm_num, abs_of_pos (sq_pos_of_pos hden),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2 * |y| * a ≤ y ^ 2 + a ^ 2 := by
    have hsq : 0 ≤ (|y| - a) ^ 2 := sq_nonneg _
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2 : a ^ 2 ≤ y ^ 2 + a ^ 2 := by nlinarith [sq_nonneg y]
  have hmul : (2 * |y| * a) * a ^ 2 ≤ (y ^ 2 + a ^ 2) * (y ^ 2 + a ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

private theorem summable_binetTermDeriv_bound :
    Summable (fun n : ℕ ↦ 2 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hasSum_binetKernel zero_lt_one).summable
  let a : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have ha2 : 2 ≤ a := by nlinarith [Real.two_le_pi]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (show (1 : ℝ) ^ 2 + a ^ 2 ≤ a ^ 3 by nlinarith)

private theorem hasDerivAt_binetSeries (y : ℝ) :
    HasDerivAt binetSeries (binetSeriesDeriv y) y :=
  hasDerivAt_tsum summable_binetTermDeriv_bound hasDerivAt_binetTerm norm_binetTermDeriv_le
    (y₀ := 1) (hasSum_binetKernel zero_lt_one).summable y

private theorem continuous_binetSeriesDeriv : Continuous binetSeriesDeriv :=
  continuous_tsum
    (fun n ↦ by
      change Continuous fun y : ℝ ↦ -4 * y / (y ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2
      exact Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity)
    summable_binetTermDeriv_bound norm_binetTermDeriv_le

private theorem hasDerivAt_binetKernel_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt binetKernel (binetSeriesDeriv t) t := by
  refine (hasDerivAt_binetSeries t).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with z hz using (binetSeries_eq_binetKernel hz).symm

private theorem deriv_binetKernel_eq_binetSeriesDeriv {t : ℝ} (ht : 0 < t) :
    deriv binetKernel t = binetSeriesDeriv t :=
  (hasDerivAt_binetKernel_of_pos ht).deriv

private theorem continuousOn_deriv_binetKernel :
    ContinuousOn (fun t : ℝ ↦ deriv binetKernel t) (Ioi 0) :=
  continuous_binetSeriesDeriv.continuousOn.congr fun _ ht ↦
    deriv_binetKernel_eq_binetSeriesDeriv ht

/-- The Binet kernel has strictly negative derivative at every `t > 0`. -/
theorem deriv_binetKernel_neg {t : ℝ} (ht : 0 < t) : deriv Real.binetKernel t < 0 := by
  rw [deriv_binetKernel_eq_binetSeriesDeriv ht]
  have hsum : Summable (fun n : ℕ ↦ binetTermDeriv n t) :=
    .of_norm_bounded summable_binetTermDeriv_bound fun n ↦ norm_binetTermDeriv_le n t
  have hneg_sum : Summable (fun n : ℕ ↦ -binetTermDeriv n t) := hsum.neg
  have hterm_pos (n : ℕ) : 0 < -binetTermDeriv n t := by
    have heq : -binetTermDeriv n t =
        4 * t / (t ^ 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2 := by
      dsimp only [binetTermDeriv]
      ring
    rw [heq]
    positivity
  have h0 : -binetTermDeriv 0 t ≤ ∑' n : ℕ, -binetTermDeriv n t :=
    hneg_sum.le_tsum 0 fun n _ ↦ (hterm_pos n).le
  rw [tsum_neg] at h0
  have hpos : 0 < -binetSeriesDeriv t := lt_of_lt_of_le (hterm_pos 0) h0
  linarith

/-- Strict antitone monotonicity of `Real.binetKernel` on `(0, ∞)`. -/
theorem strictAntiOn_binetKernel : StrictAntiOn Real.binetKernel (Set.Ioi 0) := by
  have hcont : ContinuousOn binetKernel (Ioi 0) := fun t ht ↦
    (hasDerivAt_binetKernel_of_pos ht).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  exact deriv_binetKernel_neg ht

/-- Right-hand limit `lim_{t → 0+} Real.binetKernel t = 1 / 12`. -/
theorem tendsto_binetKernel_nhdsGT_zero :
    Tendsto Real.binetKernel (𝓝[>] 0) (𝓝 (1 / 12)) := by
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num
  have hlo_lim : Tendsto (fun t : ℝ ↦ (1 / 12 : ℝ) - t ^ 2 / 720) (𝓝[>] 0) (𝓝 (1 / 12)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 / 12 : ℝ) - t ^ 2 / 720) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hrem := neg_one_pow_mul_binetKernelRem_le 1 ht
    have h1 := binetKernelRem_succ 0 t
    rw [binetKernelRem_zero] at h1
    rw [h1] at hrem
    simp only [pow_one, mul_zero, pow_zero, mul_one, zero_add, bernoulli_two,
      Nat.factorial_two, hb4, show (4 : ℕ).factorial = 24 by decide] at hrem
    norm_num at hrem
    linarith
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using binetKernel_le ht

private theorem binetSeries_zero : binetSeries 0 = 1 / 12 := by
  have hcont : Tendsto binetSeries (𝓝[>] 0) (𝓝 (binetSeries 0)) :=
    (hasDerivAt_binetSeries 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : binetSeries =ᶠ[𝓝[>] 0] binetKernel := by
    filter_upwards [self_mem_nhdsWithin] with t ht using binetSeries_eq_binetKernel ht
  exact tendsto_nhds_unique hcont (tendsto_binetKernel_nhdsGT_zero.congr' heq.symm)

/-- Decay limit `lim_{t → +∞} Real.binetKernel t = 0`. -/
theorem tendsto_binetKernel_atTop : Tendsto Real.binetKernel atTop (𝓝 0) := by
  have hhi : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (binetKernel_pos ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [binetKernel_def]
    have hle_exp : t ≤ exp t - 1 := by linarith [add_one_le_exp t]
    have hinv_le : 1 / (exp t - 1) ≤ 1 / t := one_div_le_one_div_of_le ht hle_exp
    have hnum : 1 / 2 - 1 / t + 1 / (exp t - 1) ≤ 1 / 2 := by linarith
    calc
      (1 / 2 - 1 / t + 1 / (exp t - 1)) / t ≤ (1 / 2) / t :=
        div_le_div_of_nonneg_right hnum ht.le
      _ = (1 / 2 : ℝ) * t⁻¹ := div_eq_mul_inv _ _

private theorem tendsto_binetSeries_atTop : Tendsto binetSeries atTop (𝓝 0) := by
  refine tendsto_binetKernel_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (binetSeries_eq_binetKernel ht).symm

/-- Integrability of `deriv Real.binetKernel` on `(0, ∞)`. -/
theorem integrableOn_deriv_binetKernel :
    IntegrableOn (fun t : ℝ ↦ deriv Real.binetKernel t) (Set.Ioi 0) := by
  have hint : IntegrableOn binetSeriesDeriv (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ ↦ hasDerivAt_binetSeries x)
      (fun x hx ↦ by
        rw [← deriv_binetKernel_eq_binetSeriesDeriv hx]
        exact (deriv_binetKernel_neg hx).le)
      tendsto_binetSeries_atTop
  exact hint.congr_fun (fun t ht ↦ (deriv_binetKernel_eq_binetSeriesDeriv ht).symm)
    measurableSet_Ioi

/-- Total-variation identity `∫_{t > 0} -deriv Real.binetKernel t dt = 1 / 12`. -/
theorem integral_neg_deriv_binetKernel :
    ∫ t in Set.Ioi (0 : ℝ), -deriv Real.binetKernel t = 1 / 12 := by
  have hint_ser : ∫ t in Ioi (0 : ℝ), binetSeriesDeriv t = 0 - binetSeries 0 :=
    integral_Ioi_of_hasDerivAt_of_nonpos' (fun x _ ↦ hasDerivAt_binetSeries x)
      (fun x hx ↦ by
        rw [← deriv_binetKernel_eq_binetSeriesDeriv hx]
        exact (deriv_binetKernel_neg hx).le)
      tendsto_binetSeries_atTop
  rw [binetSeries_zero, zero_sub] at hint_ser
  have hcongr : ∫ t in Ioi (0 : ℝ), deriv binetKernel t = ∫ t in Ioi (0 : ℝ), binetSeriesDeriv t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ deriv_binetKernel_eq_binetSeriesDeriv ht
  rw [MeasureTheory.integral_neg, hcongr, hint_ser, neg_neg]

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### 2. Improper imaginary-axis Binet integral and integration by parts -/

/-- The improper imaginary-axis Binet integral
`lim_{T → ∞} ∫ t in 0..T, exp (-I * τ * t) * binetKernel t`. -/
noncomputable def binetMuImag (τ : ℝ) : ℂ :=
  limUnder Filter.atTop (fun T : ℝ ↦
    ∫ t in (0 : ℝ)..T, Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ))

/-- Definitional unfolding of `PaperLib.Complex.binetMuImag`. -/
theorem binetMuImag_def (τ : ℝ) :
    binetMuImag τ =
      limUnder Filter.atTop (fun T : ℝ ↦
        ∫ t in (0 : ℝ)..T,
          Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ)) := by
  rfl

/-- The multiplicative imaginary-axis Stirling remainder `exp (binetMuImag τ) - 1`. -/
noncomputable def stirlingRemImag (τ : ℝ) : ℂ :=
  Complex.exp (binetMuImag τ) - 1

/-- Definitional unfolding of `PaperLib.Complex.stirlingRemImag`. -/
theorem stirlingRemImag_def (τ : ℝ) :
    stirlingRemImag τ = Complex.exp (binetMuImag τ) - 1 := by
  rfl

@[simp, grind =]
theorem one_add_stirlingRemImag (τ : ℝ) :
    1 + stirlingRemImag τ = Complex.exp (binetMuImag τ) := by
  rw [stirlingRemImag_def]
  ring

private noncomputable def binetDerivIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  (1 - Complex.exp (-z * (t : ℂ))) * ((deriv Real.binetKernel t : ℝ) : ℂ)

private noncomputable def binetDerivIntegral (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), binetDerivIntegrand z t

private noncomputable def binetAnalytic (z : ℂ) : ℂ :=
  -z⁻¹ * binetDerivIntegral z

private theorem norm_one_sub_exp_neg_mul_le_two {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-z * (t : ℂ))‖ ≤ 2 := by
  have hre : (-z * (t : ℂ)).re ≤ 0 := by
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith
  calc
    ‖1 - Complex.exp (-z * (t : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z * (t : ℂ))‖ :=
      norm_sub_le _ _
    _ = 1 + Real.exp ((-z * (t : ℂ)).re) := by rw [norm_one, Complex.norm_exp]
    _ ≤ 1 + Real.exp 0 := by gcongr
    _ = 2 := by norm_num

private theorem aestronglyMeasurable_binetDerivIntegrand (z : ℂ) :
    AEStronglyMeasurable (binetDerivIntegrand z) (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ 1 - Complex.exp (-z * (t : ℂ))) (Ioi 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - Complex.exp (-z * (t : ℂ))).continuousOn
  have h2 : ContinuousOn (fun t : ℝ ↦ ((deriv Real.binetKernel t : ℝ) : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn Real.continuousOn_deriv_binetKernel
  exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi

private theorem norm_binetDerivIntegrand_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ‖binetDerivIntegrand z t‖ ≤ 2 * (-deriv Real.binetKernel t) := by
  dsimp only [binetDerivIntegrand]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (Real.deriv_binetKernel_neg ht)]
  exact mul_le_mul_of_nonneg_right (norm_one_sub_exp_neg_mul_le_two hz ht.le)
    (neg_nonneg.mpr (Real.deriv_binetKernel_neg ht).le)

private theorem integrableOn_binetDerivIntegrand {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (binetDerivIntegrand z) (Ioi (0 : ℝ)) := by
  refine (Real.integrableOn_deriv_binetKernel.neg.const_mul 2).mono'
    (aestronglyMeasurable_binetDerivIntegrand z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    using norm_binetDerivIntegrand_le hz ht

private theorem tendsto_intervalIntegral_exp_neg_mul_binetKernel {z : ℂ} (hz_re : 0 ≤ z.re)
    (hz_ne : z ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (Real.binetKernel t : ℂ))
      Filter.atTop (𝓝 (binetAnalytic z)) := by
  let u : ℝ → ℂ := fun t ↦ (Real.binetSeries t : ℂ)
  let u' : ℝ → ℂ := fun t ↦ (Real.binetSeriesDeriv t : ℂ)
  let v : ℝ → ℂ := fun t ↦ (1 - Complex.exp (-z * (t : ℂ))) / z
  let v' : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ))
  have hibp_ev :
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (Real.binetKernel t : ℂ))
        =ᶠ[Filter.atTop]
      fun T : ℝ ↦ u T * v T - z⁻¹ * ∫ t in (0 : ℝ)..T, binetDerivIntegrand z t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hcongr1 :
        (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (Real.binetKernel t : ℂ)) =
          ∫ t in (0 : ℝ)..T, u t * v' t := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hT.le] at ht
      simp only [u, v', Real.binetSeries_eq_binetKernel ht.1, mul_comm]
    have hu_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt u (u' t) t := fun t _ ↦
      (Real.hasDerivAt_binetSeries t).ofReal_comp
    have hv_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt v (v' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-z)
      have hexp := ((hasDerivAt_const t (1 : ℂ)).sub hlin.cexp).div_const z
      refine hexp.congr_deriv ?_
      dsimp only [v']
      field_simp [hz_ne]
      ring
    have hu'_int : IntervalIntegrable u' volume 0 T :=
      (continuous_ofReal.comp Real.continuous_binetSeriesDeriv).intervalIntegrable 0 T
    have hv'_int : IntervalIntegrable v' volume 0 T :=
      (by fun_prop : Continuous v').intervalIntegrable 0 T
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hv0 : v 0 = 0 := by simp [v]
    have hcongr2 :
        (∫ t in (0 : ℝ)..T, u' t * v t) =
          z⁻¹ * ∫ t in (0 : ℝ)..T, binetDerivIntegrand z t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hT.le] at ht
      dsimp only [u', v, binetDerivIntegrand]
      rw [← Real.deriv_binetKernel_eq_binetSeriesDeriv ht.1]
      simp only [neg_mul]
      ring
    rw [hcongr1, hibp, hv0, mul_zero, sub_zero, hcongr2]
  have hbdry : Tendsto (fun T : ℝ ↦ u T * v T) Filter.atTop (𝓝 0) := by
    have hmaj : Tendsto (fun T : ℝ ↦ |Real.binetSeries T| * (2 / ‖z‖)) Filter.atTop (𝓝 0) := by
      simpa using (Real.tendsto_binetSeries_atTop.abs).mul_const (2 / ‖z‖)
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    dsimp only [u, v]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact norm_one_sub_exp_neg_mul_le_two hz_re hT
  have hint_lim :
      Tendsto (fun T : ℝ ↦ z⁻¹ * ∫ t in (0 : ℝ)..T, binetDerivIntegrand z t)
        Filter.atTop (𝓝 (z⁻¹ * binetDerivIntegral z)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_binetDerivIntegrand hz_re)
      tendsto_id).const_mul z⁻¹
  have hdiff := hbdry.sub hint_lim
  have hrhs : (0 : ℂ) - z⁻¹ * binetDerivIntegral z = binetAnalytic z := by
    dsimp only [binetAnalytic]; ring
  rw [hrhs] at hdiff
  exact hdiff.congr' hibp_ev.symm

/-- Convergence of the truncated oscillatory Binet integral on `(0, T)` as `T → +∞` for `τ ≠ 0`
via integration by parts against `deriv Real.binetKernel`. -/
theorem tendsto_intervalIntegral_binetKernel {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto
      (fun T : ℝ ↦
        ∫ t in (0 : ℝ)..T,
          Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ))
      Filter.atTop
      (𝓝 (-(Complex.I * (τ : ℂ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (1 - Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ))) *
            ((deriv Real.binetKernel t : ℝ) : ℂ))) := by
  have hz_re : 0 ≤ (Complex.I * (τ : ℂ)).re := by simp
  have hz_ne : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hτ)
  have h := tendsto_intervalIntegral_exp_neg_mul_binetKernel hz_re hz_ne
  simpa only [binetAnalytic, binetDerivIntegral, binetDerivIntegrand, neg_mul, mul_assoc] using h

/-- Absolutely convergent derivative-integral representation of `PaperLib.Complex.binetMuImag τ`
for `τ ≠ 0`. -/
theorem binetMuImag_eq_integral_deriv {τ : ℝ} (hτ : τ ≠ 0) :
    binetMuImag τ =
      -(Complex.I * (τ : ℂ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (1 - Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ))) *
            ((deriv Real.binetKernel t : ℝ) : ℂ) := by
  rw [binetMuImag_def]
  exact (tendsto_intervalIntegral_binetKernel hτ).limUnder_eq

/-- Convergence of the truncated oscillatory Binet integral on `(0, T)` directly to
`PaperLib.Complex.binetMuImag τ` as `T → +∞` for `τ ≠ 0`. -/
theorem tendsto_intervalIntegral_binetKernel_binetMuImag {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto
      (fun T : ℝ ↦
        ∫ t in (0 : ℝ)..T,
          Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ))
      Filter.atTop (𝓝 (binetMuImag τ)) := by
  rw [binetMuImag_eq_integral_deriv hτ]
  exact tendsto_intervalIntegral_binetKernel hτ

/-! ### 3. Lebedev's remainder bounds and imaginary-axis Stirling formula -/

/-- Explicit imaginary-axis Binet bound `‖binetMuImag τ‖ ≤ 1 / (6 * |τ|)` for `τ ≠ 0`. -/
theorem norm_binetMuImag_le_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    ‖binetMuImag τ‖ ≤ 1 / (6 * |τ|) := by
  rw [binetMuImag_eq_integral_deriv hτ, norm_mul, norm_neg, norm_inv, norm_mul, norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint_bound :
      ‖∫ t in Set.Ioi (0 : ℝ),
          (1 - Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ))) *
            ((deriv Real.binetKernel t : ℝ) : ℂ)‖ ≤
        ∫ t in Set.Ioi (0 : ℝ), 2 * (-deriv Real.binetKernel t) := by
    refine norm_integral_le_of_norm_le (Real.integrableOn_deriv_binetKernel.neg.const_mul 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hz_re : 0 ≤ (Complex.I * (τ : ℂ)).re := by simp
    simpa only [binetDerivIntegrand, neg_mul, mul_assoc] using norm_binetDerivIntegrand_le hz_re ht
  calc
    |τ|⁻¹ * ‖∫ t in Set.Ioi (0 : ℝ),
        (1 - Complex.exp (-Complex.I * (τ : ℂ) * (t : ℂ))) *
          ((deriv Real.binetKernel t : ℝ) : ℂ)‖
        ≤ |τ|⁻¹ * ∫ t in Set.Ioi (0 : ℝ), 2 * (-deriv Real.binetKernel t) := by gcongr
    _ = |τ|⁻¹ * (2 * (1 / 12 : ℝ)) := by
          rw [MeasureTheory.integral_const_mul, Real.integral_neg_deriv_binetKernel]
    _ = 1 / (6 * |τ|) := by ring

/-- Explicit imaginary-axis Binet bound `‖binetMuImag τ‖ ≤ 1 / (6 * τ)` for `0 < τ`. -/
theorem norm_binetMuImag_le {τ : ℝ} (hτ : 0 < τ) :
    ‖binetMuImag τ‖ ≤ 1 / (6 * τ) := by
  simpa [abs_of_pos hτ] using norm_binetMuImag_le_of_ne_zero hτ.ne'

private theorem norm_exp_sub_one_le_real_exp_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hc_ftc : (∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z)) = Complex.exp z - 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t :=
      fun t _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).mul_const z
        simpa [mul_comm] using hlin.cexp
    have hi : IntervalIntegrable (fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z)).intervalIntegrable 0 1
    simp [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hr_ftc : (∫ t in (0 : ℝ)..1, ‖z‖ * Real.exp (t * ‖z‖)) = Real.exp ‖z‖ - 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.exp (u * ‖z‖)) (‖z‖ * Real.exp (t * ‖z‖)) t :=
      fun t _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id t).mul_const ‖z‖).exp
    have hi : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ * Real.exp (t * ‖z‖)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ ‖z‖ * Real.exp (t * ‖z‖)).intervalIntegrable 0 1
    simp [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [← hc_ftc, ← hr_ftc]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ ?_)
    ((by fun_prop : Continuous fun t : ℝ ↦ ‖z‖ * Real.exp (t * ‖z‖)).intervalIntegrable 0 1)
  rw [norm_mul, Complex.norm_exp]
  have hre : ((t : ℂ) * z).re ≤ t * ‖z‖ := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ht.1.le
  gcongr

/-- Lebedev's exponential bound `‖stirlingRemImag τ‖ ≤ exp (1 / (6 * |τ|)) - 1` on the
multiplicative imaginary-axis Stirling remainder for `τ ≠ 0`. -/
theorem norm_stirlingRemImag_le_exp_sub_one_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    ‖stirlingRemImag τ‖ ≤ Real.exp (1 / (6 * |τ|)) - 1 := by
  rw [stirlingRemImag_def]
  refine (norm_exp_sub_one_le_real_exp_sub_one _).trans ?_
  gcongr
  exact norm_binetMuImag_le_of_ne_zero hτ

/-- Lebedev's exponential bound `‖stirlingRemImag τ‖ ≤ exp (1 / (6 * τ)) - 1` on the multiplicative
imaginary-axis Stirling remainder for `0 < τ`. -/
theorem norm_stirlingRemImag_le_exp_sub_one {τ : ℝ} (hτ : 0 < τ) :
    ‖stirlingRemImag τ‖ ≤ Real.exp (1 / (6 * τ)) - 1 := by
  simpa [abs_of_pos hτ] using norm_stirlingRemImag_le_exp_sub_one_of_ne_zero hτ.ne'

/-- Uniform reciprocal-`τ` bound `‖stirlingRemImag τ‖ ≤ exp (1 / (6 * τ₀)) / (6 * τ)` for
`0 < τ₀ ≤ τ`. -/
theorem norm_stirlingRemImag_le_div {τ τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) :
    ‖stirlingRemImag τ‖ ≤ Real.exp (1 / (6 * τ₀)) / (6 * τ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₀ hτ
  let a : ℝ := 1 / (6 * τ)
  have ha_pos : 0 < a := by positivity
  have hexp_sub : Real.exp a - 1 ≤ a * Real.exp a := by
    have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg a)
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have ha_le : a ≤ 1 / (6 * τ₀) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    ‖stirlingRemImag τ‖ ≤ Real.exp a - 1 := norm_stirlingRemImag_le_exp_sub_one hτ_pos
    _ ≤ a * Real.exp a := hexp_sub
    _ ≤ a * Real.exp (1 / (6 * τ₀)) := by gcongr
    _ = Real.exp (1 / (6 * τ₀)) / (6 * τ) := by dsimp [a]; ring

private noncomputable def stirlingLogRem (z : ℂ) : ℂ :=
  TauCeti.logGamma z -
    ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))

private theorem differentiableOn_stirlingLogRem :
    DifferentiableOn ℂ stirlingLogRem slitPlane := by
  intro z hz
  have h1 : DifferentiableAt ℂ TauCeti.logGamma z :=
    TauCeti.differentiableOn_logGamma.differentiableAt (isOpen_slitPlane.mem_nhds hz)
  have h2 : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log hz
  have hmain : DifferentiableAt ℂ
      (fun w : ℂ ↦ (w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) z :=
    (((differentiableAt_id.sub_const (1 / 2)).mul h2).sub differentiableAt_id).add_const _
  exact (h1.sub hmain).differentiableWithinAt

private theorem differentiableOn_binetDerivIntegral :
    DifferentiableOn ℂ binetDerivIntegral {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀
  have hs : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hball_re : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
    have hdist : |z.re - z₀.re| < r := by
      calc
        |z.re - z₀.re| = |(z - z₀).re| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
        _ < r := by simpa [dist_eq_norm] using hz
    have h1 := (abs_lt.mp hdist).1
    dsimp only [r] at h1 ⊢
    linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (binetDerivIntegrand z) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall aestronglyMeasurable_binetDerivIntegrand
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) * Complex.exp (-z * (t : ℂ)) * ((deriv Real.binetKernel t : ℝ) : ℂ)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) (Ioi 0) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z₀ * (t : ℂ))).continuousOn
    have h2 : ContinuousOn (fun t : ℝ ↦ ((deriv Real.binetKernel t : ℝ) : ℂ)) (Ioi 0) :=
      continuous_ofReal.comp_continuousOn Real.continuousOn_deriv_binetKernel
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖F' z t‖ ≤ r⁻¹ * (-deriv Real.binetKernel t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (Real.deriv_binetKernel_neg ht)]
    have hre : (-z * (t : ℂ)).re ≤ -r * t := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      nlinarith [hball_re z hz]
    have hexp_le : t * Real.exp ((-z * (t : ℂ)).re) ≤ r⁻¹ := by
      have h1 : t * Real.exp ((-z * (t : ℂ)).re) ≤ t * Real.exp (-r * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) ht.le
      have h2 : r * t ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
      have h3 : t * Real.exp (-r * t) ≤ r⁻¹ := by
        have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hr.le)
          (Real.exp_nonneg (-r * t)))
        have hlhs : r⁻¹ * Real.exp (-r * t) * (r * t) = t * Real.exp (-r * t) := by
          field_simp [hr.ne']
        have hrhs : r⁻¹ * Real.exp (-r * t) * Real.exp (r * t) = r⁻¹ := by
          rw [mul_assoc, ← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero, mul_one]
        linarith
      exact h1.trans h3
    exact mul_le_mul_of_nonneg_right hexp_le (neg_nonneg.mpr (Real.deriv_binetKernel_neg ht).le)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ binetDerivIntegrand w t) (F' z t) z :=
    Eventually.of_forall fun t z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have hsub := (hasDerivAt_const z (1 : ℂ)).sub hlin.cexp
      refine (hsub.mul_const ((deriv Real.binetKernel t : ℝ) : ℂ)).congr_deriv ?_
      dsimp only [F']
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_binetDerivIntegrand hz₀.le) hF'_meas hbound
    (Real.integrableOn_deriv_binetKernel.neg.const_mul r⁻¹) hdiff).2.differentiableAt
    |>.differentiableWithinAt

private theorem differentiableOn_binetAnalytic :
    DifferentiableOn ℂ binetAnalytic {z : ℂ | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hinv : DifferentiableWithinAt ℂ (fun w : ℂ ↦ -w⁻¹) {w : ℂ | 0 < w.re} z :=
    ((differentiableAt_id.inv hzne).neg).differentiableWithinAt
  exact hinv.mul (differentiableOn_binetDerivIntegral z hz)

private theorem binetAnalytic_ofReal_eq_stirlingLogRem {w : ℝ} (hw : 0 < w) :
    binetAnalytic (w : ℂ) = stirlingLogRem (w : ℂ) := by
  have hlim1 : Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-(w : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ))
      Filter.atTop (𝓝 (binetAnalytic (w : ℂ))) :=
    tendsto_intervalIntegral_exp_neg_mul_binetKernel (by simp [hw.le]) (ofReal_ne_zero.mpr hw.ne')
  have hint_real : IntegrableOn
      (fun t : ℝ ↦ ((Real.binetKernel t * Real.exp (-w * t) : ℝ) : ℂ)) (Ioi 0) :=
    (Real.integrableOn_binetKernel_mul_exp hw).ofReal
  have hlim2 : Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ((Real.binetKernel t * Real.exp (-w * t) : ℝ) : ℂ))
      Filter.atTop (𝓝 ((Real.binetMu w : ℂ))) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 hint_real tendsto_id
    have hset : (∫ t in Ioi (0 : ℝ), ((Real.binetKernel t * Real.exp (-w * t) : ℝ) : ℂ)) =
        (Real.binetMu w : ℂ) := by
      rw [_root_.integral_complex_ofReal, Real.binetMu_def]
    simpa only [id_eq, hset] using h
  have hcongr :
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-(w : ℂ) * (t : ℂ)) * (Real.binetKernel t : ℂ)) =
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ((Real.binetKernel t * Real.exp (-w * t) : ℝ) : ℂ)) := by
    ext T
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [ofReal_mul, ofReal_exp, ofReal_neg, mul_comm]
  have hmu : binetAnalytic (w : ℂ) = (Real.binetMu w : ℂ) :=
    tendsto_nhds_unique hlim1 (hcongr ▸ hlim2)
  have hstirl : stirlingLogRem (w : ℂ) = (Real.binetMu w : ℂ) := by
    dsimp only [stirlingLogRem]
    rw [TauCeti.logGamma_ofReal hw, ← Complex.ofReal_log hw.le, Real.log_Gamma_eq_binetMu hw]
    push_cast
    ring
  exact hmu.trans hstirl.symm

private theorem stirlingLogRem_eq_binetAnalytic_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    stirlingLogRem z = binetAnalytic z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpreconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ stirlingLogRem U :=
    (differentiableOn_stirlingLogRem.mono fun w hw ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl hw)).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ binetAnalytic U :=
    differentiableOn_binetAnalytic.analyticOnNhd hUopen
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | stirlingLogRem w = binetAnalytic w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact (binetAnalytic_ofReal_eq_stirlingLogRem (by positivity)).symm
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [ofReal_re, one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1 : ℝ)).comp ht
  exact hf.eqOn_of_preconnected_of_mem_closure hg hUpreconn (by simp [U]) hclos hz

private theorem stirlingLogRem_I_mul_eq_binetMuImag {τ : ℝ} (hτ : 0 < τ) :
    stirlingLogRem (Complex.I * (τ : ℂ)) = binetMuImag τ := by
  let z : ℝ → ℂ := fun σ ↦ (σ : ℂ) + Complex.I * (τ : ℂ)
  have hz_tendsto : Tendsto z (𝓝[>] 0) (𝓝 (Complex.I * (τ : ℂ))) := by
    have hc : Continuous z := by dsimp [z]; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslit : Complex.I * (τ : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hτ.ne'))
  have hcont_lhs : ContinuousAt stirlingLogRem (Complex.I * (τ : ℂ)) :=
    (differentiableOn_stirlingLogRem.differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).continuousAt
  have hlim_lhs : Tendsto (fun σ : ℝ ↦ stirlingLogRem (z σ)) (𝓝[>] 0)
      (𝓝 (stirlingLogRem (Complex.I * (τ : ℂ)))) :=
    hcont_lhs.tendsto.comp hz_tendsto
  have hlim_int : Tendsto (fun σ : ℝ ↦ binetDerivIntegral (z σ)) (𝓝[>] 0)
      (𝓝 (binetDerivIntegral (Complex.I * (τ : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ 2 * (-deriv Real.binetKernel t)) ?_ ?_
      (Real.integrableOn_deriv_binetKernel.neg.const_mul 2) ?_
    · exact Eventually.of_forall fun σ ↦ aestronglyMeasurable_binetDerivIntegrand (z σ)
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hre : 0 ≤ (z σ).re := by simp [z, hσ.le]
      exact norm_binetDerivIntegrand_le hre ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hc : Continuous (fun σ : ℝ ↦ binetDerivIntegrand (z σ) t) := by
        change Continuous fun σ : ℝ ↦
          (1 - Complex.exp (-((σ : ℂ) + Complex.I * (τ : ℂ)) * (t : ℂ))) *
            ((deriv Real.binetKernel t : ℝ) : ℂ)
        fun_prop
      simpa [binetDerivIntegrand, z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz0_ne : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hτ.ne')
  have hlim_inv : Tendsto (fun σ : ℝ ↦ -(z σ)⁻¹) (𝓝[>] 0) (𝓝 (-(Complex.I * (τ : ℂ))⁻¹)) :=
    (hz_tendsto.inv₀ hz0_ne).neg
  have hlim_rhs : Tendsto (fun σ : ℝ ↦ binetAnalytic (z σ)) (𝓝[>] 0)
      (𝓝 (binetAnalytic (Complex.I * (τ : ℂ)))) :=
    hlim_inv.mul hlim_int
  have heq : (fun σ : ℝ ↦ stirlingLogRem (z σ)) =ᶠ[𝓝[>] 0] fun σ : ℝ ↦ binetAnalytic (z σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact stirlingLogRem_eq_binetAnalytic_of_re_pos (by simp [z, hσ])
  have hval : stirlingLogRem (Complex.I * (τ : ℂ)) = binetAnalytic (Complex.I * (τ : ℂ)) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq.symm)
  rw [hval, binetMuImag_eq_integral_deriv hτ.ne']
  simp only [binetAnalytic, binetDerivIntegral, binetDerivIntegrand, neg_mul, mul_assoc]

/-- Imaginary-axis Stirling formula for `Γ(i * τ) * (x / 2) ^ (-i * τ)` (`0 < x`, `0 < τ`) with
explicit multiplicative Binet remainder `1 + stirlingRemImag τ`. -/
theorem Gamma_I_mul_cpow_neg_eq {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    Complex.Gamma (Complex.I * (τ : ℂ)) * ((x / 2 : ℝ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
      (Real.sqrt (2 * Real.pi / τ) : ℂ) *
        Complex.exp (-((Real.pi * τ / 2 : ℝ) : ℂ) +
          Complex.I * ((τ * Real.log (2 * τ / (Real.exp 1 * x)) - Real.pi / 4 : ℝ) : ℂ)) *
        (1 + stirlingRemImag τ) := by
  have hslit : Complex.I * (τ : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hτ.ne'))
  have hlogG : TauCeti.logGamma (Complex.I * (τ : ℂ)) =
      (Complex.I * (τ : ℂ) - 1 / 2) * Complex.log (Complex.I * (τ : ℂ)) -
        Complex.I * (τ : ℂ) + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
        binetMuImag τ := by
    have h := stirlingLogRem_I_mul_eq_binetMuImag hτ
    dsimp only [stirlingLogRem] at h
    linear_combination h
  have hlog_I_mul :
      Complex.log (Complex.I * (τ : ℂ)) =
        (Real.log τ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.log, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_I,
      mul_one, Complex.arg_real_mul Complex.I hτ, Complex.arg_I]
  have hx2_pos : 0 < x / 2 := half_pos hx
  have hcpow :
      ((x / 2 : ℝ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
        Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (x / 2) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx2_pos.ne'),
      ← Complex.ofReal_log hx2_pos.le, mul_comm]
  have hsqrt :
      Complex.exp (((Real.log (2 * Real.pi / τ) / 2 : ℝ) : ℂ)) =
        (Real.sqrt (2 * Real.pi / τ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 2
    ring
  have hlog_div1 : Real.log (2 * Real.pi / τ) = Real.log (2 * Real.pi) - Real.log τ :=
    Real.log_div (by positivity) hτ.ne'
  have hlog_div2 : Real.log (x / 2) = Real.log x - Real.log 2 :=
    Real.log_div hx.ne' two_ne_zero
  have hlog_phase :
      Real.log (2 * τ / (Real.exp 1 * x)) = Real.log 2 + Real.log τ - 1 - Real.log x := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hτ.ne',
      Real.log_mul (Real.exp_ne_zero 1) hx.ne', Real.log_exp]
    ring
  have hexp_split :
      TauCeti.logGamma (Complex.I * (τ : ℂ)) + (-Complex.I * (τ : ℂ) * (Real.log (x / 2) : ℂ)) =
        (((Real.log (2 * Real.pi / τ) / 2 : ℝ) : ℂ) +
          (-((Real.pi * τ / 2 : ℝ) : ℂ) +
            Complex.I * ((τ * Real.log (2 * τ / (Real.exp 1 * x)) - Real.pi / 4 : ℝ) : ℂ))) +
          binetMuImag τ := by
    rw [hlogG, hlog_I_mul, hlog_div1, hlog_div2, hlog_phase]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (τ : ℂ) * (Real.pi : ℂ) / 2 * hI2
  rw [← TauCeti.exp_logGamma hslit, hcpow, ← Complex.exp_add, hexp_split, Complex.exp_add,
    Complex.exp_add, hsqrt, one_add_stirlingRemImag]

end PaperLib.Complex
