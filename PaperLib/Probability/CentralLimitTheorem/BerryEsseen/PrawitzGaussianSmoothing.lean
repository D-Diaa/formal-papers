module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzSmoothing
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Sharp Gaussian Prawitz Smoothing Inequalities and Cantelli's Kolmogorov Bound

This module develops sharp analytical machinery for quantitative Berry–Esseen approximation of
normalized probability distributions by `gaussianReal 0 1` under standard Lean axioms:

1. **Cantelli's one-sided inequality and Kolmogorov bound**: `cantelli_measureReal_Ioi_le` and
   `abs_cdf_sub_cdf_gaussianReal_le_of_mean_zero_var_one` (`≤ 541 / 1000`).
2. **Sharp Prawitz kernel estimates**: cotangent and trigonometric Taylor bounds on `(0, 1)`,
   monotone antitonicity `antitoneOn_prawitzSinWeight` and
   `antitoneOn_norm_prawitzComplexWeight`, uniform and quadratic bounds on
   `u * ‖prawitzComplexWeight u‖` and `‖prawitzComplexWeight u - I / (π u)‖`, and tail bounds.
3. **Exact Gaussian Fourier inversion**: `cdf_gaussianReal_zero_one_eq_half_add_integral`.
4. **Sharp split Gaussian Prawitz smoothing**: integrability lemmas and
   `abs_cdf_sub_cdf_gaussianReal_le_prawitz_split` for `u₀ ∈ Set.Ioc 0 1`.
5. **Tangent-exponential and Gaussian integral helpers**: explicit tangent bounds and exact
   closed-form Gaussian moment integrals on `Ioo a b` and `Ioi x`.

## References

* F. P. Cantelli, *Sui confini della probabilità*, Atti del Congresso Internazionale dei Matematici
  (Bologna, 1928), Vol. 6, 47–59.
* H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
  domain*, Scand. Actuar. J. 1972(2), 138–154.
* V. Yu. Korolev and I. G. Shevtsova, *On the upper bound for the absolute constant in the
  Berry–Esseen inequality*, Theory Probab. Appl. 54(4) (2010), 638–658.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-! ### Part I: Cantelli's One-Sided Inequality and Kolmogorov Comparison -/

private lemma pi_gt_d6_rat : (3141592 / 1000000 : ℝ) < Real.pi := by
  simpa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num] using Real.pi_gt_d6

private lemma pi_lt_d6_rat : Real.pi < (3141593 / 1000000 : ℝ) := by
  simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6

private lemma pi_gt_d4_rat : (31415 / 10000 : ℝ) < Real.pi := by
  simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4

private lemma pi_lt_d4_rat : Real.pi < (31416 / 10000 : ℝ) := by
  simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4

private lemma integrable_id_of_integrable_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) ν) : Integrable (fun y : ℝ ↦ y) ν := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply]; nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

/-- **Cantelli's one-sided inequality** on `[x, ∞)` for standardized real probability measures:
if `ν` has finite second moment, mean `0`, and variance `1`, then
`ν.real (Set.Ici x) ≤ 1 / (1 + x²)` for every `x ≥ 0`. -/
theorem cantelli_measureReal_Ici_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hmean : ∫ y : ℝ, y ∂ν = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂ν = 1) {x : ℝ} (hx : 0 ≤ x) :
    ν.real (Set.Ici x) ≤ 1 / (1 + x ^ 2) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [measureReal_le_one]
  set c : ℝ := 1 / x
  have hid := integrable_id_of_integrable_sq hsq
  have hlin_int : Integrable (fun y : ℝ ↦ 2 * c * y + c ^ 2) ν :=
    (hid.const_mul (2 * c)).add (integrable_const (c ^ 2))
  have heq : (fun y : ℝ ↦ (y + c) ^ 2) = fun y ↦ y ^ 2 + (2 * c * y + c ^ 2) := by ext y; ring
  have hshift_exp : ∫ y : ℝ, (y + c) ^ 2 ∂ν = 1 + c ^ 2 := by
    rw [heq, integral_add hsq hlin_int, hvar,
      integral_add (hid.const_mul (2 * c)) (integrable_const (c ^ 2)), integral_const_mul,
      hmean, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  have hmarkov : (x + c) ^ 2 * ν.real {y : ℝ | (x + c) ^ 2 ≤ (y + c) ^ 2} ≤ 1 + c ^ 2 := by
    rw [← hshift_exp]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun y ↦ sq_nonneg (y + c))
      (heq ▸ hsq.add hlin_int) ((x + c) ^ 2)
  have hsub : Set.Ici x ⊆ {y : ℝ | (x + c) ^ 2 ≤ (y + c) ^ 2} := fun y hy ↦
    pow_le_pow_left₀ (add_nonneg hx_pos.le (one_div_nonneg.mpr hx_pos.le))
      (by linarith [Set.mem_Ici.mp hy]) 2
  exact (measureReal_mono hsub).trans (((le_div_iff₀' (by positivity)).mpr hmarkov).trans_eq
    (by dsimp [c]; field_simp [hx_pos.ne']; ring))

/-- **Cantelli's one-sided inequality** on `(x, ∞)` for standardized real probability measures:
if `ν` has finite second moment, mean `0`, and variance `1`, then
`ν.real (Set.Ioi x) ≤ 1 / (1 + x²)` for every `x ≥ 0`. -/
theorem cantelli_measureReal_Ioi_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hmean : ∫ y : ℝ, y ∂ν = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂ν = 1) {x : ℝ} (hx : 0 ≤ x) :
    ν.real (Set.Ioi x) ≤ 1 / (1 + x ^ 2) :=
  (measureReal_mono Set.Ioi_subset_Ici_self).trans (cantelli_measureReal_Ici_le hsq hmean hvar hx)

private lemma deriv_nonneg_of_step {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s ↦ (hdf s).continuousAt).continuousOn
    (fun s _ ↦ (hdf s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hdf s).deriv]; exact hf' s hs.le
  linarith [hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht]

private lemma exp_neg_le_one_sub_add_sq_div_two {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := deriv_nonneg_of_step (f := fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) (by norm_num)
    (f' := fun t ↦ t - 1 + Real.exp (-t)) (fun t ↦ (((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2) |>.sub
      (by simpa using ((hasDerivAt_id t).neg).exp)).congr_deriv (by dsimp; ring))
    (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]) y hy
  linarith

private lemma inv_sqrt_two_pi_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (399 / 1000 : ℝ) :=
  (inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 399)
    (Real.le_sqrt_of_sq_le (by linarith [pi_gt_d6_rat]))).trans (by norm_num)

private lemma cdf_gaussianReal_zero_one_le_poly {x : ℝ} (hx0 : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤
      1 / 2 + (399 / 1000 : ℝ) * (x - x ^ 3 / 6 + x ^ 5 / 40) := by
  have hderiv_cdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
  let F : ℝ → ℝ := fun t ↦ 1 / 2 + (399 / 1000 : ℝ) * (t - t ^ 3 / 6 + t ^ 5 / 40)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F ((399 / 1000 : ℝ) * (1 - t ^ 2 / 2 + t ^ 4 / 8)) t :=
    fun t ↦ ((hasDerivAt_const t (1 / 2)).add ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 40)
      ).const_mul (399 / 1000))).congr_deriv (by dsimp; ring)
  have hdiff_deriv : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤
      (399 / 1000 : ℝ) * (1 - t ^ 2 / 2 + t ^ 4 / 8) := fun t ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
    exact (mul_le_mul inv_sqrt_two_pi_le (exp_neg_le_one_sub_add_sq_div_two (by positivity))
      (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)
  have hmono : MonotoneOn (fun t : ℝ ↦ F t - cdf (gaussianReal 0 1) t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((by fun_prop : Continuous F).sub (continuous_iff_continuousAt.mpr fun t ↦
        (hderiv_cdf t).continuousAt)).continuousOn
      (DifferentiableOn.sub (by fun_prop) fun s _ ↦
        (hderiv_cdf s).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by
        rw [show (fun t ↦ F t - cdf (gaussianReal 0 1) t) = F - cdf (gaussianReal 0 1) from rfl,
          ((hF_deriv t).sub (hderiv_cdf t)).deriv]
        exact sub_nonneg.mpr (hdiff_deriv t)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
  have h0 : F 0 - cdf (gaussianReal 0 1) 0 = 0 := by
    simp only [F, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
  dsimp only [F] at hle h0; linarith

private lemma cantelli_poly_half_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy_half : y ≤ 1 / 2) :
    (1 / 2 + (399 / 1000 : ℝ) * (y - y ^ 3 / 6 + y ^ 5 / 40)) * (1 + y ^ 2) ≤
      (541 / 1000 : ℝ) * (1 + y ^ 2) + y ^ 2 := by
  set t : ℝ := y - 213 / 1000
  have ht_lo : -(213 / 1000 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ 287 / 1000 := by dsimp [t]; linarith
  have hy7 : y ^ 7 ≤ (1 / 4 : ℝ) * y ^ 5 := by
    have : y ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [pow_nonneg hy0 5]
  have hid : 1640 - 15960 * y + 41640 * y ^ 2 - 13300 * y ^ 3 + 2161 * y ^ 5 =
      (2106762229485173 / 1000000000000000 : ℝ) - (1868533946079 / 200000000000 : ℝ) * t +
        (3335013033117 / 100000000 : ℝ) * t ^ 2 - (1231957591 / 100000 : ℝ) * t ^ 3 +
        (460293 / 200 : ℝ) * t ^ 4 + 2161 * t ^ 5 := by dsimp [t]; ring
  have hmain : 0 ≤ 1640 - 15960 * y + 41640 * y ^ 2 - 13300 * y ^ 3 + 2161 * y ^ 5 := by
    rw [hid]
    have hq0 : 0 ≤ (2106762229485173 / 1000000000000000 : ℝ) -
        (1868533946079 / 200000000000 : ℝ) * t + 50 * t ^ 2 := by
      nlinarith [sq_nonneg (t - 9342669730395 / 100000000000000)]
    have hcub : 0 ≤ (33300 : ℝ) - (1231957591 / 100000 : ℝ) * t +
        (460293 / 200 : ℝ) * t ^ 2 + 2161 * t ^ 3 := by
      nlinarith [sq_nonneg (t + 213 / 1000), sq_nonneg t]
    nlinarith [mul_nonneg (sq_nonneg t) hcub, sq_nonneg t]
  have hexp : 40000 * ((541 / 1000 : ℝ) * (1 + y ^ 2) + y ^ 2 -
      (1 / 2 + (399 / 1000 : ℝ) * (y - y ^ 3 / 6 + y ^ 5 / 40)) * (1 + y ^ 2)) =
      (1640 - 15960 * y + 41640 * y ^ 2 - 13300 * y ^ 3 + 2261 * y ^ 5) - 399 * y ^ 7 := by ring
  linarith [hexp, pow_nonneg hy0 5]

private lemma cdf_gaussianReal_zero_one_sub_sq_div_le {y : ℝ} (hy : 0 ≤ y) :
    cdf (gaussianReal 0 1) y - y ^ 2 / (1 + y ^ 2) ≤ 541 / 1000 := by
  have hden_pos : 0 < 1 + y ^ 2 := by positivity
  rw [sub_le_iff_le_add, show (541 / 1000 : ℝ) + y ^ 2 / (1 + y ^ 2) =
      ((541 / 1000 : ℝ) * (1 + y ^ 2) + y ^ 2) / (1 + y ^ 2) by field_simp [hden_pos.ne'],
    le_div_iff₀ hden_pos]
  rcases le_or_gt y (1 / 2 : ℝ) with hy_half | hy_half
  · exact (mul_le_mul_of_nonneg_right (cdf_gaussianReal_zero_one_le_poly hy) hden_pos.le).trans
      (cantelli_poly_half_nonneg hy hy_half)
  · rcases le_or_gt y 1 with hy1 | hy1
    · have hhalf_cdf : cdf (gaussianReal 0 1) (1 / 2 : ℝ) ≤ 692 / 1000 := by
        have h := cdf_gaussianReal_zero_one_le_poly (x := 1 / 2) (by norm_num)
        norm_num at h ⊢; linarith
      have hderiv_cdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      have hpdf_ub : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 t ≤ 36 / 100 := by
        rintro t ⟨ht0, _⟩; rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
        have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 883 / 1000 := by
          have h1 := Real.exp_le_exp.mpr (show -(t ^ 2 / 2) ≤ -(1 / 8 : ℝ) by nlinarith)
          linarith [exp_neg_le_one_sub_add_sq_div_two (y := 1 / 8) (by norm_num)]
        exact (mul_le_mul inv_sqrt_two_pi_le hexp (Real.exp_pos _).le (by norm_num)).trans
          (by norm_num)
      have hm := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (1 / 2 : ℝ) 1)
        (fun t _ ↦ (hderiv_cdf t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hderiv_cdf t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hderiv_cdf t).deriv]; exact hpdf_ub t (interior_subset ht))
        (1 / 2 : ℝ) (by norm_num) y ⟨hy_half.le, hy1⟩ hy_half.le
      have hmul := mul_le_mul_of_nonneg_right (by linarith : cdf (gaussianReal 0 1) y ≤
        512 / 1000 + (36 / 100 : ℝ) * y) hden_pos.le
      nlinarith [sq_nonneg (y - 1 / 2)]
    · nlinarith [cdf_le_one (gaussianReal 0 1) y]

/-- **Cantelli Kolmogorov bound** for standardized real probability measures: any probability
measure `ν` on `ℝ` with `∫ y, y ∂ν = 0` and `∫ y, y ^ 2 ∂ν = 1` satisfies
`|cdf ν x - cdf (gaussianReal 0 1) x| ≤ 541 / 1000` for every `x : ℝ`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_mean_zero_var_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hmean : ∫ y : ℝ, y ∂ν = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂ν = 1) (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤ 541 / 1000 := by
  rw [abs_le]
  rcases le_or_gt 0 x with hx | hx
  · have hup : cdf ν x - cdf (gaussianReal 0 1) x ≤ 541 / 1000 := by
      have h2 : 1 / 2 ≤ cdf (gaussianReal 0 1) x :=
        (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
          (monotone_cdf (gaussianReal 0 1) hx)
      linarith [cdf_le_one ν x]
    have htail : 1 - cdf ν x = ν.real (Set.Ioi x) := by
      rw [cdf_eq_real, show Set.Iic x = (Set.Ioi x)ᶜ by ext y; simp,
        measureReal_compl measurableSet_Ioi, probReal_univ]; ring
    have hcant := cantelli_measureReal_Ioi_le hsq hmean hvar hx
    have : 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by
      have : 0 < 1 + x ^ 2 := by positivity
      field_simp [this.ne']; ring
    exact ⟨by linarith [cdf_gaussianReal_zero_one_sub_sq_div_le hx], hup⟩
  · have hx_neg : 0 ≤ -x := neg_nonneg.mpr hx.le
    let ν' : Measure ℝ := ν.map Neg.neg
    have hprob' : IsProbabilityMeasure ν' :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hsq' : Integrable (fun y : ℝ ↦ y ^ 2) ν' :=
      (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr
        (by simpa [Function.comp_def] using hsq)
    have hmean' : ∫ y : ℝ, y ∂ν' = 0 := by
      rw [integral_map (μ := ν) measurable_neg.aemeasurable (f := fun y : ℝ ↦ y) (by fun_prop),
        integral_neg, hmean, neg_zero]
    have hvar' : ∫ y : ℝ, y ^ 2 ∂ν' = 1 := by
      rw [integral_map (μ := ν) measurable_neg.aemeasurable (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
      simpa only [neg_sq] using hvar
    have hcdf_le : cdf ν x ≤ 1 / (1 + (-x) ^ 2) := by
      rw [cdf_eq_real, show Set.Iic x = Neg.neg ⁻¹' Set.Ici (-x) by ext y; simp, Measure.real_def,
        ← Measure.map_apply measurable_neg measurableSet_Ici]
      exact cantelli_measureReal_Ici_le hsq' hmean' hvar' hx_neg
    have hphi_neg : cdf (gaussianReal 0 1) x = 1 - cdf (gaussianReal 0 1) (-x) := by
      simpa using TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-x)
    have hphi_half : 1 / 2 ≤ cdf (gaussianReal 0 1) (-x) :=
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
        (monotone_cdf (gaussianReal 0 1) hx_neg)
    have : 1 / (1 + (-x) ^ 2) - (1 - (-x) ^ 2 / (1 + (-x) ^ 2)) = 0 := by
      have : 0 < 1 + (-x) ^ 2 := by positivity
      field_simp [this.ne']; ring
    exact ⟨by linarith [cdf_nonneg ν x],
      by linarith [cdf_gaussianReal_zero_one_sub_sq_div_le hx_neg]⟩

/-! ### Part II: Sharp Prawitz Kernel Bounds -/

private lemma prawitzSinWeight_eq (u : ℝ) :
    PrawitzSmoothing.prawitzSinWeight u =
      (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi := rfl

private lemma prawitzComplexWeight_eq (u : ℝ) :
    PrawitzSmoothing.prawitzComplexWeight u =
      ((1 - u : ℝ) : ℂ) + Complex.I * (PrawitzSmoothing.prawitzSinWeight u : ℂ) := rfl

private lemma prawitzComplexWeight_re_eq (u : ℝ) :
    (PrawitzSmoothing.prawitzComplexWeight u).re = 1 - u := by
  rw [prawitzComplexWeight_eq]; simp

private lemma prawitzComplexWeight_norm_sq (u : ℝ) :
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2 =
      (1 - u) ^ 2 + PrawitzSmoothing.prawitzSinWeight u ^ 2 := by
  rw [prawitzComplexWeight_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  ring

private lemma prawitzSinWeight_eq_theta {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    PrawitzSmoothing.prawitzSinWeight u =
      (Real.sin (Real.pi * (1 - u)) - Real.pi * (1 - u) * Real.cos (Real.pi * (1 - u))) /
        (Real.pi * Real.sin (Real.pi * (1 - u))) := by
  set θ := Real.pi * (1 - u)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (sub_pos.mpr hu.2)) (by nlinarith [Real.pi_pos, hu.1])
  rw [prawitzSinWeight_eq, show Real.pi * u = Real.pi - θ by dsimp [θ]; ring,
    Real.cos_pi_sub, Real.sin_pi_sub,
    show 1 - u = θ / Real.pi by dsimp [θ]; field_simp [Real.pi_pos.ne']]
  field_simp [Real.pi_pos.ne', hsin_pos.ne']; ring

private lemma sin_cos_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h1 := deriv_nonneg_of_step (f := fun t ↦ t - Real.sin t) (by norm_num)
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t))
  have h2 := deriv_nonneg_of_step (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)) h1
  have h3 := deriv_nonneg_of_step (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) h2
  have h4 := deriv_nonneg_of_step (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by norm_num) (fun t ↦ ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)) h3
  have h5 := deriv_nonneg_of_step (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by norm_num) (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)) h4
  have h6 := deriv_nonneg_of_step
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring)) h5
  have h7 := deriv_nonneg_of_step
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring)) h6
  have h8 := deriv_nonneg_of_step
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (by norm_num) (fun t ↦ (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
      ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t) |>.congr_deriv (by ring))
    h7
  exact ⟨by linarith [h5 x hx], by linarith [h6 x hx], by linarith [h7 x hx], by linarith [h8 x hx]⟩

private lemma sin_sub_mul_cos_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ Real.sin x - x * Real.cos x := by
  have hm := monotoneOn_of_deriv_nonneg (f := fun s : ℝ ↦ Real.sin s - s * Real.cos s)
    (convex_Icc 0 Real.pi) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
          (by dsimp; ring)
      rw [interior_Icc] at ht; rw [hd.deriv]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, ht.2.le⟩)
  simpa only [Real.sin_zero, zero_mul, sub_zero] using
    hm (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx0, hxpi⟩ hx0

/-- Elementary cotangent bound on `(0, π)`: `cos x / sin x ≤ 1 / x - x / 3`. -/
theorem cot_le_inv_sub_div_three {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.cos x / Real.sin x ≤ 1 / x - x / 3 := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t - (t ^ 2 / 3) * Real.sin t
  have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc 0 Real.pi) (by fun_prop) (by fun_prop)
    fun t ht ↦ by
      have hd : HasDerivAt g ((t / 3) * (Real.sin t - t * Real.cos t)) t :=
        (((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).sub
          (((hasDerivAt_pow 2 t).div_const 3).mul (Real.hasDerivAt_sin t))).congr_deriv
          (by dsimp; ring)
      rw [interior_Icc] at ht; change 0 ≤ deriv g t; rw [hd.deriv]
      exact mul_nonneg (by linarith [ht.1]) (sin_sub_mul_cos_nonneg ht.1.le ht.2.le)
  have hg_nn : 0 ≤ g x := by
    have hle := hm (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1.le
    dsimp only [g] at hle ⊢
    linarith [show Real.sin 0 - 0 * Real.cos 0 - 0 ^ 2 / 3 * Real.sin 0 = 0 by norm_num]
  have hdiff : 1 / x - x / 3 - Real.cos x / Real.sin x = g x / (x * Real.sin x) := by
    dsimp [g]; field_simp [hx.1.ne', hsin_pos.ne']; ring
  linarith [div_nonneg hg_nn (mul_pos hx.1 hsin_pos).le]

/-- Sharp upper bound on `u * prawitzSinWeight u` for `u ∈ (0, 1)`:
`u * prawitzSinWeight u ≤ 1 / π - (π / 3) * u² * (1 - u)`. -/
theorem mul_prawitzSinWeight_le_inv_pi_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * PrawitzSmoothing.prawitzSinWeight u ≤ 1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u) := by
  have hcot := cot_le_inv_sub_div_three
    ⟨mul_pos Real.pi_pos hu.1, mul_lt_of_lt_one_right Real.pi_pos hu.2⟩
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have hu_nn : 0 ≤ u := hu.1.le
  rw [prawitzSinWeight_eq]
  calc u * ((1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi)
      ≤ u * ((1 - u) * (1 / (Real.pi * u) - Real.pi * u / 3) + 1 / Real.pi) := by gcongr
    _ = 1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u) := by
        field_simp [Real.pi_pos.ne', hu.1.ne']; ring

/-- Sharp quadratic upper bound on `u * ‖prawitzComplexWeight u‖` for `u ∈ (0, 1)`:
`u * ‖prawitzComplexWeight u‖ ≤ 1 / π + (53 / 100) * u²`. -/
theorem mul_norm_prawitzComplexWeight_le_inv_pi_add_sq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ 1 / Real.pi + (53 / 100 : ℝ) * u ^ 2 := by
  have hsin_pos := PrawitzSmoothing.prawitzSinWeight_pos hu
  have hsin_sq := pow_le_pow_left₀ (mul_nonneg hu.1.le hsin_pos.le)
    (mul_prawitzSinWeight_le_inv_pi_sub hu) 2
  have hexp_sq :
      u ^ 2 * (1 - u) ^ 2 + (1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u)) ^ 2 =
        1 / Real.pi ^ 2 +
          u ^ 2 * (1 / 3 - 4 / 3 * u + u ^ 2 + (Real.pi ^ 2 / 9) * u ^ 2 * (1 - u) ^ 2) := by
    field_simp [Real.pi_pos.ne']; ring
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, pi_lt_d4_rat]
  have hinner : 1 / 3 - 4 / 3 * u + u ^ 2 + (Real.pi ^ 2 / 9) * u ^ 2 * (1 - u) ^ 2 ≤ 1 / 3 := by
    have h1 : u * (1 - u) ^ 2 ≤ 4 / 27 := by nlinarith [sq_nonneg (3 * u - 1), hu.1, hu.2]
    have hlin : -4 / 3 + u + (Real.pi ^ 2 / 9) * (u * (1 - u) ^ 2) ≤ 0 := by nlinarith [hu.1, hu.2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu.1.le hlin]
  have hpi_coeff : 1 / 3 ≤ 2 * (53 / 100 : ℝ) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [pi_lt_d4_rat]
  have hsq_le : (u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) ^ 2 ≤
      (1 / Real.pi + (53 / 100 : ℝ) * u ^ 2) ^ 2 := by
    have h0 : (u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) ^ 2 =
        u ^ 2 * (1 - u) ^ 2 + (u * PrawitzSmoothing.prawitzSinWeight u) ^ 2 := by
      rw [mul_pow, prawitzComplexWeight_norm_sq]; ring
    have hsq1 : u ^ 2 * (1 / 3 - 4 / 3 * u + u ^ 2 + (Real.pi ^ 2 / 9) * u ^ 2 * (1 - u) ^ 2) ≤
        u ^ 2 * (1 / 3) := mul_le_mul_of_nonneg_left hinner (sq_nonneg u)
    have h1 : u ^ 2 * (1 / 3) ≤ u ^ 2 * (2 * (53 / 100 : ℝ) / Real.pi) := by gcongr
    have h2 : 0 ≤ (53 / 100 : ℝ) ^ 2 * u ^ 4 := by positivity
    linarith [hsin_sq, hexp_sq, hsq1, h0, h1, h2,
      show (1 / Real.pi + (53 / 100 : ℝ) * u ^ 2) ^ 2 =
        1 / Real.pi ^ 2 + u ^ 2 * (2 * (53 / 100 : ℝ) / Real.pi) + (53 / 100 : ℝ) ^ 2 * u ^ 4 by
        ring]
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma prawitzSinWeight_le_four_div_pi_mul_sq {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    PrawitzSmoothing.prawitzSinWeight u ≤ (4 / Real.pi) * (1 - u) ^ 2 := by
  set θ : ℝ := Real.pi * (1 - u)
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos (sub_pos.mpr hu.2)
  have hθ_le : θ ≤ Real.pi / 2 := by dsimp [θ]; nlinarith [Real.pi_pos, hu.1]
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  rw [prawitzSinWeight_eq_theta ⟨by linarith [hu.1], hu.2⟩]
  set c : ℝ := 4 / Real.pi ^ 2
  have hf_expand : Real.sin θ - θ * Real.cos θ ≤ c * θ ^ 2 * Real.sin θ := by
    rcases le_or_gt θ (14 / 10 : ℝ) with hθ14 | hθ14
    · obtain ⟨hsin_hi, hcos_lo, _, _⟩ := sin_cos_taylor_bounds hθ_pos.le
      have hc_gt : (4052 / 10000 : ℝ) ≤ c := by
        dsimp [c]; rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_pos,
          pi_lt_d4_rat]
      have hc_lt : c * θ ^ 2 ≤ 1 := by
        dsimp [c]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
      have h1 : (1 - c * θ ^ 2) * Real.sin θ ≤
          (1 - (4052 / 10000 : ℝ) * θ ^ 2) * (θ - θ ^ 3 / 6 + θ ^ 5 / 120) :=
        (mul_le_mul_of_nonneg_left hsin_hi (sub_nonneg.mpr hc_lt)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ])
            (by nlinarith [show θ ^ 2 ≤ 196 / 100 by nlinarith, hθ_pos.le, sq_nonneg θ]))
      have hid : θ * (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720) -
          (1 - (4052 / 10000 : ℝ) * θ ^ 2) * (θ - θ ^ 3 / 6 + θ ^ 5 / 120) =
          θ ^ 3 * ((539 / 7500 : ℝ) - (171 / 5000 : ℝ) * θ ^ 2 +
            (1789 / 900000 : ℝ) * θ ^ 4) := by ring
      have hpoly : 0 ≤ (539 / 7500 : ℝ) - (171 / 5000 : ℝ) * θ ^ 2 +
          (1789 / 900000 : ℝ) * θ ^ 4 := by
        nlinarith [show θ ^ 2 ≤ 196 / 100 by nlinarith, sq_nonneg (θ ^ 2)]
      linarith [hid, mul_le_mul_of_nonneg_left hcos_lo hθ_pos.le,
        mul_nonneg (pow_nonneg hθ_pos.le 3) hpoly]
    · set s : ℝ := Real.pi / 2 - θ
      have hs0 : 0 ≤ s := sub_nonneg.mpr hθ_le
      have hs_hi : s ≤ 171 / 1000 := by dsimp [s]; linarith [pi_lt_d6_rat]
      have hfac_eq : 1 - c * θ ^ 2 = (4 / Real.pi) * s - c * s ^ 2 := by
        dsimp [c, s]; field_simp [Real.pi_pos.ne']; ring
      have hfac_nn : 0 ≤ 1 - c * θ ^ 2 := by
        rw [show 1 - c * θ ^ 2 = (4 / Real.pi ^ 2) * s * (Real.pi - s) by
          dsimp [c, s]; field_simp [Real.pi_pos.ne']; ring]
        exact mul_nonneg (mul_nonneg (by positivity) hs0) (by linarith [pi_gt_d6_rat])
      have h1 : (1 - c * θ ^ 2) * Real.sin θ ≤ (4 / Real.pi) * s := by
        rw [show Real.sin θ = Real.cos s by
          rw [show θ = Real.pi / 2 - s by dsimp [s]; ring, Real.sin_pi_div_two_sub]]
        linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one s) hfac_nn,
          show 0 ≤ c * s ^ 2 by dsimp [c]; positivity]
      have h2 : s * (1 - (171 / 1000 : ℝ) ^ 2 / 6) ≤ Real.cos θ := by
        rw [show Real.cos θ = Real.sin s by
          rw [show θ = Real.pi / 2 - s by dsimp [s]; ring, Real.cos_pi_div_two_sub]]
        nlinarith [Real.sin_ge_sub_cube hs0, show s ^ 2 ≤ (171 / 1000 : ℝ) ^ 2 by nlinarith]
      have h3 : (14 / 10 : ℝ) * (1 - (171 / 1000 : ℝ) ^ 2 / 6) * s ≤ θ * Real.cos θ := by
        nlinarith [mul_le_mul (by linarith : (14 / 10 : ℝ) ≤ θ) h2
          (mul_nonneg hs0 (by norm_num)) hθ_pos.le]
      have h4 : (4 / Real.pi) ≤ 4 / (31415 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) pi_gt_d4_rat.le
      nlinarith
  exact (div_le_div_of_nonneg_right hf_expand (by positivity)).trans_eq
    (by dsimp [c]; rw [mul_div_mul_right _ _ hsin_pos.ne']; dsimp [θ]; field_simp [Real.pi_pos.ne'])

/-- Upper bound `prawitzSinWeight u ≤ (π / 2) * (1 - u)²` for `u ∈ [1 / 2, 1)`. -/
theorem prawitzSinWeight_le_half_pi_mul_sq {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    PrawitzSmoothing.prawitzSinWeight u ≤ (Real.pi / 2) * (1 - u) ^ 2 :=
  (prawitzSinWeight_le_four_div_pi_mul_sq hu).trans (mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ Real.pi_pos two_pos).mpr (by nlinarith [Real.pi_gt_three])) (sq_nonneg _))

/-- Upper bound `prawitzSinWeight u ≤ 1 / π` for `u ∈ [1 / 2, 1)`. -/
theorem prawitzSinWeight_le_inv_pi {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    PrawitzSmoothing.prawitzSinWeight u ≤ 1 / Real.pi :=
  (prawitzSinWeight_le_four_div_pi_mul_sq hu).trans ((mul_le_mul_of_nonneg_left
    (by nlinarith [hu.1, hu.2] : (1 - u) ^ 2 ≤ 1 / 4) (by positivity)).trans_eq (by ring))

private lemma norm_prawitzComplexWeight_tail_aux {u : ℝ} (a K : ℝ)
    (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (h1u : 1 - u ≤ a)
    (hconst : (4 / (31415 / 10000 : ℝ)) ^ 2 * a ^ 2 ≤ K ^ 2 - 1) (hK : 0 ≤ K) :
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ K * (1 - u) := by
  have hsin := prawitzSinWeight_le_four_div_pi_mul_sq hu
  have hsin_nn := (PrawitzSmoothing.prawitzSinWeight_pos ⟨by linarith [hu.1], hu.2⟩).le
  have h4pi_sq : (4 / Real.pi) ^ 2 * (1 - u) ^ 2 ≤ K ^ 2 - 1 := by
    have : (4 / Real.pi) ^ 2 * (1 - u) ^ 2 ≤ (4 / (31415 / 10000 : ℝ)) ^ 2 * a ^ 2 := by
      have hpi := pi_gt_d4_rat; gcongr; exact sub_nonneg.mpr hu.2.le
    linarith
  have hsq : ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2 ≤ (K * (1 - u)) ^ 2 :=
    calc ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2
        ≤ (1 - u) ^ 2 + ((4 / Real.pi) * (1 - u) ^ 2) ^ 2 := by
          linarith [prawitzComplexWeight_norm_sq u, pow_le_pow_left₀ hsin_nn hsin 2]
      _ = (1 - u) ^ 2 * (1 + (4 / Real.pi) ^ 2 * (1 - u) ^ 2) := by ring
      _ ≤ (1 - u) ^ 2 * (1 + (K ^ 2 - 1)) := by gcongr
      _ = (K * (1 - u)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hK (sub_nonneg.mpr hu.2.le))

/-- Tail modulus bound `‖prawitzComplexWeight u‖ ≤ (102 / 100) * (1 - u)` for
`u ∈ [85 / 100, 1)`. -/
theorem norm_prawitzComplexWeight_le_of_ge_85 {u : ℝ} (hu : u ∈ Set.Ico (85 / 100 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ (102 / 100 : ℝ) * (1 - u) :=
  norm_prawitzComplexWeight_tail_aux (15 / 100) (102 / 100) ⟨by linarith [hu.1], hu.2⟩
    (by linarith [hu.1]) (by norm_num) (by norm_num)

/-- Tail modulus bound `‖prawitzComplexWeight u‖ ≤ (12 / 10) * (1 - u)` for `u ∈ [1 / 2, 1)`. -/
theorem norm_prawitzComplexWeight_le_of_ge_half {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ (12 / 10 : ℝ) * (1 - u) :=
  norm_prawitzComplexWeight_tail_aux (1 / 2) (12 / 10) hu (by linarith [hu.1])
    (by norm_num) (by norm_num)

/-- Antitonicity of `prawitzSinWeight` on `(0, 1)`. -/
theorem antitoneOn_prawitzSinWeight :
    AntitoneOn PrawitzSmoothing.prawitzSinWeight (Set.Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun θ ↦ (Real.sin θ - θ * Real.cos θ) / (Real.pi * Real.sin θ)
  have hg_mono : MonotoneOn g (Set.Ioo (0 : ℝ) Real.pi) :=
    monotoneOn_of_deriv_nonneg (f := g) (convex_Ioo 0 Real.pi)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
        (mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)).ne')
      (DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦
        (mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi (interior_subset ht).1
          (interior_subset ht).2)).ne')
      fun θ hθ ↦ by
        have hθ' : θ ∈ Set.Ioo 0 Real.pi := interior_subset hθ
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
        have hnum : HasDerivAt (fun t ↦ Real.sin t - t * Real.cos t) (θ * Real.sin θ) θ :=
          ((Real.hasDerivAt_sin θ).sub ((hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ))).congr_deriv
            (by dsimp; ring)
        have hd := hnum.div ((Real.hasDerivAt_sin θ).const_mul Real.pi)
          (mul_pos Real.pi_pos hsin_pos).ne'
        change 0 ≤ deriv ((fun t ↦ Real.sin t - t * Real.cos t) / fun y ↦ Real.pi * Real.sin y) θ
        rw [hd.deriv, show θ * Real.sin θ * (Real.pi * Real.sin θ) -
            (Real.sin θ - θ * Real.cos θ) * (Real.pi * Real.cos θ) =
            Real.pi * (θ - Real.sin θ * Real.cos θ) by
          calc θ * Real.sin θ * (Real.pi * Real.sin θ) -
                (Real.sin θ - θ * Real.cos θ) * (Real.pi * Real.cos θ)
              = Real.pi * (θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - Real.sin θ * Real.cos θ) := by
                ring
            _ = Real.pi * (θ - Real.sin θ * Real.cos θ) := by
                rw [Real.sin_sq_add_cos_sq, mul_one]]
        have h2 := Real.sin_le (x := 2 * θ) (by linarith [hθ'.1])
        rw [Real.sin_two_mul] at h2
        exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
  intro u hu v hv huv
  rw [prawitzSinWeight_eq_theta hu, prawitzSinWeight_eq_theta hv]
  exact hg_mono ⟨mul_pos Real.pi_pos (sub_pos.mpr hv.2), by nlinarith [Real.pi_pos, hv.1]⟩
    ⟨mul_pos Real.pi_pos (sub_pos.mpr hu.2), by nlinarith [Real.pi_pos, hu.1]⟩
    (by nlinarith [Real.pi_pos, huv])

/-- Antitonicity of `u ↦ ‖prawitzComplexWeight u‖` on `(0, 1)`. -/
theorem antitoneOn_norm_prawitzComplexWeight :
    AntitoneOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hsq : ‖PrawitzSmoothing.prawitzComplexWeight v‖ ^ 2 ≤
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ ^ 2 := by
    rw [prawitzComplexWeight_norm_sq v, prawitzComplexWeight_norm_sq u]
    exact add_le_add (pow_le_pow_left₀ (by linarith [hv.2]) (by linarith) 2)
      (pow_le_pow_left₀ (PrawitzSmoothing.prawitzSinWeight_pos hv).le
        (antitoneOn_prawitzSinWeight hu hv huv) 2)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-! ### Part IIb: Sharp Modulus and Kernel Approximation Inequalities -/

private lemma pi_cube_div_45_ge : (689 / 1000 : ℝ) ≤ Real.pi ^ 3 / 45 := by
  have h := pi_gt_d6_rat; have h2 : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  nlinarith

private lemma pi_pow_five_div_500_ge : (612 / 1000 : ℝ) ≤ Real.pi ^ 5 / 500 := by
  have h := pi_gt_d6_rat; have h2 : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have h4 : (97409 / 1000 : ℝ) ≤ Real.pi ^ 4 := by nlinarith
  nlinarith

private lemma mul_prawitzSinWeight_mid_poly_le {u : ℝ} (hu_lo : 12 / 100 ≤ u)
    (hu_hi : u ≤ 43 / 100) :
    (31831 / 100000 : ℝ) - (1 - u) * ((104719 / 100000 : ℝ) * u ^ 2 +
      (689 / 1000 : ℝ) * u ^ 4 + (612 / 1000 : ℝ) * u ^ 6) ≤
      270643 / 1000000 - (350474 / 1000000 : ℝ) * (u - 6 / 25) -
        (3 / 10 : ℝ) * (u - 6 / 25) ^ 2 := by
  set t : ℝ := u - 6 / 25
  have ht_lo : -(12 / 100 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ 19 / 100 := by dsimp [t]; linarith
  have hid : (270643 / 1000000 - (350474 / 1000000 : ℝ) * t - (3 / 10 : ℝ) * t ^ 2) -
      ((31831 / 100000 : ℝ) - (1 - (6 / 25 + t)) *
        ((104719 / 100000 : ℝ) * (6 / 25 + t) ^ 2 + (689 / 1000 : ℝ) * (6 / 25 + t) ^ 4 +
          (612 / 1000 : ℝ) * (6 / 25 + t) ^ 6)) =
      (48198369 / 48828125000000 - (2715641 / 976562500000 : ℝ) * t + (1 / 100 : ℝ) * t ^ 2) +
        t ^ 2 * ((6105770017 / 39062500000 - 1 / 100 : ℝ) - (213898331 / 312500000 : ℝ) * t +
          (296431 / 3125000 : ℝ) * t ^ 2 - (342497 / 625000 : ℝ) * t ^ 3 -
          (2601 / 6250 : ℝ) * t ^ 4 - (153 / 250 : ℝ) * t ^ 5) := by ring
  have hinner : 0 ≤ (6105770017 / 39062500000 - 1 / 100 : ℝ) - (213898331 / 312500000 : ℝ) * t +
      (296431 / 3125000 : ℝ) * t ^ 2 - (342497 / 625000 : ℝ) * t ^ 3 -
      (2601 / 6250 : ℝ) * t ^ 4 - (153 / 250 : ℝ) * t ^ 5 := by
    rcases le_or_gt t 0 with ht0 | ht0
    · nlinarith [show t ^ 2 ≤ (12 / 100 : ℝ) ^ 2 by nlinarith, sq_nonneg t, sq_nonneg (t ^ 2)]
    · have ht2 : t ^ 2 ≤ (19 / 100 : ℝ) ^ 2 := by nlinarith
      have ht3 : t ^ 3 ≤ (19 / 100 : ℝ) ^ 3 := by nlinarith
      have ht4 : t ^ 4 ≤ (19 / 100 : ℝ) ^ 4 := by nlinarith
      nlinarith [show t ^ 5 ≤ (19 / 100 : ℝ) ^ 5 by nlinarith, sq_nonneg t]
  have htot := add_nonneg (by nlinarith [sq_nonneg (t - 139 / 1000000)] :
    0 ≤ (48198369 / 48828125000000 : ℝ) - (2715641 / 976562500000 : ℝ) * t +
      (1 / 100 : ℝ) * t ^ 2) (mul_nonneg (sq_nonneg t) hinner)
  rw [← hid] at htot; rw [show u = 6 / 25 + t by dsimp [t]; ring]; linarith

private lemma mul_norm_mid_quad_le {u : ℝ} (hu_lo : 12 / 100 ≤ u) (hu_hi : u ≤ 43 / 100) :
    u ^ 2 * (1 - u) ^ 2 + (270643 / 1000000 - (350474 / 1000000 : ℝ) * (u - 6 / 25) -
      (3 / 10 : ℝ) * (u - 6 / 25) ^ 2) ^ 2 ≤ (3264 / 10000 : ℝ) ^ 2 := by
  set t : ℝ := u - 6 / 25
  have ht_lo : -(12 / 100 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ 19 / 100 := by dsimp [t]; linarith
  have hid : (3264 / 10000 : ℝ) ^ 2 - ((6 / 25 + t) ^ 2 * (1 - (6 / 25 + t)) ^ 2 +
      (270643 / 1000000 - (350474 / 1000000 : ℝ) * t - (3 / 10 : ℝ) * t ^ 2) ^ 2) =
      (19566551 / 1000000000000 + (2667391 / 250000000000 : ℝ) * t + (1 / 100 : ℝ) * t ^ 2) +
        t ^ 2 * ((33488443831 / 250000000000 - 1 / 100 : ℝ) + (2074289 / 2500000 : ℝ) * t -
          (109 / 100 : ℝ) * t ^ 2) := by ring
  have hinner : 0 ≤ (33488443831 / 250000000000 - 1 / 100 : ℝ) + (2074289 / 2500000 : ℝ) * t -
      (109 / 100 : ℝ) * t ^ 2 := by rcases le_or_gt t 0 with ht0 | ht0 <;> nlinarith [sq_nonneg t]
  have htot := add_nonneg (by nlinarith [sq_nonneg (t + 5334782 / 10000000000)] :
    0 ≤ (19566551 / 1000000000000 : ℝ) + (2667391 / 250000000000 : ℝ) * t +
      (1 / 100 : ℝ) * t ^ 2) (mul_nonneg (sq_nonneg t) hinner)
  rw [← hid] at htot; rw [show u = 6 / 25 + t by dsimp [t]; ring]; linarith

/-- Sharp global upper bound `u * ‖prawitzComplexWeight u‖ ≤ 3264 / 10000` for `u ∈ (0, 1)`. -/
theorem mul_norm_prawitzComplexWeight_le_const {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ 3264 / 10000 := by
  have hsin_pos := PrawitzSmoothing.prawitzSinWeight_pos hu
  have hnorm_sq : (u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) ^ 2 =
      u ^ 2 * (1 - u) ^ 2 + (u * PrawitzSmoothing.prawitzSinWeight u) ^ 2 := by
    rw [mul_pow, prawitzComplexWeight_norm_sq]; ring
  rcases le_or_gt u (12 / 100 : ℝ) with hu12 | hu12
  · have h1 := mul_norm_prawitzComplexWeight_le_inv_pi_add_sq hu
    have h2 : 1 / Real.pi ≤ 1 / (3141592 / 1000000 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) pi_gt_d6_rat.le
    linarith [pow_le_pow_left₀ hu.1.le hu12 2]
  rcases le_or_gt (1 / 2 : ℝ) u with hu50 | hu50
  · exact (mul_le_mul_of_nonneg_left (norm_prawitzComplexWeight_le_of_ge_half ⟨hu50, hu.2⟩)
      hu.1.le).trans (by nlinarith [sq_nonneg (u - 1 / 2)])
  rcases le_or_gt (43 / 100 : ℝ) u with hu43 | hu43
  · have h1 := mul_prawitzSinWeight_le_inv_pi_sub hu
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    have hmono : (43 / 100 : ℝ) ^ 2 * (57 / 100 : ℝ) ≤ u ^ 2 * (1 - u) := by
      have hid : u ^ 2 * (1 - u) - (43 / 100 : ℝ) ^ 2 * (57 / 100 : ℝ) =
          (u - 43 / 100) * ((1 / 2 - u) * u + (7 / 100) * u + (43 / 100) * (57 / 100)) := by ring
      nlinarith [hid, mul_nonneg (by linarith : 0 ≤ u - 43 / 100)
        (by nlinarith [hu.1, hu50] : 0 ≤ (1 / 2 - u) * u + (7 / 100) * u + (43 / 100) * (57 / 100))]
    have hy_ub : u * PrawitzSmoothing.prawitzSinWeight u ≤ 208 / 1000 := by
      have : 1 / Real.pi ≤ 1 / (3141592 / 1000000 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) pi_gt_d6_rat.le
      nlinarith [pi_gt_d6_rat]
    have h1_sq := pow_le_pow_left₀ (mul_nonneg hu.1.le h1u)
      (by nlinarith [sq_nonneg (u - 1 / 2)] : u * (1 - u) ≤ 1 / 4) 2
    have h2_sq := pow_le_pow_left₀ (mul_nonneg hu.1.le hsin_pos.le) hy_ub 2
    have hc_sq : (1 / 4 : ℝ) ^ 2 + (208 / 1000 : ℝ) ^ 2 ≤ (3264 / 10000 : ℝ) ^ 2 := by norm_num
    exact le_of_sq_le_sq (by linarith [hc_sq]) (by norm_num)
  · set x : ℝ := Real.pi * u
    have hx_pos : 0 < x := mul_pos Real.pi_pos hu.1
    have hx_le : x ≤ 14 / 10 := by dsimp [x]; nlinarith [pi_lt_d4_rat]
    have hsin_pos' := Real.sin_pos_of_pos_of_lt_pi hx_pos (by nlinarith [Real.pi_pos, hu.2])
    obtain ⟨_, _, hsin_lo, hcos_hi⟩ := sin_cos_taylor_bounds hx_pos.le
    have hx2 : x ^ 2 ≤ 196 / 100 := by nlinarith
    have hfac_pos : 0 < 1 - x ^ 2 / 3 - x ^ 4 / 45 - x ^ 6 / 500 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have hcot_taylor : x * (Real.cos x / Real.sin x) ≤
        1 - x ^ 2 / 3 - x ^ 4 / 45 - x ^ 6 / 500 := by
      have hexp : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) *
            (1 - x ^ 2 / 3 - x ^ 4 / 45 - x ^ 6 / 500) -
          x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) =
          x ^ 7 * (11 / 94500 + (191 / 1008000) * x ^ 2 -
            (139 / 11340000) * x ^ 4 + (1 / 2520000) * x ^ 6) := by ring
      have hterm : 0 ≤ 11 / 94500 + (191 / 1008000) * x ^ 2 -
          (139 / 11340000) * x ^ 4 + (1 / 2520000) * x ^ 6 := by
        nlinarith [sq_nonneg x, pow_nonneg hx_pos.le 4, pow_nonneg hx_pos.le 6]
      rw [mul_div_assoc', div_le_iff₀ hsin_pos']
      exact (mul_le_mul_of_nonneg_left hcos_hi hx_pos.le).trans
        ((by nlinarith [hexp, hterm, pow_nonneg hx_pos.le 7] :
            x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ≤
            (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) *
              (1 - x ^ 2 / 3 - x ^ 4 / 45 - x ^ 6 / 500)).trans
          ((mul_le_mul_of_nonneg_right hsin_lo hfac_pos.le).trans_eq (by ring)))
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    have husw_pi : u * PrawitzSmoothing.prawitzSinWeight u ≤
        1 / Real.pi - (1 - u) * ((Real.pi / 3) * u ^ 2 + (Real.pi ^ 3 / 45) * u ^ 4 +
          (Real.pi ^ 5 / 500) * u ^ 6) := by
      rw [prawitzSinWeight_eq]
      calc u * ((1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi)
          = (1 - u) * ((x * (Real.cos x / Real.sin x)) / Real.pi) + u / Real.pi := by
              dsimp [x]; field_simp [Real.pi_pos.ne']
        _ ≤ (1 - u) * ((1 - x ^ 2 / 3 - x ^ 4 / 45 - x ^ 6 / 500) / Real.pi) + u / Real.pi := by
              gcongr
        _ = 1 / Real.pi - (1 - u) * ((Real.pi / 3) * u ^ 2 + (Real.pi ^ 3 / 45) * u ^ 4 +
              (Real.pi ^ 5 / 500) * u ^ 6) := by
              dsimp [x]; field_simp [Real.pi_pos.ne']; ring
    have husw_rat : u * PrawitzSmoothing.prawitzSinWeight u ≤
        (31831 / 100000 : ℝ) - (1 - u) * ((104719 / 100000 : ℝ) * u ^ 2 +
          (689 / 1000 : ℝ) * u ^ 4 + (612 / 1000 : ℝ) * u ^ 6) := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith [pi_gt_d6_rat] :
        (104719 / 100000 : ℝ) ≤ Real.pi / 3) (sq_nonneg u)
      have h2 := mul_le_mul_of_nonneg_right pi_cube_div_45_ge (pow_nonneg hu.1.le 4)
      have h3 := mul_le_mul_of_nonneg_right pi_pow_five_div_500_ge (pow_nonneg hu.1.le 6)
      exact husw_pi.trans (sub_le_sub (by rw [div_le_iff₀ Real.pi_pos]; linarith [pi_gt_d6_rat])
        (mul_le_mul_of_nonneg_left (by linarith) h1u))
    have hq_sq := pow_le_pow_left₀ (mul_nonneg hu.1.le hsin_pos.le)
      (husw_rat.trans (mul_prawitzSinWeight_mid_poly_le hu12.le hu43.le)) 2
    exact le_of_sq_le_sq (by linarith [hnorm_sq, hq_sq, mul_norm_mid_quad_le hu12.le hu43.le])
      (by norm_num)

private lemma one_div_sub_cot_le_div_three_add_cube_div_25 {x : ℝ}
    (hx0 : 0 < x) (hx_le : x ≤ 19 / 10) :
    1 / x - Real.cos x / Real.sin x ≤ x / 3 + x ^ 3 / 25 := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three])
  obtain ⟨hsin_hi, hcos_lo, hsin_lo, _⟩ := sin_cos_taylor_bounds hx0.le
  have hx2 : x ^ 2 ≤ 361 / 100 := by nlinarith
  have hsin_prod : 0 ≤ Real.sin x * (x ^ 2 / 3 + x ^ 4 / 25 - 1) + x * Real.cos x := by
    rcases le_or_gt (x ^ 2 / 3 + x ^ 4 / 25 - 1) 0 with hfac | hfac
    · have hexp : (x - x ^ 3 / 6 + x ^ 5 / 120) * (x ^ 2 / 3 + x ^ 4 / 25 - 1) +
          x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) =
          x ^ 5 * (4 / 225 - (19 / 3600) * x ^ 2 + (1 / 3000) * x ^ 4) := by ring
      have hpoly : 0 ≤ x ^ 5 * (4 / 225 - (19 / 3600) * x ^ 2 + (1 / 3000) * x ^ 4) :=
        mul_nonneg (pow_nonneg hx0.le 5) (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])
      linarith [hexp, mul_le_mul_of_nonpos_right hsin_hi hfac,
        mul_le_mul_of_nonneg_left hcos_lo hx0.le]
    · have hexp : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) * (x ^ 2 / 3 + x ^ 4 / 25 - 1) +
          x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) =
          x ^ 5 * ((4 / 225 - (1 / 126000 : ℝ) * x ^ 6) -
            x ^ 2 * (8 / 1575 - (101 / 378000 : ℝ) * x ^ 2)) := by ring
      have hx6 : x ^ 6 ≤ (361 / 100 : ℝ) ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
      have hdiff_id : (361 / 100 : ℝ) * (8 / 1575 - (101 / 378000 : ℝ) * (361 / 100)) -
          x ^ 2 * (8 / 1575 - (101 / 378000 : ℝ) * x ^ 2) =
          (361 / 100 - x ^ 2) * (8 / 1575 - (101 / 378000 : ℝ) * (x ^ 2 + 361 / 100)) := by ring
      have hpos2 : 0 ≤ 8 / 1575 - (101 / 378000 : ℝ) * (x ^ 2 + 361 / 100) := by nlinarith
      have hsub_ub : x ^ 2 * (8 / 1575 - (101 / 378000 : ℝ) * x ^ 2) ≤
          (361 / 100 : ℝ) * (8 / 1575 - (101 / 378000 : ℝ) * (361 / 100)) := by
        nlinarith [hdiff_id, mul_nonneg (by linarith : 0 ≤ 361 / 100 - x ^ 2) hpos2]
      have hpoly : 0 ≤ x ^ 5 * ((4 / 225 - (1 / 126000 : ℝ) * x ^ 6) -
          x ^ 2 * (8 / 1575 - (101 / 378000 : ℝ) * x ^ 2)) :=
        mul_nonneg (pow_nonneg hx0.le 5) (by linarith)
      linarith [hexp, mul_le_mul_of_nonneg_right hsin_lo hfac.le,
        mul_le_mul_of_nonneg_left hcos_lo hx0.le]
  have hdiff : x / 3 + x ^ 3 / 25 - (1 / x - Real.cos x / Real.sin x) =
      (Real.sin x * (x ^ 2 / 3 + x ^ 4 / 25 - 1) + x * Real.cos x) / (x * Real.sin x) := by
    field_simp [hx0.ne', hsin_pos.ne']; ring
  linarith [div_nonneg hsin_prod (mul_pos hx0 hsin_pos).le]

private lemma pi_sq_div_three_poly_nonneg {u : ℝ} (hu60 : 6 / 10 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ Real.pi ^ 2 / 3 * u - (1 + u + u ^ 2) := by
  have hpi2 : (986 / 100 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [pi_gt_d6_rat]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ u - 6 / 10),
    show 0 ≤ u by linarith]

private lemma one_sub_mul_inv_sub_cot_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - u) * (1 / (Real.pi * u) - Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) ≤
      (Real.pi / 3) * u * (1 - u) + u ^ 2 / Real.pi := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  rcases le_or_gt u (6 / 10 : ℝ) with hu60 | hu60
  · have hpiu_le : Real.pi * u ≤ 19 / 10 :=
      (mul_le_mul pi_lt_d6_rat.le hu60 hu.1.le (by positivity)).trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left
      (one_div_sub_cot_le_div_three_add_cube_div_25 (mul_pos Real.pi_pos hu.1) hpiu_le) h1u
    have hpi4 : Real.pi ^ 4 ≤ 98 := by
      have : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [Real.pi_pos, pi_lt_d6_rat]
      nlinarith
    have hu1u : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hrem : (1 - u) * ((Real.pi * u) ^ 3 / 25) ≤ u ^ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos, show (1 - u) * ((Real.pi * u) ^ 3 / 25) * Real.pi =
          u ^ 2 * ((Real.pi ^ 4 / 25) * (u * (1 - u))) by ring]
      nlinarith [sq_nonneg u, mul_le_mul (by linarith : Real.pi ^ 4 / 25 ≤ 98 / 25) hu1u
        (mul_nonneg hu.1.le h1u) (by positivity)]
    linarith [hmul, hrem]
  · set θ : ℝ := Real.pi * (1 - u)
    have hcot := cot_le_inv_sub_div_three
      ⟨mul_pos Real.pi_pos (sub_pos.mpr hu.2), by nlinarith [Real.pi_pos, hu.1]⟩
    have hcot_eq : -Real.cos (Real.pi * u) / Real.sin (Real.pi * u) = Real.cos θ / Real.sin θ := by
      rw [show Real.pi * u = Real.pi - θ by dsimp [θ]; ring, Real.cos_pi_sub, Real.sin_pi_sub]; ring
    have h_ub : (1 - u) * (1 / (Real.pi * u) - Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) ≤
        (1 - u) / (Real.pi * u) + 1 / Real.pi - (Real.pi / 3) * (1 - u) ^ 2 := by
      rw [show 1 / (Real.pi * u) - Real.cos (Real.pi * u) / Real.sin (Real.pi * u) =
          1 / (Real.pi * u) + Real.cos θ / Real.sin θ by rw [← hcot_eq]; ring]
      calc (1 - u) * (1 / (Real.pi * u) + Real.cos θ / Real.sin θ)
          ≤ (1 - u) * (1 / (Real.pi * u) + (1 / θ - θ / 3)) := by gcongr
        _ = (1 - u) / (Real.pi * u) + 1 / Real.pi - (Real.pi / 3) * (1 - u) ^ 2 := by
            dsimp [θ]; field_simp [Real.pi_pos.ne', hu.1.ne', (sub_pos.mpr hu.2).ne']; ring
    have h_diff : (Real.pi / 3) * u * (1 - u) + u ^ 2 / Real.pi -
        ((1 - u) / (Real.pi * u) + 1 / Real.pi - (Real.pi / 3) * (1 - u) ^ 2) =
        (1 - u) * (Real.pi ^ 2 / 3 * u - (1 + u + u ^ 2)) / (Real.pi * u) := by
      field_simp [Real.pi_pos.ne', hu.1.ne']; ring
    linarith [h_ub, div_nonneg (mul_nonneg h1u (pi_sq_div_three_poly_nonneg hu60.le hu.2.le))
      (mul_pos Real.pi_pos hu.1).le]

private lemma norm_prawitzComplexWeight_sub_I_div_sq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ^ 2 ≤
      (1 - u) ^ 2 +
        ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2 := by
  have him_eq : PrawitzSmoothing.prawitzSinWeight u - 1 / (Real.pi * u) =
      -((1 - u) * (1 / (Real.pi * u) - Real.cos (Real.pi * u) / Real.sin (Real.pi * u))) := by
    rw [prawitzSinWeight_eq]; field_simp [Real.pi_pos.ne', hu.1.ne']; ring
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have him_nn : 0 ≤
      (1 - u) * (1 / (Real.pi * u) - Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) := by
    have hcot := cot_le_inv_sub_div_three
      ⟨mul_pos Real.pi_pos hu.1, mul_lt_of_lt_one_right Real.pi_pos hu.2⟩
    exact mul_nonneg h1u (by linarith [mul_pos Real.pi_pos hu.1])
  have hnorm_sq :
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ^ 2 =
        (1 - u) ^ 2 + (PrawitzSmoothing.prawitzSinWeight u - 1 / (Real.pi * u)) ^ 2 := by
    rw [show PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ) =
        ((1 - u : ℝ) : ℂ) + Complex.I *
          ((PrawitzSmoothing.prawitzSinWeight u - 1 / (Real.pi * u) : ℝ) : ℂ) by
      rw [prawitzComplexWeight_eq, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm Complex.I _]
      push_cast; ring, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    ring
  have him_pi : (Real.pi / 3) * u * (1 - u) + u ^ 2 / Real.pi ≤
      (31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ) := by
    have h1 : (Real.pi / 3) * u * (1 - u) ≤ (31416 / 10000 / 3 : ℝ) * u * (1 - u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right pi_lt_d4_rat.le (by norm_num)) hu.1.le) h1u
    have h2 : u ^ 2 / Real.pi ≤ u ^ 2 / (31415 / 10000 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) pi_gt_d4_rat.le
    linarith
  have him_sq : (PrawitzSmoothing.prawitzSinWeight u - 1 / (Real.pi * u)) ^ 2 ≤
      ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2 := by
    rw [him_eq, neg_sq]
    exact pow_le_pow_left₀ him_nn ((one_sub_mul_inv_sub_cot_le hu).trans him_pi) 2
  linarith [hnorm_sq, him_sq]

/-- Sharp quadratic upper bound on `‖prawitzComplexWeight u - I / (π u)‖` for `u ∈ (0, 1)`:
`‖prawitzComplexWeight u - I / (π u)‖ ≤ 1 - u + (55 / 100) * u²`. -/
theorem norm_prawitzComplexWeight_sub_I_div_le_quad {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤
      1 - u + (55 / 100 : ℝ) * u ^ 2 := by
  have h1 := norm_prawitzComplexWeight_sub_I_div_sq hu
  have hid : (1 - u + (55 / 100 : ℝ) * u ^ 2) ^ 2 - ((1 - u) ^ 2 +
      ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2) =
      u ^ 2 * ((5269 / 1562500 : ℝ) + (1046923999 / 2454296875 : ℝ) * u -
        (56442693057611 / 246725556250000 : ℝ) * u ^ 2) := by ring
  have hpoly : 0 ≤ (1 - u + (55 / 100 : ℝ) * u ^ 2) ^ 2 - ((1 - u) ^ 2 +
      ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2) := by
    rw [hid]; exact mul_nonneg (sq_nonneg u) (by nlinarith [hu.1, hu.2])
  exact le_of_sq_le_sq (by linarith) (by linarith [hu.2, sq_nonneg u])

/-- Sharp linear upper bound on `‖prawitzComplexWeight u - I / (π u)‖` for `u ∈ (0, 1)`:
`‖prawitzComplexWeight u - I / (π u)‖ ≤ 1 - (68 / 100) * u`. -/
theorem norm_prawitzComplexWeight_sub_I_div_le_lin {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤
      1 - (68 / 100 : ℝ) * u := by
  have h1 := norm_prawitzComplexWeight_sub_I_div_sq hu
  set v : ℝ := 1 - u
  have hv_pos : 0 < v := sub_pos.mpr hu.2
  have hid : (1 - (68 / 100 : ℝ) * u) ^ 2 - ((1 - u) ^ 2 +
      ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2) =
      u * ((26469696 / 24672555625 : ℝ) + v * ((4315071904 / 24672555625 : ℝ) -
        (4147058455809 / 61681389062500 : ℝ) * v +
        (32769293455809 / 61681389062500 : ℝ) * v ^ 2)) := by
    rw [show u = 1 - v by dsimp [v]; ring]; ring
  have hpoly : 0 ≤ (1 - (68 / 100 : ℝ) * u) ^ 2 - ((1 - u) ^ 2 +
      ((31416 / 10000 / 3 : ℝ) * u * (1 - u) + u ^ 2 / (31415 / 10000 : ℝ)) ^ 2) := by
    rw [hid]; exact mul_nonneg hu.1.le (add_nonneg (by norm_num)
      (mul_nonneg hv_pos.le (by nlinarith [sq_nonneg v])))
  exact le_of_sq_le_sq (by linarith) (by linarith [hu.2])

/-- Uniform bound `‖prawitzComplexWeight u - I / (π u)‖ ≤ 1` for `u ∈ (0, 1)`. -/
theorem norm_prawitzComplexWeight_sub_I_div_le_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ ≤ 1 := by
  linarith [norm_prawitzComplexWeight_sub_I_div_le_lin hu, hu.1]

/-! ### Part III: Exact Gaussian Fourier Inversion -/

private lemma integrable_exp_neg_half_sq : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (Eventually.of_forall fun t ↦ by dsimp only; rw [show -(1 / 2 : ℝ) * t ^ 2 =
      -(t ^ 2 / 2) by ring])

private lemma integrableOn_sin_mul_div_exp (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)))
      (Set.Ioi (0 : ℝ)) := by
  refine (integrable_exp_neg_half_sq.const_mul |x|).integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ht]; ring))
    (Real.exp_pos _).le

/-- **Exact Fourier inversion formula for the standard normal CDF**: for every `x : ℝ`,
`cdf (gaussianReal 0 1) x =
  1 / 2 + (1 / π) * ∫ t in Set.Ioi 0, (sin (t * x) / t) * exp (-t² / 2)`. -/
theorem cdf_gaussianReal_zero_one_eq_half_add_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x =
      1 / 2 + (1 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ (Real.sin (t * s) / t) * Real.exp (-(t ^ 2 / 2))
  let F' : ℝ → ℝ → ℝ := fun s t ↦ Real.cos (t * s) * Real.exp (-(t ^ 2 / 2))
  let g : ℝ → ℝ := fun s ↦ 1 / 2 + (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F s t
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g ((1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F' s t) s := by
    intro s
    have hdom : ∀ᵐ t ∂μ, ∀ s' ∈ Set.univ, ‖F' s' t‖ ≤ Real.exp (-(t ^ 2 / 2)) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t _ s' _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hderiv_pt : ∀ᵐ t ∂μ, ∀ s' ∈ Set.univ, HasDerivAt (fun u ↦ F u t) (F' s' t) s' :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht s' _ ↦ by
        have ht_pos : 0 < t := ht
        exact ((((Real.hasDerivAt_sin (t * s')).comp s'
          (by simpa using (hasDerivAt_id s').const_mul t)).div_const t).mul_const
          (Real.exp (-(t ^ 2 / 2)))).congr_deriv (by dsimp [F']; field_simp [ht_pos.ne'])
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := μ)
      Filter.univ_mem
      (Eventually.of_forall fun s' ↦ Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
      (integrableOn_sin_mul_div_exp s)
      (Measurable.aestronglyMeasurable (by dsimp [F']; fun_prop)) hdom
      integrable_exp_neg_half_sq.integrableOn hderiv_pt).2
    exact (hpar.const_mul (1 / Real.pi)).const_add (1 / 2 : ℝ)
  have hcos_eval : ∀ s : ℝ, (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F' s t =
      gaussianPDFReal 0 1 s := fun s ↦ by
    have hint_all : Integrable (fun t : ℝ ↦ Real.cos (t * s) * Real.exp (-(t ^ 2 / 2))) :=
      integrable_exp_neg_half_sq.mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hhalf_eq :
        ∫ t : ℝ, Real.cos (t * s) * Real.exp (-(t ^ 2 / 2)) =
          2 * ∫ t in Set.Ioi (0 : ℝ), F' s t := by
      have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all
      have hneg_part : ∫ t in Set.Iic (0 : ℝ), Real.cos (t * s) * Real.exp (-(t ^ 2 / 2)) =
          ∫ t in Set.Ioi (0 : ℝ), F' s t := by
        rw [integral_Iic_eq_integral_Iio,
          show Set.Iio (0 : ℝ) = (Homeomorph.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ) by ext t; simp,
          setIntegral_congr_fun ((Homeomorph.neg ℝ).measurable measurableSet_Ioi)
            (g := fun t ↦ F' s ((Homeomorph.neg ℝ) t)) fun t _ ↦ by dsimp [F']; simp [Real.cos_neg],
          ← (Homeomorph.neg ℝ).measurableEmbedding.setIntegral_map,
          show Measure.map (Homeomorph.neg ℝ) (volume : Measure ℝ) = volume by
            simp [Measure.map_neg_eq_self]]
      rw [show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext t; simp, hneg_part] at hsplit
      dsimp [F'] at hsplit ⊢; linarith
    have hcf : (charFun (gaussianReal 0 1) s).re = Real.exp (-(s ^ 2 / 2)) := by
      rw [charFun_gaussianReal, show (s : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
          (((1 : ℝ≥0) : ℝ) : ℂ) * (s : ℂ) ^ 2 / 2 = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_ofReal_re]
    have hcf_int : (charFun (gaussianReal 0 1) s).re =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, Real.cos (t * s) * Real.exp (-(t ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero]
      have hint_c : Integrable (fun t : ℝ ↦
          gaussianPDFReal 0 1 t • Complex.exp (((s * t : ℝ) : ℂ) * Complex.I)) :=
        (integrable_exp_neg_half_sq.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
          ((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.smul
            (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by
            rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
              Complex.norm_exp_ofReal_mul_I, mul_one, gaussianPDFReal_def]
            simp [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring])
      rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) =
          fun t : ℝ ↦ gaussianPDFReal 0 1 t • Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) by
          ext t; simp [Complex.ofReal_mul],
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c,
        show (fun t : ℝ ↦ Complex.reCLM
          (gaussianPDFReal 0 1 t • Complex.exp (((s * t : ℝ) : ℂ) * Complex.I))) =
          fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.cos (t * s) * Real.exp (-(t ^ 2 / 2))) by
          ext t; rw [Complex.reCLM_apply, Complex.smul_re, Complex.exp_ofReal_mul_I_re,
            gaussianPDFReal_def]
          simp [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, mul_comm s t]; ring,
        integral_const_mul]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), F' s t =
        (Real.sqrt (2 * Real.pi) / 2) * Real.exp (-(s ^ 2 / 2)) := by
      have h1 := congrArg (fun z ↦ Real.sqrt (2 * Real.pi) * z)
        (show (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ∫ t in Set.Ioi (0 : ℝ), F' s t) =
          Real.exp (-(s ^ 2 / 2)) by rw [← hhalf_eq, ← hcf_int, hcf])
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h1; linarith
    rw [hIoi_eq, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring]
    have hpi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    field_simp [Real.pi_pos.ne', hsqrt_pos.ne']; rw [mul_comm, hpi_sq]
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ g s - cdf (gaussianReal 0 1) s) := fun s ↦
    ((hg_deriv s).sub
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s)).differentiableAt
  have hderiv0 : ∀ s : ℝ, deriv (fun u : ℝ ↦ g u - cdf (gaussianReal 0 1) u) s = 0 := fun s ↦ by
    have hd := (hg_deriv s).sub (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s)
    rw [show (fun u : ℝ ↦ g u - cdf (gaussianReal 0 1) u) = g - cdf (gaussianReal 0 1) from rfl,
      hd.deriv, hcos_eval s, sub_self]
  have heq0 : g 0 - cdf (gaussianReal 0 1) 0 = 0 := by
    simp [g, F, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv0 x 0
  dsimp only [g] at hconst heq0; linarith

/-! ### Part IV: Sharp Split Gaussian Prawitz Smoothing -/

private lemma measurable_prawitzComplexWeight :
    Measurable PrawitzSmoothing.prawitzComplexWeight := by
  rw [show PrawitzSmoothing.prawitzComplexWeight = fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) + Complex.I *
      (((1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi : ℝ) : ℂ) from
    funext fun u ↦ by rw [prawitzComplexWeight_eq, prawitzSinWeight_eq]]
  fun_prop

private lemma continuousOn_prawitzComplexWeight :
    ContinuousOn PrawitzSmoothing.prawitzComplexWeight (Set.Ioo (0 : ℝ) 1) := by
  have h_sin : ContinuousOn PrawitzSmoothing.prawitzSinWeight (Set.Ioo (0 : ℝ) 1) := by
    rw [show PrawitzSmoothing.prawitzSinWeight = fun u : ℝ ↦
        (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi from
      funext prawitzSinWeight_eq]
    refine ContinuousOn.add (ContinuousOn.mul (continuous_const.sub continuous_id).continuousOn
      (ContinuousOn.div (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn fun u hu ↦
          (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
            (by nlinarith [Real.pi_pos, hu.2])).ne')) continuousOn_const
  rw [show PrawitzSmoothing.prawitzComplexWeight = fun u : ℝ ↦
      ((1 - u : ℝ) : ℂ) + Complex.I * (PrawitzSmoothing.prawitzSinWeight u : ℂ) from
    funext prawitzComplexWeight_eq]
  exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h_sin))

private lemma norm_exp_neg_I_mul (r : ℝ) :
    ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_half_sq_complex (r : ℝ) :
    ‖Complex.exp (-((r : ℂ) ^ 2 / 2))‖ = Real.exp (-(r ^ 2 / 2)) := by
  rw [show Complex.exp (-((r : ℂ) ^ 2 / 2)) = ((Real.exp (-(r ^ 2 / 2)) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Integrability of `u ↦ ‖prawitzComplexWeight u‖ * ‖φ_ν(T u) - exp(-(T u)²/2)‖` on `(0, u₀)`. -/
theorem integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable (fun y : ℝ ↦ |y|) ν)
    (T : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn
      (fun u : ℝ ↦
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖)
      (Set.Ioo (0 : ℝ) u₀) := by
  have hgauss_int : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  exact ((PrawitzSmoothing.integrableOn_norm_prawitzComplexWeight_mul_charFun_sub hν hgauss_int
    T).congr_fun (fun u _ ↦ by simp_rw [charFun_gaussianReal]; congr 4; push_cast; ring)
    measurableSet_Ioo).mono_set (Set.Ioo_subset_Ioo_right hu₀.2)

/-- Integrability of `u ↦ ‖prawitzComplexWeight u‖ * ‖φ_ν(T u)‖` on `(u₀, 1)`. -/
theorem integrableOn_norm_prawitzComplexWeight_mul_norm_charFun
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (T : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn
      (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖)
      (Set.Ioo u₀ 1) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo u₀ 1)) := ⟨by simp⟩
  have hmeas : Measurable
      (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖) :=
    measurable_prawitzComplexWeight.norm.mul (continuous_norm.measurable.comp
      (stronglyMeasurable_charFun.measurable.comp (measurable_const.mul measurable_id)))
  refine (integrable_const ((1 + 1 / Real.pi) / u₀)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
  exact (mul_le_mul (((le_div_iff₀' hu_Ioo.1).mpr
    (PrawitzSmoothing.mul_norm_prawitzComplexWeight_le hu_Ioo)).trans
    (div_le_div_of_nonneg_left (add_nonneg zero_le_one (one_div_nonneg.mpr Real.pi_pos.le))
      hu₀.1 hu.1.le)) (norm_charFun_le_one _) (norm_nonneg _)
    (div_nonneg (add_nonneg zero_le_one (one_div_nonneg.mpr Real.pi_pos.le)) hu₀.1.le)).trans_eq
    (mul_one _)

/-- Integrability of `u ↦ ‖prawitzComplexWeight u - I / (π u)‖ * exp(-((T u)² / 2))`
on `(0, u₀)`. -/
theorem integrableOn_norm_prawitzComplexWeight_sub_I_div_mul_exp
    (T : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IntegrableOn
      (fun u : ℝ ↦
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2)))
      (Set.Ioo (0 : ℝ) u₀) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) u₀)) := ⟨by simp⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_prawitzComplexWeight.sub (measurable_const.div (Complex.measurable_ofReal.comp
      (measurable_const.mul measurable_id)))).norm.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  linarith [mul_le_mul (norm_prawitzComplexWeight_sub_I_div_le_one ⟨hu.1, hu.2.trans_le hu₀.2⟩)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg (T * u)) zero_le_two)))
    (Real.exp_pos _).le zero_le_one]

/-- Integrability of `u ↦ (1 / (π u)) * exp(-((T u)² / 2))` on `(u₀, ∞)`. -/
theorem integrableOn_inv_mul_exp_Ioi {T : ℝ} (hT : 0 < T) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ ↦ (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)))
      (Set.Ioi u₀) := by
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < T ^ 2 / 2)).const_mul
    (1 / (Real.pi * u₀))).integrableOn.congr_fun
    (g := fun u ↦ (1 / (Real.pi * u₀)) * Real.exp (-((T * u) ^ 2 / 2)))
    (fun u _ ↦ by dsimp only; rw [show -(T ^ 2 / 2) * u ^ 2 = -((T * u) ^ 2 / 2) by ring])
    measurableSet_Ioi).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.mpr
    (mul_nonneg Real.pi_pos.le (hu₀.trans hu).le)) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (mul_pos Real.pi_pos hu₀)
    (mul_le_mul_of_nonneg_left hu.le Real.pi_pos.le)) (Real.exp_pos _).le

private lemma prawitz_split_gaussian_re {T u x : ℝ} (hu_ne : u ≠ 0) :
    ((Complex.I / ((Real.pi * u : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))).re =
      (1 / (Real.pi * u)) * Real.sin (T * u * x) * Real.exp (-((T * u) ^ 2 / 2)) := by
  rw [show Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2)) =
        ((Real.exp (-((T * u) ^ 2 / 2)) : ℝ) : ℂ) by push_cast; ring,
    show Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) =
        ((Real.cos (T * u * x) : ℝ) : ℂ) - Complex.I * ((Real.sin (T * u * x) : ℝ) : ℂ) by
      rw [show -(Complex.I * ((T * u * x : ℝ) : ℂ)) = ((-(T * u * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg, mul_comm]]
  set cs := Real.cos (T * u * x); set sn := Real.sin (T * u * x)
  set ex := Real.exp (-((T * u) ^ 2 / 2))
  rw [show (Complex.I / ((Real.pi * u : ℝ) : ℂ)) * (((cs : ℝ) : ℂ) -
      Complex.I * ((sn : ℝ) : ℂ)) * ((ex : ℝ) : ℂ) =
      ((sn * ex / (Real.pi * u) : ℝ) : ℂ) +
        Complex.I * ((cs * ex / (Real.pi * u) : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr hu_ne]
    calc Complex.I * (↑cs - Complex.I * ↑sn) * ↑ex
        = Complex.I * ↑cs * ↑ex - (Complex.I * Complex.I) * ↑sn * ↑ex := by ring
      _ = ↑ex * (↑sn + Complex.I * ↑cs) := by rw [Complex.I_mul_I]; ring]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  dsimp [sn, ex]; ring

private lemma integrableOn_prawitz_weighted_dir {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) (T x : ℝ) (s : ℝ → ℂ)
    (hs_cont : ContinuousOn s (Set.Ioo (0 : ℝ) 1))
    (hs_re : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (s u).re = 1 - u)
    (hs_norm : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖s u‖ = ‖PrawitzSmoothing.prawitzComplexWeight u‖) :
    IntegrableOn
      (fun u : ℝ ↦
        (s u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun ν (T * u)).re)
      (Set.Ioo (0 : ℝ) 1) := by
  let e : ℝ → ℂ := fun u ↦ Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))
  let φ : ℝ → ℂ := fun u ↦ charFun ν (T * u)
  have hcont_cf : Continuous (charFun ν) := by
    change Continuous fun t : ℝ ↦ charFun ν t; simp only [charFun_apply]
    exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun t ↦ by fun_prop)
      (fun t ↦ Eventually.of_forall fun y ↦ by simp [Complex.norm_exp])
      (integrable_const 1) (Eventually.of_forall fun y ↦ by fun_prop)
  refine (integrableOn_const (C := 1 + (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|))
    (by simp)).mono' ((Complex.continuous_re.comp_continuousOn
      ((hs_cont.mul (by dsimp [e]; fun_prop : Continuous e).continuousOn).mul
        (hcont_cf.comp (continuous_const.mul continuous_id)).continuousOn)).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, show s u * e u * φ u = s u + s u * (e u * φ u - 1) by ring, Complex.add_re]
  have h1 : |(s u).re| ≤ 1 := by
    rw [hs_re u hu, abs_of_pos (by linarith [hu.2])]; linarith [hu.1]
  have he_sub : ‖e u - 1‖ ≤ |T * x| * u := by
    rw [show e u = Complex.exp (Complex.I * ((-(T * x * u) : ℝ) : ℂ)) by
      dsimp [e]; congr 1; push_cast; ring]
    simpa [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hu.1] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(T * x * u))
  have h3 : ‖e u * φ u - 1‖ ≤ u * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|) := by
    rw [show e u * φ u - 1 = e u * (φ u - 1) + (e u - 1) by ring]
    calc ‖e u * (φ u - 1) + (e u - 1)‖ ≤ ‖e u * (φ u - 1)‖ + ‖e u - 1‖ := norm_add_le _ _
      _ = ‖φ u - 1‖ + ‖e u - 1‖ := by rw [norm_mul, norm_exp_neg_I_mul, one_mul]
      _ ≤ u * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|) := by
          linarith [PrawitzSmoothing.norm_charFun_sub_one_le hν (T * u),
            show |T * u| * (∫ y : ℝ, |y| ∂ν) + |T * x| * u =
              u * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|) by rw [abs_mul, abs_of_pos hu.1]; ring]
  have hC_nn : 0 ≤ |T| * (∫ y : ℝ, |y| ∂ν) + |T * x| :=
    add_nonneg (mul_nonneg (abs_nonneg _) (integral_nonneg fun y ↦ abs_nonneg y)) (abs_nonneg _)
  have h4 : |(s u * (e u * φ u - 1)).re| ≤
      (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|) :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]
      have hm := PrawitzSmoothing.mul_norm_prawitzComplexWeight_le hu
      exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans
        ((by rw [hs_norm u hu]; ring : ‖s u‖ * (u * (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|)) =
          (u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) *
            (|T| * (∫ y : ℝ, |y| ∂ν) + |T * x|)).trans_le (mul_le_mul_of_nonneg_right hm hC_nn)))
  exact (abs_add_le _ _).trans (add_le_add h1 h4)

private lemma prawitz_split_dir_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) (T : ℝ) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) (x : ℝ) (s c : ℝ → ℂ)
    (hs_int : IntegrableOn (fun u : ℝ ↦
        (s u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun ν (T * u)).re)
      (Set.Ioo (0 : ℝ) 1))
    (hc_int : IntegrableOn (fun u : ℝ ↦
        (c u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))).re)
      (Set.Ioo (0 : ℝ) u₀))
    (hsn : ∀ u : ℝ, ‖s u‖ = ‖PrawitzSmoothing.prawitzComplexWeight u‖)
    (hdiff_norm : ∀ u : ℝ, ‖s u - c u‖ =
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖) :
    (∫ u in Set.Ioo (0 : ℝ) 1,
        (s u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun ν (T * u)).re) -
      (∫ u in Set.Ioo (0 : ℝ) u₀,
        (c u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))).re) ≤
      (∫ u in Set.Ioo (0 : ℝ) u₀, ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖) +
      (∫ u in Set.Ioo u₀ 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖) +
      (∫ u in Set.Ioo (0 : ℝ) u₀,
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2))) := by
  let e : ℝ → ℂ := fun u ↦ Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))
  let g_cf : ℝ → ℂ := fun u ↦ Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))
  let φ : ℝ → ℂ := fun u ↦ charFun ν (T * u)
  have hsplit : ∫ u in Set.Ioo (0 : ℝ) 1, (s u * e u * φ u).re =
      (∫ u in Set.Ioo (0 : ℝ) u₀, (s u * e u * φ u).re) +
        (∫ u in Set.Ioo u₀ 1, (s u * e u * φ u).re) := by
    rw [← show Set.Ioo (0 : ℝ) u₀ ∪ Set.Ico u₀ 1 = Set.Ioo (0 : ℝ) 1 by
        ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, h2.trans_le hu₀.2⟩,
          ⟨hu₀.1.trans_le h1, h2⟩], fun ⟨h1, h2⟩ ↦ (lt_or_ge u u₀).imp (fun h ↦ ⟨h1, h⟩)
          (fun h ↦ ⟨h, h2⟩)⟩,
      setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ico (hs_int.mono_set (Set.Ioo_subset_Ioo_right hu₀.2))
        (hs_int.mono_set fun u hu ↦ ⟨hu₀.1.trans_le hu.1, hu.2⟩), integral_Ico_eq_integral_Ioo]
  have hint_t1 := integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp hν T hu₀
  have hint_t3 := integrableOn_norm_prawitzComplexWeight_sub_I_div_mul_exp T hu₀
  have h_lo_diff :
      (∫ u in Set.Ioo (0 : ℝ) u₀, (s u * e u * φ u).re) -
        (∫ u in Set.Ioo (0 : ℝ) u₀, (c u * e u * g_cf u).re) ≤
        (∫ u in Set.Ioo (0 : ℝ) u₀, ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖φ u - g_cf u‖) +
        (∫ u in Set.Ioo (0 : ℝ) u₀,
          ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
            Real.exp (-((T * u) ^ 2 / 2))) := by
    rw [← integral_sub (hs_int.mono_set (Set.Ioo_subset_Ioo_right hu₀.2)) hc_int,
      ← integral_add hint_t1 hint_t3]
    refine setIntegral_mono_on ((hs_int.mono_set (Set.Ioo_subset_Ioo_right hu₀.2)).sub hc_int)
      (hint_t1.add hint_t3) measurableSet_Ioo fun u _ ↦ ?_
    rw [← Complex.sub_re, show s u * e u * φ u - c u * e u * g_cf u =
        (s u * (φ u - g_cf u) + (s u - c u) * g_cf u) * e u by ring]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_exp_neg_I_mul, mul_one]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_mul, norm_mul, hsn u, hdiff_norm u, norm_exp_neg_half_sq_complex])
  have h_hi : ∫ u in Set.Ioo u₀ 1, (s u * e u * φ u).re ≤
      ∫ u in Set.Ioo u₀ 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖φ u‖ :=
    setIntegral_mono_on (hs_int.mono_set fun u hu ↦ ⟨hu₀.1.trans hu.1, hu.2⟩)
      (integrableOn_norm_prawitzComplexWeight_mul_norm_charFun (ν := ν) T hu₀)
      measurableSet_Ioo fun u _ ↦ (Complex.re_le_norm _).trans_eq (by
        rw [norm_mul, norm_mul, hsn u, norm_exp_neg_I_mul, mul_one])
  linarith [hsplit, h_lo_diff, h_hi]

/-- **Sharp split Gaussian Prawitz smoothing inequality**: for any probability measure `ν` on `ℝ`
with finite first absolute moment, any `T > 0`, any split point `u₀ ∈ (0, 1]`, and any `x : ℝ`,
`|cdf ν x - cdf (gaussianReal 0 1) x|` is bounded by the sum of the low-frequency discrepancy
integral on `(0, u₀)`, the high-frequency truncation integral on `(u₀, 1)`, the low-frequency
Gaussian-kernel approximation integral on `(0, u₀)`, and the Gaussian Fourier tail on `(u₀, ∞)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_prawitz_split
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable (fun y : ℝ ↦ |y|) ν)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1) (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (∫ u in Set.Ioo (0 : ℝ) u₀,
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖) +
      (∫ u in Set.Ioo u₀ 1,
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖) +
      (∫ u in Set.Ioo (0 : ℝ) u₀,
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2))) +
      (∫ u in Set.Ioi u₀,
        (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2))) := by
  let e : ℝ → ℂ := fun u ↦ Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))
  let g_cf : ℝ → ℂ := fun u ↦ Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))
  let K : ℝ → ℂ := PrawitzSmoothing.prawitzComplexWeight
  let C : ℝ → ℂ := fun u ↦ Complex.I / ((Real.pi * u : ℝ) : ℂ)
  have hC_star_im : ∀ u : ℝ, (star (C u) * e u * g_cf u).re = -(C u * e u * g_cf u).re := fun u ↦ by
    have hstar : star (C u) = -C u := by dsimp [C]; simp [div_eq_mul_inv]
    rw [hstar, neg_mul, neg_mul, Complex.neg_re]
  have hinv_gauss :
      ∫ u in Set.Ioi (0 : ℝ), (C u * e u * g_cf u).re =
        (1 / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) 0 hT
    rw [mul_zero, smul_eq_mul] at hscale
    rw [show ∫ u in Set.Ioi (0 : ℝ), (C u * e u * g_cf u).re = (1 / Real.pi) * (T * ∫ u in
        Set.Ioi (0 : ℝ), (Real.sin (T * u * x) / (T * u)) * Real.exp (-((T * u) ^ 2 / 2))) by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [prawitz_split_gaussian_re (hu : 0 < u).ne']
      field_simp [Real.pi_pos.ne', hT.ne', (hu : 0 < u).ne'],
      hscale, ← mul_assoc T T⁻¹, mul_inv_cancel₀ hT.ne', one_mul]
  have hphi_eq : cdf (gaussianReal 0 1) x =
      1 / 2 + ∫ u in Set.Ioi (0 : ℝ), (C u * e u * g_cf u).re := by
    rw [cdf_gaussianReal_zero_one_eq_half_add_integral, hinv_gauss]
  have hint_C_Ioi : IntegrableOn (fun u : ℝ ↦ (C u * e u * g_cf u).re) (Set.Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) 0 hT).mpr
      (by simpa using integrableOn_sin_mul_div_exp x)).const_mul (T / Real.pi))
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [prawitz_split_gaussian_re (hu : 0 < u).ne']
    field_simp [Real.pi_pos.ne', hT.ne', (hu : 0 < u).ne']
  have hint_C_Ioo := hint_C_Ioi.mono_set fun u (hu : u ∈ Set.Ioo 0 u₀) ↦ hu.1
  have hint_C_Ioi_u0 := hint_C_Ioi.mono_set fun u (hu : u ∈ Set.Ioi u₀) ↦ hu₀.1.trans hu
  have hsplit_C : ∫ u in Set.Ioi (0 : ℝ), (C u * e u * g_cf u).re =
      (∫ u in Set.Ioo (0 : ℝ) u₀, (C u * e u * g_cf u).re) +
        (∫ u in Set.Ioi u₀, (C u * e u * g_cf u).re) := by
    rw [← show Set.Ioo (0 : ℝ) u₀ ∪ Set.Ici u₀ = Set.Ioi (0 : ℝ) by
        ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
        exact ⟨by rintro (⟨h1, _⟩ | h1); exacts [h1, hu₀.1.trans_le h1],
          fun h ↦ (lt_or_ge u u₀).imp (fun hlt ↦ ⟨h, hlt⟩) id⟩,
      setIntegral_union (Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        linarith [hu1.2, Set.mem_Ici.mp hu2]) measurableSet_Ici hint_C_Ioo
        (by rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact hint_C_Ioi_u0),
      integral_Ici_eq_integral_Ioi]
  have h_upper_diff := prawitz_split_dir_bound hν T hu₀ x K C
    (integrableOn_prawitz_weighted_dir hν T x K continuousOn_prawitzComplexWeight
      (fun u _ ↦ prawitzComplexWeight_re_eq u) (fun _ _ ↦ rfl))
    hint_C_Ioo (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h_lower_diff := prawitz_split_dir_bound hν T hu₀ x (fun u ↦ star (K u))
    (fun u ↦ star (C u))
    (integrableOn_prawitz_weighted_dir hν T x (fun u ↦ star (K u))
      (continuous_star.comp_continuousOn continuousOn_prawitzComplexWeight)
      (fun u _ ↦ by rw [Complex.star_def, Complex.conj_re, prawitzComplexWeight_re_eq u])
      (fun u _ ↦ norm_star _))
    (hint_C_Ioo.neg.congr_fun (fun u _ ↦ (hC_star_im u).symm) measurableSet_Ioo)
    (fun u ↦ norm_star _) (fun u ↦ by rw [← star_sub, norm_star])
  have h_tail_C : |∫ u in Set.Ioi u₀, (C u * e u * g_cf u).re| ≤
      ∫ u in Set.Ioi u₀, (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_C_Ioi_u0.norm (integrableOn_inv_mul_exp_Ioi hT hu₀.1)
        measurableSet_Ioi fun u hu ↦ (Complex.abs_re_le_norm _).trans_eq ?_)
    rw [norm_mul, norm_mul, norm_exp_neg_I_mul, mul_one, norm_exp_neg_half_sq_complex]
    dsimp [C]; rw [norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (hu₀.1.trans hu).le)]
  have hC_star_split : ∫ u in Set.Ioi (0 : ℝ), (star (C u) * e u * g_cf u).re =
      (∫ u in Set.Ioo (0 : ℝ) u₀, (star (C u) * e u * g_cf u).re) -
        (∫ u in Set.Ioi u₀, (C u * e u * g_cf u).re) := by
    rw [show (fun u : ℝ ↦ (star (C u) * e u * g_cf u).re) =
      fun u ↦ -(C u * e u * g_cf u).re from funext hC_star_im, integral_neg, integral_neg,
      hsplit_C]; ring
  have hphi_star : cdf (gaussianReal 0 1) x =
      1 / 2 - ∫ u in Set.Ioi (0 : ℝ), (star (C u) * e u * g_cf u).re := by
    rw [show (fun u : ℝ ↦ (star (C u) * e u * g_cf u).re) =
      fun u ↦ -(C u * e u * g_cf u).re from funext hC_star_im, integral_neg, sub_neg_eq_add,
      hphi_eq]
  rw [abs_le]
  have h_tail_bounds := abs_le.mp h_tail_C
  constructor <;> linarith [PrawitzSmoothing.cdf_le_prawitz_upper hν hT x,
    PrawitzSmoothing.prawitz_lower_le_cdf hν hT x]

/-! ### Part V: Tangent-Exponential and Gaussian Integral Helpers -/

private lemma exp_tangent_shift (lam c t : ℝ) :
    Real.exp (lam * c / 2) * Real.exp (-lam * t) =
      Real.exp (-(lam * c / 2)) * Real.exp (lam * (c - t)) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Tangent-line upper bound for `∫ t in Ioo a b, exp (-t² / 2)` around `c > 0`. -/
theorem setIntegral_exp_neg_half_sq_Ioo_le_tangent {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    ∫ t in Set.Ioo a b, Real.exp (-(t ^ 2 / 2)) ≤
      Real.exp (-(c ^ 2 / 2)) * (Real.exp (c * (c - a)) - Real.exp (-(c * (b - c)))) / c := by
  have hmono : ∫ t in Set.Ioo a b, Real.exp (-(t ^ 2 / 2)) ≤
      ∫ t in Set.Ioo a b, Real.exp (c ^ 2 / 2) * Real.exp (-c * t) :=
    setIntegral_mono_on ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c ^ 2 / 2) * Real.exp (-c * t)
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo fun t _ ↦ by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - c)])
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(Real.exp (c ^ 2 / 2) * Real.exp (-c * s)) / c)
        (Real.exp (c ^ 2 / 2) * Real.exp (-c * t)) t := fun t _ ↦
    ((((by simpa using (hasDerivAt_id t).const_mul (-c) :
      HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t).exp.const_mul (Real.exp (c ^ 2 / 2))).neg.div_const
      c)).congr_deriv (by field_simp [hc.ne'])
  refine hmono.trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (by fun_prop)).const_mul _ |>.intervalIntegrable a b)]
  have ha_eq := exp_tangent_shift c c a; have hb_eq := exp_tangent_shift c c b
  rw [show c * c / 2 = c ^ 2 / 2 by ring] at ha_eq hb_eq
  rw [show -(Real.exp (c ^ 2 / 2) * Real.exp (-c * b)) / c -
      -(Real.exp (c ^ 2 / 2) * Real.exp (-c * a)) / c =
      (Real.exp (c ^ 2 / 2) * Real.exp (-c * a) - Real.exp (c ^ 2 / 2) * Real.exp (-c * b)) /
        c by ring, ha_eq, hb_eq, show c * (c - b) = -(c * (b - c)) by ring]; ring

/-- Tangent-exponential upper bound for `∫ t in Ioo a b, t² * exp (-A t²)` with
slope `lam ≤ 2 A c`. -/
theorem setIntegral_sq_mul_exp_neg_Ioo_le_tangent {A a b c lam : ℝ} (hA : 0 < A) (hab : a ≤ b)
    (hc : 0 < c) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 2 * A * c) :
    ∫ t in Set.Ioo a b, t ^ 2 * Real.exp (-(A * t ^ 2)) ≤
      Real.exp (-(lam * c / 2)) *
        (((lam * a) ^ 2 + 2 * (lam * a) + 2) * Real.exp (lam * (c - a)) -
          ((lam * b) ^ 2 + 2 * (lam * b) + 2) * Real.exp (-(lam * (b - c)))) / lam ^ 3 := by
  have hmono : ∫ t in Set.Ioo a b, t ^ 2 * Real.exp (-(A * t ^ 2)) ≤
      ∫ t in Set.Ioo a b, Real.exp (lam * c / 2) * (t ^ 2 * Real.exp (-lam * t)) :=
    setIntegral_mono_on ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(A * t ^ 2))
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (lam * c / 2) * (t ^ 2 * Real.exp (-lam * t))
        ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo fun t _ ↦ by
        have h2Ac : 0 < 2 * A * c := mul_pos (mul_pos two_pos hA) hc
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg t)
        have h1 : A * t ^ 2 - lam * t + lam * c / 2 =
            A * (t - lam / (2 * A)) ^ 2 + (lam * c / 2) * (1 - lam / (2 * A * c)) := by
          field_simp [hA.ne', h2Ac.ne']; ring
        have h2 : 0 ≤ A * (t - lam / (2 * A)) ^ 2 + (lam * c / 2) * (1 - lam / (2 * A * c)) :=
          add_nonneg (mul_nonneg hA.le (sq_nonneg (t - lam / (2 * A))))
            (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one h2Ac).mpr hlam_le)))
        rw [← h1] at h2; linarith
  let G : ℝ → ℝ := fun t ↦ -(Real.exp (lam * c / 2) *
    (((lam * t) ^ 2 + 2 * (lam * t) + 2) * Real.exp (-lam * t))) / lam ^ 3
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt G (Real.exp (lam * c / 2) * (t ^ 2 * Real.exp (-lam * t))) t := fun t _ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (lam * s) ^ 2 + 2 * (lam * s) + 2)
        (2 * lam ^ 2 * t + 2 * lam) t :=
      (((((hasDerivAt_id t).const_mul lam).pow 2).add
        (((hasDerivAt_id t).const_mul lam).const_mul 2)).add_const (2 : ℝ)).congr_deriv
        (by dsimp; ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t :=
      ((by simpa using (hasDerivAt_id t).const_mul (-lam) :
        HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t).exp).congr_deriv (by ring)
    exact ((hp.mul he).const_mul (Real.exp (lam * c / 2))).neg.div_const (lam ^ 3) |>.congr_deriv
      (by field_simp [hlam_pos.ne']; ring)
  refine hmono.trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).const_mul _
        ).intervalIntegrable a b)]
  dsimp [G]
  rw [show -(Real.exp (lam * c / 2) * (((lam * b) ^ 2 + 2 * (lam * b) + 2) *
          Real.exp (-lam * b))) / lam ^ 3 -
        -(Real.exp (lam * c / 2) * (((lam * a) ^ 2 + 2 * (lam * a) + 2) *
          Real.exp (-lam * a))) / lam ^ 3 =
      (((lam * a) ^ 2 + 2 * (lam * a) + 2) * (Real.exp (lam * c / 2) * Real.exp (-lam * a)) -
        ((lam * b) ^ 2 + 2 * (lam * b) + 2) * (Real.exp (lam * c / 2) * Real.exp (-lam * b))) /
        lam ^ 3 by ring,
    exp_tangent_shift lam c a, exp_tangent_shift lam c b,
    show lam * (c - b) = -(lam * (b - c)) by ring]; ring

/-- Exact closed-form integral of `t³ * exp (-A t²)` on `(a, b)` for `0 < A` and `a ≤ b`. -/
theorem setIntegral_cube_mul_exp_neg_Ioo_eq {A a b : ℝ} (hA : 0 < A) (hab : a ≤ b) :
    ∫ t in Set.Ioo a b, t ^ 3 * Real.exp (-(A * t ^ 2)) =
      ((A * a ^ 2 + 1) * Real.exp (-(A * a ^ 2)) -
        (A * b ^ 2 + 1) * Real.exp (-(A * b ^ 2))) / (2 * A ^ 2) := by
  let G : ℝ → ℝ := fun t ↦ -((A * t ^ 2 + 1) * Real.exp (-(A * t ^ 2))) / (2 * A ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt G (t ^ 3 * Real.exp (-(A * t ^ 2))) t := fun t _ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ A * s ^ 2 + 1) (2 * A * t) t :=
      (((hasDerivAt_pow 2 t).const_mul A).add_const (1 : ℝ)).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(A * s ^ 2)))
        (-2 * A * t * Real.exp (-(A * t ^ 2))) t :=
      ((((hasDerivAt_pow 2 t).const_mul A).neg).exp).congr_deriv (by dsimp; ring)
    exact ((hp.mul he).neg.div_const (2 * A ^ 2)).congr_deriv (by field_simp [hA.ne']; ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_pow 3).mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable a b)]
  dsimp [G]; ring

/-- Upper bound `∫ t in Ioi x, (1 / t) * exp (-A t²) ≤ exp (-A x²) / (2 A x²)` for
`0 < A, 0 < x`. -/
theorem setIntegral_inv_mul_exp_neg_Ioi_le {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    ∫ t in Set.Ioi x, (1 / t) * Real.exp (-(A * t ^ 2)) ≤
      Real.exp (-(A * x ^ 2)) / (2 * A * x ^ 2) := by
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ (1 / t) * Real.exp (-(A * t ^ 2))) (Set.Ioi x) := by
    refine (((integrable_exp_neg_mul_sq hA).const_mul (1 / x)).integrableOn.congr_fun
      (g := fun t ↦ (1 / x) * Real.exp (-(A * t ^ 2)))
      (fun t _ ↦ by dsimp only; rw [show -A * t ^ 2 = -(A * t ^ 2) by ring])
      measurableSet_Ioi).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.mpr (hx.trans ht).le) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx ht.le) (Real.exp_pos _).le
  let G : ℝ → ℝ := fun t ↦ -Real.exp (-(A * t ^ 2)) / (2 * A * x ^ 2)
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt G ((t / x ^ 2) * Real.exp (-(A * t ^ 2))) t :=
    fun t _ ↦ (((((hasDerivAt_pow 2 t).const_mul A).neg).exp).neg.div_const
      (2 * A * x ^ 2)).congr_deriv (by dsimp; field_simp [hA.ne', hx.ne'])
  have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ (t / x ^ 2) * Real.exp (-(A * t ^ 2)) := fun t ht ↦
    mul_nonneg (div_nonneg (hx.trans ht).le (sq_nonneg x)) (Real.exp_pos _).le
  have htend : Tendsto G atTop (𝓝 0) := by
    have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hA
    simpa [G] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).neg.div_const (2 * A * x ^ 2))
  rw [← show ∫ t in Set.Ioi x, (t / x ^ 2) * Real.exp (-(A * t ^ 2)) =
      Real.exp (-(A * x ^ 2)) / (2 * A * x ^ 2) by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; dsimp [G]; ring]
  refine setIntegral_mono_on hint_lhs (integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend)
    measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_le_div_iff₀ (hx.trans ht) (sq_pos_of_pos hx)]; nlinarith [pow_le_pow_left₀ hx.le ht.le 2]

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
