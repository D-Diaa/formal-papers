module

public import PaperLib.Analysis.LaplaceTransform.BromwichTruncation
public import PaperLib.Analysis.LaplaceTransform.EmpiricalLaplaceLog
public import PaperLib.Statistics.Nonparametric.BromwichDecompounding.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bromwich Decompounding: Complex-Logarithm Branch Stability and Good-Event Error Bounds

This module proves deterministic perturbation bounds for `Statistics.bromwichDecompoundEst` when
the empirical Laplace--Stieltjes sum $\widehat{X}_m(c + i y)$ approximates the compound Poisson
Laplace--Stieltjes transform $\exp\bigl(-\lambda(1 - \widehat{Y}(c + i y))\bigr)$ uniformly on
$[-\sqrt{m}, \sqrt{m}]$ within the principal-branch winding margin controlled by
$\lambda \int \mathrm{e}^{-c t}\,\mathrm{d}\nu(t) < \pi$.

## Main declarations

- `Statistics.norm_branch_log_error_le`: quantitative principal-branch logarithm perturbation
  bound preserving the continuous branch choice.
- `Statistics.abs_bromwichDecompoundEst_sub_cdf_of_uniform`: deterministic bound on
  $|F_m^Y(w) - F_\nu(w)|$ in terms of the Bromwich truncation error, the rate error
  $|1 - \lambda / \lambda'|$, and the weighted $L^1$ transform discrepancy on
  $[-\sqrt{m}, \sqrt{m}]$.
-/

public section

namespace Statistics

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Interval NNReal ENNReal

private lemma ofReal_one_div_two_pi : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
  push_cast; rfl

private lemma continuous_laplaceMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) :
    Continuous fun y : ℝ ↦
      ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) ?_
  · intro y
    filter_upwards [hν_nn] with t ht
    rw [Complex.norm_exp, (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
      simp [Complex.mul_re])]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  · exact Eventually.of_forall fun t ↦ Continuous.comp Complex.continuous_exp (by fun_prop)

private lemma norm_laplaceMeasure_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν‖ ≤
      ∫ t : ℝ, Real.exp (-c * t) ∂ν := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-c * t)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hν_nn] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_exp (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [Complex.norm_exp, (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
    simp [Complex.mul_re])]

private lemma integral_exp_neg_mul_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, Real.exp (-c * t) ∂ν ≤ 1 := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  calc ∫ t : ℝ, Real.exp (-c * t) ∂ν
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [hν_nn] with t ht
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
        · filter_upwards [hν_nn] with t ht
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
    _ = 1 := by simp

/-- Principal-branch complex-logarithm stability bound: when
`λ * ∫ exp(-c * t) dν < π` and `u` lies within the uniform margin
`(1 / 4) * min 1 (π - λ * ∫ exp(-c * t) dν) * exp(-2 * λ)` of the compound Poisson transform
at `c + i y`, the principal logarithm `Complex.log u` avoids branch-cut crossings and
satisfies `‖1 + (1 / λ') * Complex.log u - Y_hat(c + i y)‖ ≤ 2 * |1 - λ / λ'| +
(3 / 2) * exp(2 * λ) / λ' * ‖u - exp(-λ * (1 - Y_hat(c + i y)))‖`. -/
theorem norm_branch_log_error_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    {y : ℝ} {u : ℂ} {lam' : ℝ} (hlam' : 0 < lam')
    (hu : ‖u - Complex.exp (-(lam : ℂ) *
        (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖ ≤
      (1 / 4) * min 1 (Real.pi - lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν) * Real.exp (-2 * lam)) :
    ‖1 + (1 / (lam' : ℂ)) * Complex.log u -
        ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν‖ ≤
      2 * |1 - lam / lam'| +
        (3 / 2) * Real.exp (2 * lam) / lam' *
          ‖u - Complex.exp (-(lam : ℂ) *
            (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖ := by
  let Yh : ℂ := ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν
  let W : ℂ := -(lam : ℂ) * (1 - Yh)
  let φy : ℂ := Complex.exp W
  let θ₀ : ℝ := lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν
  have hYh_norm : ‖Yh‖ ≤ ∫ t : ℝ, Real.exp (-c * t) ∂ν := norm_laplaceMeasure_le hν0 hc y
  have hYh_le1 : ‖Yh‖ ≤ 1 := hYh_norm.trans (integral_exp_neg_mul_le_one hν0 hc)
  have hW_re : -2 * lam ≤ W.re := by
    have h1 : Yh.re ≥ -1 := by linarith [(abs_le.mp ((Complex.abs_re_le_norm Yh).trans hYh_le1)).1]
    have hre : W.re = -lam * (1 - Yh.re) := by simp [W, Complex.mul_re]
    nlinarith
  have hφ_norm : Real.exp (-2 * lam) ≤ ‖φy‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hW_re
  have hW_im : |W.im| ≤ θ₀ := by
    have him : W.im = lam * Yh.im := by simp [W, Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm Yh).trans hYh_norm) hlam.le
  let q : ℂ := u / φy
  have hφ_ne : φy ≠ 0 := Complex.exp_ne_zero W
  have hq_sub : ‖q - 1‖ = ‖u - φy‖ / ‖φy‖ := by
    rw [show q - 1 = (u - φy) / φy by dsimp [q]; field_simp [hφ_ne], norm_div]
  have hq_le_err : ‖q - 1‖ ≤ Real.exp (2 * lam) * ‖u - φy‖ := by
    rw [hq_sub, div_le_iff₀ (norm_pos_iff.mpr hφ_ne)]
    have hexp_pos : (0 : ℝ) < Real.exp (2 * lam) := Real.exp_pos _
    have hmul : 1 ≤ Real.exp (2 * lam) * ‖φy‖ := by
      have h1 : 1 = Real.exp (2 * lam) * Real.exp (-2 * lam) := by
        rw [← Real.exp_add]; simp
      exact h1.le.trans (mul_le_mul_of_nonneg_left hφ_norm hexp_pos.le)
    calc ‖u - φy‖ = ‖u - φy‖ * 1 := (mul_one _).symm
      _ ≤ ‖u - φy‖ * (Real.exp (2 * lam) * ‖φy‖) :=
          mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
      _ = Real.exp (2 * lam) * ‖u - φy‖ * ‖φy‖ := by ring
  have hq_le_margin : ‖q - 1‖ ≤ (1 / 4) * min 1 (Real.pi - θ₀) := by
    calc ‖q - 1‖ = ‖u - φy‖ / ‖φy‖ := hq_sub
      _ ≤ ((1 / 4) * min 1 (Real.pi - θ₀) * Real.exp (-2 * lam)) / Real.exp (-2 * lam) :=
          div_le_div₀ (by positivity) hu (Real.exp_pos _) hφ_norm
      _ = (1 / 4) * min 1 (Real.pi - θ₀) := by
          field_simp [(Real.exp_pos (-2 * lam)).ne']
  have hq_half : ‖q - 1‖ ≤ 1 / 2 :=
    hq_le_margin.trans (by nlinarith [min_le_left 1 (Real.pi - θ₀)])
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hq_half
    linarith
  have hlog_q : ‖Complex.log q‖ ≤ (3 / 2) * ‖q - 1‖ := by
    simpa only [add_sub_cancel] using Complex.norm_log_one_add_half_le_self hq_half
  have hlog_q_im : |(Complex.log q).im| ≤ (3 / 8) * (Real.pi - θ₀) := by
    calc |(Complex.log q).im| ≤ ‖Complex.log q‖ := Complex.abs_im_le_norm _
      _ ≤ (3 / 2) * ‖q - 1‖ := hlog_q
      _ ≤ (3 / 2) * ((1 / 4) * (Real.pi - θ₀)) :=
          mul_le_mul_of_nonneg_left
            (hq_le_margin.trans
              (mul_le_mul_of_nonneg_left (min_le_right 1 (Real.pi - θ₀)) (by norm_num)))
            (by norm_num)
      _ = (3 / 8) * (Real.pi - θ₀) := by ring
  have him_lt_pi : |(W + Complex.log q).im| < Real.pi := by
    rw [Complex.add_im]
    calc |W.im + (Complex.log q).im|
        ≤ |W.im| + |(Complex.log q).im| := abs_add_le _ _
      _ ≤ θ₀ + (3 / 8) * (Real.pi - θ₀) := add_le_add hW_im hlog_q_im
      _ < Real.pi := by linarith [hc_branch]
  have hu_eq : u = Complex.exp (W + Complex.log q) := by
    rw [Complex.exp_add, Complex.exp_log hq_ne]; dsimp [q, φy]; field_simp [hφ_ne]
  have hlog_u : Complex.log u = W + Complex.log q := by
    rw [hu_eq]
    exact Complex.log_exp (abs_lt.mp him_lt_pi).1 (abs_lt.mp him_lt_pi).2.le
  have hdiff_eq : 1 + (1 / (lam' : ℂ)) * Complex.log u - Yh =
      (1 - Yh) * (1 - (lam : ℂ) / (lam' : ℂ)) + (1 / (lam' : ℂ)) * Complex.log q := by
    rw [hlog_u]
    dsimp [W]
    ring
  rw [hdiff_eq]
  have h1Y_norm : ‖1 - Yh‖ ≤ 2 :=
    (norm_sub_le 1 Yh).trans (by rw [norm_one]; linarith)
  have hterm1 : ‖(1 - Yh) * (1 - (lam : ℂ) / (lam' : ℂ))‖ ≤ 2 * |1 - lam / lam'| := by
    rw [norm_mul, (show 1 - (lam : ℂ) / (lam' : ℂ) = ((1 - lam / lam' : ℝ) : ℂ) by
      push_cast; rfl), Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1Y_norm (abs_nonneg _)
  have hterm2 : ‖(1 / (lam' : ℂ)) * Complex.log q‖ ≤
      (3 / 2) * Real.exp (2 * lam) / lam' * ‖u - φy‖ := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlam'.le]
    calc (1 / lam') * ‖Complex.log q‖
        ≤ (1 / lam') * ((3 / 2) * ‖q - 1‖) := by gcongr
      _ ≤ (1 / lam') * ((3 / 2) * (Real.exp (2 * lam) * ‖u - φy‖)) := by gcongr
      _ = (3 / 2) * Real.exp (2 * lam) / lam' * ‖u - φy‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Deterministic good-event error bound for `Statistics.bromwichDecompoundEst`: when `x` is
admissible, `a_min ≤ lam'`, `λ * ∫ exp(-c * t) dν < π`, and the empirical LST approximates the
population compound Poisson transform uniformly on `[-√m, √m]` within the branch-cut margin,
`|bromwichDecompoundEst lam' c x m w - cdf ν w|` is controlled by the truncated Bromwich
inversion error, the rate error `|1 - λ / λ'|` weighted by `log(1 + √m / c)`, and the weighted
vertical `L¹` empirical transform discrepancy. -/
theorem abs_bromwichDecompoundEst_sub_cdf_of_uniform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam c w a_min : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (ha_min : 0 < a_min)
    (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    {m : ℕ} {x : ℕ → ℝ} {lam' : ℝ}
    (hadm : 0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1)
    (hlam'_ge : a_min ≤ lam')
    (hgrid : ∀ y ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m),
      ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) -
        Complex.exp (-(lam : ℂ) *
          (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖ ≤
      (1 / 4) * min 1 (Real.pi - lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν) * Real.exp (-2 * lam)) :
    |bromwichDecompoundEst lam' c x m w - ProbabilityTheory.cdf ν w| ≤
      |LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w -
          ProbabilityTheory.cdf ν w| +
        (Real.exp (c * w) / (2 * Real.pi)) *
          (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
            ((3 / 2) * Real.exp (2 * lam) / a_min) *
              ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) -
                  Complex.exp (-(lam : ℂ) *
                    (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) *
                      (t : ℂ)) ∂ν))‖) := by
  let Yh : ℝ → ℂ := fun y ↦
    ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (-(lam : ℂ) * (1 - Yh y))
  let E : ℝ → ℂ := fun y ↦
    Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
      ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
        (1 + (1 / (lam' : ℂ)) *
          Complex.log (LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))))
  let T : ℝ → ℂ := fun y ↦
    Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
      ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) * Yh y)
  have hYh_cont : Continuous Yh := continuous_laplaceMeasure hν0 hc.le
  have hz_ne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y hy ↦ by
    have hre := congrArg Complex.re hy
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    linarith
  have hT_cont : Continuous T :=
    (Complex.continuous_exp.comp (by fun_prop)).mul
      ((continuous_const.div (by fun_prop) hz_ne).mul hYh_cont)
  have hE_int : IntervalIntegrable E volume (-Real.sqrt m) (Real.sqrt m) :=
    intervalIntegrable_bromwichIntegrand lam' c w hc x m (Real.sqrt m)
  have hT_int : IntervalIntegrable T volume (-Real.sqrt m) (Real.sqrt m) :=
    hT_cont.intervalIntegrable _ _
  have htrunc_eq : LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w =
      (1 / (2 * Real.pi)) * (∫ y in (-Real.sqrt m)..(Real.sqrt m), T y).re := by
    rw [LaplaceTransform.truncatedBromwich_def]
    have hcongr : ∫ y in (-Real.sqrt m)..(Real.sqrt m),
        (Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
          LaplaceTransform.laplaceTransform (ProbabilityTheory.cdf ν)
            ((c : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ y in (-Real.sqrt m)..(Real.sqrt m), (T y).re := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp [Complex.mul_re]
      rw [LaplaceTransform.laplaceTransform_cdf_eq_div hν0 (by simpa [hre] using hc)]
      dsimp [T, Yh]
      ring
    have hre_comm := (Complex.reCLM.intervalIntegral_comp_comm hT_int).symm
    simp only [Complex.reCLM_apply] at hre_comm
    rw [hcongr, hre_comm]
  have hest_eq : bromwichDecompoundEst lam' c x m w =
      (1 / (2 * Real.pi)) * (∫ y in (-Real.sqrt m)..(Real.sqrt m), E y).re := by
    rw [bromwichDecompoundEst_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm h,
      ← ofReal_one_div_two_pi, Complex.re_ofReal_mul]
  have hdiff_eq : bromwichDecompoundEst lam' c x m w -
      LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w =
      (1 / (2 * Real.pi)) * (∫ y in (-Real.sqrt m)..(Real.sqrt m), (E y - T y)).re := by
    rw [hest_eq, htrunc_eq, ← mul_sub, ← Complex.sub_re,
      ← intervalIntegral.integral_sub hE_int hT_int]
  have h_inv_int : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (c ^ 2 + y ^ 2))⁻¹)
      volume (-Real.sqrt m) (Real.sqrt m) :=
    (Continuous.inv₀ (by fun_prop)
      fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable _ _
  have hφ_cont : Continuous φ := Complex.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub hYh_cont))
  have h_sum_cont : Continuous fun y : ℝ ↦
      ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖ := by
    refine Continuous.norm ?_
    have hcont_sum : Continuous fun y : ℝ ↦
        LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) := by
      simp_rw [LaplaceTransform.expSampleSum_def]
      exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        Complex.continuous_exp.comp (by fun_prop))
    exact hcont_sum.sub hφ_cont
  have h_ker_int : IntervalIntegrable (fun y : ℝ ↦
      (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
        ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)
      volume (-Real.sqrt m) (Real.sqrt m) :=
    ((Continuous.inv₀ (by fun_prop)
      fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne').mul h_sum_cont).intervalIntegrable _ _
  have hlam'_pos : 0 < lam' := ha_min.trans_le hlam'_ge
  have h_ptwise : ∀ y ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m),
      ‖E y - T y‖ ≤ Real.exp (c * w) *
        (2 * |1 - lam / lam'| * (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ +
          ((3 / 2) * Real.exp (2 * lam) / a_min) *
            ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
              ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)) := by
    intro y hy
    have hfac : E y - T y = Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
        ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          (1 + (1 / (lam' : ℂ)) * Complex.log (LaplaceTransform.expSampleSum x m
            ((c : ℂ) + (y : ℂ) * Complex.I)) - Yh y)) := by
      dsimp [E, T]; ring
    have hden_norm : ‖(c : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (c ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, sq]
    have hbr := norm_branch_log_error_le hν0 hlam hc.le hc_branch hlam'_pos (hgrid y hy)
    have hdiv_le : (3 / 2) * Real.exp (2 * lam) / lam' *
        ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖ ≤
        (3 / 2) * Real.exp (2 * lam) / a_min *
          ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖ := by
      gcongr
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp,
      (show (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)).re = c * w by simp [Complex.mul_re]),
      norm_div, norm_one, hden_norm, one_div]
    calc Real.exp (c * w) * ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
            ‖1 + (1 / (lam' : ℂ)) * _ - Yh y‖)
        ≤ Real.exp (c * w) * ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
            (2 * |1 - lam / lam'| + (3 / 2) * Real.exp (2 * lam) / a_min *
              ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)) := by
          gcongr; exact hbr.trans (add_le_add_right hdiv_le _)
      _ = Real.exp (c * w) * (2 * |1 - lam / lam'| * (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ +
            ((3 / 2) * Real.exp (2 * lam) / a_min) * ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
              ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)) := by
          ring
  have hsqrt_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hrhs_int : IntervalIntegrable (fun y : ℝ ↦ Real.exp (c * w) *
      (2 * |1 - lam / lam'| * (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ +
        ((3 / 2) * Real.exp (2 * lam) / a_min) * ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
          ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)))
      volume (-Real.sqrt m) (Real.sqrt m) :=
    ((h_inv_int.const_mul _).add (h_ker_int.const_mul _)).const_mul _
  have h_int_bd : ∫ y in (-Real.sqrt m)..(Real.sqrt m), ‖E y - T y‖ ≤
      Real.exp (c * w) *
        (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
          ((3 / 2) * Real.exp (2 * lam) / a_min) *
            ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
              ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖) := by
    calc ∫ y in (-Real.sqrt m)..(Real.sqrt m), ‖E y - T y‖
        ≤ ∫ y in (-Real.sqrt m)..(Real.sqrt m), Real.exp (c * w) *
            (2 * |1 - lam / lam'| * (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ +
              ((3 / 2) * Real.exp (2 * lam) / a_min) * ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)) :=
          intervalIntegral.integral_mono_on (by linarith) (hE_int.sub hT_int).norm hrhs_int
            fun y hy ↦ h_ptwise y hy
      _ = Real.exp (c * w) *
            (2 * |1 - lam / lam'| * (∫ y in (-Real.sqrt m)..(Real.sqrt m),
                (Real.sqrt (c ^ 2 + y ^ 2))⁻¹) +
              ((3 / 2) * Real.exp (2 * lam) / a_min) *
                ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                  ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (h_inv_int.const_mul _) (h_ker_int.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ Real.exp (c * w) *
            (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
              ((3 / 2) * Real.exp (2 * lam) / a_min) *
                ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                  ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖) := by
          gcongr
          exact LaplaceTransform.integral_inv_sqrt_add_sq_le hc hsqrt_nn
  have hdiff_bd : |bromwichDecompoundEst lam' c x m w -
      LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w| ≤
      (Real.exp (c * w) / (2 * Real.pi)) *
        (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
          ((3 / 2) * Real.exp (2 * lam) / a_min) *
            ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
              ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖) := by
    rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : 0 < 2 * Real.pi))]
    calc (1 / (2 * Real.pi)) * |(∫ y in (-Real.sqrt m)..(Real.sqrt m), (E y - T y)).re|
        ≤ (1 / (2 * Real.pi)) * ‖∫ y in (-Real.sqrt m)..(Real.sqrt m), (E y - T y)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ y in (-Real.sqrt m)..(Real.sqrt m), ‖E y - T y‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm
              (f := fun y ↦ E y - T y) (by linarith))
            (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * (Real.exp (c * w) *
            (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
              ((3 / 2) * Real.exp (2 * lam) / a_min) *
                ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                  ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖)) :=
          mul_le_mul_of_nonneg_left h_int_bd (by positivity)
      _ = (Real.exp (c * w) / (2 * Real.pi)) *
            (2 * |1 - lam / lam'| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) +
              ((3 / 2) * Real.exp (2 * lam) / a_min) *
                ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ *
                  ‖LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) - φ y‖) := by
          ring
  have htri : |bromwichDecompoundEst lam' c x m w - ProbabilityTheory.cdf ν w| ≤
      |bromwichDecompoundEst lam' c x m w -
          LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w| +
        |LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w -
          ProbabilityTheory.cdf ν w| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (bromwichDecompoundEst lam' c x m w -
        LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w)
      (LaplaceTransform.truncatedBromwich (ProbabilityTheory.cdf ν) c (Real.sqrt m) w -
        ProbabilityTheory.cdf ν w)
  linarith

end Statistics
