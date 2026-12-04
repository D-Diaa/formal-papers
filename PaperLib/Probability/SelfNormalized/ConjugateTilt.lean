module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.SelfNormalized.BoundedTail
public import PaperLib.Probability.SelfNormalized.TruncatedScale

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Gaussian Tail Perturbation, Exponential-Tail Comparison, and Sum-of-Squares Tails

Analytical, Berry–Esseen, and Bennett-type sum-of-squares tail infrastructure supporting the
Jing–Shao–Wang self-normalized Cramér-type moderate deviation theorem for terminal i.i.d. sums:

1. **Gaussian tail perturbation and Mills-ratio comparisons**:
   `ProbabilityTheory.abs_gaussianQ_sub_le`,
   `ProbabilityTheory.abs_gaussianQ_sub_le_mul_gaussianQ`,
   `ProbabilityTheory.exp_neg_sq_div_two_le_mul_gaussianQ`,
   `ProbabilityTheory.gaussianQ_sqrt_sq_sub_one_le`.
2. **Berry–Esseen exponential-tail integration-by-parts bound and product splitting**:
   `ProbabilityTheory.abs_integral_exp_neg_mul_Ici_sub_gaussian_le`,
   `ProbabilityTheory.measurePreserving_finSplit`,
   `ProbabilityTheory.measurePreserving_piMap`.
3. **Product exponential MGF and Bennett sum-of-squares tail bounds**:
   `ProbabilityTheory.pi_integral_exp_sum_le`,
   `ProbabilityTheory.pi_prob_sum_ge_of_mgf`,
   `ProbabilityTheory.bounded_selfNorm_sqSum_lower_tail_le`,
   `ProbabilityTheory.bounded_selfNorm_sqSum_upper_tail_le`.

## Main declarations

- `ProbabilityTheory.abs_gaussianQ_sub_le`
- `ProbabilityTheory.abs_gaussianQ_sub_le_mul_gaussianQ`
- `ProbabilityTheory.exp_neg_sq_div_two_le_mul_gaussianQ`
- `ProbabilityTheory.gaussianQ_sqrt_sq_sub_one_le`
- `ProbabilityTheory.abs_integral_exp_neg_mul_Ici_sub_gaussian_le`
- `ProbabilityTheory.measurePreserving_finSplit`
- `ProbabilityTheory.measurePreserving_piMap`
- `ProbabilityTheory.pi_integral_exp_sum_le`
- `ProbabilityTheory.pi_prob_sum_ge_of_mgf`
- `ProbabilityTheory.bounded_selfNorm_sqSum_lower_tail_le`
- `ProbabilityTheory.bounded_selfNorm_sqSum_upper_tail_le`
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Elementary exponential and Gaussian tail perturbation inequalities -/

section ExpGaussianHelpers

private lemma nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp [hg0])
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ hnn t ht.1) ⟨hx, le_rfl⟩

private lemma exp_neg_le_one_sub_add_sq_div_two {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - 1 + Real.exp (-t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : 0 ≤ (1 - z + z ^ 2 / 2) - Real.exp (-z) :=
    nonneg_of_hasDerivAt_nonneg (g := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (g' := fun t ↦ t - 1 + Real.exp (-t)) (by simp)
      (fun t ↦ (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_neg t).exp)).congr_deriv (by ring))) h1 hz
  linarith

private lemma exp_sub_one_sub_div_sq_mono {z u : ℝ} (hz : 0 < z) (hzu : z ≤ u) :
    (Real.exp z - 1 - z) / z ^ 2 ≤ (Real.exp u - 1 - u) / u ^ 2 := by
  have hk1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - 1) * Real.exp t + 1 := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (g := fun s ↦ (s - 1) * Real.exp s + 1)
      (g' := fun s ↦ s * Real.exp s) (by simp)
      (fun s ↦ ((((hasDerivAt_id' s).sub_const 1).fun_mul (Real.hasDerivAt_exp s)).add_const 1
        |>.congr_deriv (by ring))) (fun s hs ↦ mul_nonneg hs (Real.exp_nonneg s)) ht
  have hk2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - 2) * Real.exp t + t + 2 := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (g := fun s ↦ (s - 2) * Real.exp s + s + 2)
      (g' := fun s ↦ (s - 1) * Real.exp s + 1) (by simp)
      (fun s ↦ (((((hasDerivAt_id' s).sub_const 2).fun_mul (Real.hasDerivAt_exp s)).fun_add
        (hasDerivAt_id' s)).add_const 2 |>.congr_deriv (by ring))) hk1 ht
  have hmono : MonotoneOn (fun t : ℝ ↦ (Real.exp t - 1 - t) / t ^ 2) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn fun t ht ↦
        pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
      exact (Real.continuous_exp.sub continuous_const).sub continuous_id |>.continuousOn
    · intro t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp (by rwa [interior_Ioi] at ht)
      exact ((((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t)).fun_div
        (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht_pos.ne')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp (by rwa [interior_Ioi] at ht)
      have hd : HasDerivAt (fun s : ℝ ↦ (Real.exp s - 1 - s) / s ^ 2)
          (((t - 2) * Real.exp t + t + 2) / t ^ 3) t := by
        refine ((((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id' t)).fun_div
          (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht_pos.ne')).congr_deriv ?_
        field_simp [ht_pos.ne']; ring
      rw [hd.deriv]
      exact div_nonneg (hk2 t ht_pos.le) (pow_nonneg ht_pos.le 3)
  exact hmono hz (hz.trans_le hzu) hzu

private lemma exp_le_one_add_add_div_sq {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : 0 < u) :
    Real.exp z ≤ 1 + z + (Real.exp u / u ^ 2) * z ^ 2 := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp
  · have h := exp_sub_one_sub_div_sq_mono hz_pos hzu
    have h2 : (Real.exp u - 1 - u) / u ^ 2 ≤ Real.exp u / u ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    have h3 := (div_le_iff₀ (sq_pos_of_pos hz_pos)).mp (h.trans h2)
    linarith

private lemma exp_neg_32_le_inv_2048 : Real.exp (-32) ≤ 1 / 2048 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he32 : (2048 : ℝ) ≤ Real.exp 32 := by
    have h1 : Real.exp 32 = (Real.exp 1) ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (2 : ℝ) ^ 32 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ zero_le_two he1 32
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) he32

/-- Global 1-Lipschitz bound for `ProbabilityTheory.gaussianQ`:
`|gaussianQ y - gaussianQ x| ≤ |y - x|`. -/
theorem abs_gaussianQ_sub_le (x y : ℝ) : |gaussianQ y - gaussianQ x| ≤ |y - x| := by
  have hbd : ∀ t : ℝ, ‖-gaussianPDFReal 0 1 t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [norm_neg, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg t) zero_le_two))
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
    nlinarith [Real.exp_nonneg (-(t ^ 2 / 2))]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gaussianQ) (f' := fun t ↦ -gaussianPDFReal 0 1 t) (C := 1) (s := Set.univ)
    (fun t _ ↦ (hasDerivAt_gaussianQ t).hasDerivWithinAt) (fun t _ ↦ hbd t)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

/-- Relative local perturbation bound for `ProbabilityTheory.gaussianQ`:
for `1 ≤ x`, `0 ≤ δ ≤ 1 / 2`, and `|y - x| ≤ δ / x`,
`|gaussianQ y - gaussianQ x| ≤ 6 * δ * gaussianQ x`. -/
theorem abs_gaussianQ_sub_le_mul_gaussianQ {x y δ : ℝ} (hx : 1 ≤ x)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hxy : |y - x| ≤ δ / x) :
    |gaussianQ y - gaussianQ x| ≤ 6 * δ * gaussianQ x := by
  have hx_pos : 0 < x := by linarith
  have hrad : ∀ t ∈ Set.uIcc x y, |t - x| ≤ 1 / (2 * x) := fun t ht ↦ by
    have h1 : |t - x| ≤ |y - x| := by
      rcases Set.mem_uIcc.mp ht with ⟨hxt, hty⟩ | ⟨hyt, htx⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hxt), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr htx), abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (hxy.trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; nlinarith [inv_pos.mpr hx_pos]))
  have hbd : ∀ t ∈ Set.uIcc x y, ‖-gaussianPDFReal 0 1 t‖ ≤ 3 * gaussianPDFReal 0 1 x := by
    intro t ht
    rw [norm_neg, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
      TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hdist := hrad t ht
    have htx_abs : |t + x| ≤ 3 * x := by
      have hsub : |t - x| ≤ x := hdist.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
      rw [show t + x = (t - x) + 2 * x by ring]
      linarith [abs_add_le (t - x) (2 * x), abs_of_pos (by linarith : 0 < 2 * x)]
    have hexp_diff : x ^ 2 / 2 - t ^ 2 / 2 ≤ 3 / 4 := by
      have h1 : x ^ 2 / 2 - t ^ 2 / 2 = -(t - x) * (t + x) / 2 := by ring
      rw [h1]
      have h2 : |-(t - x) * (t + x) / 2| ≤ 3 / 4 := by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        calc |t - x| * |t + x| / 2 ≤ (1 / (2 * x)) * (3 * x) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hdist htx_abs (abs_nonneg _) (by positivity)) zero_le_two
          _ = 3 / 4 := by field_simp [hx_pos.ne']; ring
      exact (le_abs_self _).trans h2
    have hratio : Real.exp (-(t ^ 2 / 2)) ≤ 3 * Real.exp (-(x ^ 2 / 2)) := by
      have h3 : Real.exp (3 / 4) ≤ 3 :=
        (Real.exp_le_exp.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans
          (by linarith [Real.exp_one_lt_d9])
      calc Real.exp (-(t ^ 2 / 2))
          = Real.exp (x ^ 2 / 2 - t ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ 3 * Real.exp (-(x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hexp_diff).trans h3)
              (Real.exp_nonneg _)
    have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gaussianQ) (f' := fun t ↦ -gaussianPDFReal 0 1 t)
    (C := 3 * gaussianPDFReal 0 1 x) (s := Set.uIcc x y)
    (fun t _ ↦ (hasDerivAt_gaussianQ t).hasDerivWithinAt) hbd
    (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hgordon : gaussianPDFReal 0 1 x / x ≤ 2 * gaussianQ x := by
    have hg := div_add_one_lt_millsRatio x
    rw [millsRatio_def,
      div_lt_div_iff₀ (by positivity) (gaussianPDFReal_pos 0 1 x one_ne_zero)] at hg
    rw [div_le_iff₀ hx_pos]
    have h1 : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
    have h2 : x * gaussianPDFReal 0 1 x ≤ gaussianQ x * (x ^ 2 + 1) := hg.le
    nlinarith [gaussianQ_nonneg x]
  calc |gaussianQ y - gaussianQ x|
      ≤ 3 * gaussianPDFReal 0 1 x * |y - x| := hmvt
    _ ≤ 3 * gaussianPDFReal 0 1 x * (δ / x) :=
        mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 x))
    _ = 3 * δ * (gaussianPDFReal 0 1 x / x) := by ring
    _ ≤ 3 * δ * (2 * gaussianQ x) := mul_le_mul_of_nonneg_left hgordon (by positivity)
    _ = 6 * δ * gaussianQ x := by ring

/-- Lower comparison relating `exp (-x ^ 2 / 2)` to `(1 + x) * gaussianQ x` on `[0, ∞)`:
`exp (-x ^ 2 / 2) ≤ 3 * (1 + x) * gaussianQ x`. -/
theorem exp_neg_sq_div_two_le_mul_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x ^ 2 / 2) ≤ 3 * (1 + x) * gaussianQ x := by
  have hb := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at hb
  have hden_pos : 0 < Real.sqrt (x ^ 2 + 4) + x := by positivity
  have hden_le : Real.sqrt (x ^ 2 + 4) + x ≤ 2 * (1 + x) := by
    have hs : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 := (div_lt_iff₀ hden_pos).mp hb
  have h2 : 2 * Real.exp (-x ^ 2 / 2) ≤ 3 * (Real.sqrt (x ^ 2 + 4) + x) * gaussianQ x := by
    have hmul := mul_le_mul_of_nonneg_left h1.le hsp_pos.le
    have hlhs : Real.sqrt (2 * Real.pi) *
        (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) =
        2 * Real.exp (-x ^ 2 / 2) := by
      rw [show Real.sqrt (2 * Real.pi) *
          (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) =
        2 * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-x ^ 2 / 2) by ring,
        mul_inv_cancel₀ hsp_pos.ne', mul_one]
    rw [hlhs] at hmul
    calc 2 * Real.exp (-x ^ 2 / 2)
        ≤ Real.sqrt (2 * Real.pi) * (gaussianQ x * (Real.sqrt (x ^ 2 + 4) + x)) := hmul
      _ ≤ 3 * (gaussianQ x * (Real.sqrt (x ^ 2 + 4) + x)) :=
          mul_le_mul_of_nonneg_right hsqrt2pi (mul_nonneg (gaussianQ_nonneg x) hden_pos.le)
      _ = 3 * (Real.sqrt (x ^ 2 + 4) + x) * gaussianQ x := by ring
  nlinarith [gaussianQ_nonneg x]

private lemma exp_neg_one_add_sq_le_three_mul_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(1 + x) ^ 2) ≤ 3 * gaussianQ x := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1 : -(1 + x) ^ 2 ≤ -x ^ 2 / 2 - 2 * x := by nlinarith
  have h2 : Real.exp (-(2 * x)) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) h1x_pos]
    linarith [Real.add_one_le_exp (2 * x)]
  have h3 := exp_neg_sq_div_two_le_mul_gaussianQ hx
  calc Real.exp (-(1 + x) ^ 2)
      ≤ Real.exp (-x ^ 2 / 2 - 2 * x) := Real.exp_le_exp.mpr h1
    _ = Real.exp (-x ^ 2 / 2) * Real.exp (-(2 * x)) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ (3 * (1 + x) * gaussianQ x) * (1 + x)⁻¹ :=
        mul_le_mul h3 h2 (Real.exp_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) h1x_pos.le) (gaussianQ_nonneg x))
    _ = 3 * gaussianQ x := by field_simp [h1x_pos.ne']

/-- Mills-ratio step-down bound: for `2 ≤ x`,
`gaussianQ (Real.sqrt (x ^ 2 - 1)) ≤ 3 * gaussianQ x`. -/
theorem gaussianQ_sqrt_sq_sub_one_le {x : ℝ} (hx : 2 ≤ x) :
    gaussianQ (Real.sqrt (x ^ 2 - 1)) ≤ 3 * gaussianQ x := by
  set y : ℝ := Real.sqrt (x ^ 2 - 1)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by nlinarith)
  have hy_sq : y ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hup : gaussianQ y < gaussianPDFReal 0 1 y / y := by
    rw [lt_div_iff₀ hy_pos, mul_comm]; exact mul_gaussianQ_lt_gaussianPDFReal y
  have hlo : x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x < gaussianQ x := by
    have hg := div_add_one_lt_millsRatio x
    rw [millsRatio_def, lt_div_iff₀ (gaussianPDFReal_pos 0 1 x one_ne_zero)] at hg
    exact hg
  have hphi_ratio : gaussianPDFReal 0 1 y ≤ 2 * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    have he : Real.exp (1 / 2) ≤ 2 := le_of_sq_le_sq (by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]) zero_le_two
    have hexp_eq : Real.exp (-(y ^ 2 / 2)) = Real.exp (1 / 2) * Real.exp (-(x ^ 2 / 2)) := by
      rw [← Real.exp_add, hy_sq]; congr 1; ring
    rw [hexp_eq]
    have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hmul : Real.exp (1 / 2) * Real.exp (-(x ^ 2 / 2)) ≤ 2 * Real.exp (-(x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (1 / 2) * Real.exp (-(x ^ 2 / 2)))
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-(x ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hmul hsp
      _ = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by ring
  have hcoeff : (x ^ 2 + 1) / (x * y) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hy_ge : (3 / 4 : ℝ) * x ≤ y := by
      rw [Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith
    nlinarith
  have hratio : gaussianPDFReal 0 1 y / y ≤ 3 * (x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x) := by
    rw [div_le_iff₀ hy_pos]
    have h1 : 2 * (x ^ 2 + 1) ≤ 3 * (x * y) := by
      have := (div_le_iff₀ (by positivity : 0 < x * y)).mp hcoeff; linarith
    have h2 : 2 ≤ 3 * (x / (x ^ 2 + 1)) * y := by
      rw [show 3 * (x / (x ^ 2 + 1)) * y = 3 * (x * y) / (x ^ 2 + 1) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    calc gaussianPDFReal 0 1 y ≤ 2 * gaussianPDFReal 0 1 x := hphi_ratio
      _ ≤ (3 * (x / (x ^ 2 + 1)) * y) * gaussianPDFReal 0 1 x :=
          mul_le_mul_of_nonneg_right h2 (gaussianPDFReal_nonneg 0 1 x)
      _ = 3 * (x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x) * y := by ring
  linarith

end ExpGaussianHelpers

/-! ### 2. Berry–Esseen exponential-tail comparison and product splitting -/

section ExponentialTailComparison

private lemma measureReal_Iio_sub_cdf_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Δ : ℝ} (hbe : ∀ t : ℝ, |ν.real (Set.Iic t) - cdf (gaussianReal 0 1) t| ≤ Δ) (u₀ : ℝ) :
    |ν.real (Set.Iio u₀) - cdf (gaussianReal 0 1) u₀| ≤ Δ := by
  let seq : ℕ → ℝ := fun k ↦ u₀ - 1 / ((k : ℝ) + 1)
  have hseq_mono : Monotone fun k ↦ Set.Iic (seq k) := fun a b hab x hx ↦ by
    simp only [Set.mem_Iic, seq] at hx ⊢
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hunion : (⋃ k : ℕ, Set.Iic (seq k)) = Set.Iio u₀ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio, seq]
    refine ⟨fun ⟨k, hk⟩ ↦
      lt_of_le_of_lt hk (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]),
      fun hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact ⟨k, by linarith⟩
  have htend_ν : Tendsto (fun k : ℕ ↦ ν.real (Set.Iic (seq k))) atTop
      (𝓝 (ν.real (Set.Iio u₀))) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hseq_mono
    rw [hunion] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1
  have hseq_tend : Tendsto seq atTop (𝓝 u₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using tendsto_const_nhds.sub h0
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
  have htend_g : Tendsto (fun k : ℕ ↦ cdf (gaussianReal 0 1) (seq k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) u₀)) :=
    (hcdf_cont.tendsto u₀).comp hseq_tend
  have htend_abs : Tendsto (fun k : ℕ ↦ |ν.real (Set.Iic (seq k)) - cdf (gaussianReal 0 1) (seq k)|)
      atTop (𝓝 |ν.real (Set.Iio u₀) - cdf (gaussianReal 0 1) u₀|) :=
    (htend_ν.sub htend_g).abs
  exact le_of_tendsto htend_abs (Eventually.of_forall fun k ↦ hbe (seq k))

private lemma integral_exp_neg_mul_Ici_eq_fubini (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (u₀ : ℝ) :
    ∫ u in Set.Ici u₀, Real.exp (-s * u) ∂μ =
      ∫ t in Set.Ioi u₀, s * Real.exp (-s * t) * μ.real (Set.Icc u₀ t) := by
  let ν_t : Measure ℝ := volume.restrict (Set.Ioi u₀)
  let F : ℝ × ℝ → ℝ := fun p ↦
    if u₀ ≤ p.1 ∧ p.1 ≤ p.2 then s * Real.exp (-s * p.2) else 0
  have hIoi_int : ∀ a : ℝ,
      IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t)) (Set.Ioi a) volume := fun a ↦
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith : -s < 0) a).const_mul s
  have hIoi_val : ∀ a : ℝ, ∫ t in Set.Ioi a, s * Real.exp (-s * t) = Real.exp (-s * a) := fun a ↦ by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -s) (by linarith : -s < 0) a]
    field_simp [hs.ne']
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd))) measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hF_int : Integrable F (μ.prod ν_t) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ s * Real.exp (-s * p.2)) (μ.prod ν_t) :=
      (hIoi_int u₀).comp_snd μ
    refine hdom.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))]
    · rw [norm_zero]; exact mul_nonneg hs.le (Real.exp_nonneg _)
  have hlhs : ∫ u, (∫ t, F (u, t) ∂ν_t) ∂μ = ∫ u in Set.Ici u₀, Real.exp (-s * u) ∂μ := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u₀ ≤ u
    · rw [Set.indicator_of_mem hu]
      have hset : (fun t : ℝ ↦ F (u, t)) =
          (Set.Ici u).indicator (fun t ↦ s * Real.exp (-s * t)) := by
        ext t; dsimp only [F]; by_cases htu : u ≤ t <;> simp [hu, htu]
      change ∫ t, F (u, t) ∂ν_t = _
      dsimp only [ν_t]
      rw [hset, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hvol : ∫ t in Set.Ici u ∩ Set.Ioi u₀, s * Real.exp (-s * t) =
          ∫ t in Set.Ioi u, s * Real.exp (-s * t) := by
        refine setIntegral_congr_set ?_
        by_cases heq : u = u₀
        · subst heq
          have : Set.Ici u ∩ Set.Ioi u = Set.Ioi u :=
            Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self
          rw [this]
        · have hlt : u₀ < u := lt_of_le_of_ne hu (Ne.symm heq)
          have : Set.Ici u ∩ Set.Ioi u₀ = Set.Ici u :=
            Set.inter_eq_left.mpr (fun t ht ↦ lt_of_lt_of_le hlt ht)
          rw [this]; exact Ioi_ae_eq_Ici.symm
      rw [hvol, hIoi_val u]
    · rw [Set.indicator_of_notMem hu]
      change ∫ t, F (u, t) ∂ν_t = 0
      have hzero : (fun t : ℝ ↦ F (u, t)) = fun _ ↦ 0 := by ext t; simp [F, hu]
      rw [hzero, integral_zero]
  have hrhs : ∫ t, (∫ u, F (u, t) ∂μ) ∂ν_t =
      ∫ t in Set.Ioi u₀, s * Real.exp (-s * t) * μ.real (Set.Icc u₀ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hset : (fun u : ℝ ↦ F (u, t)) =
        (Set.Icc u₀ t).indicator (fun _ ↦ s * Real.exp (-s * t)) := by
      ext u; dsimp only [F]; by_cases hmem : u ∈ Set.Icc u₀ t
      · simp [Set.mem_Icc.mp hmem, hmem]
      · simp [Set.mem_Icc.not.mp hmem, hmem]
    rw [hset, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hlhs, ← hrhs]
  exact integral_integral_swap hF_int

/-- **Berry–Esseen exponential-tail comparison**: if a probability measure `ν` on `ℝ` has CDF within
`Δ` of `gaussianReal 0 1`, then for every `s > 0` and `u₀ : ℝ`,
`|∫ u in Set.Ici u₀, exp (-s * u) ∂ν - exp (s^2 / 2) * gaussianQ (s + u₀)|`
is at most `2 * exp (-s * u₀) * Δ`. -/
theorem abs_integral_exp_neg_mul_Ici_sub_gaussian_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s Δ : ℝ} (hs : 0 < s) (u₀ : ℝ)
    (hbe : ∀ t : ℝ, |ν.real (Set.Iic t) - cdf (gaussianReal 0 1) t| ≤ Δ) :
    |∫ u in Set.Ici u₀, Real.exp (-s * u) ∂ν - Real.exp (s ^ 2 / 2) * gaussianQ (s + u₀)| ≤
      2 * Real.exp (-s * u₀) * Δ := by
  have hgauss_eval : ∫ u in Set.Ici u₀, Real.exp (-s * u) ∂(gaussianReal 0 1) =
      Real.exp (s ^ 2 / 2) * gaussianQ (s + u₀) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    let w : ℝ → ℝ≥0 := fun u ↦ (gaussianPDFReal 0 1 u).toNNReal
    have hw_eq : gaussianPDF 0 1 = fun u ↦ (w u : ℝ≥0∞) := by ext u; rfl
    have hw_meas : Measurable w := (measurable_gaussianPDFReal 0 1).real_toNNReal
    rw [hw_eq, setIntegral_withDensity_eq_setIntegral_smul₀ hw_meas.aemeasurable _
      measurableSet_Ici]
    have hfun : (fun u : ℝ ↦ (w u : ℝ) • Real.exp (-s * u)) =
        fun u : ℝ ↦ (Real.exp (s ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-(u + s) ^ 2 / 2) := by
      ext u
      change (w u : ℝ) * Real.exp (-s * u) = _
      rw [show (w u : ℝ) = gaussianPDFReal 0 1 u from
          Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 u),
        TauCeti.Probability.gaussianPDFReal_zero_one,
        show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) * Real.exp (-s * u) =
          (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(u ^ 2 / 2)) * Real.exp (-s * u)) by ring,
        ← Real.exp_add,
        show Real.exp (s ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u + s) ^ 2 / 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (s ^ 2 / 2) * Real.exp (-(u + s) ^ 2 / 2)) by ring,
        ← Real.exp_add]
      congr 2; ring
    change ∫ u in Set.Ici u₀, (w u : ℝ) • Real.exp (-s * u) = _
    rw [hfun, integral_const_mul, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hshift : ∫ u in Set.Ioi u₀, Real.exp (-(u + s) ^ 2 / 2) =
        ∫ v in Set.Ioi (s + u₀), Real.exp (-v ^ 2 / 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have h := integral_add_right_eq_self (μ := volume) (f := (Set.Ioi (s + u₀)).indicator
        (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2))) s
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      by_cases hu : u₀ < u
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (by change s + u₀ < u + s; linarith)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (by change ¬ s + u₀ < u + s; linarith)]
    rw [hshift, gaussianQ_def]; ring
  rw [← hgauss_eval, integral_exp_neg_mul_Ici_eq_fubini ν hs u₀,
    integral_exp_neg_mul_Ici_eq_fubini (gaussianReal 0 1) hs u₀]
  have hIoi_int : IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t)) (Set.Ioi u₀) volume :=
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith : -s < 0) u₀).const_mul s
  have hint_sub : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t) * μ.real (Set.Icc u₀ t))
        (Set.Ioi u₀) volume :=
    fun μ _ ↦ by
      refine hIoi_int.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · have hmeas_r : Measurable fun t : ℝ ↦ μ.real (Set.Icc u₀ t) := by
          have hmono : Monotone fun t : ℝ ↦ μ.real (Set.Icc u₀ t) :=
            fun a b hab ↦ measureReal_mono (Set.Icc_subset_Icc_right hab)
          exact hmono.measurable
        exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).mul hmeas_r).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))
          measureReal_nonneg)]
        have hle1 : μ.real (Set.Icc u₀ t) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        exact mul_le_of_le_one_right (mul_nonneg hs.le (Real.exp_nonneg _)) hle1
  rw [← integral_sub (hint_sub ν) (hint_sub (gaussianReal 0 1))]
  have hIio_ν := measureReal_Iio_sub_cdf_le hbe u₀
  have hIio_g : (gaussianReal 0 1).real (Set.Iio u₀) = cdf (gaussianReal 0 1) u₀ := by
    have h := measureReal_Iio_sub_cdf_le (ν := gaussianReal 0 1) (Δ := 0) (fun t ↦ by
      rw [cdf_eq_real, sub_self, abs_zero]) u₀
    linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hIcc_diff : ∀ t ∈ Set.Ioi u₀,
      |ν.real (Set.Icc u₀ t) - (gaussianReal 0 1).real (Set.Icc u₀ t)| ≤ 2 * Δ := by
    intro t ht
    have hdecomp : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        μ.real (Set.Icc u₀ t) = μ.real (Set.Iic t) - μ.real (Set.Iio u₀) := fun μ _ ↦ by
      have hsub : Set.Iio u₀ ⊆ Set.Iic t := fun x hx ↦ le_trans (le_of_lt hx) (le_of_lt ht)
      have hdiff : Set.Iic t \ Set.Iio u₀ = Set.Icc u₀ t := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_Icc, not_lt]; tauto
      rw [← hdiff, measureReal_sdiff hsub measurableSet_Iio]
    rw [hdecomp ν, hdecomp (gaussianReal 0 1), hIio_g, ← cdf_eq_real (gaussianReal 0 1) t]
    have h1 := hbe t
    rw [show ν.real (Set.Iic t) - ν.real (Set.Iio u₀) -
        (cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) u₀) =
        (ν.real (Set.Iic t) - cdf (gaussianReal 0 1) t) -
        (ν.real (Set.Iio u₀) - cdf (gaussianReal 0 1) u₀) by ring]
    linarith [abs_sub (ν.real (Set.Iic t) - cdf (gaussianReal 0 1) t)
      (ν.real (Set.Iio u₀) - cdf (gaussianReal 0 1) u₀)]
  calc |∫ t in Set.Ioi u₀, (s * Real.exp (-s * t) * ν.real (Set.Icc u₀ t) -
          s * Real.exp (-s * t) * (gaussianReal 0 1).real (Set.Icc u₀ t))|
      ≤ ∫ t in Set.Ioi u₀, |s * Real.exp (-s * t) * ν.real (Set.Icc u₀ t) -
          s * Real.exp (-s * t) * (gaussianReal 0 1).real (Set.Icc u₀ t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi u₀, s * Real.exp (-s * t) * (2 * Δ) := by
        refine setIntegral_mono_on (((hint_sub ν).sub (hint_sub (gaussianReal 0 1))).abs)
          (hIoi_int.mul_const (2 * Δ)) measurableSet_Ioi fun t ht ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hIcc_diff t ht) (mul_nonneg hs.le (Real.exp_nonneg _))
    _ = 2 * Real.exp (-s * u₀) * Δ := by
        rw [integral_mul_const, integral_const_mul,
          integral_exp_mul_Ioi (a := -s) (by linarith : -s < 0) u₀]
        field_simp [hs.ne']

/-- Splitting a product measure `Measure.pi (fun _ : Fin n ↦ μ)` into the product of its first `m₁`
and remaining `m₂` coordinates (`m₁ + m₂ = n`) is measure-preserving. -/
theorem measurePreserving_finSplit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n m₁ m₂ : ℕ} (hsplit : m₁ + m₂ = n) :
    MeasurePreserving
      (fun x : Fin n → ℝ ↦
        (fun i : Fin m₁ ↦ x ⟨i.1, by omega⟩, fun j : Fin m₂ ↦ x ⟨m₁ + j.1, by omega⟩))
      (Measure.pi (fun _ : Fin n ↦ μ))
      ((Measure.pi (fun _ : Fin m₁ ↦ μ)).prod (Measure.pi (fun _ : Fin m₂ ↦ μ))) := by
  let p : Fin n → Prop := fun k ↦ k.1 < m₁
  let e₁ : {k : Fin n // p k} ≃ Fin m₁ :=
    { toFun := fun k ↦ ⟨k.1.1, k.2⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun i ↦ Fin.ext rfl }
  let e₂ : {k : Fin n // ¬ p k} ≃ Fin m₂ :=
    { toFun := fun k ↦ ⟨k.1.1 - m₁, by have := k.1.2; have := k.2; dsimp [p] at *; omega⟩
      invFun := fun j ↦ ⟨⟨m₁ + j.1, by omega⟩, by dsimp [p]; omega⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext (by
        have := k.2; dsimp [p] at *; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  have hmp0 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (μ := fun _ : Fin n ↦ μ) p
  have hmp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m₁ ↦ ℝ) e₁)
      (Measure.pi (fun _ : {k : Fin n // p k} ↦ μ)) (Measure.pi (fun _ : Fin m₁ ↦ μ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m₁ ↦ μ) e₁
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m₂ ↦ ℝ) e₂)
      (Measure.pi (fun _ : {k : Fin n // ¬ p k} ↦ μ)) (Measure.pi (fun _ : Fin m₂ ↦ μ)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m₂ ↦ μ) e₂
  have hcomp := (hmp1.prod hmp2).comp hmp0
  have heq : (Prod.map (MeasurableEquiv.piCongrLeft (fun _ : Fin m₁ ↦ ℝ) e₁)
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m₂ ↦ ℝ) e₂) ∘
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p) =
      fun x : Fin n → ℝ ↦
        (fun i : Fin m₁ ↦ x ⟨i.1, by omega⟩, fun j : Fin m₂ ↦ x ⟨m₁ + j.1, by omega⟩) := by
    funext x
    ext i
    · rfl
    · change Equiv.piCongrLeft (fun _ : Fin m₂ ↦ ℝ) e₂ (fun k ↦ x k.1) i = x ⟨m₁ + i.1, by omega⟩
      rw [Equiv.piCongrLeft_apply_eq_cast]
      rfl
  exact heq ▸ hcomp

/-- Coordinatewise pushforward of `Measure.pi (fun _ : Fin k ↦ ν)` by a measurable function
`f : ℝ → ℝ` equals `Measure.pi (fun _ : Fin k ↦ ν.map f)`. -/
theorem measurePreserving_piMap {ν : Measure ℝ} [IsProbabilityMeasure ν] (k : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurePreserving (fun y : Fin k → ℝ ↦ fun i : Fin k ↦ f (y i))
      (Measure.pi (fun _ : Fin k ↦ ν)) (Measure.pi (fun _ : Fin k ↦ ν.map f)) := by
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas : Measurable (fun y : Fin k → ℝ ↦ fun i : Fin k ↦ f (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun y : Fin k → ℝ ↦ fun i : Fin k ↦ f (y i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ f ⁻¹' s i) := by
    ext y; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

end ExponentialTailComparison

/-! ### 3. Exponential MGF and Bennett sum-of-squares tail bounds -/

section SumOfSquaresTails

/-- Product-measure exponential MGF upper bound: if `∫ exp (g u) ∂μ ≤ exp c` for a bounded
a.e.-measurable `g`, then `∫ y, exp (∑ i : Fin m, g (y i)) ∂(Measure.pi μ) ≤ exp (m * c)`. -/
theorem pi_integral_exp_sum_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {M c : ℝ} (hg_bd : ∀ᵐ u ∂μ, |g u| ≤ M)
    (hmgf : ∫ u, Real.exp (g u) ∂μ ≤ Real.exp c) :
    ∫ y : Fin m → ℝ, Real.exp (∑ i : Fin m, g (y i)) ∂(Measure.pi (fun _ : Fin m ↦ μ)) ≤
      Real.exp ((m : ℝ) * c) := by
  have hint : Integrable (fun u ↦ Real.exp (g u)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable
      (Real.exp M) (hg_bd.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp hu).2)
  have hfun : (fun y : Fin m → ℝ ↦ Real.exp (∑ i : Fin m, g (y i))) =
      fun y ↦ ∏ i : Fin m, Real.exp (g (y i)) := by
    ext y; rw [Real.exp_sum]
  rw [hfun, integral_fintype_prod_eq_prod (f := fun (_ : Fin m) u ↦ Real.exp (g u))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∫ u, Real.exp (g u) ∂μ) ^ m
      ≤ (Real.exp c) ^ m :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hmgf m
    _ = Real.exp ((m : ℝ) * c) := by rw [← Real.exp_nat_mul]

/-- Chernoff tail bound on `Fin m → ℝ` from a single-coordinate MGF bound. -/
theorem pi_prob_sum_ge_of_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {M c : ℝ} (hg_bd : ∀ᵐ u ∂μ, |g u| ≤ M)
    (hmgf : ∫ u, Real.exp (g u) ∂μ ≤ Real.exp c) (t : ℝ) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real {y : Fin m → ℝ | t ≤ ∑ i : Fin m, g (y i)} ≤
      Real.exp ((m : ℝ) * c - t) := by
  set Pμ := Measure.pi (fun _ : Fin m ↦ μ)
  set A : Set (Fin m → ℝ) := {y : Fin m → ℝ | t ≤ ∑ i : Fin m, g (y i)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i))
  have hint : Integrable (fun y : Fin m → ℝ ↦ Real.exp (∑ i : Fin m, g (y i))) Pμ := by
    have h1 : Integrable (fun u ↦ Real.exp (g u)) μ :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable
        (Real.exp M) (hg_bd.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr (abs_le.mp hu).2)
    have hprod := Integrable.fintype_prod (f := fun (_ : Fin m) u ↦ Real.exp (g u)) (fun _ ↦ h1)
    exact hprod.congr (Eventually.of_forall fun y ↦ (Real.exp_sum _ _).symm)
  have hmarkov : Real.exp t * Pμ.real A ≤
      ∫ y : Fin m → ℝ, Real.exp (∑ i : Fin m, g (y i)) ∂Pμ := by
    have h1 : Real.exp t * Pμ.real A = ∫ y in A, Real.exp t ∂Pμ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    calc ∫ y in A, Real.exp t ∂Pμ
        ≤ ∫ y in A, Real.exp (∑ i : Fin m, g (y i)) ∂Pμ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Pμ A))
            hint.integrableOn hA_meas fun y hy ↦ Real.exp_le_exp.mpr hy
      _ ≤ ∫ y, Real.exp (∑ i : Fin m, g (y i)) ∂Pμ :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  have hle := hmarkov.trans (pi_integral_exp_sum_le m hg_meas hg_bd hmgf)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos t), mul_comm]
  exact hle

/-- Lower-tail bound for partial sums of squares of bounded-support i.i.d. increments:
under the truncated-moment hypotheses with `0 ≤ x`, `0 < R ≤ exp (-32)`, `m ≤ n`, and `1 / 8 ≤ δ`,
`(Measure.pi (fun _ : Fin m ↦ μ)).real {y | ∑ i, y i ^ 2 ≤ m / n - δ} ≤ 10000 * R * gaussianQ x`. -/
theorem bounded_selfNorm_sqSum_lower_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) {x R δ : ℝ} (hx : 0 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32)) (hδ : 1 / 8 ≤ δ)
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * ∫ u, |u| ^ 3 ∂μ ≤ 2 * R / (1 + x) ^ 3) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real {y : Fin m → ℝ | ∑ i : Fin m, y i ^ 2 ≤ (m : ℝ) / n - δ} ≤
      10000 * R * gaussianQ x := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ge1 : (1 : ℝ) ≤ 1 + x := by linarith
  set a : ℝ := (1 + x)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr h1x_pos
  set s : ℝ := (1 + x) ^ 4 / (32 * R)
  have hs_pos : 0 < s := by positivity
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg u), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg u) hu 2)
  have hint3 : Integrable (fun u : ℝ ↦ |u| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg u) 3)]
        exact pow_le_pow_left₀ (abs_nonneg u) hu 3)
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-s * u ^ 2)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))
        |>.aestronglyMeasurable) 1
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  set m2 := ∫ u, u ^ 2 ∂μ
  set m3 := ∫ u, |u| ^ 3 ∂μ
  have hmgf : ∫ u, Real.exp (-s * u ^ 2) ∂μ ≤ Real.exp (-s * m2 + s ^ 2 / 2 * a * m3) := by
    have hpt : ∀ᵐ u ∂μ, Real.exp (-s * u ^ 2) ≤ 1 - s * u ^ 2 + s ^ 2 / 2 * a * |u| ^ 3 :=
      hsupp.mono fun u hu ↦ by
        have h1 := exp_neg_le_one_sub_add_sq_div_two (z := s * u ^ 2) (by positivity)
        have hu4 : (u ^ 2) ^ 2 ≤ a * |u| ^ 3 := by
          rw [show (u ^ 2) ^ 2 = |u| * |u| ^ 3 by rw [← sq_abs u]; ring]
          exact mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg u) 3)
        rw [show -s * u ^ 2 = -(s * u ^ 2) by ring]
        calc Real.exp (-(s * u ^ 2)) ≤ 1 - s * u ^ 2 + (s * u ^ 2) ^ 2 / 2 := h1
          _ = 1 - s * u ^ 2 + s ^ 2 / 2 * (u ^ 2) ^ 2 := by ring
          _ ≤ 1 - s * u ^ 2 + s ^ 2 / 2 * (a * |u| ^ 3) := by nlinarith [sq_nonneg s]
          _ = 1 - s * u ^ 2 + s ^ 2 / 2 * a * |u| ^ 3 := by ring
    have h12 : Integrable (fun u : ℝ ↦ 1 - s * u ^ 2) μ :=
      (integrable_const (1 : ℝ)).sub (hint2.const_mul s)
    have h3 : Integrable (fun u : ℝ ↦ s ^ 2 / 2 * a * |u| ^ 3) μ :=
      hint3.const_mul (s ^ 2 / 2 * a)
    have hmono : ∫ u : ℝ, Real.exp (-s * u ^ 2) ∂μ ≤
        ∫ u : ℝ, (1 - s * u ^ 2 + s ^ 2 / 2 * a * |u| ^ 3) ∂μ :=
      integral_mono_ae hint_exp (h12.add h3) hpt
    have hrhs_val : ∫ u : ℝ, (1 - s * u ^ 2 + s ^ 2 / 2 * a * |u| ^ 3) ∂μ =
        1 - s * m2 + s ^ 2 / 2 * a * m3 := by
      rw [integral_add h12 h3, integral_sub (integrable_const 1) (hint2.const_mul s),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    refine (hmono.trans_eq hrhs_val).trans ?_
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      Real.add_one_le_exp (-s * m2 + s ^ 2 / 2 * a * m3)
  have hset : {y : Fin m → ℝ | ∑ i : Fin m, y i ^ 2 ≤ (m : ℝ) / n - δ} =
      {y : Fin m → ℝ | -s * ((m : ℝ) / n - δ) ≤ ∑ i : Fin m, (-s * y i ^ 2)} := by
    ext y; simp only [Set.mem_ofPred_eq, ← Finset.mul_sum]
    constructor <;> intro h <;> nlinarith
  rw [hset]
  have hch := pi_prob_sum_ge_of_mgf (μ := μ) m (g := fun u ↦ -s * u ^ 2)
    (measurable_const.mul (measurable_id.pow_const 2)) (M := s * a ^ 2)
    (hsupp.mono fun u hu ↦ by
      rw [abs_mul, abs_neg, abs_of_pos hs_pos, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 2) hs_pos.le)
    hmgf (-s * ((m : ℝ) / n - δ))
  refine hch.trans ?_
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hm2_diff : 1 / (n : ℝ) - m2 ≤ 2 * R / ((n : ℝ) * (1 + x) ^ 2) := by
    have h1 := (abs_le.mp hm2).1
    have h2 : 1 - (n : ℝ) * m2 ≤ 2 * R / (1 + x) ^ 2 := by linarith
    have h3 := div_le_div_of_nonneg_right h2 hn_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne', div_div, mul_comm ((1 + x) ^ 2)] at h3
    exact h3
  have hm2_term : s * (m : ℝ) * (1 / (n : ℝ) - m2) ≤ s / 16 := by
    have hR16 : 2 * R / (1 + x) ^ 2 ≤ 1 / 16 := by
      have h2 : 1 ≤ (1 + x) ^ 2 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos h1x_pos)]; nlinarith
    have hmn_ratio : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hm_le
    calc s * (m : ℝ) * (1 / (n : ℝ) - m2)
        ≤ s * (m : ℝ) * (2 * R / ((n : ℝ) * (1 + x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hm2_diff (by positivity)
      _ = s * ((m : ℝ) / (n : ℝ)) * (2 * R / (1 + x) ^ 2) := by field_simp [hn_pos.ne']
      _ ≤ s * 1 * (1 / 16) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hmn_ratio hs_pos.le) hR16 (by positivity)
            (by positivity)
      _ = s / 16 := by ring
  have hm3_term : (m : ℝ) * (s ^ 2 / 2 * a * m3) ≤ s ^ 2 * R / (1 + x) ^ 4 := by
    have h1 : (m : ℝ) * m3 ≤ (n : ℝ) * m3 :=
      mul_le_mul_of_nonneg_right hm_le (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
    calc (m : ℝ) * (s ^ 2 / 2 * a * m3)
        = s ^ 2 / 2 * a * ((m : ℝ) * m3) := by ring
      _ ≤ s ^ 2 / 2 * a * (2 * R / (1 + x) ^ 3) :=
          mul_le_mul_of_nonneg_left (h1.trans hm3) (by positivity)
      _ = s ^ 2 * R / (1 + x) ^ 4 := by dsimp only [a]; field_simp [h1x_pos.ne']
  have hexp_bound : (m : ℝ) * (-s * m2 + s ^ 2 / 2 * a * m3) - (-s * ((m : ℝ) / n - δ)) ≤
      -(1 + x) ^ 4 / (1024 * R) := by
    have halg : (m : ℝ) * (-s * m2 + s ^ 2 / 2 * a * m3) - (-s * ((m : ℝ) / n - δ)) =
        -s * δ + s * (m : ℝ) * (1 / (n : ℝ) - m2) + (m : ℝ) * (s ^ 2 / 2 * a * m3) := by
      field_simp [hn_pos.ne']; ring
    rw [halg]
    have hs_eval : -s / 16 + s ^ 2 * R / (1 + x) ^ 4 = -(1 + x) ^ 4 / (1024 * R) := by
      dsimp only [s]; field_simp [hR0.ne', h1x_pos.ne']; ring
    nlinarith [hm2_term, hm3_term, hs_eval]
  have hsplit_exp : -(1 + x) ^ 4 / (1024 * R) ≤ -(1 + x) ^ 2 - 1 / (2048 * R) := by
    have h1 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ h1x_ge1
    have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by nlinarith [sq_nonneg (1 + x)]
    have h4 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 / (2048 * R) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h5 : 1 / (2048 * R) ≤ (1 + x) ^ 4 / (2048 * R) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith [show -(1 + x) ^ 4 / (1024 * R) =
      -((1 + x) ^ 4 / (2048 * R)) - (1 + x) ^ 4 / (2048 * R) by ring]
  have hexp_inv : Real.exp (-(1 / (2048 * R))) ≤ 2048 * R := by
    have h1 : 1 / (2048 * R) ≤ Real.exp (1 / (2048 * R)) := by
      linarith [Real.add_one_le_exp (1 / (2048 * R))]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    simpa [one_div] using h1
  have htail_q := exp_neg_one_add_sq_le_three_mul_gaussianQ hx
  calc Real.exp ((m : ℝ) * (-s * m2 + s ^ 2 / 2 * a * m3) - (-s * ((m : ℝ) / n - δ)))
      ≤ Real.exp (-(1 + x) ^ 2 - 1 / (2048 * R)) :=
        Real.exp_le_exp.mpr (hexp_bound.trans hsplit_exp)
    _ = Real.exp (-(1 + x) ^ 2) * Real.exp (-(1 / (2048 * R))) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ (3 * gaussianQ x) * (2048 * R) :=
        mul_le_mul htail_q hexp_inv (Real.exp_nonneg _)
          (mul_nonneg (by norm_num) (gaussianQ_nonneg x))
    _ ≤ 10000 * R * gaussianQ x := by nlinarith [gaussianQ_nonneg x]

/-- Upper-tail bound for partial sums of squares of bounded-support i.i.d. increments at `6 ≤ x`:
`(Measure.pi (fun _ : Fin m ↦ μ)).real {y | m / n + 1 / 8 ≤ ∑ i, y i ^ 2}` is at most
`100 * R * gaussianQ x`. -/
theorem bounded_selfNorm_sqSum_upper_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) {x R : ℝ} (hx : 6 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * ∫ u, |u| ^ 3 ∂μ ≤ 2 * R / (1 + x) ^ 3) :
    (Measure.pi (fun _ : Fin m ↦ μ)).real
        {y : Fin m → ℝ | (m : ℝ) / n + 1 / 8 ≤ ∑ i : Fin m, y i ^ 2} ≤
      100 * R * gaussianQ x := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1x_pos : 0 < 1 + x := by linarith
  set a : ℝ := (1 + x)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr h1x_pos
  set u : ℝ := Real.log R⁻¹
  have hu_ge32 : 32 ≤ u := by
    rw [show u = Real.log R⁻¹ from rfl, Real.le_log_iff_exp_le (inv_pos.mpr hR0)]
    have h1 := inv_anti₀ hR0 hR_le
    rwa [Real.exp_neg, inv_inv] at h1
  have hu_pos : 0 < u := by linarith
  have hexp_u : Real.exp u = R⁻¹ := Real.exp_log (inv_pos.mpr hR0)
  set s : ℝ := u * (1 + x) ^ 2
  have hs_pos : 0 < s := by positivity
  have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (a ^ 2)
      (hsupp.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg y), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg y) hy 2)
  have hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ :=
    Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable (a ^ 3)
      (hsupp.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg y) 3)]
        exact pow_le_pow_left₀ (abs_nonneg y) hy 3)
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (s * y ^ 2)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))
        |>.aestronglyMeasurable) (Real.exp u)
      (hsupp.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        have hsq : y ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
        calc s * y ^ 2 ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hsq hs_pos.le
          _ = u := by dsimp only [s, a]; field_simp [h1x_pos.ne'])
  set m2 := ∫ y, y ^ 2 ∂μ
  set m3 := ∫ y, |y| ^ 3 ∂μ
  have hmgf : ∫ y, Real.exp (s * y ^ 2) ∂μ ≤
      Real.exp (s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3) := by
    have hpt : ∀ᵐ y ∂μ, Real.exp (s * y ^ 2) ≤
        1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * a * |y| ^ 3 :=
      hsupp.mono fun y hy ↦ by
        have hsy_le : s * y ^ 2 ≤ u := by
          have hsq : y ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
          calc s * y ^ 2 ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hsq hs_pos.le
            _ = u := by dsimp only [s, a]; field_simp [h1x_pos.ne']
        have h1 := exp_le_one_add_add_div_sq (by positivity) hsy_le hu_pos
        have hy4 : (y ^ 2) ^ 2 ≤ a * |y| ^ 3 := by
          rw [show (y ^ 2) ^ 2 = |y| * |y| ^ 3 by rw [← sq_abs y]; ring]
          exact mul_le_mul_of_nonneg_right hy (pow_nonneg (abs_nonneg y) 3)
        have hcoef_nn : 0 ≤ Real.exp u / u ^ 2 * s ^ 2 := by positivity
        have hterm : Real.exp u / u ^ 2 * s ^ 2 * (y ^ 2) ^ 2 ≤
            Real.exp u / u ^ 2 * s ^ 2 * (a * |y| ^ 3) :=
          mul_le_mul_of_nonneg_left hy4 hcoef_nn
        calc Real.exp (s * y ^ 2)
            ≤ 1 + s * y ^ 2 + (Real.exp u / u ^ 2) * (s * y ^ 2) ^ 2 := h1
          _ = 1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * (y ^ 2) ^ 2 := by ring
          _ ≤ 1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * (a * |y| ^ 3) := by linarith
          _ = 1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * a * |y| ^ 3 := by ring
    have h12 : Integrable (fun y : ℝ ↦ 1 + s * y ^ 2) μ :=
      (integrable_const (1 : ℝ)).add (hint2.const_mul s)
    have h3 : Integrable (fun y : ℝ ↦ (Real.exp u / u ^ 2) * s ^ 2 * a * |y| ^ 3) μ :=
      hint3.const_mul ((Real.exp u / u ^ 2) * s ^ 2 * a)
    have hmono : ∫ y : ℝ, Real.exp (s * y ^ 2) ∂μ ≤
        ∫ y : ℝ, (1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * a * |y| ^ 3) ∂μ :=
      integral_mono_ae hint_exp (h12.add h3) hpt
    have hrhs_val : ∫ y : ℝ, (1 + s * y ^ 2 + (Real.exp u / u ^ 2) * s ^ 2 * a * |y| ^ 3) ∂μ =
        1 + s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3 := by
      rw [integral_add h12 h3, integral_add (integrable_const 1) (hint2.const_mul s),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    refine (hmono.trans_eq hrhs_val).trans ?_
    simpa [add_assoc, add_comm, add_left_comm] using
      Real.add_one_le_exp (s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3)
  have hset : {y : Fin m → ℝ | (m : ℝ) / n + 1 / 8 ≤ ∑ i : Fin m, y i ^ 2} =
      {y : Fin m → ℝ | s * ((m : ℝ) / n + 1 / 8) ≤ ∑ i : Fin m, (s * y i ^ 2)} := by
    ext y; simp only [Set.mem_ofPred_eq, ← Finset.mul_sum]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hs_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hs_pos⟩
  rw [hset]
  have hch := pi_prob_sum_ge_of_mgf (μ := μ) m (g := fun y ↦ s * y ^ 2)
    (measurable_const.mul (measurable_id.pow_const 2)) (M := u)
    (hsupp.mono fun y hy ↦ by
      rw [abs_of_nonneg (mul_nonneg hs_pos.le (sq_nonneg y))]
      have hsq : y ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      calc s * y ^ 2 ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hsq hs_pos.le
        _ = u := by dsimp only [s, a]; field_simp [h1x_pos.ne'])
    hmgf (s * ((m : ℝ) / n + 1 / 8))
  refine hch.trans ?_
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hm2_diff : m2 - 1 / (n : ℝ) ≤ 2 * R / ((n : ℝ) * (1 + x) ^ 2) := by
    have h1 := (abs_le.mp hm2).2
    have h2 : (n : ℝ) * m2 - 1 ≤ 2 * R / (1 + x) ^ 2 := by linarith only [h1]
    have h3 := div_le_div_of_nonneg_right h2 hn_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne', div_div, mul_comm ((1 + x) ^ 2)] at h3
    exact h3
  have hm2_term : s * (m : ℝ) * (m2 - 1 / (n : ℝ)) ≤ 1 := by
    have huR : 2 * u * R ≤ 1 := by
      have h4 : u / 2 ≤ Real.exp (u / 2) := by linarith only [Real.add_one_le_exp (u / 2)]
      have hsq : Real.exp (u / 2) ^ 2 = R⁻¹ := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring, hexp_u]
      have heu2 : Real.exp (u / 2) ≤ (4 : ℝ)⁻¹ * R⁻¹ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (inv_nonneg.mpr hR0.le))
        rw [hsq, mul_pow, inv_pow, show (R⁻¹) ^ 2 = R⁻¹ * R⁻¹ by ring]
        have h16 : (16 : ℝ) ≤ R⁻¹ := by
          have hinv := inv_anti₀ hR0 hR_2048; norm_num at hinv; linarith only [hinv]
        have hRi : 0 < R⁻¹ := inv_pos.mpr hR0
        nlinarith only [h16, hRi]
      have h5 : 2 * u ≤ R⁻¹ := by linarith only [h4, heu2]
      have h6 := mul_le_mul_of_nonneg_right h5 hR0.le
      rwa [inv_mul_cancel₀ hR0.ne'] at h6
    have hmn_ratio : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hm_le
    calc s * (m : ℝ) * (m2 - 1 / (n : ℝ))
        ≤ s * (m : ℝ) * (2 * R / ((n : ℝ) * (1 + x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hm2_diff (mul_nonneg hs_pos.le (Nat.cast_nonneg m))
      _ = ((m : ℝ) / (n : ℝ)) * (2 * u * R) := by
          dsimp only [s]; field_simp [hn_pos.ne', h1x_pos.ne']
      _ ≤ 1 * 1 := mul_le_mul hmn_ratio huR (mul_nonneg (mul_nonneg zero_le_two hu_pos.le) hR0.le)
          zero_le_one
      _ = 1 := one_mul 1
  have hm3_term : (m : ℝ) * ((Real.exp u / u ^ 2) * s ^ 2 * a * m3) ≤ 2 := by
    have h1 : (m : ℝ) * m3 ≤ (n : ℝ) * m3 :=
      mul_le_mul_of_nonneg_right hm_le (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
    calc (m : ℝ) * ((Real.exp u / u ^ 2) * s ^ 2 * a * m3)
        = (Real.exp u / u ^ 2) * s ^ 2 * a * ((m : ℝ) * m3) := by ring
      _ ≤ (Real.exp u / u ^ 2) * s ^ 2 * a * (2 * R / (1 + x) ^ 3) :=
          mul_le_mul_of_nonneg_left (h1.trans hm3) (by positivity)
      _ = 2 := by
          rw [hexp_u]; dsimp only [s, a]
          field_simp [hR0.ne', hu_pos.ne', h1x_pos.ne']
  have hexp_bound : (m : ℝ) * (s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3) -
      s * ((m : ℝ) / n + 1 / 8) ≤ 3 - u - (1 + x) ^ 2 := by
    have halg : (m : ℝ) * (s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3) -
        s * ((m : ℝ) / n + 1 / 8) =
        -s / 8 + s * (m : ℝ) * (m2 - 1 / (n : ℝ)) +
          (m : ℝ) * ((Real.exp u / u ^ 2) * s ^ 2 * a * m3) := by
      field_simp [hn_pos.ne']; ring
    rw [halg]
    have h1x_sq : (49 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have hs8 : u + (1 + x) ^ 2 ≤ s / 8 := by
      dsimp only [s]
      have hA : u ≤ u * (1 + x) ^ 2 / 16 := by nlinarith only [hu_pos, h1x_sq]
      have hB : (1 + x) ^ 2 ≤ u * (1 + x) ^ 2 / 16 := by nlinarith only [hu_ge32, h1x_sq]
      linarith only [hA, hB]
    linarith only [hm2_term, hm3_term, hs8]
  have htail_q := exp_neg_one_add_sq_le_three_mul_gaussianQ (by linarith only [hx] : 0 ≤ x)
  have he3 : Real.exp 3 ≤ 25 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have he : Real.exp 1 ≤ 2.8 := by linarith only [Real.exp_one_lt_d9]
    calc (Real.exp 1) ^ 3 ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_nonneg _) he 3
      _ ≤ 25 := by norm_num
  calc Real.exp ((m : ℝ) * (s * m2 + (Real.exp u / u ^ 2) * s ^ 2 * a * m3) -
          s * ((m : ℝ) / n + 1 / 8))
      ≤ Real.exp (3 - u - (1 + x) ^ 2) := Real.exp_le_exp.mpr hexp_bound
    _ = Real.exp 3 * Real.exp (-u) * Real.exp (-(1 + x) ^ 2) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    _ = Real.exp 3 * R * Real.exp (-(1 + x) ^ 2) := by
        rw [Real.exp_neg, hexp_u, inv_inv]
    _ ≤ 25 * R * (3 * gaussianQ x) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right he3 hR0.le) htail_q (Real.exp_nonneg _)
          (mul_nonneg (by norm_num) hR0.le)
    _ ≤ 100 * R * gaussianQ x := by
        have hq := gaussianQ_nonneg x
        nlinarith only [hR0, hq]

end SumOfSquaresTails

end ProbabilityTheory
