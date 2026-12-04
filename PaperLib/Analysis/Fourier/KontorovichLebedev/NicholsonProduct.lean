module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Macdonald Quadratic Product and Nicholson–Macdonald Integrals

Integral representations for `K_{i τ}(x) ^ 2` (`x > 0`, `τ : ℝ`) and the improper
`J_1`–`cos(2 τ arsinh y)` oscillatory integral in Kontorovich–Lebedev inversion:

* `PaperLib.Real.integrableOn_besselKImag_div_sqrt_sub_one`,
  `PaperLib.Real.besselKImag_sq_eq_integral_Ioi_one`:
  `K_{i τ}(x) ^ 2 = 2 * ∫ y in Ioi 1, K_{2 i τ}(2 x y) / √(y ^ 2 - 1)` for `x > 0`, `τ : ℝ`.
* `PaperLib.Real.integrableOn_besselJ_zero_mul_sin`,
  `PaperLib.Real.besselKImag_sq_eq_integral_besselJ_zero`:
  `K_{i τ}(x) ^ 2 = (π / sinh(π τ)) * ∫ t in Ioi 0, J_0(2 x sinh t) * sin(2 τ t)` for
  `x > 0`, `τ > 0`.
* `PaperLib.Real.tendsto_integral_besselJ_one_mul_cos_arsinh`:
  `1 - 2 x ∫_0^R J_1(2 x y) cos(2 τ arsinh y) dy → (2 τ / π) sinh(π τ) K_{i τ}(x) ^ 2` as
  `R → ∞` for `x > 0`, `τ > 0`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ComplexConjugate Interval

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Macdonald quadratic product integral -/

private lemma integrable_of_even_Ioi {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi 0))
    (heven : ∀ t : ℝ, f (-t) = f t) : Integrable f := by
  have hIic : IntegrableOn f (Iic 0) := by
    have hIci : IntegrableOn f (Ici 0) := hf_int.congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg : IntegrableOn (f ∘ Homeomorph.neg ℝ) ((Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ)) volume ↔
        IntegrableOn f (Iic (0 : ℝ)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext t; simp
    rw [hpre] at hneg
    exact hneg.mp (hIci.congr_fun (fun t _ ↦ by
      simpa [Function.comp_def] using (heven t).symm) measurableSet_Ici)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hf_int

private lemma integrable_exp_neg_mul_cosh_mul_cos (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t)) :=
  integrable_of_even_Ioi (integrableOn_exp_neg_mul_cosh_mul_cos hy) fun t ↦ by
    simp [cosh_neg, mul_neg, cos_neg]

private lemma integral_univ_exp_neg_mul_cosh_mul_cos (r : ℝ) {y : ℝ} (_hy : 0 < y) :
    ∫ t : ℝ, exp (-y * cosh t) * cos (r * t) = 2 * besselKImag r y := by
  have habs := integral_comp_abs (f := fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t))
  rw [(by ext t; rcases le_or_gt 0 t with ht | ht <;> simp [abs_of_nonneg, abs_of_neg, cosh_neg,
    mul_neg, cos_neg, ht] : (fun t : ℝ ↦ exp (-y * cosh |t|) * cos (r * |t|)) =
      fun t : ℝ ↦ exp (-y * cosh t) * cos (r * t))] at habs
  simpa [besselKImag_def] using habs

private lemma integrableOn_inv_sqrt_sq_sub_one_Ioc :
    IntegrableOn (fun y : ℝ ↦ (√(y ^ 2 - 1))⁻¹) (Ioc 1 2) := by
  have hshift : IntegrableOn (fun y : ℝ ↦ (y - 1) ^ (-(1 / 2 : ℝ))) (Ioc 1 2) := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_right 1)
    rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)).mp h1
  refine hshift.mono'
    ((by fun_prop : Continuous fun y : ℝ ↦ √(y ^ 2 - 1)).measurable.inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy1 : 0 < y - 1 := sub_pos.mpr hy.1
  rw [norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)), rpow_neg hy1.le, ← sqrt_eq_rpow]
  exact inv_anti₀ (sqrt_pos.mpr hy1) (sqrt_le_sqrt (by nlinarith [hy.1]))

/-- For `0 < x` and `τ : ℝ`, the quadratic-product kernel
`y ↦ besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1)` is integrable on `(1, ∞)`. -/
theorem integrableOn_besselKImag_div_sqrt_sub_one {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1)) (Ioi 1) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1)) (Ioi 1) :=
    ContinuousOn.div ((continuousOn_besselKImag_Ioi (2 * τ)).comp
      (continuous_const.mul continuous_id).continuousOn
      fun y (hy : 1 < y) ↦ by simp only [mem_Ioi]; positivity)
      (by fun_prop) fun y (hy : 1 < y) ↦ (sqrt_pos.mpr (by nlinarith)).ne'
  have hIoc : IntegrableOn (fun y : ℝ ↦ besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1))
      (Ioc 1 2) := by
    refine (integrableOn_inv_sqrt_sq_sub_one_Ioc.const_mul (besselK 0 (2 * x))).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((abs_besselKImag_le_besselK_zero (2 * τ) (by nlinarith [hy.1])).trans
        (besselK_anti_right 0 (by positivity) (by nlinarith [hy.1])))
      (inv_nonneg.mpr (sqrt_nonneg _))
  have hIoi2 : IntegrableOn (fun y : ℝ ↦ besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1))
      (Ioi 2) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(2 * x) < 0) 2).const_mul
      √(π / (4 * x))).mono'
      ((hcont.mono (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 2 < y)
    have hsqrt1 : 1 ≤ √(y ^ 2 - 1) := one_le_sqrt.mpr (by nlinarith)
    rw [norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hsqrt1)]
    calc |besselKImag (2 * τ) (2 * x * y)| / √(y ^ 2 - 1)
        ≤ |besselKImag (2 * τ) (2 * x * y)| := div_le_self (abs_nonneg _) hsqrt1
      _ ≤ √(π / (2 * (2 * x * y))) * exp (-(2 * x * y)) :=
          abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg (2 * τ) (by nlinarith)
      _ ≤ √(π / (4 * x)) * exp (-(2 * x) * y) := by
          rw [show -(2 * x * y) = -(2 * x) * y by ring]
          exact mul_le_mul_of_nonneg_right
            (sqrt_le_sqrt (div_le_div_of_nonneg_left pi_pos.le (by positivity) (by nlinarith)))
            (exp_pos _).le
  rw [← Ioc_union_Ioi_eq_Ioi one_le_two]; exact hIoc.union hIoi2

private lemma cosh_image_Ioi_zero : cosh '' (Ioi (0 : ℝ)) = Ioi (1 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ ?_, fun hy ↦ ⟨arcosh y, arcosh_pos hy, cosh_arcosh hy.le⟩⟩
  have h1 : 0 < (exp w - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (one_lt_exp_iff.mpr hw).ne')
  have h2 : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq]; nlinarith [exp_pos w, exp_pos (-w)]

private lemma injOn_cosh_Ioi_zero : InjOn cosh (Ioi (0 : ℝ)) :=
  (strictMonoOn_of_deriv_pos (convex_Ioi 0) continuous_cosh.continuousOn fun w hw ↦ by
    rw [interior_Ioi] at hw; rw [Real.deriv_cosh]; exact sinh_pos_iff.mpr hw).injOn

private lemma abs_sinh_mul_div_sqrt_cosh_sq_sub_one {w : ℝ} (hw : 0 < w) (c : ℝ) :
    |sinh w| * (c / √(cosh w ^ 2 - 1)) = c := by
  have hsinh : 0 < sinh w := sinh_pos_iff.mpr hw
  have hsq : √(cosh w ^ 2 - 1) = sinh w := by
    rw [show cosh w ^ 2 - 1 = sinh w ^ 2 by linear_combination cosh_sq_sub_sinh_sq w,
      sqrt_sq hsinh.le]
  rw [abs_of_pos hsinh, hsq, mul_div_cancel₀ _ hsinh.ne']

private lemma integrableOn_besselKImag_cosh {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    IntegrableOn (fun w : ℝ ↦ besselKImag (2 * τ) (2 * x * cosh w)) (Ioi 0) := by
  have h := integrableOn_besselKImag_div_sqrt_sub_one hx τ
  rw [← cosh_image_Ioi_zero, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (hasDerivAt_cosh w).hasDerivWithinAt) injOn_cosh_Ioi_zero] at h
  exact h.congr_fun (fun w (hw : 0 < w) ↦ by
    dsimp only; rw [smul_eq_mul, abs_sinh_mul_div_sqrt_cosh_sq_sub_one hw]) measurableSet_Ioi

private lemma integral_Ioi_one_div_sqrt_eq_cosh (x τ : ℝ) :
    (∫ y in Ioi (1 : ℝ), besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1)) =
      ∫ w in Ioi (0 : ℝ), besselKImag (2 * τ) (2 * x * cosh w) := by
  rw [← cosh_image_Ioi_zero, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (hasDerivAt_cosh w).hasDerivWithinAt) injOn_cosh_Ioi_zero]
  exact setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ by
    rw [smul_eq_mul, abs_sinh_mul_div_sqrt_cosh_sq_sub_one hw]

private lemma integral_univ_besselKImag_cosh_eq_two_mul (x τ : ℝ) :
    (∫ w : ℝ, besselKImag (2 * τ) (2 * x * cosh w)) =
      2 * ∫ w in Ioi (0 : ℝ), besselKImag (2 * τ) (2 * x * cosh w) := by
  have habs := integral_comp_abs (f := fun w : ℝ ↦ besselKImag (2 * τ) (2 * x * cosh w))
  rwa [(by ext w; rcases le_or_gt 0 w with hw | hw <;> simp [abs_of_nonneg, abs_of_neg, cosh_neg,
    hw] : (fun w : ℝ ↦ besselKImag (2 * τ) (2 * x * cosh |w|)) =
      fun w : ℝ ↦ besselKImag (2 * τ) (2 * x * cosh w))] at habs

private lemma four_mul_besselKImag_sq_eq {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    4 * besselKImag τ x ^ 2 = 4 * ∫ w : ℝ, besselKImag (2 * τ) (2 * x * cosh w) := by
  let f : ℝ → ℝ := fun t ↦ exp (-x * cosh t) * cos (τ * t)
  have hf : Integrable f := integrable_exp_neg_mul_cosh_mul_cos τ hx
  have h4 : 4 * besselKImag τ x ^ 2 = ∫ u : ℝ, ∫ v : ℝ, f u * f v := by
    have h1 := integral_univ_exp_neg_mul_cosh_mul_cos τ hx
    calc 4 * besselKImag τ x ^ 2 = (2 * besselKImag τ x) * (2 * besselKImag τ x) := by ring
      _ = (∫ u : ℝ, f u) * (∫ v : ℝ, f v) := by rw [h1]
      _ = ∫ u : ℝ, ∫ v : ℝ, f u * f v := by simp_rw [integral_const_mul, integral_mul_const]
  have hshift1 : (∫ u : ℝ, ∫ v : ℝ, f u * f v) = ∫ d : ℝ, ∫ v : ℝ, f (d + v) * f v := by
    have hinner : (fun v : ℝ ↦ ∫ u : ℝ, f u * f v) = fun v : ℝ ↦ ∫ d : ℝ, f (d + v) * f v :=
      funext fun v ↦ (integral_add_right_eq_self (fun u ↦ f u * f v) v).symm
    have hshear : Integrable (Function.uncurry fun v d : ℝ ↦ f (d + v) * f v)
        (volume.prod volume) := by
      rw [integrable_prod_iff (by fun_prop)]
      refine ⟨Eventually.of_forall fun v ↦ (hf.comp_add_right v).mul_const (f v), ?_⟩
      refine (hf.norm.mul_const (∫ u : ℝ, ‖f u‖)).congr (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]; simp_rw [norm_mul, integral_mul_const]
      rw [integral_add_right_eq_self (fun u ↦ ‖f u‖) v, mul_comm]
    rw [integral_integral_swap (hf.mul_prod hf), hinner, integral_integral_swap hshear]
  have hshift2 : (∫ d : ℝ, ∫ v : ℝ, f (d + v) * f v) =
      2 * ∫ s : ℝ, ∫ w : ℝ, f (s + w) * f (s - w) := by
    have hinner1 : (fun d : ℝ ↦ ∫ v : ℝ, f (d + v) * f v) =
        fun d : ℝ ↦ ∫ s : ℝ, f (s + d / 2) * f (s - d / 2) := funext fun d ↦ by
      rw [← integral_sub_right_eq_self (fun v ↦ f (d + v) * f v) (d / 2)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by
        dsimp only; rw [show d + (s - d / 2) = s + d / 2 by ring])
    have hint2 : Integrable (Function.uncurry fun d s : ℝ ↦ f (s + d / 2) * f (s - d / 2))
        (volume.prod volume) := by
      let g₁ : ℝ → ℝ := fun d ↦ exp (-(x / 2) * cosh (d / 2))
      let g₂ : ℝ → ℝ := fun s ↦ exp (-(x / 2) * cosh s)
      have hg₂ : Integrable g₂ := by
        simpa [g₂] using integrable_exp_neg_mul_cosh_mul_cos 0 (half_pos hx)
      have hg₁ : Integrable g₁ := by
        convert hg₂.comp_mul_right' (inv_ne_zero two_ne_zero) using 1
        ext d; simp only [g₁, g₂, div_eq_mul_inv]
      refine (hg₁.mul_prod hg₂).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, f, g₁, g₂]
      rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have hcosh_sum : cosh (p.2 + p.1 / 2) + cosh (p.2 - p.1 / 2) =
          2 * cosh (p.1 / 2) * cosh p.2 := by rw [cosh_add, cosh_sub]; ring
      have hexp_eq : exp (-x * cosh (p.2 + p.1 / 2)) * exp (-x * cosh (p.2 - p.1 / 2)) =
          exp (-2 * x * cosh (p.1 / 2) * cosh p.2) := by
        rw [← exp_add]; congr 1; linear_combination -x * hcosh_sum
      have hexp_le : exp (-2 * x * cosh (p.1 / 2) * cosh p.2) ≤
          exp (-(x / 2) * cosh (p.1 / 2)) * exp (-(x / 2) * cosh p.2) := by
        rw [← exp_add]; refine exp_le_exp.mpr ?_
        have hch : cosh (p.1 / 2) + cosh p.2 ≤ 4 * cosh (p.1 / 2) * cosh p.2 := by
          nlinarith [one_le_cosh (p.1 / 2), one_le_cosh p.2]
        nlinarith [hx]
      calc exp (-x * cosh (p.2 + p.1 / 2)) * |cos (τ * (p.2 + p.1 / 2))| *
              (exp (-x * cosh (p.2 - p.1 / 2)) * |cos (τ * (p.2 - p.1 / 2))|)
          ≤ exp (-x * cosh (p.2 + p.1 / 2)) * 1 * (exp (-x * cosh (p.2 - p.1 / 2)) * 1) := by
            gcongr <;> exact abs_cos_le_one _
        _ ≤ exp (-(x / 2) * cosh (p.1 / 2)) * exp (-(x / 2) * cosh p.2) := by
            linarith [hexp_eq, hexp_le]
    rw [hinner1, integral_integral_swap hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hscale := Measure.integral_comp_mul_left
      (fun d : ℝ ↦ f (s + d / 2) * f (s - d / 2)) (2 : ℝ)
    simp only [smul_eq_mul, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      abs_inv, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hscale
    dsimp only; linarith [hscale]
  have hident : ∀ s w : ℝ, 2 * (f (s + w) * f (s - w)) =
      exp (-(2 * x * cosh w) * cosh s) * cos (2 * τ * s) +
        exp (-(2 * x * cosh s) * cosh w) * cos (2 * τ * w) := fun s w ↦ by
    dsimp only [f]
    have hcosh : cosh (s + w) + cosh (s - w) = 2 * cosh w * cosh s := by
      rw [cosh_add, cosh_sub]; ring
    have hcos : 2 * (cos (τ * (s + w)) * cos (τ * (s - w))) =
        cos (2 * τ * s) + cos (2 * τ * w) := by
      rw [show 2 * τ * s = τ * (s + w) + τ * (s - w) by ring,
        show 2 * τ * w = τ * (s + w) - τ * (s - w) by ring, cos_add, cos_sub]; ring
    have hexp : exp (-x * cosh (s + w)) * exp (-x * cosh (s - w)) =
        exp (-(2 * x * cosh w) * cosh s) := by
      rw [← exp_add]; congr 1; linear_combination -x * hcosh
    calc 2 * (exp (-x * cosh (s + w)) * cos (τ * (s + w)) *
            (exp (-x * cosh (s - w)) * cos (τ * (s - w))))
        = (exp (-x * cosh (s + w)) * exp (-x * cosh (s - w))) *
            (2 * (cos (τ * (s + w)) * cos (τ * (s - w)))) := by ring
      _ = exp (-(2 * x * cosh w) * cosh s) * cos (2 * τ * s) +
            exp (-(2 * x * cosh s) * cosh w) * cos (2 * τ * w) := by
          rw [hexp, hcos, mul_add]; congr 2; ring_nf
  let G : ℝ → ℝ → ℝ := fun s w ↦ exp (-(2 * x * cosh w) * cosh s) * cos (2 * τ * s)
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    let g₀ : ℝ → ℝ := fun t ↦ exp (-x * cosh t)
    have hg₀ : Integrable g₀ := by simpa [g₀] using integrable_exp_neg_mul_cosh_mul_cos 0 hx
    refine (hg₀.mul_prod hg₀).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, G, g₀]; rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
    rw [← exp_add]; refine exp_le_exp.mpr ?_
    have hch : cosh p.1 + cosh p.2 ≤ 2 * cosh p.2 * cosh p.1 := by
      nlinarith [one_le_cosh p.1, one_le_cosh p.2]
    nlinarith [hx]
  have hG1 : ∀ s : ℝ, Integrable (G s) := fun s ↦ by
    have hbase : Integrable (fun w : ℝ ↦ exp (-(2 * x * cosh s) * cosh w)) := by
      simpa using integrable_exp_neg_mul_cosh_mul_cos 0 (mul_pos (by positivity) (cosh_pos s))
    exact (hbase.congr (Eventually.of_forall fun w ↦ by dsimp only; congr 1; ring)).mul_const _
  have hG2 : ∀ s : ℝ, Integrable (fun w : ℝ ↦ G w s) := fun s ↦
    integrable_exp_neg_mul_cosh_mul_cos (2 * τ) (mul_pos (by positivity) (cosh_pos s))
  have hG_eval : (∫ s : ℝ, ∫ w : ℝ, G s w) = 2 * ∫ w : ℝ, besselKImag (2 * τ) (2 * x * cosh w) := by
    rw [integral_integral_swap hG_int, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w ↦
      integral_univ_exp_neg_mul_cosh_mul_cos (2 * τ) (mul_pos (by positivity) (cosh_pos w)))
  have hG_swap_eval : (∫ s : ℝ, ∫ w : ℝ, G w s) =
      2 * ∫ s : ℝ, besselKImag (2 * τ) (2 * x * cosh s) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s ↦
      integral_univ_exp_neg_mul_cosh_mul_cos (2 * τ) (mul_pos (by positivity) (cosh_pos s)))
  rw [h4, hshift1, hshift2, ← integral_const_mul]
  have hcongr : (fun s : ℝ ↦ 2 * ∫ w : ℝ, f (s + w) * f (s - w)) =
      fun s : ℝ ↦ (∫ w : ℝ, G s w) + (∫ w : ℝ, G w s) := funext fun s ↦ by
    rw [← integral_const_mul, ← integral_add (hG1 s) (hG2 s)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ hident s w)
  rw [hcongr,
    integral_add (f := fun s ↦ ∫ w, G s w) (g := fun s ↦ ∫ w, G w s)
      hG_int.integral_prod_left hG_int.swap.integral_prod_left,
    hG_eval, hG_swap_eval]; ring

/-- **Macdonald quadratic product integral**: for every `x > 0` and `τ : ℝ`,
`K_{i τ}(x) ^ 2 = 2 * ∫ y in Ioi 1, K_{2 i τ}(2 x y) / √(y ^ 2 - 1)`. -/
theorem besselKImag_sq_eq_integral_Ioi_one {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    besselKImag τ x ^ 2 =
      2 * ∫ y in Ioi (1 : ℝ), besselKImag (2 * τ) (2 * x * y) / √(y ^ 2 - 1) := by
  have h4 := four_mul_besselKImag_sq_eq hx τ
  rw [integral_univ_besselKImag_cosh_eq_two_mul x τ, ← integral_Ioi_one_div_sqrt_eq_cosh x τ] at h4
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (h4.trans (by ring))

/-! ### 2. Nicholson–Macdonald integral representation -/

/-- For `0 < x` and `τ : ℝ`, `t ↦ besselJ 0 (2 * x * sinh t) * sin (2 * τ * t)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_besselJ_zero_mul_sin {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ besselJ 0 (2 * x * sinh t) * sin (2 * τ * t)) (Ioi 0) := by
  have hJ0 : Continuous fun t : ℝ ↦ besselJ 0 (2 * x * sinh t) := by
    simpa [Function.comp_def] using
      (continuous_besselJ_int 0).comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * x * sinh t)
  have hcont : Continuous fun t : ℝ ↦ besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) :=
    hJ0.mul (by fun_prop)
  obtain ⟨C, hC, hJ⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 0
  set T : ℝ := max 1 (arsinh (1 / (2 * x)))
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hIoi : IntegrableOn (fun t : ℝ ↦ besselJ 0 (2 * x * sinh t) * sin (2 * τ * t)) (Ioi T) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) T).const_mul
      (C * (x / 2) ^ (-(1 / 2 : ℝ)))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
    have hsinh_ge1 : 1 / (2 * x) ≤ sinh t := by
      rw [← sinh_arsinh (1 / (2 * x))]; exact sinh_le_sinh.mpr ((le_max_right _ _).trans ht.le)
    have harg1 : 1 ≤ 2 * x * sinh t := by
      have h1 := mul_le_mul_of_nonneg_left hsinh_ge1 (by positivity : 0 ≤ 2 * x)
      rwa [mul_one_div_cancel (by positivity : (2 * x) ≠ 0)] at h1
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht.le
    have hsinh_exp : exp t / 4 ≤ sinh t := by
      have hexp1 : 2 ≤ exp t := by linarith [add_one_le_exp t]
      have hexp_neg : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      rw [sinh_eq]; linarith
    have hrpow_le : (2 * x * sinh t) ^ (-(1 / 2 : ℝ)) ≤
        (x / 2) ^ (-(1 / 2 : ℝ)) * exp (-(1 / 2 : ℝ) * t) := by
      have h1 := rpow_le_rpow_of_nonpos (x := (x / 2) * exp t) (y := 2 * x * sinh t)
        (by positivity) (by nlinarith [half_pos hx]) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rwa [mul_rpow (by positivity) (exp_pos t).le, ← exp_mul,
        show t * -(1 / 2 : ℝ) = -(1 / 2 : ℝ) * t by ring] at h1
    rw [norm_eq_abs, abs_mul]
    calc |besselJ 0 (2 * x * sinh t)| * |sin (2 * τ * t)|
        ≤ |besselJ 0 (2 * x * sinh t)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      _ = |besselJ 0 (2 * x * sinh t)| := mul_one _
      _ ≤ C * (2 * x * sinh t) ^ (-(1 / 2 : ℝ)) := hJ _ harg1
      _ ≤ C * ((x / 2) ^ (-(1 / 2 : ℝ)) * exp (-(1 / 2 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hrpow_le hC.le
      _ = C * (x / 2) ^ (-(1 / 2 : ℝ)) * exp (-(1 / 2 : ℝ) * t) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hT_pos.le]; exact hcont.integrableOn_Ioc.union hIoi

private lemma integral_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), exp (-b * v) * v ^ (-(1 / 2 : ℝ)) = √(π / b) := by
  have h1 := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id v).const_mul b).hasDerivWithinAt)
    (mul_right_injective₀ hb.ne').injOn (fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ)))
  have himg : (fun v : ℝ ↦ b * v) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ mul_pos hb hv,
      fun hu ↦ ⟨u / b, div_pos hu hb, mul_div_cancel₀ u hb.ne'⟩⟩
  have hgam : ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-(1 / 2 : ℝ)) = √π := by
    have hg := Gamma_eq_integral (s := 1 / 2) (by norm_num)
    rw [Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hg; exact hg.symm
  simp only [id_eq] at h1; rw [himg, hgam] at h1
  have hcongr : ∫ v in Ioi (0 : ℝ), |b * 1| • (exp (-(b * v)) * (b * v) ^ (-(1 / 2 : ℝ))) =
      b ^ (1 / 2 : ℝ) * ∫ v in Ioi (0 : ℝ), exp (-b * v) * v ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    calc |b * 1| • (exp (-(b * v)) * (b * v) ^ (-(1 / 2 : ℝ)))
        = (b ^ (1 : ℝ) * b ^ (-(1 / 2 : ℝ))) * (exp (-b * v) * v ^ (-(1 / 2 : ℝ))) := by
          rw [mul_one, abs_of_pos hb, smul_eq_mul, mul_rpow hb.le hv.le, rpow_one,
            show -(b * v) = -b * v by ring]; ring
      _ = b ^ (1 / 2 : ℝ) * (exp (-b * v) * v ^ (-(1 / 2 : ℝ))) := by
          rw [← rpow_add hb]; congr 1; norm_num
  rw [hcongr] at h1; rw [sqrt_div pi_pos.le, sqrt_eq_rpow b]
  exact (eq_div_iff_mul_eq (rpow_pos_of_pos hb _).ne').mpr ((mul_comm _ _).trans h1.symm)

private lemma integrableOn_exp_neg_mul_rpow_neg_half {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v : ℝ ↦ exp (-b * v) * v ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    (GammaIntegral_convergent (s := 1 / 2) (by norm_num)).congr_fun
      (fun u _ ↦ by norm_num) measurableSet_Ioi
  have hcm : IntegrableOn (fun v : ℝ ↦ b ^ (1 / 2 : ℝ) *
      (exp (-(b * v)) * (b * v) ^ (-(1 / 2 : ℝ)))) (Ioi 0) :=
    Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ))) 0 hb).mpr (by simpa using h0))
      (b ^ (1 / 2 : ℝ))
  refine hcm.congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
  dsimp only
  calc b ^ (1 / 2 : ℝ) * (exp (-(b * v)) * (b * v) ^ (-(1 / 2 : ℝ)))
      = (b ^ (1 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ))) * (exp (-b * v) * v ^ (-(1 / 2 : ℝ))) := by
        rw [mul_rpow hb.le hv.le, show -(b * v) = -b * v by ring]; ring
    _ = exp (-b * v) * v ^ (-(1 / 2 : ℝ)) := by
        rw [← rpow_add hb, add_neg_cancel, rpow_zero, one_mul]

private lemma cosh_sq_sub_one_cpow_neg_half {w : ℝ} (hw : 0 < w) :
    ((cosh w : ℂ) ^ 2 - 1) ^ (-(1 / 2 : ℂ)) = (((sinh w)⁻¹ : ℝ) : ℂ) := by
  have hsinh : 0 < sinh w := sinh_pos_iff.mpr hw
  have hsq : cosh w ^ 2 - 1 = sinh w ^ 2 := by linear_combination cosh_sq_sub_sinh_sq w
  rw [show (cosh w : ℂ) ^ 2 - 1 = ((cosh w ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hsq ▸ sq_nonneg (sinh w)), hsq, ← rpow_two, ← rpow_mul hsinh.le,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]

private lemma integrableOn_besselK_zero_Ioi_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-z * (y : ℂ)) *
      (((y : ℂ) ^ 2 - 1) ^ (-(1 / 2 : ℂ)))) (Ioi 1) := by
  rw [← cosh_image_Ioi_zero, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (hasDerivAt_cosh w).hasDerivWithinAt) injOn_cosh_Ioi_zero]
  have h0 : IntegrableOn (fun w : ℝ ↦ Complex.exp (-z * (cosh w : ℂ))) (Ioi 0) := by
    simpa using Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz
  exact h0.congr_fun (fun w (hw : 0 < w) ↦ by
    have hsinh : 0 < sinh w := sinh_pos_iff.mpr hw
    dsimp only; rw [cosh_sq_sub_one_cpow_neg_half hw, Complex.real_smul, abs_of_pos hsinh,
      mul_left_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ hsinh.ne', Complex.ofReal_one, mul_one])
    measurableSet_Ioi

private lemma besselK_zero_eq_integral_Ioi_one {z : ℂ} (_hz : 0 < z.re) :
    Complex.besselK 0 z =
      ∫ y in Ioi (1 : ℝ), Complex.exp (-z * (y : ℂ)) * (((y : ℂ) ^ 2 - 1) ^ (-(1 / 2 : ℂ))) := by
  rw [Complex.besselK_def, ← cosh_image_Ioi_zero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w _ ↦ (hasDerivAt_cosh w).hasDerivWithinAt) injOn_cosh_Ioi_zero]
  exact setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ by
    have hsinh : 0 < sinh w := sinh_pos_iff.mpr hw
    rw [cosh_sq_sub_one_cpow_neg_half hw, Complex.real_smul, abs_of_pos hsinh, mul_left_comm,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hsinh.ne', Complex.ofReal_one, mul_one]; simp

private lemma sq_sub_one_mem_slitPlane_fourth_quad {x v : ℝ} (hx : 1 ≤ x) (hv : 0 ≤ v)
    (hne : (x, v) ≠ (1, 0)) :
    ((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hv.eq_or_lt with rfl | hv_pos
  · left
    have hx1 : 1 < x := lt_of_le_of_ne hx fun h ↦ hne (Prod.ext h.symm rfl)
    have hre : (((x : ℂ) - (0 : ℝ) * Complex.I) ^ 2 - 1).re = x ^ 2 - 1 := by simp [sq]
    rw [hre]; nlinarith
  · right
    have him : (((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1).im = -(2 * x * v) := by simp [sq]; ring
    rw [him]; nlinarith

private lemma differentiableOn_besselKZeroKernel (z : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (-z * w) * (w ^ 2 - 1) ^ (-(1 / 2 : ℂ)))
      {w : ℂ | w ^ 2 - 1 ∈ Complex.slitPlane} := fun w hw ↦ by
  have hd1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-z * u)) (Complex.exp (-z * w) * (-z)) w := by
    simpa using ((hasDerivAt_id w).const_mul (-z)).cexp
  have hd2 : HasDerivAt (fun u : ℂ ↦ (u ^ 2 - 1) ^ (-(1 / 2 : ℂ)))
      ((-(1 / 2 : ℂ)) * (w ^ 2 - 1) ^ ((-(1 / 2 : ℂ)) - 1) * (2 * w)) w :=
    (by simpa using (hasDerivAt_pow 2 w).sub_const (1 : ℂ) :
      HasDerivAt (fun u : ℂ ↦ u ^ 2 - 1) (2 * w) w).cpow_const hw
  exact (hd1.mul hd2).differentiableAt.differentiableWithinAt

private lemma besselK_zero_eq_neg_I_mul_integral_vert {z : ℂ}
    (hz_re : 0 < z.re) (hz_im : 0 < z.im) :
    Complex.besselK 0 z =
      -Complex.I * ∫ v in Ioi (0 : ℝ),
        Complex.exp (-z * (1 - (v : ℂ) * Complex.I)) *
          ((1 - (v : ℂ) * Complex.I) ^ 2 - 1) ^ (-(1 / 2 : ℂ)) := by
  let G : ℂ → ℂ := fun w ↦ Complex.exp (-z * w) * (w ^ 2 - 1) ^ (-(1 / 2 : ℂ))
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | w ^ 2 - 1 ∈ Complex.slitPlane} :=
    differentiableOn_besselKZeroKernel z
  have hG_top_int : IntegrableOn (fun y : ℝ ↦ G (y : ℂ)) (Ioi 1) :=
    integrableOn_besselK_zero_Ioi_one hz_re
  have hG_norm_le : ∀ (x v m : ℝ), 1 ≤ x → 0 ≤ v → 0 < m →
      m ≤ ‖((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1‖ →
      ‖G ((x : ℂ) - (v : ℂ) * Complex.I)‖ ≤ exp (-z.re * x - z.im * v) * m ^ (-(1 / 2 : ℝ)) := by
    intro x v m hx hv hm hle
    have hw_ne : ((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hle; linarith
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_of_ne_zero hw_ne,
      (show (-z * ((x : ℂ) - (v : ℂ) * Complex.I)).re = -z.re * x - z.im * v by simp; ring),
      (show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num),
      (show (-(1 / 2 : ℂ)).im = 0 by norm_num), mul_zero, Real.exp_zero, div_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hm hle (by norm_num)) (exp_pos _).le
  have hG_vert_bd : ∀ (x v : ℝ), 1 ≤ x → 0 < v →
      ‖G ((x : ℂ) - (v : ℂ) * Complex.I)‖ ≤ exp (-z.im * v) * (2 * v) ^ (-(1 / 2 : ℝ)) := by
    intro x v hx hv
    have him_ge : 2 * v ≤ ‖((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1‖ := by
      have him1 : (((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1).im = -(2 * x * v) := by simp [sq]; ring
      have him : |(((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1).im| = 2 * x * v := by
        rw [him1, abs_neg, abs_of_pos (by positivity)]
      calc 2 * v ≤ 2 * x * v := by nlinarith
        _ = |(((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1).im| := him.symm
        _ ≤ ‖((x : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1‖ := Complex.abs_im_le_norm _
    exact (hG_norm_le x v (2 * v) hx hv.le (by positivity) him_ge).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (rpow_nonneg (by positivity) _))
  have hdom_int : IntegrableOn
      (fun v : ℝ ↦ exp (-z.im * v) * (2 * v) ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (Integrable.const_mul (integrableOn_exp_neg_mul_rpow_neg_half hz_im)
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun v (hv : 0 < v) ↦ by rw [mul_rpow zero_le_two hv.le]; ring) measurableSet_Ioi
  have hG_vert_int : ∀ x : ℝ, 1 ≤ x →
      IntegrableOn (fun v : ℝ ↦ G ((x : ℂ) - (v : ℂ) * Complex.I)) (Ioi 0) := fun x hx ↦ by
    have hcont : ContinuousOn (fun v : ℝ ↦ G ((x : ℂ) - (v : ℂ) * Complex.I)) (Ioi 0) :=
      hG_diff.continuousOn.comp
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun v (hv : 0 < v) ↦ sq_sub_one_mem_slitPlane_fourth_quad hx hv.le
          (fun h ↦ by injection h with _ h2; linarith)
    refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact hG_vert_bd x v hx hv
  have heps_eq : ∀ ε : ℝ, 0 < ε → (∫ y in Ioi (1 + ε), G (y : ℂ)) =
      -Complex.I * ∫ v in Ioi (0 : ℝ), G (((1 + ε : ℝ) : ℂ) - (v : ℂ) * Complex.I) := by
    intro ε hε
    have hrect : ∀ R : ℝ, max (1 + ε + 1) 2 ≤ R →
        (∫ y in (1 + ε)..R, G (y : ℂ)) =
          (∫ y in (1 + ε)..R, G ((y : ℂ) - (R : ℂ) * Complex.I)) +
            Complex.I * (∫ v in (0 : ℝ)..R, G ((R : ℂ) - (v : ℂ) * Complex.I)) -
            Complex.I * (∫ v in (0 : ℝ)..R, G (((1 + ε : ℝ) : ℂ) - (v : ℂ) * Complex.I)) := by
      intro R hR
      have h1eR : 1 + ε ≤ R := by linarith [le_max_left (1 + ε + 1) 2]
      have hR2 : 2 ≤ R := (le_max_right (1 + ε + 1) 2).trans hR
      have hsub : [[1 + ε, R]] ×ℂ [[-R, 0]] ⊆ {w : ℂ | w ^ 2 - 1 ∈ Complex.slitPlane} := by
        intro w hw
        have hre : w.re ∈ Icc (1 + ε) R := by simpa [uIcc_of_le h1eR] using hw.1
        have him : w.im ∈ Icc (-R) 0 := by simpa [uIcc_of_le (by linarith : -R ≤ 0)] using hw.2
        have hw_eq : w = (w.re : ℂ) - ((-w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
        rw [hw_eq]
        exact sq_sub_one_mem_slitPlane_fourth_quad (by linarith [hre.1]) (by linarith [him.2])
          (fun h ↦ by injection h with h1 _; linarith [hre.1])
      have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        ((1 + ε : ℝ) : ℂ) ((R : ℂ) + (-R : ℝ) * Complex.I)
        (hG_diff.mono (by simpa [uIcc_comm] using hsub))
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        mul_one, add_zero, sub_zero, zero_add, Complex.ofReal_zero] at hc
      have hbot_eq : (∫ y in (1 + ε)..R, G ((y : ℂ) + (-R : ℝ) * Complex.I)) =
          ∫ y in (1 + ε)..R, G ((y : ℂ) - (R : ℂ) * Complex.I) :=
        intervalIntegral.integral_congr fun y _ ↦ by congr 1; push_cast; ring
      have hv_eq : ∀ a : ℝ, (∫ t in (0 : ℝ)..(-R), G ((a : ℂ) + (t : ℂ) * Complex.I)) =
          -∫ v in (0 : ℝ)..R, G ((a : ℂ) - (v : ℂ) * Complex.I) := fun a ↦ by
        have hneg := intervalIntegral.integral_comp_neg
          (fun t : ℝ ↦ G ((a : ℂ) + (t : ℂ) * Complex.I)) (a := (0 : ℝ)) (b := R)
        simp only [neg_zero, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hneg
        rw [intervalIntegral.integral_symm (a := -R) (b := 0), ← hneg]
      rw [hbot_eq, hv_eq R, hv_eq (1 + ε)] at hc; linear_combination hc
    have hlim_exp : ∀ {c : ℝ}, 0 < c → Tendsto (fun R : ℝ ↦ R * exp (-c * R)) atTop (𝓝 0) := by
      intro c hc
      have h0 : Tendsto (fun u : ℝ ↦ u * exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h1 := (h0.comp (tendsto_id.const_mul_atTop hc)).div_const c
      rw [zero_div] at h1
      exact h1.congr fun R ↦ by dsimp only [Function.comp_def, id_eq]; field_simp [hc.ne']
    have hbot_lim : Tendsto (fun R : ℝ ↦ ∫ y in (1 + ε)..R, G ((y : ℂ) - (R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (hlim_exp hz_im)
      filter_upwards [eventually_ge_atTop (max (1 + ε + 1) 2)] with R hR
      have h1eR : 1 + ε ≤ R := by linarith [le_max_left (1 + ε + 1) 2]
      have hR2 : 2 ≤ R := (le_max_right (1 + ε + 1) 2).trans hR
      have hbd : ∀ y ∈ uIoc (1 + ε) R, ‖G ((y : ℂ) - (R : ℂ) * Complex.I)‖ ≤ exp (-z.im * R) := by
        intro y hy; rw [uIoc_of_le h1eR] at hy
        have him_ge : 1 ≤ ‖((y : ℂ) - (R : ℂ) * Complex.I) ^ 2 - 1‖ := by
          have him1 : (((y : ℂ) - (R : ℂ) * Complex.I) ^ 2 - 1).im = -(2 * y * R) := by
            simp [sq]; ring
          have him : |(((y : ℂ) - (R : ℂ) * Complex.I) ^ 2 - 1).im| = 2 * y * R := by
            rw [him1, abs_neg, abs_of_pos (by nlinarith [hy.1])]
          calc (1 : ℝ) ≤ 2 * y * R := by nlinarith [hy.1]
            _ = |(((y : ℂ) - (R : ℂ) * Complex.I) ^ 2 - 1).im| := him.symm
            _ ≤ ‖((y : ℂ) - (R : ℂ) * Complex.I) ^ 2 - 1‖ := Complex.abs_im_le_norm _
        have hle := hG_norm_le y R 1 (by linarith [hy.1]) (by linarith) zero_lt_one him_ge
        rw [one_rpow, mul_one] at hle; exact hle.trans (exp_le_exp.mpr (by nlinarith [hy.1]))
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [abs_of_nonneg (sub_nonneg.mpr h1eR)] at hint_le
      rw [norm_norm]; nlinarith [exp_pos (-z.im * R)]
    have hright_lim : Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..R, G ((R : ℂ) - (v : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (hlim_exp hz_re)
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R (hR : 2 ≤ R)
      have hbd : ∀ v ∈ uIoc (0 : ℝ) R, ‖G ((R : ℂ) - (v : ℂ) * Complex.I)‖ ≤ exp (-z.re * R) := by
        intro v hv; rw [uIoc_of_le (by linarith)] at hv
        have hre_ge : 1 ≤ ‖((R : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1‖ := by
          have hnorm_w : R ^ 2 + v ^ 2 = ‖(R : ℂ) - (v : ℂ) * Complex.I‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          have hsub_le := norm_sub_norm_le (((R : ℂ) - (v : ℂ) * Complex.I) ^ 2) 1
          rw [norm_pow, norm_one, ← hnorm_w] at hsub_le; nlinarith [hv.1]
        have hle := hG_norm_le R v 1 (by linarith) hv.1.le zero_lt_one hre_ge
        rw [one_rpow, mul_one] at hle; exact hle.trans (exp_le_exp.mpr (by nlinarith [hv.1]))
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos (by linarith)] at hint_le
      rw [norm_norm]; linarith [mul_comm (exp (-z.re * R)) R]
    have htop_lim := intervalIntegral_tendsto_integral_Ioi (1 + ε)
      (hG_top_int.mono_set (Ioi_subset_Ioi (by linarith))) tendsto_id
    have hleft_lim := intervalIntegral_tendsto_integral_Ioi 0
      (hG_vert_int (1 + ε) (by linarith)) tendsto_id
    have hrhs_lim := (hbot_lim.add (hright_lim.const_mul Complex.I)).sub
      (hleft_lim.const_mul Complex.I)
    simp only [zero_add, mul_zero, zero_sub, ← neg_mul] at hrhs_lim
    exact tendsto_nhds_unique htop_lim
      (hrhs_lim.congr' ((eventually_ge_atTop (max (1 + ε + 1) 2)).mono fun R hR ↦
        (hrect R hR).symm))
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs_eps : Tendsto (fun n : ℕ ↦ ∫ y in Ioi (1 + eps n), G (y : ℂ)) atTop
      (𝓝 (∫ y in Ioi (1 : ℝ), G (y : ℂ))) := by
    have hrew : ∀ n : ℕ, (∫ y in Ioi (1 + eps n), G (y : ℂ)) =
        ∫ y in Ioi (1 : ℝ), (Ioi (1 + eps n)).indicator (fun u : ℝ ↦ G (u : ℂ)) y := fun n ↦ by
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Ioi_subset_Ioi (by linarith [heps_pos n]))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ ‖G (y : ℂ)‖)
      (fun n ↦ hG_top_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      hG_top_int.norm (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      by_cases hy : y ∈ Ioi (1 + eps n)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hev : ∀ᶠ n in atTop, y ∈ Ioi (1 + eps n) := by
        filter_upwards [heps_tend.eventually (Iio_mem_nhds (sub_pos.mpr hy))] with n hn
        change 1 + eps n < y; linarith
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have hrhs_eps : Tendsto (fun n : ℕ ↦
      -Complex.I * ∫ v in Ioi (0 : ℝ), G (((1 + eps n : ℝ) : ℂ) - (v : ℂ) * Complex.I)) atTop
      (𝓝 (-Complex.I * ∫ v in Ioi (0 : ℝ), G (1 - (v : ℂ) * Complex.I))) := by
    refine (tendsto_integral_of_dominated_convergence
      (fun v : ℝ ↦ exp (-z.im * v) * (2 * v) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ (hG_vert_int (1 + eps n) (by linarith [heps_pos n])).aestronglyMeasurable)
      hdom_int (fun n ↦ ?_) ?_).const_mul (-Complex.I)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      exact hG_vert_bd (1 + eps n) v (by linarith [heps_pos n]) hv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hcont_at : ContinuousAt G (1 - (v : ℂ) * Complex.I) :=
        hG_diff.continuousOn.continuousAt ((Complex.isOpen_slitPlane.preimage
          (by fun_prop : Continuous fun w : ℂ ↦ w ^ 2 - 1)).mem_nhds
            (by simpa using (sq_sub_one_mem_slitPlane_fourth_quad le_rfl hv.le
              (fun h ↦ by injection h with _ h2; linarith) :
              ((1 : ℂ) - (v : ℂ) * Complex.I) ^ 2 - 1 ∈ Complex.slitPlane)))
      refine hcont_at.tendsto.comp ?_
      simpa using (((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add heps_tend)).sub tendsto_const_nhds :
          Tendsto (fun n : ℕ ↦ (((1 + eps n : ℝ) : ℂ) - (v : ℂ) * Complex.I)) atTop
            (𝓝 (((1 + 0 : ℝ) : ℂ) - (v : ℂ) * Complex.I)))
  rw [besselK_zero_eq_integral_Ioi_one hz_re]
  exact tendsto_nhds_unique hlhs_eps (hrhs_eps.congr fun n ↦ (heps_eq (eps n) (heps_pos n)).symm)

private lemma neg_I_mul_one_sub_mul_I_sq_sub_one_cpow {v : ℝ} (hv : 0 < v) :
    -Complex.I * ((1 - (v : ℂ) * Complex.I) ^ 2 - 1) ^ (-(1 / 2 : ℂ)) =
      Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((v : ℂ) ^ (-(1 / 2 : ℂ))) *
        (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  have hw2 : 2 - (v : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hnegI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hfac : (1 - (v : ℂ) * Complex.I) ^ 2 - 1 =
      (v : ℂ) * ((-Complex.I) * (2 - (v : ℂ) * Complex.I)) := by ring
  have harg1 : Complex.arg (-Complex.I) = -(π / 2) := Complex.arg_neg_I
  have harg2_lo : -(π / 2) < Complex.arg (2 - (v : ℂ) * Complex.I) :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by simp))
  have harg2_hi : Complex.arg (2 - (v : ℂ) * Complex.I) < 0 :=
    Complex.arg_neg_iff.mpr (by simp [hv])
  have hmul1 : ((-Complex.I) * (2 - (v : ℂ) * Complex.I)) ^ (-(1 / 2 : ℂ)) =
      (-Complex.I) ^ (-(1 / 2 : ℂ)) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
    have hlog := Complex.log_mul hnegI hw2
      ⟨by rw [harg1]; linarith [pi_pos, harg2_lo], by rw [harg1]; linarith [pi_pos, harg2_hi]⟩
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hnegI hw2), hlog, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero hnegI, Complex.cpow_def_of_ne_zero hw2]
  have hmul2 : ((v : ℂ) * ((-Complex.I) * (2 - (v : ℂ) * Complex.I))) ^ (-(1 / 2 : ℂ)) =
      ((v : ℂ) ^ (-(1 / 2 : ℂ))) * ((-Complex.I) * (2 - (v : ℂ) * Complex.I)) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne')
          (mul_ne_zero hnegI hw2)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),
      Complex.cpow_def_of_ne_zero (mul_ne_zero hnegI hw2),
      ← Complex.exp_add, ← add_mul, ← Complex.ofReal_log hv.le,
      ← Complex.log_mul_ofReal v hv _ (mul_ne_zero hnegI hw2), mul_comm (v : ℂ)]
  have hnegI_pow : (-Complex.I) * (-Complex.I) ^ (-(1 / 2 : ℂ)) =
      Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by
    have h1 : (-Complex.I : ℂ) = Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ))) := by
      rw [Complex.exp_neg, show Complex.I * ((π / 2 : ℝ) : ℂ) = ((π / 2 : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have him : (-(Complex.I * ((π / 2 : ℝ) : ℂ))).im = -(π / 2) := by simp
    conv_lhs => rw [h1, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by rw [him]; linarith [pi_pos]) (by rw [him]; linarith [pi_pos]),
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfac, hmul2, hmul1]
  linear_combination ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
    hnegI_pow

private lemma besselK_zero_eq_exp_integral_vert {z : ℂ} (hz_re : 0 < z.re) (hz_im : 0 < z.im) :
    Complex.besselK 0 z =
      Complex.exp (-z) * Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) *
        ∫ v in Ioi (0 : ℝ), Complex.exp (Complex.I * z * (v : ℂ)) *
          ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  rw [besselK_zero_eq_neg_I_mul_integral_vert hz_re hz_im, ← integral_const_mul (-Complex.I),
    ← integral_const_mul (Complex.exp (-z) * Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))))]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  have hexp : Complex.exp (-z * (1 - (v : ℂ) * Complex.I)) =
      Complex.exp (-z) * Complex.exp (Complex.I * z * (v : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp, mul_left_comm (-Complex.I), neg_I_mul_one_sub_mul_I_sq_sub_one_cpow hv]; ring

private lemma continuousOn_besselKVertIntegrand (w : ℂ) :
    ContinuousOn (fun v : ℝ ↦ Complex.exp (w * (v : ℂ)) *
      ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) (Ioi 0) :=
  (((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (w * (v : ℂ))).continuousOn.mul
    (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ (hv : 0 < _) ↦
      Complex.ofReal_mem_slitPlane.mpr hv)).mul
    (ContinuousOn.cpow_const
      (by fun_prop : Continuous fun t : ℝ ↦ 2 - (t : ℂ) * Complex.I).continuousOn fun _ _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))))

private lemma norm_cpow_neg_half_mul_two_sub_mul_I_le {v : ℝ} (hv : 0 < v) :
    ‖((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤
      (√2)⁻¹ * v ^ (-(1 / 2 : ℝ)) := by
  rw [norm_mul, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hv.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hv _)]
  have h2_le : 2 ≤ ‖2 - (v : ℂ) * Complex.I‖ :=
    (show (2 : ℝ) = (2 - (v : ℂ) * Complex.I).re by simp).trans_le
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hw2_ne : 2 - (v : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  rw [Complex.norm_cpow_of_ne_zero hw2_ne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  have h2rpow : ‖2 - (v : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos zero_lt_two h2_le (by norm_num)
  exact (mul_le_mul_of_nonneg_left h2rpow (rpow_nonneg hv.le _)).trans_eq
    (by rw [rpow_neg zero_le_two, ← sqrt_eq_rpow]; ring)

private lemma norm_besselK_zero_le_sqrt_pi_div_two_mul_exp_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖Complex.besselK 0 ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ √(π / (2 * b)) * exp (-a) := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  rw [besselK_zero_eq_exp_integral_vert (by simp [z, ha]) (by simp [z, hb]), norm_mul, norm_mul,
    Complex.norm_exp, Complex.norm_exp, (show (-z).re = -a by simp [z]),
    (show (-(Complex.I * ((π / 4 : ℝ) : ℂ))).re = 0 by simp), exp_zero, mul_one]
  have hbd : ∀ v : ℝ, 0 < v →
      ‖Complex.exp (Complex.I * z * (v : ℂ)) *
        ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤
        (√2)⁻¹ * (exp (-b * v) * v ^ (-(1 / 2 : ℝ))) := fun v hv ↦ by
    rw [mul_assoc, norm_mul, Complex.norm_exp,
      (show (Complex.I * z * (v : ℂ)).re = -b * v by simp [z])]
    exact (mul_le_mul_of_nonneg_left (norm_cpow_neg_half_mul_two_sub_mul_I_le hv)
      (exp_pos _).le).trans_eq (by ring)
  have hint_norm : IntegrableOn (fun v : ℝ ↦ ‖Complex.exp (Complex.I * z * (v : ℂ)) *
      ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_rpow_neg_half hb).const_mul (√2)⁻¹).mono'
      ((continuousOn_besselKVertIntegrand (Complex.I * z)).aestronglyMeasurable
        measurableSet_Ioi).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd v hv
  have hint_le : ‖∫ v in Ioi (0 : ℝ), Complex.exp (Complex.I * z * (v : ℂ)) *
        ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤
      (√2)⁻¹ * √(π / b) := by
    rw [← integral_exp_neg_mul_rpow_neg_half hb, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_norm
      ((integrableOn_exp_neg_mul_rpow_neg_half hb).const_mul (√2)⁻¹) measurableSet_Ioi hbd)
  refine (mul_le_mul_of_nonneg_left hint_le (exp_pos _).le).trans_eq ?_
  rw [sqrt_div pi_pos.le (2 * b), sqrt_div pi_pos.le b, sqrt_mul zero_le_two b]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hb).ne']

private lemma tendsto_neg_im_besselK_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (fun p : ℝ × ℝ ↦ -(Complex.besselK 0 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im)
      (𝓝[({p : ℝ × ℝ | 0 < p.1 ∧ u / 2 < p.2})] (0, u))
      (𝓝 ((π / 2) * besselJ 0 u)) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ u / 2 < p.2}
  let F : (ℝ × ℝ) → ℝ → ℂ := fun p v ↦
    Complex.exp (Complex.I * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * (v : ℂ)) *
      ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))
  let F₀ : ℝ → ℂ := fun v ↦ Complex.exp (-(u : ℂ) * (v : ℂ)) *
    ((v : ℂ) ^ (-(1 / 2 : ℂ))) * (2 - (v : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))
  have hlim_int : Tendsto (fun p : ℝ × ℝ ↦ ∫ v in Ioi (0 : ℝ), F p v) (𝓝[S] (0, u))
      (𝓝 (∫ v in Ioi (0 : ℝ), F₀ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v : ℝ ↦ (√2)⁻¹ * (exp (-(u / 2) * v) * v ^ (-(1 / 2 : ℝ)))) ?_ ?_
      ((integrableOn_exp_neg_mul_rpow_neg_half (half_pos hu)).const_mul (√2)⁻¹) ?_
    · filter_upwards [self_mem_nhdsWithin] with p _
      exact (continuousOn_besselKVertIntegrand
        (Complex.I * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p.1 ∧ u / 2 < p.2)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      dsimp only [F]; rw [mul_assoc, norm_mul, Complex.norm_exp,
        (show (Complex.I * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * (v : ℂ)).re = -p.2 * v by simp)]
      exact (mul_le_mul (exp_le_exp.mpr (show -p.2 * v ≤ -(u / 2) * v by nlinarith [hp.2]))
        (norm_cpow_neg_half_mul_two_sub_mul_I_le hv) (norm_nonneg _) (exp_pos _).le).trans_eq
        (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      have hc : Continuous fun p : ℝ × ℝ ↦ F p v := by dsimp only [F]; fun_prop
      have h0 : F (0, u) v = F₀ v := by
        simp only [F, F₀, Complex.ofReal_zero, zero_add]
        congr 3; linear_combination (u : ℂ) * (v : ℂ) * Complex.I_sq
      rw [← h0]; exact (hc.tendsto (0, u)).mono_left nhdsWithin_le_nhds
  have hlim_K : Tendsto (fun p : ℝ × ℝ ↦ Complex.besselK 0 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (𝓝[S] (0, u)) (𝓝 (Complex.exp (-(Complex.I * (u : ℂ))) *
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ∫ v in Ioi (0 : ℝ), F₀ v)) := by
    have hpre : Tendsto (fun p : ℝ × ℝ ↦ Complex.exp (-((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ)))) (𝓝[S] (0, u))
        (𝓝 (Complex.exp (-(Complex.I * (u : ℂ))) *
          Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))))) := by
      have hc : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by fun_prop
      have h0 : Complex.exp (-(((0 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
          Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) = Complex.exp (-(Complex.I * (u : ℂ))) *
          Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by congr 2; simp [mul_comm]
      rw [← h0]; exact (hc.tendsto (0, u)).mono_left nhdsWithin_le_nhds
    refine (hpre.mul hlim_int).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p.1 ∧ u / 2 < p.2)
    exact (besselK_zero_eq_exp_integral_vert (by simp [hp.1]) (by simp; linarith [hp.2])).symm
  have hval_F₀ : Complex.exp (-(Complex.I * (u : ℂ))) *
      Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ∫ v in Ioi (0 : ℝ), F₀ v =
        ((√(π / (2 * u)) : ℝ) : ℂ) * (-Complex.I) *
          conj (Complex.exp (Complex.I * (Real.hankelPhase 0 u : ℂ)) *
            Complex.hankelAmplitude 0 u) := by
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun w _ ↦ ((hasDerivAt_id w).div_const u).hasDerivWithinAt)
      (fun _ _ _ _ hxy ↦ by simpa [hu.ne'] using congrArg (· * u) hxy) F₀
    have himg : (fun w : ℝ ↦ w / u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext v; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ div_pos hw hu,
        fun hv ↦ ⟨v * u, mul_pos hv hu, mul_div_cancel_right₀ v hu.ne'⟩⟩
    simp only [id_eq] at hsub; rw [himg] at hsub
    have hcongr_w : (∫ w in Ioi (0 : ℝ), |1 / u| • F₀ (w / u)) =
        (((u ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) *
          conj (∫ w in Ioi (0 : ℝ), (exp (-w) : ℂ) * ((w : ℂ) ^ ((0 : ℂ) - 1 / 2)) *
            (1 + Complex.I * (w : ℂ) / (2 * (u : ℂ))) ^ ((0 : ℂ) - 1 / 2)) := by
      rw [← integral_conj, ← integral_const_mul]
      refine setIntegral_congr_fun (E := ℂ) measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
      dsimp only [F₀]
      rw [one_div, abs_of_pos (inv_pos.mpr hu), Complex.real_smul, map_mul, map_mul,
        Complex.conj_ofReal, (show -(u : ℂ) * ((w / u : ℝ) : ℂ) = ((-w : ℝ) : ℂ) by
          push_cast; field_simp [hu.ne']),
        (show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring),
        (show (0 : ℂ) - 1 / 2 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring),
        ← Complex.ofReal_cpow (div_pos hw hu).le, ← Complex.ofReal_cpow hw.le,
        Complex.conj_ofReal, div_rpow hw.le hu.le, div_eq_mul_inv, ← rpow_neg hu.le]
      have harg_ne : Complex.arg (1 + Complex.I * (w : ℂ) / (2 * (u : ℂ))) ≠ π := by
        have hre : 0 < (1 + Complex.I * (w : ℂ) / (2 * (u : ℂ))).re := by simp [div_eq_mul_inv]
        exact ((Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)).trans (by linarith [pi_pos])).ne
      have hconj_pow : conj ((1 + Complex.I * (w : ℂ) / (2 * (u : ℂ))) ^
          ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
          (1 - (((w / u : ℝ) : ℂ) * Complex.I) / 2) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        have h1 := Complex.conj_cpow (1 + Complex.I * (w : ℂ) / (2 * (u : ℂ)))
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) harg_ne
        rw [Complex.conj_ofReal] at h1; rw [← h1]; congr 1
        simp [div_eq_mul_inv, Complex.conj_ofNat]; ring
      rw [hconj_pow]
      have h2_cpow : (2 - ((w / u : ℝ) : ℂ) * Complex.I) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
          (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (1 - (((w / u : ℝ) : ℂ) * Complex.I) / 2) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
        have h1 : 2 - ((w / u : ℝ) : ℂ) * Complex.I =
            (1 - (((w / u : ℝ) : ℂ) * Complex.I) / 2) * ((2 : ℝ) : ℂ) := by norm_num; ring
        have hne2 : 1 - (((w / u : ℝ) : ℂ) * Complex.I) / 2 ≠ 0 := fun h0 ↦ by
          have hre := congrArg Complex.re h0; simp at hre
        have hne22 : (1 - (((w / u : ℝ) : ℂ) * Complex.I) / 2) * ((2 : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero hne2 (Complex.ofReal_ne_zero.mpr two_ne_zero)
        rw [h1, Complex.cpow_def_of_ne_zero hne22,
          Complex.cpow_def_of_ne_zero hne2, Complex.log_mul_ofReal 2 two_pos _ hne2,
          Complex.ofReal_log zero_le_two, add_mul, Complex.exp_add,
          ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr two_ne_zero)]
        congr 1; exact (Complex.ofReal_cpow zero_le_two (-(1 / 2 : ℝ))).symm
      have hu_pow : ((u : ℂ)⁻¹) * ((u ^ (-(-(1 / 2 : ℝ))) : ℝ) : ℂ) =
          ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← rpow_neg_one, ← rpow_add hu]
        congr 2; norm_num
      rw [h2_cpow]; push_cast; rw [← hu_pow]; ring
    rw [hsub, hcongr_w, Complex.hankelAmplitude_def, map_mul, map_mul,
      (show ((0 : ℝ) : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring),
      Complex.Gamma_ofReal, Gamma_one_half_eq, Complex.conj_inv, Complex.conj_ofReal]
    have hphase : Complex.exp (-(Complex.I * (u : ℂ))) *
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) =
        (-Complex.I) * conj (Complex.exp (Complex.I * (Real.hankelPhase 0 u : ℂ))) := by
      rw [← Complex.exp_conj, Real.hankelPhase_def]
      have hnegI : (-Complex.I : ℂ) = Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ))) := by
        rw [Complex.exp_neg, show Complex.I * ((π / 2 : ℝ) : ℂ) = ((π / 2 : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      rw [hnegI, ← Complex.exp_add, ← Complex.exp_add]; congr 1; simp [Complex.conj_ofNat]; ring
    have hpref : (((u ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) =
        ((√(π / (2 * u)) : ℝ) : ℂ) * ((√π : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
      rw [rpow_neg hu.le, rpow_neg zero_le_two, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
        sqrt_div pi_pos.le, show √(2 * u) = √2 * √u from sqrt_mul zero_le_two u]
      field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hu).ne']
    have hint_eq : (∫ w in Ioi (0 : ℝ), (exp (-w) : ℂ) * ((w : ℂ) ^ ((0 : ℂ) - 1 / 2)) *
        (1 + Complex.I * (w : ℂ) / (2 * (u : ℂ))) ^ ((0 : ℂ) - 1 / 2)) =
        ∫ w in Ioi (0 : ℝ), (exp (-w) : ℂ) * ((w : ℂ) ^ ((-1 / 2 : ℂ) + (0 : ℂ))) *
        (1 + Complex.I * ((u : ℂ)⁻¹) * (w : ℂ) * (1 / 2)) ^ ((-1 / 2 : ℂ) + (0 : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        simp only [zero_sub, add_zero, neg_div]
        congr 2; field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    rw [← mul_assoc, hphase, mul_assoc (-Complex.I), hpref]
    simp only [Complex.ofReal_zero]; rw [hint_eq]; ring
  have hlim_im := (Complex.continuous_im.tendsto _).comp hlim_K
  rw [hval_F₀] at hlim_im
  have him_eval : -(((√(π / (2 * u)) : ℝ) : ℂ) * (-Complex.I) *
      conj (Complex.exp (Complex.I * (Real.hankelPhase 0 u : ℂ)) *
        Complex.hankelAmplitude 0 u)).im = (π / 2) * besselJ 0 u := by
    rw [besselJ_eq_sqrt_mul_re_hankelAmplitude (by norm_num) hu]
    set W : ℂ := Complex.exp (Complex.I * (Real.hankelPhase 0 u : ℂ)) * Complex.hankelAmplitude 0 u
    rw [(show (((√(π / (2 * u)) : ℝ) : ℂ) * (-Complex.I) * conj W).im =
          -√(π / (2 * u)) * W.re by simp [W]), sqrt_div pi_pos.le,
      show √(2 * u) = √2 * √u from sqrt_mul zero_le_two u,
      sqrt_div two_pos.le, sqrt_mul pi_pos.le]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr hu).ne', (sqrt_pos.mpr two_pos).ne']
    rw [sq_sqrt zero_le_two, sq_sqrt pi_pos.le]; ring
  exact him_eval ▸ hlim_im.neg

private lemma cosh_add_mul_I_eq (s δ : ℝ) :
    Complex.cosh ((s : ℂ) + (δ : ℂ) * Complex.I) =
      ((cosh s * cos δ : ℝ) : ℂ) + ((sinh s * sin δ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring

private lemma ofReal_integral {f : ℝ → ℝ} (hf : Integrable f) :
    ((∫ x : ℝ, f x : ℝ) : ℂ) = ∫ x : ℝ, (f x : ℂ) := by
  have hfc : Integrable (fun x : ℝ ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  apply Complex.ext
  · rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hfc]; simp [RCLike.re_to_complex]
  · rw [Complex.ofReal_im, ← RCLike.im_to_complex, ← integral_im hfc]; simp [RCLike.im_to_complex]

private lemma two_mul_besselKImag_eq_integral_shift {A : ℝ} (hA : 0 < A) (r δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < π / 2) :
    ((2 * besselKImag r A : ℝ) : ℂ) =
      ∫ s : ℝ, Complex.exp (-(A : ℂ) * Complex.cosh ((s : ℂ) + (δ : ℂ) * Complex.I) +
        Complex.I * (r : ℂ) * ((s : ℂ) + (δ : ℂ) * Complex.I)) := by
  have hcos_pos : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
  have hAc_pos : 0 < A * cos δ := mul_pos hA hcos_pos
  let f : ℂ → ℂ := fun w ↦ Complex.exp (-(A : ℂ) * Complex.cosh w + Complex.I * (r : ℂ) * w)
  have hnorm_f : ∀ u y : ℝ,
      ‖f ((u : ℂ) + (y : ℂ) * Complex.I)‖ = exp (-r * y) * exp (-(A * cos y) * cosh u) := by
    intro u y; dsimp only [f]; rw [Complex.norm_exp, ← exp_add]; congr 1
    rw [cosh_add_mul_I_eq]; simp [Complex.cos_ofReal_re]; ring
  have hbase_int : Integrable (fun s : ℝ ↦ f (s : ℂ)) := by
    refine (by simpa using integrable_exp_neg_mul_cosh_mul_cos 0 hA :
        Integrable fun s : ℝ ↦ exp (-A * cosh s)).mono'
      (by fun_prop : Continuous fun s : ℝ ↦ f (s : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hn := hnorm_f s 0
    simpa only [mul_zero, exp_zero, cos_zero, mul_one, one_mul, Complex.ofReal_zero,
      zero_mul, add_zero] using hn.le
  have hshift_int : Integrable (fun s : ℝ ↦ f ((s : ℂ) + (δ : ℂ) * Complex.I)) := by
    refine ((by simpa using integrable_exp_neg_mul_cosh_mul_cos 0 hAc_pos :
        Integrable fun s : ℝ ↦ exp (-(A * cos δ) * cosh s)).const_mul (exp (-δ * r))).mono'
      (by fun_prop : Continuous fun s : ℝ ↦ f ((s : ℂ) + (δ : ℂ) * Complex.I)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hn := hnorm_f s δ; rw [show -r * δ = -δ * r by ring] at hn; exact hn.le
  have hbase_eval : ∫ s : ℝ, f (s : ℂ) = ((2 * besselKImag r A : ℝ) : ℂ) := by
    have hpt : ∀ s : ℝ, f (s : ℂ) = ((exp (-A * cosh s) * cos (r * s) : ℝ) : ℂ) +
        ((exp (-A * cosh s) * sin (r * s) : ℝ) : ℂ) * Complex.I := fun s ↦ by
      dsimp only [f]
      rw [show -(A : ℂ) * Complex.cosh (s : ℂ) + Complex.I * (r : ℂ) * (s : ℂ) =
          ((-A * cosh s : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I by
        rw [← Complex.ofReal_cosh]; push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]; push_cast; ring
    apply Complex.ext
    · rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hbase_int,
        ← integral_univ_exp_neg_mul_cosh_mul_cos r hA]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp only [RCLike.re_to_complex, hpt s, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    · rw [Complex.ofReal_im, ← RCLike.im_to_complex, ← integral_im hbase_int]
      have him_odd : ∀ s : ℝ, RCLike.im (f ((-s : ℝ) : ℂ)) = -RCLike.im (f (s : ℂ)) := fun s ↦ by
        simp only [RCLike.im_to_complex, hpt (-s), hpt s, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          zero_add, cosh_neg, sin_neg, mul_neg]; ring
      have hneg : (∫ s : ℝ, RCLike.im (f ((-s : ℝ) : ℂ))) = ∫ s : ℝ, RCLike.im (f (s : ℂ)) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (Homeomorph.neg ℝ).measurableEmbedding (fun s : ℝ ↦ RCLike.im (f (s : ℂ)))
      simp_rw [him_odd, integral_neg] at hneg; linarith
  have hlim_vert : ∀ u : ℝ → ℝ, (∀ᶠ R in atTop, R ≤ |u R|) →
      Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..δ, f ((u R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro u hu; rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := exp (|r| * δ) * δ
    have hcos_top : Tendsto (fun R : ℝ ↦ C * exp (-(A * cos δ) * cosh R)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ C * exp (-(((A * cos δ) / 2) * R))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop (half_pos hAc_pos))).const_mul C
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hexp0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
      have hR_cosh : R / 2 ≤ cosh R := by rw [cosh_eq]; linarith [add_one_le_exp R, exp_pos (-R)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcos_top
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with R hRu (hR : 0 ≤ R)
    have hvert_bd : ∀ y ∈ uIoc (0 : ℝ) δ,
        ‖f ((u R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          exp (|r| * δ) * exp (-(A * cos δ) * cosh R) := by
      intro y hy; rw [uIoc_of_le hδ0.le] at hy
      have h1 : exp (-r * y) ≤ exp (|r| * δ) := exp_le_exp.mpr <| (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg, abs_of_nonneg hy.1.le]
        exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg r)
      have hcos_le : cos δ ≤ cos y := cos_le_cos_of_nonneg_of_le_pi hy.1.le (by linarith) hy.2
      have hcosh_le : cosh R ≤ cosh (u R) := by
        rw [show cosh (u R) = cosh |u R| by
          rcases le_or_gt 0 (u R) with h | h <;> simp [abs_of_nonneg, abs_of_neg, cosh_neg, h],
          cosh_eq, cosh_eq]
        have hprod : 0 ≤ (exp |u R| - exp R) * (1 - exp (-(R + |u R|))) :=
          mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hRu))
            (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [abs_nonneg (u R)])))
        have : exp (-R) - exp (-|u R|) = exp (-(R + |u R|)) * (exp |u R| - exp R) := by
          rw [mul_sub, ← exp_add, ← exp_add]; congr 1 <;> congr 1 <;> ring
        linarith
      have h2 : exp (-(A * cos y) * cosh (u R)) ≤ exp (-(A * cos δ) * cosh R) :=
        exp_le_exp.mpr (by
          have hAc_le := mul_le_mul_of_nonneg_left hcos_le hA.le; nlinarith [cosh_pos R])
      rw [hnorm_f (u R) y]; exact mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hvert_bd).trans_eq
      (by rw [sub_zero, abs_of_pos hδ0]; dsimp [C]; ring)
  have hcauchy_eq : ∀ R : ℝ,
      (∫ s in (-R)..R, f (s : ℂ)) =
        (∫ s in (-R)..R, f ((s : ℂ) + (δ : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (0 : ℝ)..δ, f ((R : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (0 : ℝ)..δ, f (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-R : ℝ) : ℂ) ((R : ℂ) + (δ : ℂ) * Complex.I)
      (by fun_prop : Differentiable ℂ f).differentiableOn
    simp only [Complex.ofReal_neg, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add,
      Complex.ofReal_zero, zero_mul] at hc
    simp only [Complex.ofReal_neg]; linear_combination hc
  have hlim_base : Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, f (s : ℂ)) atTop
      (𝓝 ((2 * besselKImag r A : ℝ) : ℂ)) :=
    hbase_eval ▸ intervalIntegral_tendsto_integral hbase_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_shift : Tendsto (fun R : ℝ ↦ ∫ s in (-R)..R, f ((s : ℂ) + (δ : ℂ) * Complex.I)) atTop
      (𝓝 (∫ s : ℝ, f ((s : ℂ) + (δ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hshift_int tendsto_neg_atTop_atBot tendsto_id
  have hrhs := (hlim_shift.sub
    ((hlim_vert (fun R ↦ R) (Eventually.of_forall fun R ↦ le_abs_self R)).const_smul Complex.I)).add
    ((hlim_vert (fun R ↦ -R)
      (Eventually.of_forall fun R ↦ by rw [abs_neg]; exact le_abs_self R)).const_smul Complex.I)
  simp only [smul_zero, sub_zero, add_zero] at hrhs
  exact tendsto_nhds_unique (hlim_base.congr hcauchy_eq) hrhs

private lemma exp_mul_besselKImag_sq_eq_integral_besselK_zero {x : ℝ} (hx : 0 < x)
    (τ : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < π / 2) :
    ((exp (2 * δ * τ) * besselKImag τ x ^ 2 : ℝ) : ℂ) =
      ∫ s : ℝ, Complex.exp (Complex.I * (2 * τ : ℂ) * (s : ℂ)) *
        Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh ((s : ℂ) + (δ : ℂ) * Complex.I)) := by
  have hcos_pos : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
  have hxc_pos : 0 < x * cos δ := mul_pos hx hcos_pos
  let ζ : ℝ → ℂ := fun s ↦ (s : ℂ) + (δ : ℂ) * Complex.I
  let K : ℝ → ℝ → ℂ := fun w s ↦ Complex.exp
    (-(2 * (x : ℂ) * (cosh w : ℂ)) * Complex.cosh (ζ s) + Complex.I * (2 * τ : ℂ) * ζ s)
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    let g : ℝ → ℝ := fun u ↦ exp (-(x * cos δ) * cosh u)
    have hg : Integrable g := by simpa [g] using integrable_exp_neg_mul_cosh_mul_cos 0 hxc_pos
    refine ((hg.mul_prod hg).const_mul (exp (-2 * τ * δ))).mono'
      (by fun_prop : Continuous (Function.uncurry K)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, K, g]
    have hre : (-(2 * (x : ℂ) * (cosh p.1 : ℂ)) * Complex.cosh (ζ p.2) +
        Complex.I * (2 * τ : ℂ) * ζ p.2).re =
        -2 * τ * δ + -(2 * x * cos δ) * (cosh p.1 * cosh p.2) := by
      dsimp only [ζ]; rw [cosh_add_mul_I_eq]; simp [Complex.cos_ofReal_re]; ring
    rw [Complex.norm_exp, hre, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [← exp_add]; refine exp_le_exp.mpr ?_
    have hch : cosh p.1 + cosh p.2 ≤ 2 * (cosh p.1 * cosh p.2) := by
      nlinarith [one_le_cosh p.1, one_le_cosh p.2]
    nlinarith [hxc_pos, hch]
  have hlhs : ((2 * besselKImag τ x ^ 2 : ℝ) : ℂ) = ∫ w : ℝ, ∫ s : ℝ, K w s := by
    have h2 : 2 * besselKImag τ x ^ 2 = ∫ w : ℝ, 2 * besselKImag (2 * τ) (2 * x * cosh w) := by
      rw [integral_const_mul]; linarith [four_mul_besselKImag_sq_eq hx τ]
    have hint_b : Integrable (fun w : ℝ ↦ 2 * besselKImag (2 * τ) (2 * x * cosh w)) :=
      (integrable_of_even_Ioi (integrableOn_besselKImag_cosh hx τ)
        (fun w ↦ by simp [cosh_neg])).const_mul 2
    rw [h2, ofReal_integral hint_b]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact (two_mul_besselKImag_eq_integral_shift (by positivity) (2 * τ) δ hδ0 hδ1).trans
      (integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only [K, ζ]; push_cast; ring))
  have hrhs : (∫ w : ℝ, ∫ s : ℝ, K w s) =
      Complex.exp (-((2 * δ * τ : ℝ) : ℂ)) * (2 * ∫ s : ℝ,
        Complex.exp (Complex.I * (2 * τ : ℂ) * (s : ℂ)) *
          Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh (ζ s))) := by
    rw [integral_integral_swap hK_int, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    let z : ℂ := 2 * (x : ℂ) * Complex.cosh (ζ s)
    have hz_re : 0 < z.re := by
      have hre : z.re = 2 * x * cosh s * cos δ := by
        dsimp [z, ζ]; rw [cosh_add_mul_I_eq]; simp [Complex.cos_ofReal_re]; ring
      rw [hre]; positivity
    have hinner : (fun w : ℝ ↦ K w s) = fun w : ℝ ↦
        (Complex.exp (-((2 * δ * τ : ℝ) : ℂ)) * Complex.exp (Complex.I * (2 * τ : ℂ) * (s : ℂ))) *
          Complex.exp (-z * (cosh w : ℂ)) := by
      ext w; dsimp only [K, z, ζ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      push_cast; linear_combination (2 * (τ : ℂ) * (δ : ℂ)) * Complex.I_sq
    dsimp only; rw [hinner, integral_const_mul]
    have hint_w : Integrable (fun w : ℝ ↦ Complex.exp (-z * (cosh w : ℂ))) := by
      have h0 : IntegrableOn (fun w : ℝ ↦ Complex.exp (-z * (cosh w : ℂ))) (Ioi 0) := by
        simpa using Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz_re
      refine (integrable_of_even_Ioi h0.norm fun w ↦ by simp [cosh_neg]).mono'
        (by fun_prop : Continuous fun w : ℝ ↦ Complex.exp (-z * (cosh w : ℂ))).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ le_rfl)
    have heven_c : (∫ w : ℝ, Complex.exp (-z * (cosh w : ℂ))) =
        2 * ∫ w in Ioi (0 : ℝ), Complex.exp (-z * (cosh w : ℂ)) := by
      have hcosh_abs : ∀ w : ℝ, cosh |w| = cosh w := fun w ↦ by
        rcases le_or_gt 0 w with hw | hw <;> simp [abs_of_nonneg, abs_of_neg, cosh_neg, hw]
      apply Complex.ext
      · rw [← RCLike.re_to_complex, ← integral_re hint_w, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero, ← RCLike.re_to_complex,
          ← integral_re hint_w.integrableOn]
        simpa [hcosh_abs, RCLike.re_to_complex] using
          integral_comp_abs (f := fun w : ℝ ↦ (Complex.exp (-z * (cosh w : ℂ))).re)
      · rw [← RCLike.im_to_complex, ← integral_im hint_w, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, add_zero, ← RCLike.im_to_complex,
          ← integral_im hint_w.integrableOn]
        simpa [hcosh_abs, RCLike.im_to_complex] using
          integral_comp_abs (f := fun w : ℝ ↦ (Complex.exp (-z * (cosh w : ℂ))).im)
    rw [heven_c,
      (show ∫ w in Ioi (0 : ℝ), Complex.exp (-z * (cosh w : ℂ)) = Complex.besselK 0 z by
        simp [Complex.besselK_def])]; dsimp only [z]; push_cast; ring
  rw [← hlhs] at hrhs
  have hexp_mul := congrArg (fun c : ℂ ↦ Complex.exp ((2 * δ * τ : ℝ) : ℂ) * c) hrhs
  rw [← mul_assoc (Complex.exp ((2 * δ * τ : ℝ) : ℂ)), ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul] at hexp_mul
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  calc (2 : ℂ) * ((exp (2 * δ * τ) * besselKImag τ x ^ 2 : ℝ) : ℂ)
      = Complex.exp ((2 * δ * τ : ℝ) : ℂ) * ((2 * besselKImag τ x ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_exp]; push_cast; ring
    _ = 2 * ∫ s : ℝ, Complex.exp (Complex.I * (2 * τ : ℂ) * (s : ℂ)) *
          Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh (ζ s)) := by convert hexp_mul using 3

private lemma sinh_mul_besselKImag_sq_eq_integral_im {x : ℝ} (hx : 0 < x)
    (τ : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < π / 2) :
    sinh (2 * δ * τ) * besselKImag τ x ^ 2 =
      -2 * ∫ t in Ioi (0 : ℝ),
        (Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh ((t : ℂ) + (δ : ℂ) * Complex.I))).im *
          sin (2 * τ * t) := by
  have hcos_pos : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
  let ζ : ℝ → ℂ := fun s ↦ (s : ℂ) + (δ : ℂ) * Complex.I
  let w : ℝ → ℂ := fun t ↦ Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh (ζ t))
  have hz_re : ∀ s : ℝ, (2 * (x : ℂ) * Complex.cosh (ζ s)).re = 2 * x * cosh s * cos δ := fun s ↦ by
    dsimp only [ζ]; rw [cosh_add_mul_I_eq]; simp [Complex.cos_ofReal_re]; ring
  have hre_id : ∀ r : ℝ,
      IntegrableOn (fun t : ℝ ↦ cos (2 * r * t) * (w t).re - sin (2 * r * t) * (w t).im) (Ioi 0) ∧
      exp (2 * δ * r) * besselKImag r x ^ 2 =
        2 * ∫ t in Ioi (0 : ℝ), (cos (2 * r * t) * (w t).re - sin (2 * r * t) * (w t).im) := by
    intro r
    have hC := congrArg Complex.re (exp_mul_besselKImag_sq_eq_integral_besselK_zero hx r hδ0 hδ1)
    rw [Complex.ofReal_re] at hC
    let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (2 * r : ℂ) * (s : ℂ)) * w s
    have hg_int : Integrable g := by
      have hbnd0 : Integrable fun s : ℝ ↦ exp (-(2 * x * cos δ) * cosh s) := by
        simpa using integrable_exp_neg_mul_cosh_mul_cos 0 (mul_pos (by positivity) hcos_pos)
      have hg_cont : Continuous g := by
        refine (by fun_prop : Continuous fun s : ℝ ↦
            Complex.exp (Complex.I * (2 * r : ℂ) * (s : ℂ))).mul ?_
        refine (Complex.differentiableOn_besselK 0).continuousOn.comp_continuous (by fun_prop)
          fun s ↦ ?_
        change 0 < (2 * (x : ℂ) * Complex.cosh (ζ s)).re; rw [hz_re s]; positivity
      refine (hbnd0.const_mul √(π / (4 * x * cos δ))).mono' hg_cont.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)
      have hz_pos : 0 < (2 * (x : ℂ) * Complex.cosh (ζ s)).re := by rw [hz_re s]; positivity
      dsimp only [g, w]
      rw [norm_mul, Complex.norm_exp,
        (show (Complex.I * (2 * r : ℂ) * (s : ℂ)).re = 0 by simp), exp_zero, one_mul]
      have hbd1 : ‖Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh (ζ s))‖ ≤
          √(π / (2 * (2 * x * cosh s * cos δ))) * exp (-(2 * x * cosh s * cos δ)) := by
        refine (Complex.norm_besselK_le 0 _).trans ?_
        rw [← besselKImag_zero_left]
        exact ((le_abs_self _).trans
          (abs_besselKImag_le_sqrt_pi_div_two_mul_exp_neg 0 hz_pos)).trans_eq (by rw [hz_re s])
      have hsqrt_le : √(π / (2 * (2 * x * cosh s * cos δ))) ≤ √(π / (4 * x * cos δ)) :=
        sqrt_le_sqrt (div_le_div_of_nonneg_left pi_pos.le (by positivity)
          (by nlinarith [one_le_cosh s, mul_pos hx hcos_pos]))
      rw [show exp (-(2 * x * cosh s * cos δ)) = exp (-(2 * x * cos δ) * cosh s) by ring_nf] at hbd1
      exact hbd1.trans (mul_le_mul_of_nonneg_right hsqrt_le (exp_pos _).le)
    have hre_even : ∀ s : ℝ, (g (-s)).re = (g s).re := fun s ↦ by
      have hconj : g (-s) = conj (g s) := by
        dsimp only [g, w]; rw [map_mul, ← Complex.exp_conj,
          (show conj (Complex.I * (2 * r : ℂ) * (s : ℂ)) =
            Complex.I * (2 * r : ℂ) * ((-s : ℝ) : ℂ) by simp [Complex.conj_ofNat])]
        have hcosh_conj : Complex.cosh (ζ (-s)) = conj (Complex.cosh (ζ s)) := by
          dsimp only [ζ]; rw [cosh_add_mul_I_eq, cosh_add_mul_I_eq, sinh_neg, cosh_neg]
          simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]; push_cast; ring
        simp only [Complex.besselK_def, ← integral_conj]; congr 1
        refine setIntegral_congr_fun (E := ℂ) measurableSet_Ioi fun u _ ↦ ?_
        simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
          Complex.conj_ofNat, hcosh_conj]
      rw [hconj, Complex.conj_re]
    have habs_int : (∫ s : ℝ, (g s).re) = 2 * ∫ t in Ioi (0 : ℝ), (g t).re := by
      have h1 := integral_comp_abs (f := fun s : ℝ ↦ (g s).re)
      rwa [(by ext s; rcases le_or_gt 0 s with hs | hs <;> simp [abs_of_nonneg, abs_of_neg,
        hre_even, hs] : (fun s : ℝ ↦ (g |s|).re) = fun s : ℝ ↦ (g s).re)] at h1
    have hpt : ∀ t : ℝ, (g t).re = cos (2 * r * t) * (w t).re - sin (2 * r * t) * (w t).im := by
      intro t
      have hexp : Complex.exp (Complex.I * (2 * r : ℂ) * (t : ℂ)) =
          ((cos (2 * r * t) : ℝ) : ℂ) + ((sin (2 * r * t) : ℝ) : ℂ) * Complex.I := by
        rw [(show Complex.I * (2 * r : ℂ) * (t : ℂ) = ((2 * r * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      change (Complex.exp (Complex.I * (2 * r : ℂ) * (t : ℂ)) * w t).re = _
      rw [hexp, add_mul, Complex.add_re, Complex.re_ofReal_mul,
        mul_assoc (↑(sin (2 * r * t))) Complex.I (w t), Complex.re_ofReal_mul, Complex.I_mul_re]
      ring
    refine ⟨?_, ?_⟩
    · simp_rw [← hpt]; exact hg_int.re.integrableOn
    · rw [hC, ← RCLike.re_to_complex]; erw [← integral_re hg_int]
      dsimp only [RCLike.re_to_complex]; rw [habs_int]; simp_rw [hpt]
  obtain ⟨hint_pos, hid_pos⟩ := hre_id τ
  obtain ⟨hint_neg, hid_neg⟩ := hre_id (-τ)
  have hsub := congrArg₂ (· - ·) hid_pos hid_neg
  rw [besselKImag_neg_left, ← mul_sub, ← integral_sub hint_pos hint_neg] at hsub
  rw [show exp (2 * δ * τ) * besselKImag τ x ^ 2 - exp (2 * δ * -τ) * besselKImag τ x ^ 2 =
      2 * (sinh (2 * δ * τ) * besselKImag τ x ^ 2) by
      rw [sinh_eq, show -(2 * δ * τ) = 2 * δ * -τ by ring]; ring,
    show (2 * ∫ t in Ioi (0 : ℝ), ((cos (2 * τ * t) * (w t).re - sin (2 * τ * t) * (w t).im) -
        (cos (2 * -τ * t) * (w t).re - sin (2 * -τ * t) * (w t).im))) =
      2 * (-2 * ∫ t in Ioi (0 : ℝ), (w t).im * sin (2 * τ * t)) by
      rw [← integral_const_mul (-2 : ℝ)]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show 2 * -τ * t = -(2 * τ * t) by ring, cos_neg, sin_neg]; ring] at hsub
  simp only [w, ζ] at hsub; exact mul_left_cancel₀ two_ne_zero hsub

/-- **Nicholson–Macdonald integral representation**: for `x > 0` and `τ > 0`,
`K_{i τ}(x) ^ 2 = (π / sinh (π * τ)) * ∫ t in Ioi 0, J_0(2 * x * sinh t) * sin (2 * τ * t)`. -/
theorem besselKImag_sq_eq_integral_besselJ_zero {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    besselKImag τ x ^ 2 =
      (π / sinh (π * τ)) * ∫ t in Ioi (0 : ℝ), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) := by
  let δ : ℕ → ℝ := fun n ↦ π / 2 - (π / 4) / ((n : ℝ) + 1)
  have hδ_le_quarter : ∀ n : ℕ, (π / 4) / ((n : ℝ) + 1) ≤ π / 4 := fun n ↦
    div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  have hδ0 : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    have h1 := hδ_le_quarter n; dsimp [δ]; linarith [Real.pi_pos]
  have hδ1 : ∀ n : ℕ, δ n < π / 2 := fun n ↦ by
    have hpos : 0 < (π / 4) / ((n : ℝ) + 1) := by positivity
    dsimp [δ]; linarith
  have hcos_pos : ∀ n : ℕ, 0 < cos (δ n) := fun n ↦
    cos_pos_of_mem_Ioo ⟨by linarith [hδ0 n, Real.pi_pos], hδ1 n⟩
  have hδ_tend : Tendsto δ atTop (𝓝 (π / 2)) := by
    simpa [δ] using (tendsto_const_nhds (x := π / 2)).sub
      ((tendsto_const_nhds (x := π / 4)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  let ζ : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) + (δ n : ℂ) * Complex.I
  let F : ℕ → ℝ → ℝ := fun n t ↦
    -2 * ((Complex.besselK 0 (2 * (x : ℂ) * Complex.cosh (ζ n t))).im * sin (2 * τ * t))
  let F₀ : ℝ → ℝ := fun t ↦ π * (besselJ 0 (2 * x * sinh t) * sin (2 * τ * t))
  let B : ℝ → ℝ := fun t ↦ 2 * √(π / (2 * x * √2 * sinh t))
  have hB_cont : ContinuousOn B (Ioi 0) :=
    continuousOn_const.mul (ContinuousOn.sqrt (ContinuousOn.div₀ continuousOn_const
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * x * √2 * sinh t).continuousOn
      fun t (ht : 0 < t) ↦ (mul_pos (by positivity) (sinh_pos_iff.mpr ht)).ne'))
  have hB_int : IntegrableOn B (Ioi 0) := by
    have hIoc : IntegrableOn B (Ioc 0 1) := by
      have hmono : Monotone (fun u : ℝ ↦ sinh u - u) :=
        monotone_of_deriv_nonneg (by fun_prop) fun u ↦ by
          rw [deriv_fun_sub differentiable_sinh.differentiableAt differentiableAt_fun_id,
            Real.deriv_sinh, deriv_id'']; linarith [one_le_cosh u]
      have hdom : IntegrableOn (fun t : ℝ ↦ 2 * √(π / (2 * x * √2)) * t ^ (-(1 / 2 : ℝ)))
          (Ioc 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1).const_mul _
      refine hdom.mono' ((hB_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsinh_ge : t ≤ sinh t := by
        have h0 := hmono ht.1.le; dsimp only at h0; rw [sinh_zero, sub_zero] at h0; linarith
      dsimp only [B]; rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : √(π / (2 * x * √2 * sinh t)) ≤ √(π / (2 * x * √2 * t)) :=
        sqrt_le_sqrt (div_le_div_of_nonneg_left pi_pos.le (mul_pos (by positivity) ht.1)
          (mul_le_mul_of_nonneg_left hsinh_ge (by positivity)))
      have heq1 : √(π / (2 * x * √2 * t)) = √(π / (2 * x * √2)) * t ^ (-(1 / 2 : ℝ)) := by
        rw [sqrt_div pi_pos.le, sqrt_div pi_pos.le, sqrt_mul (by positivity),
          div_eq_mul_inv, mul_inv_rev, rpow_neg ht.1.le, ← sqrt_eq_rpow]; ring
      linarith
    have hIoi : IntegrableOn B (Ioi 1) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ 2 * √(π / (x * √2 / 2)) * exp (-(1 / 2 : ℝ) * t))
          (Ioi 1) := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul _
      refine hdom.mono' ((hB_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hsinh_exp : exp t / 4 ≤ sinh t := by
        have hexp1 : 2 ≤ exp t := by linarith [add_one_le_exp t]
        have hexp_neg : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        rw [sinh_eq]; linarith
      dsimp only [B]; rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : √(π / (2 * x * √2 * sinh t)) ≤ √(π / (x * √2 / 2 * exp t)) := by
        refine sqrt_le_sqrt (div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_)
        rw [show x * √2 / 2 * exp t = (2 * x * √2) * (exp t / 4) by ring]
        exact mul_le_mul_of_nonneg_left hsinh_exp (by positivity)
      have heq1 : √(π / (x * √2 / 2 * exp t)) = √(π / (x * √2 / 2)) * exp (-(1 / 2 : ℝ) * t) := by
        rw [div_mul_eq_div_div, sqrt_div (by positivity), sqrt_eq_rpow (exp t), ← exp_mul,
          div_eq_mul_inv, ← exp_neg]; congr 2; ring
      linarith
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    have hcont : Continuous fun t : ℝ ↦ F n t := by
      refine continuous_const.mul ((Complex.continuous_im.comp ?_).mul (by fun_prop))
      refine (Complex.differentiableOn_besselK 0).continuousOn.comp_continuous (by fun_prop)
        fun t ↦ ?_
      have _ := hcos_pos n
      change 0 < (2 * (x : ℂ) * Complex.cosh (ζ n t)).re
      have hre : (2 * (x : ℂ) * Complex.cosh (ζ n t)).re = 2 * x * cosh t * cos (δ n) := by
        dsimp only [ζ]; rw [cosh_add_mul_I_eq]; simp [Complex.cos_ofReal_re]; ring
      rw [hre]; positivity
    exact hcont.aestronglyMeasurable
  have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F n t‖ ≤ B t := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have _ := hcos_pos n
    have hsin_ge : √2 / 2 ≤ sin (δ n) := by
      have hq := hδ_le_quarter n
      calc √2 / 2 = sin (π / 4) := Real.sin_pi_div_four.symm
        _ ≤ sin (δ n) := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (hδ1 n).le (by dsimp [δ]; linarith)
    have hsin_pos : 0 < sin (δ n) := lt_of_lt_of_le (by positivity) hsin_ge
    have hz_eq : 2 * (x : ℂ) * Complex.cosh (ζ n t) =
        ((2 * x * cosh t * cos (δ n) : ℝ) : ℂ) +
          ((2 * x * sinh t * sin (δ n) : ℝ) : ℂ) * Complex.I := by
      dsimp only [ζ]; rw [cosh_add_mul_I_eq]; push_cast; ring
    have ha : 0 < 2 * x * cosh t * cos (δ n) := by positivity
    have hb : 0 < 2 * x * sinh t * sin (δ n) :=
      mul_pos (mul_pos (by positivity) (sinh_pos_iff.mpr ht)) hsin_pos
    dsimp only [F, B]; rw [norm_eq_abs, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, hz_eq]
    have hK_le : |(Complex.besselK 0 (((2 * x * cosh t * cos (δ n) : ℝ) : ℂ) +
        ((2 * x * sinh t * sin (δ n) : ℝ) : ℂ) * Complex.I)).im| ≤
          √(π / (2 * x * √2 * sinh t)) := by
      refine (Complex.abs_im_le_norm _).trans
        ((norm_besselK_zero_le_sqrt_pi_div_two_mul_exp_neg ha hb).trans ?_)
      have hexp1 : exp (-(2 * x * cosh t * cos (δ n))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hsqrt1 : √(π / (2 * (2 * x * sinh t * sin (δ n)))) ≤ √(π / (2 * x * √2 * sinh t)) := by
        refine sqrt_le_sqrt (div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_)
        have hsinh_pos := sinh_pos_iff.mpr ht; nlinarith
      exact (mul_le_mul_of_nonneg_left hexp1 (sqrt_nonneg _)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hK_le (abs_sin_le_one _) (abs_nonneg _)
      (by positivity)) zero_le_two).trans_eq (by ring)
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioi 0), Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (F₀ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    set u : ℝ := 2 * x * cosh t
    set v : ℝ := 2 * x * sinh t
    have hv : 0 < v := mul_pos (by positivity) (sinh_pos_iff.mpr ht)
    let p : ℕ → ℝ × ℝ := fun n ↦ (u * cos (δ n), v * sin (δ n))
    have hp_tend : Tendsto p atTop (𝓝 (0, v)) := by
      have h1 : Tendsto (fun n : ℕ ↦ u * cos (δ n)) atTop (𝓝 0) := by
        simpa [Real.cos_pi_div_two] using
          tendsto_const_nhds.mul ((Real.continuous_cos.tendsto _).comp hδ_tend)
      have h2 : Tendsto (fun n : ℕ ↦ v * sin (δ n)) atTop (𝓝 v) := by
        simpa [Real.sin_pi_div_two] using
          tendsto_const_nhds.mul ((Real.continuous_sin.tendsto _).comp hδ_tend)
      exact h1.prodMk_nhds h2
    have hp_mem : ∀ᶠ n in atTop, p n ∈ {q : ℝ × ℝ | 0 < q.1 ∧ v / 2 < q.2} := by
      have h2 : Tendsto (fun n : ℕ ↦ v * sin (δ n)) atTop (𝓝 v) := by
        simpa using tendsto_const_nhds.mul ((Real.continuous_sin.tendsto _).comp hδ_tend)
      filter_upwards [h2.eventually (Ioi_mem_nhds (half_lt_self hv))] with n hn
      exact ⟨mul_pos (by positivity) (hcos_pos n), hn⟩
    have hK_lim := (tendsto_neg_im_besselK_zero hv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p hp_tend hp_mem)
    have hcongr : ∀ n : ℕ, F n t =
        2 * (-(Complex.besselK 0 (((p n).1 : ℂ) + ((p n).2 : ℂ) * Complex.I)).im) *
          sin (2 * τ * t) := fun n ↦ by
      dsimp only [F, p, u, v, ζ]
      rw [show 2 * (x : ℂ) * Complex.cosh ((t : ℂ) + (δ n : ℂ) * Complex.I) =
          ((2 * x * cosh t * cos (δ n) : ℝ) : ℂ) +
            ((2 * x * sinh t * sin (δ n) : ℝ) : ℂ) * Complex.I by
        rw [cosh_add_mul_I_eq]; push_cast; ring]; ring
    simp_rw [hcongr]
    have hlim2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hK_lim).mul_const (sin (2 * τ * t))
    rwa [show 2 * ((π / 2) * besselJ 0 v) * sin (2 * τ * t) = F₀ t by dsimp only [F₀, v]; ring]
      at hlim2
  have hdom := tendsto_integral_of_dominated_convergence B hF_meas hB_int hF_bd hF_lim
  have hlhs_tend : Tendsto (fun n : ℕ ↦ sinh (2 * δ n * τ) * besselKImag τ x ^ 2) atTop
      (𝓝 (sinh (π * τ) * besselKImag τ x ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * δ n * τ) atTop (𝓝 (π * τ)) := by
      simpa [show 2 * (π / 2) * τ = π * τ by ring] using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hδ_tend).mul_const τ
    exact ((Real.continuous_sinh.tendsto _).comp h1).mul_const _
  have heq_n : ∀ n : ℕ, sinh (2 * δ n * τ) * besselKImag τ x ^ 2 = ∫ t in Ioi (0 : ℝ), F n t :=
    fun n ↦ by
      dsimp only [F, ζ]
      rw [sinh_mul_besselKImag_sq_eq_integral_im hx τ (hδ0 n) (hδ1 n), integral_const_mul]
  have hid := tendsto_nhds_unique hlhs_tend (hdom.congr fun n ↦ (heq_n n).symm)
  dsimp only [F₀] at hid; rw [integral_const_mul] at hid
  have hsinh_ne : sinh (π * τ) ≠ 0 := (sinh_pos_iff.mpr (mul_pos pi_pos hτ)).ne'
  calc besselKImag τ x ^ 2 = (sinh (π * τ) * besselKImag τ x ^ 2) / sinh (π * τ) := by
        field_simp [hsinh_ne]
    _ = (π / sinh (π * τ)) * ∫ t in Ioi (0 : ℝ), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) := by
        rw [hid]; ring

/-- **Improper `J_1`–`cos(2 τ arsinh y)` integral**: for `x > 0` and `τ > 0`,
`1 - 2 x ∫_0^R J_1(2 x y) cos(2 τ arsinh y) dy → (2 τ / π) sinh(π τ) K_{i τ}(x) ^ 2` as
`R → ∞`. -/
theorem tendsto_integral_besselJ_one_mul_cos_arsinh {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    Tendsto
      (fun R : ℝ ↦ 1 - 2 * x * ∫ y in (0 : ℝ)..R, besselJ 1 (2 * x * y) * cos (2 * τ * arsinh y))
      atTop (𝓝 ((2 * τ / π) * sinh (π * τ) * besselKImag τ x ^ 2)) := by
  have heq_R : ∀ R : ℝ, 0 ≤ R →
      1 - 2 * x * ∫ y in (0 : ℝ)..R, besselJ 1 (2 * x * y) * cos (2 * τ * arsinh y) =
        besselJ 0 (2 * x * R) * cos (2 * τ * arsinh R) +
          2 * τ * ∫ t in (0 : ℝ)..(arsinh R), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) := by
    intro R hR
    let u : ℝ → ℝ := fun y ↦ besselJ 0 (2 * x * y)
    let u' : ℝ → ℝ := fun y ↦ -2 * x * besselJ 1 (2 * x * y)
    let v : ℝ → ℝ := fun y ↦ cos (2 * τ * arsinh y)
    let v' : ℝ → ℝ := fun y ↦ -2 * τ * sin (2 * τ * arsinh y) / √(1 + y ^ 2)
    have hu : ∀ y ∈ [[(0 : ℝ), R]], HasDerivAt u (u' y) y := fun y _ ↦ by
      have hd0 := (hasDerivAt_besselJ_int 0 (2 * x * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * x))
      have hfn : (besselJ ((0 : ℤ) : ℝ) ∘ fun t : ℝ ↦ 2 * x * t) = u := by ext t; simp [u]
      rw [hfn] at hd0; refine hd0.congr_deriv ?_; dsimp only [u']
      rw [show ((0 : ℤ) : ℝ) - 1 = ((-1 : ℤ) : ℝ) by norm_num,
        show ((0 : ℤ) : ℝ) + 1 = ((1 : ℤ) : ℝ) by norm_num, besselJ_neg_int 1]; simp; ring
    have hv : ∀ y ∈ [[(0 : ℝ), R]], HasDerivAt v (v' y) y := fun y _ ↦
      (((Real.hasDerivAt_arsinh y).const_mul (2 * τ)).cos).congr_deriv (by dsimp only [v']; ring)
    have hu' : IntervalIntegrable u' volume 0 R := by
      have hc : Continuous u' := by
        dsimp only [u']; rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num]
        exact continuous_const.mul ((continuous_besselJ_int 1).comp' (by fun_prop))
      exact hc.intervalIntegrable 0 R
    have hv' : IntervalIntegrable v' volume 0 R :=
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul Real.continuous_arsinh))).div
        (by fun_prop) fun y ↦ (sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
          (sq_nonneg y))).ne').intervalIntegrable 0 R
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hu0 : u 0 = 1 := by
      dsimp only [u]; rw [mul_zero,
        show besselJ 0 (0 : ℝ) = besselJ ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) by norm_num,
        besselJ_int_eq_integral 0 ((0 : ℤ) : ℝ)]; simp [pi_ne_zero]
    have hv0 : v 0 = 1 := by simp [v]
    have hint_uv' : (∫ y in (0 : ℝ)..R, u y * v' y) =
        -2 * τ * ∫ y in (0 : ℝ)..R, besselJ 0 (2 * x * y) *
          (sin (2 * τ * arsinh y) / √(1 + y ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [u, v']; ring
    have hint_u'v : (∫ y in (0 : ℝ)..R, u' y * v y) =
        -2 * x * ∫ y in (0 : ℝ)..R, besselJ 1 (2 * x * y) * cos (2 * τ * arsinh y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [u', v]; ring
    have hsub_cov : (∫ y in (0 : ℝ)..R, besselJ 0 (2 * x * y) *
          (sin (2 * τ * arsinh y) / √(1 + y ^ 2))) =
        ∫ t in (0 : ℝ)..(arsinh R), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) := by
      have hcov := integral_image_eq_integral_abs_deriv_smul (s := Ioc (0 : ℝ) (arsinh R))
        measurableSet_Ioc (fun t _ ↦ (hasDerivAt_sinh t).hasDerivWithinAt) sinh_injective.injOn
        (fun y : ℝ ↦ besselJ 0 (2 * x * y) * (sin (2 * τ * arsinh y) / √(1 + y ^ 2)))
      have himg : sinh '' Ioc (0 : ℝ) (arsinh R) = Ioc (0 : ℝ) R := by
        ext y; simp only [mem_image, mem_Ioc]
        refine ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ ⟨sinh_pos_iff.mpr ht.1,
          (sinh_le_sinh.mpr ht.2).trans_eq (sinh_arsinh R)⟩, fun hy ↦ ?_⟩
        refine ⟨arsinh y, ⟨?_, arsinh_strictMono.monotone hy.2⟩, sinh_arsinh y⟩
        rw [← arsinh_zero]; exact arsinh_strictMono hy.1
      rw [himg, ← intervalIntegral.integral_of_le hR] at hcov
      rw [hcov, intervalIntegral.integral_of_le
        (by rw [← arsinh_zero]; exact arsinh_strictMono.monotone hR)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hsqrt : √(1 + sinh t ^ 2) = cosh t := by
        rw [show 1 + sinh t ^ 2 = cosh t ^ 2 by linear_combination -cosh_sq_sub_sinh_sq t,
          sqrt_sq (cosh_pos t).le]
      simp [abs_of_pos (cosh_pos t), arsinh_sinh, hsqrt]; field_simp [(cosh_pos t).ne']
    rw [hint_uv', hint_u'v, hu0, hv0, hsub_cov] at hibp; dsimp only [u, v] at hibp; linarith
  have hterm1 : Tendsto (fun R : ℝ ↦ besselJ 0 (2 * x * R) * cos (2 * τ * arsinh R))
      atTop (𝓝 0) := by
    obtain ⟨C, _, hJ⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun R : ℝ ↦ C * (2 * x * R) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_id.const_mul_atTop (by positivity))).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [eventually_ge_atTop (1 / (2 * x))] with R hR
    have harg1 : 1 ≤ 2 * x * R := by
      have h1 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * x)
      rwa [mul_one_div_cancel (by positivity : (2 * x) ≠ 0)] at h1
    rw [norm_eq_abs, abs_mul]
    exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)).trans
      (hJ _ harg1)
  have harsinh_top : Tendsto arsinh atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨sinh B, fun R hR ↦ by rw [← arsinh_sinh B]; exact arsinh_strictMono.monotone hR⟩
  have hterm2 : Tendsto (fun R : ℝ ↦
      2 * τ * ∫ t in (0 : ℝ)..(arsinh R), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t)) atTop
      (𝓝 ((2 * τ / π) * sinh (π * τ) * besselKImag τ x ^ 2)) := by
    have hint_lim := (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_besselJ_zero_mul_sin hx τ) harsinh_top).const_mul (2 * τ)
    have hval : 2 * τ * ∫ t in Ioi (0 : ℝ), besselJ 0 (2 * x * sinh t) * sin (2 * τ * t) =
        (2 * τ / π) * sinh (π * τ) * besselKImag τ x ^ 2 := by
      rw [besselKImag_sq_eq_integral_besselJ_zero hx hτ]
      have hsinh_ne : sinh (π * τ) ≠ 0 := (sinh_pos_iff.mpr (mul_pos pi_pos hτ)).ne'
      field_simp [pi_ne_zero, hsinh_ne]
    rwa [hval] at hint_lim
  simpa using (hterm1.add hterm2).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (heq_R R hR).symm)

end PaperLib.Real

end

