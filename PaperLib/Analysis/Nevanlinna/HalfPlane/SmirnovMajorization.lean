module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedType
public import PaperLib.Analysis.Nevanlinna.HalfPlane.BoundedTypeIntegrability
public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Nevanlinna.HalfPlane.BlaschkeProduct
import PaperLib.Analysis.Nevanlinna.HalfPlane.CarlemanLogarithm
import PaperLib.Analysis.Nevanlinna.HalfPlane.HarmonicMajorization
import PaperLib.Analysis.Nevanlinna.HalfPlane.Identities
import PaperLib.Analysis.Nevanlinna.HalfPlane.NevanlinnaFactorization
import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
import PaperLib.Analysis.Nevanlinna.HalfPlane.PoissonLogIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Smirnov Majorization on the Upper Half-Plane

This module proves the Smirnov Poisson majorization inequality on
`UpperHalfPlane.upperHalfPlaneSet`: every function `f` holomorphic on `ℍ`, meromorphic on an open
`G ⊇ {z : ℂ | 0 ≤ z.im}`, having bounded characteristic `uhpCharacteristic f G r ≤ C` (`1 ≤ r`)
or bounded type on `ℍ`, and bounded along at least one vertical ray `{x₀ + i y : Y₀ ≤ y}`, belongs
to the Smirnov class on `ℍ`:
`Real.posLog ‖f z‖ ≤ ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖` for every `z ∈ ℍ`.

## Main declarations

* `ValueDistribution.smirnovMajorization_of_uhpCharacteristic_bddAbove`: Smirnov Poisson
  majorization from uniform upper boundedness of `uhpCharacteristic f G r` (`1 ≤ r`) and boundedness
  along a vertical ray `{x₀ + i y : Y₀ ≤ y}`.
* `ValueDistribution.smirnovMajorization_of_isBoundedTypeOn`: Smirnov Poisson majorization from
  `IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet` and boundedness along a vertical ray.
* `ValueDistribution.smirnovMajorization_of_isBoundedTypeOnOnePoint`: `OnePoint ℂ` version of
  `ValueDistribution.smirnovMajorization_of_isBoundedTypeOn`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory MeromorphicOn Metric PaperLib.Analysis.Complex Real Set Topology
open PaperLib.ValueDistribution
open scoped Interval

namespace ValueDistribution

private lemma uhpClosure_subset_cc_sm {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G) :
    {z : ℂ | 0 ≤ z.im} ⊆ connectedComponentIn G Complex.I :=
  (convex_halfSpace_im_ge (r := (0 : ℝ))).isPreconnected.subset_connectedComponentIn (by simp) hG

private lemma integrable_poissonKernelUHP_mul_div_sm {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ poissonKernelUHP z t * u t) volume := by
  have hP_bd : ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ t : ℝ, poissonKernelUHP z t ≤ C_P / (1 + t ^ 2) := by
    let C_P : ℝ := (2 / Real.pi) * max ((1 + 4 * z.re ^ 2) / z.im) z.im
    refine ⟨C_P, by positivity, fun t ↦ ?_⟩
    have hnum : 1 + t ^ 2 ≤ 2 * (z.re - t) ^ 2 + (1 + 4 * z.re ^ 2) := by
      nlinarith [sq_nonneg (t - 2 * z.re), sq_nonneg t, sq_nonneg z.re]
    have h1 : 1 + 4 * z.re ^ 2 ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im := by
      calc 1 + 4 * z.re ^ 2 = z.im * ((1 + 4 * z.re ^ 2) / z.im) :=
            (mul_div_cancel₀ _ hz.ne').symm
        _ ≤ z.im * max ((1 + 4 * z.re ^ 2) / z.im) z.im :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hz.le
    have h2 : z.im ≤ max ((1 + 4 * z.re ^ 2) / z.im) z.im := le_max_right _ _
    have h3 : z.im * (2 * (z.re - t) ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * (z.re - t) ^ 2 := by
      nlinarith [sq_nonneg (z.re - t)]
    have h4 : z.im * (1 + 4 * z.re ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * z.im ^ 2 := by
      nlinarith [sq_nonneg z.im, h1]
    have hratio : z.im * (1 + t ^ 2) ≤
        (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im) * ((z.re - t) ^ 2 + z.im ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hnum hz.le]
    have hratio' : (1 / Real.pi) * (z.im * (1 + t ^ 2)) ≤
        (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
          ((z.re - t) ^ 2 + z.im ^ 2)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    rw [poissonKernelUHP_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 / Real.pi * z.im * (1 + t ^ 2)
        = (1 / Real.pi) * (z.im * (1 + t ^ 2)) := by ring
      _ ≤ (1 / Real.pi) * (2 * max ((1 + 4 * z.re ^ 2) / z.im) z.im *
            ((z.re - t) ^ 2 + z.im ^ 2)) := hratio'
      _ = C_P * ((z.re - t) ^ 2 + z.im ^ 2) := by dsimp only [C_P]; ring
  obtain ⟨C_P, hCP_nn, hCP⟩ := hP_bd
  have hu_meas : AEStronglyMeasurable u volume := by
    have h2 : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
    refine (hu.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr (.of_forall fun t ↦ ?_)
    exact div_mul_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  refine (hu.norm.const_mul C_P).mono'
    ((integrable_poissonKernelUHP hz).aestronglyMeasurable.mul hu_meas)
    (.of_forall fun t ↦ ?_)
  have hP_nn := poissonKernelUHP_nonneg hz t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
  calc poissonKernelUHP z t * |u t|
      ≤ (C_P / (1 + t ^ 2)) * |u t| := by gcongr; exact hCP t
    _ = C_P * ‖u t / (1 + t ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]; ring

private lemma neg_uhpConjLog_eq_half_log {x₀ y : ℝ} {p : ℂ} (hp : 0 < p.im) (hy : 0 < y)
    (hne : y ≠ p.im) :
    -uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I) =
      (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) := by
  let z : ℂ := (x₀ : ℂ) + (y : ℂ) * Complex.I
  have hzp_ne : z - p ≠ 0 := fun h ↦ hne <| by
    have him := congrArg Complex.im h
    simp only [z, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, Complex.zero_im] at him
    linarith
  have hzc_ne : z - starRingEnd ℂ p ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [z, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, Complex.conj_im, Complex.zero_im] at him
    linarith
  have hden_eq : ‖z - p‖ ^ 2 = (x₀ - p.re) ^ 2 + (y - p.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, sq]
  have hnum_eq : ‖z - starRingEnd ℂ p‖ ^ 2 = ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) + 4 * p.im * y := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.mul_I_im, zero_add, Complex.conj_im, sub_neg_eq_add]
    ring
  have hden_pos : 0 < (x₀ - p.re) ^ 2 + (y - p.im) ^ 2 := by
    rw [← hden_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hzp_ne)
  have hq_pos : 0 < ‖z - starRingEnd ℂ p‖ / ‖z - p‖ :=
    div_pos (norm_pos_iff.mpr hzc_ne) (norm_pos_iff.mpr hzp_ne)
  rw [uhpConjLog_def, neg_sub,
    ← Real.log_div (norm_pos_iff.mpr hzc_ne).ne' (norm_pos_iff.mpr hzp_ne).ne']
  have hsq_log : Real.log ((‖z - starRingEnd ℂ p‖ / ‖z - p‖) ^ 2) =
      2 * Real.log (‖z - starRingEnd ℂ p‖ / ‖z - p‖) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hratio_eq : (‖z - starRingEnd ℂ p‖ / ‖z - p‖) ^ 2 =
      1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by
    rw [div_pow, hnum_eq, hden_eq, add_div, div_self hden_pos.ne']
  rw [← hratio_eq, hsq_log]
  ring

private lemma measurable_neg_uhpConjLog_ray (x₀ : ℝ) (p : ℂ) :
    Measurable (fun y : ℝ ↦ max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) := by
  have hc1 : Continuous (fun y : ℝ ↦ ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - p‖) :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).norm
  have hc2 : Continuous (fun y : ℝ ↦ ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - starRingEnd ℂ p‖) :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).norm
  have hm : Measurable (fun y : ℝ ↦
      -(Real.log ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - p‖ -
        Real.log ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - starRingEnd ℂ p‖)) :=
    ((Real.measurable_log.comp hc1.measurable).sub
      (Real.measurable_log.comp hc2.measurable)).neg
  have heq : (fun y : ℝ ↦ max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) =
      fun y : ℝ ↦ max (-(Real.log ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - p‖ -
        Real.log ‖(x₀ : ℂ) + (y : ℂ) * Complex.I - starRingEnd ℂ p‖)) 0 := by
    ext y; rw [uhpConjLog_def]
  rw [heq]
  exact hm.max measurable_const

private lemma lintegral_neg_log_div_one (v : ℝ) (hv : 0 < v) :
    ∫⁻ y in Set.Ioo 0 v, ENNReal.ofReal (-Real.log ((v - y) / v)) = ENNReal.ofReal v := by
  have hmer : MeromorphicOn (fun y : ℝ ↦ (v - y) / v) [[0, v]] := fun y _ ↦ by
    rw [show (fun y : ℝ ↦ (v - y) / v) = fun y : ℝ ↦ (v - y) * v⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _]
    exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).meromorphicAt
  have hint : IntervalIntegrable (fun y : ℝ ↦ -Real.log ((v - y) / v)) volume 0 v := by
    change IntervalIntegrable (-fun y : ℝ ↦ Real.log ((v - y) / v)) volume 0 v
    exact hmer.intervalIntegrable_log.neg
  have hintOn : IntegrableOn (fun y : ℝ ↦ -Real.log ((v - y) / v)) (Set.Ioo 0 v) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.le).mp hint)
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 v)), 0 ≤ -Real.log ((v - y) / v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [neg_nonneg]
    exact Real.log_nonpos (div_nonneg (sub_nonneg.mpr hy.2.le) hv.le)
      ((div_le_one hv).mpr (by linarith [hy.1]))
  have heq_val : ∫ y in Set.Ioo 0 v, -Real.log ((v - y) / v) = v := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le hv.le,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun t ↦ Real.log (t / v)),
      sub_self, sub_zero, intervalIntegral.integral_comp_div (f := Real.log) hv.ne',
      zero_div, div_self hv.ne', smul_eq_mul, integral_log_from_zero,
      Real.log_one, mul_zero, zero_sub, mul_neg_one, neg_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn hnn, heq_val]

private lemma lintegral_neg_log_div_two (v : ℝ) (hv : 0 < v) :
    ∫⁻ y in Set.Ioo v (2 * v), ENNReal.ofReal (-Real.log ((y - v) / v)) = ENNReal.ofReal v := by
  have hmer : MeromorphicOn (fun y : ℝ ↦ (y - v) / v) [[v, 2 * v]] := fun y _ ↦ by
    rw [show (fun y : ℝ ↦ (y - v) / v) = fun y : ℝ ↦ (y - v) * v⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _]
    exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).meromorphicAt
  have hint : IntervalIntegrable (fun y : ℝ ↦ -Real.log ((y - v) / v)) volume v (2 * v) := by
    change IntervalIntegrable (-fun y : ℝ ↦ Real.log ((y - v) / v)) volume v (2 * v)
    exact hmer.intervalIntegrable_log.neg
  have hintOn : IntegrableOn (fun y : ℝ ↦ -Real.log ((y - v) / v)) (Set.Ioo v (2 * v)) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint)
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ioo v (2 * v))), 0 ≤ -Real.log ((y - v) / v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [neg_nonneg]
    exact Real.log_nonpos (div_nonneg (sub_nonneg.mpr hy.1.le) hv.le)
      ((div_le_one hv).mpr (by linarith [hy.2]))
  have heq_val : ∫ y in Set.Ioo v (2 * v), -Real.log ((y - v) / v) = v := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← intervalIntegral.integral_of_le (by linarith : v ≤ 2 * v),
      intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_right (fun t ↦ Real.log (t / v)) v,
      sub_self, show 2 * v - v = v by ring,
      intervalIntegral.integral_comp_div (f := Real.log) hv.ne',
      zero_div, div_self hv.ne', smul_eq_mul, integral_log_from_zero,
      Real.log_one, mul_zero, zero_sub, mul_neg_one, neg_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn hnn, heq_val]

private lemma lintegral_neg_uhpConjLog_Ioc_le {x₀ : ℝ} {p : ℂ} (hp : 0 < p.im) {Y : ℝ}
    (hY : max 1 (2 * |x₀|) ≤ Y) :
    ∫⁻ y in Set.Ioc Y (2 * Y),
      ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) ≤
      ENNReal.ofReal (594 * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2))) := by
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hYx : 2 * |x₀| ≤ Y := (le_max_right _ _).trans hY
  have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
  have hY2_pos : 1 ≤ Y ^ 2 := by nlinarith
  have hp_norm : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hmeas_Ioc : (volume.restrict (Set.Ioc Y (2 * Y))) ({p.im} : Set ℝ) = 0 :=
    le_bot_iff.mp
      ((Measure.restrict_le_self _).trans_eq ((Set.countable_singleton _).measure_zero _))
  by_cases hbig : 4 * Y ≤ |p.re| ∨ 4 * Y ≤ p.im
  · have hae : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioc Y (2 * Y))),
        ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) ≤
          ENNReal.ofReal (48 * Y * (p.im / (1 + ‖p‖ ^ 2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        measure_eq_zero_iff_ae_notMem.mp hmeas_Ioc] with y hy hne
      have hy_pos : 0 < y := hY_pos.trans hy.1
      rw [neg_uhpConjLog_eq_half_log hp hy_pos hne]
      have hden_ge : (1 + ‖p‖ ^ 2) / 12 ≤ (x₀ - p.re) ^ 2 + (y - p.im) ^ 2 := by
        rw [hp_norm]
        have hre_case : 4 * Y ≤ |p.re| → p.re ^ 2 / 4 ≤ (x₀ - p.re) ^ 2 := fun hre ↦ by
          have h1 : |p.re| / 2 ≤ |x₀ - p.re| := by
            have htri := abs_add_le (x₀ - p.re) (-x₀)
            have hid : (x₀ - p.re) + (-x₀) = -p.re := by ring
            rw [hid, abs_neg, abs_neg] at htri
            linarith
          have hsq := sq_le_sq' (by linarith [abs_nonneg (x₀ - p.re)]) h1
          rw [sq_abs, div_pow, sq_abs] at hsq
          linarith
        have him_case : 4 * Y ≤ p.im → p.im ^ 2 / 4 ≤ (y - p.im) ^ 2 := fun him ↦ by
          have h1 : p.im / 2 ≤ p.im - y := by linarith [hy.2]
          nlinarith
        rcases hbig with hre | him
        · have hre_lb := hre_case hre
          have hre_sq : 16 * Y ^ 2 ≤ p.re ^ 2 := by
            rw [← sq_abs p.re]; nlinarith [abs_nonneg p.re]
          by_cases him2 : 4 * Y ≤ p.im
          · have him_lb := him_case him2
            have him_sq : 16 * Y ^ 2 ≤ p.im ^ 2 := by nlinarith
            linarith [hY2_pos]
          · push Not at him2
            have him_sq : p.im ^ 2 ≤ 16 * Y ^ 2 := by nlinarith
            linarith [sq_nonneg (y - p.im), hY2_pos]
        · have him_lb := him_case him
          have him_sq : 16 * Y ^ 2 ≤ p.im ^ 2 := by nlinarith
          have hre_sq : p.re ^ 2 ≤ 16 * Y ^ 2 ∨ 4 * Y ≤ |p.re| := by
            rcases le_or_gt (4 * Y) |p.re| with h | h
            · exact Or.inr h
            · left; rw [← sq_abs p.re]; nlinarith [abs_nonneg p.re]
          rcases hre_sq with hre_le | hre_ge
          · linarith [sq_nonneg (x₀ - p.re), hY2_pos]
          · have hre_lb := hre_case hre_ge
            have hre_sq : 16 * Y ^ 2 ≤ p.re ^ 2 := by
              rw [← sq_abs p.re]; nlinarith [abs_nonneg p.re]
            linarith [hY2_pos]
      have harg_nn : 0 ≤ 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by positivity
      have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y /
          ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      rw [max_eq_left hlog_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_le : Real.log (1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) ≤
          4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by
        have h := Real.log_le_sub_one_of_pos (by positivity :
          0 < 1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2))
        linarith
      have hden_pos : 0 < (1 + ‖p‖ ^ 2) / 12 := by positivity
      calc (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2))
          ≤ (1 / 2 : ℝ) * (4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (4 * p.im * (2 * Y) / ((1 + ‖p‖ ^ 2) / 12)) := by
            gcongr; exact hy.2
        _ = 48 * Y * (p.im / (1 + ‖p‖ ^ 2)) := by
            field_simp [(by positivity : 1 + ‖p‖ ^ 2 ≠ 0)]; ring
    calc ∫⁻ y in Set.Ioc Y (2 * Y),
          ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)
        ≤ ∫⁻ _ in Set.Ioc Y (2 * Y), ENNReal.ofReal (48 * Y * (p.im / (1 + ‖p‖ ^ 2))) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (48 * Y * (p.im / (1 + ‖p‖ ^ 2))) * ENNReal.ofReal Y := by
          rw [setLIntegral_const, Real.volume_Ioc, show 2 * Y - Y = Y by ring]
      _ = ENNReal.ofReal (48 * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (594 * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr; norm_num
  · push Not at hbig
    have hp_sq_lt : 1 + ‖p‖ ^ 2 ≤ 33 * Y ^ 2 := by
      rw [hp_norm]
      have hre_sq : p.re ^ 2 ≤ 16 * Y ^ 2 := by
        rw [← sq_abs p.re]; nlinarith [abs_nonneg p.re, hbig.1]
      have him_sq : p.im ^ 2 ≤ 16 * Y ^ 2 := by nlinarith [hbig.2]
      linarith
    have hY2_conv : ∀ C₀ : ℝ, 0 ≤ C₀ →
        C₀ * p.im ≤ (C₀ * 33) * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2)) := fun C₀ hC₀ ↦ by
      calc C₀ * p.im = (C₀ * (1 + ‖p‖ ^ 2)) * (p.im / (1 + ‖p‖ ^ 2)) := by
            field_simp [(by positivity : 1 + ‖p‖ ^ 2 ≠ 0)]
        _ ≤ (C₀ * (33 * Y ^ 2)) * (p.im / (1 + ‖p‖ ^ 2)) := by gcongr
        _ = (C₀ * 33) * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2)) := by ring
    by_cases hv_small : p.im < Y / 2
    · have hae : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioc Y (2 * Y))),
          ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) ≤
            ENNReal.ofReal (16 * p.im / Y) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          measure_eq_zero_iff_ae_notMem.mp hmeas_Ioc] with y hy hne
        have hy_pos : 0 < y := hY_pos.trans hy.1
        rw [neg_uhpConjLog_eq_half_log hp hy_pos hne]
        have hden_ge : Y ^ 2 / 4 ≤ (x₀ - p.re) ^ 2 + (y - p.im) ^ 2 := by
          have h1 : Y / 2 ≤ y - p.im := by linarith [hy.1]
          nlinarith [sq_nonneg (x₀ - p.re)]
        have harg_nn : 0 ≤ 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by positivity
        have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y /
            ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        rw [max_eq_left hlog_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_le : Real.log (1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) ≤
            4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by
          have h := Real.log_le_sub_one_of_pos (by positivity :
            0 < 1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2))
          linarith
        calc (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2))
            ≤ (1 / 2 : ℝ) * (4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) := by gcongr
          _ ≤ (1 / 2 : ℝ) * (4 * p.im * (2 * Y) / (Y ^ 2 / 4)) := by gcongr; exact hy.2
          _ = 16 * p.im / Y := by field_simp [hY_pos.ne']; ring
      calc ∫⁻ y in Set.Ioc Y (2 * Y),
            ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)
          ≤ ∫⁻ _ in Set.Ioc Y (2 * Y), ENNReal.ofReal (16 * p.im / Y) :=
            lintegral_mono_ae hae
        _ = ENNReal.ofReal (16 * p.im / Y) * ENNReal.ofReal Y := by
            rw [setLIntegral_const, Real.volume_Ioc, show 2 * Y - Y = Y by ring]
        _ = ENNReal.ofReal (16 * p.im) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hY_pos.ne']
        _ ≤ ENNReal.ofReal (594 * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact (hY2_conv 16 (by norm_num)).trans (by gcongr; norm_num)
    · push Not at hv_small
      let h₂ : ℝ → ℝ := fun y ↦ if y ∈ Set.Ioo 0 p.im then -Real.log ((p.im - y) / p.im) else 0
      let h₃ : ℝ → ℝ := fun y ↦
        if y ∈ Set.Ioo p.im (2 * p.im) then -Real.log ((y - p.im) / p.im) else 0
      have hh₂_meas : Measurable (fun y ↦ ENNReal.ofReal (h₂ y)) := by
        refine ENNReal.continuous_ofReal.measurable.comp ?_
        exact Measurable.ite measurableSet_Ioo
          ((Real.measurable_log.comp ((continuous_const.sub continuous_id).div_const
            p.im).measurable).neg) measurable_const
      have hh₃_meas : Measurable (fun y ↦ ENNReal.ofReal (h₃ y)) := by
        refine ENNReal.continuous_ofReal.measurable.comp ?_
        exact Measurable.ite measurableSet_Ioo
          ((Real.measurable_log.comp ((continuous_id.sub continuous_const).div_const
            p.im).measurable).neg) measurable_const
      have hae : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioc Y (2 * Y))),
          ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) ≤
            ENNReal.ofReal 8 + ENNReal.ofReal (h₂ y) + ENNReal.ofReal (h₃ y) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          measure_eq_zero_iff_ae_notMem.mp hmeas_Ioc] with y hy hne
        have hy_pos : 0 < y := hY_pos.trans hy.1
        rw [neg_uhpConjLog_eq_half_log hp hy_pos hne]
        have harg_nn : 0 ≤ 4 * p.im * y / ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2) := by positivity
        have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y /
            ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        rw [max_eq_left hlog_nn]
        have hh₂_nn : 0 ≤ h₂ y := by
          dsimp only [h₂]; split_ifs with hmem
          · rw [neg_nonneg]
            exact Real.log_nonpos (div_nonneg (sub_nonneg.mpr hmem.2.le) hp.le)
              ((div_le_one hp).mpr (by linarith [hmem.1]))
          · exact le_rfl
        have hh₃_nn : 0 ≤ h₃ y := by
          dsimp only [h₃]; split_ifs with hmem
          · rw [neg_nonneg]
            exact Real.log_nonpos (div_nonneg (sub_nonneg.mpr hmem.1.le) hp.le)
              ((div_le_one hp).mpr (by linarith [hmem.2]))
          · exact le_rfl
        rw [← ENNReal.ofReal_add (by norm_num) hh₂_nn,
          ← ENNReal.ofReal_add (add_nonneg (by norm_num) hh₂_nn) hh₃_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hden_ge : (y - p.im) ^ 2 ≤ (x₀ - p.re) ^ 2 + (y - p.im) ^ 2 := by
          linarith [sq_nonneg (x₀ - p.re)]
        have hden_pos : 0 < (y - p.im) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hnum_le : 4 * p.im * y ≤ 16 * p.im ^ 2 := by
          have hy4 : y ≤ 4 * p.im := by linarith [hy.2]
          nlinarith
        have hstep1 : (1 / 2 : ℝ) * Real.log (1 + 4 * p.im * y /
            ((x₀ - p.re) ^ 2 + (y - p.im) ^ 2)) ≤
            (1 / 2 : ℝ) * Real.log (1 + 16 * p.im ^ 2 / (y - p.im) ^ 2) := by
          gcongr
        refine hstep1.trans ?_
        by_cases hfar : p.im ≤ |y - p.im|
        · have h16 : 16 * p.im ^ 2 / (y - p.im) ^ 2 ≤ 16 := by
            rw [div_le_iff₀ hden_pos]
            have hsq : p.im ^ 2 ≤ (y - p.im) ^ 2 := by
              rw [← sq_abs (y - p.im)]; nlinarith [abs_nonneg (y - p.im)]
            linarith
          have hlog17 : Real.log (1 + 16 * p.im ^ 2 / (y - p.im) ^ 2) ≤ 16 :=
            calc Real.log (1 + 16 * p.im ^ 2 / (y - p.im) ^ 2)
                ≤ Real.log 17 := Real.log_le_log (by positivity) (by linarith)
              _ ≤ 17 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
              _ = 16 := by norm_num
          linarith
        · push Not at hfar
          have hlt17 : 1 + 16 * p.im ^ 2 / (y - p.im) ^ 2 ≤ 17 * (p.im / |y - p.im|) ^ 2 := by
            have h1 : (y - p.im) ^ 2 ≤ p.im ^ 2 := by
              rw [← sq_abs (y - p.im)]; nlinarith [abs_nonneg (y - p.im)]
            rw [div_pow, sq_abs, one_add_div hden_pos.ne', ← mul_div_assoc,
              div_le_div_iff₀ hden_pos hden_pos]
            nlinarith [hden_pos]
          have hlog_split : (1 / 2 : ℝ) * Real.log (1 + 16 * p.im ^ 2 / (y - p.im) ^ 2) ≤
              8 + (-Real.log (|y - p.im| / p.im)) := by
            have habs_pos : 0 < |y - p.im| := abs_pos.mpr (sub_ne_zero.mpr hne)
            have h1 := Real.log_le_log (by positivity) hlt17
            have h2 : Real.log (17 * (p.im / |y - p.im|) ^ 2) =
                Real.log 17 + 2 * (-Real.log (|y - p.im| / p.im)) := by
              rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (div_ne_zero hp.ne' habs_pos.ne')),
                Real.log_pow, Nat.cast_ofNat, ← Real.log_inv, inv_div]
            have h3 : Real.log 17 ≤ 16 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)
              linarith
            linarith
          have hsum_eq : -Real.log (|y - p.im| / p.im) ≤ h₂ y + h₃ y := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hmem : y ∈ Set.Ioo 0 p.im := ⟨hy_pos, hlt⟩
              have habs : |y - p.im| = p.im - y := by rw [abs_of_neg (by linarith)]; ring
              have h2eq : h₂ y = -Real.log (|y - p.im| / p.im) := by
                simp only [h₂, hmem, ↓reduceIte, habs]
              linarith
            · have hy_lt : y < 2 * p.im := by
                have := abs_of_pos (sub_pos.mpr hgt)
                linarith
              have hmem : y ∈ Set.Ioo p.im (2 * p.im) := ⟨hgt, hy_lt⟩
              have habs : |y - p.im| = y - p.im := abs_of_pos (by linarith)
              have h3eq : h₃ y = -Real.log (|y - p.im| / p.im) := by
                simp only [h₃, hmem, ↓reduceIte, habs]
              linarith
          linarith
      have hh₂_int_le : ∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₂ y) ≤ ENNReal.ofReal p.im := by
        calc ∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₂ y)
            ≤ ∫⁻ y : ℝ, ENNReal.ofReal (h₂ y) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in Set.Ioo 0 p.im, ENNReal.ofReal (-Real.log ((p.im - y) / p.im)) := by
              rw [← lintegral_indicator measurableSet_Ioo]
              refine lintegral_congr fun y ↦ ?_
              dsimp only [h₂]
              by_cases hmem : y ∈ Set.Ioo 0 p.im
              · simp [hmem]
              · simp [hmem]
          _ = ENNReal.ofReal p.im := lintegral_neg_log_div_one p.im hp
      have hh₃_int_le : ∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₃ y) ≤ ENNReal.ofReal p.im := by
        calc ∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₃ y)
            ≤ ∫⁻ y : ℝ, ENNReal.ofReal (h₃ y) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in Set.Ioo p.im (2 * p.im), ENNReal.ofReal (-Real.log ((y - p.im) / p.im)) := by
              rw [← lintegral_indicator measurableSet_Ioo]
              refine lintegral_congr fun y ↦ ?_
              dsimp only [h₃]
              by_cases hmem : y ∈ Set.Ioo p.im (2 * p.im)
              · simp [hmem]
              · simp [hmem]
          _ = ENNReal.ofReal p.im := lintegral_neg_log_div_two p.im hp
      calc ∫⁻ y in Set.Ioc Y (2 * Y),
            ENNReal.ofReal (max (-uhpConjLog p ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)
          ≤ ∫⁻ y in Set.Ioc Y (2 * Y),
              ((ENNReal.ofReal 8 + ENNReal.ofReal (h₂ y)) + ENNReal.ofReal (h₃ y)) :=
            lintegral_mono_ae hae
        _ = (∫⁻ _ in Set.Ioc Y (2 * Y), ENNReal.ofReal 8) +
              (∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₂ y)) +
              (∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (h₃ y)) := by
            rw [lintegral_add_right _ hh₃_meas,
              lintegral_add_right _ hh₂_meas]
        _ ≤ ENNReal.ofReal (8 * Y) + ENNReal.ofReal p.im + ENNReal.ofReal p.im := by
            gcongr
            rw [setLIntegral_const, Real.volume_Ioc, show 2 * Y - Y = Y by ring,
              ← ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal (8 * Y + p.im + p.im) := by
            rw [← ENNReal.ofReal_add (by positivity) hp.le,
              ← ENNReal.ofReal_add (by positivity) hp.le]
        _ ≤ ENNReal.ofReal (18 * p.im) := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (594 * Y ^ 2 * (p.im / (1 + ‖p‖ ^ 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (594 : ℝ) = 18 * 33 by norm_num]
            exact hY2_conv 18 (by norm_num)

/-- **Smirnov majorization on `ℍ` (from characteristic bound)**: if `f` is meromorphic on an open
neighborhood `G ⊇ {z : ℂ | 0 ≤ z.im}`, analytic on `UpperHalfPlane.upperHalfPlaneSet`, has
uniformly bounded characteristic `uhpCharacteristic f G r ≤ C` (`1 ≤ r`), and is bounded along at
least one vertical ray `{x₀ + i y : Y₀ ≤ y}`, then `f` belongs to the Smirnov class on `ℍ`:
`Real.posLog ‖f z‖ ≤ ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖` for every `z ∈ ℍ`. -/
theorem smirnovMajorization_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf_m : MeromorphicOn f G) (hf_an : AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C)
    {x₀ Y₀ M₀ : ℝ} (hM₀ : ∀ y : ℝ, Y₀ ≤ y → ‖f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Integrable (fun t : ℝ ↦ poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖) volume ∧
      Real.posLog ‖f z‖ ≤
        ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖ := by
  have hint_posLog : Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume :=
    integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hG hf_m hC
  refine ⟨hint_posLog, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := hz
  have hint_P_posLog : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖)
      volume := integrable_poissonKernelUHP_mul_div_sm hint_posLog hz_pos
  refine ⟨hint_P_posLog, ?_⟩
  let G₀ : Set ℂ := connectedComponentIn G Complex.I
  have hG₀ : {z : ℂ | 0 ≤ z.im} ⊆ G₀ := uhpClosure_subset_cc_sm hG
  have hf₀ : MeromorphicOn f G₀ := hf_m.mono_set (connectedComponentIn_subset G Complex.I)
  by_cases htop : ∃ w ∈ G₀, meromorphicOrderAt f w = ⊤
  · obtain ⟨w₀, hw₀, hw₀_top⟩ := htop
    have hall_top : ∀ w ∈ G₀, meromorphicOrderAt f w = ⊤ := fun w hw ↦
      hf₀.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_connectedComponentIn hw₀ hw
        hw₀_top
    have hord_top : analyticOrderAt f z = ⊤ := by
      have h := (hf_an z hz).meromorphicOrderAt_eq
      rw [hall_top z (hG₀ hz_pos.le)] at h
      by_contra hnt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
      rw [← hn] at h
      simp at h
    have hf_z0 : f z = 0 := (analyticOrderAt_eq_top.mp hord_top).self_of_nhds
    rw [hf_z0, norm_zero, Real.posLog_zero]
    exact integral_nonneg fun t ↦ mul_nonneg (poissonKernelUHP_nonneg hz_pos t) Real.posLog_nonneg
  · push Not at htop
    obtain ⟨ι₀, ι_inf, p₀, p_inf, O_f, θ, a, hp₀_im, hsum_0, hp_inf_im, _, hp_inf_sing,
      _, hOf_prop, hθ_norm, hpt_an, _⟩ :=
      exists_nevanlinna_factorization_of_uhpCharacteristic_bddAbove hGo hG hf_m htop hC
    have hinf_empty : IsEmpty ι_inf :=
      ⟨fun k ↦ hp_inf_sing k (hf_an (p_inf k) (hp_inf_im k))⟩
    have ha_nonneg : 0 ≤ a := by
      by_contra ha_neg
      push Not at ha_neg
      have hpos_a : 0 < -a := neg_pos.mpr ha_neg
      have hc₀ : Countable ι₀ := by
        have hsupp : Function.support (fun k : ι₀ ↦ (p₀ k).im / (1 + ‖p₀ k‖ ^ 2)) = Set.univ := by
          ext k; simp only [Function.mem_support, Set.mem_univ, iff_true]
          exact (div_pos (hp₀_im k) (by positivity)).ne'
        have hc := hsum_0.countable_support; rw [hsupp] at hc
        exact Set.countable_univ_iff.mp hc
      classical
      let w : ι₀ → ℝ := fun k ↦ (p₀ k).im / (1 + ‖p₀ k‖ ^ 2)
      let δ : ℝ := (-a) / (4 * 594)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨S, hS_dist⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_0.hasSum δ hδ_pos)
      have hS_tail : ∑' k : ι₀, (if k ∈ S then (0 : ℝ) else w k) ≤ δ := by
        have hs1 : Summable (fun k : ι₀ ↦ if k ∈ S then w k else 0) :=
          summable_of_ne_finset_zero (s := S) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
        have hs2 : Summable (fun k : ι₀ ↦ if k ∈ S then (0 : ℝ) else w k) :=
          hsum_0.of_nonneg_of_le
            (fun k ↦ by
              by_cases hk : k ∈ S
              · simp [hk]
              · simp only [hk, ↓reduceIte]; exact div_nonneg (hp₀_im k).le (by positivity))
            (fun k ↦ by
              by_cases hk : k ∈ S
              · simp only [hk, ↓reduceIte]; exact div_nonneg (hp₀_im k).le (by positivity)
              · simp only [hk, ↓reduceIte]; rfl)
        have hsplit : (∑' k : ι₀, if k ∈ S then w k else 0) +
            (∑' k : ι₀, if k ∈ S then (0 : ℝ) else w k) = ∑' k : ι₀, w k := by
          rw [← hs1.tsum_add hs2]
          refine tsum_congr fun k ↦ ?_
          by_cases hk : k ∈ S <;> simp [hk]
        have hS_eq : ∑' k : ι₀, (if k ∈ S then w k else 0) = ∑ k ∈ S, w k := by
          rw [tsum_eq_sum fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
        have hdist := hS_dist S le_rfl
        rw [Real.dist_eq] at hdist
        have h1 : -δ < (∑ k ∈ S, w k) - ∑' k : ι₀, w k := by
          simpa only [w] using (abs_lt.mp hdist).1
        linarith
      have hu_log : Integrable (fun t : ℝ ↦ Real.log ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume :=
        integrable_log_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hGo hG hf_m hC
      have hu_abs : Integrable (fun t : ℝ ↦ |Real.log ‖f (t : ℂ)‖| / (1 + t ^ 2)) volume := by
        refine hu_log.norm.congr (.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
      let u_abs : ℝ → ℝ := fun t ↦ |Real.log ‖f (t : ℂ)‖|
      have hP_tend : Tendsto (fun y : ℝ ↦
          (∫ t : ℝ, poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t * u_abs t) / y)
          atTop (𝓝 0) := by
        let G_dom : ℝ → ℝ := fun t ↦ ((2 + 2 * x₀ ^ 2) / Real.pi) * (u_abs t / (1 + t ^ 2))
        have hG_int : Integrable G_dom volume := hu_abs.const_mul _
        have hF_meas : ∀ᶠ y : ℝ in atTop, AEStronglyMeasurable
            (fun t : ℝ ↦ (poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t / y) * u_abs t)
            volume :=
          (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ by
            have hy_pos : 0 < y := zero_lt_one.trans_le hy
            have hz_y : 0 < ((x₀ : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy_pos]
            exact ((integrable_poissonKernelUHP_mul_div_sm
              hu_abs hz_y).div_const y).aestronglyMeasurable.congr
              (.of_forall fun t ↦ by ring)
        have hF_bd : ∀ᶠ y : ℝ in atTop, ∀ᵐ t ∂volume,
            ‖(poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t / y) * u_abs t‖ ≤ G_dom t :=
          (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ .of_forall fun t ↦ by
            have hy_pos : 0 < y := zero_lt_one.trans_le hy
            have hy2 : 1 ≤ y ^ 2 := by nlinarith
            have hz_y : 0 < ((x₀ : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy_pos]
            have hP_nn : 0 ≤ poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t :=
              poissonKernelUHP_nonneg hz_y t
            have hnn : 0 ≤ (poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t / y) * u_abs t :=
              mul_nonneg (div_nonneg hP_nn hy_pos.le) (abs_nonneg _)
            rw [Real.norm_of_nonneg hnn, poissonKernelUHP_def]
            have hre : ((x₀ : ℂ) + (y : ℂ) * Complex.I).re = x₀ := by simp
            have him : ((x₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
            rw [hre, him]
            have hnum : 1 + t ^ 2 ≤ (2 + 2 * x₀ ^ 2) * ((x₀ - t) ^ 2 + y ^ 2) := by
              have h1 : t ^ 2 ≤ 2 * (x₀ - t) ^ 2 + 2 * x₀ ^ 2 := by
                nlinarith [sq_nonneg (t - 2 * x₀)]
              nlinarith [sq_nonneg (x₀ - t), sq_nonneg x₀]
            have hP_div : ((1 / Real.pi) * (y / ((x₀ - t) ^ 2 + y ^ 2)) / y) =
                (1 / Real.pi) / ((x₀ - t) ^ 2 + y ^ 2) := by
              field_simp [hy_pos.ne']
            rw [hP_div]
            have hfrac : (1 / Real.pi) / ((x₀ - t) ^ 2 + y ^ 2) ≤
                ((2 + 2 * x₀ ^ 2) / Real.pi) / (1 + t ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hpi : 0 ≤ 1 / Real.pi := by positivity
              calc (1 / Real.pi) * (1 + t ^ 2)
                  ≤ (1 / Real.pi) * ((2 + 2 * x₀ ^ 2) * ((x₀ - t) ^ 2 + y ^ 2)) :=
                    mul_le_mul_of_nonneg_left hnum hpi
                _ = ((2 + 2 * x₀ ^ 2) / Real.pi) * ((x₀ - t) ^ 2 + y ^ 2) := by ring
            calc ((1 / Real.pi) / ((x₀ - t) ^ 2 + y ^ 2)) * u_abs t
                ≤ (((2 + 2 * x₀ ^ 2) / Real.pi) / (1 + t ^ 2)) * u_abs t :=
                  mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
              _ = G_dom t := by dsimp only [G_dom]; ring
        have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun y : ℝ ↦
            (poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t / y) * u_abs t) atTop (𝓝 0) :=
          .of_forall fun t ↦ by
            have heq : (fun y : ℝ ↦
                (poissonKernelUHP ((x₀ : ℂ) + (y : ℂ) * Complex.I) t / y) * u_abs t) =ᶠ[atTop]
                fun y : ℝ ↦ (u_abs t / Real.pi) / ((x₀ - t) ^ 2 + y ^ 2) :=
              (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ by
                have hy_pos : 0 < y := zero_lt_one.trans_le hy
                have hden_ne : (x₀ - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
                dsimp only
                rw [poissonKernelUHP_def]
                simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
                  neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add]
                field_simp [hy_pos.ne', Real.pi_ne_zero, hden_ne]
            refine Tendsto.congr' heq.symm ?_
            have hden : Tendsto (fun y : ℝ ↦ (x₀ - t) ^ 2 + y ^ 2) atTop atTop :=
              tendsto_atTop_add_const_left _ ((x₀ - t) ^ 2)
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
            exact tendsto_const_nhds.div_atTop hden
        have hint_tend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          G_dom hF_meas hF_bd hG_int hF_lim
        rw [integral_zero] at hint_tend
        refine hint_tend.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with y _
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun t ↦ by ring)
      obtain ⟨Y_P, hYP⟩ := (eventually_atTop.mp (Metric.tendsto_nhds.mp hP_tend ((-a) / 8)
        (by positivity)))
      let M₁ : ℝ := max M₀ 1
      have hM₁_1 : 1 ≤ M₁ := le_max_right _ _
      have hM₁_log : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁_1
      let C_S : ℝ := ∑ k ∈ S, (p₀ k).im
      have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun k _ ↦ (hp₀_im k).le
      let Y : ℝ := max (max 1 (2 * |x₀|)) (max (max Y₀ Y_P)
        (max (2 * C_S) ((Real.log M₁ + 8 * C_S) * 8 / (-a) + 1)))
      have hY_ge_max : max 1 (2 * |x₀|) ≤ Y := le_max_left _ _
      have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY_ge_max
      have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
      have hYY₀ : Y₀ ≤ Y :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hYYP : Y_P ≤ Y :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hY_CS : 2 * C_S ≤ Y :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hY_alg : (Real.log M₁ + 8 * C_S) * 8 / (-a) + 1 ≤ Y :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      let bad_y : Set ℝ := {y : ℝ | (x₀ : ℂ) + (y : ℂ) * Complex.I ∈ Set.range p₀}
      have hbad_cnt : bad_y.Countable := by
        have hinj : Function.Injective (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I) :=
          fun y₁ y₂ h ↦ by simpa using congrArg Complex.im h
        exact (Set.countable_range p₀).preimage hinj
      have hbad_null : (volume.restrict (Set.Ioc Y (2 * Y))) bad_y = 0 :=
        le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hbad_cnt.measure_zero _))
      have hae_le : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioc Y (2 * Y))),
          ENNReal.ofReal ((-a) * Y) ≤
            ENNReal.ofReal (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) +
              ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else
                max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          measure_eq_zero_iff_ae_notMem.mp hbad_null] with y hy hnbad
        have hy_pos : 0 < y := hY_pos.trans hy.1
        let z_y : ℂ := (x₀ : ℂ) + (y : ℂ) * Complex.I
        have hz_y : z_y ∈ UpperHalfPlane.upperHalfPlaneSet := by
          change 0 < z_y.im; simp [z_y, hy_pos]
        have hne_p₀ : ∀ k : ι₀, z_y ≠ p₀ k := fun k hk ↦ hnbad ⟨k, hk.symm⟩
        have hB₀_ne : uhpBlaschkeProd p₀ z_y ≠ 0 := by
          rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp₀_im hsum_0 hz_y]
          rintro ⟨k, hk⟩; exact hne_p₀ k hk
        have hfac := hpt_an z_y hz_y (hf_an z_y hz_y)
        rw [uhpBlaschkeProd_empty p_inf, div_one] at hfac
        have hOf_ne : O_f z_y ≠ 0 := (hOf_prop z_y hz_y).1
        have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (by rw [hθ_norm]; exact one_pos)
        have hnorm_fac : ‖f z_y‖ = ‖uhpBlaschkeProd p₀ z_y‖ * ‖O_f z_y‖ * Real.exp (-a * y) := by
          rw [hfac, norm_mul, norm_mul, norm_mul, hθ_norm, one_mul, Complex.norm_exp]
          congr 2
          simp [z_y, Complex.mul_re, Complex.mul_im]
        have hlog_fac : Real.log ‖f z_y‖ =
            Real.log ‖uhpBlaschkeProd p₀ z_y‖ + Real.log ‖O_f z_y‖ + (-a * y) := by
          have h1 : ‖uhpBlaschkeProd p₀ z_y‖ ≠ 0 := norm_ne_zero_iff.mpr hB₀_ne
          have h2 : ‖O_f z_y‖ ≠ 0 := norm_ne_zero_iff.mpr hOf_ne
          have h3 : Real.exp (-a * y) ≠ 0 := (Real.exp_pos _).ne'
          rw [hnorm_fac, Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_exp]
        have hlog_f_ub : Real.log ‖f z_y‖ ≤ Real.log M₁ := by
          have hnm : ‖f z_y‖ ≤ M₁ := (hM₀ y (hYY₀.trans hy.1.le)).trans (le_max_left _ _)
          rcases eq_or_ne (f z_y) 0 with hf0 | hf_ne
          · rw [hf0, norm_zero, Real.log_zero]; exact hM₁_log
          · exact Real.log_le_log (norm_pos_iff.mpr hf_ne) hnm
        have hP_ub : |Real.log ‖O_f z_y‖| ≤ ((-a) / 4) * Y := by
          rw [(hOf_prop z_y hz_y).2]
          have h1 : |∫ t : ℝ, poissonKernelUHP z_y t * Real.log ‖f (t : ℂ)‖| ≤
              ∫ t : ℝ, poissonKernelUHP z_y t * u_abs t := by
            have hi := integrable_poissonKernelUHP_mul_div_sm hu_abs hz_y
            calc |∫ t : ℝ, poissonKernelUHP z_y t * Real.log ‖f (t : ℂ)‖|
                = ‖∫ t : ℝ, poissonKernelUHP z_y t * Real.log ‖f (t : ℂ)‖‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ∫ t : ℝ, ‖poissonKernelUHP z_y t * Real.log ‖f (t : ℂ)‖‖ :=
                  norm_integral_le_integral_norm _
              _ = ∫ t : ℝ, poissonKernelUHP z_y t * u_abs t := by
                  refine integral_congr_ae (.of_forall fun t ↦ ?_)
                  dsimp only [u_abs]
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hz_y t)]
          have h2 : (∫ t : ℝ, poissonKernelUHP z_y t * u_abs t) / y < (-a) / 8 := by
            have hd := hYP y (hYYP.trans hy.1.le)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (integral_nonneg fun t ↦
              mul_nonneg (poissonKernelUHP_nonneg hz_y t) (abs_nonneg _)) hy_pos.le)] at hd
            exact hd
          have h3 : ∫ t : ℝ, poissonKernelUHP z_y t * u_abs t ≤ ((-a) / 8) * (2 * Y) := by
            calc ∫ t : ℝ, poissonKernelUHP z_y t * u_abs t
                = ((∫ t : ℝ, poissonKernelUHP z_y t * u_abs t) / y) * y :=
                  (div_mul_cancel₀ _ hy_pos.ne').symm
              _ ≤ ((-a) / 8) * (2 * Y) := mul_le_mul h2.le hy.2 hy_pos.le (by positivity)
          linarith
        have hB₀_eq : -Real.log ‖uhpBlaschkeProd p₀ z_y‖ =
            ∑' k : ι₀, max (-uhpConjLog (p₀ k) z_y) 0 := by
          have hsum := neg_log_norm_uhpBlaschkeProd_hasSum hp₀_im hsum_0 hz_y hne_p₀
          rw [← hsum.tsum_eq]
          refine tsum_congr fun k ↦ ?_
          have hnn : 0 ≤ -uhpConjLog (p₀ k) z_y := by
            have hne_im : y ≠ (p₀ k).im ∨ x₀ ≠ (p₀ k).re := by
              by_contra h; push Not at h
              exact hne_p₀ k (Complex.ext (by simp [z_y, h.2]) (by simp [z_y, h.1]))
            rw [uhpConjLog_def, neg_sub, sub_nonneg]
            have hsq : ‖z_y - p₀ k‖ ^ 2 ≤ ‖z_y - starRingEnd ℂ (p₀ k)‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                Complex.normSq_apply]
              simp only [z_y, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
                Complex.ofReal_im, neg_zero, add_zero, Complex.conj_re, Complex.sub_im,
                Complex.add_im, Complex.mul_I_im, zero_add, Complex.conj_im, sub_neg_eq_add]
              nlinarith [hp₀_im k, hy_pos]
            exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_p₀ k)))
              (le_of_sq_le_sq hsq (norm_nonneg _))
          exact (max_eq_left hnn).symm
        have hB₀_split : -Real.log ‖uhpBlaschkeProd p₀ z_y‖ =
            (∑ k ∈ S, max (-uhpConjLog (p₀ k) z_y) 0) +
              (∑' k : ι₀, if k ∈ S then 0 else max (-uhpConjLog (p₀ k) z_y) 0) := by
          rw [hB₀_eq]
          have hs_all : Summable (fun k : ι₀ ↦ max (-uhpConjLog (p₀ k) z_y) 0) := by
            have h := (neg_log_norm_uhpBlaschkeProd_hasSum hp₀_im hsum_0 hz_y hne_p₀).summable
            refine h.congr_cofinite (Filter.Eventually.of_forall fun k ↦ ?_)
            have hnn : 0 ≤ -uhpConjLog (p₀ k) z_y := by
              rw [uhpConjLog_def, neg_sub, sub_nonneg]
              have hsq : ‖z_y - p₀ k‖ ^ 2 ≤ ‖z_y - starRingEnd ℂ (p₀ k)‖ ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
                  Complex.normSq_apply]
                simp only [z_y, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
                  Complex.ofReal_im, neg_zero, add_zero, Complex.conj_re, Complex.sub_im,
                  Complex.add_im, Complex.mul_I_im, zero_add, Complex.conj_im, sub_neg_eq_add]
                nlinarith [hp₀_im k, hy_pos]
              exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_p₀ k)))
                (le_of_sq_le_sq hsq (norm_nonneg _))
            exact (max_eq_left hnn).symm
          have hs1 : Summable (fun k : ι₀ ↦ if k ∈ S then max (-uhpConjLog (p₀ k) z_y) 0 else 0) :=
            summable_of_ne_finset_zero (s := S) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
          have hs2 : Summable (fun k : ι₀ ↦ if k ∈ S then 0 else max (-uhpConjLog (p₀ k) z_y) 0) :=
            hs_all.of_nonneg_of_le (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk])
              (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk])
          have hs_sum :
              (∑' k : ι₀, if k ∈ S then max (-uhpConjLog (p₀ k) z_y) 0 else 0) =
                ∑ k ∈ S, max (-uhpConjLog (p₀ k) z_y) 0 := by
            rw [tsum_eq_sum (s := S) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk]
            exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
          rw [← hs_sum, ← hs1.tsum_add hs2]
          refine tsum_congr fun k ↦ ?_
          by_cases hk : k ∈ S <;> simp [hk]
        have hS_sum_ub : ∑ k ∈ S, max (-uhpConjLog (p₀ k) z_y) 0 ≤ 8 * C_S / Y := by
          have hterm : ∀ k ∈ S, max (-uhpConjLog (p₀ k) z_y) 0 ≤ 8 * (p₀ k).im / Y := fun k hk ↦ by
            have hk_le : (p₀ k).im ≤ C_S := Finset.single_le_sum (fun j _ ↦ (hp₀_im j).le) hk
            have hy_2v : 2 * (p₀ k).im ≤ y := by linarith [hy.1, hY_CS]
            have hdiff_ne : y ≠ (p₀ k).im := by linarith [hp₀_im k]
            rw [neg_uhpConjLog_eq_half_log (hp₀_im k) hy_pos hdiff_ne]
            have hden_ge : y ^ 2 / 4 ≤ (x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2 := by
              have h1 : y / 2 ≤ y - (p₀ k).im := by linarith
              nlinarith [sq_nonneg (x₀ - (p₀ k).re)]
            have harg_nn : 0 ≤ 4 * (p₀ k).im * y / ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2) :=
              div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp₀_im k).le) hy_pos.le)
                (by positivity)
            have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + 4 * (p₀ k).im * y /
                ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2)) :=
              mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
            rw [max_eq_left hlog_nn]
            have hlog_le : Real.log (1 + 4 * (p₀ k).im * y /
                ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2)) ≤
                4 * (p₀ k).im * y / ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2) := by
              have h := Real.log_le_sub_one_of_pos (by positivity :
                0 < 1 + 4 * (p₀ k).im * y / ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2))
              linarith
            have hnum_nn : 0 ≤ 4 * (p₀ k).im * y :=
              mul_nonneg (mul_nonneg (by norm_num) (hp₀_im k).le) hy_pos.le
            calc (1 / 2 : ℝ) * Real.log (1 + 4 * (p₀ k).im * y /
                    ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2))
                ≤ (1 / 2 : ℝ) * (4 * (p₀ k).im * y /
                    ((x₀ - (p₀ k).re) ^ 2 + (y - (p₀ k).im) ^ 2)) := by gcongr
              _ ≤ (1 / 2 : ℝ) * (4 * (p₀ k).im * y / (y ^ 2 / 4)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge) (by positivity)
              _ = 8 * (p₀ k).im / y := by field_simp [hy_pos.ne']; ring
              _ ≤ 8 * (p₀ k).im / Y :=
                  div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hp₀_im k).le)
                    hY_pos hy.1.le
          calc ∑ k ∈ S, max (-uhpConjLog (p₀ k) z_y) 0
              ≤ ∑ k ∈ S, (8 * (p₀ k).im / Y) := Finset.sum_le_sum hterm
            _ = 8 * C_S / Y := by
                dsimp only [C_S]; rw [← Finset.sum_div, ← Finset.mul_sum]
        have hLHS_le : (-a) * Y ≤ Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y +
            (∑' k : ι₀, if k ∈ S then 0 else max (-uhpConjLog (p₀ k) z_y) 0) := by
          have h1 : (-a) * Y ≤ (-a) * y := mul_le_mul_of_nonneg_left hy.1.le hpos_a.le
          have h2 : (-a) * y = Real.log ‖f z_y‖ - Real.log ‖O_f z_y‖ +
              (-Real.log ‖uhpBlaschkeProd p₀ z_y‖) := by linarith [hlog_fac]
          have h3 : -Real.log ‖O_f z_y‖ ≤ |Real.log ‖O_f z_y‖| := neg_le_abs _
          linarith [h1, h2, h3, hlog_f_ub, hP_ub, hB₀_split, hS_sum_ub]
        have hsum_ofReal : ENNReal.ofReal (∑' k : ι₀, if k ∈ S then 0 else
            max (-uhpConjLog (p₀ k) z_y) 0) ≤
            ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else
              max (-uhpConjLog (p₀ k) z_y) 0) := by
          have hs_sub : Summable (fun k : ι₀ ↦ if k ∈ S then 0 else
              max (-uhpConjLog (p₀ k) z_y) 0) := by
            have hs_all : Summable (fun k : ι₀ ↦ max (-uhpConjLog (p₀ k) z_y) 0) := by
              have h := (neg_log_norm_uhpBlaschkeProd_hasSum hp₀_im hsum_0 hz_y hne_p₀).summable
              refine h.congr_cofinite (Filter.Eventually.of_forall fun k ↦ ?_)
              have hnn : 0 ≤ -uhpConjLog (p₀ k) z_y := by
                rw [uhpConjLog_def, neg_sub, sub_nonneg]
                have hsq : ‖z_y - p₀ k‖ ^ 2 ≤ ‖z_y - starRingEnd ℂ (p₀ k)‖ ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                    Complex.normSq_apply, Complex.normSq_apply]
                  simp only [z_y, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
                    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.conj_re,
                    Complex.sub_im, Complex.add_im, Complex.mul_I_im, zero_add, Complex.conj_im,
                    sub_neg_eq_add]
                  nlinarith [hp₀_im k, hy_pos]
                exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_p₀ k)))
                  (le_of_sq_le_sq hsq (norm_nonneg _))
              exact (max_eq_left hnn).symm
            exact hs_all.of_nonneg_of_le
              (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk])
              (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk])
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hs_sub]
        have htail_nn : 0 ≤ ∑' k : ι₀, if k ∈ S then 0 else max (-uhpConjLog (p₀ k) z_y) 0 :=
          tsum_nonneg fun k ↦ by split_ifs <;> positivity
        calc ENNReal.ofReal ((-a) * Y)
            ≤ ENNReal.ofReal ((Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) +
                (∑' k : ι₀, if k ∈ S then 0 else max (-uhpConjLog (p₀ k) z_y) 0)) :=
              ENNReal.ofReal_le_ofReal hLHS_le
          _ = ENNReal.ofReal (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) +
                ENNReal.ofReal (∑' k : ι₀, if k ∈ S then 0 else
                  max (-uhpConjLog (p₀ k) z_y) 0) :=
              ENNReal.ofReal_add (by positivity) htail_nn
          _ ≤ ENNReal.ofReal (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) +
                ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else
                  max (-uhpConjLog (p₀ k) z_y) 0) :=
              add_le_add le_rfl hsum_ofReal
      have hlhs_int : ∫⁻ _ in Set.Ioc Y (2 * Y), ENNReal.ofReal ((-a) * Y) =
          ENNReal.ofReal ((-a) * Y ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, show 2 * Y - Y = Y by ring,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hterm_meas : ∀ k : ι₀, AEMeasurable (fun y : ℝ ↦
          ENNReal.ofReal (if k ∈ S then 0 else
            max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0))
          (volume.restrict (Set.Ioc Y (2 * Y))) := fun k ↦ by
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceIte, ENNReal.ofReal_zero]
          exact measurable_const.aemeasurable
        · simp only [hk, ↓reduceIte]
          exact (ENNReal.continuous_ofReal.measurable.comp
            (measurable_neg_uhpConjLog_ray x₀ (p₀ k))).aemeasurable
      have hrhs_tsum_le : ∫⁻ y in Set.Ioc Y (2 * Y), ∑' k : ι₀,
          ENNReal.ofReal (if k ∈ S then 0 else
            max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0) ≤
          ENNReal.ofReal (((-a) / 4) * Y ^ 2) := by
        rw [lintegral_tsum hterm_meas]
        calc ∑' k : ι₀, ∫⁻ y in Set.Ioc Y (2 * Y), ENNReal.ofReal (if k ∈ S then 0 else
                max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)
            ≤ ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else 594 * Y ^ 2 * w k) := by
              refine tsum_le_tsum fun k ↦ ?_
              by_cases hk : k ∈ S
              · simp [hk]
              · simp only [hk, ↓reduceIte]
                exact lintegral_neg_uhpConjLog_Ioc_le (hp₀_im k) hY_ge_max
          _ = ENNReal.ofReal (∑' k : ι₀, if k ∈ S then 0 else 594 * Y ^ 2 * w k) := by
              have hterm_nn : ∀ k : ι₀, 0 ≤ if k ∈ S then (0 : ℝ) else 594 * Y ^ 2 * w k :=
                fun k ↦ by
                  by_cases hk : k ∈ S
                  · simp [hk]
                  · simp only [hk, ↓reduceIte]
                    exact mul_nonneg (by positivity) (div_nonneg (hp₀_im k).le (by positivity))
              have hs_sub : Summable (fun k : ι₀ ↦ if k ∈ S then 0 else 594 * Y ^ 2 * w k) :=
                (hsum_0.mul_left (594 * Y ^ 2)).of_nonneg_of_le hterm_nn (fun k ↦ by
                  by_cases hk : k ∈ S
                  · simp only [hk, ↓reduceIte]
                    exact mul_nonneg (by positivity) (div_nonneg (hp₀_im k).le (by positivity))
                  · simp only [hk, ↓reduceIte]; rfl)
              exact (ENNReal.ofReal_tsum_of_nonneg hterm_nn hs_sub).symm
          _ ≤ ENNReal.ofReal (((-a) / 4) * Y ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have heq_mul : (∑' k : ι₀, if k ∈ S then 0 else 594 * Y ^ 2 * w k) =
                  594 * Y ^ 2 * (∑' k : ι₀, if k ∈ S then 0 else w k) := by
                rw [← tsum_mul_left]
                refine tsum_congr fun k ↦ ?_
                split_ifs <;> ring
              rw [heq_mul]
              calc 594 * Y ^ 2 * (∑' k : ι₀, if k ∈ S then 0 else w k)
                  ≤ 594 * Y ^ 2 * δ := mul_le_mul_of_nonneg_left hS_tail (by positivity)
                _ = ((-a) / 4) * Y ^ 2 := by dsimp only [δ]; ring
      have htot_enn : ENNReal.ofReal ((-a) * Y ^ 2) ≤
          ENNReal.ofReal ((Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) * Y +
            ((-a) / 4) * Y ^ 2) := by
        calc ENNReal.ofReal ((-a) * Y ^ 2)
            = ∫⁻ _ in Set.Ioc Y (2 * Y), ENNReal.ofReal ((-a) * Y) := hlhs_int.symm
          _ ≤ ∫⁻ y in Set.Ioc Y (2 * Y),
                (ENNReal.ofReal (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) +
                  ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else
                    max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)) :=
              lintegral_mono_ae hae_le
          _ = (∫⁻ _ in Set.Ioc Y (2 * Y),
                ENNReal.ofReal (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y)) +
                (∫⁻ y in Set.Ioc Y (2 * Y), ∑' k : ι₀, ENNReal.ofReal (if k ∈ S then 0 else
                  max (-uhpConjLog (p₀ k) ((x₀ : ℂ) + (y : ℂ) * Complex.I)) 0)) :=
              lintegral_add_left measurable_const _
          _ ≤ ENNReal.ofReal ((Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) * Y) +
                ENNReal.ofReal (((-a) / 4) * Y ^ 2) := by
              refine add_le_add ?_ hrhs_tsum_le
              rw [setLIntegral_const, Real.volume_Ioc, show 2 * Y - Y = Y by ring,
                ← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal ((Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) * Y +
                ((-a) / 4) * Y ^ 2) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      have htot_real : (-a) * Y ^ 2 ≤
          (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) * Y + ((-a) / 4) * Y ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot_enn
      have halg_small : Real.log M₁ * Y + 8 * C_S < ((-a) / 8) * Y ^ 2 := by
        have h1 : Real.log M₁ + 8 * C_S < ((-a) / 8) * Y := by
          have := (div_lt_iff₀ hpos_a).mp (show (Real.log M₁ + 8 * C_S) * 8 / (-a) < Y by linarith)
          linarith
        nlinarith [hY1, hM₁_log, hCS_nn]
      have hrew : (Real.log M₁ + ((-a) / 4) * Y + 8 * C_S / Y) * Y + ((-a) / 4) * Y ^ 2 =
          (Real.log M₁ * Y + 8 * C_S) + ((-a) / 2) * Y ^ 2 := by
        field_simp [hY_pos.ne']; ring
      have hY2_pos : 0 < (-a) * Y ^ 2 := by positivity
      linarith
    have hfac_z := hpt_an z hz (hf_an z hz)
    rw [uhpBlaschkeProd_empty p_inf, div_one] at hfac_z
    have hnorm_le : ‖f z‖ ≤ ‖O_f z‖ := by
      have hB₀_le := norm_uhpBlaschkeProd_le_one hp₀_im hsum_0 hz_pos
      have hexp_le : ‖Complex.exp (Complex.I * (a : ℂ) * z)‖ ≤ 1 := by
        rw [Complex.norm_exp, show (Complex.I * (a : ℂ) * z).re = -a * z.im by
          simp [Complex.mul_re, Complex.mul_im] ]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hz_pos, ha_nonneg])
      rw [hfac_z, norm_mul, norm_mul, norm_mul, hθ_norm, one_mul]
      calc ‖uhpBlaschkeProd p₀ z‖ * ‖O_f z‖ * ‖Complex.exp (Complex.I * (a : ℂ) * z)‖
          ≤ 1 * ‖O_f z‖ * 1 := by gcongr
        _ = ‖O_f z‖ := by ring
    have hlog_Of_le : Real.log ‖O_f z‖ ≤
        ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖ := by
      rw [(hOf_prop z hz).2]
      have hu_log : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * Real.log ‖f (t : ℂ)‖) volume :=
        integrable_poissonKernelUHP_mul_div_sm
          (integrable_log_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hGo hG hf_m hC) hz_pos
      refine MeasureTheory.integral_mono hu_log hint_P_posLog fun t ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (poissonKernelUHP_nonneg hz_pos t)
      rw [Real.posLog_apply]
      exact le_max_right _ _
    have hint_nn : 0 ≤ ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖ :=
      integral_nonneg fun t ↦ mul_nonneg (poissonKernelUHP_nonneg hz_pos t) Real.posLog_nonneg
    rcases eq_or_ne (f z) 0 with hfz | hfz
    · simpa [hfz] using hint_nn
    · rw [Real.posLog_apply]
      exact max_le hint_nn
        ((Real.log_le_log (norm_pos_iff.mpr hfz) hnorm_le).trans hlog_Of_le)

/-- **Smirnov majorization on `ℍ` (from `IsBoundedTypeOn`)**. -/
theorem smirnovMajorization_of_isBoundedTypeOn
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf_m : MeromorphicOn f G) (hf_an : AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hbt : IsBoundedTypeOn f UpperHalfPlane.upperHalfPlaneSet)
    {x₀ Y₀ M₀ : ℝ} (hM₀ : ∀ y : ℝ, Y₀ ≤ y → ‖f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Integrable (fun t : ℝ ↦ poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖) volume ∧
      Real.posLog ‖f z‖ ≤
        ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖ :=
  let ⟨_, _, hC⟩ := uhpCharacteristic_isBounded_of_isBoundedTypeOn hGo hG hf_m hbt
  smirnovMajorization_of_uhpCharacteristic_bddAbove hGo hG hf_m hf_an hC hM₀

/-- **Smirnov majorization on `ℍ` (from `IsBoundedTypeOnOnePoint`)**. -/
theorem smirnovMajorization_of_isBoundedTypeOnOnePoint
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf_m : MeromorphicOn f G) (hf_an : AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hbt : IsBoundedTypeOnOnePoint (fun z ↦ (f z : OnePoint ℂ)) UpperHalfPlane.upperHalfPlaneSet)
    {x₀ Y₀ M₀ : ℝ} (hM₀ : ∀ y : ℝ, Y₀ ≤ y → ‖f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      Integrable (fun t : ℝ ↦ poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖) volume ∧
      Real.posLog ‖f z‖ ≤
        ∫ t : ℝ, poissonKernelUHP z t * Real.posLog ‖f (t : ℂ)‖ :=
  smirnovMajorization_of_isBoundedTypeOn hGo hG hf_m hf_an
    (isBoundedTypeOnOnePoint_coe_iff.mp hbt) hM₀

end ValueDistribution
