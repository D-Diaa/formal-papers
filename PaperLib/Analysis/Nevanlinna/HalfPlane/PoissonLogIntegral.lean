module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Nevanlinna.HalfPlane.HarmonicMajorization
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poisson Integral of Logarithmic Boundary Factors and Arc Average Bounds

This module evaluates the upper half-plane Poisson integral of
`t ↦ Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖` for parameters `a : ℂ` with `a.im ≤ 0`,
and proves a uniform semicircular arc-average bound for upper half-plane Poisson integrals
`∫ t, poissonKernelUHP z t * u t` whenever `t ↦ u t / (1 + t ^ 2)` is integrable on `ℝ`.

## Main declarations

* `Complex.poissonIntegralUHP_log_norm_sub_div_add_I`: for any `a : ℂ` with `a.im ≤ 0` and
  `z : ℂ` with `0 < z.im`, `t ↦ poissonKernelUHP z t * Real.log ‖(t - a) / (t + i)‖` is
  integrable on `ℝ` and its integral equals `Real.log ‖(z - a) / (z + i)‖`.
* `Complex.uhpArcAvg_poissonIntegralUHP_abs_le`: for `u : ℝ → ℝ` with `u(t)/(1+t^2) ∈ L^1(ℝ)`
  and `r ≥ 1`, `uhpArcAvg (fun z ↦ |∫ t, poissonKernelUHP z t * u t|) r` is at most
  `(10 / π) * ∫ t, |u t| / (1 + t ^ 2)`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory MeromorphicOn Metric PaperLib.Analysis.Complex
  Real Set Topology
open scoped Interval

namespace Complex

private lemma add_I_norm_ge_one {w : ℂ} (hw : 0 ≤ w.im) : 1 ≤ ‖w + Complex.I‖ := by
  have him : 1 ≤ (w + Complex.I).im := by simp only [Complex.add_im, Complex.I_im]; linarith
  exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm (w + Complex.I)))

private lemma add_I_ne_zero_of_im_gt {w : ℂ} (hw : (-1 / 2 : ℝ) < w.im) : w + Complex.I ≠ 0 :=
  fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith

private lemma ofReal_add_I_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 :=
  add_I_ne_zero_of_im_gt (by simp; norm_num)

private lemma ae_ne_real (c : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ c :=
  ae_iff.mpr (by simp)

private lemma poissonIntegralUHP_log_norm_sub_div_add_I_of_im_neg {a z : ℂ} (ha : a.im < 0)
    (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦
      poissonKernelUHP z t * Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖) volume ∧
    ∫ t : ℝ, poissonKernelUHP z t * Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖ =
      Real.log ‖(z - a) / (z + Complex.I)‖ := by
  let U : Set ℂ := {w : ℂ | max (a.im / 2) (-1 / 2 : ℝ) < w.im}
  have hsub_cl : {w : ℂ | 0 ≤ w.im} ⊆ U := fun w (hw : 0 ≤ w.im) ↦ by
    change max (a.im / 2) (-1 / 2 : ℝ) < w.im
    exact max_lt (by linarith) (by linarith)
  let q : ℂ → ℂ := fun w ↦ (w - a) / (w + Complex.I)
  have hq_an : AnalyticOnNhd ℂ q U := fun w (hw : max (a.im / 2) (-1 / 2 : ℝ) < w.im) ↦
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
      (add_I_ne_zero_of_im_gt ((le_max_right _ _).trans_lt hw))
  have hq_ne : ∀ w ∈ U, q w ≠ 0 := fun w (hw : max (a.im / 2) (-1 / 2 : ℝ) < w.im) ↦ by
    have hwa : w - a ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.zero_im] at him
      linarith [(le_max_left _ _).trans_lt hw]
    exact div_ne_zero hwa (add_I_ne_zero_of_im_gt ((le_max_right _ _).trans_lt hw))
  let v : ℂ → ℝ := fun w ↦ Real.log ‖q w‖
  have hv_harm : HarmonicOnNhd v {w : ℂ | 0 < w.im} := fun w (hw : 0 < w.im) ↦ by
    have hwU : w ∈ U := hsub_cl hw.le
    exact (hq_an w hwU).harmonicAt_log_norm (hq_ne w hwU)
  have hv_cont : ContinuousOn v {w : ℂ | 0 ≤ w.im} := fun w hw ↦
    ((hq_an w (hsub_cl hw)).continuousAt.norm.log
      (norm_ne_zero_iff.mpr (hq_ne w (hsub_cl hw)))).continuousWithinAt
  let M : ℝ := max (1 + ‖a + Complex.I‖) (1 + ‖a + Complex.I‖ / (-a.im))
  have hM : 1 ≤ M := le_max_of_le_left (by linarith [norm_nonneg (a + Complex.I)])
  let B : ℝ := Real.log M
  have hv_bdd : ∀ w : ℂ, 0 ≤ w.im → |v w| ≤ B := fun w hw ↦ by
    have h1I : 1 ≤ ‖w + Complex.I‖ := add_I_norm_ge_one hw
    have hwa_lb : -a.im ≤ ‖w - a‖ := by
      have h1 : w.im - a.im ≤ |w.im - a.im| := le_abs_self _
      have h2 : |w.im - a.im| ≤ ‖w - a‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - a)
      linarith
    have hq_pos : 0 < ‖q w‖ := norm_pos_iff.mpr (hq_ne w (hsub_cl hw))
    have hq_ub : ‖q w‖ ≤ M := by
      rw [show q w = (w - a) / (w + Complex.I) from rfl, norm_div]
      have hnum : ‖w - a‖ ≤ ‖w + Complex.I‖ + ‖a + Complex.I‖ := by
        have hid : w - a = (w + Complex.I) - (a + Complex.I) := by ring
        rw [hid]; exact norm_sub_le (w + Complex.I) (a + Complex.I)
      have hdiv : ‖w - a‖ / ‖w + Complex.I‖ ≤ 1 + ‖a + Complex.I‖ := by
        calc ‖w - a‖ / ‖w + Complex.I‖
            ≤ (‖w + Complex.I‖ + ‖a + Complex.I‖) / ‖w + Complex.I‖ := by gcongr
          _ = 1 + ‖a + Complex.I‖ / ‖w + Complex.I‖ := by
              rw [add_div, div_self (by linarith)]
          _ ≤ 1 + ‖a + Complex.I‖ / 1 := by gcongr
          _ = 1 + ‖a + Complex.I‖ := by rw [div_one]
      exact hdiv.trans (le_max_left _ _)
    have hq_lb : M⁻¹ ≤ ‖q w‖ := by
      have hinv_ub : ‖(q w)⁻¹‖ ≤ M := by
        rw [norm_inv, show q w = (w - a) / (w + Complex.I) from rfl, norm_div, inv_div]
        have hnum : ‖w + Complex.I‖ ≤ ‖w - a‖ + ‖a + Complex.I‖ := by
          have hid : w + Complex.I = (w - a) + (a + Complex.I) := by ring
          rw [hid]; exact norm_add_le (w - a) (a + Complex.I)
        have hdiv : ‖w + Complex.I‖ / ‖w - a‖ ≤ 1 + ‖a + Complex.I‖ / (-a.im) := by
          calc ‖w + Complex.I‖ / ‖w - a‖
              ≤ (‖w - a‖ + ‖a + Complex.I‖) / ‖w - a‖ := by gcongr
            _ = 1 + ‖a + Complex.I‖ / ‖w - a‖ := by
                rw [add_div, div_self (by linarith)]
            _ ≤ 1 + ‖a + Complex.I‖ / (-a.im) := by gcongr; linarith
        exact hdiv.trans (le_max_right _ _)
      rw [norm_inv] at hinv_ub
      exact (inv_le_comm₀ hq_pos (zero_lt_one.trans_le hM)).mp hinv_ub
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hq_pos hq_ub⟩
    have hlog_inv : -B = Real.log M⁻¹ := (Real.log_inv M).symm
    rw [hlog_inv]
    exact Real.log_le_log (inv_pos.mpr (zero_lt_one.trans_le hM)) hq_lb
  have hint : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * v (t : ℂ)) volume := by
    have hvc : Continuous (fun t : ℝ ↦ v (t : ℂ)) :=
      hv_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp
    exact (integrable_poissonKernelUHP hz).mul_bdd hvc.aestronglyMeasurable
      (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hv_bdd (t : ℂ) (by simp))
  exact ⟨hint, (harmonic_eq_poissonIntegral_of_bounded hv_harm hv_cont hv_bdd hz).symm⟩

/-- Upper half-plane Poisson integral evaluation of `log ‖((t : ℂ) - a) / ((t : ℂ) + i)‖`
for any `a : ℂ` with `a.im ≤ 0` and any `z : ℂ` with `0 < z.im`. -/
theorem poissonIntegralUHP_log_norm_sub_div_add_I {a z : ℂ} (ha : a.im ≤ 0) (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦
      poissonKernelUHP z t * Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖) volume ∧
    ∫ t : ℝ, poissonKernelUHP z t * Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖ =
      Real.log ‖(z - a) / (z + Complex.I)‖ := by
  let K : Set ℝ := Set.Icc (a.re - 1) (a.re + 1)
  let M_out : ℝ := Real.log (1 + ‖a + Complex.I‖)
  let M_ub : ℝ := Real.log (3 + ‖a‖)
  have hM_out_nn : 0 ≤ M_out := Real.log_nonneg (by linarith [norm_nonneg (a + Complex.I)])
  have hM_ub_nn : 0 ≤ M_ub := Real.log_nonneg (by linarith [norm_nonneg a])
  let g_lim : ℝ → ℝ := fun t ↦ Real.log ‖((t : ℂ) - a) / ((t : ℂ) + Complex.I)‖
  have hg_loc : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) - a‖) volume
      (a.re - 1) (a.re + 1) := by
    have hm : MeromorphicOn (fun t : ℝ ↦ (t : ℂ) - a) [[a.re - 1, a.re + 1]] := fun t _ ↦
      ((Complex.ofRealCLM.analyticAt t).sub analyticAt_const).meromorphicAt
    simpa using hm.intervalIntegrable_log_norm
  have hg_loc_I : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) + Complex.I‖) volume
      (a.re - 1) (a.re + 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.log ‖(t : ℂ) + Complex.I‖) :=
      Continuous.log (Complex.continuous_ofReal.add continuous_const).norm
        fun t ↦ norm_ne_zero_iff.mpr (ofReal_add_I_ne_zero t)
    exact hc.intervalIntegrable _ _
  have hdom_K : IntegrableOn (fun t : ℝ ↦ poissonKernelUHP z t * (|g_lim t| + M_ub)) K volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) - a‖) K volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hg_loc
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) + Complex.I‖) K volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hg_loc_I
    have hsub_int : IntegrableOn (fun t : ℝ ↦
        (1 / (Real.pi * z.im)) * (|Real.log ‖(t : ℂ) - a‖| +
          |Real.log ‖(t : ℂ) + Complex.I‖| + M_ub)) K volume := by
      have h3 : IntegrableOn (fun _ : ℝ ↦ M_ub) K volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      exact ((h1.norm.add h2.norm).add h3).const_mul (1 / (Real.pi * z.im))
    have hmeas_g : AEStronglyMeasurable g_lim (volume.restrict K) := by
      refine (h1.aestronglyMeasurable.sub h2.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_ne_real a.re)] with t _ hne
      have hta : (t : ℂ) - a ≠ 0 := fun h ↦ hne <| sub_eq_zero.mp <|
        by simpa using congrArg Complex.re h
      have htI : (t : ℂ) + Complex.I ≠ 0 := ofReal_add_I_ne_zero t
      dsimp only [Pi.sub_apply, g_lim]
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hta) (norm_ne_zero_iff.mpr htI)]
    have hmeas_P : AEStronglyMeasurable (poissonKernelUHP z) (volume.restrict K) :=
      (integrable_poissonKernelUHP hz).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine hsub_int.mono' (hmeas_P.mul (hmeas_g.norm.add aestronglyMeasurable_const)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (ae_ne_real a.re)] with t _ hne
    have hta : (t : ℂ) - a ≠ 0 := fun h ↦ hne <| sub_eq_zero.mp <|
      by simpa using congrArg Complex.re h
    have htI : (t : ℂ) + Complex.I ≠ 0 := ofReal_add_I_ne_zero t
    have hg_eq : g_lim t = Real.log ‖(t : ℂ) - a‖ - Real.log ‖(t : ℂ) + Complex.I‖ := by
      dsimp only [g_lim]
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hta) (norm_ne_zero_iff.mpr htI)]
    have habs_le : |g_lim t| ≤ |Real.log ‖(t : ℂ) - a‖| + |Real.log ‖(t : ℂ) + Complex.I‖| := by
      rw [hg_eq]; exact abs_sub _ _
    have hP_nn := poissonKernelUHP_nonneg hz t
    have hP_le := poissonKernelUHP_le hz t
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn,
      abs_of_nonneg (add_nonneg (abs_nonneg _) hM_ub_nn)]
    gcongr
  have hg_out_bd : ∀ t ∈ Kᶜ, |g_lim t| ≤ M_out := fun t ht ↦ by
    have hgt1 : 1 < |t - a.re| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hta_gt1 : 1 < ‖(t : ℂ) - a‖ :=
      hgt1.trans_le <| by simpa [Complex.sub_re] using Complex.abs_re_le_norm ((t : ℂ) - a)
    have htI_ge1 : 1 ≤ ‖(t : ℂ) + Complex.I‖ := add_I_norm_ge_one (by simp)
    have hub : ‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖ ≤ 1 + ‖a + Complex.I‖ := by
      have h1 : ‖(t : ℂ) - a‖ ≤ ‖(t : ℂ) + Complex.I‖ + ‖a + Complex.I‖ := by
        have hid : (t : ℂ) - a = ((t : ℂ) + Complex.I) - (a + Complex.I) := by ring
        rw [hid]; exact norm_sub_le _ _
      calc ‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖
          ≤ (‖(t : ℂ) + Complex.I‖ + ‖a + Complex.I‖) / ‖(t : ℂ) + Complex.I‖ := by gcongr
        _ = 1 + ‖a + Complex.I‖ / ‖(t : ℂ) + Complex.I‖ := by
            rw [add_div, div_self (by linarith)]
        _ ≤ 1 + ‖a + Complex.I‖ := by gcongr; exact div_le_self (norm_nonneg _) htI_ge1
    have hlb : (1 + ‖a + Complex.I‖)⁻¹ ≤ ‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖ := by
      have h1 : ‖(t : ℂ) + Complex.I‖ ≤ ‖(t : ℂ) - a‖ + ‖a + Complex.I‖ := by
        have hid : (t : ℂ) + Complex.I = ((t : ℂ) - a) + (a + Complex.I) := by ring
        rw [hid]; exact norm_add_le _ _
      have hinv : ‖(t : ℂ) + Complex.I‖ / ‖(t : ℂ) - a‖ ≤ 1 + ‖a + Complex.I‖ := by
        calc ‖(t : ℂ) + Complex.I‖ / ‖(t : ℂ) - a‖
            ≤ (‖(t : ℂ) - a‖ + ‖a + Complex.I‖) / ‖(t : ℂ) - a‖ := by gcongr
          _ = 1 + ‖a + Complex.I‖ / ‖(t : ℂ) - a‖ := by
              rw [add_div, div_self (by linarith)]
          _ ≤ 1 + ‖a + Complex.I‖ := by gcongr; exact div_le_self (norm_nonneg _) hta_gt1.le
      have hdiv_pos : 0 < ‖(t : ℂ) + Complex.I‖ / ‖(t : ℂ) - a‖ :=
        div_pos (by linarith) (by linarith)
      calc (1 + ‖a + Complex.I‖)⁻¹
          ≤ (‖(t : ℂ) + Complex.I‖ / ‖(t : ℂ) - a‖)⁻¹ := inv_anti₀ hdiv_pos hinv
        _ = ‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖ := inv_div _ _
    rw [abs_le]
    dsimp only [g_lim, M_out]
    rw [norm_div]
    refine ⟨?_, Real.log_le_log (div_pos (by linarith) (by linarith)) hub⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) hlb
  have hg_meas_all : AEStronglyMeasurable g_lim volume := by
    have hc1 : Continuous (fun t : ℝ ↦ ‖(t : ℂ) - a‖) :=
      (Complex.continuous_ofReal.sub continuous_const).norm
    have hc2 : Continuous (fun t : ℝ ↦ ‖(t : ℂ) + Complex.I‖) :=
      (Complex.continuous_ofReal.add continuous_const).norm
    have hdiv_c : Continuous (fun t : ℝ ↦ ‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖) :=
      hc1.div hc2 fun t ↦
        (by linarith [add_I_norm_ge_one (w := (t : ℂ)) (by simp)] : ‖(t : ℂ) + Complex.I‖ ≠ 0)
    have hlog_m : Measurable (fun t : ℝ ↦ Real.log (‖(t : ℂ) - a‖ / ‖(t : ℂ) + Complex.I‖)) :=
      Real.measurable_log.comp hdiv_c.measurable
    simpa only [g_lim, norm_div] using hlog_m.aestronglyMeasurable
  have hdom_Kc : IntegrableOn (fun t : ℝ ↦ poissonKernelUHP z t * (|g_lim t| + M_ub))
      Kᶜ volume := by
    have hP_c := ((integrable_poissonKernelUHP hz).const_mul (M_out + M_ub)).integrableOn
      (s := Kᶜ)
    have hmeas_P : AEStronglyMeasurable (poissonKernelUHP z) (volume.restrict Kᶜ) :=
      (integrable_poissonKernelUHP hz).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine hP_c.mono' (hmeas_P.mul
      ((hg_meas_all.mono_measure Measure.restrict_le_self).norm.add
        aestronglyMeasurable_const)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have hP_nn := poissonKernelUHP_nonneg hz t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn,
      abs_of_nonneg (add_nonneg (abs_nonneg _) hM_ub_nn)]
    calc poissonKernelUHP z t * (|g_lim t| + M_ub)
        ≤ poissonKernelUHP z t * (M_out + M_ub) := by gcongr; exact hg_out_bd t ht
      _ = (M_out + M_ub) * poissonKernelUHP z t := mul_comm _ _
  have hdom_int : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * (|g_lim t| + M_ub)) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self K]
    exact hdom_K.union hdom_Kc
  have hlim_int : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * g_lim t) volume := by
    refine hdom_int.mono' ((integrable_poissonKernelUHP hz).aestronglyMeasurable.mul
      hg_meas_all) (.of_forall fun t ↦ ?_)
    have hP_nn := poissonKernelUHP_nonneg hz t
    have hle_abs : |g_lim t| ≤ |g_lim t| + M_ub := le_add_of_nonneg_right hM_ub_nn
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
    exact mul_le_mul_of_nonneg_left hle_abs hP_nn
  refine ⟨hlim_int, ?_⟩
  let a_n : ℕ → ℂ := fun n ↦ a - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  let F : ℕ → ℝ → ℝ := fun n t ↦
    poissonKernelUHP z t * Real.log ‖((t : ℂ) - a_n n) / ((t : ℂ) + Complex.I)‖
  have han_im : ∀ n : ℕ, (a_n n).im < 0 := fun n ↦ by
    dsimp only [a_n]
    simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    (poissonIntegralUHP_log_norm_sub_div_add_I_of_im_neg (han_im n) hz).1.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂volume,
      ‖F n t‖ ≤ poissonKernelUHP z t * (|g_lim t| + M_ub) := fun n ↦ by
    filter_upwards [ae_ne_real a.re] with t hne
    have hta : (t : ℂ) - a ≠ 0 := fun h ↦ hne <| sub_eq_zero.mp <|
      by simpa using congrArg Complex.re h
    have htan : (t : ℂ) - a_n n ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him
      linarith [han_im n]
    have htI : (t : ℂ) + Complex.I ≠ 0 := ofReal_add_I_ne_zero t
    have hnorm_ge : ‖(t : ℂ) - a‖ ≤ ‖(t : ℂ) - a_n n‖ := by
      have hsq : ‖(t : ℂ) - a‖ ^ 2 ≤ ‖(t : ℂ) - a_n n‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        dsimp only [a_n]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, Complex.sub_im, Complex.mul_I_im, zero_sub, sub_zero]
        have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        nlinarith [ha, hinv_nn, sq_nonneg (1 / ((n : ℝ) + 1))]
      exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
    have hlog_lb : g_lim t ≤ Real.log ‖((t : ℂ) - a_n n) / ((t : ℂ) + Complex.I)‖ := by
      dsimp only [g_lim]
      rw [norm_div, norm_div]
      exact Real.log_le_log (div_pos (norm_pos_iff.mpr hta) (norm_pos_iff.mpr htI))
        (div_le_div_of_nonneg_right hnorm_ge (norm_nonneg _))
    have hlog_ub : Real.log ‖((t : ℂ) - a_n n) / ((t : ℂ) + Complex.I)‖ ≤ M_ub := by
      have h1 : ‖a_n n + Complex.I‖ ≤ ‖a‖ + 2 := by
        dsimp only [a_n]
        have hid : a - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I + Complex.I =
            a + Complex.I - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by ring
        rw [hid]
        have h1 : ‖a + Complex.I - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ ≤
            ‖a + Complex.I‖ + ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
        have h2 : ‖a + Complex.I‖ ≤ ‖a‖ + 1 :=
          (norm_add_le a Complex.I).trans (by rw [Complex.norm_I])
        have h3 : ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n by positivity])
        linarith
      have h2 : ‖(t : ℂ) - a_n n‖ ≤ (3 + ‖a‖) * ‖(t : ℂ) + Complex.I‖ := by
        have hid : (t : ℂ) - a_n n = ((t : ℂ) + Complex.I) - (a_n n + Complex.I) := by ring
        calc ‖(t : ℂ) - a_n n‖
            ≤ ‖(t : ℂ) + Complex.I‖ + ‖a_n n + Complex.I‖ := by rw [hid]; exact norm_sub_le _ _
          _ ≤ ‖(t : ℂ) + Complex.I‖ + (‖a‖ + 2) * 1 := by linarith
          _ ≤ ‖(t : ℂ) + Complex.I‖ + (‖a‖ + 2) * ‖(t : ℂ) + Complex.I‖ := by
              gcongr; exact add_I_norm_ge_one (by simp)
          _ = (3 + ‖a‖) * ‖(t : ℂ) + Complex.I‖ := by ring
      rw [norm_div]
      exact Real.log_le_log (div_pos (norm_pos_iff.mpr htan) (norm_pos_iff.mpr htI))
        ((div_le_iff₀ (norm_pos_iff.mpr htI)).mpr h2)
    have hP_nn := poissonKernelUHP_nonneg hz t
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_le_abs (g_lim t), hlog_lb, hM_ub_nn],
       by linarith [abs_nonneg (g_lim t), hlog_ub]⟩) hP_nn
  have ha_tend : Tendsto a_n atTop (𝓝 a) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
    simpa [a_n] using tendsto_const_nhds.sub h1
  have hF_tend : ∀ᵐ t ∂volume, Tendsto (fun n : ℕ ↦ F n t) atTop
      (𝓝 (poissonKernelUHP z t * g_lim t)) := by
    filter_upwards [ae_ne_real a.re] with t hne
    have hta : (t : ℂ) - a ≠ 0 := fun h ↦ hne <| sub_eq_zero.mp <|
      by simpa using congrArg Complex.re h
    have htI : (t : ℂ) + Complex.I ≠ 0 := ofReal_add_I_ne_zero t
    have hq_t : Tendsto (fun n : ℕ ↦ ((t : ℂ) - a_n n) / ((t : ℂ) + Complex.I)) atTop
        (𝓝 (((t : ℂ) - a) / ((t : ℂ) + Complex.I))) :=
      (tendsto_const_nhds.sub ha_tend).div_const _
    have hlog_t := (Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero hta htI))).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hq_t)
    exact hlog_t.const_mul (poissonKernelUHP z t)
  have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ poissonKernelUHP z t * (|g_lim t| + M_ub))
    hF_meas hdom_int hF_bound hF_tend
  have hval_tend : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, F n t) atTop
      (𝓝 (Real.log ‖(z - a) / (z + Complex.I)‖)) := by
    have hcongr : (fun n : ℕ ↦ ∫ t : ℝ, F n t) =
        fun n : ℕ ↦ Real.log ‖(z - a_n n) / (z + Complex.I)‖ := funext fun n ↦
      (poissonIntegralUHP_log_norm_sub_div_add_I_of_im_neg (han_im n) hz).2
    rw [hcongr]
    have hza : z - a ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.zero_im] at him
      linarith
    have hzI : z + Complex.I ≠ 0 := add_I_ne_zero_of_im_gt (by linarith)
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (div_ne_zero hza hzI))).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub ha_tend).div_const _))
  exact tendsto_nhds_unique hint_tend hval_tend

private lemma integral_sin_sq_zero_pi : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ ↦ x / 2 - Real.sin (2 * x) / 4) (Real.sin θ ^ 2) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hc := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      exact (hc.div_const 4).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq θ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.pow 2).continuousOn.intervalIntegrable)]
  simp [Real.sin_two_mul]

/-- Semicircular arc average bound for the upper half-plane Poisson integral: for any `u : ℝ → ℝ`
with `u(t)/(1 + t^2) ∈ L^1(ℝ)` and any `r ≥ 1`,
`uhpArcAvg (fun z ↦ |∫ t, poissonKernelUHP z t * u t|) r ≤ (10 / π) * ∫ t, |u t| / (1 + t^2)`. -/
theorem uhpArcAvg_poissonIntegralUHP_abs_le {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun θ : ℝ ↦
      |∫ t : ℝ, poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * u t| * Real.sin θ)
      volume 0 Real.pi ∧
    ValueDistribution.uhpArcAvg
      (fun z : ℂ ↦ |∫ t : ℝ, poissonKernelUHP z t * u t|) r ≤
        (10 / Real.pi) * ∫ t : ℝ, |u t| / (1 + t ^ 2) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let Φ : ℝ → ℝ := fun θ ↦
    |∫ t : ℝ, poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * u t| * Real.sin θ
  have hharm : HarmonicOnNhd (fun w : ℂ ↦ ∫ t : ℝ, poissonKernelUHP w t * u t)
      {z : ℂ | 0 < z.im} := harmonicOnNhd_poissonIntegralUHP_of_integrable hu
  have hΦ_meas : AEStronglyMeasurable Φ μ := by
    have hcont_p : Continuous (ValueDistribution.uhpPolarPt r) := by
      rw [show ValueDistribution.uhpPolarPt r =
          fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from
        funext (ValueDistribution.uhpPolarPt_def r)]
      exact continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp
    have hcont_v : ContinuousOn (fun w : ℂ ↦ ∫ t : ℝ, poissonKernelUHP w t * u t)
        {z : ℂ | 0 < z.im} := fun w hw ↦ (hharm w hw).1.continuousAt.continuousWithinAt
    have hmaps : MapsTo (ValueDistribution.uhpPolarPt r) (Set.Ioo 0 Real.pi) {z : ℂ | 0 < z.im} :=
      fun θ hθ ↦ by
        change 0 < (ValueDistribution.uhpPolarPt r θ).im
        rw [ValueDistribution.uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have hcont_Φ : ContinuousOn Φ (Set.Ioo 0 Real.pi) :=
      ((hcont_v.comp hcont_p.continuousOn hmaps).abs).mul Real.continuous_sin.continuousOn
    have hm : AEStronglyMeasurable Φ (volume.restrict (Set.Ioo 0 Real.pi)) :=
      hcont_Φ.aestronglyMeasurable measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
  have hu_abs_int : Integrable (fun t : ℝ ↦ |u t| / (1 + t ^ 2)) volume := by
    refine hu.norm.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have hu_abs_meas : AEStronglyMeasurable (fun t : ℝ ↦ |u t|) volume := by
    have h2 : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
    refine (hu_abs_int.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr
      (.of_forall fun t ↦ ?_)
    exact div_mul_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  let u_m : ℝ → ℝ := fun t ↦ max (hu_abs_meas.mk (fun t ↦ |u t|) t) 0
  have hu_ae : (fun t ↦ |u t|) =ᵐ[volume] u_m := by
    filter_upwards [hu_abs_meas.ae_eq_mk] with t ht
    dsimp only [u_m]; rw [← ht, max_eq_left (abs_nonneg _)]
  have hu_m_nn : ∀ t : ℝ, 0 ≤ u_m t := fun t ↦ le_max_right _ _
  have hu_m_meas : Measurable u_m :=
    hu_abs_meas.stronglyMeasurable_mk.measurable.max measurable_const
  let k_kern : ℝ → ℝ → ℝ := fun θ t ↦
    (1 / Real.pi) * (r * Real.sin θ ^ 2 /
      ((r * Real.cos θ - t) ^ 2 + (r * Real.sin θ) ^ 2))
  have hk_eq : ∀ θ t : ℝ,
      poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * Real.sin θ = k_kern θ t :=
    fun θ t ↦ by
      rw [poissonKernelUHP_def, ValueDistribution.uhpPolarPt_def]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero, Complex.mul_im, Complex.exp_ofReal_mul_I_im, add_zero, k_kern]
      ring
  have hk_meas : Measurable (Function.uncurry k_kern) := by
    have hnum : Measurable (fun p : ℝ × ℝ ↦ r * Real.sin p.1 ^ 2) :=
      measurable_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2).measurable
    have hden : Measurable (fun p : ℝ × ℝ ↦
        (r * Real.cos p.1 - p.2) ^ 2 + (r * Real.sin p.1) ^ 2) :=
      ((measurable_const.mul (Real.continuous_cos.comp continuous_fst).measurable |>.sub
        measurable_snd).pow_const 2).add
        ((measurable_const.mul (Real.continuous_sin.comp continuous_fst).measurable).pow_const 2)
    exact measurable_const.mul (hnum.div hden)
  let K : ℝ → ℝ → ENNReal := fun θ t ↦ ENNReal.ofReal (k_kern θ t * u_m t)
  have hK_meas : AEMeasurable (Function.uncurry K) (μ.prod volume) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (hk_meas.mul (hu_m_meas.comp measurable_snd))).aemeasurable
  have hk_inner_bound : ∀ t : ℝ,
      ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (k_kern θ t) ≤
        ENNReal.ofReal (5 * r / (1 + t ^ 2)) := fun t ↦ by
    by_cases ht : |t| < 2 * r
    · have hpt : ∀ θ ∈ Set.Ioc 0 Real.pi,
          ENNReal.ofReal (k_kern θ t) ≤ ENNReal.ofReal (1 / (Real.pi * r)) := fun θ hθ ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [k_kern]
        rcases eq_or_ne θ Real.pi with rfl | hpi
        · rw [Real.sin_pi]
          norm_num
          positivity
        · have hsin_pos : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hpi)
          have hden_ge : (r * Real.sin θ) ^ 2 ≤
              (r * Real.cos θ - t) ^ 2 + (r * Real.sin θ) ^ 2 := by
            linarith [sq_nonneg (r * Real.cos θ - t)]
          have hden_pos : 0 < (r * Real.sin θ) ^ 2 := sq_pos_of_pos (mul_pos hr_pos hsin_pos)
          calc (1 / Real.pi) * (r * Real.sin θ ^ 2 /
                  ((r * Real.cos θ - t) ^ 2 + (r * Real.sin θ) ^ 2))
              ≤ (1 / Real.pi) * (r * Real.sin θ ^ 2 / (r * Real.sin θ) ^ 2) := by
                gcongr
            _ = 1 / (Real.pi * r) := by
                field_simp [Real.pi_pos.ne', hr_pos.ne', hsin_pos.ne']
      calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (k_kern θ t)
          ≤ ∫⁻ _ in Set.Ioc 0 Real.pi, ENNReal.ofReal (1 / (Real.pi * r)) :=
            setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hpt)
        _ = ENNReal.ofReal (1 / (Real.pi * r)) * ENNReal.ofReal Real.pi := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal ((1 / (Real.pi * r)) * Real.pi) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (1 / r) := by field_simp [Real.pi_pos.ne']
        _ ≤ ENNReal.ofReal (5 * r / (1 + t ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1t : 1 + t ^ 2 ≤ 5 * r ^ 2 := by
              have ht2 : t ^ 2 < 4 * r ^ 2 := by
                rw [← sq_abs]
                nlinarith [abs_nonneg t]
              nlinarith [show 1 ≤ r ^ 2 by nlinarith]
            rw [div_le_div_iff₀ hr_pos (by positivity)]
            linarith
    · push Not at ht
      have ht_ge2 : 2 ≤ |t| := by linarith
      have hden_lb : ∀ θ : ℝ, t ^ 2 / 4 ≤ (r * Real.cos θ - t) ^ 2 + (r * Real.sin θ) ^ 2 :=
        fun θ ↦ by
          have h1 : |t| / 2 ≤ |r * Real.cos θ - t| := by
            have htri := abs_add_le (r * Real.cos θ - t) (-r * Real.cos θ)
            have hrc : |-r * Real.cos θ| ≤ r := by
              rw [show (-r * Real.cos θ : ℝ) = -(r * Real.cos θ) by ring, abs_neg, abs_mul,
                abs_of_pos hr_pos]
              exact mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one θ)
            have hid : (r * Real.cos θ - t) + (-r * Real.cos θ) = -t := by ring
            rw [hid, abs_neg] at htri
            linarith
          have hsq : (t / 2) ^ 2 ≤ (r * Real.cos θ - t) ^ 2 := by
            have := sq_le_sq' (by linarith [abs_nonneg (r * Real.cos θ - t)]) h1
            rwa [sq_abs, div_pow, sq_abs, ← div_pow] at this
          linarith [sq_nonneg (r * Real.sin θ)]
      have ht_pos : 0 < t ^ 2 / 4 := by
        have ht2 : 4 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hpt : ∀ θ : ℝ,
          ENNReal.ofReal (k_kern θ t) ≤
            ENNReal.ofReal ((4 * r / (Real.pi * t ^ 2)) * Real.sin θ ^ 2) := fun θ ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [k_kern]
        calc (1 / Real.pi) * (r * Real.sin θ ^ 2 /
                ((r * Real.cos θ - t) ^ 2 + (r * Real.sin θ) ^ 2))
            ≤ (1 / Real.pi) * (r * Real.sin θ ^ 2 / (t ^ 2 / 4)) := by
              gcongr; exact hden_lb θ
          _ = (4 * r / (Real.pi * t ^ 2)) * Real.sin θ ^ 2 := by ring
      have hint_sin2 : IntegrableOn (fun θ : ℝ ↦ (4 * r / (Real.pi * t ^ 2)) * Real.sin θ ^ 2)
          (Set.Ioc 0 Real.pi) volume := by
        rw [← integrableOn_Icc_iff_integrableOn_Ioc]
        exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn.integrableOn_Icc
      have heq_sin2 : ∫⁻ θ in Set.Ioc 0 Real.pi,
            ENNReal.ofReal ((4 * r / (Real.pi * t ^ 2)) * Real.sin θ ^ 2) =
          ENNReal.ofReal (2 * r / t ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sin2 (.of_forall fun θ ↦ by positivity),
          ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
          integral_sin_sq_zero_pi]
        congr 1; field_simp [Real.pi_pos.ne']; norm_num
      calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (k_kern θ t)
          ≤ ∫⁻ θ in Set.Ioc 0 Real.pi,
              ENNReal.ofReal ((4 * r / (Real.pi * t ^ 2)) * Real.sin θ ^ 2) :=
            lintegral_mono fun θ ↦ hpt θ
        _ = ENNReal.ofReal (2 * r / t ^ 2) := heq_sin2
        _ ≤ ENNReal.ofReal (5 * r / (1 + t ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have ht2 : 4 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
            have h1t : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
            rw [div_le_div_iff₀ (by linarith) (by positivity)]
            nlinarith [hr_pos]
  have hΦ_ae_le : ∀ᵐ θ ∂μ, ENNReal.ofReal (Φ θ) ≤ ∫⁻ t : ℝ, K θ t := by
    have hm_pi : μ ({Real.pi} : Set ℝ) = 0 :=
      le_bot_iff.mp
        ((Measure.restrict_le_self _).trans_eq ((Set.countable_singleton _).measure_zero _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      measure_eq_zero_iff_ae_notMem.mp hm_pi] with θ hθ_ioc hθ_ne
    have hθ_oo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 hθ_ne⟩
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ_oo.1.le, hθ_oo.2.le⟩
    have him_pos : 0 < (ValueDistribution.uhpPolarPt r θ).im := by
      rw [ValueDistribution.uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ_oo.1 hθ_oo.2)
    have hint_Pabs : Integrable (fun t : ℝ ↦
        poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * |u t|) volume := by
      have hP_bd : ∃ C_P : ℝ, 0 ≤ C_P ∧
          ∀ t : ℝ, poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t ≤ C_P / (1 + t ^ 2) := by
        let w := ValueDistribution.uhpPolarPt r θ
        let C_P : ℝ := (2 / Real.pi) * max ((1 + 4 * w.re ^ 2) / w.im) w.im
        refine ⟨C_P, by positivity, fun t ↦ ?_⟩
        have hnum : 1 + t ^ 2 ≤ 2 * (w.re - t) ^ 2 + (1 + 4 * w.re ^ 2) := by
          nlinarith [sq_nonneg (t - 2 * w.re), sq_nonneg t, sq_nonneg w.re]
        have h1 : 1 + 4 * w.re ^ 2 ≤ w.im * max ((1 + 4 * w.re ^ 2) / w.im) w.im := by
          calc 1 + 4 * w.re ^ 2 = w.im * ((1 + 4 * w.re ^ 2) / w.im) :=
                (mul_div_cancel₀ _ him_pos.ne').symm
            _ ≤ w.im * max ((1 + 4 * w.re ^ 2) / w.im) w.im :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) him_pos.le
        have h2 : w.im ≤ max ((1 + 4 * w.re ^ 2) / w.im) w.im := le_max_right _ _
        have hratio : w.im * (1 + t ^ 2) ≤
            (2 * max ((1 + 4 * w.re ^ 2) / w.im) w.im) * ((w.re - t) ^ 2 + w.im ^ 2) := by
          nlinarith [sq_nonneg (w.re - t), sq_nonneg w.im]
        have hratio' : (1 / Real.pi) * (w.im * (1 + t ^ 2)) ≤
            (1 / Real.pi) * (2 * max ((1 + 4 * w.re ^ 2) / w.im) w.im *
              ((w.re - t) ^ 2 + w.im ^ 2)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        rw [poissonKernelUHP_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 1 / Real.pi * w.im * (1 + t ^ 2)
            = (1 / Real.pi) * (w.im * (1 + t ^ 2)) := by ring
          _ ≤ (1 / Real.pi) * (2 * max ((1 + 4 * w.re ^ 2) / w.im) w.im *
                ((w.re - t) ^ 2 + w.im ^ 2)) := hratio'
          _ = C_P * ((w.re - t) ^ 2 + w.im ^ 2) := by dsimp only [C_P]; ring
      obtain ⟨C_P, hCP_nn, hCP⟩ := hP_bd
      refine (hu_abs_int.const_mul C_P).mono'
        (((integrable_poissonKernelUHP him_pos).aestronglyMeasurable.mul
          hu_abs_meas)) (.of_forall fun t ↦ ?_)
      have hP_nn := poissonKernelUHP_nonneg him_pos t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn, abs_abs]
      calc poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * |u t|
          ≤ (C_P / (1 + t ^ 2)) * |u t| := by gcongr; exact hCP t
        _ = C_P * (|u t| / (1 + t ^ 2)) := by ring
    have hnorm_le : Φ θ ≤ ∫ t : ℝ, k_kern θ t * |u t| := by
      calc Φ θ
          = ‖∫ t : ℝ, poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * u t‖ *
              Real.sin θ := by dsimp only [Φ]; rw [Real.norm_eq_abs]
        _ ≤ (∫ t : ℝ, ‖poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * u t‖) *
              Real.sin θ :=
            mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hsin_nn
        _ = (∫ t : ℝ, poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * |u t|) *
              Real.sin θ := by
            congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg him_pos t)]
        _ = ∫ t : ℝ, (poissonKernelUHP (ValueDistribution.uhpPolarPt r θ) t * |u t|) *
              Real.sin θ := (integral_mul_const _ _).symm
        _ = ∫ t : ℝ, k_kern θ t * |u t| := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only
            rw [← hk_eq θ t]; ring
    have hcongr_k : Integrable (fun t : ℝ ↦ k_kern θ t * u_m t) volume := by
      refine (hint_Pabs.mul_const (Real.sin θ)).congr ?_
      filter_upwards [hu_ae] with t ht
      rw [← ht, ← hk_eq θ t]; ring
    have hker_nn : ∀ t : ℝ, 0 ≤ k_kern θ t := fun t ↦ by
      rw [← hk_eq θ t]; exact mul_nonneg (poissonKernelUHP_nonneg him_pos t) hsin_nn
    have h_eq_um : ∫ t : ℝ, k_kern θ t * |u t| = ∫ t : ℝ, k_kern θ t * u_m t := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with t ht
      rw [ht]
    rw [h_eq_um] at hnorm_le
    calc ENNReal.ofReal (Φ θ)
        ≤ ENNReal.ofReal (∫ t : ℝ, k_kern θ t * u_m t) := ENNReal.ofReal_le_ofReal hnorm_le
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (k_kern θ t * u_m t) :=
          ofReal_integral_eq_lintegral_ofReal hcongr_k
            (.of_forall fun t ↦ mul_nonneg (hker_nn t) (hu_m_nn t))
  have hlint_Φ : ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (Φ θ) ≤
      ENNReal.ofReal ((5 * r) * ∫ t : ℝ, |u t| / (1 + t ^ 2)) := by
    have hk_nn_all : ∀ θ t : ℝ, 0 ≤ k_kern θ t := fun θ t ↦ by
      dsimp only [k_kern]; positivity
    calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (Φ θ)
        ≤ ∫⁻ θ in Set.Ioc 0 Real.pi, ∫⁻ t : ℝ, K θ t := lintegral_mono_ae hΦ_ae_le
      _ = ∫⁻ t : ℝ, ∫⁻ θ in Set.Ioc 0 Real.pi, K θ t := lintegral_lintegral_swap hK_meas
      _ = ∫⁻ t : ℝ, (∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (k_kern θ t)) *
            ENNReal.ofReal (u_m t) := by
          refine lintegral_congr fun t ↦ ?_
          have heq : (fun θ ↦ K θ t) =
              fun θ ↦ ENNReal.ofReal (k_kern θ t) * ENNReal.ofReal (u_m t) := funext fun θ ↦ by
            dsimp only [K]; exact ENNReal.ofReal_mul (hk_nn_all θ t)
          rw [heq, lintegral_mul_const']
          exact ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (5 * r / (1 + t ^ 2)) * ENNReal.ofReal (u_m t) :=
          lintegral_mono fun t ↦ mul_le_mul_of_nonneg_right (hk_inner_bound t) (by positivity)
      _ = ∫⁻ t : ℝ, ENNReal.ofReal ((5 * r) * (u_m t / (1 + t ^ 2))) := by
          refine lintegral_congr fun t ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (∫ t : ℝ, (5 * r) * (u_m t / (1 + t ^ 2))) := by
          have hint_m : Integrable (fun t : ℝ ↦ (5 * r) * (u_m t / (1 + t ^ 2))) volume := by
            refine (hu_abs_int.const_mul (5 * r)).congr ?_
            filter_upwards [hu_ae] with t ht
            rw [ht]
          exact (ofReal_integral_eq_lintegral_ofReal hint_m
            (.of_forall fun t ↦ by positivity [hu_m_nn t])).symm
      _ = ENNReal.ofReal ((5 * r) * ∫ t : ℝ, |u t| / (1 + t ^ 2)) := by
          congr 1; rw [integral_const_mul]; congr 1
          refine integral_congr_ae ?_
          filter_upwards [hu_ae] with t ht
          rw [ht]
  have hΦ_nn : ∀ᵐ θ ∂μ, 0 ≤ Φ θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg (abs_nonneg _) (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)
  have hΦ_intOn : IntegrableOn Φ (Set.Ioc 0 Real.pi) volume :=
    ⟨hΦ_meas, (hasFiniteIntegral_iff_ofReal hΦ_nn).mpr (hlint_Φ.trans_lt ENNReal.ofReal_lt_top)⟩
  have hΦ_int : IntervalIntegrable Φ volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hΦ_intOn
  have hΦ_le : ∫ θ in (0 : ℝ)..Real.pi, Φ θ ≤ (5 * r) * ∫ t : ℝ, |u t| / (1 + t ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hΦ_intOn hΦ_nn,
      ← intervalIntegral.integral_of_le Real.pi_pos.le] at hlint_Φ
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun t ↦ div_nonneg (abs_nonneg _) (by positivity)))).mp hlint_Φ
  refine ⟨hΦ_int, ?_⟩
  rw [ValueDistribution.uhpArcAvg_def]
  have heq_int : ∫ θ in (0 : ℝ)..Real.pi,
        |∫ t : ℝ, poissonKernelUHP ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) t * u t| *
          Real.sin θ = ∫ θ in (0 : ℝ)..Real.pi, Φ θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [Φ, ValueDistribution.uhpPolarPt_def]
  rw [heq_int]
  calc (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi, Φ θ
      ≤ (2 / (Real.pi * r)) * ((5 * r) * ∫ t : ℝ, |u t| / (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hΦ_le (by positivity)
    _ = (10 / Real.pi) * ∫ t : ℝ, |u t| / (1 + t ^ 2) := by
        field_simp [Real.pi_pos.ne', hr_pos.ne']; ring

end Complex
