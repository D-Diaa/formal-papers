/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicEnergy.Basic
public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import TauCeti.Probability.Distributions.CircularLaw

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Complex Logarithmic Potential and Equilibrium Energies of the Circular Law

Equilibrium calculations for the Bochner complex logarithmic potential
`MeasureTheory.bochnerComplexLogPotential` and logarithmic energies of the standard circular law
$\omega = \mathrm{TauCeti.Probability.circularLaw}$ on the unit disk:

* $m_2(\omega) = 1/2$;
* $\mathfrak{u}_\omega(w) = (1 - \|w\|^2)/2$ for $\|w\| \le 1$, and
  $\mathfrak{u}_\omega(w) = -\log\|w\|$ for $\|w\| \ge 1$;
* $\mathfrak{E}_{\mathbb{R}}(\omega) = 1/4$ and $\mathfrak{F}_{\mathbb{C}}(\omega) = 3/4$.

## Main declarations

* `PaperLib.MeasureTheory.circularLaw_le_smul_volume`,
  `PaperLib.MeasureTheory.secondMoment_circularLaw`,
  `PaperLib.MeasureTheory.integrable_neg_log_norm_sub_circularLaw`,
  `PaperLib.MeasureTheory.bochnerComplexLogPotential_circularLaw`
* `PaperLib.MeasureTheory.logEnergyEReal_circularLaw_ne_top`,
  `PaperLib.MeasureTheory.logEnergyEReal_circularLaw_ne_bot`,
  `PaperLib.MeasureTheory.logEnergyReal_circularLaw`,
  `PaperLib.MeasureTheory.logEnergyEReal_circularLaw`,
  `PaperLib.MeasureTheory.penalizedLogEnergyCReal_circularLaw`,
  `PaperLib.MeasureTheory.penalizedLogEnergyC_circularLaw`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### Circular Law Equilibrium Potential and Energies -/

/-- The standard circular law `TauCeti.Probability.circularLaw` is dominated by
`ENNReal.ofReal Real.pi⁻¹ • volume`. -/
theorem circularLaw_le_smul_volume :
    TauCeti.Probability.circularLaw ≤ ENNReal.ofReal Real.pi⁻¹ • volume := by
  rw [TauCeti.Probability.circularLaw_eq_smul_restrict]
  exact smul_mono_right _ Measure.restrict_le_self

/-- The second moment of `TauCeti.Probability.circularLaw` equals `1 / 2`. -/
theorem secondMoment_circularLaw :
    secondMoment TauCeti.Probability.circularLaw = 1 / 2 := by
  rw [secondMoment_def, TauCeti.Probability.integral_norm_pow_circularLaw 2]
  norm_num

private lemma integrableOn_neg_log_norm_sub_ball (w : ℂ) :
    IntegrableOn (fun z : ℂ ↦ -Real.log ‖w - z‖) (Metric.ball (0 : ℂ) 1) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ -Real.log ‖w - z‖)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).neg
      |>.aestronglyMeasurable
  have hpos_int :
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (Real.posLog (dist w z)⁻¹) ∂volume < ⊤ := by
    calc ∫⁻ z in Metric.ball (0 : ℂ) 1,
          ENNReal.ofReal (Real.posLog (dist w z)⁻¹) ∂volume
        ≤ ∫⁻ z : ℂ, logInvKernel w z ∂volume := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae ?_)
          filter_upwards [Measure.ae_ne volume w] with z hzw
          rw [logInvKernel_of_ne hzw.symm]
      _ = ∫⁻ u : ℂ, logInvKernel (0 : ℂ) u ∂volume := by
          rw [← lintegral_add_left_eq_self (fun z : ℂ ↦ logInvKernel w z) w]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u = 0
          · subst hu; simp
          · have hne : w ≠ w + u := fun h ↦ hu (by simpa using h.symm)
            rw [logInvKernel_of_ne hne, logInvKernel_of_ne (Ne.symm hu), dist_eq_norm,
              dist_eq_norm, sub_add_cancel_left, zero_sub, norm_neg]
      _ = ∫⁻ u in Metric.ball (0 : ℂ) 1, logInvKernel (0 : ℂ) u ∂volume := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
          · simp [Set.indicator_of_mem hu]
          · simp only [Set.indicator_of_notMem hu, Metric.mem_ball, dist_zero_right, not_lt] at hu ⊢
            exact logInvKernel_eq_zero_of_one_le_dist (by simpa [dist_zero_right] using hu)
      _ = ENNReal.ofReal (Real.pi / 2) := lintegral_logInvKernel_complex_ball
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hmeas, ?_⟩
  have hmeas_pos : Measurable (fun z : ℂ ↦ ENNReal.ofReal (Real.posLog (dist w z)⁻¹)) := by
    fun_prop
  have hbound : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖-Real.log ‖w - z‖‖ₑ ∂volume ≤
      (∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.posLog (dist w z)⁻¹) ∂volume) +
      ENNReal.ofReal (Real.posLog (‖w‖ + 1)) * volume (Metric.ball (0 : ℂ) 1) := by
    rw [← setLIntegral_const (Metric.ball (0 : ℂ) 1) (ENNReal.ofReal (Real.posLog (‖w‖ + 1))),
      ← lintegral_add_left hmeas_pos]
    refine setLIntegral_mono_ae (by fun_prop) ?_
    filter_upwards [Measure.ae_ne volume w] with z hzw hz
    have hpos : 0 < dist w z := dist_pos.mpr hzw.symm
    have hsplit : -Real.log ‖w - z‖ =
        Real.posLog (dist w z)⁻¹ - Real.posLog (dist w z) := by
      rw [← Complex.dist_eq, show Real.posLog (dist w z) = Real.posLog (dist w z)⁻¹⁻¹ by
          rw [inv_inv],
        Real.posLog_sub_posLog_inv, Real.log_inv]
    have hneg_le : Real.posLog (dist w z) ≤ Real.posLog (‖w‖ + 1) := by
      refine Real.posLog_le_posLog (by linarith [dist_nonneg (x := w) (y := z)]) ?_
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Complex.dist_eq]
      exact (norm_sub_le w z).trans (by linarith)
    have habs_le : |-Real.log ‖w - z‖| ≤
        Real.posLog (dist w z)⁻¹ + Real.posLog (‖w‖ + 1) := by
      rw [hsplit]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg Real.posLog_nonneg, abs_of_nonneg Real.posLog_nonneg]
        linarith)
    calc ‖-Real.log ‖w - z‖‖ₑ = ENNReal.ofReal |-Real.log ‖w - z‖| := by
          rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (Real.posLog (dist w z)⁻¹ + Real.posLog (‖w‖ + 1)) :=
          ENNReal.ofReal_le_ofReal habs_le
      _ = ENNReal.ofReal (Real.posLog (dist w z)⁻¹) +
            ENNReal.ofReal (Real.posLog (‖w‖ + 1)) :=
          ENNReal.ofReal_add Real.posLog_nonneg Real.posLog_nonneg
  have hvol_lt : volume (Metric.ball (0 : ℂ) 1) < ⊤ := by
    simp [Complex.volume_ball]
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨hpos_int, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hvol_lt⟩)

/-- For every `w : ℂ`, `z ↦ -Real.log ‖w - z‖` is integrable against
`TauCeti.Probability.circularLaw`. -/
theorem integrable_neg_log_norm_sub_circularLaw (w : ℂ) :
    Integrable (fun z : ℂ ↦ -Real.log ‖w - z‖) TauCeti.Probability.circularLaw := by
  rw [TauCeti.Probability.circularLaw_eq_smul_restrict]
  exact (integrableOn_neg_log_norm_sub_ball w).integrable.smul_measure ENNReal.ofReal_ne_top

private lemma circleIntegral_neg_log_norm_sub_point {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (∫ θ in -Real.pi..Real.pi, -Real.log ‖circleMap 0 a θ - w‖) =
      2 * Real.pi * (-Real.log a - Real.posLog (a⁻¹ * ‖w‖)) := by
  have hper : Function.Periodic (fun θ ↦ -Real.log ‖circleMap 0 a θ - w‖) (2 * Real.pi) :=
    fun θ ↦ by simp [periodic_circleMap 0 a θ]
  rw [show (∫ θ in -Real.pi..Real.pi, -Real.log ‖circleMap 0 a θ - w‖) =
      ∫ θ in 0..2 * Real.pi, -Real.log ‖circleMap 0 a θ - w‖ by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0,
    intervalIntegral.integral_neg,
    show (∫ θ in 0..2 * Real.pi, Real.log ‖circleMap 0 a θ - w‖) =
      (2 * Real.pi) * Real.circleAverage (fun z ↦ Real.log ‖z - w‖) 0 a by
    rw [Real.circleAverage_def, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)],
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog ha.ne', zero_sub, norm_neg]
  ring

private lemma hasDerivAt_quarter_sq_sub_half_sq_mul_log (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 - x ^ 2 * Real.log x / 2) (-(r * Real.log r)) r := by
  by_cases hr : r = 0
  · subst hr; rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦
        t⁻¹ • ((0 + t) ^ 2 / 4 - (0 + t) ^ 2 * Real.log (0 + t) / 2 -
          ((0 : ℝ) ^ 2 / 4 - (0 : ℝ) ^ 2 * Real.log 0 / 2))) =
        fun t : ℝ ↦ t / 4 - t * Real.log t / 2 := by
      ext t; by_cases ht : t = 0
      · simp [ht]
      · rw [zero_add, smul_eq_mul]; field_simp [ht]; ring
    rw [hslope]
    have hcont : Continuous fun t : ℝ ↦ t / 4 - t * Real.log t / 2 :=
      (continuous_id.div_const 4).sub (Real.continuous_mul_log.div_const 2)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    convert (hpow.div_const 4).sub ((hpow.mul (Real.hasDerivAt_log hr)).div_const 2) using 1
    field_simp [hr]; ring

/-- Closed-form Bochner complex logarithmic potential of `TauCeti.Probability.circularLaw`:
$$\mathfrak{u}_\omega(w) = \begin{cases}
  \frac{1 - \|w\|^2}{2}, & \|w\| \le 1,\\
  -\log\|w\|, & \|w\| > 1.
\end{cases}$$ -/
theorem bochnerComplexLogPotential_circularLaw (w : ℂ) :
    bochnerComplexLogPotential TauCeti.Probability.circularLaw w =
      if ‖w‖ ≤ 1 then (1 - ‖w‖ ^ 2) / 2 else -Real.log ‖w‖ := by
  let f : ℂ → ℝ := (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ -Real.log ‖w - z‖)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_neg_log_norm_sub_ball w)
  have hpot_eq : bochnerComplexLogPotential TauCeti.Probability.circularLaw w =
      Real.pi⁻¹ * ∫ z : ℂ, f z ∂volume := by
    rw [bochnerComplexLogPotential_def, TauCeti.Probability.circularLaw_eq_smul_restrict,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      integral_indicator measurableSet_ball]
  have hpolar : ∫ z : ℂ, f z ∂volume =
      ∫ r in Set.Ioi (0 : ℝ), r • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) :=
    hf_int.integral_eq_integral_circleMap 0
  have hrad_eq : Set.EqOn
      (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ))
      ((Set.Ioo (0 : ℝ) 1).indicator fun r : ℝ ↦
        2 * Real.pi * (r * (-Real.log r - Real.posLog (r⁻¹ * ‖w‖))))
      (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    by_cases hr1 : r < 1
    · have hmem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr1⟩
      rw [Set.indicator_of_mem hmem]
      have hcongr : ∀ θ : ℝ, f (circleMap 0 r θ) = -Real.log ‖circleMap 0 r θ - w‖ := by
        intro θ
        have hball : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos]
          exact hr1
        dsimp only [f]
        rw [Set.indicator_of_mem hball, norm_sub_rev]
      simp_rw [hcongr]
      rw [circleIntegral_neg_log_norm_sub_point hr_pos w, smul_eq_mul]
      ring
    · push Not at hr1
      have hnotmem : r ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hr1.not_gt h.2
      rw [Set.indicator_of_notMem hnotmem]
      have hzero : ∀ θ : ℝ, f (circleMap 0 r θ) = 0 := by
        intro θ
        have hnotball : circleMap 0 r θ ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos, not_lt]
          exact hr1
        exact Set.indicator_of_notMem hnotball _
      simp_rw [hzero]
      simp
  rw [hpot_eq, hpolar, setIntegral_congr_fun measurableSet_Ioi hrad_eq,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioi_self), integral_const_mul, ← mul_assoc,
    show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp [Real.pi_pos.ne'],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hlog_int : IntervalIntegrable (fun r : ℝ ↦ -(r * Real.log r)) volume 0 1 :=
    Real.continuous_mul_log.neg.intervalIntegrable 0 1
  by_cases hw0 : w = 0
  · subst hw0
    simp only [norm_zero, zero_le_one, ↓reduceIte, mul_zero, Real.posLog_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hfun : (fun r : ℝ ↦ r * -Real.log r) = fun r : ℝ ↦ -(r * Real.log r) := by
      ext r; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_quarter_sq_sub_half_sq_mul_log r) hlog_int]
    norm_num
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let g : ℝ → ℝ := fun r ↦ r * (-Real.log r - Real.posLog (r⁻¹ * ‖w‖))
    let g₁ : ℝ → ℝ := fun r ↦ r * (-Real.log ‖w‖)
    let g₂ : ℝ → ℝ := fun r ↦ -(r * Real.log r)
    have hg₁_int : ∀ a b : ℝ, IntervalIntegrable g₁ volume a b := fun a b ↦
      (continuous_id.mul continuous_const).intervalIntegrable a b
    have hg₂_int : ∀ a b : ℝ, IntervalIntegrable g₂ volume a b := fun a b ↦
      Real.continuous_mul_log.neg.intervalIntegrable a b
    have h_eq₁ : ∀ r : ℝ, 0 ≤ r → r ≤ ‖w‖ → g r = g₁ r := fun r hr0 hrw ↦ by
      dsimp only [g, g₁]
      rcases eq_or_lt_of_le hr0 with rfl | hr_pos
      · simp
      · have hle : 1 ≤ r⁻¹ * ‖w‖ := by
          rw [← div_eq_inv_mul, one_le_div hr_pos]; exact hrw
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hle),
          Real.log_mul (inv_ne_zero hr_pos.ne') hw_pos.ne', Real.log_inv]
        ring
    have h_eq₂ : ∀ r : ℝ, ‖w‖ ≤ r → g r = g₂ r := fun r hwr ↦ by
      dsimp only [g, g₂]
      have hr_pos : 0 < r := hw_pos.trans_le hwr
      have hle : r⁻¹ * ‖w‖ ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hr_pos]; exact hwr
      rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact hle),
        sub_zero, neg_mul_eq_mul_neg]
    have hg₁_eval : ∀ a b : ℝ, ∫ r in a..b, g₁ r = (-Real.log ‖w‖) * (b ^ 2 - a ^ 2) / 2 := by
      intro a b
      dsimp only [g₁]
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    have hg₂_eval : ∀ a b : ℝ, ∫ r in a..b, g₂ r =
        (b ^ 2 / 4 - b ^ 2 * Real.log b / 2) - (a ^ 2 / 4 - a ^ 2 * Real.log a / 2) := by
      intro a b
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_quarter_sq_sub_half_sq_mul_log r) (hg₂_int a b)
    by_cases hw1 : ‖w‖ ≤ 1
    · simp only [hw1, ↓reduceIte]
      have h_int1 : IntervalIntegrable g volume 0 ‖w‖ := by
        refine (hg₁_int 0 ‖w‖).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hw_pos.le] at hr
        exact (h_eq₁ r hr.1.le hr.2).symm
      have h_int2 : IntervalIntegrable g volume ‖w‖ 1 := by
        refine (hg₂_int ‖w‖ 1).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hw1] at hr
        exact (h_eq₂ r hr.1.le).symm
      have h_i1 : ∫ r in (0 : ℝ)..‖w‖, g r = (-Real.log ‖w‖) * ‖w‖ ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := g₁) (a := 0) (b := ‖w‖) (fun r hr ↦ by
          rw [Set.uIcc_of_le hw_pos.le] at hr; exact h_eq₁ r hr.1 hr.2), hg₁_eval]
        ring
      have h_i2 : ∫ r in ‖w‖..(1 : ℝ), g r =
          1 / 4 - (‖w‖ ^ 2 / 4 - ‖w‖ ^ 2 * Real.log ‖w‖ / 2) := by
        rw [intervalIntegral.integral_congr (g := g₂) (a := ‖w‖) (b := 1) (fun r hr ↦ by
          rw [Set.uIcc_of_le hw1] at hr; exact h_eq₂ r hr.1), hg₂_eval]
        norm_num
      change 2 * (∫ r in (0 : ℝ)..1, g r) = (1 - ‖w‖ ^ 2) / 2
      rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, h_i1, h_i2]
      ring
    · push Not at hw1
      simp only [hw1.not_ge, ↓reduceIte]
      change 2 * (∫ r in (0 : ℝ)..1, g r) = -Real.log ‖w‖
      rw [intervalIntegral.integral_congr (g := g₁) (a := 0) (b := 1) (fun r hr ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hr; exact h_eq₁ r hr.1 (hr.2.trans hw1.le)), hg₁_eval]
      ring

private lemma bochnerComplexLogPotential_circularLaw_ae_ball :
    ∀ᵐ w ∂TauCeti.Probability.circularLaw,
      bochnerComplexLogPotential TauCeti.Probability.circularLaw w = (1 - ‖w‖ ^ 2) / 2 := by
  filter_upwards [TauCeti.Probability.ae_mem_ball_circularLaw] with w hw
  have hw1 : ‖w‖ ≤ 1 := (by rwa [Metric.mem_ball, dist_zero_right] at hw : ‖w‖ < 1).le
  rw [bochnerComplexLogPotential_circularLaw, ite_eq_left_iff.mpr fun h ↦ absurd hw1 h]

private lemma integrable_norm_sq_circularLaw :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) TauCeti.Probability.circularLaw := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_mem_ball_circularLaw] with z hz
  have hz1 : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg z]

/-- `logEnergyEReal TauCeti.Probability.circularLaw ≠ ⊤`. -/
theorem logEnergyEReal_circularLaw_ne_top :
    logEnergyEReal TauCeti.Probability.circularLaw ≠ ⊤ :=
  logEnergyEReal_ne_top_of_le_smul_volume_complex (by positivity) circularLaw_le_smul_volume

/-- `logEnergyEReal TauCeti.Probability.circularLaw ≠ ⊥`. -/
theorem logEnergyEReal_circularLaw_ne_bot :
    logEnergyEReal TauCeti.Probability.circularLaw ≠ ⊥ :=
  logEnergyEReal_ne_bot_of_integrable_norm_sq TauCeti.Probability.circularLaw
    integrable_norm_sq_circularLaw

/-- The real logarithmic energy of `TauCeti.Probability.circularLaw` equals `1 / 4`. -/
theorem logEnergyReal_circularLaw :
    logEnergyReal TauCeti.Probability.circularLaw = 1 / 4 := by
  let ω := TauCeti.Probability.circularLaw
  have hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ω := integrable_norm_sq_circularLaw
  have hint_prod : Integrable (fun p : ℂ × ℂ ↦ -Real.log ‖p.1 - p.2‖) (ω.prod ω) :=
    integrable_neg_log_norm_sub_of_le_smul_volume_complex (by positivity)
      circularLaw_le_smul_volume hm2
  rw [logEnergyReal_eq_integral_of_le_smul_volume_complex (by positivity)
    circularLaw_le_smul_volume hm2, integral_prod _ hint_prod]
  simp_rw [← bochnerComplexLogPotential_def]
  rw [integral_congr_ae bochnerComplexLogPotential_circularLaw_ae_ball,
    integral_div, integral_sub (integrable_const (1 : ℝ)) hm2, integral_const,
    probReal_univ, one_smul, ← secondMoment_def, secondMoment_circularLaw]
  norm_num

/-- The extended-real logarithmic energy of `TauCeti.Probability.circularLaw` equals `1 / 4`. -/
theorem logEnergyEReal_circularLaw :
    logEnergyEReal TauCeti.Probability.circularLaw = ((1 / 4 : ℝ) : EReal) := by
  rw [← EReal.coe_toReal logEnergyEReal_circularLaw_ne_top logEnergyEReal_circularLaw_ne_bot,
    ← logEnergyReal_def, logEnergyReal_circularLaw]

/-- The real quadratically penalized logarithmic energy of
`TauCeti.Probability.circularLaw` equals `3 / 4`. -/
theorem penalizedLogEnergyCReal_circularLaw :
    penalizedLogEnergyCReal TauCeti.Probability.circularLaw = 3 / 4 := by
  rw [penalizedLogEnergyCReal_eq_add integrable_norm_sq_circularLaw
      logEnergyEReal_circularLaw_ne_top logEnergyEReal_circularLaw_ne_bot,
    secondMoment_circularLaw, logEnergyReal_circularLaw]
  norm_num

/-- The extended-real quadratically penalized logarithmic energy of
`TauCeti.Probability.circularLaw` equals `3 / 4`. -/
theorem penalizedLogEnergyC_circularLaw :
    penalizedLogEnergyC TauCeti.Probability.circularLaw = ((3 / 4 : ℝ) : EReal) := by
  rw [penalizedLogEnergyC_eq_add_of_integrable integrable_norm_sq_circularLaw,
    secondMoment_circularLaw, logEnergyEReal_circularLaw, ← EReal.coe_add]
  norm_num

end PaperLib.MeasureTheory
