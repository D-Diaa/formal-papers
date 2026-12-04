module

public import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Logarithmic Singularity Formulas in the Upper Half-Plane Carleman Identity

This module computes the Carleman half-annulus boundary error `uhpCarlemanErr` for the logarithmic
potential `z ↦ Real.log ‖z - a‖` and the conjugate-reflected logarithmic kernel
`uhpConjLog p z = Real.log ‖z - p‖ - Real.log ‖z - conj p‖`:

1. **Conjugate-reflected semicircular average (`ValueDistribution.uhpArcAvg_uhpConjLog`)**:
   via the Poisson kernel derivative along the imaginary axis inside `B(0, s)` and Kelvin
   reflection outside `B(0, s)` (with dominated convergence on the critical sphere `s = ‖p‖`),
   `uhpArcAvg (uhpConjLog p) s` equals `-2 * p.im / ‖p‖²` for `0 < s ≤ ‖p‖` and
   `-2 * p.im / s²` for `‖p‖ < s`.
2. **Boundary-error evaluation (`ValueDistribution.uhpCarlemanErr_log_norm_sub`)**:
   for `0 < r₀ ≤ r` and any `a : ℂ` with `a.im < 0 ∨ ‖a‖ ≠ r₀`, `uhpCarlemanErr (log ‖· - a‖)`
   vanishes unless `0 < a.im` and `r₀ < ‖a‖ < r`, in which case it equals
   `2 * (1 / ‖a‖ - ‖a‖ / r²) * (a.im / ‖a‖)` — matching the upper half-plane counting kernel
   in `ValueDistribution.uhpCounting`.

## Main declarations

* `ValueDistribution.uhpConjLog`, `ValueDistribution.uhpConjLog_def`,
  `ValueDistribution.uhpConjLog_ofReal`, `ValueDistribution.uhpRealAvg_uhpConjLog`,
  `ValueDistribution.uhpArcAvg_uhpConjLog`,
  `ValueDistribution.differentiableAt_uhpArcAvg_uhpConjLog`
* `ValueDistribution.uhpCarlemanErr`, `ValueDistribution.uhpCarlemanErr_def`,
  `ValueDistribution.uhpCarlemanErr_eq_zero_of_harmonicOnNhd`,
  `ValueDistribution.hasDerivAt_uhpArcAvg_log_norm_sub`,
  `ValueDistribution.uhpCarlemanErr_log_norm_sub`

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); A. A. Gol'dberg and I. V. Ostrovskii, *Value Distribution of Meromorphic
  Functions*, Chapter I, Section 5 (Carleman's formula for logarithmic singularities on the
  upper half-plane).
-/

public section

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace ValueDistribution

/-! ### Section 1: Conjugate-Reflected Logarithmic Kernel -/

section ConjugateLogKernel

/-- Conjugate-reflected logarithmic kernel
`uhpConjLog p z = Real.log ‖z - p‖ - Real.log ‖z - conj p‖`. -/
noncomputable def uhpConjLog (p z : ℂ) : ℝ :=
  Real.log ‖z - p‖ - Real.log ‖z - starRingEnd ℂ p‖

/-- Definitional formula for `ValueDistribution.uhpConjLog`. -/
theorem uhpConjLog_def (p z : ℂ) :
    uhpConjLog p z = Real.log ‖z - p‖ - Real.log ‖z - starRingEnd ℂ p‖ := by
  rw [uhpConjLog]

/-- Along the real axis, `uhpConjLog p t` vanishes identically. -/
@[simp]
theorem uhpConjLog_ofReal (p : ℂ) (t : ℝ) : uhpConjLog p (t : ℂ) = 0 := by
  rw [uhpConjLog_def]
  have heq : ‖(t : ℂ) - starRingEnd ℂ p‖ = ‖(t : ℂ) - p‖ := by
    calc ‖(t : ℂ) - starRingEnd ℂ p‖
        = ‖starRingEnd ℂ ((t : ℂ) - p)‖ := by simp [map_sub, Complex.conj_ofReal]
      _ = ‖(t : ℂ) - p‖ := Complex.norm_conj _
  rw [heq, sub_self]

/-- The real-axis weighted average `uhpRealAvg (uhpConjLog p) a r` vanishes identically. -/
@[simp]
theorem uhpRealAvg_uhpConjLog (p : ℂ) (a r : ℝ) : uhpRealAvg (uhpConjLog p) a r = 0 := by
  rw [uhpRealAvg_def]
  have hz : ∀ t ∈ [[a, r]],
      (1 / t ^ 2 - 1 / r ^ 2) * (uhpConjLog p (t : ℂ) + uhpConjLog p ((-t : ℝ) : ℂ)) = 0 :=
    fun t _ ↦ by rw [uhpConjLog_ofReal, uhpConjLog_ofReal, add_zero, mul_zero]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, mul_zero]

private lemma intervalIntegrable_log_norm_sub_real (p : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) - p‖) volume a b := by
  have hm : MeromorphicOn (fun t : ℝ ↦ (t : ℂ) - p) [[a, b]] := fun t _ ↦
    ((Complex.ofRealCLM.analyticAt t).sub analyticAt_const).meromorphicAt
  simpa using hm.intervalIntegrable_log_norm

private lemma intervalIntegrable_log_norm_sub_neg_real (p : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖((-t : ℝ) : ℂ) - p‖) volume a b := by
  have hm : MeromorphicOn (fun t : ℝ ↦ ((-t : ℝ) : ℂ) - p) [[a, b]] := fun t _ ↦ by
    have ha : AnalyticAt ℝ (fun x : ℝ ↦ -Complex.ofRealCLM x - p) t :=
      ((Complex.ofRealCLM.analyticAt t).neg).sub analyticAt_const
    have ha' : AnalyticAt ℝ (fun x : ℝ ↦ ((-x : ℝ) : ℂ) - p) t :=
      ha.congr (Eventually.of_forall fun x ↦ by simp)
    exact ha'.meromorphicAt
  simpa using hm.intervalIntegrable_log_norm

private lemma intervalIntegrable_uhpRealAvg_log_norm_sub (p : ℂ) {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 / t ^ 2 - 1 / r ^ 2) * (Real.log ‖(t : ℂ) - p‖ + Real.log ‖((-t : ℝ) : ℂ) - p‖))
      volume r₀ r := by
  have hsum : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖(t : ℂ) - p‖ + Real.log ‖((-t : ℝ) : ℂ) - p‖) volume r₀ r :=
    (intervalIntegrable_log_norm_sub_real p r₀ r).add
      (intervalIntegrable_log_norm_sub_neg_real p r₀ r)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2 - 1 / r ^ 2) [[r₀, r]] := by
    rw [uIcc_of_le hr]
    exact (continuousOn_const.div (continuous_pow 2).continuousOn
      fun t (ht : t ∈ Set.Icc r₀ r) ↦ pow_ne_zero 2 (hr₀.trans_le ht.1).ne').sub continuousOn_const
  exact hsum.continuousOn_mul hcont

private lemma intervalIntegrable_uhpArcAvg_log_norm_sub (p : ℂ) (r : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - p‖ * Real.sin θ) volume 0 Real.pi := by
  have hcirc : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - p‖)
      volume 0 (2 * Real.pi) := by
    have hc := circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (a := p) r
    simpa [CircleIntegrable, circleMap, mul_comm] using hc
  have hpi : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - p‖) volume 0 Real.pi :=
    hcirc.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
  exact hpi.mul_continuousOn Real.continuousOn_sin

private lemma uhpArcAvg_uhpConjLog_eq_full (p : ℂ) (s : ℝ) :
    uhpArcAvg (uhpConjLog p) s =
      (2 / (Real.pi * s)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ := by
  have hsub : ∫ θ in (0 : ℝ)..Real.pi,
        Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖ * Real.sin θ =
      -∫ θ in Real.pi..(2 * Real.pi),
        Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ := by
    have hch : ∫ θ in Real.pi..(2 * Real.pi), Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖circleMap 0 s (2 * Real.pi - θ) - p‖ * Real.sin (2 * Real.pi - θ) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ) (2 * Real.pi)
        (a := (0 : ℝ)) (b := Real.pi)
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      exact hcomp.symm
    rw [hch, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 s (2 * Real.pi - θ) =
        starRingEnd ℂ ((s : ℂ) * Complex.exp (θ * Complex.I)) := by
      simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal]
      congr 1
      rw [← Complex.exp_conj,
        show ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I + starRingEnd ℂ ((θ : ℂ) * Complex.I) by
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hnorm : ‖circleMap 0 s (2 * Real.pi - θ) - p‖ =
        ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖ := by
      rw [hcm]
      calc ‖starRingEnd ℂ ((s : ℂ) * Complex.exp (θ * Complex.I)) - p‖
          = ‖starRingEnd ℂ ((s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p)‖ := by
            simp [map_sub]
        _ = ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖ := Complex.norm_conj _
    rw [hnorm, Real.sin_two_pi_sub]
    ring
  have h1 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖ * Real.sin θ)
      volume 0 Real.pi := intervalIntegrable_uhpArcAvg_log_norm_sub p s
  have h2 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖ * Real.sin θ)
      volume 0 Real.pi := intervalIntegrable_uhpArcAvg_log_norm_sub (starRingEnd ℂ p) s
  have hfull1 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ)
      volume 0 Real.pi := by
    have hc : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖)
        volume 0 Real.pi := by
      have hc0 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖)
          volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const (c := 0) (a := p) s
      exact hc0.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
    exact hc.mul_continuousOn Real.continuousOn_sin
  have hfull2 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ)
      volume Real.pi (2 * Real.pi) := by
    have hc : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖)
        volume Real.pi (2 * Real.pi) := by
      have hc0 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - p‖)
          volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const (c := 0) (a := p) s
      exact hc0.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
    exact hc.mul_continuousOn Real.continuousOn_sin
  rw [uhpArcAvg_def]
  congr 1
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
        uhpConjLog p ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ =
      (∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖ * Real.sin θ := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [uhpConjLog_def, sub_mul]
  rw [hcongr, hsub, sub_neg_eq_add]
  have hcm0 : ∫ θ in (0 : ℝ)..Real.pi,
        Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖ * Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap, mul_comm]
  rw [hcm0, intervalIntegral.integral_add_adjacent_intervals hfull1 hfull2]

private lemma poissonKernel_zero_mul_I_eq {s y θ : ℝ} :
    poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 s θ) =
      (s ^ 2 - y ^ 2) / (s ^ 2 - 2 * s * y * Real.sin θ + y ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero]
  have hn1 : ‖circleMap 0 s θ‖ ^ 2 = s ^ 2 := by
    rw [norm_circleMap_zero, sq_abs]
  have hn2 : ‖(y : ℂ) * Complex.I‖ ^ 2 = y ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  have hn3 : ‖circleMap 0 s θ - (y : ℂ) * Complex.I‖ ^ 2 =
      s ^ 2 - 2 * s * y * Real.sin θ + y ^ 2 := by
    have hre : (circleMap 0 s θ - (y : ℂ) * Complex.I).re = s * Real.cos θ := by
      rw [circleMap, zero_add]
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (circleMap 0 s θ - (y : ℂ) * Complex.I).im = s * Real.sin θ - y := by
      rw [circleMap, zero_add]
      simp [Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [hn1, hn2, hn3]

private lemma uhpArcAvg_uhpConjLog_of_lt {p : ℂ} {s : ℝ} (hs : 0 < s) (hsp : s < ‖p‖) :
    uhpArcAvg (uhpConjLog p) s = -2 * p.im / ‖p‖ ^ 2 := by
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, norm_zero] at hsp; linarith
  let F : ℝ → ℝ := fun y ↦ Real.circleAverage (poissonKernel 0 ((y : ℂ) * Complex.I) •
    fun z : ℂ ↦ Real.log ‖z - p‖) 0 s
  have hF_eq : ∀ y ∈ Set.Ioo (-s / 2) (s / 2), F y = Real.log ‖(y : ℂ) * Complex.I - p‖ := by
    intro y hy
    have hhar : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - p‖) (Metric.closedBall 0 s) := by
      intro z hz
      have hzp : z ≠ p := fun heq ↦ by
        have hzn : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        rw [heq] at hzn; linarith
      exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hzp)
    have hy_ball : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) s := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact hhar.circleAverage_poissonKernel_smul hy_ball
  have hF_deriv1 : HasDerivAt F (-p.im / ‖p‖ ^ 2) 0 := by
    have hlog_d : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log (p.re ^ 2 + (y - p.im) ^ 2))
        (-p.im / ‖p‖ ^ 2) 0 := by
      have hsq_pos : p.re ^ 2 + (0 - p.im) ^ 2 ≠ 0 := by
        have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hp2
        linarith [show (0 - p.im) ^ 2 = p.im ^ 2 by ring]
      have hpoly : HasDerivAt (fun y : ℝ ↦ p.re ^ 2 + (y - p.im) ^ 2) (-2 * p.im) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).sub_const p.im).pow 2
        refine ((hasDerivAt_const (0 : ℝ) (p.re ^ 2)).fun_add h1).congr_deriv ?_
        ring
      refine ((hpoly.log hsq_pos).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hn : p.re ^ 2 + (0 - p.im) ^ 2 = ‖p‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn]; field_simp [(norm_pos_iff.mpr hp_ne).ne']
    have hev : F =ᶠ[𝓝 (0 : ℝ)] fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log (p.re ^ 2 + (y - p.im) ^ 2) := by
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩ :
        Set.Ioo (-s / 2) (s / 2) ∈ 𝓝 (0 : ℝ))] with y hy
      rw [hF_eq y hy]
      have hns : ‖(y : ℂ) * Complex.I - p‖ ^ 2 = p.re ^ 2 + (y - p.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [← Real.sqrt_sq (norm_nonneg ((y : ℂ) * Complex.I - p)),
        Real.log_sqrt (sq_nonneg _), hns]
      ring
    exact hlog_d.congr_of_eventuallyEq hev
  let Ω : Set (ℝ × ℝ) := Set.Ioo (-s / 2) (s / 2) ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  let G : ℝ × ℝ → ℝ := fun q ↦
    ((s ^ 2 - q.1 ^ 2) / (s ^ 2 - 2 * s * q.1 * Real.sin q.2 + q.1 ^ 2)) *
      Real.log ‖circleMap 0 s q.2 - p‖
  have hden_pos : ∀ q ∈ Ω, 0 < s ^ 2 - 2 * s * q.1 * Real.sin q.2 + q.1 ^ 2 := by
    intro q hq
    have hq1 : |q.1| < s / 2 := abs_lt.mpr ⟨by linarith [hq.1.1], hq.1.2⟩
    have h2 : 2 * s * q.1 * Real.sin q.2 ≤ 2 * s * |q.1| := by
      calc 2 * s * q.1 * Real.sin q.2 ≤ |2 * s * q.1 * Real.sin q.2| := le_abs_self _
        _ = (2 * s) * |q.1| * |Real.sin q.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 * s) * |q.1| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 2 * s * |q.1| := mul_one _
    have hsq : |q.1| ^ 2 = q.1 ^ 2 := sq_abs _
    nlinarith [sq_nonneg (s - |q.1|)]
  have hG_cd : ContDiffOn ℝ 1 G Ω := by
    have hnum : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ s ^ 2 - q.1 ^ 2) :=
      contDiff_const.sub (contDiff_fst.pow 2)
    have hden : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ s ^ 2 - 2 * s * q.1 * Real.sin q.2 + q.1 ^ 2) :=
      ((contDiff_const.sub ((contDiff_const.mul contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd))).add (contDiff_fst.pow 2))
    have hlog_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.log ‖circleMap 0 s q.2 - p‖) := by
      have hnormsq_eq : (fun q : ℝ × ℝ ↦ ‖circleMap 0 s q.2 - p‖ ^ 2) =
          fun q : ℝ × ℝ ↦ (s * Real.cos q.2 - p.re) ^ 2 + (s * Real.sin q.2 - p.im) ^ 2 := by
        ext q
        have hre : (circleMap 0 s q.2 - p).re = s * Real.cos q.2 - p.re := by
          rw [circleMap, zero_add]
          simp [Complex.exp_ofReal_mul_I_re]
        have him : (circleMap 0 s q.2 - p).im = s * Real.sin q.2 - p.im := by
          rw [circleMap, zero_add]
          simp [Complex.exp_ofReal_mul_I_im]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
      have hnormsq_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ ‖circleMap 0 s q.2 - p‖ ^ 2) := by
        rw [hnormsq_eq]
        exact ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).sub
          contDiff_const).pow 2 |>.add
          (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).sub
            contDiff_const).pow 2)
      have hhalf : (fun q : ℝ × ℝ ↦ Real.log ‖circleMap 0 s q.2 - p‖) =
          fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.log (‖circleMap 0 s q.2 - p‖ ^ 2) := by
        ext q
        rw [Real.log_pow, Nat.cast_ofNat]; ring
      rw [hhalf]
      refine contDiff_const.mul (hnormsq_cd.log fun q ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
      intro h0
      have hn : ‖circleMap 0 s q.2‖ = ‖p‖ := by rw [sub_eq_zero.mp h0]
      rw [norm_circleMap_zero, abs_of_pos hs] at hn
      linarith
    exact ((hnum.contDiffOn.div hden.contDiffOn fun q hq ↦ (hden_pos q hq).ne').mul
      hlog_cd.contDiffOn).of_le (by norm_num)
  have hsub : {0} ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi) ⊆ Ω := fun q hq ↦
    ⟨by rw [hq.1]; exact ⟨by linarith, by linarith⟩, Set.mem_univ _⟩
  have hderiv_int := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ_open hG_cd hsub).2
  have hF_eq_int : F = fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (y, θ) := by
    ext y
    dsimp only [F, G]
    rw [Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change poissonKernel 0 ((y : ℂ) * Complex.I) (circleMap 0 s θ) *
      Real.log ‖circleMap 0 s θ - p‖ = _
    rw [poissonKernel_zero_mul_I_eq]
  have hF_deriv2 : HasDerivAt F
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.sin θ / s) * Real.log ‖circleMap 0 s θ - p‖) 0 := by
    rw [hF_eq_int]
    refine (hderiv_int.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmem : (0, θ) ∈ Ω := ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
    have hG_diff : DifferentiableAt ℝ G (0, θ) :=
      (hG_cd.differentiableOn one_ne_zero (0, θ) hmem).differentiableAt (hΩ_open.mem_nhds hmem)
    have hcomp : HasDerivAt (fun y : ℝ ↦ G (y, θ)) (fderiv ℝ G (0, θ) (1, 0)) 0 := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun y : ℝ ↦ (y, θ))
          hG_diff.hasFDerivAt ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ))
    have hd_y : HasDerivAt (fun y : ℝ ↦ G (y, θ))
        ((2 * Real.sin θ / s) * Real.log ‖circleMap 0 s θ - p‖) 0 := by
      have hn : HasDerivAt (fun y : ℝ ↦ s ^ 2 - y ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (s ^ 2)).fun_sub ((hasDerivAt_id' (0 : ℝ)).pow 2)
      have hd : HasDerivAt (fun y : ℝ ↦ s ^ 2 - 2 * s * y * Real.sin θ + y ^ 2)
          (-2 * s * Real.sin θ) 0 := by
        have hlin : HasDerivAt (fun y : ℝ ↦ 2 * s * y * Real.sin θ) (2 * s * Real.sin θ) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * s)).mul_const (Real.sin θ)
        simpa using (((hasDerivAt_const (0 : ℝ) (s ^ 2)).fun_sub hlin).fun_add
          ((hasDerivAt_id' (0 : ℝ)).pow 2))
      have hden0 : s ^ 2 - 2 * s * 0 * Real.sin θ + 0 ^ 2 ≠ 0 := by simp [hs.ne']
      have hdiv := (hn.fun_div hd hden0).mul_const (Real.log ‖circleMap 0 s θ - p‖)
      refine hdiv.congr_deriv ?_
      field_simp [hs.ne']
      ring
    exact (hd_y.unique hcomp).symm
  have heq_deriv := hF_deriv1.unique hF_deriv2
  rw [uhpArcAvg_uhpConjLog_eq_full]
  have hmul : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.sin θ / s) * Real.log ‖circleMap 0 s θ - p‖ =
      (1 / (Real.pi * s)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ := by
    have hfun : (fun θ : ℝ ↦ (2 * Real.sin θ / s) * Real.log ‖circleMap 0 s θ - p‖) =
        fun θ : ℝ ↦ (2 / s) * (Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ) := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [hmul] at heq_deriv
  calc (2 / (Real.pi * s)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ
      = 2 * ((1 / (Real.pi * s)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖circleMap 0 s θ - p‖ * Real.sin θ) := by ring
    _ = 2 * (-p.im / ‖p‖ ^ 2) := by rw [← heq_deriv]
    _ = -2 * p.im / ‖p‖ ^ 2 := by ring

private lemma uhpArcAvg_uhpConjLog_of_gt {p : ℂ} (hp : p ≠ 0) {s : ℝ} (hs : ‖p‖ < s) :
    uhpArcAvg (uhpConjLog p) s = -2 * p.im / s ^ 2 := by
  have hs_pos : 0 < s := (norm_nonneg p).trans_lt hs
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let c : ℝ := s ^ 2 / ‖p‖ ^ 2
  have hc_pos : 0 < c := by positivity
  let pStar : ℂ := (c : ℂ) * p
  have hpStar_norm : ‖pStar‖ = s ^ 2 / ‖p‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    field_simp [hp_pos.ne']
  have hs_lt_pStar : s < ‖pStar‖ := by
    rw [hpStar_norm, lt_div_iff₀ hp_pos]
    nlinarith
  have hcongr : uhpArcAvg (uhpConjLog p) s = uhpArcAvg (uhpConjLog pStar) s := by
    rw [uhpArcAvg_uhpConjLog_eq_full, uhpArcAvg_uhpConjLog_eq_full]
    have hlog_eq : ∀ θ : ℝ, Real.log ‖circleMap 0 s θ - p‖ =
        Real.log (‖p‖ / s) + Real.log ‖circleMap 0 s θ - pStar‖ := by
      intro θ
      have hz_sq : ‖circleMap 0 s θ‖ ^ 2 = s ^ 2 := by rw [norm_circleMap_zero, sq_abs]
      have hnorm_sq : ‖circleMap 0 s θ - p‖ ^ 2 =
          (‖p‖ / s) ^ 2 * ‖circleMap 0 s θ - pStar‖ ^ 2 := by
        have hid (w : ℂ) : ‖circleMap 0 s θ - w‖ ^ 2 =
            s ^ 2 + ‖w‖ ^ 2 - 2 * (circleMap 0 s θ * starRingEnd ℂ w).re := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, hz_sq]
        rw [hid p, hid pStar]
        have hpS_re : (circleMap 0 s θ * starRingEnd ℂ pStar).re =
            c * (circleMap 0 s θ * starRingEnd ℂ p).re := by
          simp [pStar, map_mul, Complex.conj_ofReal]; ring
        rw [hpS_re, hpStar_norm]
        dsimp only [c]
        field_simp [hs_pos.ne', hp_pos.ne']
        ring
      have hnorm_eq : ‖circleMap 0 s θ - p‖ = (‖p‖ / s) * ‖circleMap 0 s θ - pStar‖ := by
        have h1 : 0 ≤ ‖circleMap 0 s θ - p‖ := norm_nonneg _
        have h2 : 0 ≤ (‖p‖ / s) * ‖circleMap 0 s θ - pStar‖ := by positivity
        exact (sq_eq_sq₀ h1 h2).mp (by rw [mul_pow]; exact hnorm_sq)
      by_cases h0 : ‖circleMap 0 s θ - pStar‖ = 0
      · have h0' : ‖circleMap 0 s θ - p‖ = 0 := by rw [hnorm_eq, h0, mul_zero]
        exfalso
        have hn : ‖circleMap 0 s θ‖ = ‖p‖ := by rw [sub_eq_zero.mp (norm_eq_zero.mp h0')]
        rw [norm_circleMap_zero, abs_of_pos hs_pos] at hn
        linarith
      · rw [hnorm_eq, Real.log_mul (by positivity) h0]
    have hsin0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (‖p‖ / s) * Real.sin θ = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi, Real.cos_zero,
        sub_self, mul_zero]
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.log (‖p‖ / s) * Real.sin θ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - pStar‖ * Real.sin θ) volume 0 (2 * Real.pi) := by
      have hc0 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 s θ - pStar‖)
          volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const (c := 0) (a := pStar) s
      exact hc0.mul_continuousOn Real.continuousOn_sin
    congr 1
    rw [intervalIntegral.integral_congr (fun θ _ ↦ by rw [hlog_eq θ, add_mul]),
      intervalIntegral.integral_add hi1 hi2, hsin0, zero_add]
  rw [hcongr, uhpArcAvg_uhpConjLog_of_lt hs_pos hs_lt_pStar, hpStar_norm]
  have him : pStar.im = c * p.im := by simp [pStar]
  rw [him]
  dsimp only [c]
  field_simp [hs_pos.ne', hp_pos.ne']

private lemma uhpArcAvg_uhpConjLog_of_eq {p : ℂ} (hp : p ≠ 0) :
    uhpArcAvg (uhpConjLog p) ‖p‖ = -2 * p.im / ‖p‖ ^ 2 := by
  let s : ℝ := ‖p‖
  have hs_pos : 0 < s := norm_pos_iff.mpr hp
  let q : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * p
  have hq_norm : ∀ n : ℕ, s < ‖q n‖ := fun n ↦ by
    have hc : 1 < 1 + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact lt_mul_of_one_lt_left hs_pos hc
  have hq_lim : Tendsto q atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [q] using h1.mul_const p
  have h_val : ∀ n : ℕ, uhpArcAvg (uhpConjLog (q n)) s = -2 * (q n).im / ‖q n‖ ^ 2 := fun n ↦
    uhpArcAvg_uhpConjLog_of_lt hs_pos (hq_norm n)
  have h_rhs : Tendsto (fun n : ℕ ↦ -2 * (q n).im / ‖q n‖ ^ 2) atTop (𝓝 (-2 * p.im / s ^ 2)) := by
    have hq_im : Tendsto (fun n : ℕ ↦ (q n).im) atTop (𝓝 p.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hq_lim
    have hq_n2 : Tendsto (fun n : ℕ ↦ ‖q n‖ ^ 2) atTop (𝓝 (s ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hq_lim
    exact (tendsto_const_nhds.mul hq_im).div hq_n2 (pow_ne_zero 2 hs_pos.ne')
  have h_norm_ge : ∀ (n : ℕ) (z : ℂ), ‖z‖ = s → ‖z - p‖ ≤ ‖z - q n‖ := by
    intro n z hz
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 ≤ ε := by positivity
    have hq_eq : q n = p + (ε : ℂ) * p := by simp [q, ε]; ring
    rw [hq_eq]
    have hre : (z * starRingEnd ℂ p).re ≤ s ^ 2 := by
      calc (z * starRingEnd ℂ p).re ≤ ‖z * starRingEnd ℂ p‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖p‖ := by rw [norm_mul, Complex.norm_conj]
        _ = s ^ 2 := by rw [hz]; ring
    have hsq : ‖z - p‖ ^ 2 ≤ ‖z - (p + (ε : ℂ) * p)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, mul_im]
      have hre' : z.re * p.re + z.im * p.im ≤ s ^ 2 := by
        simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using hre
      have hpsq : p.re ^ 2 + p.im ^ 2 = s ^ 2 := by
        have := Complex.normSq_eq_norm_sq p
        rw [Complex.normSq_apply] at this
        linarith
      nlinarith [sq_nonneg ε]
    have h1 : 0 ≤ ‖z - p‖ := norm_nonneg _
    have h2 : 0 ≤ ‖z - (p + (ε : ℂ) * p)‖ := norm_nonneg _
    nlinarith [sq_le_sq.mp hsq, abs_of_nonneg h1, abs_of_nonneg h2]
  have h_norm_le : ∀ (n : ℕ) (z : ℂ), ‖z‖ = s → ‖z - q n‖ ≤ 3 * s := by
    intro n z hz
    have hc : 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    calc ‖z - q n‖ ≤ ‖z‖ + ‖q n‖ := norm_sub_le z (q n)
      _ = s + (1 + 1 / ((n : ℝ) + 1)) * s := by
          rw [hz, norm_mul, Complex.norm_of_nonneg (by positivity)]
      _ ≤ s + 2 * s := by gcongr
      _ = 3 * s := by ring
  have h_norm_ge_conj : ∀ (n : ℕ) (z : ℂ), ‖z‖ = s →
      ‖z - starRingEnd ℂ p‖ ≤ ‖z - starRingEnd ℂ (q n)‖ := by
    intro n z hz
    have hconj : ‖starRingEnd ℂ z‖ = s := by simpa [Complex.norm_conj] using hz
    have h := h_norm_ge n (starRingEnd ℂ z) hconj
    calc ‖z - starRingEnd ℂ p‖
        = ‖starRingEnd ℂ (starRingEnd ℂ z - p)‖ := by simp [map_sub]
      _ = ‖starRingEnd ℂ z - p‖ := Complex.norm_conj _
      _ ≤ ‖starRingEnd ℂ z - q n‖ := h
      _ = ‖starRingEnd ℂ (starRingEnd ℂ z - q n)‖ := (Complex.norm_conj _).symm
      _ = ‖z - starRingEnd ℂ (q n)‖ := by simp [map_sub]
  have h_norm_le_conj : ∀ (n : ℕ) (z : ℂ), ‖z‖ = s →
      ‖z - starRingEnd ℂ (q n)‖ ≤ 3 * s := by
    intro n z hz
    have hconj : ‖starRingEnd ℂ z‖ = s := by simpa [Complex.norm_conj] using hz
    simpa only [← Complex.norm_conj (starRingEnd ℂ z - q n), map_sub, RingHomCompTriple.comp_apply,
      RingHom.id_apply, starRingEnd_self_apply] using h_norm_le n (starRingEnd ℂ z) hconj
  let bad : Set ℝ := Set.Icc 0 Real.pi ∩
    ((fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' {p, starRingEnd ℂ p})
  have hbad_meas : (volume : Measure ℝ) bad = 0 := by
    have hinj : Set.InjOn (fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I))
        (Set.Icc 0 Real.pi) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne') heq
      exact Real.injOn_cos hθ₁ hθ₂ (by
        simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp)
    have hcount : bad.Countable := Set.MapsTo.countable_of_injOn
      (f := fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I))
      (s := bad) (t := ({p, starRingEnd ℂ p} : Set ℂ))
      (fun _ hθ ↦ hθ.2) (hinj.mono Set.inter_subset_left) (Set.toFinite _).countable
    exact hcount.measure_zero _
  have hae_not_bad : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∉ bad :=
    (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hbad_meas
  have h_abs_log : ∀ {a b c : ℝ}, 0 < a → a ≤ b → b ≤ c →
      |Real.log b| ≤ |Real.log a| + |Real.log c| := fun {a b c} ha hab hbc ↦ by
    have h1 : Real.log a ≤ Real.log b := Real.log_le_log ha hab
    have h2 : Real.log b ≤ Real.log c := Real.log_le_log (ha.trans_le hab) hbc
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log c)],
      by linarith [le_abs_self (Real.log c), abs_nonneg (Real.log a)]⟩
  have h_tend_arc : Tendsto (fun n : ℕ ↦ uhpArcAvg (uhpConjLog (q n)) s) atTop
      (𝓝 (uhpArcAvg (uhpConjLog p) s)) := by
    simp_rw [uhpArcAvg_def]
    refine tendsto_const_nhds.mul ?_
    let bound : ℝ → ℝ := fun θ ↦
      (|Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖| +
        |Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖| +
        2 * |Real.log (3 * s)|) * |Real.sin θ|
    have hbd_int : IntervalIntegrable bound volume 0 Real.pi := by
      have hi1 : IntervalIntegrable
          (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖)
          volume 0 Real.pi := by
        have hc := circleIntegrable_log_norm_sub_const (c := 0) (a := p) s
        have hc' : IntervalIntegrable (fun θ : ℝ ↦
            Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - p‖) volume 0 (2 * Real.pi) := by
          simpa [CircleIntegrable, circleMap, mul_comm] using hc
        exact hc'.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le Real.two_pi_pos.le]
          exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
      have hi2 : IntervalIntegrable
          (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖)
          volume 0 Real.pi := by
        have hc := circleIntegrable_log_norm_sub_const (c := 0) (a := starRingEnd ℂ p) s
        have hc' : IntervalIntegrable (fun θ : ℝ ↦
            Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ p‖)
            volume 0 (2 * Real.pi) := by
          simpa [CircleIntegrable, circleMap, mul_comm] using hc
        exact hc'.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le Real.two_pi_pos.le]
          exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
      exact ((hi1.abs.add hi2.abs).add intervalIntegrable_const).mul_continuousOn
        Real.continuous_sin.abs.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) hbd_int ?_
    · have hi1 := intervalIntegrable_uhpArcAvg_log_norm_sub (q n) s
      have hi2 := intervalIntegrable_uhpArcAvg_log_norm_sub (starRingEnd ℂ (q n)) s
      have hsub_eq : (fun θ : ℝ ↦
          uhpConjLog (q n) ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) = fun θ : ℝ ↦
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - q n‖ * Real.sin θ -
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ (q n)‖ *
            Real.sin θ := funext fun θ ↦ by simp [uhpConjLog_def, sub_mul]
      rw [hsub_eq, Set.uIoc_of_le Real.pi_pos.le]
      exact (hi1.sub hi2).aestronglyMeasurable
    · filter_upwards [hae_not_bad] with θ hθ_not hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
      let z : ℂ := (s : ℂ) * Complex.exp (θ * Complex.I)
      have hz : ‖z‖ = s := by
        rw [norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hzp_ne : z ≠ p := fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
      have hzc_ne : z ≠ starRingEnd ℂ p := fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
      have hb1 : |Real.log ‖z - q n‖| ≤ |Real.log ‖z - p‖| + |Real.log (3 * s)| :=
        h_abs_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzp_ne))
          (h_norm_ge n z hz) (h_norm_le n z hz)
      have hb2 : |Real.log ‖z - starRingEnd ℂ (q n)‖| ≤
          |Real.log ‖z - starRingEnd ℂ p‖| + |Real.log (3 * s)| :=
        h_abs_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzc_ne))
          (h_norm_ge_conj n z hz) (h_norm_le_conj n z hz)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |uhpConjLog (q n) z|
          ≤ |Real.log ‖z - q n‖| + |Real.log ‖z - starRingEnd ℂ (q n)‖| := by
            rw [uhpConjLog_def]; exact abs_sub _ _
        _ ≤ (|Real.log ‖z - p‖| + |Real.log (3 * s)|) +
            (|Real.log ‖z - starRingEnd ℂ p‖| + |Real.log (3 * s)|) := add_le_add hb1 hb2
        _ = |Real.log ‖z - p‖| + |Real.log ‖z - starRingEnd ℂ p‖| + 2 * |Real.log (3 * s)| := by
            ring
    · filter_upwards [hae_not_bad] with θ hθ_not hθ
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
      let z : ℂ := (s : ℂ) * Complex.exp (θ * Complex.I)
      have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
      have hzc_ne : z - starRingEnd ℂ p ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
      have hl1 : Tendsto (fun n : ℕ ↦ Real.log ‖z - q n‖) atTop (𝓝 (Real.log ‖z - p‖)) :=
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hzp_ne)).tendsto.comp
          ((continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hq_lim)
      have hl2 : Tendsto (fun n : ℕ ↦ Real.log ‖z - starRingEnd ℂ (q n)‖) atTop
          (𝓝 (Real.log ‖z - starRingEnd ℂ p‖)) :=
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hzc_ne)).tendsto.comp
          ((continuous_const.sub Complex.continuous_conj).norm.continuousAt.tendsto.comp hq_lim)
      simpa only [uhpConjLog_def] using (hl1.sub hl2).mul_const (Real.sin θ)
  exact tendsto_nhds_unique h_tend_arc (h_rhs.congr fun n ↦ (h_val n).symm)

/-- Explicit formula for the semicircular average `uhpArcAvg (uhpConjLog p) s` for `p ≠ 0` and
`0 < s`. -/
theorem uhpArcAvg_uhpConjLog {p : ℂ} (hp : p ≠ 0) {s : ℝ} (hs : 0 < s) :
    uhpArcAvg (uhpConjLog p) s =
      if s ≤ ‖p‖ then -2 * p.im / ‖p‖ ^ 2 else -2 * p.im / s ^ 2 := by
  rcases lt_trichotomy s ‖p‖ with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, uhpArcAvg_uhpConjLog_of_lt hs hlt]
  · rw [ite_eq_left le_rfl, uhpArcAvg_uhpConjLog_of_eq hp]
  · rw [ite_eq_right (not_le.mpr hgt), uhpArcAvg_uhpConjLog_of_gt hp hgt]

/-- Differentiability of `s ↦ uhpArcAvg (uhpConjLog p) s` at any radius `r₀ > 0` with `‖p‖ ≠ r₀`.
-/
theorem differentiableAt_uhpArcAvg_uhpConjLog {p : ℂ} (hp : p ≠ 0) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hpr₀ : ‖p‖ ≠ r₀) :
    DifferentiableAt ℝ (uhpArcAvg (uhpConjLog p)) r₀ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rcases lt_or_gt_of_ne hpr₀ with hlt | hgt
  · have hev : uhpArcAvg (uhpConjLog p) =ᶠ[𝓝 r₀] fun s : ℝ ↦ -2 * p.im / s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      rw [uhpArcAvg_uhpConjLog hp (hp_pos.trans hs), ite_eq_right (not_le.mpr hs)]
    have hd : DifferentiableAt ℝ (fun s : ℝ ↦ -2 * p.im / s ^ 2) r₀ := by
      have h1 := ((hasDerivAt_pow 2 r₀).fun_inv (pow_ne_zero 2 hr₀.ne')).const_mul (-2 * p.im)
      exact h1.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
    exact hd.congr_of_eventuallyEq hev
  · have hev : uhpArcAvg (uhpConjLog p) =ᶠ[𝓝 r₀] fun _ : ℝ ↦ -2 * p.im / ‖p‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhds hr₀ hgt] with s hs
      rw [uhpArcAvg_uhpConjLog hp hs.1, ite_eq_left hs.2.le]
    exact (differentiableAt_const _).congr_of_eventuallyEq hev

end ConjugateLogKernel

/-! ### Section 2: Carleman Boundary Error for Logarithmic Singularities -/

section CarlemanErrorLog

/-- Carleman half-annulus boundary error combination:
`uhpCarlemanComb u r₀ r - uhpArcAvg u r₀ - ((r₀³ * deriv (uhpArcAvg u) r₀) / 2) * (r₀⁻² - r⁻²)`. -/
noncomputable def uhpCarlemanErr (u : ℂ → ℝ) (r₀ r : ℝ) : ℝ :=
  uhpCarlemanComb u r₀ r - uhpArcAvg u r₀ -
    ((r₀ ^ 3 * deriv (uhpArcAvg u) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2)

/-- Definitional formula for `ValueDistribution.uhpCarlemanErr`. -/
theorem uhpCarlemanErr_def (u : ℂ → ℝ) (r₀ r : ℝ) :
    uhpCarlemanErr u r₀ r =
      uhpCarlemanComb u r₀ r - uhpArcAvg u r₀ -
        ((r₀ ^ 3 * deriv (uhpArcAvg u) r₀) / 2) * (1 / r₀ ^ 2 - 1 / r ^ 2) := by
  rw [uhpCarlemanErr]

private lemma uhpCarlemanErr_uhpConjLog {p : ℂ} (hp : p ≠ 0) {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r) (hpr₀ : ‖p‖ ≠ r₀) :
    uhpCarlemanErr (uhpConjLog p) r₀ r =
      if r₀ < ‖p‖ ∧ ‖p‖ < r then
        2 * ((1 / ‖p‖ - ‖p‖ / r ^ 2) * (p.im / ‖p‖))
      else 0 := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hr_pos : 0 < r := hr₀.trans_le hr₀r
  have hreal_r : uhpRealAvg (uhpConjLog p) r₀ r = 0 := uhpRealAvg_uhpConjLog p r₀ r
  rcases lt_or_gt_of_ne hpr₀ with hlt | hgt
  · have harc_r₀ : uhpArcAvg (uhpConjLog p) r₀ = -2 * p.im / r₀ ^ 2 := by
      rw [uhpArcAvg_uhpConjLog hp hr₀, ite_eq_right (not_le.mpr hlt)]
    have hd_r₀ : deriv (uhpArcAvg (uhpConjLog p)) r₀ = 4 * p.im / r₀ ^ 3 := by
      have hev : uhpArcAvg (uhpConjLog p) =ᶠ[𝓝 r₀] fun s : ℝ ↦ -2 * p.im / s ^ 2 := by
        filter_upwards [Ioi_mem_nhds hlt] with s hs
        rw [uhpArcAvg_uhpConjLog hp (hp_pos.trans hs), ite_eq_right (not_le.mpr hs)]
      have hd_fun : HasDerivAt (fun s : ℝ ↦ -2 * p.im / s ^ 2) (4 * p.im / r₀ ^ 3) r₀ := by
        have hinv := (hasDerivAt_pow 2 r₀).fun_inv (pow_ne_zero 2 hr₀.ne')
        refine ((hinv.const_mul (-2 * p.im)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by ring)).congr_deriv ?_
        field_simp [hr₀.ne']
        ring
      exact (hd_fun.congr_of_eventuallyEq hev).deriv
    have harc_r : uhpArcAvg (uhpConjLog p) r = -2 * p.im / r ^ 2 := by
      rw [uhpArcAvg_uhpConjLog hp hr_pos, ite_eq_right (not_le.mpr (hlt.trans_le hr₀r))]
    rw [ite_eq_right (not_and_of_not_left _ (not_lt.mpr hlt.le)),
      uhpCarlemanErr_def, uhpCarlemanComb_def, hreal_r, zero_add, harc_r, harc_r₀, hd_r₀]
    field_simp [hr₀.ne', hr_pos.ne']
    ring
  · have harc_r₀ : uhpArcAvg (uhpConjLog p) r₀ = -2 * p.im / ‖p‖ ^ 2 := by
      rw [uhpArcAvg_uhpConjLog hp hr₀, ite_eq_left hgt.le]
    have hd_r₀ : deriv (uhpArcAvg (uhpConjLog p)) r₀ = 0 := by
      have hev : uhpArcAvg (uhpConjLog p) =ᶠ[𝓝 r₀] fun _ : ℝ ↦ -2 * p.im / ‖p‖ ^ 2 := by
        filter_upwards [Ioo_mem_nhds hr₀ hgt] with s hs
        rw [uhpArcAvg_uhpConjLog hp hs.1, ite_eq_left hs.2.le]
      rw [hev.deriv_eq, deriv_const]
    rcases le_or_gt r ‖p‖ with hrp | hpr
    · have harc_r : uhpArcAvg (uhpConjLog p) r = -2 * p.im / ‖p‖ ^ 2 := by
        rw [uhpArcAvg_uhpConjLog hp hr_pos, ite_eq_left hrp]
      rw [ite_eq_right (not_and_of_not_right _ (not_lt.mpr hrp)),
        uhpCarlemanErr_def, uhpCarlemanComb_def, hreal_r, zero_add, harc_r, harc_r₀, hd_r₀]
      ring
    · have harc_r : uhpArcAvg (uhpConjLog p) r = -2 * p.im / r ^ 2 := by
        rw [uhpArcAvg_uhpConjLog hp hr_pos, ite_eq_right (not_le.mpr hpr)]
      rw [ite_eq_left ⟨hgt, hpr⟩, uhpCarlemanErr_def, uhpCarlemanComb_def,
        hreal_r, zero_add, harc_r, harc_r₀, hd_r₀]
      field_simp [hp_pos.ne', hr_pos.ne']
      ring

/-- Exact derivative of `s ↦ uhpArcAvg (fun z ↦ Real.log ‖z - a‖) s` at any radius `r₀ > 0`
with `‖a‖ ≠ r₀`. -/
theorem hasDerivAt_uhpArcAvg_log_norm_sub {a : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (har₀ : ‖a‖ ≠ r₀) :
    HasDerivAt (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖))
      ((2 / Real.pi) *
        ((∫ θ in (0 : ℝ)..Real.pi,
          ((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
            ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ) / r₀ -
         (∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ) / r₀ ^ 2)) r₀ := by
  let δ : ℝ := min (r₀ / 2) (|‖a‖ - r₀| / 2)
  have hδ : 0 < δ := lt_min (half_pos hr₀) (half_pos (abs_pos.mpr (sub_ne_zero.mpr har₀)))
  let Ω : Set (ℝ × ℝ) := Set.Ioo (r₀ - δ) (r₀ + δ) ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hs_pos : ∀ s ∈ Set.Ioo (r₀ - δ) (r₀ + δ), 0 < s := fun s hs ↦ by
    linarith [hs.1, min_le_left (r₀ / 2) (|‖a‖ - r₀| / 2)]
  have hnorm_sq_pos : ∀ q ∈ Ω,
      0 < (q.1 * Real.cos q.2 - a.re) ^ 2 + (q.1 * Real.sin q.2 - a.im) ^ 2 := by
    intro q hq
    have hdist_r : δ ≤ |‖a‖ - q.1| := by
      have h1 : |q.1 - r₀| < δ := abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have h2 : δ ≤ |‖a‖ - r₀| / 2 := min_le_right _ _
      have h3 : |‖a‖ - r₀| ≤ |‖a‖ - q.1| + |q.1 - r₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (‖a‖ - q.1) (q.1 - r₀)
      linarith
    have hnorm_ge : δ ≤ ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I) - a‖ := by
      have hs_nn : 0 ≤ q.1 := (hs_pos q.1 hq.1).le
      have hn : ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I)‖ = q.1 := by
        rw [norm_mul, Complex.norm_of_nonneg hs_nn, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc δ ≤ |‖a‖ - q.1| := hdist_r
        _ = |‖a‖ - ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I)‖| := by rw [hn]
        _ ≤ ‖a - (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I) - a‖ := norm_sub_rev _ _
    have hsq_eq : ‖(q.1 : ℂ) * Complex.exp (q.2 * Complex.I) - a‖ ^ 2 =
        (q.1 * Real.cos q.2 - a.re) ^ 2 + (q.1 * Real.sin q.2 - a.im) ^ 2 := by
      have hre :
          ((q.1 : ℂ) * Complex.exp (q.2 * Complex.I) - a).re = q.1 * Real.cos q.2 - a.re := by
        simp [Complex.exp_ofReal_mul_I_re]
      have him :
          ((q.1 : ℂ) * Complex.exp (q.2 * Complex.I) - a).im = q.1 * Real.sin q.2 - a.im := by
        simp [Complex.exp_ofReal_mul_I_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
    rw [← hsq_eq]
    exact pow_pos (hδ.trans_le hnorm_ge) 2
  let G : ℝ × ℝ → ℝ := fun q ↦
    (1 / 2 : ℝ) * Real.log ((q.1 * Real.cos q.2 - a.re) ^ 2 + (q.1 * Real.sin q.2 - a.im) ^ 2) *
      Real.sin q.2
  have hG_cd : ContDiffOn ℝ 1 G Ω := by
    have hsq1 : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ (q.1 * Real.cos q.2 - a.re) ^ 2 + (q.1 * Real.sin q.2 - a.im) ^ 2) Ω :=
      (((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).sub contDiff_const).pow 2 |>.add
        (((contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).sub
          contDiff_const).pow 2)).contDiffOn
    have hlog : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.log
        ((q.1 * Real.cos q.2 - a.re) ^ 2 + (q.1 * Real.sin q.2 - a.im) ^ 2)) Ω :=
      hsq1.log fun q hq ↦ (hnorm_sq_pos q hq).ne'
    exact ((contDiffOn_const.mul hlog).mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn).of_le le_top
  have hsub : {r₀} ×ˢ Set.uIcc (0 : ℝ) Real.pi ⊆ Ω := fun q hq ↦
    ⟨by rw [hq.1]; exact ⟨by linarith, by linarith⟩, Set.mem_univ _⟩
  have hderiv_int := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ_open hG_cd hsub).2
  let U : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..Real.pi, G (s, θ)
  have hU_deriv : HasDerivAt U (∫ θ in (0 : ℝ)..Real.pi,
      ((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
        ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ) r₀ := by
    refine hderiv_int.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    have hmem : (r₀, θ) ∈ Ω := ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
    have hG_diff : DifferentiableAt ℝ G (r₀, θ) :=
      (hG_cd.differentiableOn one_ne_zero (r₀, θ) hmem).differentiableAt (hΩ_open.mem_nhds hmem)
    have hcomp : HasDerivAt (fun s : ℝ ↦ G (s, θ)) (fderiv ℝ G (r₀, θ) (1, 0)) r₀ := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt r₀ (f := fun s : ℝ ↦ (s, θ))
          hG_diff.hasFDerivAt ((hasDerivAt_id' r₀).prodMk (hasDerivAt_const r₀ θ))
    have hden_pos := hnorm_sq_pos (r₀, θ) hmem
    have hden_eq : (r₀ * Real.cos θ - a.re) ^ 2 + (r₀ * Real.sin θ - a.im) ^ 2 =
        ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2 := by
      have hre : ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - a).re = r₀ * Real.cos θ - a.re := by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - a).im = r₀ * Real.sin θ - a.im := by
        simp [Complex.exp_ofReal_mul_I_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
    have hd_y : HasDerivAt (fun s : ℝ ↦ G (s, θ))
        (((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
          ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ) r₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos θ - a.re) (Real.cos θ) r₀ := by
        simpa using ((hasDerivAt_id' r₀).mul_const (Real.cos θ)).sub_const a.re
      have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.sin θ - a.im) (Real.sin θ) r₀ := by
        simpa using ((hasDerivAt_id' r₀).mul_const (Real.sin θ)).sub_const a.im
      have hsq := (h1.pow 2).fun_add (h2.pow 2)
      have hlog := (hsq.log hden_pos.ne').const_mul (1 / 2 : ℝ)
      refine (hlog.mul_const (Real.sin θ)).congr_deriv ?_
      dsimp
      simp only [pow_one]
      rw [← hden_eq]
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      field_simp [hden_pos.ne']
      have htri : r₀ * Real.sin θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = r₀ * Real.sin θ := by
        rw [hsc, mul_one]
      nlinarith [htri]
    exact (hd_y.unique hcomp).symm
  have hU_eq : ∀ s ∈ Set.Ioo (r₀ - δ) (r₀ + δ),
      uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s = (2 / Real.pi) * (U s / s) := by
    intro s _
    rw [uhpArcAvg_def]
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ = U s := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hre : ((s : ℂ) * Complex.exp (θ * Complex.I) - a).re = s * Real.cos θ - a.re := by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : ((s : ℂ) * Complex.exp (θ * Complex.I) - a).im = s * Real.sin θ - a.im := by
        simp [Complex.exp_ofReal_mul_I_im]
      have hsq : ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2 =
          (s * Real.cos θ - a.re) ^ 2 + (s * Real.sin θ - a.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
      dsimp only [G]
      rw [← hsq, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [hcongr]
    ring
  have hU_r₀ : U r₀ = ∫ θ in (0 : ℝ)..Real.pi,
      Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ := by
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).symm
    have hre : ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - a).re = r₀ * Real.cos θ - a.re := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - a).im = r₀ * Real.sin θ - a.im := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hsq : ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2 =
        (r₀ * Real.cos θ - a.re) ^ 2 + (r₀ * Real.sin θ - a.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
    dsimp only [G]
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    ring
  have hdiv : HasDerivAt (fun s : ℝ ↦ (2 / Real.pi) * (U s / s))
      ((2 / Real.pi) *
        ((∫ θ in (0 : ℝ)..Real.pi,
          ((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
            ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ) / r₀ -
         (∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ) / r₀ ^ 2)) r₀ := by
    refine ((hU_deriv.fun_div (hasDerivAt_id' r₀) hr₀.ne').const_mul
      (2 / Real.pi)).congr_deriv ?_
    have hmul : ∀ x : ℝ, x * r₀ / r₀ ^ 2 = x / r₀ := fun x ↦ by field_simp [hr₀.ne']
    rw [hU_r₀, mul_one, sub_div, hmul]
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo (a := r₀ - δ) (b := r₀ + δ)).mem_nhds ⟨by linarith, by linarith⟩]
    with s hs
  exact hU_eq s hs

/-- Any function `u` harmonic on an open neighborhood of the closed half-annulus
`{uhpPolarPt s θ | s ∈ [r₀, r], θ ∈ [0, π]}` has `uhpCarlemanErr u r₀ r = 0`. -/
theorem uhpCarlemanErr_eq_zero_of_harmonicOnNhd {u : ℂ → ℝ} {W : Set ℂ}
    (hWo : IsOpen W) (hu : HarmonicOnNhd u W) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hW : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W) :
    uhpCarlemanErr u r₀ r = 0 :=
  uhpCarlemanComb_sub_eq_zero_of_harmonicOnNhd hWo hu hr₀ hr hW

private lemma uhpCarlemanErr_log_norm_sub_of_im_neg {a : ℂ} (ha : a.im < 0)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) :
    uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r = 0 := by
  let W : Set ℂ := {z : ℂ | a.im < z.im}
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_im
  have hu : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - a‖) W := fun z hz ↦
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.mpr fun h ↦ by
        dsimp only [id_eq] at h
        rw [h] at hz
        exact absurd hz (by simp [W]))
  have hW : ∀ s ∈ Set.Icc r₀ r, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, uhpPolarPt s θ ∈ W :=
    fun s hs θ hθ ↦ ha.trans_le (uhpPolarPt_im_nonneg (hr₀.le.trans hs.1) hθ)
  exact uhpCarlemanErr_eq_zero_of_harmonicOnNhd hWo hu hr₀ hr hW

/-- Exact Carleman boundary error `uhpCarlemanErr (fun z ↦ Real.log ‖z - a‖) r₀ r` for a
logarithmic pole/zero `a : ℂ` not on `{z | 0 ≤ z.im ∧ ‖z‖ = r₀}`: only singularities in the
open half-annulus `0 < a.im ∧ r₀ < ‖a‖ < r` contribute `2 * (1 / ‖a‖ - ‖a‖ / r²) * (a.im / ‖a‖)`.
-/
theorem uhpCarlemanErr_log_norm_sub {a : ℂ} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (ha : a.im < 0 ∨ ‖a‖ ≠ r₀) :
    uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r =
      if 0 < a.im ∧ r₀ < ‖a‖ ∧ ‖a‖ < r then
        2 * ((1 / ‖a‖ - ‖a‖ / r ^ 2) * (a.im / ‖a‖))
      else 0 := by
  rcases lt_trichotomy a.im 0 with him_neg | him_zero | him_pos
  · rw [ite_eq_right (not_and_of_not_left _ (not_lt.mpr him_neg.le))]
    exact uhpCarlemanErr_log_norm_sub_of_im_neg him_neg hr₀ hr
  · rw [ite_eq_right (not_and_of_not_left _ (not_lt.mpr him_zero.le))]
    have har₀ : ‖a‖ ≠ r₀ := ha.resolve_left (not_lt.mpr him_zero.ge)
    let q : ℕ → ℂ := fun n ↦ a - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hq_im : ∀ n : ℕ, (q n).im < 0 := fun n ↦ by
      simp only [q, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
        him_zero, zero_sub, Left.neg_neg_iff]
      positivity
    have hq_err : ∀ n : ℕ, uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - q n‖) r₀ r = 0 := fun n ↦
      uhpCarlemanErr_log_norm_sub_of_im_neg (hq_im n) hr₀ hr
    have hq_norm_ge : ∀ (n : ℕ) (z : ℂ), 0 ≤ z.im → ‖z - a‖ ≤ ‖z - q n‖ := by
      intro n z hz
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 ≤ ε := by positivity
      have hsq : ‖z - a‖ ^ 2 ≤ ‖z - q n‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        have hre : (z - q n).re = z.re - a.re := by simp [q]
        have him : (z - q n).im = z.im + ε := by
          simp only [q, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
            add_zero, him_zero, ε]
          ring
        have him0 : (z - a).im = z.im := by simp [him_zero]
        rw [hre, him, him0, sub_re]
        nlinarith [sq_nonneg ε]
      have h1 : 0 ≤ ‖z - a‖ := norm_nonneg _
      have h2 : 0 ≤ ‖z - q n‖ := norm_nonneg _
      nlinarith [sq_le_sq.mp hsq, abs_of_nonneg h1, abs_of_nonneg h2]
    have hq_norm_le : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ r → ‖z - q n‖ ≤ r + ‖a‖ + 1 := by
      intro n z hz
      have hε : ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      calc ‖z - q n‖ ≤ ‖z - a‖ + ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I‖ := by
            rw [show z - q n = (z - a) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I by
              simp [q]; ring]
            exact norm_add_le _ _
        _ ≤ (‖z‖ + ‖a‖) + 1 := add_le_add (norm_sub_le _ _) hε
        _ ≤ r + ‖a‖ + 1 := by linarith
    have hq_lim : Tendsto q atTop (𝓝 a) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.mul_const Complex.I
      simpa [q] using tendsto_const_nhds.sub h1
    have h_abs_log : ∀ {x y z : ℝ}, 0 < x → x ≤ y → y ≤ z →
        |Real.log y| ≤ |Real.log x| + |Real.log z| := fun {x y z} hx hxy hyz ↦ by
      have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
      have h2 : Real.log y ≤ Real.log z := Real.log_le_log (hx.trans_le hxy) hyz
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log x), abs_nonneg (Real.log z)],
        by linarith [le_abs_self (Real.log z), abs_nonneg (Real.log x)]⟩
    have h_tend_real : Tendsto (fun n : ℕ ↦ uhpRealAvg (fun z : ℂ ↦ Real.log ‖z - q n‖) r₀ r)
        atTop (𝓝 (uhpRealAvg (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r)) := by
      simp_rw [uhpRealAvg_def]
      refine tendsto_const_nhds.mul ?_
      let bound : ℝ → ℝ := fun t ↦
        (1 / r₀ ^ 2) * (|Real.log ‖(t : ℂ) - a‖| + |Real.log ‖((-t : ℝ) : ℂ) - a‖| +
          2 * |Real.log (r + ‖a‖ + 1)|)
      have hbd_int : IntervalIntegrable bound volume r₀ r :=
        (((intervalIntegrable_log_norm_sub_real a r₀ r).abs.add
          (intervalIntegrable_log_norm_sub_neg_real a r₀ r).abs).add
            intervalIntegrable_const).const_mul _
      let badR : Set ℝ := {a.re, -a.re}
      have hbadR_meas : (volume : Measure ℝ) badR = 0 :=
        (Set.toFinite badR).countable.measure_zero _
      have haeR : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ badR :=
        (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hbadR_meas
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun n ↦ by
          rw [Set.uIoc_of_le hr]
          exact (intervalIntegrable_uhpRealAvg_log_norm_sub (q n) hr₀ hr).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ ?_) hbd_int ?_
      · filter_upwards [haeR] with t ht_not ht
        rw [uIoc_of_le hr] at ht
        have ht_nn : r₀ ≤ t := ht.1.le
        have ht_le : t ≤ r := ht.2
        have hker_nn : 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (sq_pos_of_pos (hr₀.trans_le ht_nn))
            (sq_le_sq' (by linarith) ht_le)
        have hker_le : 1 / t ^ 2 - 1 / r ^ 2 ≤ 1 / r₀ ^ 2 := by
          have h1 : 1 / t ^ 2 ≤ 1 / r₀ ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hr₀) (sq_le_sq' (by linarith) ht_nn)
          have h2 : 0 ≤ 1 / r ^ 2 := by positivity
          linarith
        have hta_ne : (t : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht_not (by
          simp only [badR, Set.mem_insert_iff, Set.mem_singleton_iff]
          left; have := congrArg Complex.re h; simpa using this)
        have hmta_ne : ((-t : ℝ) : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht_not (by
          simp only [badR, Set.mem_insert_iff, Set.mem_singleton_iff]
          right; have := congrArg Complex.re h; simp only [ofReal_re] at this; linarith)
        have htn : ‖(t : ℂ)‖ ≤ r := by
          simpa [Real.norm_of_nonneg (hr₀.le.trans ht_nn)] using ht_le
        have hmtn : ‖((-t : ℝ) : ℂ)‖ ≤ r := by
          simpa [Real.norm_of_nonneg (hr₀.le.trans ht_nn)] using ht_le
        have hb1 := h_abs_log (norm_pos_iff.mpr hta_ne) (hq_norm_ge n (t : ℂ) (by simp))
          (hq_norm_le n (t : ℂ) htn)
        have hb2 := h_abs_log (norm_pos_iff.mpr hmta_ne) (hq_norm_ge n ((-t : ℝ) : ℂ) (by simp))
          (hq_norm_le n ((-t : ℝ) : ℂ) hmtn)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
        calc (1 / t ^ 2 - 1 / r ^ 2) *
              |Real.log ‖(t : ℂ) - q n‖ + Real.log ‖((-t : ℝ) : ℂ) - q n‖|
            ≤ (1 / r₀ ^ 2) *
                (|Real.log ‖(t : ℂ) - q n‖| + |Real.log ‖((-t : ℝ) : ℂ) - q n‖|) := by
              refine mul_le_mul hker_le (abs_add_le _ _) (abs_nonneg _) (by positivity)
          _ ≤ bound t := by
              refine mul_le_mul_of_nonneg_left (by linarith [hb1, hb2]) (by positivity)
      · filter_upwards [haeR] with t ht_not _
        have hta_ne : (t : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht_not (by
          simp only [badR, Set.mem_insert_iff, Set.mem_singleton_iff]
          left; have := congrArg Complex.re h; simpa using this)
        have hmta_ne : ((-t : ℝ) : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht_not (by
          simp only [badR, Set.mem_insert_iff, Set.mem_singleton_iff]
          right; have := congrArg Complex.re h; simp only [ofReal_re] at this; linarith)
        have hl1 : Tendsto (fun n : ℕ ↦ Real.log ‖(t : ℂ) - q n‖) atTop
            (𝓝 (Real.log ‖(t : ℂ) - a‖)) :=
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hta_ne)).tendsto.comp
            ((continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hq_lim)
        have hl2 : Tendsto (fun n : ℕ ↦ Real.log ‖((-t : ℝ) : ℂ) - q n‖) atTop
            (𝓝 (Real.log ‖((-t : ℝ) : ℂ) - a‖)) :=
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hmta_ne)).tendsto.comp
            ((continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hq_lim)
        exact tendsto_const_nhds.mul (hl1.add hl2)
    have h_tend_arc_of : ∀ s : ℝ, 0 < s → s ≤ r →
        Tendsto (fun n : ℕ ↦ uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - q n‖) s) atTop
          (𝓝 (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s)) := by
      intro s hs_pos hsr
      simp_rw [uhpArcAvg_def]
      refine tendsto_const_nhds.mul ?_
      let bound : ℝ → ℝ := fun θ ↦
        (|Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖| +
          |Real.log (r + ‖a‖ + 1)|) * |Real.sin θ|
      have hbd_int : IntervalIntegrable bound volume 0 Real.pi := by
        have hi1 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖)
            volume 0 Real.pi := by
          have hc := circleIntegrable_log_norm_sub_const (c := 0) (a := a) s
          have hc' : IntervalIntegrable (fun θ : ℝ ↦
              Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖) volume 0 (2 * Real.pi) := by
            simpa [CircleIntegrable, circleMap, mul_comm] using hc
          exact hc'.mono_set (uIcc_subset_uIcc_left (by
            rw [uIcc_of_le Real.two_pi_pos.le]
            exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩))
        exact (hi1.abs.add intervalIntegrable_const).mul_continuousOn
          Real.continuous_sin.abs.continuousOn
      let badA : Set ℝ := Set.Icc 0 Real.pi ∩
        ((fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' {a})
      have hbadA_meas : (volume : Measure ℝ) badA = 0 := by
        have hinj : Set.InjOn (fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I))
            (Set.Icc 0 Real.pi) := by
          intro θ₁ hθ₁ θ₂ hθ₂ heq
          have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) :=
            mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne') heq
          exact Real.injOn_cos hθ₁ hθ₂ (by
            simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp)
        exact (Set.MapsTo.countable_of_injOn
          (f := fun θ : ℝ ↦ (s : ℂ) * Complex.exp (θ * Complex.I))
          (s := badA) (t := ({a} : Set ℂ))
          (fun _ hθ ↦ hθ.2) (hinj.mono Set.inter_subset_left)
          (Set.countable_singleton a)).measure_zero _
      have haeA : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∉ badA :=
        (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hbadA_meas
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun n ↦ by
          rw [Set.uIoc_of_le Real.pi_pos.le]
          exact (intervalIntegrable_uhpArcAvg_log_norm_sub (q n) s).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ ?_) hbd_int ?_
      · filter_upwards [haeA] with θ hθ_not hθ
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
        let z : ℂ := (s : ℂ) * Complex.exp (θ * Complex.I)
        have hzim : 0 ≤ z.im := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          exact mul_nonneg hs_pos.le (Real.sin_nonneg_of_mem_Icc hθ_icc)
        have hzn : ‖z‖ ≤ r := by
          rw [norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hsr
        have hza_ne : z ≠ a := fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (h_abs_log (norm_pos_iff.mpr (sub_ne_zero.mpr hza_ne))
            (hq_norm_ge n z hzim) (hq_norm_le n z hzn)) (abs_nonneg _)
      · filter_upwards [haeA] with θ hθ_not hθ
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        have hθ_icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2⟩
        let z : ℂ := (s : ℂ) * Complex.exp (θ * Complex.I)
        have hza_ne : z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hθ_not ⟨hθ_icc, by simp [z, h]⟩
        have hl : Tendsto (fun n : ℕ ↦ Real.log ‖z - q n‖) atTop (𝓝 (Real.log ‖z - a‖)) :=
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hza_ne)).tendsto.comp
            ((continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hq_lim)
        exact hl.mul_const (Real.sin θ)
    have h_tend_deriv : Tendsto
        (fun n : ℕ ↦ deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - q n‖)) r₀) atTop
        (𝓝 (deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀)) := by
      let d0 : ℝ := |‖a‖ - r₀|
      have hd0 : 0 < d0 := abs_pos.mpr (sub_ne_zero.mpr har₀)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / d0)
      have hqn_dist : ∀ n ≥ N, ‖q n - a‖ < d0 / 2 := fun n hn ↦ by
        have hle : ‖q n - a‖ = 1 / ((n : ℝ) + 1) := by
          rw [show q n - a = -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) by simp [q],
            norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hn_lt : 2 / d0 < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [hle, one_div, inv_lt_comm₀ (by positivity) (half_pos hd0)]
        calc (d0 / 2)⁻¹ = 2 / d0 := by ring
          _ < (n : ℝ) + 1 := hn_lt
      have hqn_ne : ∀ n ≥ N, ‖q n‖ ≠ r₀ := fun n hn heq ↦ by
        have htri : d0 ≤ ‖q n - a‖ := by
          calc d0 = |‖a‖ - ‖q n‖| := by rw [heq]
            _ ≤ ‖a - q n‖ := abs_norm_sub_norm_le a (q n)
            _ = ‖q n - a‖ := norm_sub_rev a (q n)
        linarith [hqn_dist n hn]
      have hqn_arc_ge : ∀ n ≥ N, ∀ θ : ℝ,
          d0 / 2 ≤ ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ := fun n hn θ ↦ by
        have hn1 : ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ = r₀ := by
          rw [norm_mul, Complex.norm_of_nonneg hr₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hza : d0 ≤ ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ := by
          calc d0 = |‖a‖ - ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I)‖| := by rw [hn1]
            _ ≤ ‖a - (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ := norm_sub_rev _ _
        have htri := norm_sub_le ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n) (a - q n)
        rw [show ((r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n) - (a - q n) =
            (r₀ : ℂ) * Complex.exp (θ * Complex.I) - a by ring, norm_sub_rev a (q n)] at htri
        linarith [hqn_dist n hn]
      have hd_a := (hasDerivAt_uhpArcAvg_log_norm_sub hr₀ har₀).deriv
      have hd_q : ∀ n ≥ N, deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - q n‖)) r₀ =
          (2 / Real.pi) *
            ((∫ θ in (0 : ℝ)..Real.pi,
              ((r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ) /
                ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) * Real.sin θ) / r₀ -
             (∫ θ in (0 : ℝ)..Real.pi,
              Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ * Real.sin θ) / r₀ ^ 2) :=
        fun n hn ↦ (hasDerivAt_uhpArcAvg_log_norm_sub hr₀ (hqn_ne n hn)).deriv
      let C1 : ℝ := (r₀ + ‖a‖ + 1) / (d0 / 2) ^ 2
      have h_int1 : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          ((r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ) /
            ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) * Real.sin θ) atTop
          (𝓝 (∫ θ in (0 : ℝ)..Real.pi,
            ((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
              ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C1)
          (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) intervalIntegrable_const ?_
        · refine Continuous.aestronglyMeasurable ?_
          have hden : Continuous (fun θ : ℝ ↦
              ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) :=
            ((continuous_const.mul (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).norm.pow 2
          have hnum : Continuous (fun θ : ℝ ↦ r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ) :=
            (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sub
              (continuous_const.mul Real.continuous_sin)
          exact (hnum.div hden fun θ ↦ pow_ne_zero 2
            (by linarith [hd0, hqn_arc_ge n hn θ])).mul Real.continuous_sin
        · filter_upwards with θ _
          have hden : (d0 / 2) ^ 2 ≤ ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2 := by
            have h := hqn_arc_ge n hn θ
            nlinarith
          have hre_bd : |(q n).re| ≤ ‖a‖ := by
            simpa [q] using Complex.abs_re_le_norm a
          have him_bd : |(q n).im| ≤ 1 := by
            simp only [q, him_zero, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
              mul_zero, add_zero, zero_sub, abs_neg]
            rw [abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀ (by linarith) (by positivity)
          have hcos := Real.abs_cos_le_one θ
          have hsin := Real.abs_sin_le_one θ
          have hnum_bd : |r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ| ≤ r₀ + ‖a‖ + 1 := by
            calc |r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ|
                ≤ |r₀ - (q n).re * Real.cos θ| + |(q n).im * Real.sin θ| := abs_sub _ _
              _ ≤ (|r₀| + |(q n).re * Real.cos θ|) + |(q n).im| * |Real.sin θ| := by
                  rw [abs_mul]; exact add_le_add (abs_sub _ _) le_rfl
              _ = r₀ + |(q n).re| * |Real.cos θ| + |(q n).im| * |Real.sin θ| := by
                  rw [abs_of_pos hr₀, abs_mul]
              _ ≤ r₀ + ‖a‖ * 1 + 1 * 1 := by gcongr
              _ = r₀ + ‖a‖ + 1 := by ring
          rw [Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_nonneg (sq_nonneg ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖)]
          calc (|r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ| /
                ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) * |Real.sin θ|
              ≤ ((r₀ + ‖a‖ + 1) / (d0 / 2) ^ 2) * 1 := by
                refine mul_le_mul (div_le_div₀ (by positivity) hnum_bd
                  (sq_pos_of_pos (half_pos hd0)) hden) (Real.abs_sin_le_one _)
                  (abs_nonneg _) (by positivity)
            _ = C1 := mul_one _
        · filter_upwards with θ _
          have hn1 : ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ = r₀ := by
            rw [norm_mul, Complex.norm_of_nonneg hr₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hza_ne : ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ≠ 0 := by
            have hza : d0 ≤ ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ := by
              calc d0 = |‖a‖ - ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I)‖| := by rw [hn1]
                _ ≤ ‖a - (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ := abs_norm_sub_norm_le _ _
                _ = ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ := norm_sub_rev _ _
            linarith
          have hre_t : Tendsto (fun n : ℕ ↦ (q n).re) atTop (𝓝 a.re) :=
            Complex.continuous_re.continuousAt.tendsto.comp hq_lim
          have him_t : Tendsto (fun n : ℕ ↦ (q n).im) atTop (𝓝 a.im) :=
            Complex.continuous_im.continuousAt.tendsto.comp hq_lim
          have hden_t : Tendsto
              (fun n : ℕ ↦ ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) atTop
              (𝓝 (‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2)) :=
            ((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto.comp hq_lim
          have hnum_t : Tendsto
              (fun n : ℕ ↦ r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ) atTop
              (𝓝 (r₀ - a.re * Real.cos θ - a.im * Real.sin θ)) :=
            (tendsto_const_nhds.sub (hre_t.mul_const _)).sub (him_t.mul_const _)
          exact (hnum_t.div hden_t (pow_ne_zero 2 hza_ne)).mul_const (Real.sin θ)
      have h_int2 : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ * Real.sin θ) atTop
          (𝓝 (∫ θ in (0 : ℝ)..Real.pi,
            Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ)) := by
        have h_arc := h_tend_arc_of r₀ hr₀ hr
        simp_rw [uhpArcAvg_def] at h_arc
        have hmul := h_arc.const_mul (Real.pi * r₀ / 2)
        have hid : ∀ x : ℝ, (Real.pi * r₀ / 2) * ((2 / (Real.pi * r₀)) * x) = x := fun x ↦ by
          field_simp [Real.pi_ne_zero, hr₀.ne']
        simp_rw [hid] at hmul
        exact hmul
      rw [hd_a]
      have h_rhs_t : Tendsto (fun n : ℕ ↦ (2 / Real.pi) *
          ((∫ θ in (0 : ℝ)..Real.pi,
            ((r₀ - (q n).re * Real.cos θ - (q n).im * Real.sin θ) /
              ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ ^ 2) * Real.sin θ) / r₀ -
           (∫ θ in (0 : ℝ)..Real.pi,
            Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - q n‖ * Real.sin θ) / r₀ ^ 2)) atTop
          (𝓝 ((2 / Real.pi) *
            ((∫ θ in (0 : ℝ)..Real.pi,
              ((r₀ - a.re * Real.cos θ - a.im * Real.sin θ) /
                ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ ^ 2) * Real.sin θ) / r₀ -
             (∫ θ in (0 : ℝ)..Real.pi,
              Real.log ‖(r₀ : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ) / r₀ ^ 2))) :=
        tendsto_const_nhds.mul ((h_int1.div_const r₀).sub (h_int2.div_const (r₀ ^ 2)))
      exact h_rhs_t.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hd_q n hn).symm⟩)
    have h_err_tend : Tendsto (fun n : ℕ ↦ uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - q n‖) r₀ r)
        atTop (𝓝 (uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r)) := by
      simp_rw [uhpCarlemanErr_def, uhpCarlemanComb_def]
      exact ((h_tend_real.add (h_tend_arc_of r (hr₀.trans_le hr) le_rfl)).sub
        (h_tend_arc_of r₀ hr₀ hr)).sub
        (((tendsto_const_nhds.mul h_tend_deriv).div_const 2).mul_const _)
    exact tendsto_nhds_unique h_err_tend (tendsto_const_nhds.congr fun n ↦ (hq_err n).symm)
  · have ha_ne : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at him_pos; exact lt_irrefl _ him_pos
    have har₀ : ‖a‖ ≠ r₀ := ha.resolve_left (not_lt.mpr him_pos.le)
    have hconjr₀ : ‖starRingEnd ℂ a‖ ≠ r₀ := by simpa [Complex.norm_conj] using har₀
    have hconj_im : (starRingEnd ℂ a).im < 0 := by simp [him_pos]
    have hfun : (fun z : ℂ ↦ Real.log ‖z - a‖) =
        fun z : ℂ ↦ uhpConjLog a z + Real.log ‖z - starRingEnd ℂ a‖ := by
      ext z; simp [uhpConjLog_def]
    have hsplit : uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r =
        uhpCarlemanErr (uhpConjLog a) r₀ r +
          uhpCarlemanErr (fun z : ℂ ↦ Real.log ‖z - starRingEnd ℂ a‖) r₀ r := by
      have hreal : uhpRealAvg (fun z : ℂ ↦ Real.log ‖z - a‖) r₀ r =
          uhpRealAvg (uhpConjLog a) r₀ r +
            uhpRealAvg (fun z : ℂ ↦ Real.log ‖z - starRingEnd ℂ a‖) r₀ r := by
        rw [hfun]
        refine uhpRealAvg_add ?_ (intervalIntegrable_uhpRealAvg_log_norm_sub _ hr₀ hr)
        have hsub : (fun t : ℝ ↦ (1 / t ^ 2 - 1 / r ^ 2) *
            (uhpConjLog a (t : ℂ) + uhpConjLog a ((-t : ℝ) : ℂ))) = fun t : ℝ ↦
            ((1 / t ^ 2 - 1 / r ^ 2) *
              (Real.log ‖(t : ℂ) - a‖ + Real.log ‖((-t : ℝ) : ℂ) - a‖)) -
            ((1 / t ^ 2 - 1 / r ^ 2) *
              (Real.log ‖(t : ℂ) - starRingEnd ℂ a‖ +
                Real.log ‖((-t : ℝ) : ℂ) - starRingEnd ℂ a‖)) := by
          ext t; simp only [uhpConjLog_def]; ring
        rw [hsub]
        exact (intervalIntegrable_uhpRealAvg_log_norm_sub a hr₀ hr).sub
          (intervalIntegrable_uhpRealAvg_log_norm_sub (starRingEnd ℂ a) hr₀ hr)
      have harc : ∀ s : ℝ, uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) s =
          uhpArcAvg (uhpConjLog a) s +
            uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - starRingEnd ℂ a‖) s := fun s ↦ by
        rw [hfun]
        refine uhpArcAvg_add ?_ (intervalIntegrable_uhpArcAvg_log_norm_sub _ s)
        have hsub : (fun θ : ℝ ↦
            uhpConjLog a ((s : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ) = fun θ : ℝ ↦
            Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - a‖ * Real.sin θ -
            Real.log ‖(s : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ a‖ *
              Real.sin θ := by
          ext θ; simp only [uhpConjLog_def]; ring
        rw [hsub]
        exact (intervalIntegrable_uhpArcAvg_log_norm_sub a s).sub
          (intervalIntegrable_uhpArcAvg_log_norm_sub (starRingEnd ℂ a) s)
      have harc_fun : uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖) =
          uhpArcAvg (uhpConjLog a) + uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - starRingEnd ℂ a‖) := by
        ext s; exact harc s
      have hd1 := differentiableAt_uhpArcAvg_uhpConjLog ha_ne hr₀ har₀
      have hd2 := (hasDerivAt_uhpArcAvg_log_norm_sub hr₀ hconjr₀).differentiableAt
      have hd_eq : deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - a‖)) r₀ =
          deriv (uhpArcAvg (uhpConjLog a)) r₀ +
            deriv (uhpArcAvg (fun z : ℂ ↦ Real.log ‖z - starRingEnd ℂ a‖)) r₀ := by
        rw [harc_fun, deriv_add hd1 hd2]
      simp only [uhpCarlemanErr_def, uhpCarlemanComb_def, hreal, harc r, harc r₀, hd_eq]
      ring
    rw [hsplit, uhpCarlemanErr_uhpConjLog ha_ne hr₀ hr har₀,
      uhpCarlemanErr_log_norm_sub_of_im_neg hconj_im hr₀ hr, add_zero]
    by_cases hcond : r₀ < ‖a‖ ∧ ‖a‖ < r
    · rw [ite_eq_left hcond, ite_eq_left ⟨him_pos, hcond⟩]
    · rw [ite_eq_right hcond, ite_eq_right fun h' ↦ hcond ⟨h'.2.1, h'.2.2⟩]

end CarlemanErrorLog

end ValueDistribution
