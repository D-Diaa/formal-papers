/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.BMTFourierLaplace
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Braun–Meise–Taylor Quasianalyticity Theorem and Isolated Sign Changes

Establishes the Braun–Meise–Taylor (BMT) Denjoy–Carleman quasianalyticity theorem on intervals and
the isolated sign-change zero theorem for non-zero periodic quasianalytic BMT functions:

1. Cayley pullback and Jensen's formula reduction in the lower half-plane.
2. `Ultradifferentiable.eq_zero_on_Icc_of_bmt_iteratedDerivWithin_eq_zero`,
   `Ultradifferentiable.eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero`,
   `Ultradifferentiable.eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero'`: quasianalyticity on
   `[a, b]` in one-sided and two-sided forms.
3. `Ultradifferentiable.exists_finite_vanishing_order_of_bmt_quasianalytic`,
   `Ultradifferentiable.exists_signChange_zero_of_bmt_quasianalytic`,
   `Ultradifferentiable.exists_signChange_zero_of_quasianalytic_periodic`: isolated zeros and
   isolated sign-change zeros for periodic BMT functions.
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Ultradifferentiable

@[expose] public section

section CayleyJensenBMT

private noncomputable def cayleyLower (y₀ : ℝ) (w : ℂ) : ℂ :=
  -(y₀ : ℂ) * Complex.I * (1 + w) * (1 - w)⁻¹

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro heq; have hw1 : w = 1 := (sub_eq_zero.mp heq).symm
  rw [hw1, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw

private lemma cayleyLower_ne_zero {y₀ : ℝ} (hy₀ : 0 < y₀) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    cayleyLower y₀ w ≠ 0 := by
  have h1pw : 1 + w ≠ 0 := fun heq ↦ by
    have : w = -1 := eq_neg_of_add_eq_zero_right heq
    rw [this, mem_ball_zero_iff, norm_neg, norm_one] at hw; exact lt_irrefl _ hw
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr hy₀.ne')) Complex.I_ne_zero) h1pw)
    (inv_ne_zero (one_sub_ne_zero_of_mem_ball hw))

private lemma cayleyLower_im_neg {y₀ : ℝ} (hy₀ : 0 < y₀) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (cayleyLower y₀ w).im < 0 := by
  have hw_sq : w.re ^ 2 + w.im ^ 2 < 1 := by
    have : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    simpa [Complex.normSq_apply, sq] using this
  have him : (cayleyLower y₀ w).im =
      -y₀ * (1 - (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (1 - w) := by
    rw [cayleyLower, Complex.inv_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [him]
  exact div_neg_of_neg_of_pos (by nlinarith)
    (Complex.normSq_pos.mpr (one_sub_ne_zero_of_mem_ball hw))

private lemma analyticOnNhd_cayleyLower (y₀ : ℝ) : AnalyticOnNhd ℂ (cayleyLower y₀) (ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_ball
  exact (((differentiableAt_const _).mul (differentiableAt_id.const_add 1)).mul
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id |>.inv
      (one_sub_ne_zero_of_mem_ball hw))).differentiableWithinAt

private lemma norm_cayleyLower_ge {y₀ r θ : ℝ} (hy₀ : 0 < y₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hθ1 : 1 - r ≤ θ) (hθ2 : θ ≤ π / 2) :
    y₀ / (2 * θ) ≤ ‖cayleyLower y₀ (circleMap 0 r θ)‖ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (sub_pos.mpr hr1) hθ1
  let w : ℂ := circleMap 0 r θ
  have hw_re : w.re = r * Real.cos θ := by
    simp [w, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = r * Real.sin θ := by
    simp [w, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hnum : 1 ≤ ‖1 + w‖ :=
    (le_add_of_nonneg_right (mul_nonneg hr0.le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩))).trans
      (by simpa [hw_re] using Complex.re_le_norm (1 + w))
  have h1mcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2); have hsq := Real.cos_sq' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_le_abs.trans_eq (abs_of_pos (half_pos hθ_pos))) 2
    linarith
  have hden_sq : ‖1 - w‖ ^ 2 ≤ (2 * θ) ^ 2 := by
    have hns : ‖1 - w‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hw_re, hw_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h1mr_sq : (1 - r) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) hθ1 2
    have h2r : 2 * r * (1 - Real.cos θ) ≤ θ ^ 2 := by
      calc 2 * r * (1 - Real.cos θ) ≤ 2 * 1 * (θ ^ 2 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr1.le two_pos.le) h1mcos
              (sub_nonneg.mpr (Real.cos_le_one θ)) (by positivity)
        _ = θ ^ 2 := by ring
    nlinarith [hns]
  have hden_pos : 0 < ‖1 - w‖ :=
    norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (by simp [w, circleMap, abs_of_pos hr0, hr1]))
  have hden_le : ‖1 - w‖ ≤ 2 * θ := by nlinarith [sq_nonneg (2 * θ - ‖1 - w‖)]
  rw [show ‖cayleyLower y₀ w‖ = y₀ * ‖1 + w‖ / ‖1 - w‖ by
    simp [cayleyLower, abs_of_pos hy₀, div_eq_mul_inv, mul_assoc]]
  calc y₀ / (2 * θ) ≤ y₀ / ‖1 - w‖ := by gcongr
    _ = y₀ * 1 / ‖1 - w‖ := by rw [mul_one]
    _ ≤ y₀ * ‖1 + w‖ / ‖1 - w‖ := by gcongr

private lemma exists_neg_imag_ne_zero_of_entire {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {z₀ : ℂ} (hz₀ : H z₀ ≠ 0) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ H (-(y₀ : ℂ) * Complex.I) ≠ 0 := by
  by_contra! hall
  have han : AnalyticOnNhd ℂ H Set.univ := hH.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (-Complex.I), H z = 0 := by
    rw [Filter.frequently_iff]; intro V hV
    obtain ⟨W, hW_open, hmemW, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hmemW)
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let z : ℂ := -((1 + δ : ℝ) : ℂ) * Complex.I
    have hz_ne : z ≠ -Complex.I := fun heq ↦ by
      have him := congr_arg Complex.im heq; simp [z] at him; linarith
    have hz_dist : dist z (-Complex.I) < ε := by
      rw [dist_eq_norm, show z - (-Complex.I) = -(δ : ℂ) * Complex.I by dsimp [z]; push_cast; ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, Complex.norm_I,
        mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨z, hWV ⟨hball hz_dist, hz_ne⟩, hall (1 + δ) (by positivity)⟩
  exact hz₀ (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (-Complex.I)) hfreq (Set.mem_univ z₀))

private lemma entire_eq_zero_of_lowerHalfPlane_bmt_bound {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hbd : ∀ z : ℂ, z.im ≤ 0 → ‖H z‖ ≤ A * Real.exp (-η * ω ‖z‖))
    {z₀ : ℂ} (hz₀ : H z₀ ≠ 0) : False := by
  obtain ⟨y₀, hy₀, hHy₀⟩ := exists_neg_imag_ne_zero_of_entire hH hz₀
  let G : ℂ → ℂ := fun w ↦ (A : ℂ)⁻¹ * H (cayleyLower y₀ w)
  have hG_an : AnalyticOnNhd ℂ G (ball 0 1) :=
    analyticOnNhd_const.mul ((hH.differentiableOn.analyticOnNhd isOpen_univ).comp
      (analyticOnNhd_cayleyLower y₀) (mapsTo_univ _ _))
  have hG0_ne : G 0 ≠ 0 := mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'))
    (by simpa [cayleyLower] using hHy₀)
  have hG_bound :
      ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ Real.exp (-η * ω ‖cayleyLower y₀ w‖) := fun w hw ↦ by
    rw [show ‖G w‖ = A⁻¹ * ‖H (cayleyLower y₀ w)‖ by simp [G, abs_of_pos hA]]
    calc A⁻¹ * ‖H (cayleyLower y₀ w)‖
        ≤ A⁻¹ * (A * Real.exp (-η * ω ‖cayleyLower y₀ w‖)) :=
          mul_le_mul_of_nonneg_left (hbd _ (cayleyLower_im_neg hy₀ hw).le) (inv_pos.mpr hA).le
      _ = Real.exp (-η * ω ‖cayleyLower y₀ w‖) := inv_mul_cancel_left₀ hA.ne' _
  let R₀ : ℝ := max 1 (max (2 * y₀ / π) (2 * y₀))
  have hR_int_bound : ∀ R ≥ R₀,
      ∫ u in (y₀ / π)..R, ω u / u ^ 2 ≤ (2 * π * (-Real.log ‖G 0‖)) / (η * (y₀ / 2)) := by
    intro R hR
    have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hR
    let δ : ℝ := y₀ / (2 * R)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le14 : δ ≤ 1 / 4 := by
      have : 2 * y₀ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
      dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
    have hδ_lt1 : δ < 1 := hδ_le14.trans_lt (by norm_num)
    have hδ_le_pi2 : δ ≤ π / 2 := (hδ_le14.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
      (by linarith [Real.two_le_pi])
    have hpi2_le : π / 2 ≤ 2 * π := by linarith [Real.pi_pos]
    let r : ℝ := 1 - δ
    have hr0 : 0 < r := sub_pos.mpr hδ_lt1
    have hr1 : r < 1 := sub_lt_self 1 hδ_pos
    have hG_cb : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by
      rw [abs_of_pos hr0]; exact hG_an.mono (closedBall_subset_ball hr1)
    have hjensen := hG_cb.circleAverage_log_norm hG0_ne
    have hdiv_nonneg :
        0 ≤ ∑ᶠ u : ℂ, (MeromorphicOn.divisor G (closedBall 0 |r|) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹) := by
      refine finsum_nonneg fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · have hord_nn : 0 ≤ (MeromorphicOn.divisor G (closedBall 0 |r|) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG_cb u
        by_cases hdiv0 : MeromorphicOn.divisor G (closedBall 0 |r|) u = 0
        · simp [hdiv0]
        · have hu_ne0 : u ≠ 0 := fun hu0 ↦ hdiv0 (by
            subst hu0; rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hG_cb
              (mem_closedBall_self (abs_nonneg r)),
              (hG_cb 0 (mem_closedBall_self (abs_nonneg r))).analyticOrderAt_eq_zero.mpr
                hG0_ne]; simp)
          have hu_le : ‖u‖ ≤ r := by simpa [abs_of_pos hr0] using mem_closedBall_zero_iff.mp hu
          exact mul_nonneg hord_nn (by
            rw [zero_sub, norm_neg, ← div_eq_mul_inv]
            exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hu_ne0)).mpr hu_le))
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hint_neg_log :
        IntervalIntegrable (fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖) volume 0 (2 * π) :=
      (hG_cb.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm.neg
    have hcod_ball : ∀ᶠ z in codiscreteWithin (ball (0 : ℂ) 1), G z ≠ 0 :=
      (hG_an.eqOn_zero_or_eventually_ne_zero_of_preconnected
        (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left
        fun hz0 ↦ hG0_ne (hz0 (mem_ball_self zero_lt_one))
    have hsp_sub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
    have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))), G (circleMap 0 r θ) ≠ 0 :=
      ae_restrict_le_codiscreteWithin measurableSet_Icc (codiscreteWithin_mono (Set.subset_univ _)
        (circleMap_preimage_codiscrete hr0.ne'
          (Filter.eventually_of_mem (codiscreteWithin_mono hsp_sub hcod_ball) fun _ h ↦ h)))
    have hae_nonneg : ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))),
        (0 : ℝ) ≤ -Real.log ‖G (circleMap 0 r θ)‖ := by
      filter_upwards [hae_ne] with θ hθ_ne
      have hw_ball : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by simp [circleMap, abs_of_pos hr0, hr1]
      have harg_le : -η * ω ‖cayleyLower y₀ (circleMap 0 r θ)‖ ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hη.le
          (hω.nonneg (norm_nonneg (cayleyLower y₀ (circleMap 0 r θ)))))
      exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hθ_ne).le
        ((hG_bound _ hw_ball).trans (Real.exp_le_one_iff.mpr harg_le)))
    have hint_0_δ := hint_neg_log.mono_set (by
      rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact Set.Icc_subset_Icc le_rfl (hδ_le_pi2.trans hpi2_le))
    have hint_δ_pi2 := hint_neg_log.mono_set (by
      rw [Set.uIcc_of_le hδ_le_pi2, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact Set.Icc_subset_Icc hδ_pos.le hpi2_le)
    have hint_pi2_2pi := hint_neg_log.mono_set (by
      rw [Set.uIcc_of_le hpi2_le, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact Set.Icc_subset_Icc (by positivity) le_rfl)
    have hnonneg_0_δ : 0 ≤ ∫ θ in (0 : ℝ)..δ, -Real.log ‖G (circleMap 0 r θ)‖ := by
      simpa using intervalIntegral.integral_mono_ae_restrict hδ_pos.le intervalIntegrable_const
        hint_0_δ (ae_mono (Measure.restrict_mono
          (Set.Icc_subset_Icc_right (hδ_le_pi2.trans hpi2_le)) le_rfl) hae_nonneg)
    have hnonneg_pi2_2pi : 0 ≤ ∫ θ in (π / 2)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ := by
      simpa using intervalIntegral.integral_mono_ae_restrict hpi2_le intervalIntegrable_const
        hint_pi2_2pi (ae_mono (Measure.restrict_mono
          (Set.Icc_subset_Icc_left (by positivity)) le_rfl) hae_nonneg)
    have hsub_int : ∫ θ in δ..(π / 2), -Real.log ‖G (circleMap 0 r θ)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals hint_0_δ hint_δ_pi2
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_0_δ.trans hint_δ_pi2) hint_pi2_2pi
      linarith
    have hω_cont : ContinuousOn (fun θ : ℝ ↦ η * ω (y₀ / (2 * θ))) (Set.Icc δ (π / 2)) :=
      continuousOn_const.mul (hω.continuousOn.comp
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun θ hθ ↦
          (mul_pos two_pos (lt_of_lt_of_le hδ_pos hθ.1)).ne')
        fun θ hθ ↦ div_nonneg hy₀.le (mul_nonneg (by norm_num) (hδ_pos.le.trans hθ.1)))
    have hae_dom : (fun θ : ℝ ↦ η * ω (y₀ / (2 * θ))) ≤ᵐ[volume.restrict (Set.Icc δ (π / 2))]
        fun θ ↦ -Real.log ‖G (circleMap 0 r θ)‖ := by
      have hae_sub : ∀ᵐ θ ∂(volume.restrict (Set.Icc δ (π / 2))), G (circleMap 0 r θ) ≠ 0 :=
        ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc hδ_pos.le hpi2_le) le_rfl) hae_ne
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hae_sub
      filter_upwards [hae_sub] with θ hθ_ne hθ_mem
      have hw_ball : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by simp [circleMap, abs_of_pos hr0, hr1]
      have hlog_le := Real.log_le_log (norm_pos_iff.mpr (hθ_ne hθ_mem)) (hG_bound _ hw_ball)
      rw [Real.log_exp] at hlog_le
      have hcay_ge := norm_cayleyLower_ge hy₀ hr0 hr1 (by linarith [hθ_mem.1]) hθ_mem.2
      have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hθ_mem.1
      have hω_le := hω.monotoneOn (div_nonneg hy₀.le (by positivity)) (norm_nonneg _) hcay_ge
      nlinarith
    have hint_ge := intervalIntegral.integral_mono_ae_restrict hδ_le_pi2
      (hω_cont.intervalIntegrable_of_Icc hδ_le_pi2) hint_δ_pi2 hae_dom
    have hjensen_le : ∫ θ in (0 : ℝ)..(2 * π), -Real.log ‖G (circleMap 0 r θ)‖ ≤
        2 * π * (-Real.log ‖G 0‖) := by
      have hcavg : Real.log ‖G 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖G z‖) 0 r := by
        linarith [hjensen, hdiv_nonneg]
      rw [Real.circleAverage_def, smul_eq_mul] at hcavg
      have hmul := mul_le_mul_of_nonneg_left hcavg (by positivity : (0 : ℝ) ≤ 2 * π)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at hmul
      rw [intervalIntegral.integral_neg]; linarith
    have hyπ_le_R : y₀ / π ≤ R := by
      have h2 : 2 * y₀ / π ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
      have hyπ_pos : 0 < y₀ / π := div_pos hy₀ Real.pi_pos
      have h2_eq : 2 * (y₀ / π) = 2 * y₀ / π := by ring
      linarith
    have hsubst : ∫ θ in δ..(π / 2), η * ω (y₀ / (2 * θ)) =
        η * (y₀ / 2) * ∫ u in (y₀ / π)..R, ω u / u ^ 2 := by
      let ψ : ℝ → ℝ := fun u ↦ y₀ / (2 * u)
      let ψ' : ℝ → ℝ := fun u ↦ -(y₀ / 2) / u ^ 2
      have hψ_deriv : ∀ u ∈ Set.uIcc (y₀ / π) R, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
        rw [Set.uIcc_of_le hyπ_le_R] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le (div_pos hy₀ Real.pi_pos) hu.1).ne'
        exact ((hasDerivAt_const u y₀).div ((hasDerivAt_id u).const_mul (2 : ℝ))
          (mul_ne_zero two_ne_zero hu0)).congr_deriv (by
            dsimp [ψ']; field_simp [hu0]; ring)
      have hψ'_cont : ContinuousOn ψ' (Set.uIcc (y₀ / π) R) := by
        rw [Set.uIcc_of_le hyπ_le_R]
        exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦
          pow_ne_zero 2 (lt_of_lt_of_le (div_pos hy₀ Real.pi_pos) hu.1).ne'
      have hg_cont :
          ContinuousOn (fun θ : ℝ ↦ η * ω (y₀ / (2 * θ))) (ψ '' Set.uIcc (y₀ / π) R) := by
        refine continuousOn_const.mul (hω.continuousOn.comp
          (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_) ?_)
        · rintro _ ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hyπ_le_R] at hu
          have hu_pos := lt_of_lt_of_le (div_pos hy₀ Real.pi_pos) hu.1
          exact (mul_pos two_pos (div_pos hy₀ (mul_pos two_pos hu_pos))).ne'
        · rintro _ ⟨u, hu, rfl⟩; rw [Set.uIcc_of_le hyπ_le_R] at hu
          exact div_nonneg hy₀.le (mul_nonneg two_pos.le
            (div_nonneg hy₀.le (mul_nonneg two_pos.le ((div_pos hy₀ Real.pi_pos).le.trans hu.1))))
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hψ_deriv hψ'_cont hg_cont
      dsimp only [Function.comp_def] at hcomp
      have heq_lhs : ∫ u in (y₀ / π)..R, (fun θ ↦ η * ω (y₀ / (2 * θ))) (ψ u) * ψ' u =
          -(η * (y₀ / 2) * ∫ u in (y₀ / π)..R, ω u / u ^ 2) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hyπ_le_R] at hu
        have hu_pos := lt_of_lt_of_le (div_pos hy₀ Real.pi_pos) hu.1
        dsimp [ψ, ψ']
        rw [show y₀ / (2 * (y₀ / (2 * u))) = u by field_simp [hy₀.ne', hu_pos.ne']]; ring
      have hψa : ψ (y₀ / π) = π / 2 := by dsimp [ψ]; field_simp [hy₀.ne', Real.pi_pos.ne']
      have hψb : ψ R = δ := rfl
      rw [heq_lhs, hψa, hψb, intervalIntegral.integral_symm δ (π / 2)] at hcomp
      linarith
    have htot : η * (y₀ / 2) * ∫ u in (y₀ / π)..R, ω u / u ^ 2 ≤ 2 * π * (-Real.log ‖G 0‖) := by
      rw [← hsubst]
      exact hint_ge.trans (hsub_int.trans hjensen_le)
    exact (le_div_iff₀' (by positivity : 0 < η * (y₀ / 2))).mpr htot
  let a₀ : ℝ := max 1 (y₀ / π)
  let b₀ : ℝ := max R₀ a₀
  let C_tot : ℝ := (2 * π * (-Real.log ‖G 0‖)) / (η * (y₀ / 2))
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hint_a₀ : IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Ioi a₀) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C_tot a₀ (fun n : ℕ ↦ ?_)
      (Filter.tendsto_atTop_add_const_left atTop b₀ tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n : ℕ ↦ ?_)
    · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      have hω_sub : ContinuousOn ω (Set.Icc a₀ (b₀ + n)) :=
        hω.continuousOn.mono fun u hu ↦ ha₀_pos.le.trans hu.1
      exact (hω_sub.div (continuousOn_id.pow 2)
        (fun u hu ↦ pow_ne_zero 2 (ha₀_pos.trans_le hu.1).ne')).integrableOn_Icc
    · have ha₀_le : a₀ ≤ b₀ + n := by
        dsimp [b₀]; exact (le_max_right R₀ a₀).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
      have hb₀_ge : R₀ ≤ b₀ + n := by
        dsimp [b₀]; exact (le_max_left R₀ a₀).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
      have hsub := hR_int_bound (b₀ + n) hb₀_ge
      have hnn : ∀ u ∈ Set.Icc (y₀ / π) (b₀ + n), 0 ≤ ω u / u ^ 2 := fun u hu ↦
        div_nonneg (hω.nonneg ((div_pos hy₀ Real.pi_pos).le.trans hu.1)) (sq_nonneg u)
      have hnorm_eq : ∫ u in a₀..(b₀ + n), ‖ω u / u ^ 2‖ = ∫ u in a₀..(b₀ + n), ω u / u ^ 2 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le ha₀_le] at hu
          exact Real.norm_of_nonneg (hnn u ⟨(le_max_right 1 (y₀ / π)).trans hu.1, hu.2⟩)
      rw [hnorm_eq]
      have hω_sub : ContinuousOn ω (Set.Icc (y₀ / π) (b₀ + n)) :=
        hω.continuousOn.mono fun u hu ↦ (div_pos hy₀ Real.pi_pos).le.trans hu.1
      have hcont_sub : ContinuousOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Icc (y₀ / π) (b₀ + n)) :=
        hω_sub.div (continuousOn_id.pow 2) fun u hu ↦
          pow_ne_zero 2 (lt_of_lt_of_le (div_pos hy₀ Real.pi_pos) hu.1).ne'
      have hya : y₀ / π ≤ a₀ := le_max_right _ _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_sub.mono (Set.Icc_subset_Icc_right ha₀_le)).intervalIntegrable_of_Icc
          (μ := volume) hya)
        ((hcont_sub.mono (Set.Icc_subset_Icc_left hya)).intervalIntegrable_of_Icc
          (μ := volume) ha₀_le)
      have hnonneg_left : 0 ≤ ∫ u in (y₀ / π)..a₀, ω u / u ^ 2 :=
        intervalIntegral.integral_nonneg hya fun u hu ↦ hnn u ⟨hu.1, hu.2.trans ha₀_le⟩
      linarith
  have hint_1_a₀ : IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Icc 1 a₀) := by
    have hω_sub : ContinuousOn ω (Set.Icc 1 a₀) :=
      hω.continuousOn.mono fun u hu ↦ zero_le_one.trans hu.1
    exact (hω_sub.div (continuousOn_id.pow 2)
      (fun u hu ↦ pow_ne_zero 2 (zero_lt_one.trans_le hu.1).ne')).integrableOn_Icc
  have hint_ici : IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Ici 1) := by
    have huni : Set.Ici (1 : ℝ) ⊆ Set.Icc 1 a₀ ∪ Set.Ioi a₀ := fun u hu ↦ by
      rcases le_or_gt u a₀ with hle | hgt
      · exact Or.inl ⟨hu, hle⟩
      · exact Or.inr hgt
    exact (hint_1_a₀.union hint_a₀).mono_set huni
  exact hqa hint_ici

end CayleyJensenBMT

section BMTQuasianalyticMain

private lemma eq_zero_on_quarter_of_unit_bmt {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {C h₀ : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Set.Icc 0 1)) (hC : 0 < C) (hh₀ : 0 < h₀)
    (hbd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤ C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀)))
    (hzero : ∀ k : ℕ, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), g u = 0 := by
  obtain ⟨hh_cd, hh0, hh1, C₁, hC₁, h₁, hh₁, hh_bd⟩ :=
    quad_comp_bmt_properties hω hg_cd hC hh₀ hbd hzero
  let h : ℝ → ℝ := g ∘ quadMap
  have hh_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 := fun t₀ ht₀ ↦ by
    by_contra hne
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := hh_cd.continuousOn
    obtain ⟨n₀, hn₀⟩ := exists_flTransform_ne_zero hh_cont (by simpa [h] using hh0 0)
      (by simpa [h] using hh1 0) ht₀ hne
    obtain ⟨A₁, hA₁, hfl_bd⟩ :=
      norm_flTransform_le_exp_neg_bmt hω hh_cd hh0 hh1 hC₁ (hh₀.trans hh₁) hh_bd
    exact entire_eq_zero_of_lowerHalfPlane_bmt_bound hω hqa (differentiable_flTransform hh_cont)
      hA₁ (inv_pos.mpr (mul_pos two_pos (hh₀.trans hh₁))) hfl_bd hn₀
  intro u hu
  let s : ℝ := Real.sqrt (1 - 4 * u)
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hu.1])
  have hs_sq : s ^ 2 = 1 - 4 * u := Real.sq_sqrt (by linarith [hu.2])
  let t : ℝ := (1 - s) / 2
  have hqt : quadMap t = u := by rw [quadMap_def]; dsimp [t]; linear_combination -hs_sq / 4
  rw [← hqt]
  exact hh_zero t ⟨by dsimp [t]; linarith [hs_le1],
    by dsimp [t]; linarith [Real.sqrt_nonneg (1 - 4 * u)]⟩

/-- **1D BMT Carleman quasianalyticity theorem** (intrinsic `iteratedDerivWithin` form on `[a, b]`):
if `ω` is a quasianalytic BMT weight, `f ∈ C^∞([a, b])` (`a < b`) satisfies
`|f^{(k)}(x)| ≤ C exp(h⁻¹ φ^*(k h))` on `[a, b]` and `f^{(k)}(a) = 0` for all `k : ℕ`, then
`f = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_bmt_iteratedDerivWithin_eq_zero {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {a b C h : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Icc a b)) (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin k f (Set.Icc a b) x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hzero : ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) a = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hudab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hstep : ∀ c ∈ Set.Ico a b, (∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) c = 0) →
      ∀ x ∈ Set.Icc c (c + (b - c) / 4), ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) x = 0 := by
    intro c hc hcz
    let L : ℝ := b - c
    have hL : 0 < L := sub_pos.mpr hc.2
    let aff : ℝ → ℝ := fun s ↦ c + L * s
    have hφ_maps : MapsTo aff (Set.Icc 0 1) (Set.Icc a b) := fun s hs ↦
      ⟨by dsimp [aff, L]; nlinarith [hc.1, hs.1], by dsimp [aff, L]; nlinarith [hs.2]⟩
    let g : ℝ → ℝ := f ∘ aff
    have hg_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Set.Icc 0 1) :=
      hf_cd.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.of_le le_top)
        hφ_maps
    have hg_deriv : ∀ (k : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin k g (Set.Icc 0 1) s =
          L ^ k * iteratedDerivWithin k f (Set.Icc a b) (aff s) := by
      intro k; induction k with
      | zero => intro s _; simp [g]
      | succ k ih =>
        intro s hs
        rw [iteratedDerivWithin_succ, derivWithin_congr (fun u hu ↦ ih u hu) (ih s hs)]
        have hf_diff : HasDerivWithinAt (iteratedDerivWithin k f (Set.Icc a b))
            (iteratedDerivWithin (k + 1) f (Set.Icc a b) (aff s)) (Set.Icc a b) (aff s) := by
          rw [iteratedDerivWithin_succ]
          exact (hf_cd.differentiableOn_iteratedDerivWithin
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
            hudab (aff s) (hφ_maps hs)).hasDerivWithinAt
        have hφ_diff : HasDerivWithinAt aff L (Set.Icc 0 1) s :=
          (((hasDerivAt_id s).const_mul L).const_add c).hasDerivWithinAt.congr_deriv (mul_one L)
        change derivWithin (fun y ↦ L ^ k * ((iteratedDerivWithin k f (Set.Icc a b) ∘ aff) y))
          (Set.Icc 0 1) s = _
        rw [((hf_diff.comp s hφ_diff hφ_maps).const_mul (L ^ k)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs), pow_succ]; ring
    obtain ⟨C₁, hC₁, h₁, hh₁, hscale⟩ :=
      exists_const_mul_exp_youngConjugate_le hω (B := L) (h := h) hL hh
    have hg_bd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤
          (C * C₁) * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁)) := fun k s hs ↦ by
      rw [hg_deriv k s hs, abs_mul, abs_of_pos (pow_pos hL k)]
      calc L ^ k * |iteratedDerivWithin k f (Set.Icc a b) (aff s)|
          ≤ L ^ k * (C * Real.exp (h⁻¹ * youngConjugate ω (k * h))) :=
            mul_le_mul_of_nonneg_left (hbd k (aff s) (hφ_maps hs)) (pow_nonneg hL.le k)
        _ = C * (L ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))) := by ring
        _ ≤ C * (C₁ * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁))) :=
            mul_le_mul_of_nonneg_left (hscale k) hC.le
        _ = (C * C₁) * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁)) := by ring
    have hg_quarter := eq_zero_on_quarter_of_unit_bmt hω hqa hg_cd (mul_pos hC hC₁) (hh.trans hh₁)
      hg_bd fun k ↦ by rw [hg_deriv k 0 ⟨le_rfl, zero_le_one⟩]; simp [aff, hcz k]
    have hf_quarter : ∀ y ∈ Set.Icc c (c + L / 4), f y = 0 := fun y hy ↦ by
      have hφu : aff ((y - c) / L) = y := by dsimp [aff]; field_simp [hL.ne']; ring
      rw [← hφu]
      exact hg_quarter ((y - c) / L) ⟨div_nonneg (sub_nonneg.mpr hy.1) hL.le,
        (div_le_iff₀ hL).mpr (by linarith [hy.2])⟩
    have hsub_Icc : Set.Icc c (c + L / 4) ⊆ Set.Icc a b :=
      fun y hy ↦ ⟨hc.1.trans hy.1, by dsimp [L] at hy; linarith [hy.2]⟩
    intro x hx k
    induction k generalizing x with
    | zero => simpa using hf_quarter x hx
    | succ k ih =>
      have hopen_zero :
          ∀ y ∈ Set.Ioo c (c + L / 4), iteratedDerivWithin (k + 1) f (Set.Icc a b) y = 0 := by
        intro y hy; rw [iteratedDerivWithin_succ]
        have hev : iteratedDerivWithin k f (Set.Icc a b) =ᶠ[𝓝[Set.Icc a b] y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hy.1 hy.2))
            fun z hz ↦ ih z ⟨hz.1.le, hz.2.le⟩
        rw [hev.derivWithin_eq (ih y ⟨hy.1.le, hy.2.le⟩)]
        exact (hasDerivWithinAt_const y (Set.Icc a b) (0 : ℝ)).derivWithin
          (hudab y (hsub_Icc ⟨hy.1.le, hy.2.le⟩))
      have hclos : Set.Icc c (c + L / 4) = closure (Set.Ioo c (c + L / 4)) :=
        (closure_Ioo (by linarith : c ≠ c + L / 4)).symm
      have hclos_eq := EqOn.of_subset_closure hopen_zero
        ((hf_cd.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hudab).mono
          (hclos ▸ hsub_Icc))
        continuousOn_const subset_closure Subset.rfl
      exact hclos_eq (hclos ▸ hx)
  let S : Set ℝ :=
    {c ∈ Set.Icc a b | ∀ x ∈ Set.Icc a c, ∀ k : ℕ, iteratedDerivWithin k f (Set.Icc a b) x = 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, fun x hx k ↦ by
    have : x = a := le_antisymm hx.2 hx.1; subst this; exact hzero k⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hc ↦ hc.1.2⟩
  let c₀ : ℝ := sSup S
  have hac₀ : a ≤ c₀ := le_csSup hS_bdd haS
  have hc₀b : c₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ hc ↦ hc.1.2
  have hc₀_mem : c₀ ∈ S := by
    refine ⟨⟨hac₀, hc₀b⟩, fun x hx k ↦ ?_⟩
    rcases lt_or_eq_of_le hx.2 with hlt | hx_eq
    · obtain ⟨c, hcS, hxc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hlt
      exact hcS.2 x ⟨hx.1, hxc.le⟩ k
    · rw [hx_eq]
      rcases eq_or_lt_of_le hac₀ with heq | hlt_ac₀
      · rw [← heq]; exact hzero k
      · have hzero_left :
            ∀ y ∈ Set.Ico a c₀, iteratedDerivWithin k f (Set.Icc a b) y = 0 := fun y hy ↦ by
          obtain ⟨c, hcS, hyc⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hy.2
          exact hcS.2 y ⟨hy.1, hyc.le⟩ k
        have hclos_ac₀ : Set.Icc a c₀ = closure (Set.Ico a c₀) := (closure_Ico hlt_ac₀.ne).symm
        have hclos_eq := EqOn.of_subset_closure hzero_left
          ((hf_cd.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hudab).mono
            (hclos_ac₀ ▸ Set.Icc_subset_Icc_right hc₀b))
          continuousOn_const subset_closure Subset.rfl
        exact hclos_eq (hclos_ac₀ ▸ ⟨hac₀, le_rfl⟩)
  have hc₀_eq_b : c₀ = b := by
    by_contra hne
    have hlt_b : c₀ < b := lt_of_le_of_ne hc₀b hne
    have hprop := hstep c₀ ⟨hac₀, hlt_b⟩ (fun k ↦ hc₀_mem.2 c₀ ⟨hac₀, le_rfl⟩ k)
    let c₁ : ℝ := c₀ + (b - c₀) / 4
    have hc₁_le : c₁ ≤ c₀ := le_csSup hS_bdd ⟨⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩,
      fun x hx k ↦ by
        by_cases hxc₀ : x ≤ c₀
        · exact hc₀_mem.2 x ⟨hx.1, hxc₀⟩ k
        · exact hprop x ⟨by linarith, hx.2⟩ k⟩
    dsimp [c₁] at hc₁_le; linarith
  intro x hx; simpa using hc₀_mem.2 x (hc₀_eq_b ▸ hx) 0

/-- **1D BMT Carleman quasianalyticity theorem** (global `iteratedDeriv` form at `a`): if `ω` is a
quasianalytic BMT weight, `f : ℝ → ℝ` is `C^∞` at every point of `[a, b]` (`a < b`), satisfies
`|iteratedDeriv k f x| ≤ C exp(h⁻¹ φ^*(k h))` on `[a, b]`, and `iteratedDeriv k f a = 0` for
all `k : ℕ`, then `f = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {a b C h : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cd : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x) (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDeriv k f x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hzero : ∀ k : ℕ, iteratedDeriv k f a = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  have heq_deriv : ∀ (k : ℕ), ∀ x ∈ Set.Icc a b,
      iteratedDerivWithin k f (Set.Icc a b) x = iteratedDeriv k f x := fun k x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab)
        ((hf_cd x hx).of_le (by norm_cast; exact le_top)) hx]
  exact eq_zero_on_Icc_of_bmt_iteratedDerivWithin_eq_zero hω hqa hab
    (fun x hx ↦ (hf_cd x hx).contDiffWithinAt) hC hh
    (fun k x hx ↦ by rw [heq_deriv k x hx]; exact hbd k x hx)
    (fun k ↦ by rw [heq_deriv k a ⟨le_rfl, hab.le⟩]; exact hzero k)

private lemma iteratedDeriv_comp_reflect_real {f : ℝ → ℝ} (c₀ : ℝ) :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (fun y ↦ f (c₀ - y)) x =
      (-1 : ℝ) ^ k * iteratedDeriv k f (c₀ - x)
  | 0, x => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k (fun y ↦ f (c₀ - y)) =
      fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (c₀ - y) from
        funext (iteratedDeriv_comp_reflect_real c₀ k),
      deriv_const_mul_field]
    have hlin : HasDerivAt (fun y ↦ c₀ - y) (-1) x :=
      ((hasDerivAt_id x).const_sub c₀).congr_deriv (by ring)
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv k f) (c₀ - x)
    · change (-1 : ℝ) ^ k * deriv (iteratedDeriv k f ∘ fun y ↦ c₀ - y) x = _
      rw [(hd.hasDerivAt.comp x hlin).deriv, pow_succ]; ring
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ iteratedDeriv k f (c₀ - y)) x := fun h ↦ by
        apply hd
        have heq : iteratedDeriv k f =
            (fun y ↦ iteratedDeriv k f (c₀ - y)) ∘ fun u ↦ c₀ - u := funext fun u ↦ by simp
        rw [heq]
        have hlin2 : HasDerivAt (fun u ↦ c₀ - u) (-1) (c₀ - x) :=
          ((hasDerivAt_id (c₀ - x)).const_sub c₀).congr_deriv (by ring)
        have h1 : DifferentiableAt ℝ (fun y ↦ iteratedDeriv k f (c₀ - y)) (c₀ - (c₀ - x)) := by
          simpa [sub_sub_cancel] using h
        exact h1.comp (c₀ - x) hlin2.differentiableAt
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]; ring

/-- **1D BMT Carleman quasianalyticity theorem** (two-sided form at `c ∈ [a, b]`): if `ω` is a
quasianalytic BMT weight, `f` is `C^∞` on `[a, b]` (`a ≤ b`) with uniform BMT bounds, and all
derivatives vanish at `c ∈ [a, b]`, then `f = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero' {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {a b c C h : ℝ} (hc : c ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_cd : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x)
    (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDeriv k f x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hzero : ∀ k : ℕ, iteratedDeriv k f c = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx
  by_cases hcx : c ≤ x
  · rcases eq_or_lt_of_le hc.2 with hcb | hcb_lt
    · have : x = c := le_antisymm (hx.2.trans_eq hcb.symm) hcx; rw [this]; simpa using hzero 0
    · exact eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero hω hqa hcb_lt
        (fun y hy ↦ hf_cd y ⟨hc.1.trans hy.1, hy.2⟩) hC hh
        (fun k y hy ↦ hbd k y ⟨hc.1.trans hy.1, hy.2⟩) hzero x ⟨hcx, hx.2⟩
  · have hxc : x < c := lt_of_not_ge hcx
    have hac_lt : a < c := hx.1.trans_lt hxc
    let g : ℝ → ℝ := fun s ↦ f (a + c - s)
    have hg_cd : ∀ s ∈ Set.Icc a c, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g s := fun s hs ↦ by
      have hs' : a + c - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, hc.2]⟩
      exact (hf_cd _ hs').comp s ((contDiffAt_const.sub contDiffAt_id).of_le le_top)
    have hg_eq := eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero hω hqa hac_lt hg_cd hC hh
      (fun k s hs ↦ by
        dsimp [g]; rw [iteratedDeriv_comp_reflect_real (a + c) k s, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul]
        exact hbd k _ ⟨by linarith [hs.2], by linarith [hs.1, hc.2]⟩)
      (fun k ↦ by
        dsimp [g]; rw [iteratedDeriv_comp_reflect_real (a + c) k a,
          show a + c - a = c by ring, hzero k, mul_zero])
      (a + c - x) ⟨by linarith [hxc], by linarith [hx.1]⟩
    simpa [g, show a + c - (a + c - x) = x by ring] using hg_eq

private lemma exists_ne_zero_near_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∀ k : ℕ, iteratedDeriv k f x₀ ≠ 0 →
      ∃ δ > (0 : ℝ), ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → f x ≠ 0 := by
  intro k
  induction k generalizing f with
  | zero =>
    intro hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf.continuous.continuousAt (x := x₀))
      |f x₀| (abs_pos.mpr (by simpa using hne))
    refine ⟨δ, hδ, fun x hx _ hx0 ↦ ?_⟩
    have := hball (x := x) (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [Real.dist_eq, hx0, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  | succ k ih =>
    intro hk1
    by_cases hf0 : f x₀ = 0
    · have hderiv_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) :=
        contDiff_infty.mpr fun m ↦
          ((contDiff_succ_iff_deriv (n := m)).mp
            (hf.of_le (by norm_cast; exact le_top))).2.2
      obtain ⟨δ', hδ', hderiv_ne⟩ := ih hderiv_cd (by rwa [← iteratedDeriv_succ'])
      refine ⟨δ', hδ', fun x hx hx_ne hx0 ↦ ?_⟩
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn
          (hx0.trans hf0.symm)
        exact hderiv_ne c ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩ hc.2.ne hdc
      · exact hx_ne rfl
      · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hgt hf.continuous.continuousOn
          (hf0.trans hx0.symm)
        exact hderiv_ne c ⟨by linarith [hc.1], by linarith [hx.2, hc.2]⟩ hc.1.ne' hdc
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf.continuous.continuousAt (x := x₀))
        |f x₀| (abs_pos.mpr hf0)
      exact ⟨δ, hδ, fun x hx _ hx0 ↦ by
        have := hball (x := x) (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        rw [Real.dist_eq, hx0, zero_sub, abs_neg] at this
        exact lt_irrefl _ this⟩

/-- Any non-zero `C^∞` quasianalytic BMT function on `ℝ` has finite vanishing order and isolated
zeros at every point `x₀ : ℝ`. -/
theorem exists_finite_vanishing_order_of_bmt_quasianalytic {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k f x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hne : ∃ x₁ : ℝ, f x₁ ≠ 0) (x₀ : ℝ) :
    (∃ k : ℕ, iteratedDeriv k f x₀ ≠ 0) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → f x ≠ 0 := by
  obtain ⟨x₁, hx₁⟩ := hne
  have hex : ∃ k : ℕ, iteratedDeriv k f x₀ ≠ 0 := by
    by_contra! hall
    let a := min x₀ x₁ - 1
    let b := max x₀ x₁ + 1
    exact hx₁ (eq_zero_on_Icc_of_bmt_iteratedDeriv_eq_zero' hω hqa (a := a) (b := b)
      ⟨by dsimp [a]; linarith [min_le_left x₀ x₁], by dsimp [b]; linarith [le_max_left x₀ x₁]⟩
      (fun x _ ↦ hf_cd.contDiffAt) hC hh (fun k x _ ↦ hbd k x) hall
      x₁ ⟨by dsimp [a]; linarith [min_le_right x₀ x₁], by dsimp [b]; linarith [le_max_right x₀ x₁]⟩)
  rcases hex with ⟨k, hk⟩
  exact ⟨⟨k, hk⟩, exists_ne_zero_near_of_iteratedDeriv_ne_zero hf_cd k hk⟩

private lemma exists_signChange_zero_aux {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {g : ℝ → ℝ} (hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k g x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    {a b : ℝ} (hab : a < b) (ga : g a < 0) (gb : 0 < g b) :
    ∃ z ∈ Set.Ioo a b, g z = 0 ∧
      ∃ δ > (0 : ℝ), (∀ x ∈ Set.Ioo (z - δ) z, g x < 0) ∧ (∀ y ∈ Set.Ioo z (z + δ), 0 < g y) := by
  let B : Set ℝ := {x ∈ Set.Icc a b | ∀ y ∈ Set.Icc a x, g y ≤ 0}
  have haB : a ∈ B := ⟨⟨le_rfl, hab.le⟩, fun y hy ↦ by
    have : y = a := le_antisymm hy.2 hy.1; rw [this]; exact ga.le⟩
  have hB_bdd : BddAbove B := ⟨b, fun _ hx ↦ hx.1.2⟩
  let z : ℝ := sSup B
  have haz : a ≤ z := le_csSup hB_bdd haB
  have hzb : z ≤ b := csSup_le ⟨a, haB⟩ fun _ hx ↦ hx.1.2
  have hle_left : ∀ y ∈ Set.Ico a z, g y ≤ 0 := fun y hy ↦ by
    obtain ⟨w, hwB, hyw⟩ := exists_lt_of_lt_csSup ⟨a, haB⟩ hy.2; exact hwB.2 y ⟨hy.1, hyw.le⟩
  have hgz_le : g z ≤ 0 := by
    by_contra! hpos
    rcases eq_or_lt_of_le haz with heq | hlt
    · linarith [heq ▸ ga]
    · obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hg_cd.continuous.continuousAt (g z) hpos
      let w : ℝ := max a (z - ε / 2)
      have hw_mem : w ∈ Set.Ico a z := ⟨le_max_left _ _, max_lt hlt (by linarith)⟩
      have hw_dist : dist w z < ε := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hw_mem.2])]
        have : z - ε / 2 ≤ w := le_max_right _ _
        linarith
      have hgw := hball hw_dist
      rw [Real.dist_eq] at hgw
      linarith [hle_left w hw_mem, neg_le_abs (g w - g z), abs_sub_comm (g w) (g z)]
  have hzb_lt : z < b := by
    by_contra! hge
    have hzb_eq : z = b := le_antisymm hzb hge
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp
      (hg_cd.continuous.continuousAt (x := b)) (g b) gb
    let w : ℝ := max a (b - ε / 2)
    have hw_mem : w ∈ Set.Ico a z := ⟨le_max_left _ _, hzb_eq ▸ max_lt hab (by linarith)⟩
    have hw_dist : dist w b < ε := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hzb_eq ▸ hw_mem.2])]
      have : b - ε / 2 ≤ w := le_max_right _ _
      linarith
    have hgw := hball hw_dist
    rw [Real.dist_eq] at hgw
    linarith [hle_left w hw_mem, neg_le_abs (g w - g b), abs_sub_comm (g w) (g b)]
  have hgz_eq : g z = 0 := by
    refine le_antisymm hgz_le ?_
    by_contra! hneg
    obtain ⟨ε, hε, hball⟩ :=
      Metric.continuousAt_iff.mp hg_cd.continuous.continuousAt (-g z) (by linarith)
    let η : ℝ := min (ε / 2) (b - z)
    have hη_pos : 0 < η := lt_min (half_pos hε) (sub_pos.mpr hzb_lt)
    have hmemB : z + η ∈ B := by
      refine ⟨⟨by linarith, by linarith [min_le_right (ε / 2) (b - z)]⟩, fun y hy ↦ ?_⟩
      rcases lt_or_ge y z with hyz | hzy
      · exact hle_left y ⟨hy.1, hyz⟩
      · have hy_dist : dist y z < ε := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzy)]
          linarith [hy.2, min_le_left (ε / 2) (b - z)]
        have hgy := hball hy_dist
        rw [Real.dist_eq] at hgy
        linarith [le_abs_self (g y - g z)]
    linarith [le_csSup hB_bdd hmemB]
  have haz_lt : a < z := lt_of_le_of_ne haz fun heq ↦ by linarith [heq ▸ hgz_eq]
  obtain ⟨δ₁, hδ₁, hiso⟩ :=
    (exists_finite_vanishing_order_of_bmt_quasianalytic hω hqa hg_cd hC hh hbd ⟨b, gb.ne'⟩ z).2
  let δ : ℝ := min δ₁ (min (z - a) (b - z))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr haz_lt) (sub_pos.mpr hzb_lt))
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_za : δ ≤ z - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_bz : δ ≤ b - z := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z, ⟨haz_lt, hzb_lt⟩, hgz_eq, δ, hδ, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_lt : g x ≠ 0 := hiso x ⟨by linarith [hx.1, hδ_le_δ₁], by linarith [hx.2]⟩ hx.2.ne
    have hx_le : g x ≤ 0 := hle_left x ⟨by linarith [hx.1, hδ_le_za], hx.2⟩
    exact lt_of_le_of_ne hx_le hx_lt
  · by_contra! hle
    have hy_ne : g y ≠ 0 := hiso y ⟨by linarith [hy.1], by linarith [hy.2, hδ_le_δ₁]⟩ hy.1.ne'
    have hy_neg : g y < 0 := lt_of_le_of_ne hle hy_ne
    have hall_neg : ∀ w ∈ Set.Icc z y, g w ≤ 0 := fun w hw ↦ by
      rcases eq_or_lt_of_le hw.1 with rfl | hzw
      · exact hgz_eq.le
      · by_contra! hw_pos
        obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' hw.2 hg_cd.continuous.continuousOn
          ⟨hy_neg.le, hw_pos.le⟩
        have hu_ne_z : u ≠ z := fun heq ↦ by linarith [heq ▸ hgu, hzw, hu.1]
        have hu_mem : u ∈ Set.Ioo (z - δ₁) (z + δ₁) := ⟨by linarith [hzw, hu.1],
          by linarith [hu.2, hy.2, hδ_le_δ₁]⟩
        exact hiso u hu_mem hu_ne_z hgu
    have hyB : y ∈ B := ⟨⟨by linarith [hy.1], by linarith [hy.2, hδ_le_bz]⟩,
      fun w hw ↦ by
        by_cases hwz : w < z
        · exact hle_left w ⟨hw.1, hwz⟩
        · exact hall_neg w ⟨not_lt.mp hwz, hw.2⟩⟩
    linarith [le_csSup hB_bdd hyB, hy.1]

/-- Existence of a strict sign-change zero `z ∈ (min x₁ x₂, max x₁ x₂)` for any quasianalytic BMT
function changing sign between `x₁` and `x₂`. -/
theorem exists_signChange_zero_of_bmt_quasianalytic {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {f : ℝ → ℝ} (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k f x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    {x₁ x₂ : ℝ} (hx₁ : f x₁ < 0) (hx₂ : 0 < f x₂) :
    ∃ z ∈ Set.Ioo (min x₁ x₂) (max x₁ x₂), f z = 0 ∧
      ∃ δ > (0 : ℝ), (∀ x ∈ Set.Ioo (z - δ) z, ∀ y ∈ Set.Ioo z (z + δ), f x * f y < 0) ∧
        (∀ x ∈ Set.Ioo (z - δ) (z + δ), x ≠ z → f x ≠ 0) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨z, hz, hfz, δ, hδ, hneg, hpos⟩ :=
      exists_signChange_zero_aux hω hqa hf_cd hC hh hbd hlt hx₁ hx₂
    refine ⟨z, by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hz, hfz, δ, hδ,
      fun x hx y hy ↦ mul_neg_of_neg_of_pos (hneg x hx) (hpos y hy), fun x hx hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hxl | hxg
    · exact (hneg x ⟨hx.1, hxl⟩).ne
    · exact (hpos x ⟨hxg, hx.2⟩).ne'
  · linarith
  · have hnf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (-f) := hf_cd.neg
    have hnf_bd : ∀ k : ℕ, ∀ x : ℝ,
        |iteratedDeriv k (-f) x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := fun k x ↦ by
      rw [iteratedDeriv_neg, abs_neg]; exact hbd k x
    obtain ⟨z, hz, hnfz, δ, hδ, hneg, hpos⟩ :=
      exists_signChange_zero_aux hω hqa hnf_cd hC hh hnf_bd hgt (by simp [hx₂]) (by simp [hx₁])
    have hfz : f z = 0 := by simpa using hnfz
    refine ⟨z, by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hz, hfz, δ, hδ,
      fun x hx y hy ↦ ?_, fun x hx hne ↦ ?_⟩
    · have hfx : 0 < f x := by simpa only [Pi.neg_apply, neg_lt_zero] using hneg x hx
      have hfy : f y < 0 := by simpa only [Pi.neg_apply, neg_pos] using hpos y hy
      exact mul_neg_of_pos_of_neg hfx hfy
    · rcases lt_or_gt_of_ne hne with hxl | hxg
      · have hfx : 0 < f x := by
          simpa only [Pi.neg_apply, neg_lt_zero] using hneg x ⟨hx.1, hxl⟩
        exact hfx.ne'
      · have hfx : f x < 0 := by
          simpa only [Pi.neg_apply, neg_pos] using hpos x ⟨hxg, hx.2⟩
        exact hfx.ne

/-- Existence of a strict sign-change isolated zero in `[0, T)` for any non-zero `T`-periodic
quasianalytic BMT function with zero mean on `[0, T]`. -/
theorem exists_signChange_zero_of_quasianalytic_periodic {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hqa : IsQuasianalyticBMTWeight ω) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hper : Function.Periodic f T) (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k f x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hne : ∃ x₀ : ℝ, f x₀ ≠ 0) (hint : ∫ x in (0 : ℝ)..T, f x = 0) :
    ∃ z ∈ Set.Ico (0 : ℝ) T, f z = 0 ∧
      ∃ δ > (0 : ℝ), (∀ x ∈ Set.Ioo (z - δ) z, ∀ y ∈ Set.Ioo z (z + δ), f x * f y < 0) ∧
        (∀ x ∈ Set.Ioo (z - δ) (z + δ), x ≠ z → f x ≠ 0) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let n : ℤ := ⌊x₀ / T⌋
  let x₁ : ℝ := x₀ - (n : ℝ) * T
  have hx₁_mem : x₁ ∈ Set.Ico (0 : ℝ) T := by
    refine ⟨?_, ?_⟩
    · have := Int.floor_le (x₀ / T)
      have := (le_div_iff₀ hT).mp this
      dsimp [x₁]; linarith
    · have := Int.lt_floor_add_one (x₀ / T)
      have := (div_lt_iff₀ hT).mp this
      dsimp [x₁]; linarith
  have hx₁_ne : f x₁ ≠ 0 := by
    have hpe : f (x₀ - n • T) = f x₀ := hper.sub_zsmul_eq n
    rw [zsmul_eq_mul] at hpe
    dsimp [x₁]; rwa [hpe]
  have hpos_int_contra : ∀ g : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → g x₁ ≠ 0 →
      (∫ x in (0 : ℝ)..T, g x = 0) → (∀ x ∈ Set.Icc 0 T, 0 ≤ g x) → False := by
    intro g hg_cd hg_ne hg_int hg_nn
    have hg_pos : 0 < g x₁ := lt_of_le_of_ne (hg_nn x₁ ⟨hx₁_mem.1, hx₁_mem.2.le⟩) hg_ne.symm
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp
      (hg_cd.continuous.continuousAt (x := x₁)) (g x₁ / 2) (half_pos hg_pos)
    let c : ℝ := max 0 (x₁ - ε / 2)
    let d : ℝ := min T (x₁ + ε / 2)
    have hcd_lt : c < d := by
      dsimp [c, d]
      exact lt_min (max_lt hT (by linarith [hx₁_mem.2]))
        (max_lt (add_pos_of_nonneg_of_pos hx₁_mem.1 (half_pos hε)) (by linarith))
    have hcd_sub : Set.Icc c d ⊆ Set.Icc 0 T := fun y hy ↦
      ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have hg_low : ∀ y ∈ Set.Icc c d, g x₁ / 2 ≤ g y := fun y hy ↦ by
      have hy_dist : dist y x₁ < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, le_max_right 0 (x₁ - ε / 2)],
          by linarith [hy.2, min_le_right T (x₁ + ε / 2)]⟩
      have hgy := hball hy_dist
      rw [Real.dist_eq] at hgy
      linarith [neg_le_abs (g y - g x₁), abs_sub_comm (g y) (g x₁)]
    have hint_pos : 0 < ∫ y in c..d, g y := by
      have h1 : ∫ _y in c..d, g x₁ / 2 ≤ ∫ y in c..d, g y :=
        intervalIntegral.integral_mono_on hcd_lt.le intervalIntegrable_const
          (hg_cd.continuous.intervalIntegrable c d) hg_low
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd_lt) (half_pos hg_pos)) h1
    have h0c : 0 ≤ ∫ y in (0 : ℝ)..c, g y :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun y hy ↦ hg_nn y ⟨hy.1,
        hy.2.trans ((hcd_sub ⟨le_rfl, hcd_lt.le⟩).2)⟩
    have hdT : 0 ≤ ∫ y in d..T, g y :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun y hy ↦ hg_nn y
        ⟨(hcd_sub ⟨hcd_lt.le, le_rfl⟩).1.trans hy.1, hy.2⟩
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cd.continuous.intervalIntegrable (μ := volume) 0 c)
      (hg_cd.continuous.intervalIntegrable (μ := volume) c d)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cd.continuous.intervalIntegrable (μ := volume) 0 d)
      (hg_cd.continuous.intervalIntegrable (μ := volume) d T)
    linarith
  have hex_neg : ∃ a₁ ∈ Set.Icc 0 T, f a₁ < 0 := by
    by_contra! hall
    exact hpos_int_contra f hf_cd hx₁_ne hint hall
  have hex_pos : ∃ a₂ ∈ Set.Icc 0 T, 0 < f a₂ := by
    by_contra! hall
    have hneg_int : ∫ x in (0 : ℝ)..T, (-f) x = 0 := by
      change ∫ x in (0 : ℝ)..T, -(f x) = 0
      rw [intervalIntegral.integral_neg, hint, neg_zero]
    exact hpos_int_contra (-f) hf_cd.neg (by simpa using hx₁_ne) hneg_int
      (fun x hx ↦ by simpa using hall x hx)
  obtain ⟨a₁, ha₁, hfa₁⟩ := hex_neg
  obtain ⟨a₂, ha₂, hfa₂⟩ := hex_pos
  obtain ⟨z, hz, hfz, δ, hδ, hsc, hiso⟩ :=
    exists_signChange_zero_of_bmt_quasianalytic hω hqa hf_cd hC hh hbd hfa₁ hfa₂
  exact ⟨z, ⟨(le_min ha₁.1 ha₂.1).trans hz.1.le, hz.2.trans_le (max_le ha₁.2 ha₂.2)⟩,
    hfz, δ, hδ, hsc, hiso⟩

end BMTQuasianalyticMain

end

end Ultradifferentiable

