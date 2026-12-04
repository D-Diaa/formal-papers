/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.ConformalStolz

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Backward Conformal Stolz-Cone Transfer via Winding and Hyperbolic Geometry

This module establishes the backward conformal Stolz-cone transfer theorem under standard Lean
axioms: if a Carathéodory–Riemann conformal Jordan parametrization $\varphi$ admits a nonzero
boundary angular tangent $\psi'(\theta_0) = i e^{i\theta_0} L$ and nonzero radial derivative
$L$ at $\xi = e^{i\theta_0}$, then every domain Stolz cone `PaperLib.SmirnovDomains.domainStolzCone
Ω M (φ ξ)`
($M > 1$) is contained near $\varphi(\xi)$ in the $\varphi$-image of a disc Stolz angle, yielding
nontangential limit transfer from the unit disc to $\Omega$.

## Main results

* `PaperLib.SmirnovDomains.exists_diskStolzAngle_of_domainStolzCone`
* `PaperLib.SmirnovDomains.hasNontangentialLimitAt_of_tendsto_diskStolzAngle`

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 4 & 6.
* I. I. Privalov, *Randeigenschaften analytischer Funktionen*, 2nd ed., Berlin (1956).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Backward Conformal Stolz-Cone Transfer -/

section BackwardConformalStolzTransfer

private lemma closedBall_preimage_ball_of_continuousOn_injOn {φ : ℂ → ℂ}
    (hfc : ContinuousOn φ (closedBall (0 : ℂ) 1)) (hinj : InjOn φ (closedBall (0 : ℂ) 1))
    {ξ : ℂ} (hξ : ξ ∈ closedBall (0 : ℂ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u ∈ closedBall (0 : ℂ) 1, ‖φ u - φ ξ‖ < δ → ‖u - ξ‖ < η := by
  let K : Set ℂ := closedBall (0 : ℂ) 1 \ ball ξ η
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun u hu _ ↦ by_contra fun hnot ↦ ?_⟩
    have : u ∈ K := ⟨hu, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩
    rwa [hK_emp] at this
  · obtain ⟨u₀, hu₀K, hu₀_min⟩ := ((isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball).exists_isMinOn
      hK_ne ((hfc.mono sdiff_subset).sub (continuousOn_const (c := φ ξ))).norm
    have hu₀_ne : u₀ ≠ ξ := fun heq ↦ hu₀K.2 (heq ▸ mem_ball_self hη)
    refine ⟨‖φ u₀ - φ ξ‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hu₀K.1 hξ hu₀_ne)),
      fun u hu hlt ↦ by_contra fun hnot ↦ ?_⟩
    have hmin_u : ‖φ u₀ - φ ξ‖ ≤ ‖φ u - φ ξ‖ :=
      isMinOn_iff.mp hu₀_min u ⟨hu, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩
    linarith

private lemma norm_unitCircleCurve_add_sub (θ₀ t : ℝ) :
    ‖unitCircleCurve (θ₀ + t) - unitCircleCurve θ₀‖ = 2 * |Real.sin (t / 2)| := by
  have hfac : unitCircleCurve (θ₀ + t) - unitCircleCurve θ₀ =
      unitCircleCurve θ₀ * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by
    rw [unitCircleCurve_apply, unitCircleCurve_apply, mul_comm Complex.I (t : ℂ), mul_sub,
      mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_unitCircleCurve, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]


private lemma slitPlane_sub_div_sub_of_notMem_segment {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ z.re ∈ Icc (-a) a)) :
    (z - (a : ℂ)) / (z - (-(a : ℂ))) ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  by_cases hzim : z.im = 0
  · left
    have hnot : ¬(z.re ∈ Icc (-a) a) := fun hmem ↦ hz ⟨hzim, hmem⟩
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzim]),
      show ((z.re : ℂ) - (a : ℂ)) / ((z.re : ℂ) - (-(a : ℂ))) =
        (((z.re - a) / (z.re + a) : ℝ) : ℂ) by push_cast; ring]
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    rcases lt_or_ge z.re (-a) with hlt | hge
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have : a < z.re := by by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
      exact div_pos (by linarith) (by linarith)
  · right
    have hden_ne : z - (-(a : ℂ)) ≠ 0 := fun heq ↦
      hzim (by have := congrArg Complex.im heq; simpa using this)
    have him_eq : ((z - (a : ℂ)) / (z - (-(a : ℂ)))).im =
        (2 * a * z.im) / Complex.normSq (z - (-(a : ℂ))) := by
      rw [Complex.div_im]
      simp only [sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
      rw [← sub_div]; congr 1; ring
    simp only [Set.mem_ofPred_eq, him_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hzim)
      (Complex.normSq_pos.mpr hden_ne).ne'

private lemma hasDerivAt_log_sub_div_sub {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ z.re ∈ Icc (-a) a)) :
    HasDerivAt (fun w : ℂ ↦ Complex.log ((w - (a : ℂ)) / (w - (-(a : ℂ)))))
      ((z - (a : ℂ))⁻¹ - (z - (-(a : ℂ)))⁻¹) z := by
  have hne_p : z - (a : ℂ) ≠ 0 := fun h ↦ hz
    ⟨by have hi := congrArg Complex.im h; simpa using hi,
     by
      have hr := congrArg Complex.re h
      simp only [sub_re, ofReal_re, zero_re, sub_eq_zero] at hr
      rw [hr]; exact ⟨by linarith, le_rfl⟩⟩
  have hne_m : z - (-(a : ℂ)) ≠ 0 := fun h ↦ hz
    ⟨by have hi := congrArg Complex.im h; simpa using hi,
     by
      have hr := congrArg Complex.re h
      simp only [sub_re, neg_re, ofReal_re, zero_re, sub_eq_zero] at hr
      rw [hr]; exact ⟨le_rfl, by linarith⟩⟩
  have hq :=
    ((hasDerivAt_id z).sub_const (a : ℂ)).div ((hasDerivAt_id z).sub_const (-(a : ℂ))) hne_m
  refine ((Complex.hasDerivAt_log
    (slitPlane_sub_div_sub_of_notMem_segment ha hz)).comp z hq).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hne_p, hne_m]

private lemma log_winding_upper_pt {a : ℝ} {A : ℂ} (hAim : 0 < A.im) :
    Complex.log ((A - (a : ℂ)) / (A - (-(a : ℂ)))) -
        Complex.log ((a : ℂ) - A) + Complex.log (A - (-(a : ℂ))) = Real.pi * Complex.I := by
  have him_p : 0 < (A - (a : ℂ)).im := by simpa using hAim
  have him_m : 0 < (A - (-(a : ℂ))).im := by simpa using hAim
  have hne_p : A - (a : ℂ) ≠ 0 := fun h ↦ by
    have hi := congrArg Complex.im h; simp at hi; linarith
  have hne_m : A - (-(a : ℂ)) ≠ 0 := fun h ↦ by
    have hi := congrArg Complex.im h; simp at hi; linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.log_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.mpr hne_p) (norm_ne_zero_iff.mpr hne_m),
      norm_sub_rev (a : ℂ) A]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [Complex.arg_div_of_im_pos him_p him_m, show (a : ℂ) - A = -(A - (a : ℂ)) by ring,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_p]
    ring

private lemma log_winding_lower_pt {a : ℝ} {B : ℂ} (hBim : B.im < 0) :
    -Complex.log ((B - (a : ℂ)) / (B - (-(a : ℂ)))) +
        Complex.log ((a : ℂ) - B) - Complex.log (B - (-(a : ℂ))) = Real.pi * Complex.I := by
  have him_p : (B - (a : ℂ)).im < 0 := by simpa using hBim
  have him_m : (B - (-(a : ℂ))).im < 0 := by simpa using hBim
  have hne_p : B - (a : ℂ) ≠ 0 := fun h ↦ by
    have hi := congrArg Complex.im h; simp at hi; linarith
  have hne_m : B - (-(a : ℂ)) ≠ 0 := fun h ↦ by
    have hi := congrArg Complex.im h; simp at hi; linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.mpr hne_p) (norm_ne_zero_iff.mpr hne_m),
      norm_sub_rev (a : ℂ) B]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.log_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [Complex.arg_div_of_im_neg him_p him_m, show (a : ℂ) - B = -(B - (a : ℂ)) by ring,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him_p]
    ring

private lemma integral_inv_sub_diff_of_wedge {γ_r : ℝ → ℂ} {η₁ a : ℝ}
    (ha : 0 < a) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < Real.pi)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ_r (deriv γ_r t) t) (hγ'_cont : Continuous (deriv γ_r))
    (hγ_closed : γ_r (-Real.pi) = γ_r Real.pi)
    (houter : ∀ t ∈ Icc (-Real.pi) (-η₁) ∪ Icc η₁ Real.pi,
      ¬((γ_r t).im = 0 ∧ (γ_r t).re ∈ Icc (-a) a))
    (hinner : ∀ t ∈ Icc (-η₁) η₁, |(γ_r t).re| < a)
    (hA_im : 0 < (γ_r (-η₁)).im) (hB_im : (γ_r η₁).im < 0) :
    (∫ t in (-Real.pi)..Real.pi, (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t) -
        (∫ t in (-Real.pi)..Real.pi, (γ_r t - (-(a : ℂ)))⁻¹ * deriv γ_r t) =
      2 * Real.pi * Complex.I := by
  have hγ_cont : Continuous γ_r := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hne_pt : ∀ (c : ℝ) (_ : |c| = a) (t : ℝ), t ∈ Icc (-Real.pi) Real.pi → γ_r t - (c : ℂ) ≠ 0 :=
    fun c hc t ht heq ↦ by
      by_cases hmem : t ∈ Icc (-η₁) η₁
      · have hre : (γ_r t).re = c := by
          have := congrArg Complex.re heq; simpa [sub_eq_zero] using this
        have := hinner t hmem; rw [hre, hc] at this; exact lt_irrefl a this
      · have ht_out : t ∈ Icc (-Real.pi) (-η₁) ∪ Icc η₁ Real.pi := by
          rcases lt_or_ge t (-η₁) with hlt | hge
          · exact Or.inl ⟨ht.1, hlt.le⟩
          · exact Or.inr ⟨by by_contra hlt; push Not at hlt; exact hmem ⟨hge, hlt.le⟩, ht.2⟩
        exact houter t ht_out ⟨by have := congrArg Complex.im heq; simpa using this, by
          have hre : (γ_r t).re = c := by
            have := congrArg Complex.re heq; simpa [sub_eq_zero] using this
          rw [hre]; exact abs_le.mp hc.le⟩
  have hint_pos : IntervalIntegrable (fun t ↦ (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t)
      volume (-Real.pi) Real.pi := (ContinuousOn.mul (ContinuousOn.inv₀
    (hγ_cont.continuousOn.sub continuousOn_const) fun t ht ↦ by
      rw [uIcc_of_le hpi_le] at ht; exact hne_pt a (abs_of_pos ha) t ht)
    hγ'_cont.continuousOn).intervalIntegrable
  have hint_neg : IntervalIntegrable (fun t ↦ (γ_r t - (-(a : ℂ)))⁻¹ * deriv γ_r t)
      volume (-Real.pi) Real.pi := (ContinuousOn.mul (ContinuousOn.inv₀
    (hγ_cont.continuousOn.sub continuousOn_const) fun t ht ↦ by
      rw [uIcc_of_le hpi_le] at ht
      simpa using hne_pt (-a) (by rw [abs_neg, abs_of_pos ha]) t ht)
    hγ'_cont.continuousOn).intervalIntegrable
  have hint_diff : IntervalIntegrable
      (fun t ↦ ((γ_r t - (a : ℂ))⁻¹ - (γ_r t - (-(a : ℂ)))⁻¹) * deriv γ_r t)
      volume (-Real.pi) Real.pi := by simpa [sub_mul] using hint_pos.sub hint_neg
  have hsub_uIcc : ∀ {x y : ℝ}, -Real.pi ≤ x → x ≤ y → y ≤ Real.pi →
      uIcc x y ⊆ uIcc (-Real.pi) Real.pi := fun hx _ hy ↦
    uIcc_subset_uIcc (by rw [uIcc_of_le hpi_le]; exact ⟨hx, by linarith⟩)
      (by rw [uIcc_of_le hpi_le]; exact ⟨by linarith, hy⟩)
  have hsub1 := hsub_uIcc (x := -Real.pi) (y := -η₁) le_rfl (by linarith) (by linarith)
  have hsub2 := hsub_uIcc (x := -η₁) (y := Real.pi) (by linarith) (by linarith) le_rfl
  have hsub3 := hsub_uIcc (x := -η₁) (y := η₁) (by linarith) (by linarith) (by linarith)
  have hsub4 := hsub_uIcc (x := η₁) (y := Real.pi) (by linarith) hη₁_lt.le le_rfl
  have hsplit_eq : (∫ t in (-Real.pi)..Real.pi, (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t) -
      (∫ t in (-Real.pi)..Real.pi, (γ_r t - (-(a : ℂ)))⁻¹ * deriv γ_r t) =
      (∫ t in (-Real.pi)..(-η₁),
        ((γ_r t - (a : ℂ))⁻¹ - (γ_r t - (-(a : ℂ)))⁻¹) * deriv γ_r t) +
      ((∫ t in (-η₁)..η₁, (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t) -
       (∫ t in (-η₁)..η₁, (γ_r t - (-(a : ℂ)))⁻¹ * deriv γ_r t)) +
      (∫ t in η₁..Real.pi, ((γ_r t - (a : ℂ))⁻¹ - (γ_r t - (-(a : ℂ)))⁻¹) * deriv γ_r t) := by
    rw [← intervalIntegral.integral_sub hint_pos hint_neg]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_diff.mono_set hsub1)
      (hint_diff.mono_set hsub2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_diff.mono_set hsub3)
      (hint_diff.mono_set hsub4)
    have hm := intervalIntegral.integral_sub (hint_pos.mono_set hsub3) (hint_neg.mono_set hsub3)
    simp_rw [show ∀ t, (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t - (γ_r t - (-(a : ℂ)))⁻¹ * deriv γ_r t =
      ((γ_r t - (a : ℂ))⁻¹ - (γ_r t - (-(a : ℂ)))⁻¹) * deriv γ_r t from fun _ ↦ by ring] at hm ⊢
    rw [← h1, ← h2, hm]; ring
  have hd_left := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := -η₁)
    (f := fun t ↦ Complex.log ((γ_r t - (a : ℂ)) / (γ_r t - (-(a : ℂ)))))
    (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact ((hasDerivAt_log_sub_div_sub ha (houter t (Or.inl ht))).scomp t
        (hγ_deriv t)).congr_deriv (by rw [smul_eq_mul, mul_comm]))
    (hint_diff.mono_set hsub1)
  have hd_right := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := η₁) (b := Real.pi)
    (f := fun t ↦ Complex.log ((γ_r t - (a : ℂ)) / (γ_r t - (-(a : ℂ)))))
    (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact ((hasDerivAt_log_sub_div_sub ha (houter t (Or.inr ht))).scomp t
        (hγ_deriv t)).congr_deriv (by rw [smul_eq_mul, mul_comm]))
    (hint_diff.mono_set hsub4)
  have hd_mid_pos := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -η₁) (b := η₁)
    (f := fun t ↦ Complex.log ((a : ℂ) - γ_r t)) (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have hre : 0 < ((a : ℂ) - γ_r t).re := by
        simp only [sub_re, ofReal_re]; linarith [(abs_lt.mp (hinner t ht)).2]
      exact ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).scomp t
        ((hγ_deriv t).const_sub (a : ℂ))).congr_deriv
          (show (-deriv γ_r t) • ((a : ℂ) - γ_r t)⁻¹ = (γ_r t - (a : ℂ))⁻¹ * deriv γ_r t by
            rw [smul_eq_mul, neg_mul, ← mul_neg, ← inv_neg, neg_sub, mul_comm]))
    (hint_pos.mono_set hsub3)
  have hd_mid_neg := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -η₁) (b := η₁)
    (f := fun t ↦ Complex.log (γ_r t - (-(a : ℂ)))) (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have hre : 0 < (γ_r t - (-(a : ℂ))).re := by
        simp only [sub_re, neg_re, ofReal_re]; linarith [(abs_lt.mp (hinner t ht)).1]
      exact ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).scomp t
        ((hγ_deriv t).sub_const _)).congr_deriv (by rw [smul_eq_mul, mul_comm]))
    (hint_neg.mono_set hsub3)
  rw [hsplit_eq, hd_left, hd_right, hd_mid_pos, hd_mid_neg, hγ_closed]
  linear_combination log_winding_upper_pt (a := a) hA_im + log_winding_lower_pt (a := a) hB_im

private lemma integral_inv_sub_eq_of_segment_disjoint {γ_r : ℝ → ℂ} {q₀ q₁ : ℂ}
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ_r (deriv γ_r t) t) (hγ'_cont : Continuous (deriv γ_r))
    (hγ_closed : γ_r (-Real.pi) = γ_r Real.pi)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-Real.pi) Real.pi,
      γ_r t ≠ (1 - (s : ℂ)) * q₀ + (s : ℂ) * q₁) :
    (∫ t in (-Real.pi)..Real.pi, (γ_r t - q₀)⁻¹ * deriv γ_r t) =
      (∫ t in (-Real.pi)..Real.pi, (γ_r t - q₁)⁻¹ * deriv γ_r t) := by
  have hγ_cont : Continuous γ_r := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  let c : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * q₀ + (s : ℂ) * q₁
  have hc_deriv : ∀ s : ℝ, HasDerivAt c (q₁ - q₀) s := fun s ↦ by
    rw [show c = fun u : ℝ ↦ q₀ + (u : ℂ) * (q₁ - q₀) by ext u; dsimp [c]; ring]
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (q₁ - q₀)).const_add q₀
  have hprod_ne : (Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨t₀, s₀⟩, hts₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hprod_ne
    ((hγ_cont.comp continuous_fst).sub
      ((by dsimp [c]; fun_prop : Continuous c).comp continuous_snd)).norm.continuousOn
  set m : ℝ := ‖γ_r t₀ - c s₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj s₀ hts₀.2 t₀ hts₀.1))
  obtain ⟨Md, hMd⟩ :=
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hγ'_cont.continuousOn
  let Md_pos : ℝ := max Md 0
  let δs : ℝ := m / (2 * (‖q₁ - q₀‖ + 1))
  have hδs_pos : 0 < δs := by positivity
  let F : ℝ → ℝ → ℂ := fun s t ↦ (γ_r t - c s)⁻¹ * deriv γ_r t
  let F' : ℝ → ℝ → ℂ := fun s t ↦ (q₁ - q₀) * (γ_r t - c s)⁻¹ ^ 2 * deriv γ_r t
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let G : ℝ → ℂ := fun s ↦ ∫ t in Ioc (-Real.pi) Real.pi, F s t
  have hG_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 s := fun s hs ↦ by
    have hlow : ∀ u ∈ ball s δs, ∀ t ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ ‖γ_r t - c u‖ :=
      fun u hu t ht ↦ by
        have h1 : m ≤ ‖γ_r t - c s‖ := isMinOn_iff.mp hmin (t, s) ⟨ht, hs⟩
        have h3 : ‖c u - c s‖ ≤ m / 2 := by
          rw [show c u - c s = ((u - s : ℝ) : ℂ) * (q₁ - q₀) by dsimp [c]; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have : |u - s| < δs := by simpa [Metric.mem_ball, Real.dist_eq] using hu
          have hden : ‖q₁ - q₀‖ + 1 ≠ 0 := by positivity
          exact (mul_le_mul this.le (by linarith : ‖q₁ - q₀‖ ≤ ‖q₁ - q₀‖ + 1)
            (norm_nonneg _) hδs_pos.le).trans_eq (by dsimp [δs]; field_simp [hden])
        have htri : ‖γ_r t - c s‖ ≤ ‖γ_r t - c u‖ + ‖c u - c s‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (γ_r t - c u) (c u - c s)
        linarith
    have hne_u : ∀ u ∈ ball s δs, ∀ t ∈ Icc (-Real.pi) Real.pi, γ_r t - c u ≠ 0 :=
      fun u hu t ht ↦ norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm_pos) (hlow u hu t ht))
    have hF_contOn : ∀ u ∈ ball s δs, ContinuousOn (F u) (Icc (-Real.pi) Real.pi) :=
      fun u hu ↦ ContinuousOn.mul (ContinuousOn.inv₀
        (hγ_cont.continuousOn.sub continuousOn_const) fun t ht ↦ hne_u u hu t ht)
        hγ'_cont.continuousOn
    have hF_meas : ∀ u ∈ ball s δs, AEStronglyMeasurable (F u) μ := fun u hu ↦
      ((hF_contOn u hu).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : Integrable (F s) μ :=
      (hF_contOn s (mem_ball_self hδs_pos)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hF'_contOn : ContinuousOn (F' s) (Icc (-Real.pi) Real.pi) :=
      (continuousOn_const.mul ((ContinuousOn.inv₀
        (hγ_cont.continuousOn.sub continuousOn_const)
        fun t ht ↦ hne_u s (mem_ball_self hδs_pos) t ht).pow 2)).mul hγ'_cont.continuousOn
    have hF'_meas : AEStronglyMeasurable (F' s) μ :=
      (hF'_contOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hderiv_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_ball.mem_nhds (mem_ball_self hδs_pos))
      (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδs_pos)) hF_meas)
      hF_int hF'_meas
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
        have hinv_le : ‖(γ_r t - c u)⁻¹‖ ≤ (m / 2)⁻¹ := by
          rw [norm_inv]; exact inv_anti₀ (half_pos hm_pos) (hlow u hu t (Ioc_subset_Icc_self ht))
        have hd_le : ‖deriv γ_r t‖ ≤ Md_pos :=
          (hMd t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
        change ‖F' u t‖ ≤ ‖q₁ - q₀‖ * (m / 2)⁻¹ ^ 2 * Md_pos
        dsimp [F']; rw [norm_mul, norm_mul, norm_pow]; gcongr)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
        refine (((hc_deriv u).const_sub (γ_r t)).inv
          (hne_u u hu t (Ioc_subset_Icc_self ht)) |>.mul_const (deriv γ_r t)).congr_deriv ?_
        dsimp [F']; simp only [div_eq_mul_inv, inv_pow]; ring)).2
    have hint_zero : ∫ t in Ioc (-Real.pi) Real.pi, F' s t = 0 := by
      rw [← intervalIntegral.integral_of_le hpi_le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
        (f := fun t ↦ -(q₁ - q₀) * (γ_r t - c s)⁻¹) (f' := F' s) (fun t ht ↦ by
          rw [uIcc_of_le hpi_le] at ht
          refine ((((hγ_deriv t).sub_const (c s)).inv
            (hne_u s (mem_ball_self hδs_pos) t ht)).const_mul (-(q₁ - q₀))).congr_deriv ?_
          dsimp [F']; simp only [div_eq_mul_inv, inv_pow]; ring)
        (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
            exact hF'_contOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [hftc, hγ_closed, sub_self]
    rwa [hint_zero] at hderiv_raw
  have hconst := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs ↦ (hG_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hG0 : G 0 = ∫ t in (-Real.pi)..Real.pi, (γ_r t - q₀)⁻¹ * deriv γ_r t := by
    rw [intervalIntegral.integral_of_le hpi_le]; simp [G, F, c]
  have hG1 : G 1 = ∫ t in (-Real.pi)..Real.pi, (γ_r t - q₁)⁻¹ * deriv γ_r t := by
    rw [intervalIntegral.integral_of_le hpi_le]; simp [G, F, c]
  rw [← hG0, ← hG1, hconst]

private lemma cauchyIntegral_shifted_levelCurve_eq {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {w₀ : ℂ} (hw₀ : w₀ ∈ unitDisc)
    {r : ℝ} (hr_gt : ‖w₀‖ < r) (hr1 : r < 1) (ζ uN : ℂ) (huN : uN ≠ 0) (θ₀ : ℝ) :
    ∫ t in (-Real.pi)..Real.pi,
      ((φ ((r : ℂ) * unitCircleCurve (θ₀ + t)) - ζ) / uN - (φ w₀ - ζ) / uN)⁻¹ *
        deriv (fun s : ℝ ↦ (φ ((r : ℂ) * unitCircleCurve (θ₀ + s)) - ζ) / uN) t =
      2 * Real.pi * Complex.I := by
  have hr0 : 0 ≤ r := (norm_nonneg w₀).trans hr_gt.le
  have hcurve_eq : ∀ s : ℝ,
      φ ((r : ℂ) * unitCircleCurve (θ₀ + s)) = conformalLevelCurve φ r (θ₀ + s) :=
    fun s ↦ by rw [conformalLevelCurve_apply, scaledCircleCurve_apply, unitCircleCurve_apply]
  have hderiv_eq : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ (φ ((r : ℂ) * unitCircleCurve (θ₀ + s)) - ζ) / uN) t =
        deriv (conformalLevelCurve φ r) (θ₀ + t) / uN := fun t ↦ by
    rw [show (fun s : ℝ ↦ (φ ((r : ℂ) * unitCircleCurve (θ₀ + s)) - ζ) / uN) =
      fun s : ℝ ↦ (conformalLevelCurve φ r (θ₀ + s) - ζ) / uN by ext s; rw [hcurve_eq s]]
    have h_at := hasDerivAt_conformalLevelCurve hφ.differentiableOn hr0 hr1 (θ₀ + t)
    simpa only [one_smul, Function.comp_def] using ((((h_at.congr_deriv h_at.deriv.symm).scomp t
      ((hasDerivAt_id t).const_add θ₀)).sub_const ζ).div_const uN).deriv
  have hcongr : ∫ t in (-Real.pi)..Real.pi,
      ((φ ((r : ℂ) * unitCircleCurve (θ₀ + t)) - ζ) / uN - (φ w₀ - ζ) / uN)⁻¹ *
        deriv (fun s : ℝ ↦ (φ ((r : ℂ) * unitCircleCurve (θ₀ + s)) - ζ) / uN) t =
      ∫ t in (-Real.pi)..Real.pi,
        (conformalLevelCurve φ r (θ₀ + t) - φ w₀)⁻¹ * deriv (conformalLevelCurve φ r) (θ₀ + t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [hcurve_eq t, hderiv_eq t, show (conformalLevelCurve φ r (θ₀ + t) - ζ) / uN -
        (φ w₀ - ζ) / uN = (conformalLevelCurve φ r (θ₀ + t) - φ w₀) / uN by ring, inv_div]
      field_simp [huN]
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun θ ↦ (conformalLevelCurve φ r θ - φ w₀)⁻¹ * deriv (conformalLevelCurve φ r) θ)
    θ₀ (a := -Real.pi) (b := Real.pi)
  rw [show θ₀ + -Real.pi = θ₀ - Real.pi by ring,
    show θ₀ + Real.pi = (θ₀ - Real.pi) + 2 * Real.pi by ring] at hcomp
  have hper_int : Function.Periodic
      (fun θ ↦ (conformalLevelCurve φ r θ - φ w₀)⁻¹ * deriv (conformalLevelCurve φ r) θ)
      (2 * Real.pi) := fun θ ↦ by
    have hd1 := (hasDerivAt_conformalLevelCurve hφ.differentiableOn hr0 hr1 (θ + 2 * Real.pi)).deriv
    have hd2 := (hasDerivAt_conformalLevelCurve hφ.differentiableOn hr0 hr1 θ).deriv
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only
    rw [conformalLevelCurve_apply, conformalLevelCurve_apply, hd1, hd2,
      deriv_scaledCircleCurve, deriv_scaledCircleCurve, scaledCircleCurve_apply,
      scaledCircleCurve_apply, hexp]
  rw [hcomp, hper_int.intervalIntegral_add_eq (θ₀ - Real.pi) 0, zero_add]
  have hlip : ∃ C : ℝ≥0, LipschitzOnWith C (conformalLevelCurve φ r) (Icc 0 (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun t ↦ deriv (scaledCircleCurve r) t) (Icc 0 (2 * Real.pi)) := by
      simp_rw [deriv_scaledCircleCurve]
      exact (by fun_prop : Continuous fun t : ℝ ↦
        (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I).continuousOn
    have h2 : ContinuousOn (fun t ↦ deriv φ (scaledCircleCurve r t)) (Icc 0 (2 * Real.pi)) :=
      (hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp
        (by rw [scaledCircleCurve_eq_circleMap]; exact continuous_circleMap 0 r :
          Continuous (scaledCircleCurve r)).continuousOn
        fun t _ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 t
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.mul h2)
    refine ⟨Real.toNNReal M, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
      (fun t _ ↦ (hasDerivAt_conformalLevelCurve hφ.differentiableOn hr0 hr1 t).hasDerivWithinAt)
      fun t ht ↦ by exact_mod_cast (hM t ht).trans (Real.le_coe_toNNReal M)⟩
  obtain ⟨C, hC⟩ := hlip
  have hcauchy := cauchyIntegral_conformalLevelCurve_eq hφ.injOn hφ.differentiableOn
    (fun _ hw ↦ hφ.deriv_ne_zero hw) hφ.image_eq (differentiableOn_const (1 : ℂ)) hw₀ hr_gt hr1
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le hC] at hcauchy
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (conformalLevelCurve φ r θ - φ w₀)⁻¹ * deriv (conformalLevelCurve φ r) θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (conformalLevelCurve φ r) θ • ((1 : ℂ) / (conformalLevelCurve φ r θ - φ w₀)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp only [smul_eq_mul, one_div, mul_comm]
  rw [hint_eq]
  have heq := congrArg (fun z : ℂ ↦ (2 * Real.pi * Complex.I) * z) hcauchy
  simp only [← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul, mul_one] at heq
  exact heq

private lemma radial_shift_approx {φ : ℂ → ℂ} {θ₀ : ℝ} {L uN : ℂ} {M r₀ : ℝ}
    (hL : L ≠ 0) (hM : 1 < M) (hr₀_pos : 0 < r₀)
    (h_rad : Tendsto (fun r : ℝ ↦
        ((φ ((r : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN) / ((1 - r : ℝ) : ℂ))
      (nhdsWithin 1 (Iio 1)) (𝓝 (‖L‖ : ℂ))) :
    ∃ t_rad ∈ Ioo (0 : ℝ) (1 / 4), ∀ t ∈ Ioo (0 : ℝ) t_rad,
      ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN -
          ((t * ‖L‖ : ℝ) : ℂ)‖ < (1 / (8 * M)) * (t * ‖L‖) ∧
        ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN‖ < r₀ ∧
        (1 / (2 * M)) *
            ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN‖ <
          ((φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN).re := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (h_rad (Metric.ball_mem_nhds (‖L‖ : ℂ) (by positivity : 0 < (1 / (8 * M)) * ‖L‖)))
  set t_rad : ℝ := min (min δ₁ (1 / 8)) (r₀ / (2 * ‖L‖))
  have ht_rad_pos : 0 < t_rad := lt_min (lt_min hδ₁_pos (by norm_num)) (by positivity)
  refine ⟨t_rad, ⟨ht_rad_pos, (min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (by norm_num))⟩, fun t ht ↦ ?_⟩
  have h_ball : 1 - t ∈ Metric.ball (1 : ℝ) δ₁ ∩ Iio 1 := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht.1]
    exact ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)), sub_lt_self 1 ht.1⟩
  have ht_div : ‖((φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN) /
      (t : ℂ) - (‖L‖ : ℂ)‖ < (1 / (8 * M)) * ‖L‖ := by
    simpa [Metric.mem_ball, dist_eq_norm, show 1 - (1 - t) = t by ring] using hδ₁ h_ball
  have hmul : ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN -
      ((t * ‖L‖ : ℝ) : ℂ)‖ < (1 / (8 * M)) * (t * ‖L‖) := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have h1 : (φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN -
        ((t * ‖L‖ : ℝ) : ℂ) = (t : ℂ) * (((φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) -
          φ (unitCircleCurve θ₀)) / uN) / (t : ℂ) - (‖L‖ : ℂ)) := by
      push_cast; field_simp [ht0]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    linarith [mul_lt_mul_of_pos_left ht_div ht.1]
  set q := (φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN
  have hnorm_le : ‖q‖ ≤ (1 + 1 / (8 * M)) * (t * ‖L‖) := by
    have htri : ‖q‖ ≤ ‖((t * ‖L‖ : ℝ) : ℂ)‖ + ‖q - ((t * ‖L‖ : ℝ) : ℂ)‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le ((t * ‖L‖ : ℝ) : ℂ) (q - ((t * ‖L‖ : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1.le hL_pos.le)] at htri
    linarith
  have hq_norm : ‖q‖ < r₀ := by
    have ht_le : t * ‖L‖ ≤ r₀ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * ‖L‖)).mp
        (ht.2.le.trans (min_le_right _ _))
      linarith
    have hcoeff : 1 + 1 / (8 * M) < 2 := by
      have : 1 / (8 * M) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    calc ‖q‖ ≤ (1 + 1 / (8 * M)) * (t * ‖L‖) := hnorm_le
      _ < 2 * (t * ‖L‖) := mul_lt_mul_of_pos_right hcoeff (mul_pos ht.1 hL_pos)
      _ ≤ 2 * (r₀ / 2) := mul_le_mul_of_nonneg_left ht_le zero_le_two
      _ = r₀ := by ring
  have hre_diff := (Complex.abs_re_le_norm _).trans_lt hmul
  simp only [sub_re, ofReal_re] at hre_diff
  have hpos : 0 < t * ‖L‖ := mul_pos ht.1 hL_pos
  have hre_gt : (1 / (2 * M)) * ‖q‖ < q.re := by
    have hq_lo : (1 - 1 / (8 * M)) * (t * ‖L‖) < q.re := by linarith [(abs_lt.mp hre_diff).1]
    have hcoeff1 : (1 / (2 * M)) * (1 + 1 / (8 * M)) < 7 / 8 := by
      have hm1 : 1 / (8 * M) < 1 / 8 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h2m : 1 / (2 * M) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      calc (1 / (2 * M)) * (1 + 1 / (8 * M))
          < (1 / 2) * (1 + 1 / 8) :=
            mul_lt_mul'' h2m (by linarith) (by positivity) (by positivity)
        _ < 7 / 8 := by norm_num
    have hm2 : 1 / (8 * M) < 1 / 8 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    calc (1 / (2 * M)) * ‖q‖
        ≤ (1 / (2 * M)) * ((1 + 1 / (8 * M)) * (t * ‖L‖)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ((1 / (2 * M)) * (1 + 1 / (8 * M))) * (t * ‖L‖) := by ring
      _ < (7 / 8) * (t * ‖L‖) := mul_lt_mul_of_pos_right hcoeff1 hpos
      _ < (1 - 1 / (8 * M)) * (t * ‖L‖) := mul_lt_mul_of_pos_right (by linarith) hpos
      _ < q.re := hq_lo
  exact ⟨hmul, hq_norm, hre_gt⟩

private lemma not_mem_neg_wedge_of_mem_Ω
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {θ₀ : ℝ} {L uN : ℂ} {ε η₀ r₀ : ℝ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0) (huN_norm : ‖uN‖ = 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < Real.pi)
    (hr₀_pos : 0 < r₀)
    (h_rad : Tendsto (fun r : ℝ ↦
        ((φ ((r : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN) / ((1 - r : ℝ) : ℂ))
      (nhdsWithin 1 (Iio 1)) (𝓝 (‖L‖ : ℂ)))
    (h_wedge : ∀ t ∈ Icc (-η₀) η₀,
      |((φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN).re| ≤
        ε * ‖(φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN‖)
    (h_im_pos : ∀ t ∈ Ico (-η₀) 0,
      0 < ((φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN).im)
    (h_im_neg : ∀ t ∈ Ioc 0 η₀,
      ((φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN).im < 0)
    (h_far : ∀ t ∈ Icc (-Real.pi) (-η₀) ∪ Icc η₀ Real.pi,
      r₀ ≤ ‖(φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz₀_ball : ‖z₀ - φ (unitCircleCurve θ₀)‖ < r₀) :
    -(ε * ‖z₀ - φ (unitCircleCurve θ₀)‖) ≤ ((z₀ - φ (unitCircleCurve θ₀)) / uN).re := by
  by_contra hneg; push Not at hneg
  set ξ : ℂ := unitCircleCurve θ₀; set ζ : ℂ := φ ξ
  let Φ : ℂ → ℂ := fun z ↦ (z - ζ) / uN
  have huN0 : uN ≠ 0 := norm_ne_zero_iff.mp (huN_norm ▸ one_ne_zero)
  have hΦ_norm : ∀ z : ℂ, ‖Φ z‖ = ‖z - ζ‖ := fun z ↦ by
    rw [show Φ z = (z - ζ) / uN from rfl, norm_div, huN_norm, div_one]
  have hΦ_cont : ContinuousOn (Φ ∘ φ) (closedBall (0 : ℂ) 1) :=
    (hφ.continuousOn_closedBall.sub continuousOn_const).div_const uN
  have hψ_cont : Continuous (fun t : ℝ ↦ Φ (φ (unitCircleCurve (θ₀ + t)))) :=
    hΦ_cont.comp_continuous (by simp_rw [unitCircleCurve_apply]; fun_prop)
      fun t ↦ by rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  obtain ⟨η₁', hη₁'_pos, hη₁'⟩ := Metric.tendsto_nhds_nhds.mp (by
    have h0 : Φ (φ (unitCircleCurve (θ₀ + 0))) = 0 := by simp [Φ, ξ, ζ]
    exact h0 ▸ hψ_cont.tendsto 0 :
    Tendsto (fun t : ℝ ↦ Φ (φ (unitCircleCurve (θ₀ + t)))) (𝓝 0) (𝓝 0)) (r₀ / 2) (half_pos hr₀_pos)
  set η₁ : ℝ := min η₀ (η₁' / 2)
  have hη₁_pos : 0 < η₁ := lt_min hη₀_pos (half_pos hη₁'_pos)
  have hη₁_le : η₁ ≤ η₀ := min_le_left _ _
  have hinner_norm : ∀ t ∈ Icc (-η₁) η₁, ‖Φ (φ (unitCircleCurve (θ₀ + t)))‖ < r₀ / 2 := fun t ht ↦
    by simpa [dist_zero_right] using hη₁' (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right η₀ (η₁' / 2)],
        by linarith [ht.2, min_le_right η₀ (η₁' / 2)]⟩)
  obtain ⟨t_rad, ht_rad_mem, ht_rad⟩ := radial_shift_approx hL (by norm_num : (1 : ℝ) < 2)
    (half_pos hr₀_pos) h_rad
  set r_star : ℝ := 1 - t_rad / 2
  obtain ⟨_, hq_star_norm, hq_star_re⟩ := ht_rad (t_rad / 2)
    ⟨half_pos ht_rad_mem.1, half_lt_self ht_rad_mem.1⟩
  set w_star : ℂ := (r_star : ℂ) * ξ
  set q_star : ℂ := Φ (φ w_star)
  have hw_star_mem : w_star ∈ unitDisc := by
    have hr_nn : 0 ≤ r_star := by dsimp [r_star]; linarith [ht_rad_mem.2]
    have hr_lt : r_star < 1 := by dsimp [r_star]; linarith [ht_rad_mem.1]
    rw [mem_unitDisc_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_nn, norm_unitCircleCurve, mul_one]
    exact hr_lt
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := (hφ.image_eq ▸ hz₀ : z₀ ∈ φ '' unitDisc)
  set a_seg : ℝ := r₀ / 4
  have ha_pos : 0 < a_seg := by positivity
  set p_pos : ℂ := (a_seg : ℂ); set p_neg : ℂ := -(a_seg : ℂ)
  let seg_pos : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * p_pos + (s : ℂ) * q_star
  let seg_neg : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * p_neg + (s : ℂ) * Φ z₀
  have hseg_norm_bound : ∀ (q₁ q₂ : ℂ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ‖(1 - (s : ℂ)) * q₁ + (s : ℂ) * q₂‖ ≤ (1 - s) * ‖q₁‖ + s * ‖q₂‖ := fun q₁ q₂ {s} hs ↦
    (norm_add_le ((1 - s : ℝ) • q₁) (s • q₂)).trans_eq'
      (by simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]) |>.trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
        Real.norm_of_nonneg hs.1])
  have hseg_disj_ψ : ∀ (q_fn : ℝ → ℂ), Continuous q_fn →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖q_fn s‖ < r₀ ∧ ε * ‖q_fn s‖ < |(q_fn s).re|) →
      ∃ δq > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-Real.pi) Real.pi,
        δq ≤ ‖Φ (φ (unitCircleCurve (θ₀ + t))) - q_fn s‖ := fun q_fn hqc hqf ↦ by
    have h_ne : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ s ∈ Icc (0 : ℝ) 1,
        Φ (φ (unitCircleCurve (θ₀ + t))) ≠ q_fn s := fun t ht s hs heq ↦ by
      obtain ⟨hq_norm, hq_re⟩ := hqf s hs
      have ht_mem : t ∈ Icc (-η₀) η₀ := by_contra fun hnot ↦ by
        have ht_far : t ∈ Icc (-Real.pi) (-η₀) ∪ Icc η₀ Real.pi := by
          rcases lt_or_ge t (-η₀) with hlt | hge
          · exact Or.inl ⟨ht.1, hlt.le⟩
          · exact Or.inr ⟨by by_contra hlt; push Not at hlt; exact hnot ⟨hge, hlt.le⟩, ht.2⟩
        have hge := h_far t ht_far
        rw [show (φ (unitCircleCurve (θ₀ + t)) - ζ) / uN = Φ (φ (unitCircleCurve (θ₀ + t)))
          from rfl, heq] at hge; linarith
      have hw_t := h_wedge t ht_mem
      rw [show (φ (unitCircleCurve (θ₀ + t)) - ζ) / uN = Φ (φ (unitCircleCurve (θ₀ + t)))
        from rfl, heq] at hw_t; linarith
    have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, left_mem_Icc.mpr zero_le_one⟩
    obtain ⟨⟨t₀, s₀⟩, hts₀, hmin⟩ :=
      ((isCompact_Icc (a := -Real.pi) (b := Real.pi)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
        ⟨((0 : ℝ), (0 : ℝ)), h0mem⟩
        ((hψ_cont.comp continuous_fst).sub (hqc.comp continuous_snd)).norm.continuousOn
    exact ⟨‖Φ (φ (unitCircleCurve (θ₀ + t₀))) - q_fn s₀‖,
      norm_pos_iff.mpr (sub_ne_zero.mpr (h_ne t₀ hts₀.1 s₀ hts₀.2)),
      fun s hs t ht ↦ isMinOn_iff.mp hmin (t, s) ⟨ht, hs⟩⟩
  obtain ⟨δ₁_pos, hδ₁_pos_gt, hδ₁_pos⟩ := hseg_disj_ψ seg_pos (by dsimp [seg_pos]; fun_prop)
    fun s hs ↦ by
      have hp_norm : ‖p_pos‖ = a_seg := by rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      have hns := hseg_norm_bound p_pos q_star hs
      have hnorm : ‖seg_pos s‖ < r₀ := by
        have ha_lt : a_seg < r₀ / 2 := by dsimp [a_seg]; linarith
        have h1 : (1 - s) * a_seg + s * ‖q_star‖ < (1 - s) * (r₀ / 2) + s * (r₀ / 2) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa using ha_lt
          · have h1' : (1 - s) * a_seg ≤ (1 - s) * (r₀ / 2) :=
              mul_le_mul_of_nonneg_left ha_lt.le (sub_nonneg.mpr hs.2)
            have h2' : s * ‖q_star‖ < s * (r₀ / 2) :=
              mul_lt_mul_of_pos_left hq_star_norm hs0
            linarith
        linarith [hp_norm ▸ hns]
      have hre : ε * ‖seg_pos s‖ < (seg_pos s).re := by
        have hp_re : (1 / 4 : ℝ) * ‖p_pos‖ < p_pos.re := by
          rw [hp_norm, Complex.ofReal_re]; linarith
        have hqs_re : (1 / 4 : ℝ) * ‖q_star‖ < q_star.re := by
          simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hq_star_re
        have h14_lt : (1 / 4 : ℝ) * ‖seg_pos s‖ < (seg_pos s).re := by
          have h1 : (1 / 4 : ℝ) * ((1 - s) * ‖p_pos‖ + s * ‖q_star‖) <
              (1 - s) * p_pos.re + s * q_star.re := by
            rcases eq_or_lt_of_le hs.1 with rfl | hs0
            · simpa using hp_re
            · have h1' : (1 - s) * ((1 / 4 : ℝ) * ‖p_pos‖) ≤ (1 - s) * p_pos.re :=
                mul_le_mul_of_nonneg_left hp_re.le (sub_nonneg.mpr hs.2)
              have h2' : s * ((1 / 4 : ℝ) * ‖q_star‖) < s * q_star.re :=
                mul_lt_mul_of_pos_left hqs_re hs0
              linarith
          have hre_eq : (seg_pos s).re = (1 - s) * p_pos.re + s * q_star.re := by
            dsimp [seg_pos]; simp
          have h14_norm : (1 / 4 : ℝ) * ‖seg_pos s‖ ≤
              (1 / 4 : ℝ) * ((1 - s) * ‖p_pos‖ + s * ‖q_star‖) :=
            mul_le_mul_of_nonneg_left hns (by norm_num)
          linarith
        exact (mul_le_mul_of_nonneg_right hε_lt.le (norm_nonneg _)).trans_lt h14_lt
      exact ⟨hnorm, by rwa [abs_of_pos (lt_of_le_of_lt (by positivity) hre)]⟩
  obtain ⟨δ₂_pos, hδ₂_pos_gt, hδ₂_pos⟩ := hseg_disj_ψ seg_neg (by dsimp [seg_neg]; fun_prop)
    fun s hs ↦ by
      have hp_norm : ‖p_neg‖ = a_seg := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      have hns := hseg_norm_bound p_neg (Φ z₀) hs
      have hnorm : ‖seg_neg s‖ < r₀ := by
        have ha_lt : a_seg < r₀ := by dsimp [a_seg]; linarith
        have hz_lt : ‖Φ z₀‖ < r₀ := by rw [hΦ_norm]; exact hz₀_ball
        have h1 : (1 - s) * a_seg + s * ‖Φ z₀‖ < (1 - s) * r₀ + s * r₀ := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa using ha_lt
          · have h1' : (1 - s) * a_seg ≤ (1 - s) * r₀ :=
              mul_le_mul_of_nonneg_left ha_lt.le (sub_nonneg.mpr hs.2)
            have h2' : s * ‖Φ z₀‖ < s * r₀ := mul_lt_mul_of_pos_left hz_lt hs0
            linarith
        linarith [hp_norm ▸ hns]
      have hre : (seg_neg s).re < -(ε * ‖seg_neg s‖) := by
        have hp_re : p_neg.re < -(ε * ‖p_neg‖) := by
          rw [hp_norm, Complex.neg_re, Complex.ofReal_re]; nlinarith [ha_pos, hε_lt]
        have hz_re : (Φ z₀).re < -(ε * ‖Φ z₀‖) := by
          simpa only [Φ, hΦ_norm] using hneg
        have hre_lt : (seg_neg s).re < -(ε * ((1 - s) * ‖p_neg‖ + s * ‖Φ z₀‖)) := by
          have hre_eq : (seg_neg s).re = (1 - s) * p_neg.re + s * (Φ z₀).re := by
            dsimp [seg_neg]; simp
          rw [hre_eq]
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa using hp_re
          · have h1 : (1 - s) * p_neg.re ≤ (1 - s) * -(ε * ‖p_neg‖) :=
              mul_le_mul_of_nonneg_left hp_re.le (sub_nonneg.mpr hs.2)
            have h2 : s * (Φ z₀).re < s * -(ε * ‖Φ z₀‖) :=
              mul_lt_mul_of_pos_left hz_re hs0
            linarith
        linarith [mul_le_mul_of_nonneg_left hns hε_pos.le]
      exact ⟨hnorm, by
        rw [abs_of_neg (lt_of_lt_of_le hre (neg_nonpos.mpr (by positivity)))]; linarith⟩
  let K_out : Set ℝ := Icc (-Real.pi) (-η₁) ∪ Icc η₁ Real.pi
  let S_seg : Set ℝ := Icc (-a_seg) a_seg
  have houter_ne : ∀ t ∈ K_out, ∀ x ∈ S_seg, Φ (φ (unitCircleCurve (θ₀ + t))) ≠ (x : ℂ) := by
    intro t ht x hx heq
    by_cases hfar : t ∈ Icc (-Real.pi) (-η₀) ∪ Icc η₀ Real.pi
    · have hge := h_far t hfar
      rw [show (φ (unitCircleCurve (θ₀ + t)) - ζ) / uN = Φ (φ (unitCircleCurve (θ₀ + t)))
        from rfl, heq, Complex.norm_real, Real.norm_eq_abs] at hge
      have hxa : |x| ≤ r₀ / 4 := abs_le.mpr hx
      linarith
    · have ht_mem : t ∈ Icc (-η₀) η₀ := by
        rcases ht with ⟨ht1, _⟩ | ⟨_, ht2⟩
        · exact ⟨by by_contra hlt; push Not at hlt; exact hfar (Or.inl ⟨ht1, hlt.le⟩),
            by linarith [hη₁_pos]⟩
        · exact ⟨by linarith [hη₁_pos],
            by by_contra hlt; push Not at hlt; exact hfar (Or.inr ⟨hlt.le, ht2⟩)⟩
      have ht_ne0 : t ≠ 0 := by
        rintro rfl; rcases ht with ⟨_, ht1⟩ | ⟨ht1, _⟩ <;> linarith [hη₁_pos]
      have hw_t := h_wedge t ht_mem
      rw [show (φ (unitCircleCurve (θ₀ + t)) - ζ) / uN = Φ (φ (unitCircleCurve (θ₀ + t)))
        from rfl, heq, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs] at hw_t
      have hx0 : x = 0 := by
        by_contra hxn
        have : 0 < |x| := abs_pos.mpr hxn
        nlinarith [hε_lt, hw_t]
      rw [hx0, Complex.ofReal_zero] at heq
      have hφ_eq : φ (unitCircleCurve (θ₀ + t)) = φ ξ := by
        have := congrArg (fun w ↦ ζ + uN * w) heq
        dsimp [Φ] at this; field_simp [huN0] at this; simpa [ζ] using this
      have huc_eq := hφ.injOn_closedBall (by rw [mem_closedBall_zero_iff, norm_unitCircleCurve])
        (by rw [mem_closedBall_zero_iff, norm_unitCircleCurve]) hφ_eq
      have hsin0 := norm_unitCircleCurve_add_sub θ₀ t
      rw [huc_eq, sub_self, norm_zero] at hsin0
      have hsin_gt := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < |t| / 2)
        (by have := abs_le.mpr ht_mem; linarith)
      have hsin_abs : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
        rcases lt_or_gt_of_ne ht_ne0 with hlt | hgt
        · rw [abs_of_neg hlt, show -t / 2 = -(t / 2) by ring, Real.sin_neg, abs_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht_mem.1]))]
        · rw [abs_of_pos hgt, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ht_mem.2]))]
      linarith
  have hKS_comp : IsCompact (K_out ×ˢ S_seg) :=
    (isCompact_Icc.union isCompact_Icc).prod isCompact_Icc
  have hKS_ne : (K_out ×ˢ S_seg).Nonempty :=
    ⟨(Real.pi, 0), Or.inr ⟨(hη₁_le.trans_lt hη₀_lt).le, le_rfl⟩, ⟨by linarith, ha_pos.le⟩⟩
  obtain ⟨⟨t₃, x₃⟩, htx₃, hmin₃⟩ := hKS_comp.exists_isMinOn hKS_ne
    ((hψ_cont.comp continuous_fst).sub
      (Complex.continuous_ofReal.comp continuous_snd)).norm.continuousOn
  set δ₃ : ℝ := ‖Φ (φ (unitCircleCurve (θ₀ + t₃))) - (x₃ : ℂ)‖
  have hδ₃_pos : 0 < δ₃ := norm_pos_iff.mpr (sub_ne_zero.mpr (houter_ne t₃ htx₃.1 x₃ htx₃.2))
  have hA_im_pos : 0 < (Φ (φ (unitCircleCurve (θ₀ + (-η₁))))).im := by
    simpa [Φ, ξ, ζ, sub_eq_add_neg] using h_im_pos (-η₁) ⟨neg_le_neg hη₁_le,
      neg_lt_zero.mpr hη₁_pos⟩
  have hB_im_neg : (Φ (φ (unitCircleCurve (θ₀ + η₁)))).im < 0 := by
    simpa [Φ, ξ, ζ] using h_im_neg η₁ ⟨hη₁_pos, hη₁_le⟩
  set δ_unif : ℝ := min (min δ₁_pos δ₂_pos) (min δ₃ (min (r₀ / 8)
    (min (Φ (φ (unitCircleCurve (θ₀ + (-η₁))))).im (-(Φ (φ (unitCircleCurve (θ₀ + η₁)))).im))))
  have hδ_unif_pos : 0 < δ_unif := lt_min (lt_min hδ₁_pos_gt hδ₂_pos_gt)
    (lt_min hδ₃_pos (lt_min (by positivity) (lt_min hA_im_pos (neg_pos.mpr hB_im_neg))))
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hΦ_cont) δ_unif hδ_unif_pos
  set r : ℝ := (1 + max (max ‖w₀‖ ‖w_star‖) (1 - δ_u / 2)) / 2
  have hmax_lt_1 : max (max ‖w₀‖ ‖w_star‖) (1 - δ_u / 2) < 1 :=
    max_lt (max_lt (mem_unitDisc_iff.mp hw₀_mem) (mem_unitDisc_iff.mp hw_star_mem)) (by linarith)
  have hr_gt_max : max (max ‖w₀‖ ‖w_star‖) (1 - δ_u / 2) < r := by dsimp [r]; linarith
  have hr_lt_1 : r < 1 := by dsimp [r]; linarith
  have hr_gt_w₀ : ‖w₀‖ < r := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hr_gt_max)
  have hr_gt_w_star : ‖w_star‖ < r :=
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hr_gt_max)
  have hr_pos : 0 < r := (norm_nonneg w₀).trans_lt hr_gt_w₀
  let γ_r : ℝ → ℂ := fun t ↦ Φ (φ ((r : ℂ) * unitCircleCurve (θ₀ + t)))
  have hγ_close : ∀ t : ℝ, ‖γ_r t - Φ (φ (unitCircleCurve (θ₀ + t)))‖ < δ_unif := fun t ↦ by
    have hd : dist ((r : ℂ) * unitCircleCurve (θ₀ + t)) (unitCircleCurve (θ₀ + t)) < δ_u := by
      rw [dist_eq_norm, show (r : ℂ) * unitCircleCurve (θ₀ + t) - unitCircleCurve (θ₀ + t) =
        ((r - 1 : ℝ) : ℂ) * unitCircleCurve (θ₀ + t) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt_1),
        norm_unitCircleCurve, mul_one, neg_sub]
      linarith [le_max_right (max ‖w₀‖ ‖w_star‖) (1 - δ_u / 2), hr_gt_max]
    have hx_cl : (r : ℂ) * unitCircleCurve (θ₀ + t) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        norm_unitCircleCurve, mul_one]
      exact hr_lt_1.le
    have hy_cl : unitCircleCurve (θ₀ + t) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
    simpa only [γ_r, dist_eq_norm, Function.comp_apply] using hδ_u _ hx_cl _ hy_cl hd
  let γ_r' : ℝ → ℂ := fun t ↦
    (deriv (scaledCircleCurve r) (θ₀ + t) * deriv φ (scaledCircleCurve r (θ₀ + t))) / uN
  have hγ_at : ∀ t : ℝ, HasDerivAt γ_r (γ_r' t) t := fun t ↦ by
    have h0 := hasDerivAt_conformalLevelCurve hφ.differentiableOn hr_pos.le hr_lt_1 (θ₀ + t)
    have h1 := h0.scomp t (show HasDerivAt (fun s : ℝ ↦ θ₀ + s) 1 t by
      simpa using (hasDerivAt_id t).const_add θ₀)
    simpa [γ_r, γ_r', Φ, conformalLevelCurve_apply, scaledCircleCurve_apply,
      unitCircleCurve_apply, smul_eq_mul, mul_one] using (h1.sub_const ζ).div_const uN
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_r (deriv γ_r t) t := fun t ↦
    (hγ_at t).congr_deriv (hγ_at t).deriv.symm
  have hγ'_cont : Continuous (deriv γ_r) := by
    rw [show deriv γ_r = γ_r' from funext fun t ↦ (hγ_at t).deriv]
    have hsc_d : Continuous (fun t : ℝ ↦ deriv (scaledCircleCurve r) (θ₀ + t)) := by
      simp_rw [deriv_scaledCircleCurve]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
          continuous_const))).mul continuous_const
    have hφ_d : Continuous (fun t : ℝ ↦ deriv φ (scaledCircleCurve r (θ₀ + t))) :=
      (hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp_continuous
        (by simp_rw [scaledCircleCurve_apply]; fun_prop)
        fun t ↦ scaledCircleCurve_mem_unitDisc hr_pos.le hr_lt_1 (θ₀ + t)
    exact (hsc_d.mul hφ_d).div_const uN
  have hγ_closed : γ_r (-Real.pi) = γ_r Real.pi := by
    dsimp [γ_r]; congr 3
    rw [show θ₀ + Real.pi = (θ₀ + -Real.pi) + 2 * Real.pi by ring, unitCircleCurve_apply,
      unitCircleCurve_apply, show (((θ₀ + -Real.pi) + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((θ₀ + -Real.pi : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h_eq_pos := integral_inv_sub_eq_of_segment_disjoint hγ_deriv hγ'_cont hγ_closed
    (q₀ := p_pos) (q₁ := q_star) fun s hs t ht heq ↦ by
      have h1 := hδ₁_pos s hs t ht; have h2 := hγ_close t
      have hle : δ_unif ≤ δ₁_pos := (min_le_left _ _).trans (min_le_left _ _)
      have htri : ‖Φ (φ (unitCircleCurve (θ₀ + t))) - seg_pos s‖ ≤
          ‖Φ (φ (unitCircleCurve (θ₀ + t))) - γ_r t‖ + ‖γ_r t - seg_pos s‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (Φ (φ (unitCircleCurve (θ₀ + t))) - γ_r t) (γ_r t - seg_pos s)
      rw [heq, sub_self, norm_zero, add_zero] at htri
      rw [norm_sub_rev, heq] at h2
      linarith
  have h_eq_neg := integral_inv_sub_eq_of_segment_disjoint hγ_deriv hγ'_cont hγ_closed
    (q₀ := p_neg) (q₁ := Φ z₀) fun s hs t ht heq ↦ by
      have h1 := hδ₂_pos s hs t ht; have h2 := hγ_close t
      have hle : δ_unif ≤ δ₂_pos := (min_le_left _ _).trans (min_le_right _ _)
      have htri : ‖Φ (φ (unitCircleCurve (θ₀ + t))) - seg_neg s‖ ≤
          ‖Φ (φ (unitCircleCurve (θ₀ + t))) - γ_r t‖ + ‖γ_r t - seg_neg s‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (Φ (φ (unitCircleCurve (θ₀ + t))) - γ_r t) (γ_r t - seg_neg s)
      rw [heq, sub_self, norm_zero, add_zero] at htri
      rw [norm_sub_rev, heq] at h2
      linarith
  have hδ_le3 : δ_unif ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_ler : δ_unif ≤ r₀ / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_leA : δ_unif ≤ (Φ (φ (unitCircleCurve (θ₀ + (-η₁))))).im :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_leB : δ_unif ≤ -(Φ (φ (unitCircleCurve (θ₀ + η₁)))).im :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdiff := integral_inv_sub_diff_of_wedge ha_pos hη₁_pos (hη₁_le.trans_lt hη₀_lt)
    hγ_deriv hγ'_cont hγ_closed
    (fun t ht ⟨him, hre⟩ ↦ by
      have h1 : δ₃ ≤ ‖Φ (φ (unitCircleCurve (θ₀ + t))) - ((γ_r t).re : ℂ)‖ :=
        isMinOn_iff.mp hmin₃ (t, (γ_r t).re) ⟨ht, hre⟩
      rw [show ((γ_r t).re : ℂ) = γ_r t from Complex.ext rfl (by simp [him]), norm_sub_rev] at h1
      linarith [hγ_close t])
    (fun t ht ↦ by
      have ha_eq : a_seg = r₀ / 4 := rfl
      have hw1 : |(Φ (φ (unitCircleCurve (θ₀ + t)))).re| ≤ ε * (r₀ / 2) :=
        (h_wedge t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
          (mul_le_mul_of_nonneg_left (hinner_norm t ht).le hε_pos.le)
      have hre1 : |(Φ (φ (unitCircleCurve (θ₀ + t)))).re| ≤ r₀ / 8 :=
        hw1.trans ((mul_le_mul_of_nonneg_right hε_lt.le (half_pos hr₀_pos).le).trans_eq (by ring))
      have h2 := (Complex.abs_re_le_norm (γ_r t - Φ (φ (unitCircleCurve (θ₀ + t))))).trans_lt
        (hγ_close t)
      have h4 : |(γ_r t).re| ≤ |(Φ (φ (unitCircleCurve (θ₀ + t)))).re| +
          |(γ_r t - Φ (φ (unitCircleCurve (θ₀ + t)))).re| := by
        rw [show (γ_r t).re = (Φ (φ (unitCircleCurve (θ₀ + t)))).re +
          (γ_r t - Φ (φ (unitCircleCurve (θ₀ + t)))).re by simp]
        exact abs_add_le _ _
      linarith [ha_eq, hre1, h2, hδ_ler, h4])
    (by
      have h1 := (Complex.abs_im_le_norm _).trans_lt (hγ_close (-η₁))
      simp only [sub_im] at h1; linarith [(abs_lt.mp h1).1])
    (by
      have h1 := (Complex.abs_im_le_norm _).trans_lt (hγ_close η₁)
      simp only [sub_im] at h1; linarith [(abs_lt.mp h1).2])
  have hzero : (∫ t in (-Real.pi)..Real.pi, (γ_r t - p_pos)⁻¹ * deriv γ_r t) -
      (∫ t in (-Real.pi)..Real.pi, (γ_r t - p_neg)⁻¹ * deriv γ_r t) = 0 := by
    rw [h_eq_pos, h_eq_neg, show q_star = (φ w_star - ζ) / uN from rfl,
      show Φ z₀ = (φ w₀ - ζ) / uN by simp [Φ, hw₀_eq]]
    simp_rw [γ_r, Φ]
    rw [cauchyIntegral_shifted_levelCurve_eq hφ hw_star_mem hr_gt_w_star hr_lt_1 ζ uN huN0 θ₀,
      cauchyIntegral_shifted_levelCurve_eq hφ hw₀_mem hr_gt_w₀ hr_lt_1 ζ uN huN0 θ₀, sub_self]
  rw [hzero] at hdiff; exact Complex.two_pi_I_ne_zero hdiff.symm

private lemma domainStolzCone_hyperbolic_witness
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {θ₀ : ℝ} {L uN : ℂ}
    {M r₀ t_rad α δ_hyp δ_pre : ℝ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0) (hM : 1 < M)
    (huN_norm : ‖uN‖ = 1) (hr₀_pos : 0 < r₀)
    (ht_rad_mem : t_rad ∈ Ioo (0 : ℝ) (1 / 4))
    (ht_rad : ∀ t ∈ Ioo (0 : ℝ) t_rad,
      ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN -
          ((t * ‖L‖ : ℝ) : ℂ)‖ < (1 / (8 * M)) * (t * ‖L‖) ∧
        ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN‖ < r₀ ∧
        (1 / (2 * M)) *
            ‖(φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN‖ <
          ((φ (((1 - t : ℝ) : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) / uN).re)
    (h_hyp_stolz : ∀ {ξ w : ℂ} {r : ℝ}, ξ ∈ sphere (0 : ℂ) 1 → r ∈ Ioo (0 : ℝ) 1 →
      w ∈ ball (0 : ℂ) 1 → TauCeti.hyperbolicDist w ((r : ℂ) * ξ) ≤ 17 * M →
      ‖w - ξ‖ < δ_hyp → w ∈ diskStolzAngle α 1 ξ)
    (h_pre : ∀ u ∈ closedBall (0 : ℂ) 1,
      ‖φ u - φ (unitCircleCurve θ₀)‖ < δ_pre → ‖u - unitCircleCurve θ₀‖ < δ_hyp)
    (h_C_pos_cone : ∀ z ∈ domainStolzCone Ω M (φ (unitCircleCurve θ₀)),
      ‖z - φ (unitCircleCurve θ₀)‖ < r₀ →
      (1 / (2 * M)) * ‖z - φ (unitCircleCurve θ₀)‖ < ((z - φ (unitCircleCurve θ₀)) / uN).re)
    (hV_sub_Ω : ∀ q : ℂ, ‖q‖ < r₀ → (1 / (4 * M)) * ‖q‖ < q.re →
      φ (unitCircleCurve θ₀) + uN * q ∈ Ω)
    {z : ℂ} (hz : z ∈ domainStolzCone Ω M (φ (unitCircleCurve θ₀)))
    (hzb : ‖z - φ (unitCircleCurve θ₀)‖ < min (r₀ / 2) (min (t_rad * ‖L‖) δ_pre)) :
    ∃ w ∈ diskStolzAngle α 1 (unitCircleCurve θ₀), φ w = z := by
  set ξ : ℂ := unitCircleCurve θ₀
  set ζ : ℂ := φ ξ
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve θ₀
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have huN0 : uN ≠ 0 := norm_ne_zero_iff.mp (huN_norm ▸ one_ne_zero)
  let Φ : ℂ → ℂ := fun q ↦ (q - ζ) / uN
  have hΦ_norm : ∀ q : ℂ, ‖Φ q‖ = ‖q - ζ‖ := fun q ↦ by
    rw [show Φ q = (q - ζ) / uN from rfl, norm_div, huN_norm, div_one]
  set ε : ℝ := 1 / (4 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 4 := by
    rw [show (1 / 4 : ℝ) = 1 / (4 * 1) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hζ_mem : ζ ∈ γ '' Icc a b := hφ.mapsTo_sphere (by rw [mem_sphere_zero_iff_norm, hξ_norm])
  have hζ_compl : ζ ∈ Ωᶜ := fun hmem ↦
    (disjoint_boundedComponent (γ '' Icc a b)).le_bot ⟨hφ.eq_boundedComponent ▸ hmem, hζ_mem⟩
  let V : Set ℂ := {q : ℂ | ‖q‖ < r₀ ∧ ε * ‖q‖ < q.re}
  let T : ℂ → ℂ := fun q ↦ ζ + uN * q
  have hV_sub : ∀ q ∈ V, T q ∈ Ω := fun q hq ↦ hV_sub_Ω q hq.1 hq.2
  set w : ℂ := Function.invFunOn φ unitDisc z
  have hz_img : z ∈ φ '' unitDisc := hφ.image_eq ▸ hz.1
  have hw_mem : w ∈ unitDisc := Function.invFunOn_mem hz_img
  have hw_eq : φ w = z := Function.invFunOn_eq hz_img
  have hw_ball : w ∈ ball (0 : ℂ) 1 := unitDisc_eq_ball ▸ hw_mem
  have hw_close : ‖w - ξ‖ < δ_hyp :=
    h_pre w (ball_subset_closedBall hw_ball)
      (hw_eq ▸ hzb.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set d : ℝ := ‖z - ζ‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hζ_compl (heq ▸ hz.1))
  have hd_r0 : d < r₀ / 2 := hzb.trans_le (min_le_left _ _)
  set t : ℝ := d / ‖L‖
  have ht_mem : t ∈ Ioo (0 : ℝ) t_rad := ⟨div_pos hd_pos hL_pos,
    (div_lt_iff₀ hL_pos).mpr (hzb.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have ht_normL : t * ‖L‖ = d := div_mul_cancel₀ d hL_pos.ne'
  set r_t : ℝ := 1 - t
  have hr_t_Ioo : r_t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht_mem.2, ht_rad_mem.2], by linarith [ht_mem.1]⟩
  set w_t : ℂ := (r_t : ℂ) * ξ
  set q_t : ℂ := Φ (φ w_t)
  set q_z : ℂ := Φ z
  obtain ⟨hqt_close, _, hqt_re⟩ := ht_rad t ht_mem
  rw [ht_normL] at hqt_close
  have hqt_norm_bounds : (7 / 8 : ℝ) * d ≤ ‖q_t‖ ∧ ‖q_t‖ ≤ (9 / 8 : ℝ) * d := by
    have hd_c : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    have h1m : (1 / (8 * M)) * d ≤ (1 / 8 : ℝ) * d := by
      have : 1 / (8 * M) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_right this hd_pos.le
    have h_up : ‖q_t‖ ≤ ‖(d : ℂ)‖ + ‖q_t - (d : ℂ)‖ := by
      simpa [add_sub_cancel] using norm_add_le (d : ℂ) (q_t - (d : ℂ))
    have h_lo := norm_sub_norm_le (d : ℂ) q_t
    rw [norm_sub_rev (d : ℂ) q_t] at h_lo
    exact ⟨by linarith, by linarith⟩
  have hqz_norm : ‖q_z‖ = d := hΦ_norm z
  have hqz_re : (1 / (2 * M)) * d < q_z.re :=
    h_C_pos_cone z hz (hd_r0.trans (half_lt_self hr₀_pos))
  have h2eps : 1 / (2 * M) = 2 * ε := by dsimp [ε]; field_simp; norm_num
  have hqt_slack : (7 / 8 : ℝ) * (ε * d) < q_t.re - ε * ‖q_t‖ := by
    have hq_2eps : 2 * (ε * ‖q_t‖) < q_t.re := by
      simpa only [h2eps, mul_assoc] using hqt_re
    have h78 : (7 / 8 : ℝ) * (ε * d) ≤ ε * ‖q_t‖ := by
      calc (7 / 8 : ℝ) * (ε * d) = ε * ((7 / 8 : ℝ) * d) := by ring
        _ ≤ ε * ‖q_t‖ := mul_le_mul_of_nonneg_left hqt_norm_bounds.1 hε_pos.le
    linarith
  have hqz_slack : (7 / 8 : ℝ) * (ε * d) < q_z.re - ε * ‖q_z‖ := by
    have hq_2eps : 2 * (ε * ‖q_z‖) < q_z.re := by
      simpa only [h2eps, hqz_norm, mul_assoc] using hqz_re
    have h78 : (7 / 8 : ℝ) * (ε * d) ≤ ε * ‖q_z‖ := by
      rw [hqz_norm]
      exact mul_le_of_le_one_left (mul_nonneg hε_pos.le hd_pos.le) (by norm_num)
    linarith
  let seg : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * q_t + (s : ℂ) * q_z
  let P : ℝ → ℂ := fun s ↦ T (seg s)
  have hP_ball : ∀ s ∈ Icc (0 : ℝ) 1, ball (seg s) ((1 / 2) * ε * d) ⊆ V := fun s hs q hq ↦ by
    have hq_dist : ‖q - seg s‖ < (1 / 2) * ε * d := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hseg_tri : ‖seg s‖ ≤ (1 - s) * ‖q_t‖ + s * ‖q_z‖ := by
      calc ‖seg s‖ = ‖(1 - s : ℝ) • q_t + s • q_z‖ := by
            simp [seg, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        _ ≤ ‖(1 - s : ℝ) • q_t‖ + ‖s • q_z‖ := norm_add_le _ _
        _ = (1 - s) * ‖q_t‖ + s * ‖q_z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
              Real.norm_of_nonneg hs.1]
    have hseg_norm : ‖seg s‖ ≤ (9 / 8 : ℝ) * d := by
      calc ‖seg s‖ ≤ (1 - s) * ‖q_t‖ + s * ‖q_z‖ := hseg_tri
        _ ≤ (1 - s) * ((9 / 8 : ℝ) * d) + s * ((9 / 8 : ℝ) * d) :=
            add_le_add (mul_le_mul_of_nonneg_left hqt_norm_bounds.2 (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left (by rw [hqz_norm]; linarith [hd_pos]) hs.1)
        _ = (9 / 8 : ℝ) * d := by ring
    have hseg_slack : (7 / 8 : ℝ) * (ε * d) < (seg s).re - ε * ‖seg s‖ := by
      have hre_s : (seg s).re = (1 - s) * q_t.re + s * q_z.re := by dsimp [seg]; simp
      have hnorm_s : ε * ‖seg s‖ ≤ (1 - s) * (ε * ‖q_t‖) + s * (ε * ‖q_z‖) :=
        (mul_le_mul_of_nonneg_left hseg_tri hε_pos.le).trans_eq (by ring)
      have hcomb : (7 / 8 : ℝ) * (ε * d) <
          (1 - s) * (q_t.re - ε * ‖q_t‖) + s * (q_z.re - ε * ‖q_z‖) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa using hqt_slack
        · have hs1 : s ≤ 1 := hs.2
          have hA : (1 - s) * ((7 / 8 : ℝ) * (ε * d)) ≤ (1 - s) * (q_t.re - ε * ‖q_t‖) :=
            mul_le_mul_of_nonneg_left hqt_slack.le (sub_nonneg.mpr hs1)
          have hB : s * ((7 / 8 : ℝ) * (ε * d)) < s * (q_z.re - ε * ‖q_z‖) :=
            mul_lt_mul_of_pos_left hqz_slack hs_pos
          linarith
      linarith
    have hq_norm_r0 : ‖q‖ < r₀ := by
      have h1 : ‖q‖ ≤ ‖seg s‖ + ‖q - seg s‖ := by
        simpa [add_sub_cancel] using norm_add_le (seg s) (q - seg s)
      have h2 : (1 / 2 : ℝ) * ε * d ≤ (1 / 8 : ℝ) * d :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hε_lt.le (by norm_num)).trans_eq (by norm_num)) hd_pos.le
      have h3 : (5 / 4 : ℝ) * d < r₀ := by
        have hlt_half : r₀ / 2 < r₀ := half_lt_self hr₀_pos
        linarith [hd_r0, hlt_half]
      linarith
    have hq_re_gt : ε * ‖q‖ < q.re := by
      have hre_q : (seg s).re - ‖q - seg s‖ ≤ q.re := by
        have h := (Complex.abs_re_le_norm (seg s - q)).trans_eq (norm_sub_rev (seg s) q)
        rw [sub_re] at h; linarith [(abs_le.mp h).2]
      have hnorm_q : ε * ‖q‖ ≤ ε * ‖seg s‖ + ε * ‖q - seg s‖ := by
        have h1 : ‖q‖ ≤ ‖seg s‖ + ‖q - seg s‖ := by
          simpa [add_sub_cancel] using norm_add_le (seg s) (q - seg s)
        exact (mul_le_mul_of_nonneg_left h1 hε_pos.le).trans_eq (by ring)
      have h1e : (1 + ε) * ((1 / 2 : ℝ) * ε * d) ≤ (5 / 8 : ℝ) * (ε * d) := by
        have h1p : 1 + ε ≤ 5 / 4 := by linarith
        have hnon : 0 ≤ (1 / 2 : ℝ) * (ε * d) :=
          mul_nonneg (by norm_num) (mul_nonneg hε_pos.le hd_pos.le)
        calc (1 + ε) * ((1 / 2 : ℝ) * ε * d) = (1 + ε) * ((1 / 2 : ℝ) * (ε * d)) := by ring
          _ ≤ (5 / 4 : ℝ) * ((1 / 2 : ℝ) * (ε * d)) := mul_le_mul_of_nonneg_right h1p hnon
          _ = (5 / 8 : ℝ) * (ε * d) := by ring
      have hq_sub' : ‖q - seg s‖ + ε * ‖q - seg s‖ < (5 / 8 : ℝ) * (ε * d) := by
        simpa [add_mul] using (mul_lt_mul_of_pos_left hq_dist (by linarith)).trans_le h1e
      linarith [mul_pos hε_pos hd_pos]
    exact ⟨hq_norm_r0, hq_re_gt⟩
  have hP_Ω : ∀ s ∈ Icc (0 : ℝ) 1, P s ∈ Ω := fun s hs ↦
    hV_sub (seg s) (hP_ball s hs (mem_ball_self (by positivity)))
  have hP_inf : ∀ s ∈ Icc (0 : ℝ) 1, (1 / 2) * ε * d ≤ infDist (P s) Ωᶜ := fun s hs ↦ by
    refine (Metric.le_infDist ⟨ζ, hζ_compl⟩).mpr fun y hy ↦ by_contra fun hlt ↦ ?_
    push Not at hlt
    have hΦy_ball : Φ y ∈ ball (seg s) ((1 / 2) * ε * d) := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖Φ y - seg s‖ = ‖(y - P s) / uN‖ := by
            dsimp [Φ, P, T]
            congr 1
            field_simp [huN0]
            ring
        _ = dist (P s) y := by rw [norm_div, huN_norm, div_one, dist_eq_norm, norm_sub_rev]
        _ < (1 / 2) * ε * d := hlt
    have hy_Ω : y ∈ Ω := by
      have := hV_sub (Φ y) (hP_ball s hs hΦy_ball)
      rwa [show T (Φ y) = y by dsimp [T, Φ]; field_simp [huN0]; ring] at this
    exact hy hy_Ω
  let u : ℝ → ℂ := fun s ↦ Function.invFunOn φ unitDisc (P s)
  let u' : ℝ → ℂ := fun s ↦ (uN * (q_z - q_t)) * (deriv φ (u s))⁻¹
  have hu_mem : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ unitDisc := fun s hs ↦
    Function.invFunOn_mem (show P s ∈ φ '' unitDisc from hφ.image_eq ▸ hP_Ω s hs)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) 1, φ (u s) = P s := fun s hs ↦
    Function.invFunOn_eq (show P s ∈ φ '' unitDisc from hφ.image_eq ▸ hP_Ω s hs)
  have hu_0 : u 0 = w_t := by
    have hP0 : P 0 = φ w_t := by dsimp [P, T, seg, q_t, Φ]; simp [mul_div_cancel₀ _ huN0]
    dsimp [u]; rw [hP0]
    exact hφ.injOn.leftInvOn_invFunOn (by
      rw [mem_unitDisc_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_t_Ioo.1.le, hξ_norm, mul_one]; exact hr_t_Ioo.2)
  have hu_1 : u 1 = w := by
    have hP1 : P 1 = z := by dsimp [P, T, seg, q_z, Φ]; simp [mul_div_cancel₀ _ huN0]
    dsimp [u]; rw [hP1]
  have hP_cont : Continuous P := by dsimp [P, T, seg]; fun_prop
  have hP_deriv : ∀ s : ℝ, HasDerivAt P (uN * (q_z - q_t)) s := fun s ↦ by
    rw [show P = fun r : ℝ ↦ (ζ + uN * q_t) + (r : ℂ) * (uN * (q_z - q_t)) by
      ext r; dsimp [P, T, seg]; ring]
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (uN * (q_z - q_t))).const_add (ζ +
      uN * q_t)
  have hu_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    have hinv := TauCeti.hasDerivAt_invFunOn hφ.differentiableOn isOpen_unitDisc hφ.injOn
      (hu_mem s hs_icc)
    rw [hu_eq s hs_icc] at hinv
    exact (hinv.scomp s (hP_deriv s)).congr_deriv (by rw [smul_eq_mul])
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    (DifferentiableOn.invFunOn hφ.differentiableOn isOpen_unitDisc hφ.injOn).continuousOn.comp
      hP_cont.continuousOn fun s hs ↦ hφ.image_eq.symm ▸ hP_Ω s hs
  have hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (ContinuousOn.inv₀
      ((hφ.differentiableOn.deriv isOpen_unitDisc).continuousOn.comp hu_cont
        fun s hs ↦ hu_mem s hs) fun s hs ↦ hφ.deriv_ne_zero (hu_mem s hs))
  have hdist_le : TauCeti.hyperbolicDist w w_t ≤ 17 * M := by
    rw [TauCeti.hyperbolicDist_comm, ← hu_0, ← hu_1]
    have hlen := TauCeti.hyperbolicDist_le_hyperbolicLength (a := 0) (b := 1)
      (by simpa [uIcc_of_le zero_le_one] using hu_cont)
      (by simpa [uIoo_of_le zero_le_one] using hu_deriv)
      (by simpa [uIcc_of_le zero_le_one] using hu'_cont)
      (by simpa [uIcc_of_le zero_le_one] using fun s hs ↦ mem_unitDisc_iff.mp (hu_mem s hs))
    rw [TauCeti.hyperbolicLength_eq_integral zero_le_one hu_deriv] at hlen
    refine hlen.trans ?_
    have hint_u : IntervalIntegrable (fun s ↦ ‖u' s‖ / (1 - ‖u s‖ ^ 2)) volume 0 1 :=
      TauCeti.intervalIntegrable_norm_div_one_sub_norm_sq (a := 0) (b := 1)
        (by simpa [uIcc_of_le zero_le_one] using hu_cont)
        (by simpa [uIcc_of_le zero_le_one] using hu'_cont)
        (by simpa [uIcc_of_le zero_le_one] using fun s hs ↦ mem_unitDisc_iff.mp (hu_mem s hs))
    have hpt_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖u' s‖ / (1 - ‖u s‖ ^ 2) ≤ 17 * M := fun s hs ↦ by
      have hus_lt : ‖u s‖ < 1 := mem_unitDisc_iff.mp (hu_mem s hs)
      have hden_pos : 0 < 1 - ‖u s‖ ^ 2 := by nlinarith [norm_nonneg (u s)]
      have hd_pos_φ : 0 < ‖deriv φ (u s)‖ := norm_pos_iff.mpr (hφ.deriv_ne_zero (hu_mem s hs))
      have hinf_ub := (infDist_bounds_of_isConformalJordanParametrization hφ
        (unitDisc_eq_ball ▸ hu_mem s hs)).2
      rw [hu_eq s hs] at hinf_ub
      have hinf_lb : (1 / 2) * ε * d ≤ (1 - ‖u s‖ ^ 2) * ‖deriv φ (u s)‖ :=
        (hP_inf s hs).trans hinf_ub
      have hnum_le : ‖uN * (q_z - q_t)‖ ≤ (17 / 8 : ℝ) * d := by
        rw [norm_mul, huN_norm, one_mul]
        exact (norm_sub_le q_z q_t).trans (by linarith [hqz_norm, hqt_norm_bounds.2])
      have hu'_eq : ‖u' s‖ / (1 - ‖u s‖ ^ 2) =
          ‖uN * (q_z - q_t)‖ / ((1 - ‖u s‖ ^ 2) * ‖deriv φ (u s)‖) := by
        dsimp [u']
        rw [norm_mul, norm_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hu'_eq]
      have hdiv_le : ‖uN * (q_z - q_t)‖ / ((1 - ‖u s‖ ^ 2) * ‖deriv φ (u s)‖) ≤
          ((17 / 8 : ℝ) * d) / ((1 / 2) * ε * d) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hinf_lb
      have hdiv_eq : ((17 / 8 : ℝ) * d) / ((1 / 2) * ε * d) = 17 * M := by
        dsimp [ε]; field_simp [hd_pos.ne']; norm_num
      exact hdiv_le.trans_eq hdiv_eq
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on zero_le_one hint_u intervalIntegrable_const hpt_le
  exact ⟨w, h_hyp_stolz (mem_sphere_zero_iff_norm.mpr hξ_norm) hr_t_Ioo hw_ball hdist_le hw_close,
    hw_eq⟩

/-- **Backward conformal Stolz-cone transfer**: if $\varphi$ maps $\mathbb{D}$ conformally
onto $\Omega$ with nonzero boundary angular tangent $\psi'(\theta_0) = i\xi L$ and nonzero
radial derivative $L$ at $\xi = e^{i\theta_0}$, then every domain Stolz cone
`PaperLib.SmirnovDomains.domainStolzCone Ω M (φ ξ)`
($M > 1$) is contained (near $\varphi(\xi)$) in the $\varphi$-image of a disc Stolz angle
`Complex.diskStolzAngle α ρ ξ`. -/
theorem exists_diskStolzAngle_of_domainStolzCone
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {θ₀ : ℝ} {L : ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0)
    (hψ_deriv : HasDerivAt (fun θ ↦ φ (unitCircleCurve θ)) (Complex.I * unitCircleCurve θ₀ * L) θ₀)
    (hφ_rad : Tendsto (fun r : ℝ ↦
      (φ ((r : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) /
        (((r : ℂ) - 1) * unitCircleCurve θ₀)) (nhdsWithin 1 (Iio 1)) (𝓝 L)) :
    ∀ M > 1, ∃ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ ρ > 0, ∃ δ > 0,
      ∀ z ∈ domainStolzCone Ω M (φ (unitCircleCurve θ₀)),
        ‖z - φ (unitCircleCurve θ₀)‖ < δ →
        ∃ w ∈ diskStolzAngle α ρ (unitCircleCurve θ₀), φ w = z := by
  intro M hM
  set ξ : ℂ := unitCircleCurve θ₀; set ζ : ℂ := φ ξ
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve θ₀
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  set uN : ℂ := -(ξ * L) / (‖L‖ : ℂ)
  have huN_norm : ‖uN‖ = 1 := by
    rw [norm_div, norm_neg, norm_mul, hξ_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hL_pos.le, div_self hL_pos.ne']
  have huN0 : uN ≠ 0 := norm_ne_zero_iff.mp (huN_norm ▸ one_ne_zero)
  let Φ : ℂ → ℂ := fun z ↦ (z - ζ) / uN
  have hΦ_norm : ∀ z : ℂ, ‖Φ z‖ = ‖z - ζ‖ := fun z ↦ by
    rw [show Φ z = (z - ζ) / uN from rfl, norm_div, huN_norm, div_one]
  set ε : ℝ := 1 / (4 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 4 := by
    rw [show (1 / 4 : ℝ) = 1 / (4 * 1) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hΦψ_deriv : HasDerivAt (fun θ ↦ Φ (φ (unitCircleCurve θ)))
      (-(Complex.I * (‖L‖ : ℂ))) θ₀ :=
    ((hψ_deriv.sub_const ζ).div_const uN).congr_deriv (by
      dsimp [uN]; field_simp [huN0, hξ0, hL, hL_pos.ne'])
  obtain ⟨η₀', hη₀'_pos, hη₀'⟩ := Metric.eventually_nhds_iff.mp
    ((hΦψ_deriv.isLittleO.bound (by positivity : 0 < (ε / 2) * ‖L‖)).mono fun θ hθ ↦ by
      simpa [Φ, ζ, ξ, Real.norm_eq_abs, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hθ)
  set η₀ : ℝ := min (η₀' / 2) (Real.pi / 2)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη₀'_pos) (half_pos Real.pi_pos)
  have hη₀_lt_pi : η₀ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hη₀_le1 : η₀ ≤ η₀' / 2 := min_le_left _ _
  have h_tay : ∀ t ∈ Icc (-η₀) η₀,
      ‖Φ (φ (unitCircleCurve (θ₀ + t))) - (-(t : ℂ) * Complex.I * (‖L‖ : ℂ))‖ ≤
        (ε / 2) * ‖L‖ * |t| := fun t ht ↦ by
    have hd : dist (θ₀ + t) θ₀ < η₀' := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ⟨by linarith [ht.1, hη₀_le1, hη₀'_pos], by linarith [ht.2, hη₀_le1, hη₀'_pos]⟩
    have h := hη₀' hd
    have heq1 : Φ (φ (unitCircleCurve (θ₀ + t))) - (-(t : ℂ) * Complex.I * (‖L‖ : ℂ)) =
        (φ (unitCircleCurve (θ₀ + t)) - φ (unitCircleCurve θ₀)) / uN +
          Complex.I * ((((θ₀ + t : ℝ) : ℂ) - (θ₀ : ℂ)) * (‖L‖ : ℂ)) := by
      dsimp [Φ, ζ, ξ]; push_cast; ring
    have heq2 : |(θ₀ + t) - θ₀| * (‖L‖ * (ε / 2)) = (ε / 2) * ‖L‖ * |t| := by
      rw [add_sub_cancel_left]; ring
    rw [heq1, ← heq2]
    exact h
  have h_wedge : ∀ t ∈ Icc (-η₀) η₀,
      |(Φ (φ (unitCircleCurve (θ₀ + t)))).re| ≤ ε * ‖Φ (φ (unitCircleCurve (θ₀ + t)))‖ :=
        fun t ht ↦ by
    have h1 := h_tay t ht
    have hre : |(Φ (φ (unitCircleCurve (θ₀ + t)))).re| ≤ (ε / 2) * ‖L‖ * |t| := by
      simpa [sub_re] using (Complex.abs_re_le_norm _).trans h1
    have him : (1 - ε / 2) * ‖L‖ * |t| ≤ ‖Φ (φ (unitCircleCurve (θ₀ + t)))‖ := by
      have him_diff : |(Φ (φ (unitCircleCurve (θ₀ + t)))).im - (-t * ‖L‖)| ≤
          (ε / 2) * ‖L‖ * |t| := by
        refine le_trans ?_ h1
        have heq : (Φ (φ (unitCircleCurve (θ₀ + t))) - (-(t : ℂ) * Complex.I * (‖L‖ : ℂ))).im =
            (Φ (φ (unitCircleCurve (θ₀ + t)))).im - (-t * ‖L‖) := by
          simp only [sub_im, neg_mul, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
            mul_zero, add_zero, zero_add, neg_im]
        rw [← heq]
        exact Complex.abs_im_le_norm _
      have hlin_abs : |-t * ‖L‖| = ‖L‖ * |t| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hL_pos.le, mul_comm]
      have h1_im : ‖L‖ * |t| - |(Φ (φ (unitCircleCurve (θ₀ + t)))).im| ≤
          (ε / 2) * ‖L‖ * |t| := by
        have hsub := (abs_abs_sub_abs_le_abs_sub (-t * ‖L‖)
          (Φ (φ (unitCircleCurve (θ₀ + t)))).im).trans
            (by simpa only [abs_sub_comm] using him_diff)
        rw [hlin_abs] at hsub
        linarith [(abs_le.mp hsub).2]
      have hnorm_ge : (1 - ε / 2) * ‖L‖ * |t| ≤
          |(Φ (φ (unitCircleCurve (θ₀ + t)))).im| := by linarith
      exact hnorm_ge.trans (Complex.abs_im_le_norm _)
    have hcoeff : ε / 2 ≤ ε * (1 - ε / 2) := by nlinarith [hε_pos, hε_lt]
    calc |(Φ (φ (unitCircleCurve (θ₀ + t)))).re|
        ≤ (ε / 2) * ‖L‖ * |t| := hre
      _ ≤ (ε * (1 - ε / 2)) * ‖L‖ * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hL_pos.le) (abs_nonneg t)
      _ = ε * ((1 - ε / 2) * ‖L‖ * |t|) := by ring
      _ ≤ ε * ‖Φ (φ (unitCircleCurve (θ₀ + t)))‖ := mul_le_mul_of_nonneg_left him hε_pos.le
  have h_im_pos : ∀ t ∈ Ico (-η₀) 0, 0 < (Φ (φ (unitCircleCurve (θ₀ + t)))).im := fun t ht ↦ by
    have h1 := (Complex.abs_im_le_norm _).trans (h_tay t ⟨ht.1, ht.2.le.trans hη₀_pos.le⟩)
    simp only [sub_im, neg_mul, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add, neg_im] at h1
    rw [abs_of_neg ht.2] at h1
    have hpos : 0 < (-t) * ‖L‖ := mul_pos (neg_pos.mpr ht.2) hL_pos
    have h1_lt : |(Φ (φ (unitCircleCurve (θ₀ + t)))).im + t * ‖L‖| < -t * ‖L‖ := by
      simpa [sub_neg_eq_add] using h1.trans_lt (by nlinarith [hε_lt])
    linarith [(abs_lt.mp h1_lt).1]
  have h_im_neg : ∀ t ∈ Ioc 0 η₀, (Φ (φ (unitCircleCurve (θ₀ + t)))).im < 0 := fun t ht ↦ by
    have h1 := (Complex.abs_im_le_norm _).trans
      (h_tay t ⟨(neg_lt_zero.mpr hη₀_pos).le.trans ht.1.le, ht.2⟩)
    simp only [sub_im, neg_mul, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add, neg_im] at h1
    rw [abs_of_pos ht.1] at h1
    have hpos : 0 < t * ‖L‖ := mul_pos ht.1 hL_pos
    have h1_lt : |(Φ (φ (unitCircleCurve (θ₀ + t)))).im + t * ‖L‖| < t * ‖L‖ := by
      simpa [sub_neg_eq_add] using h1.trans_lt (by nlinarith [hε_lt])
    linarith [(abs_lt.mp h1_lt).2]
  obtain ⟨r₀', hr₀'_pos, hr₀'⟩ := closedBall_preimage_ball_of_continuousOn_injOn
    hφ.continuousOn_closedBall hφ.injOn_closedBall
    (ξ := ξ) (by rw [mem_closedBall_zero_iff, hξ_norm])
    (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hη₀_pos) (by linarith)))
  set r₀ : ℝ := min r₀' (min (Φ (φ (unitCircleCurve (θ₀ + (-η₀))))).im
    (-(Φ (φ (unitCircleCurve (θ₀ + η₀)))).im))
  have hr₀_pos : 0 < r₀ := lt_min hr₀'_pos (lt_min
    (h_im_pos (-η₀) ⟨le_rfl, neg_lt_zero.mpr hη₀_pos⟩)
    (neg_pos.mpr (h_im_neg η₀ ⟨hη₀_pos, le_rfl⟩)))
  have h_far : ∀ t ∈ Icc (-Real.pi) (-η₀) ∪ Icc η₀ Real.pi,
      r₀ ≤ ‖Φ (φ (unitCircleCurve (θ₀ + t)))‖ := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have huc_close := hr₀' (unitCircleCurve (θ₀ + t))
      (by rw [mem_closedBall_zero_iff, norm_unitCircleCurve])
      ((hΦ_norm _ ▸ hlt).trans_le (min_le_left _ _))
    rw [norm_unitCircleCurve_add_sub θ₀ t] at huc_close
    have hsin_lt : Real.sin (|t| / 2) < Real.sin (η₀ / 2) := by
      rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · have : |Real.sin (t / 2)| = Real.sin (-t / 2) := by
          rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg, abs_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))]
        rw [abs_of_neg (by linarith)]; linarith
      · have : |Real.sin (t / 2)| = Real.sin (t / 2) :=
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        rw [abs_of_pos (by linarith)]; linarith
    have ht_le_pi : |t| ≤ Real.pi := by
      rcases ht with h | h <;> exact abs_le.mpr
        ⟨by linarith [h.1, h.2, hη₀_pos, hη₀_lt_pi], by linarith [h.1, h.2, hη₀_pos, hη₀_lt_pi]⟩
    have hlt_half : |t| / 2 < η₀ / 2 := (Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [Real.pi_pos, abs_nonneg t], by linarith⟩
      ⟨by linarith [Real.pi_pos, hη₀_pos], by linarith⟩).mp hsin_lt
    rcases ht with ⟨_, ht2⟩ | ⟨ht1, _⟩ <;> linarith [abs_lt.mp (by linarith : |t| < η₀)]
  have h_rad : Tendsto (fun r : ℝ ↦ (Φ (φ ((r : ℂ) * ξ))) / ((1 - r : ℝ) : ℂ))
      (nhdsWithin 1 (Iio 1)) (𝓝 (‖L‖ : ℂ)) := by
    have hconst_eq : L * (-(ξ / uN)) = (‖L‖ : ℂ) := by
      dsimp [uN]; field_simp [huN0, hξ0, hL, hL_pos.ne']
    refine (hconst_eq ▸ hφ_rad.mul_const (-(ξ / uN))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr1 : (r : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hr.2.ne)
    have hr1' : (1 : ℂ) - (r : ℂ) ≠ 0 := by
      intro h; exact hr1 (by linear_combination -h)
    dsimp [Φ]; push_cast; field_simp [huN0, hξ0, hr1, hr1']; ring
  have hζ_mem : ζ ∈ γ '' Icc a b := hφ.mapsTo_sphere (by rw [mem_sphere_zero_iff_norm, hξ_norm])
  have hζ_compl : ζ ∈ Ωᶜ := fun hz ↦
    (disjoint_boundedComponent (γ '' Icc a b)).le_bot ⟨hφ.eq_boundedComponent ▸ hz, hζ_mem⟩
  have h_C_pos_cone : ∀ z ∈ domainStolzCone Ω M ζ, ‖z - ζ‖ < r₀ →
      (1 / (2 * M)) * ‖z - ζ‖ < (Φ z).re := fun z hz hzb ↦ by
    have hz_ne : z ≠ ζ := fun heq ↦ hζ_compl (heq ▸ hz.1)
    have hz_pos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hr₀_le₁ : r₀ ≤ (Φ (φ (unitCircleCurve (θ₀ + (-η₀))))).im :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hr₀_le₂ : r₀ ≤ -(Φ (φ (unitCircleCurve (θ₀ + η₀)))).im :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hq_im_mem : (Φ z).im ∈ Icc (Φ (φ (unitCircleCurve (θ₀ + η₀)))).im
        (Φ (φ (unitCircleCurve (θ₀ + (-η₀))))).im := by
      have him_abs := (Complex.abs_im_le_norm (Φ z)).trans_lt (hΦ_norm z ▸ hzb)
      exact ⟨by linarith [(abs_lt.mp him_abs).1], by linarith [(abs_lt.mp him_abs).2]⟩
    have hψ_im_cont : Continuous (fun t : ℝ ↦ (Φ (φ (unitCircleCurve (θ₀ + t)))).im) :=
      Complex.continuous_im.comp ((hφ.continuousOn_closedBall.sub continuousOn_const).div_const uN
        |>.comp_continuous (by simp_rw [unitCircleCurve_apply]; fun_prop)
          fun t ↦ by rw [mem_closedBall_zero_iff, norm_unitCircleCurve])
    obtain ⟨t, ht_mem, ht_im⟩ := intermediate_value_Icc'
      (show -η₀ ≤ η₀ by linarith) hψ_im_cont.continuousOn hq_im_mem
    dsimp only at ht_im
    set p : ℂ := φ (unitCircleCurve (θ₀ + t))
    have hp_norm : ‖Φ p‖ ≤ (4 / 3 : ℝ) * ‖z - ζ‖ := by
      have h1 := h_wedge t ht_mem
      have h2 := Complex.norm_le_abs_re_add_abs_im (Φ p)
      have h3 : |(Φ p).im| ≤ ‖z - ζ‖ := by rw [ht_im, ← hΦ_norm z]; exact Complex.abs_im_le_norm _
      have h4 := mul_le_mul_of_nonneg_right hε_lt.le (norm_nonneg (Φ p))
      linarith
    have hp_compl : p ∈ Ωᶜ := by
      rw [hφ.eq_boundedComponent]
      exact fun hmem ↦ (disjoint_boundedComponent _).le_bot
        ⟨hmem, hφ.mapsTo_sphere (by rw [mem_sphere_zero_iff_norm, norm_unitCircleCurve])⟩
    have hinf_le : infDist z Ωᶜ ≤ |(Φ z).re| + (4 / 3 : ℝ) * ε * ‖z - ζ‖ := by
      have hdist : dist z p = |(Φ z).re - (Φ p).re| := by
        rw [dist_eq_norm, show ‖z - p‖ = ‖Φ z - Φ p‖ by
          rw [show Φ z - Φ p = (z - p) / uN by dsimp [Φ]; ring, norm_div, huN_norm, div_one],
          show Φ z - Φ p = (((Φ z).re - (Φ p).re : ℝ) : ℂ) by apply Complex.ext <;> simp [ht_im],
          Complex.norm_real, Real.norm_eq_abs]
      have h4 : |(Φ p).re| ≤ (4 / 3 : ℝ) * ε * ‖z - ζ‖ :=
        (h_wedge t ht_mem).trans (by nlinarith [mul_le_mul_of_nonneg_left hp_norm hε_pos.le])
      calc infDist z Ωᶜ ≤ dist z p := infDist_le_dist_of_mem hp_compl
        _ = |(Φ z).re - (Φ p).re| := hdist
        _ ≤ |(Φ z).re| + |(Φ p).re| := abs_sub _ _
        _ ≤ |(Φ z).re| + (4 / 3 : ℝ) * ε * ‖z - ζ‖ := by gcongr
    have hstolz := (mem_domainStolzCone_iff.mp hz).2
    have hM_eps : M * ((4 / 3 : ℝ) * ε) = 1 / 3 := by dsimp [ε]; field_simp
    have hM_abs : (2 / 3 : ℝ) * ‖z - ζ‖ < M * |(Φ z).re| := by
      nlinarith [mul_le_mul_of_nonneg_left hinf_le (by linarith : 0 ≤ M)]
    have hre_ge := not_mem_neg_wedge_of_mem_Ω hφ hL huN_norm hε_pos hε_lt hη₀_pos hη₀_lt_pi
      hr₀_pos h_rad h_wedge h_im_pos h_im_neg h_far hz.1 hzb
    by_contra hle; push Not at hle
    rcases le_or_gt 0 (Φ z).re with hnn | hneg
    · rw [abs_of_nonneg hnn] at hM_abs
      have hM2 : M * (1 / (2 * M)) = 1 / 2 := by field_simp
      have : M * (Φ z).re ≤ (1 / 2 : ℝ) * ‖z - ζ‖ := by
        have hm := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ M); nlinarith
      linarith
    · rw [abs_of_neg hneg] at hM_abs
      have : M * (-(Φ z).re) ≤ (1 / 4 : ℝ) * ‖z - ζ‖ := by
        have : -(Φ z).re ≤ ε * ‖z - ζ‖ := by linarith
        have hMe : M * ε = 1 / 4 := by dsimp [ε]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ M)]
      linarith
  let V : Set ℂ := {q : ℂ | ‖q‖ < r₀ ∧ ε * ‖q‖ < q.re}
  have hV_conv : Convex ℝ V := fun x hx y hy a b ha hb hab ↦ ⟨by
    have hna := (norm_add_le (a • x) (b • y)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith [hx.1, hy.1], by
    have htri := mul_le_mul_of_nonneg_left ((norm_add_le (a • x) (b • y)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) hε_pos.le
    rw [add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith [hx.2, hy.2]⟩
  have hV_disj_fr : Disjoint V (Φ '' frontier Ω) := by
    rw [Set.disjoint_left]; rintro q hq ⟨p, hp, rfl⟩
    have hp_sph : p ∈ φ '' sphere (0 : ℂ) 1 := by
      rw [hφ.frontier_eq] at hp; rcases hp with ⟨t, ht, rfl⟩
      obtain ⟨τ, -, -, -, -, hτ⟩ := hφ.2.2.2.2.2.2.2
      exact ⟨unitCircleCurve (τ t), by rw [mem_sphere_zero_iff_norm, norm_unitCircleCurve], hτ t ht⟩
    rcases hp_sph with ⟨u, hu, rfl⟩
    have hu_close : ‖u - ξ‖ < 2 * Real.sin (η₀ / 2) :=
      hr₀' u (sphere_subset_closedBall hu) ((hΦ_norm _ ▸ hq.1).trans_le (min_le_left _ _))
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    set w_u : ℂ := u / ξ; set s : ℝ := Complex.arg w_u
    have hw_u_norm : ‖w_u‖ = 1 := by rw [norm_div, hu_norm, hξ_norm, div_one]
    have hws_eq : Complex.exp ((s : ℂ) * Complex.I) = w_u := by
      simpa [s, hw_u_norm] using Complex.norm_mul_exp_arg_mul_I w_u
    have hu_eq' : u = unitCircleCurve (θ₀ + s) := by
      rw [unitCircleCurve_apply, show ((θ₀ + s : ℝ) : ℂ) * Complex.I =
        (θ₀ : ℂ) * Complex.I + (s : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
        ← unitCircleCurve_apply, hws_eq]
      exact (mul_div_cancel₀ u hξ0).symm
    have hs_sin : 2 * |Real.sin (s / 2)| < 2 * Real.sin (η₀ / 2) := by
      have hnd : ‖u - ξ‖ = ‖w_u - 1‖ := by
        rw [show u - ξ = ξ * (w_u - 1) by dsimp [w_u]; field_simp [hξ0], norm_mul, hξ_norm, one_mul]
      rwa [hnd, ← hws_eq, mul_comm (s : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at hu_close
    have hs_abs_le_pi : |s| ≤ Real.pi := Complex.abs_arg_le_pi w_u
    have hsin_abs : |Real.sin (s / 2)| = Real.sin (|s| / 2) := by
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [abs_of_nonneg hs0]))]
      · rw [abs_of_neg hs0, show s / 2 = -(-s / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [abs_of_neg hs0]))]
    have hs : |s| < η₀ := by
      have hlt_sin : Real.sin (|s| / 2) < Real.sin (η₀ / 2) := by linarith
      have hlt_half : |s| / 2 < η₀ / 2 := (Real.strictMonoOn_sin.lt_iff_lt
        ⟨by linarith [Real.pi_pos, abs_nonneg s], by linarith⟩
        ⟨by linarith [Real.pi_pos, hη₀_pos], by linarith [hη₀_lt_pi]⟩).mp hlt_sin
      linarith
    have hw_s := h_wedge s (abs_le.mp hs.le); rw [← hu_eq'] at hw_s
    linarith [hq.2, le_abs_self (Φ (φ u)).re]
  let T : ℂ → ℂ := fun q ↦ ζ + uN * q
  have hV_sub_Ω : ∀ q ∈ V, T q ∈ Ω := by
    have hT_cont : Continuous T := continuous_const.add (continuous_const.mul continuous_id)
    have hΩ_open : IsOpen Ω := hφ.eq_boundedComponent ▸
      isOpen_boundedComponent hφ.isRectifiableJordanCurve.isCompact_image.isClosed
    have hU_open : IsOpen (T ⁻¹' Ω) := hΩ_open.preimage hT_cont
    have hU'_open : IsOpen (T ⁻¹' (closure Ω)ᶜ) :=
      (isOpen_compl_iff.mpr isClosed_closure).preimage hT_cont
    have hUU'_disj : Disjoint (T ⁻¹' Ω) (T ⁻¹' (closure Ω)ᶜ) :=
      Set.disjoint_left.mpr fun q hq1 hq2 ↦ hq2 (subset_closure hq1)
    have hV_cov : V ⊆ (T ⁻¹' Ω) ∪ (T ⁻¹' (closure Ω)ᶜ) := by
      intro q hq; by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
      exact (Set.disjoint_left.mp hV_disj_fr hq)
        ⟨T q, ⟨hnot.2, by rw [hΩ_open.interior_eq]; exact hnot.1⟩,
          by dsimp [Φ, T]; field_simp [huN0]; ring⟩
    rcases hV_conv.isPreconnected.subset_or_subset hU_open hU'_open hUU'_disj hV_cov with
        hsub | hsub
    · exact fun q hq ↦ hsub hq
    · obtain ⟨t_rad0, ht_rad0_mem, ht_rad0⟩ := radial_shift_approx hL hM hr₀_pos h_rad
      set q0 : ℂ := Φ (φ (((1 - t_rad0 / 2 : ℝ) : ℂ) * ξ))
      obtain ⟨_, hq0_norm, hq0_re⟩ :=
        ht_rad0 (t_rad0 / 2) ⟨half_pos ht_rad0_mem.1, half_lt_self ht_rad0_mem.1⟩
      have hq0_V : q0 ∈ V := by
        have h_eps : ε ≤ 1 / (2 * M) := by dsimp [ε]; gcongr; norm_num
        exact ⟨hq0_norm, by nlinarith [norm_nonneg q0]⟩
      have hTq0_Ω : T q0 ∈ Ω := by
        rw [show T q0 = φ (((1 - t_rad0 / 2 : ℝ) : ℂ) * ξ) by
          dsimp [T, q0, Φ]; field_simp [huN0]; ring]
        refine hφ.image_eq ▸ ⟨_, ?_, rfl⟩
        rw [mem_unitDisc_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht_rad0_mem.2]), hξ_norm, mul_one]
        linarith [ht_rad0_mem.1]
      exact False.elim ((Set.disjoint_left.mp hUU'_disj) hTq0_Ω (hsub hq0_V))
  obtain ⟨t_rad, ht_rad_mem, ht_rad⟩ := radial_shift_approx hL hM hr₀_pos h_rad
  obtain ⟨α, hα, δ_hyp, hδ_hyp_pos, h_hyp_stolz⟩ :=
    diskStolzAngle_of_hyperbolicDist_le (C := 17 * M) (by positivity) zero_lt_one
  obtain ⟨δ_pre, hδ_pre_pos, h_pre⟩ := closedBall_preimage_ball_of_continuousOn_injOn
    hφ.continuousOn_closedBall hφ.injOn_closedBall
    (by rw [mem_closedBall_zero_iff, hξ_norm]) hδ_hyp_pos
  set δ : ℝ := min (r₀ / 2) (min (t_rad * ‖L‖) δ_pre)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr₀_pos) (lt_min (mul_pos ht_rad_mem.1 hL_pos) hδ_pre_pos)
  refine ⟨α, hα, 1, zero_lt_one, δ, hδ_pos, fun z hz hzb ↦
    domainStolzCone_hyperbolic_witness hφ hL hM huN_norm hr₀_pos ht_rad_mem ht_rad h_hyp_stolz
      h_pre h_C_pos_cone (fun q hq1 hq2 ↦ by simpa [V, T, ε, ζ, ξ] using hV_sub_Ω q ⟨hq1, hq2⟩)
      hz hzb⟩

/-- **Backward Nontangential Limit Transfer**: if $\varphi$ maps $\mathbb{D}$ conformally onto
$\Omega$ with nonzero boundary angular tangent $\psi'(\theta_0) = i\xi L$ and nonzero radial
derivative $L$ at $\xi = e^{i\theta_0}$, and $f \circ \varphi$ tends to $A$ inside every
`Complex.diskStolzAngle` at $\xi$, then $f$ has a nontangential limit $A$ at $\varphi(\xi)$
from $\Omega$. -/
theorem hasNontangentialLimitAt_of_tendsto_diskStolzAngle
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ f : ℂ → ℂ} {θ₀ : ℝ} {L A : ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0)
    (hψ_deriv : HasDerivAt (fun θ ↦ φ (unitCircleCurve θ)) (Complex.I * unitCircleCurve θ₀ * L) θ₀)
    (hφ_rad : Tendsto (fun r : ℝ ↦
      (φ ((r : ℂ) * unitCircleCurve θ₀) - φ (unitCircleCurve θ₀)) /
        (((r : ℂ) - 1) * unitCircleCurve θ₀)) (nhdsWithin 1 (Iio 1)) (𝓝 L))
    (hf_ang : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (f ∘ φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀)) (𝓝 A)) :
    HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ₀)) A := by
  rw [hasNontangentialLimitAt_iff]; intro M hM
  set ξ : ℂ := unitCircleCurve θ₀; set ζ : ℂ := φ ξ
  obtain ⟨α, hα, ρ, hρ, δ, hδ_pos, hmap⟩ :=
    exists_diskStolzAngle_of_domainStolzCone hφ hL hψ_deriv hφ_rad M hM
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_ang α hα ρ hρ) ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := closedBall_preimage_ball_of_continuousOn_injOn
    hφ.continuousOn_closedBall hφ.injOn_closedBall
    (by rw [mem_closedBall_zero_iff, norm_unitCircleCurve θ₀]) hη_pos
  refine ⟨min δ δ₁, lt_min hδ_pos hδ₁_pos, fun z hz hdz ↦ ?_⟩
  rw [dist_eq_norm] at hdz
  obtain ⟨w, hw_stolz, hw_eq⟩ := hmap z hz (hdz.trans_le (min_le_left _ _))
  have hw_dist : dist w ξ < η := by
    rw [dist_eq_norm]
    exact hδ₁ w (ball_subset_closedBall (mem_diskStolzAngle_iff.mp hw_stolz).1)
      (hw_eq ▸ hdz.trans_le (min_le_right _ _))
  exact hw_eq ▸ hη hw_stolz hw_dist

end BackwardConformalStolzTransfer

end PaperLib.SmirnovDomains
