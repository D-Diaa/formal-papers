/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import PaperLib.Analysis.Complex.SmirnovDomains.Caratheodory
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalArcLength
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalBoundaryAC
import PaperLib.Analysis.Complex.SmirnovDomains.ConformalStolz
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Privalov Boundary Uniqueness Theorem for Holomorphic Functions on the Unit Disc

This module proves Privalov's boundary uniqueness theorem under standard Lean axioms
(`PaperLib.SmirnovDomains.eqOn_zero_unitDisc_of_ae_angularLimit_zero`): if $g$ is holomorphic on
`PaperLib.SmirnovDomains.unitDisc`
and has angular limit $0$ inside every `Complex.diskStolzAngle` on a (not necessarily measurable)
set $E \subseteq \mathbb{R}$ with positive Lebesgue outer measure in $[0, 2\pi]$, then $g \equiv 0$
on `PaperLib.SmirnovDomains.unitDisc`.

## Main results

* `PaperLib.SmirnovDomains.eqOn_zero_unitDisc_of_ae_angularLimit_zero`: Privalov's
  nontangential uniqueness theorem on the open unit disc.

## References

* I. I. Privalov, *Randeigenschaften analytischer Funktionen*, 2nd ed., Berlin (1956).
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 6.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Polar Angle and Lipschitz Starlike Sawtooth Domain -/

section SawtoothDomain

private noncomputable def thetaOf (z : ℂ) : ℝ :=
  if z.arg < 0 then z.arg + 2 * Real.pi else z.arg

private lemma thetaOf_mem_Ico (z : ℂ) : thetaOf z ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp only [thetaOf]; split_ifs with h
  · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
  · exact ⟨not_lt.mp h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩

private lemma norm_mul_unitCircleCurve_thetaOf {z : ℂ} :
    (‖z‖ : ℂ) * unitCircleCurve (thetaOf z) = z := by
  dsimp only [thetaOf]; rw [unitCircleCurve_apply]; split_ifs
  · rw [show ((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z
  · exact Complex.norm_mul_exp_arg_mul_I z

private lemma thetaOf_mul_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    thetaOf ((r : ℂ) * z) = thetaOf z := by simp only [thetaOf, Complex.arg_real_mul z hr]

private lemma thetaOf_unitCircleCurve {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    thetaOf (unitCircleCurve θ) = θ := by
  dsimp only [thetaOf]; rw [unitCircleCurve_apply]
  rcases le_or_gt θ Real.pi with hle | hgt
  · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
      rw [Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hle]⟩
    rw [harg, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ.1)]
  · have harg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ - 2 * Real.pi := by
      rw [show (θ : ℂ) * Complex.I =
          ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [hgt], by linarith [hθ.2, Real.pi_pos]⟩
    rw [harg, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hθ.2]) h]; ring

private lemma thetaOf_eq_pi_add_arg_neg {z : ℂ} (hz : -z ∈ slitPlane) :
    thetaOf z = Real.pi + (-z).arg := by
  rw [Complex.mem_slitPlane_iff] at hz
  simp only [neg_re, neg_im, neg_pos, neg_ne_zero] at hz
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [thetaOf, ite_eq_left_iff.mpr fun h ↦ absurd (Complex.arg_neg_iff.mpr him) h,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him]; ring
  · have hre : z.re < 0 := hz.resolve_right (not_not.mpr him)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [thetaOf, hz_eq, Complex.arg_ofReal_of_neg hre, ← Complex.ofReal_neg,
      Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr hre.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr Real.pi_pos.le), add_zero]
  · have harg : 0 ≤ z.arg := not_lt.mp (mt Complex.arg_neg_iff.mp (not_lt.mpr him.le))
    rw [thetaOf, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr harg),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]; ring

private noncomputable def sawtoothRadius (K : Set ℝ) (δ_cap θ : ℝ) : ℝ :=
  1 - min δ_cap (4 * Metric.infDist θ K)

private noncomputable def sawtoothCurve (K : Set ℝ) (δ_cap θ : ℝ) : ℂ :=
  (sawtoothRadius K δ_cap θ : ℂ) * unitCircleCurve θ

private noncomputable def sawtoothDomain (K : Set ℝ) (δ_cap : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) (1 - δ_cap) ∪
    {z : ℂ | z ≠ 0 ∧ ‖z‖ < sawtoothRadius K δ_cap (thetaOf z)}

private lemma sawtoothRadius_le_one {K : Set ℝ} {δ_cap : ℝ} (hδ : 0 < δ_cap) (θ : ℝ) :
    sawtoothRadius K δ_cap θ ≤ 1 :=
  sub_le_self 1 (le_min hδ.le (mul_nonneg (by norm_num) Metric.infDist_nonneg))

private lemma one_sub_le_sawtoothRadius (K : Set ℝ) (δ_cap θ : ℝ) :
    1 - δ_cap ≤ sawtoothRadius K δ_cap θ :=
  sub_le_sub_left (min_le_left δ_cap (4 * Metric.infDist θ K)) 1

private lemma sawtoothRadius_pos {K : Set ℝ} {δ_cap : ℝ} (hδ1 : δ_cap ≤ 1 / 4) (θ : ℝ) :
    0 < sawtoothRadius K δ_cap θ := by linarith [one_sub_le_sawtoothRadius K δ_cap θ]

private lemma sawtoothRadius_eq_one_iff {K : Set ℝ} {δ_cap : ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hδ : 0 < δ_cap) (θ : ℝ) :
    sawtoothRadius K δ_cap θ = 1 ↔ θ ∈ K := by
  rw [sawtoothRadius, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun hmem ↦ by rw [Metric.infDist_zero_of_mem hmem, mul_zero,
    min_eq_right hδ.le]⟩
  cases min_cases δ_cap (4 * Metric.infDist θ K) with
  | inl h1 => exact absurd (h1.1 ▸ h) hδ.ne'
  | inr h2 => exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr (by linarith [h2.1])

private lemma sawtoothRadius_eq_const_of_le_or_ge {K : Set ℝ} {ε δ_cap θ : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε)) (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2)
    (hθ : θ ≤ ε / 2 ∨ 2 * Real.pi - ε / 2 ≤ θ) :
    sawtoothRadius K δ_cap θ = 1 - δ_cap := by
  have hinf : ε / 2 ≤ Metric.infDist θ K := (Metric.le_infDist hKne).mpr fun θ₀ hθ₀ ↦ by
    have hIcc := hKsub hθ₀; rw [Real.dist_eq]
    rcases hθ with h1 | h2
    · exact le_trans (by linarith [hIcc.1]) (neg_le_abs _)
    · exact le_trans (by linarith [hIcc.2]) (le_abs_self _)
  dsimp only [sawtoothRadius]; rw [min_eq_left (by linarith)]

private lemma lipschitzWith_sawtoothRadius (K : Set ℝ) (δ_cap : ℝ) :
    LipschitzWith 4 (sawtoothRadius K δ_cap) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hmin : ∀ a b : ℝ, |min δ_cap a - min δ_cap b| ≤ |a - b| := fun a b ↦ by
    cases min_cases δ_cap a <;> cases min_cases δ_cap b with
    | inl hb => rename_i ha; first
      | (rw [ha.1, hb.1, sub_self, abs_zero]; exact abs_nonneg _)
      | (rw [ha.1, hb.1, abs_of_nonpos (by linarith [ha.2])];
          exact le_trans (by linarith [hb.2]) (neg_le_abs _))
    | inr hb => rename_i ha; first
      | (rw [ha.1, hb.1, abs_of_nonneg (by linarith [hb.2])];
          exact le_trans (by linarith [ha.2]) (le_abs_self _))
      | rw [ha.1, hb.1]
  have hinf := (Metric.lipschitz_infDist_pt K).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hinf
  calc |sawtoothRadius K δ_cap x - sawtoothRadius K δ_cap y|
      = |min δ_cap (4 * Metric.infDist y K) - min δ_cap (4 * Metric.infDist x K)| := by
          rw [sawtoothRadius, sawtoothRadius]; congr 1; ring
    _ ≤ |4 * Metric.infDist y K - 4 * Metric.infDist x K| := hmin _ _
    _ = 4 * |Metric.infDist x K - Metric.infDist y K| := by
          rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 4 * |x - y| := mul_le_mul_of_nonneg_left hinf (by norm_num)

private lemma continuousOn_sawtoothRadius_thetaOf {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) :
    ContinuousOn (fun z : ℂ ↦ sawtoothRadius K δ_cap (thetaOf z)) {0}ᶜ := by
  intro z hz; refine ContinuousAt.continuousWithinAt ?_
  by_cases hneg : -z ∈ slitPlane
  · have heq : (fun w : ℂ ↦ sawtoothRadius K δ_cap (thetaOf w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ sawtoothRadius K δ_cap (Real.pi + (-w).arg) := by
      filter_upwards [(isOpen_slitPlane.preimage continuous_neg).mem_nhds hneg] with w hw
      rw [thetaOf_eq_pi_add_arg_neg hw]
    exact ((lipschitzWith_sawtoothRadius K δ_cap).continuous.continuousAt.comp
      (continuousAt_const.add
        ((Complex.continuousAt_arg hneg).comp continuous_neg.continuousAt))).congr heq.symm
  · rw [Complex.mem_slitPlane_iff] at hneg; push Not at hneg; simp only [neg_re, neg_im] at hneg
    have hz_im : z.im = 0 := by linarith [hneg.2]
    have hz_re : 0 < z.re :=
      lt_of_le_of_ne (by linarith [hneg.1]) (fun h0 ↦ hz (Complex.ext h0.symm hz_im))
    have harg0 : |z.arg| < ε / 2 := by
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz_im]),
        Complex.arg_ofReal_of_nonneg hz_re.le, abs_zero]; linarith
    have hopen : IsOpen (slitPlane ∩ Complex.arg ⁻¹' {r : ℝ | |r| < ε / 2}) :=
      continuousOn_arg.isOpen_inter_preimage isOpen_slitPlane (isOpen_Iio.preimage continuous_abs)
    have heq : (fun w : ℂ ↦ sawtoothRadius K δ_cap (thetaOf w)) =ᶠ[𝓝 z] fun _ ↦ 1 - δ_cap := by
      filter_upwards [hopen.mem_nhds ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hz_re), harg0⟩]
        with w ⟨_, hw_arg⟩
      refine sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε ?_
      rw [mem_preimage, mem_ofPred_eq, abs_lt] at hw_arg
      dsimp only [thetaOf]; split_ifs <;> [right; left] <;> linarith [hw_arg.1, hw_arg.2]
    exact continuousAt_const.congr heq.symm

private lemma isOpen_sawtoothDomain {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) :
    IsOpen (sawtoothDomain K δ_cap) := by
  refine Metric.isOpen_ball.union ?_
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖z‖ - sawtoothRadius K δ_cap (thetaOf z)) {0}ᶜ :=
    continuous_norm.continuousOn.sub (continuousOn_sawtoothRadius_thetaOf hKne hKsub hε hδε)
  have hset : {z : ℂ | z ≠ 0 ∧ ‖z‖ < sawtoothRadius K δ_cap (thetaOf z)} =
      {0}ᶜ ∩ (fun z : ℂ ↦ ‖z‖ - sawtoothRadius K δ_cap (thetaOf z)) ⁻¹' Iio 0 := by ext z; simp
  rw [hset]; exact hcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio

private lemma zero_mem_sawtoothDomain {K : Set ℝ} {δ_cap : ℝ} (hδ1 : δ_cap ≤ 1 / 4) :
    (0 : ℂ) ∈ sawtoothDomain K δ_cap := Or.inl (Metric.mem_ball_self (by linarith))

private lemma sawtoothDomain_subset_unitDisc {K : Set ℝ} {δ_cap : ℝ}
    (hδ : 0 < δ_cap) : sawtoothDomain K δ_cap ⊆ unitDisc := by
  rintro z (hz | ⟨_, hz⟩)
  · exact mem_unitDisc_iff.mpr ((mem_ball_zero_iff.mp hz).trans (by linarith))
  · exact mem_unitDisc_iff.mpr (hz.trans_le (sawtoothRadius_le_one hδ _))

private lemma closure_sawtoothDomain_eq {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ1 : δ_cap ≤ 1 / 4) :
    closure (sawtoothDomain K δ_cap) =
      {z : ℂ | z = 0 ∨ ‖z‖ ≤ sawtoothRadius K δ_cap (thetaOf z)} := by
  let C : Set ℂ := {z : ℂ | z = 0 ∨ ‖z‖ ≤ sawtoothRadius K δ_cap (thetaOf z)}
  have hW_sub : sawtoothDomain K δ_cap ⊆ C := by
    rintro z (hz | ⟨_, hz⟩)
    · by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr ((mem_ball_zero_iff.mp hz).le.trans (one_sub_le_sawtoothRadius _ _ _))
    · exact Or.inr hz.le
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff]
    have hcont : ContinuousOn (fun z : ℂ ↦ sawtoothRadius K δ_cap (thetaOf z) - ‖z‖) {0}ᶜ :=
      (continuousOn_sawtoothRadius_thetaOf hKne hKsub hε hδε).sub continuous_norm.continuousOn
    have hset : Cᶜ = {0}ᶜ ∩ (fun z : ℂ ↦ sawtoothRadius K δ_cap (thetaOf z) - ‖z‖) ⁻¹' Iio 0 := by
      ext z; simp [C, not_or, not_le]
    rw [hset]; exact hcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
  refine Subset.antisymm (closure_minimal hW_sub hC_closed) ?_
  rintro z (rfl | hz)
  · exact subset_closure (zero_mem_sawtoothDomain hδ1)
  · by_cases hz0 : z = 0
    · subst hz0; exact subset_closure (zero_mem_sawtoothDomain hδ1)
    · have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 z) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
          tendsto_const_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine Or.inr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') hz0, ?_⟩
      rw [thetaOf_mul_pos hr.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hz0) hr.2).trans_le hz

private lemma frontier_sawtoothDomain_eq {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ1 : δ_cap ≤ 1 / 4) :
    frontier (sawtoothDomain K δ_cap) = sawtoothCurve K δ_cap '' Icc (0 : ℝ) (2 * Real.pi) := by
  rw [frontier, (isOpen_sawtoothDomain hKne hKsub hε hδε).interior_eq,
    closure_sawtoothDomain_eq hKne hKsub hε hδε hδ1]
  ext z; constructor
  · rintro ⟨hz_cl, hz_nW⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hz_nW (h0 ▸ zero_mem_sawtoothDomain hδ1)
    have hle : ‖z‖ ≤ sawtoothRadius K δ_cap (thetaOf z) := hz_cl.resolve_left hz0
    have hnlt : ¬ (‖z‖ < sawtoothRadius K δ_cap (thetaOf z)) := fun h ↦ hz_nW (Or.inr ⟨hz0, h⟩)
    refine ⟨thetaOf z, Ico_subset_Icc_self (thetaOf_mem_Ico z), ?_⟩
    rw [sawtoothCurve, ← le_antisymm hle (not_lt.mp hnlt), norm_mul_unitCircleCurve_thetaOf]
  · rintro ⟨θ, hθ, rfl⟩
    have hr_pos : 0 < sawtoothRadius K δ_cap θ := sawtoothRadius_pos hδ1 θ
    have hnorm : ‖sawtoothCurve K δ_cap θ‖ = sawtoothRadius K δ_cap θ := by
      rw [sawtoothCurve, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        norm_unitCircleCurve, mul_one]
    have hr_eq : sawtoothRadius K δ_cap (thetaOf (sawtoothCurve K δ_cap θ)) =
        sawtoothRadius K δ_cap θ := by
      dsimp only [sawtoothCurve]; rw [thetaOf_mul_pos hr_pos]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · rw [unitCircleCurve_two_pi, ← unitCircleCurve_zero,
          thetaOf_unitCircleCurve ⟨le_rfl, Real.two_pi_pos⟩,
          sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inl (by linarith)),
          sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inr (by linarith))]
      · rw [thetaOf_unitCircleCurve ⟨hθ.1, hlt⟩]
    refine ⟨Or.inr (by rw [hnorm, hr_eq]), ?_⟩
    rintro (hz_ball | ⟨_, hz_lt⟩)
    · rw [mem_ball_zero_iff, hnorm] at hz_ball; linarith [one_sub_le_sawtoothRadius K δ_cap θ]
    · rw [hnorm, hr_eq] at hz_lt; exact lt_irrefl _ hz_lt

private lemma isPreconnected_compl_closure_sawtoothDomain {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) :
    IsPreconnected (closure (sawtoothDomain K δ_cap))ᶜ := by
  have hcl := closure_sawtoothDomain_eq hKne hKsub hε hδε hδ1
  let V : Set ℂ := (closure (sawtoothDomain K δ_cap))ᶜ
  have hV_iff : ∀ z : ℂ, z ∈ V ↔ z ≠ 0 ∧ sawtoothRadius K δ_cap (thetaOf z) < ‖z‖ := fun z ↦ by
    simp only [V, hcl, mem_compl_iff, mem_ofPred_eq, not_or, not_le]
  let U_out : Set ℂ := (closedBall (0 : ℂ) 1)ᶜ
  have hU_conn : IsPreconnected U_out := (TauCeti.isPathConnected_compl_closedBall
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    (0 : ℂ) 1).isConnected.isPreconnected
  have hU_sub_V : U_out ⊆ V := fun w hw ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    exact (hV_iff w).mpr ⟨fun h0 ↦ by simp [h0] at hw; linarith,
      (sawtoothRadius_le_one hδ _).trans_lt hw⟩
  have h2_mem : (2 : ℂ) ∈ U_out := by rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  let S : ℂ → Set ℂ := fun z ↦ U_out ∪ (fun t : ℝ ↦ (t : ℂ) * z) '' Ici 1
  have hS_sub : ∀ z ∈ V, S z ⊆ V := fun z hz ↦ union_subset hU_sub_V fun _ ⟨t, ht, htz⟩ ↦ by
    subst htz; rw [hV_iff] at hz ⊢
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hz.1, ?_⟩
    rw [thetaOf_mul_pos ht0, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact hz.2.trans_le (le_mul_of_one_le_left (norm_nonneg z) ht)
  have hS_pre : ∀ z ∈ V, IsPreconnected (S z) := fun z hz ↦ by
    have hz0 : z ≠ 0 := ((hV_iff z).mp hz).1
    have hray_pre : IsPreconnected ((fun t : ℝ ↦ (t : ℂ) * z) '' Ici 1) :=
      isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
    let t₀ : ℝ := 2 / ‖z‖ + 1
    have ht₀ : (1 : ℝ) ≤ t₀ := le_add_of_nonneg_left (by positivity)
    refine hU_conn.union' ⟨(t₀ : ℂ) * z, ?_, t₀, mem_Ici.mpr ht₀, rfl⟩ hray_pre
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht₀)]
    have hmul : t₀ * ‖z‖ = 2 + ‖z‖ := by dsimp [t₀]; field_simp [(norm_pos_iff.mpr hz0).ne']
    linarith [norm_nonneg z]
  have hV_eq : V = ⋃₀ (S '' V) := Subset.antisymm
    (fun z hz ↦ mem_sUnion.mpr ⟨S z, mem_image_of_mem S hz, Or.inr ⟨1, le_rfl, by simp⟩⟩)
    (sUnion_subset (forall_mem_image.mpr hS_sub))
  rw [show (closure (sawtoothDomain K δ_cap))ᶜ = V from rfl, hV_eq]
  exact isPreconnected_sUnion (2 : ℂ) (S '' V) (by rintro _ ⟨_, _, rfl⟩; exact Or.inl h2_mem)
    (by rintro _ ⟨z, hz, rfl⟩; exact hS_pre z hz)

private lemma lipschitzWith_sawtoothCurve {K : Set ℝ} {δ_cap : ℝ}
    (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) : LipschitzWith 5 (sawtoothCurve K δ_cap) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat]
  have h1 : ‖(sawtoothRadius K δ_cap x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sawtoothRadius_pos hδ1 x).le]
    exact sawtoothRadius_le_one hδ x
  have h2 : ‖unitCircleCurve x - unitCircleCurve y‖ ≤ |x - y| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
      lipschitzWith_unitCircleCurve.dist_le_mul x y
  have h3 : |sawtoothRadius K δ_cap x - sawtoothRadius K δ_cap y| ≤ 4 * |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using
      (lipschitzWith_sawtoothRadius K δ_cap).dist_le_mul x y
  have hid : sawtoothCurve K δ_cap x - sawtoothCurve K δ_cap y =
      (sawtoothRadius K δ_cap x : ℂ) * (unitCircleCurve x - unitCircleCurve y) +
      ((sawtoothRadius K δ_cap x - sawtoothRadius K δ_cap y : ℝ) : ℂ) * unitCircleCurve y := by
    dsimp only [sawtoothCurve]; push_cast; ring
  calc ‖sawtoothCurve K δ_cap x - sawtoothCurve K δ_cap y‖
      ≤ ‖(sawtoothRadius K δ_cap x : ℂ)‖ * ‖unitCircleCurve x - unitCircleCurve y‖ +
          |sawtoothRadius K δ_cap x - sawtoothRadius K δ_cap y| * ‖unitCircleCurve y‖ := by
        rw [hid]; refine (norm_add_le _ _).trans_eq ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * |x - y| + 4 * |x - y| * 1 := by
        rw [norm_unitCircleCurve]
        exact add_le_add (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right h3 zero_le_one)
    _ = 5 * |x - y| := by ring

private lemma isRectifiableJordanCurve_sawtoothCurve {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) :
    IsRectifiableJordanCurve (sawtoothCurve K δ_cap) 0 (2 * Real.pi) := by
  have hrect := isRectifiablePath_of_lipschitzOnWith Real.two_pi_pos
    ((lipschitzWith_sawtoothCurve (K := K) hδ hδ1).lipschitzOnWith (s := Icc 0 (2 * Real.pi)))
  refine ⟨⟨Real.two_pi_pos, hrect.continuousOn, ?_, ?_⟩, hrect⟩
  · dsimp only [sawtoothCurve]
    rw [unitCircleCurve_zero, unitCircleCurve_two_pi,
      sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inl (by linarith)),
      sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inr (by linarith))]
  · intro s hs t ht heq
    have hnorm : ‖sawtoothCurve K δ_cap s‖ = ‖sawtoothCurve K δ_cap t‖ := congrArg norm heq
    dsimp only [sawtoothCurve] at hnorm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sawtoothRadius_pos hδ1 s).le,
      norm_unitCircleCurve, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sawtoothRadius_pos hδ1 t).le, norm_unitCircleCurve, mul_one] at hnorm
    rw [hnorm] at heq
    exact isRectifiableJordanCurve_unitCircleCurve.isJordanCurveParam.injOn hs ht
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sawtoothRadius_pos hδ1 t).ne') heq)

private lemma ae_hasDerivAt_sawtoothCurve (K : Set ℝ) (δ_cap : ℝ) :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ Ioo (0 : ℝ) (2 * Real.pi) →
      DifferentiableAt ℝ (sawtoothRadius K δ_cap) θ ∧
      HasDerivAt (sawtoothCurve K δ_cap)
        ((((deriv (sawtoothRadius K δ_cap) θ : ℝ) : ℂ) +
          (sawtoothRadius K δ_cap θ : ℂ) * Complex.I) * unitCircleCurve θ) θ := by
  have hAC : AbsolutelyContinuousOnInterval (sawtoothRadius K δ_cap) 0 (2 * Real.pi) :=
    ((lipschitzWith_sawtoothRadius K δ_cap).lipschitzOnWith
      (s := uIcc 0 (2 * Real.pi))).absolutelyContinuousOnInterval
  filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with θ hdiff hmem
  have hd : DifferentiableAt ℝ (sawtoothRadius K δ_cap) θ :=
    hdiff (by rw [uIcc_of_le Real.two_pi_pos.le]; exact Ioo_subset_Icc_self hmem)
  exact ⟨hd, (hd.hasDerivAt.ofReal_comp.mul (hasDerivAt_unitCircleCurve θ)).congr_deriv (by ring)⟩

private lemma contourIntegral_sawtoothCurve_inv_eq {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) :
    contourIntegral (sawtoothCurve K δ_cap) 0 (2 * Real.pi) (fun z ↦ (z - 0)⁻¹) =
      2 * Real.pi * Complex.I := by
  have hlip : LipschitzOnWith 5 (sawtoothCurve K δ_cap) (Icc 0 (2 * Real.pi)) :=
    (lipschitzWith_sawtoothCurve hδ hδ1).lipschitzOnWith
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le hlip]
  have hAC : AbsolutelyContinuousOnInterval (sawtoothRadius K δ_cap) 0 (2 * Real.pi) :=
    ((lipschitzWith_sawtoothRadius K δ_cap).lipschitzOnWith
      (s := uIcc 0 (2 * Real.pi))).absolutelyContinuousOnInterval
  have hV : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) →
      HasDerivAt (sawtoothRadius K δ_cap) (deriv (sawtoothRadius K δ_cap) θ) θ := by
    filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with θ hdiff hmem
    exact (hdiff (uIoc_subset_uIcc hmem)).hasDerivAt
  have h0 : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), sawtoothRadius K δ_cap θ ≠ 0 :=
    fun θ _ ↦ (sawtoothRadius_pos hδ1 θ).ne'
  have hint_real := hAC.intervalIntegrable_div_of_ae_hasDerivAt h0 hV
  have hint_complex : IntervalIntegrable
      (fun θ ↦ ((deriv (sawtoothRadius K δ_cap) θ / sawtoothRadius K δ_cap θ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    ⟨Complex.ofRealCLM.integrable_comp hint_real.1, Complex.ofRealCLM.integrable_comp hint_real.2⟩
  have hint_eq_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (sawtoothRadius K δ_cap) θ / sawtoothRadius K δ_cap θ = 0 := by
    rw [hAC.integral_div_eq_log_sub_log h0 hV,
      sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inr (by linarith [hε])),
      sawtoothRadius_eq_const_of_le_or_ge hKne hKsub hε hδε (Or.inl (by linarith [hε])), sub_self]
  have hae_integrand : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) →
      (deriv (sawtoothCurve K δ_cap) θ) • (sawtoothCurve K δ_cap θ - 0)⁻¹ =
        ((deriv (sawtoothRadius K δ_cap) θ / sawtoothRadius K δ_cap θ : ℝ) : ℂ) + Complex.I := by
    filter_upwards [ae_hasDerivAt_sawtoothCurve K δ_cap, volume.ae_ne (2 * Real.pi)]
      with θ hda hne hmem
    rw [uIoc_of_le Real.two_pi_pos.le] at hmem
    rw [(hda ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).2.deriv, smul_eq_mul, sub_zero, sawtoothCurve]
    have hr_ne : (sawtoothRadius K δ_cap θ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sawtoothRadius_pos hδ1 θ).ne'
    have he_ne : unitCircleCurve θ ≠ 0 := unitCircleCurve_apply θ ▸ Complex.exp_ne_zero _
    push_cast; field_simp [hr_ne, he_ne]
  have hcomp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((deriv (sawtoothRadius K δ_cap) θ / sawtoothRadius K δ_cap θ : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofRealCLM_apply, hint_eq_zero, Complex.ofReal_zero] using
      Complex.ofRealCLM.intervalIntegral_comp_comm hint_real
  rw [intervalIntegral.integral_congr_ae hae_integrand,
    intervalIntegral.integral_add hint_complex intervalIntegrable_const, hcomp, zero_add,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul]; push_cast; ring

private lemma isPositivelyOrientedJordanDomain_sawtoothDomain {K : Set ℝ} {ε δ_cap : ℝ}
    (hKne : K.Nonempty) (hKsub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδε : δ_cap ≤ ε / 2) (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) :
    IsPositivelyOrientedJordanDomain (sawtoothDomain K δ_cap) (sawtoothCurve K δ_cap)
      0 (2 * Real.pi) := by
  have hbc : boundedComponent (sawtoothCurve K δ_cap '' Icc (0 : ℝ) (2 * Real.pi)) =
      sawtoothDomain K δ_cap := by
    rw [← frontier_sawtoothDomain_eq hKne hKsub hε hδε hδ1]
    exact boundedComponent_frontier_eq_of_isConnected (isOpen_sawtoothDomain hKne hKsub hε hδε)
      ((unitDisc_eq_ball ▸ isBounded_ball).subset (sawtoothDomain_subset_unitDisc hδ))
      (isPreconnected_compl_closure_sawtoothDomain hKne hKsub hε hδε hδ hδ1)
  exact isPositivelyOrientedJordanDomain_of_windingNumber
    (isRectifiableJordanCurve_sawtoothCurve hKne hKsub hε hδε hδ hδ1) hbc.symm
    ⟨0, zero_mem_sawtoothDomain hδ1,
      contourIntegral_sawtoothCurve_inv_eq hKne hKsub hε hδε hδ hδ1⟩

end SawtoothDomain

/-! ### 2. Stolz-Angle Containment and Conformal Stolz Helpers -/

section StolzHelpers

private lemma abs_arg_lt_of_cos_lt {w : ℂ} {α : ℝ} (hre : 0 < w.re)
    (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hcos : Real.cos α < w.re / ‖w‖) :
    |Complex.arg w| < α := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have habs : |Complex.arg w| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hcos_eq : Real.cos |Complex.arg w| = w.re / ‖w‖ := by
    rw [Real.cos_abs, ← Complex.norm_mul_cos_arg w,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hw0)]
  rw [← hcos_eq] at hcos
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hα.1.le, hα.2.le.trans (by linarith [Real.pi_pos])⟩
    ⟨abs_nonneg _, habs.le.trans (by linarith [Real.pi_pos])⟩).mp hcos

private lemma mem_diskStolzAngle_of_sawtoothDomain {K : Set ℝ} {δ_cap δ₀ : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4) (hδ₀ : δ_cap ≤ δ₀ / 4)
    {z : ℂ} (hzW : z ∈ sawtoothDomain K δ_cap) (hz_norm : 1 - δ_cap / 2 < ‖z‖) :
    ∃ θ₀ ∈ K, z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ₀) ∧
      ‖z - unitCircleCurve θ₀‖ < δ₀ := by
  have hz_not_ball : z ∉ Metric.ball (0 : ℂ) (1 - δ_cap) := by
    rw [mem_ball_zero_iff, not_lt]; linarith
  have hz_spec := hzW.resolve_left hz_not_ball
  set θ : ℝ := thetaOf z
  have hz_lt1 : ‖z‖ < 1 := mem_unitDisc_iff.mp (sawtoothDomain_subset_unitDisc hδ hzW)
  have hmin_lt : min δ_cap (4 * Metric.infDist θ K) < 1 - ‖z‖ := by
    have := hz_spec.2; dsimp only [sawtoothRadius] at this; linarith
  obtain ⟨θ₀, hθ₀, hinf_eq⟩ := hK.exists_infDist_eq_dist hKne θ; rw [Real.dist_eq] at hinf_eq
  set d : ℝ := |θ - θ₀|
  have h4d_lt : 4 * d < 1 - ‖z‖ := by
    rw [← hinf_eq]; cases min_cases δ_cap (4 * Metric.infDist θ K) <;> linarith
  have hd_nn : 0 ≤ d := abs_nonneg _; have hd_lt : d < 1 / 32 := by linarith
  set ξ₀ : ℂ := unitCircleCurve θ₀; have hξ₀_norm : ‖ξ₀‖ = 1 := norm_unitCircleCurve θ₀
  have hξ₀_ne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (hξ₀_norm ▸ one_ne_zero)
  set u : ℂ := z / ξ₀
  have hu_eq : u = (‖z‖ : ℂ) * unitCircleCurve (θ - θ₀) := by
    dsimp only [u, ξ₀]; conv_lhs => rw [← norm_mul_unitCircleCurve_thetaOf (z := z)]
    rw [mul_div_assoc]; congr 1; simp only [unitCircleCurve_apply, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hu_re : u.re = ‖z‖ * Real.cos (θ - θ₀) := by
    rw [hu_eq, unitCircleCurve_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hu_im : u.im = ‖z‖ * Real.sin (θ - θ₀) := by
    rw [hu_eq, unitCircleCurve_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hu_norm : ‖u‖ = ‖z‖ := by rw [norm_div, hξ₀_norm, div_one]
  have hsq_lt : (θ - θ₀) ^ 2 / 2 < 1 - ‖z‖ := by
    have hsq_d : d ^ 2 / 2 ≤ 4 * d := by nlinarith
    rw [← sq_abs (θ - θ₀)]; change d ^ 2 / 2 < 1 - ‖z‖; linarith
  have hcos_gt : ‖z‖ < Real.cos (θ - θ₀) :=
    lt_of_lt_of_le (by linarith) Real.one_sub_sq_div_two_le_cos
  have hhor : ‖z - ξ₀ / 2‖ < 1 / 2 := by
    have hsq_u : ‖u - 1 / 2‖ ^ 2 = ‖z‖ ^ 2 - u.re + 1 / 4 := by
      rw [← hu_norm]; simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num]; ring
    have hre_gt : ‖z‖ ^ 2 < u.re := by
      rw [hu_re, sq]; exact mul_lt_mul_of_pos_left hcos_gt (by linarith)
    have hu_half : ‖u - 1 / 2‖ < 1 / 2 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; linarith
    rw [show z - ξ₀ / 2 = ξ₀ * (u - 1 / 2) by dsimp only [u]; field_simp [hξ₀_ne],
      norm_mul, hξ₀_norm, one_mul]; exact hu_half
  have hre_sub : 1 - ‖z‖ ≤ (1 - u).re := by
    have hcos_le := mul_le_mul_of_nonneg_left (Real.cos_le_one (θ - θ₀)) (norm_nonneg z)
    rw [sub_re, one_re, hu_re]; linarith
  have h1mu_re_pos : 0 < (1 - u).re := by linarith
  have him_lt_re : |(1 - u).im| < (1 - u).re := by
    rw [sub_im, one_im, zero_sub, abs_neg, hu_im, abs_mul, abs_of_nonneg (norm_nonneg z)]
    have hsin := mul_le_mul hz_lt1.le (@Real.abs_sin_le_abs (θ - θ₀))
      (abs_nonneg _) zero_le_one
    linarith
  have harg_lt : |Complex.arg (1 - u)| < Real.pi / 4 := by
    refine abs_arg_lt_of_cos_lt h1mu_re_pos ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    have hnorm_sq : ‖1 - u‖ ^ 2 = (1 - u).re ^ 2 + (1 - u).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have him_sq : (1 - u).im ^ 2 < (1 - u).re ^ 2 := by
      rw [← sq_abs (1 - u).im]; exact sq_lt_sq' (by linarith [abs_nonneg (1 - u).im]) him_lt_re
    have hsq_cos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1mu_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h, zero_re] at h1mu_re_pos; exact lt_irrefl 0 h1mu_re_pos
    rw [← sq_lt_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩) (div_nonneg h1mu_re_pos.le h1mu_pos.le), hsq_cos, div_pow,
      lt_div_iff₀ (sq_pos_of_pos h1mu_pos)]; linarith
  have hclose : ‖z - ξ₀‖ < δ₀ := by
    have h1 : ‖z - unitCircleCurve θ‖ = 1 - ‖z‖ := by
      conv_lhs => rw [← norm_mul_unitCircleCurve_thetaOf (z := z)]
      rw [show (‖z‖ : ℂ) * unitCircleCurve θ - unitCircleCurve θ =
          ((‖z‖ - 1 : ℝ) : ℂ) * unitCircleCurve θ by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), norm_unitCircleCurve,
        mul_one, neg_sub]
    have h2 : dist (unitCircleCurve θ) ξ₀ ≤ d := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        lipschitzWith_unitCircleCurve.dist_le_mul θ θ₀
    rw [← dist_eq_norm] at h1 ⊢; linarith [dist_triangle z (unitCircleCurve θ) ξ₀]
  exact ⟨θ₀, hθ₀, mem_diskStolzAngle_iff.mpr
    ⟨mem_ball_zero_iff.mpr hz_lt1, harg_lt, by linarith, hhor⟩, hclose⟩

private lemma diskStolzAngle_of_domainStolzCone_unitDisc {W : Set ℂ} (hW : W ⊆ unitDisc)
    {M : ℝ} (hM : 1 < M) {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    (hz : z ∈ domainStolzCone W M ξ) (hclose : ‖z - ξ‖ < 1 / M) :
    z ∈ diskStolzAngle (Real.arccos (1 / (2 * M))) 1 ξ := by
  have hM_pos : 0 < M := by linarith
  have hz_disc : z ∈ unitDisc := hW hz.1; have hz_lt1 : ‖z‖ < 1 := mem_unitDisc_iff.mp hz_disc
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have hinf_le : infDist z Wᶜ ≤ 1 - ‖z‖ := by
    have h1 : (1 : ℂ) ∈ unitDiscᶜ := by
      rw [mem_compl_iff, mem_unitDisc_iff, norm_one]; exact lt_irrefl 1
    have hle1 : infDist z Wᶜ ≤ infDist z unitDiscᶜ :=
      Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hW) ⟨1, h1⟩
    by_cases hz0 : z = 0
    · subst hz0; exact hle1.trans ((Metric.infDist_le_dist_of_mem h1).trans_eq
        (by rw [dist_zero_left, norm_one, norm_zero, sub_zero]))
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let ζ₀ : ℂ := ((1 / ‖z‖ : ℝ) : ℂ) * z
      have hζ₀_norm : ‖ζ₀‖ = 1 := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; field_simp [hzpos.ne']
      have hdist_eq : dist z ζ₀ = 1 - ‖z‖ := by
        rw [dist_eq_norm, show z - ζ₀ = ((1 - 1 / ‖z‖ : ℝ) : ℂ) * z by dsimp [ζ₀]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (sub_neg.mpr ((one_lt_div hzpos).mpr hz_lt1)), neg_sub]; field_simp [hzpos.ne']
      exact hle1.trans ((Metric.infDist_le_dist_of_mem (by
        rw [mem_compl_iff, mem_unitDisc_iff, hζ₀_norm]; exact lt_irrefl 1)).trans_eq hdist_eq)
  have hz_M : ‖z - ξ‖ < M * (1 - ‖z‖) := hz.2.trans_le (mul_le_mul_of_nonneg_left hinf_le hM_pos.le)
  set u : ℂ := z / ξ
  have hu_norm : ‖u‖ = ‖z‖ := by rw [norm_div, hξ, div_one]
  have h1mu_norm : ‖1 - u‖ = ‖z - ξ‖ := by
    rw [show 1 - u = (ξ - z) / ξ by dsimp only [u]; rw [one_sub_div hξ_ne], norm_div, hξ, div_one,
      norm_sub_rev]
  have h1mu_pos : 0 < ‖1 - u‖ := by
    rw [h1mu_norm, norm_pos_iff, sub_ne_zero]; exact fun h ↦ hz_lt1.ne (h ▸ hξ)
  have hre_ge : 1 - ‖z‖ ≤ (1 - u).re := by
    rw [sub_re, one_re, ← hu_norm]; linarith [Complex.re_le_norm u]
  have hre_M : (1 / M) * ‖1 - u‖ < (1 - u).re := by
    rw [one_div, inv_mul_lt_iff₀ hM_pos, h1mu_norm]
    exact hz_M.trans_le (mul_le_mul_of_nonneg_left hre_ge hM_pos.le)
  have hc_lt : 1 / (2 * M) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have harg_lt : |Complex.arg (1 - u)| < Real.arccos (1 / (2 * M)) := by
    refine abs_arg_lt_of_cos_lt (lt_trans (by positivity) hre_M)
      ⟨Real.arccos_pos.mpr hc_lt, Real.arccos_lt_pi_div_two.mpr (by positivity)⟩ ?_
    rw [Real.cos_arccos (show -1 ≤ 1 / (2 * M) by linarith [show 0 < 1 / (2 * M) by positivity])
      hc_lt.le]
    exact ((one_div_lt_one_div (by positivity) hM_pos).mpr (by linarith)).trans
      ((lt_div_iff₀ h1mu_pos).mpr hre_M)
  have hhor : ‖z - ξ / 2‖ < 1 / 2 := by
    have hsq_lt : ‖1 - u‖ ^ 2 < 1 - ‖u‖ ^ 2 := by
      rw [sq, hu_norm]
      have hprod := mul_lt_mul'' (h1mu_norm ▸ hz_M) (h1mu_norm ▸ hclose) (norm_nonneg _)
        (norm_nonneg _)
      have h1mz : M * (1 - ‖z‖) * (1 / M) = 1 - ‖z‖ := by field_simp [hM_pos.ne']
      have hz_sq_le : ‖z‖ ^ 2 ≤ ‖z‖ := by
        rw [sq]; exact mul_le_of_le_one_right (norm_nonneg z) hz_lt1.le
      linarith
    have hsq1 : ‖u - 1 / 2‖ ^ 2 = 1 / 4 + (‖1 - u‖ ^ 2 - (1 - ‖u‖ ^ 2)) / 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re,
        one_im]; norm_num; ring
    have hu_half : ‖u - 1 / 2‖ < 1 / 2 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]; linarith
    rw [show z - ξ / 2 = ξ * (u - 1 / 2) by dsimp only [u]; field_simp [hξ_ne], norm_mul, hξ,
      one_mul]; exact hu_half
  have hrho : 1 - 1 < ‖z‖ := by
    have h1 : 1 - ‖z‖ ≤ ‖z - ξ‖ := by rw [← hξ, norm_sub_rev]; exact norm_sub_norm_le ξ z
    linarith [show 1 / M < 1 from (div_lt_one hM_pos).mpr hM]
  exact mem_diskStolzAngle_iff.mpr ⟨unitDisc_eq_ball ▸ hz_disc, harg_lt, hrho, hhor⟩

end StolzHelpers

/-! ### 3. Compact Positive-Measure Core and Luzin-(N) Measure Transfer -/

section CoreAndMeasureTransfer

private lemma exists_compact_core_of_ae_angularLimit_zero
    {g : ℂ → ℂ} {E : Set ℝ} (hE : 0 < volume (E ∩ Icc (0 : ℝ) (2 * Real.pi)))
    (hlim : ∀ θ ∈ E, ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto g (nhdsWithin (unitCircleCurve θ) (diskStolzAngle α ρ (unitCircleCurve θ)))
        (𝓝 0)) :
    ∃ (m k : ℕ) (K : Set ℝ), IsCompact K ∧ K.Nonempty ∧ 0 < volume (E ∩ K) ∧
      K ⊆ Icc (1 / ((m : ℝ) + 2)) (2 * Real.pi - 1 / ((m : ℝ) + 2)) ∧
      ∀ θ ∈ K, ∀ z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ),
        ‖z - unitCircleCurve θ‖ < 1 / ((k : ℝ) + 1) → ‖g z‖ ≤ 1 := by
  have hE_Ioo : 0 < volume (E ∩ Ioo (0 : ℝ) (2 * Real.pi)) := by
    rwa [measure_congr (Filter.EventuallyEqSet.inter (by rfl) Ioo_ae_eq_Icc)]
  let F : ℕ → ℕ → Set ℝ := fun m k ↦
    {θ ∈ Icc (1 / ((m : ℝ) + 2)) (2 * Real.pi - 1 / ((m : ℝ) + 2)) |
      ∀ z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ),
        ‖z - unitCircleCurve θ‖ < 1 / ((k : ℝ) + 1) → ‖g z‖ ≤ 1}
  have hcov : E ∩ Ioo (0 : ℝ) (2 * Real.pi) ⊆ ⋃ m : ℕ, ⋃ k : ℕ, (E ∩ F m k) := by
    rintro θ ⟨hθE, hθ0, hθ2⟩
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hθ0
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ2)
    let m : ℕ := max m₁ m₂
    have hm1_le : 1 / ((m : ℝ) + 2) ≤ 1 / ((m₁ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_left m₁ m₂).trans (Nat.le_succ m)) 1)
    have hm2_le : 1 / ((m : ℝ) + 2) ≤ 1 / ((m₂ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ((le_max_right m₁ m₂).trans (Nat.le_succ m)) 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hlim θ hθE (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2) (by norm_num))
      1 one_pos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, hθE, ⟨hm1_le.trans hm₁.le, by linarith⟩,
      fun z hz hclose ↦ ?_⟩⟩
    have hdist := hδ hz (by rw [dist_eq_norm]; exact hclose.trans hk)
    rw [dist_zero_right] at hdist; exact hdist.le
  obtain ⟨m, k, hmk_pos⟩ : ∃ m k : ℕ, 0 < volume (E ∩ F m k) := by
    by_contra! hzero; exact hE_Ioo.ne' (measure_mono_null hcov
      (measure_iUnion_null fun m ↦ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hzero m k)))
  have hF_closed : IsClosed (F m k) := by
    have heq : F m k = Icc (1 / ((m : ℝ) + 2)) (2 * Real.pi - 1 / ((m : ℝ) + 2)) ∩
        ⋂ (z : ℂ) (_ : ¬ ‖g z‖ ≤ 1),
          {θ : ℝ | ¬ (z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ) ∧
            ‖z - unitCircleCurve θ‖ < 1 / ((k : ℝ) + 1))} := by
      ext θ; simp only [F, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and, mem_Icc]
      exact ⟨fun ⟨hI, hF⟩ ↦ ⟨hI, fun z hgz hstolz hcl ↦ hgz (hF z hstolz hcl)⟩,
        fun ⟨hI, hall⟩ ↦ ⟨hI, fun z hstolz hcl ↦ by by_contra hgz; exact hall z hgz hstolz hcl⟩⟩
    rw [heq]; refine isClosed_Icc.inter (isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ ?_)
    rw [← isOpen_compl_iff]
    by_cases hz_ball : z ∈ Metric.ball (0 : ℂ) 1 ∧ (1 - (1 / 2 : ℝ) < ‖z‖)
    · have hcont_arg : Continuous (fun θ : ℝ ↦ |Complex.arg (1 - z / unitCircleCurve θ)|) := by
        rw [continuous_iff_continuousAt]; intro θ
        have hslit : 1 - z / unitCircleCurve θ ∈ slitPlane := by
          left; rw [sub_re, one_re]
          have hlt : ‖z / unitCircleCurve θ‖ < 1 := by
            rw [norm_div, norm_unitCircleCurve, div_one]; exact mem_ball_zero_iff.mp hz_ball.1
          linarith [Complex.re_le_norm (z / unitCircleCurve θ)]
        let phi : ℝ → ℂ := fun t ↦ 1 - z / unitCircleCurve t
        have hsub : ContinuousAt phi θ :=
          (continuous_const.sub (continuous_const.div
            (LipschitzWith.continuous lipschitzWith_unitCircleCurve)
            fun _ ↦ Complex.exp_ne_zero _)).continuousAt
        exact ContinuousAt.comp (g := fun w : ℂ ↦ |Complex.arg w|) (f := phi)
          (Complex.continuousAt_arg hslit).abs hsub
      have hcont_hor : Continuous (fun θ : ℝ ↦ ‖z - unitCircleCurve θ / 2‖) :=
        (continuous_const.sub
          ((LipschitzWith.continuous lipschitzWith_unitCircleCurve).div_const 2)).norm
      have hcont_dist : Continuous (fun θ : ℝ ↦ ‖z - unitCircleCurve θ‖) :=
        (continuous_const.sub (LipschitzWith.continuous lipschitzWith_unitCircleCurve)).norm
      have hset : {θ : ℝ | ¬ (z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ) ∧
            ‖z - unitCircleCurve θ‖ < 1 / ((k : ℝ) + 1))}ᶜ =
          (((fun θ ↦ |Complex.arg (1 - z / unitCircleCurve θ)|) ⁻¹' Iio (Real.pi / 4)) ∩
            ((fun θ ↦ ‖z - unitCircleCurve θ / 2‖) ⁻¹' Iio (1 / 2))) ∩
            ((fun θ ↦ ‖z - unitCircleCurve θ‖) ⁻¹' Iio (1 / ((k : ℝ) + 1))) := by
        ext θ; simp only [mem_compl_iff, mem_ofPred_eq, not_not, mem_diskStolzAngle_iff,
          mem_inter_iff, mem_preimage, mem_Iio]
        exact ⟨fun ⟨⟨_, ha, _, hh⟩, hd⟩ ↦ ⟨⟨ha, hh⟩, hd⟩,
          fun ⟨⟨ha, hh⟩, hd⟩ ↦ ⟨⟨hz_ball.1, ha, hz_ball.2, hh⟩, hd⟩⟩
      rw [hset]; exact ((isOpen_Iio.preimage hcont_arg).inter (isOpen_Iio.preimage hcont_hor)).inter
        (isOpen_Iio.preimage hcont_dist)
    · have hset : {θ : ℝ | ¬ (z ∈ diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve θ) ∧
            ‖z - unitCircleCurve θ‖ < 1 / ((k : ℝ) + 1))}ᶜ = ∅ := by
        ext θ; simp only [mem_compl_iff, mem_ofPred_eq, not_not, mem_diskStolzAngle_iff,
          mem_empty_iff_false, iff_false]; exact fun h ↦ hz_ball ⟨h.1.1, h.1.2.2.1⟩
      rw [hset]; exact isOpen_empty
  let K : Set ℝ := closure (E ∩ F m k)
  have hK_sub_F : K ⊆ F m k := closure_minimal inter_subset_right hF_closed
  have hK_sub_Icc : K ⊆ Icc (1 / ((m : ℝ) + 2)) (2 * Real.pi - 1 / ((m : ℝ) + 2)) :=
    fun θ hθ ↦ (hK_sub_F hθ).1
  have hEK_pos : 0 < volume (E ∩ K) :=
    lt_of_lt_of_le hmk_pos (measure_mono (subset_inter inter_subset_left subset_closure))
  have hKne : K.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hEK_pos.ne' (by rw [h, inter_empty, measure_empty])
  exact ⟨m, k, K, isCompact_Icc.of_isClosed_subset isClosed_closure hK_sub_Icc, hKne, hEK_pos,
    hK_sub_Icc, fun θ hθ ↦ (hK_sub_F hθ).2⟩

private lemma measurableSet_image_open_of_continuousOn {f : ℝ → ℂ} {O : Set ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (hO : IsOpen O) (hO_sub : O ⊆ Icc (0 : ℝ) (2 * Real.pi)) :
    MeasurableSet (f '' O) := by
  let P : Set (ℚ × ℚ) := {p : ℚ × ℚ | Icc (p.1 : ℝ) p.2 ⊆ O}
  have hO_eq : O = ⋃ p ∈ P, Icc (p.1 : ℝ) p.2 := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hO x hx
    obtain ⟨q₁, _, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
    obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
    refine mem_iUnion₂.mpr ⟨(q₁, q₂), fun y hy ↦ hδ_ball ?_, ⟨hq₁_lt.le, hq₂_gt.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [hO_eq, Set.image_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable P) fun _ hp ↦
    (isCompact_Icc.image_of_continuousOn (hf.mono (hp.trans hO_sub))).isClosed.measurableSet

private lemma pos_measure_reparam_image
    {K E : Set ℝ} {ε δ_cap : ℝ} {ψ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hKsub : K ⊆ Icc ε (2 * Real.pi - ε)) (hε : 0 < ε) (hδ : 0 < δ_cap) (hδ1 : δ_cap ≤ 1 / 4)
    (hEK : 0 < volume (E ∩ K))
    (hψ : IsConformalJordanParametrization (sawtoothDomain K δ_cap) (sawtoothCurve K δ_cap)
      0 (2 * Real.pi) ψ)
    (hτ_strict : StrictMonoOn τ (Icc (0 : ℝ) (2 * Real.pi)))
    (hτ0 : τ 0 = 0) (hτ2pi : τ (2 * Real.pi) = 2 * Real.pi)
    (hτ_eq : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ψ (unitCircleCurve (τ t)) = sawtoothCurve K δ_cap t) :
    0 < volume (τ '' (E ∩ K)) := by
  by_contra! hnull_tau
  have hS_null : volume (τ '' (E ∩ K)) = 0 := nonpos_iff_eq_zero.mp hnull_tau
  have hK_Icc : K ⊆ Icc (0 : ℝ) (2 * Real.pi) := fun t ht ↦
    ⟨by linarith [hε, (hKsub ht).1], by linarith [hε, (hKsub ht).2]⟩
  have hS_Ioo : τ '' (E ∩ K) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    rintro _ ⟨t, ⟨_, htK⟩, rfl⟩
    exact ⟨hτ0 ▸ hτ_strict ⟨le_rfl, Real.two_pi_pos.le⟩ (hK_Icc htK)
        (by linarith [hε, (hKsub htK).1]),
      hτ2pi ▸ hτ_strict (hK_Icc htK) ⟨Real.two_pi_pos.le, le_rfl⟩
        (by linarith [hε, (hKsub htK).2])⟩
  have h_open : ∀ n : ℕ, ∃ U ⊇ τ '' (E ∩ K), IsOpen U ∧ volume U < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun n ↦ Set.exists_isOpen_lt_of_lt (τ '' (E ∩ K)) _
      (by rw [hS_null, ENNReal.inv_pos]; exact ENNReal.natCast_ne_top _)
  choose U hU_sup hU_open hU_lt using h_open
  let f : ℝ → ℂ := fun θ ↦ ψ (unitCircleCurve θ)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)) := hψ.continuousOn_closedBall.comp
    (LipschitzWith.continuous lipschitzWith_unitCircleCurve).continuousOn
    fun θ _ ↦ mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ).le
  have hf_inj : InjOn f (Ioo (0 : ℝ) (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    isRectifiableJordanCurve_unitCircleCurve.isJordanCurveParam.injOn
      (Ioo_subset_Ico_self hθ₁) (Ioo_subset_Ico_self hθ₂)
      (hψ.injOn_closedBall (mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ₁).le)
        (mem_closedBall_zero_iff.mpr (norm_unitCircleCurve θ₂).le) heq)
  let B : Set ℂ := ⋂ n : ℕ, f '' (U n ∩ Ioo (0 : ℝ) (2 * Real.pi))
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun n ↦
    measurableSet_image_open_of_continuousOn hf_cont ((hU_open n).inter isOpen_Ioo)
      (inter_subset_right.trans Ioo_subset_Icc_self)
  have hG_null : volume (⋂ n : ℕ, U n ∩ Ioo (0 : ℝ) (2 * Real.pi)) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hη.ne')
    have hn' : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (η : ℝ≥0∞) :=
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le
    exact ((measure_mono (iInter_subset _ n)).trans (measure_mono inter_subset_left)).trans
      (by simpa only [zero_add] using (hU_lt n).le.trans hn')
  have hae_circle : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), f θ ∉ B := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hpre_sub : (f ⁻¹' B) ∩ Ioo (0 : ℝ) (2 * Real.pi) ⊆
        ⋂ n : ℕ, U n ∩ Ioo (0 : ℝ) (2 * Real.pi) := fun θ ⟨hθB, hθI⟩ ↦ by
      rw [mem_iInter]; intro n
      rcases mem_iInter.mp hθB n with ⟨θ', hθ'n, heq⟩; rwa [hf_inj hθ'n.2 hθI heq] at hθ'n
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]; simp only [not_not]
    exact measure_mono_null hpre_sub hG_null
  have hae_arc : ∀ᵐ ζ ∂(arcLengthMeasure (sawtoothCurve K δ_cap) 0 (2 * Real.pi)), ζ ∉ B :=
    (ae_arcLengthMeasure_iff_ae_circle hψ (fun ζ ↦ ζ ∉ B)).mpr hae_circle
  have hlip : LipschitzOnWith 5 (sawtoothCurve K δ_cap) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (lipschitzWith_sawtoothCurve hδ hδ1).lipschitzOnWith
  rw [arcLengthMeasure_eq_of_lipschitzOnWith Real.two_pi_pos.le hlip] at hae_arc
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let ν : Measure ℝ := μ₀.withDensity (fun t ↦ ENNReal.ofReal ‖deriv (sawtoothCurve K δ_cap) t‖)
  have hγ_aem : AEMeasurable (sawtoothCurve K δ_cap) ν :=
    (hlip.continuousOn.aemeasurable measurableSet_Icc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hae_ν : ∀ᵐ t ∂ν, sawtoothCurve K δ_cap t ∉ B := (ae_map_iff hγ_aem hB_meas.compl).mp hae_arc
  have hae_Icc : ∀ᵐ t ∂μ₀, sawtoothCurve K δ_cap t ∉ B := by
    rw [ae_withDensity_iff ((measurable_deriv (sawtoothCurve K δ_cap)).norm.ennreal_ofReal)]
      at hae_ν
    have hae_pos : ∀ᵐ t ∂μ₀, ENNReal.ofReal ‖deriv (sawtoothCurve K δ_cap) t‖ ≠ 0 := by
      dsimp only [μ₀]; rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (ae_hasDerivAt_sawtoothCurve K δ_cap)] with t ht hda
      rw [(hda ht).2.deriv, norm_mul, norm_unitCircleCurve, mul_one]
      let w : ℂ := ((deriv (sawtoothRadius K δ_cap) t : ℝ) : ℂ) +
        (sawtoothRadius K δ_cap t : ℂ) * Complex.I
      have him : w.im = sawtoothRadius K δ_cap t := by dsimp only [w]; simp
      have him_le : 1 - δ_cap ≤ ‖w‖ := by
        have h1 : sawtoothRadius K δ_cap t ≤ |w.im| := by rw [him]; exact le_abs_self _
        exact (one_sub_le_sawtoothRadius K δ_cap t).trans (h1.trans (Complex.abs_im_le_norm w))
      exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (by linarith) him_le)).ne'
    filter_upwards [hae_ν, hae_pos] with t ht hpos; exact ht hpos
  have hsub_bad : E ∩ K ⊆ {t : ℝ | sawtoothCurve K δ_cap t ∈ B} ∩ Icc 0 (2 * Real.pi) := by
    intro t ⟨htE, htK⟩; refine ⟨?_, hK_Icc htK⟩
    dsimp only [mem_ofPred_eq]; rw [← hτ_eq t (hK_Icc htK), mem_iInter]; intro n
    exact ⟨τ t, ⟨hU_sup n ⟨t, ⟨htE, htK⟩, rfl⟩, hS_Ioo ⟨t, ⟨htE, htK⟩, rfl⟩⟩, rfl⟩
  have hnull_bad : volume ({t : ℝ | sawtoothCurve K δ_cap t ∈ B} ∩ Icc 0 (2 * Real.pi)) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Icc]; simpa only [not_not] using ae_iff.mp hae_Icc
  exact hEK.ne' (measure_mono_null hsub_bad hnull_bad)

private lemma tendsto_comp_sawtooth_radial_zero
    {g ψ : ℂ → ℂ} {K : Set ℝ} {ε δ_cap : ℝ} {t : ℝ} {τ : ℝ → ℝ}
    (hK_cpt : IsCompact K) (hKne : K.Nonempty) (hK_sub : K ⊆ Icc ε (2 * Real.pi - ε))
    (hε : 0 < ε) (hδ : 0 < δ_cap) (htK : t ∈ K)
    (hψ : IsConformalJordanParametrization (sawtoothDomain K δ_cap) (sawtoothCurve K δ_cap)
      0 (2 * Real.pi) ψ)
    (hτ_eq : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ψ (unitCircleCurve (τ s)) = sawtoothCurve K δ_cap s)
    (hL_ne : unitDiscRadialLimit (deriv ψ) (τ t) ≠ 0)
    (hψ_ang : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (deriv ψ) (nhdsWithin (unitCircleCurve (τ t))
        (diskStolzAngle α ρ (unitCircleCurve (τ t)))) (𝓝 (unitDiscRadialLimit (deriv ψ) (τ t))))
    (hg_lim : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto g (nhdsWithin (unitCircleCurve t) (diskStolzAngle α ρ (unitCircleCurve t))) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (g ∘ ψ) (scaledCircleCurve r (τ t))) (nhdsWithin (1 : ℝ) (Iio 1))
      (𝓝 0) := by
  have ht_Icc : t ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [hε, (hK_sub htK).1], by linarith [hε, (hK_sub htK).2]⟩
  have hψ_at : ψ (unitCircleCurve (τ t)) = unitCircleCurve t := by
    rw [hτ_eq t ht_Icc, sawtoothCurve, (sawtoothRadius_eq_one_iff hK_cpt hKne hδ t).mpr htK,
      Complex.ofReal_one, one_mul]
  obtain ⟨M_s, hM_s, δ_s, hδ_s, hcone⟩ := exists_domainStolzCone_of_diskStolzAngle hψ hL_ne hψ_ang
    (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2) (by norm_num)
  let α_M : ℝ := Real.arccos (1 / (2 * M_s))
  have hc_lt : 1 / (2 * M_s) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hα_M : α_M ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr hc_lt, Real.arccos_lt_pi_div_two.mpr (by positivity)⟩
  have hψ_tend : Tendsto (fun r : ℝ ↦ ψ (scaledCircleCurve r (τ t)))
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitCircleCurve t)) := by
    rw [← hψ_at]
    have hcont : Continuous (fun r : ℝ ↦ scaledCircleCurve r (τ t)) := by
      simp_rw [scaledCircleCurve_apply]; exact Complex.continuous_ofReal.mul continuous_const
    have h1 : scaledCircleCurve 1 (τ t) = unitCircleCurve (τ t) := by
      simp [scaledCircleCurve_apply, unitCircleCurve_apply]
    exact (hψ.continuousOn_closedBall _ (mem_closedBall_zero_iff.mpr
      (norm_unitCircleCurve _).le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h1 ▸ (hcont.tendsto 1).mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ by
          rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hr.1.le]; exact hr.2.le))
  have hev_stolz : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
      ψ (scaledCircleCurve r (τ t)) ∈ diskStolzAngle α_M 1 (unitCircleCurve t) := by
    have hev_r_close : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
        r ∈ Ioo (max (1 / 2 : ℝ) (1 - δ_s)) 1 :=
      Ioo_mem_nhdsLT (max_lt (by norm_num) (sub_lt_self 1 hδ_s))
    have hev_ψ_close : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
        ‖ψ (scaledCircleCurve r (τ t)) - unitCircleCurve t‖ < 1 / M_s :=
      (hψ_tend.eventually (Metric.ball_mem_nhds (unitCircleCurve t)
        (by positivity : 0 < 1 / M_s))).mono fun _ hr ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hr
    filter_upwards [hev_r_close, hev_ψ_close] with r hr hclose_ψ
    have hr12 : r ∈ Ioo (1 - 1 / 2 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hr.1, hr.2⟩
    have hw_stolz : scaledCircleCurve r (τ t) ∈
        diskStolzAngle (Real.pi / 4) (1 / 2) (unitCircleCurve (τ t)) :=
      radialSegment_subset_diskStolzAngle (by positivity) (by norm_num) (norm_unitCircleCurve _)
        ⟨r, hr12, by simp [scaledCircleCurve_apply, unitCircleCurve_apply]⟩
    have hw_close : ‖scaledCircleCurve r (τ t) - unitCircleCurve (τ t)‖ < δ_s := by
      rw [show scaledCircleCurve r (τ t) - unitCircleCurve (τ t) =
          ((r - 1 : ℝ) : ℂ) * unitCircleCurve (τ t) by
          simp only [scaledCircleCurve_apply, unitCircleCurve_apply]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2),
        norm_unitCircleCurve, mul_one, neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ_s), hr.1]
    have hcone_r := hcone _ hw_stolz hw_close; rw [hψ_at] at hcone_r
    exact diskStolzAngle_of_domainStolzCone_unitDisc (sawtoothDomain_subset_unitDisc hδ)
      hM_s (norm_unitCircleCurve t) hcone_r hclose_ψ
  exact (hg_lim α_M hα_M 1 one_pos).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend hev_stolz)

end CoreAndMeasureTransfer

/-! ### 4. Privalov Boundary Uniqueness Theorem -/

/-- **Privalov's boundary uniqueness theorem**: if $g$ is holomorphic on
`PaperLib.SmirnovDomains.unitDisc` and
converges nontangentially inside every `Complex.diskStolzAngle` to $0$ at every point of a
(not necessarily measurable) set $E \subseteq \mathbb{R}$ having positive Lebesgue outer measure
in $[0, 2\pi]$, then $g \equiv 0$ on `PaperLib.SmirnovDomains.unitDisc`. -/
theorem eqOn_zero_unitDisc_of_ae_angularLimit_zero
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g unitDisc)
    {E : Set ℝ} (hE : 0 < volume (E ∩ Icc (0 : ℝ) (2 * Real.pi)))
    (hlim : ∀ θ ∈ E, ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto g (nhdsWithin (unitCircleCurve θ) (diskStolzAngle α ρ (unitCircleCurve θ)))
        (𝓝 0)) :
    ∀ w ∈ unitDisc, g w = 0 := by
  classical
  obtain ⟨m, k, K, hK_cpt, hKne, hEK_pos, hK_sub, hK_bd⟩ :=
    exists_compact_core_of_ae_angularLimit_zero hE hlim
  set ε : ℝ := 1 / ((m : ℝ) + 2); set δ₀ : ℝ := 1 / ((k : ℝ) + 1)
  set δ_cap : ℝ := min (ε / 2) (min (1 / 4) (δ₀ / 4))
  have hε_pos : 0 < ε := by positivity
  have hδε : δ_cap ≤ ε / 2 := min_le_left _ _
  have hδ_pos : 0 < δ_cap := lt_min (half_pos hε_pos) (lt_min (by norm_num) (by positivity))
  have hδ1 : δ_cap ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδδ₀ : δ_cap ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set W : Set ℂ := sawtoothDomain K δ_cap; set γ_W : ℝ → ℂ := sawtoothCurve K δ_cap
  have hW_pos : IsPositivelyOrientedJordanDomain W γ_W 0 (2 * Real.pi) :=
    isPositivelyOrientedJordanDomain_sawtoothDomain hKne hK_sub hε_pos hδε hδ_pos hδ1
  obtain ⟨⟨ψ, hψ⟩, -⟩ := (isPositivelyOrientedJordanDomain_iff _ _ _ _).mp hW_pos
  have hcb_sub : closedBall (0 : ℂ) (1 - δ_cap / 2) ⊆ unitDisc := fun z hz ↦
    mem_unitDisc_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))
  obtain ⟨M_in, hM_in⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 - δ_cap / 2)).exists_bound_of_continuousOn
      (hg_diff.continuousOn.mono hcb_sub)
  set M : ℝ := max 1 M_in
  have hg_W_bd : ∀ z ∈ W, ‖g z‖ ≤ M := fun z hzW ↦ by
    by_cases hz_in : ‖z‖ ≤ 1 - δ_cap / 2
    · exact (hM_in z (mem_closedBall_zero_iff.mpr hz_in)).trans (le_max_right _ _)
    · push Not at hz_in
      obtain ⟨θ₀, hθ₀K, hz_stolz, hz_close⟩ :=
        mem_diskStolzAngle_of_sawtoothDomain hK_cpt hKne hδ_pos hδ1 hδδ₀ hzW hz_in
      exact (hK_bd θ₀ hθ₀K z hz_stolz hz_close).trans (le_max_left _ _)
  let F : ℂ → ℂ := g ∘ ψ; have hψ_maps : MapsTo ψ unitDisc W :=
    fun z hz ↦ hψ.image_eq ▸ ⟨z, hz, rfl⟩
  have hF_diff : DifferentiableOn ℂ F unitDisc :=
    (hg_diff.mono (sawtoothDomain_subset_unitDisc hδ_pos)).comp hψ.differentiableOn hψ_maps
  have hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C := by
    refine ⟨2 * Real.pi * M, fun r hr ↦ ?_⟩
    have hcont_F : Continuous (fun θ : ℝ ↦ ‖F (scaledCircleCurve r θ)‖) :=
      (hF_diff.continuousOn.comp_continuous (scaledCircleCurve_eq_circleMap r ▸
        continuous_circleMap 0 r) fun θ ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ).norm
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_F.intervalIntegrable _ _) intervalIntegrable_const
      fun θ _ ↦ hg_W_bd _ (hψ_maps (scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ))).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  obtain ⟨τ, _, hτ_strict, hτ0, hτ2pi, hτ_eq⟩ :=
    ((isConformalJordanParametrization_iff _ _ _ _ _).mp hψ).2.2.2.2.2.2.2
  have htau_pos : 0 < volume (τ '' (E ∩ K)) :=
    pos_measure_reparam_image hK_sub hε_pos hδ_pos hδ1 hEK_pos hψ hτ_strict hτ0 hτ2pi hτ_eq
  have hψ'_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv ψ (scaledCircleCurve r θ)‖ ≤ C :=
    ⟨2 * pathLength γ_W 0 (2 * Real.pi), fun _ hr ↦ integral_norm_deriv_scaledCircleCurve_le hψ hr⟩
  let G_good : Set ℝ := {θ ∈ Icc (0 : ℝ) (2 * Real.pi) | unitDiscRadialLimit (deriv ψ) θ ≠ 0 ∧
    ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0, Tendsto (deriv ψ)
      (nhdsWithin (unitCircleCurve θ) (diskStolzAngle α ρ (unitCircleCurve θ)))
      (𝓝 (unitDiscRadialLimit (deriv ψ) θ))}
  let E_good : Set ℝ := (τ '' (E ∩ K)) ∩ G_good
  have hK_Icc : K ⊆ Icc (0 : ℝ) (2 * Real.pi) := fun t ht ↦
    ⟨by linarith [hε_pos, (hK_sub ht).1], by linarith [hε_pos, (hK_sub ht).2]⟩
  have htau_Icc : τ '' (E ∩ K) ⊆ Icc (0 : ℝ) (2 * Real.pi) := by
    rintro _ ⟨t, ⟨_, htK⟩, rfl⟩
    exact ⟨hτ0 ▸ hτ_strict.monotoneOn ⟨le_rfl, Real.two_pi_pos.le⟩ (hK_Icc htK) (hK_Icc htK).1,
      hτ2pi ▸ hτ_strict.monotoneOn (hK_Icc htK) ⟨Real.two_pi_pos.le, le_rfl⟩ (hK_Icc htK).2⟩
  have hE_good_pos : 0 < volume (E_good ∩ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hbad_null : volume (Icc (0 : ℝ) (2 * Real.pi) \ G_good) = 0 := by
      have hae_G : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), θ ∈ G_good := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (s := Icc (0 : ℝ) (2 * Real.pi))
            (ae_unitDiscRadialLimit_deriv_ne_zero hψ),
          ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne
            (hψ.differentiableOn.deriv isOpen_unitDisc) hψ'_bd] with θ hIcc hnz hst
        exact ⟨hIcc, hnz, hst⟩
      rw [Set.sdiff_eq, inter_comm, ← Measure.restrict_apply' measurableSet_Icc]
      exact ae_iff.mp hae_G
    have hcov : τ '' (E ∩ K) ⊆
        (E_good ∩ Icc (0 : ℝ) (2 * Real.pi)) ∪ (Icc (0 : ℝ) (2 * Real.pi) \ G_good) := fun θ hθ ↦
      if hG : θ ∈ G_good then Or.inl ⟨⟨hθ, hG⟩, htau_Icc hθ⟩ else Or.inr ⟨htau_Icc hθ, hG⟩
    have hle := (MeasureTheory.measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [hbad_null, add_zero] at hle; exact lt_of_lt_of_le htau_pos hle
  have hF_lim : ∀ θ ∈ E_good, Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
    rintro θ ⟨⟨t, ⟨htE, htK⟩, rfl⟩, _, hL_ne, hψ_ang⟩
    exact tendsto_comp_sawtooth_radial_zero hK_cpt hKne hK_sub hε_pos hδ_pos htK hψ hτ_eq
      hL_ne hψ_ang (hlim t htE)
  have hF_zero :=
    eqOn_zero_unitDisc_of_hardyOne_ae_radialLimit_zero hF_diff hF_bd hE_good_pos hF_lim
  have h_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := Filter.eventually_of_mem
    ((isOpen_sawtoothDomain hKne hK_sub hε_pos hδε).mem_nhds (zero_mem_sawtoothDomain hδ1))
    fun w hw ↦ by
      change w ∈ W at hw; rw [← hψ.image_eq] at hw; rcases hw with ⟨z, hz, rfl⟩; exact hF_zero z hz
  exact fun w hw ↦ (((Complex.analyticOnNhd_iff_differentiableOn isOpen_unitDisc).mpr
    hg_diff).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (by rw [unitDisc_eq_ball]; exact (convex_ball (0 : ℂ) 1).isPreconnected)
    zero_mem_unitDisc h_ev hw : g w = (0 : ℂ → ℂ) w)

end PaperLib.SmirnovDomains
