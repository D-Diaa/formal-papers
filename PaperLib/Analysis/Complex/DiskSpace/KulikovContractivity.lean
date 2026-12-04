/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.KulikovMonotonicity

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Kulikov Contractive Weighted Bergman Embedding

Proves Aleksei Kulikov's contractive embedding theorem (*Ann. of Math.* (2) **196** (2022), no. 2,
799–808, Theorem 1.1) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) across the full natural range $0 < p < \infty$ and $\beta > -1$, together with the
exact `↔` characterization of extremal functions by weighted Bergman reproducing kernels.

## Main declarations

* `Complex.kulikov_weightedBergman_contractivity`: for all $0 < p < \infty$ and $\beta > -1$, any
  holomorphic $f \in L^p(\mathbb{D}, \mathrm{d}A_\beta)$ satisfies
  $f \in L^{\frac{\beta + 3}{\beta + 2} p}(\mathbb{D}, \mathrm{d}A_{\beta + 1})$ and
  $$(\beta + 2) \int_{\mathbb{D}} |f|^{\frac{\beta + 3}{\beta + 2} p}\,\mathrm{d}A_{\beta + 1}
    \le \left((\beta + 1) \int_{\mathbb{D}} |f|^p\,
      \mathrm{d}A_\beta\right)^{\frac{\beta + 3}{\beta + 2}},$$
  with equality if and only if $f(z) = c (1 - \bar{\zeta} z)^{-2(\beta + 2)/p}$ on $\mathbb{D}$ for
  some $c \in \mathbb{C}$ and $\zeta \in \mathbb{D}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### 1. Layer-Cake Comparison and Contractive Weighted Bergman Inequality -/

section ContractiveInequality

private def hypAreaDensity (z : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) z

private def hypAreaMeasure : Measure ℂ :=
  volume.withDensity hypAreaDensity

private lemma measurable_hypAreaDensity : Measurable hypAreaDensity := by
  have hm : Measurable (fun w : ℂ ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) :=
    (measurable_const.div
      ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 2)).ennreal_ofReal
  exact hm.indicator isOpen_ball.measurableSet

private lemma hypAreaMeasure_apply_eq_of_isCompact_subset {K s : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ ball (0 : ℂ) 1) (hs : MeasurableSet s) (hsK : s ⊆ K) :
    hypAreaMeasure s = ENNReal.ofReal (HyperbolicGeometry.diskHypArea s) ∧
      hypAreaMeasure s < ∞ := by
  have hsB : s ⊆ ball (0 : ℂ) 1 := hsK.trans hKB
  have hinter : s ∩ (HyperbolicGeometry.diskOpen : Set ℂ) = s := by
    rw [HyperbolicGeometry.diskOpen_def]
    exact inter_eq_left.mpr hsB
  have hcont : ContinuousOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) K := by
    refine continuousOn_const.div
      ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn fun z hz ↦ ?_
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hKB hz), norm_nonneg z]
    exact pow_ne_zero 2 h1z.ne'
  have hint : IntegrableOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) s volume :=
    (hcont.integrableOn_compact hK).mono_set hsK
  have hnn : 0 ≤ᵐ[volume.restrict s] fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2 :=
    ae_of_all _ fun _ ↦ by positivity
  have heq : hypAreaMeasure s = ENNReal.ofReal (HyperbolicGeometry.diskHypArea s) := by
    rw [hypAreaMeasure, withDensity_apply _ hs, HyperbolicGeometry.diskHypArea_def, hinter,
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine setLIntegral_congr_fun hs fun z hz ↦ ?_
    simp [hypAreaDensity, indicator_of_mem (hsB hz)]
  exact ⟨heq, heq ▸ ENNReal.ofReal_lt_top⟩

private lemma integrableOn_Ioo_inv_rpow {β c : ℝ} (hβ : -1 < β) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ 4 * π * ((c / t) ^ (1 / (β + 2)) - 1)) (Ioo 0 c) volume := by
  have hβ2 : 0 < β + 2 := by linarith
  have hexp_gt : -1 < -(1 / (β + 2)) := by
    rw [neg_lt_neg_iff, div_lt_one hβ2]
    linarith
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / (β + 2)))) (Ioo 0 c) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mpr hexp_gt
  have hcongr : IntegrableOn (fun t : ℝ ↦ c ^ (1 / (β + 2)) * t ^ (-(1 / (β + 2))))
      (Ioo 0 c) volume := hrpow.const_mul _
  have hsub : IntegrableOn
      (fun t : ℝ ↦ 4 * π * (c ^ (1 / (β + 2)) * t ^ (-(1 / (β + 2))) - 1)) (Ioo 0 c) volume :=
    (hcongr.sub (integrableOn_const (hs := by simp [Real.volume_Ioo]))).const_mul (4 * π)
  refine hsub.congr_fun (fun t ⟨ht0, _⟩ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [Real.div_rpow hc.le ht0.le, div_eq_mul_inv (c ^ _), ← Real.rpow_neg ht0.le]

private lemma integral_Ioo_inv_rpow {β c : ℝ} (hβ : -1 < β) (hc : 0 < c) :
    ∫ t in Ioo 0 c, 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) = 4 * π * c / (β + 1) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hβ2 : 0 < β + 2 := by linarith
  have hexp_gt : -1 < -(1 / (β + 2)) := by
    rw [neg_lt_neg_iff, div_lt_one hβ2]
    linarith
  have hcongr : ∫ t in Ioo 0 c, 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) =
      4 * π * ∫ t in (0 : ℝ)..c, (c ^ (1 / (β + 2)) * t ^ (-(1 / (β + 2))) - 1) := by
    have hsub : ∫ t in Ioo 0 c, 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) =
        ∫ t in Ioo 0 c, 4 * π * (c ^ (1 / (β + 2)) * t ^ (-(1 / (β + 2))) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, _⟩ ↦ ?_
      rw [Real.div_rpow hc.le ht0.le, div_eq_mul_inv (c ^ _), ← Real.rpow_neg ht0.le]
    rw [hsub, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc.le]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ c ^ (1 / (β + 2)) * t ^ (-(1 / (β + 2)))) volume 0 c :=
    (intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul _
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 c := intervalIntegrable_const
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_rpow (Or.inl hexp_gt), Real.zero_rpow (by linarith), sub_zero]
  have hexp1 : -(1 / (β + 2)) + 1 = (β + 1) / (β + 2) := by
    field_simp [hβ2.ne']; ring
  rw [hexp1, ← mul_div_assoc, ← Real.rpow_add hc,
    show 1 / (β + 2) + (β + 1) / (β + 2) = 1 by field_simp [hβ2.ne']; ring, Real.rpow_one]
  field_simp [hβ1.ne', hβ2.ne']
  ring

private lemma integral_Ioo_rpow_mul_inv_rpow {β c : ℝ} (hβ : -1 < β) (hc : 0 < c) :
    ((β + 3) / (β + 2)) *
      ∫ t in Ioo 0 c, t ^ (1 / (β + 2)) * (4 * π * ((c / t) ^ (1 / (β + 2)) - 1)) =
      4 * π * c ^ ((β + 3) / (β + 2)) / (β + 2) := by
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hpos_exp : 0 < 1 / (β + 2) := one_div_pos.mpr hβ2
  have hcongr :
      ∫ t in Ioo 0 c, t ^ (1 / (β + 2)) * (4 * π * ((c / t) ^ (1 / (β + 2)) - 1)) =
      4 * π * ∫ t in (0 : ℝ)..c, (c ^ (1 / (β + 2)) - t ^ (1 / (β + 2))) := by
    have hsub :
        ∫ t in Ioo 0 c, t ^ (1 / (β + 2)) * (4 * π * ((c / t) ^ (1 / (β + 2)) - 1)) =
        ∫ t in Ioo 0 c, 4 * π * (c ^ (1 / (β + 2)) - t ^ (1 / (β + 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, _⟩ ↦ ?_
      rw [Real.div_rpow hc.le ht0.le]
      have htp : t ^ (1 / (β + 2)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
      field_simp [htp]
    rw [hsub, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc.le]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ c ^ (1 / (β + 2))) volume 0 c :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 / (β + 2))) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]
  have hexp : 1 / (β + 2) + 1 = (β + 3) / (β + 2) := by field_simp [hβ2.ne']; ring
  have hmul_c : c * c ^ (1 / (β + 2)) = c ^ ((β + 3) / (β + 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc]
    congr 1
    field_simp [hβ2.ne']; ring
  rw [hexp, hmul_c]
  field_simp [hβ2.ne', hβ3.ne']
  ring

private lemma memLp_succ_of_norm_rpow_mul_weight_le_one {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {h : ℂ → ℂ} (hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_lp : MemLp h (ENNReal.ofReal p) (weightedDiskAreaMeasure β))
    (hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ 1) :
    MemLp h (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  let _ : Fact (-1 < β + 1) := ⟨by linarith⟩
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hq : 0 < p * (β + 3) / (β + 2) := div_pos (mul_pos hp hβ3) hβ2
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint_p : Integrable (fun z ↦ ‖h z‖ ^ p) (weightedDiskAreaMeasure β) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hh_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hint_prod : Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ β * ‖h z‖ ^ p) diskAreaMeasure := by
    simpa [smul_eq_mul] using integrable_weightedDiskAreaMeasure_iff.mp hint_p
  have hint_q_prod : Integrable
      (fun z ↦ (1 - ‖z‖ ^ 2) ^ (β + 1) * ‖h z‖ ^ (p * (β + 3) / (β + 2))) diskAreaMeasure := by
    refine hint_prod.mono' ((aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
        Or.inl (show 0 < 1 - ‖z‖ ^ 2 by
          nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]).ne').mul
        ((hh_holo.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hq.le))).mono_measure le_rfl) ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hu_nn : 0 ≤ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h1z.le _)
    have hrpow_le : (‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)) ^ (1 / (β + 2)) ≤ 1 :=
      Real.rpow_le_one hu_nn (hh_le z hz) (one_div_nonneg.mpr hβ2.le)
    have hfac : (1 - ‖z‖ ^ 2) ^ (β + 1) * ‖h z‖ ^ (p * (β + 3) / (β + 2)) =
        ((1 - ‖z‖ ^ 2) ^ β * ‖h z‖ ^ p) *
          (‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)) ^ (1 / (β + 2)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h1z.le _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul h1z.le,
        mul_one_div_cancel hβ2.ne', Real.rpow_one]
      have h1 : (1 - ‖z‖ ^ 2) ^ (β + 1) = (1 - ‖z‖ ^ 2) ^ β * (1 - ‖z‖ ^ 2) ^ (1 : ℝ) := by
        rw [← Real.rpow_add h1z]
      have h2 : ‖h z‖ ^ (p * (β + 3) / (β + 2)) = ‖h z‖ ^ p * ‖h z‖ ^ (p * (1 / (β + 2))) := by
        by_cases hhz : ‖h z‖ = 0
        · simp [hhz, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
        · have hpos : 0 < ‖h z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hhz)
          rw [← Real.rpow_add hpos]
          congr 1
          field_simp [hβ2.ne']
          ring
      rw [h1, h2, Real.rpow_one]
      ring
    have hnn_rhs : 0 ≤ (1 - ‖z‖ ^ 2) ^ (β + 1) * ‖h z‖ ^ (p * (β + 3) / (β + 2)) :=
      mul_nonneg (Real.rpow_nonneg h1z.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn_lhs : 0 ≤ (1 - ‖z‖ ^ 2) ^ β * ‖h z‖ ^ p :=
      mul_nonneg (Real.rpow_nonneg h1z.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hnn_rhs, hfac]
    exact mul_le_of_le_one_right hnn_lhs hrpow_le
  have hint_q : Integrable (fun z ↦ ‖h z‖ ^ (p * (β + 3) / (β + 2)))
      (weightedDiskAreaMeasure (β + 1)) := by
    rw [integrable_weightedDiskAreaMeasure_iff]
    exact hint_q_prod.congr (Eventually.of_forall fun _ ↦ (smul_eq_mul _ _).symm)
  have hm : AEStronglyMeasurable h (weightedDiskAreaMeasure (β + 1)) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hh_holo.continuousOn
  have h1 : eLpNorm (fun z ↦ ‖h z‖ ^ (p * (β + 3) / (β + 2))) 1
      (weightedDiskAreaMeasure (β + 1)) < ⊤ :=
    (memLp_one_iff_integrable.mpr hint_q).eLpNorm_lt_top
  have he := eLpNorm_norm_rpow h hm hq (p := 1) (μ := weightedDiskAreaMeasure (β + 1))
  rw [one_mul] at he
  rw [he] at h1
  change eLpNorm h (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) < ∞
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hq] at h1
  exact lt_irrefl ⊤ h1

private lemma lintegral_hypAreaMeasure_rpow_eq_weightedDiskAreaMeasure {p β α γ : ℝ} (hγ : -1 < γ)
    (hrel : (β + 2) * α = γ + 2) {h : ℂ → ℂ}
    (hu_mble : Measurable ((ball (0 : ℂ) 1).indicator
      fun z ↦ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)))
    (hint : Integrable (fun z ↦ ‖h z‖ ^ (p * α)) (weightedDiskAreaMeasure γ)) :
    ENNReal.ofReal (4 * π * ∫ z, ‖h z‖ ^ (p * α) ∂weightedDiskAreaMeasure γ) =
      ∫⁻ z, ENNReal.ofReal (((ball (0 : ℂ) 1).indicator
        (fun w ↦ ‖h w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2)) z) ^ α) ∂hypAreaMeasure := by
  let _ : Fact (-1 < γ) := ⟨hγ⟩
  have h4pi : 4 * π * ∫ z, ‖h z‖ ^ (p * α) ∂weightedDiskAreaMeasure γ =
      ∫ z in ball (0 : ℂ) 1, 4 * ((1 - ‖z‖ ^ 2) ^ γ * ‖h z‖ ^ (p * α)) := by
    rw [integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel_right₀ Real.pi_ne_zero, ← integral_const_mul]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [smul_eq_mul]
  have hint_ball : IntegrableOn (fun z : ℂ ↦ 4 * ((1 - ‖z‖ ^ 2) ^ γ * ‖h z‖ ^ (p * α)))
      (ball (0 : ℂ) 1) volume := by
    have hi := (integrable_weightedDiskAreaMeasure_iff.mp hint).congr
      (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
    exact (integrable_diskAreaMeasure_iff.mp hi).const_mul 4
  have hnn_ball : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)]
      fun z : ℂ ↦ 4 * ((1 - ‖z‖ ^ 2) ^ γ * ‖h z‖ ^ (p * α)) :=
    ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg h1z.le _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  rw [h4pi, ofReal_integral_eq_lintegral_ofReal hint_ball hnn_ball, hypAreaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_hypAreaDensity
      ((hu_mble.pow_const α).ennreal_ofReal),
    ← lintegral_indicator isOpen_ball.measurableSet]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    simp only [Pi.mul_apply, hypAreaDensity]
    rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
      ← ENNReal.ofReal_mul (div_nonneg (by positivity) (sq_nonneg _))]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h1z.le _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul h1z.le, hrel, Real.rpow_add h1z,
      Real.rpow_two]
    field_simp [(pow_pos h1z 2).ne']
  · simp [Pi.mul_apply, hypAreaDensity, hz]

private lemma weightedDiskAreaMeasure_integrals_eq_layercake {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {h : ℂ → ℂ} (hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_lp : MemLp h (ENNReal.ofReal p) (weightedDiskAreaMeasure β))
    (hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ 1) :
    let u : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun z ↦ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)
    let M : ℝ → ℝ := fun t ↦ (hypAreaMeasure {z | t < u z}).toReal
    (∀ t : ℝ, 0 < t → M t = HyperbolicGeometry.diskHypArea {z ∈ ball (0 : ℂ) 1 |
      t < ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)}) ∧
    (∀ t : ℝ, 1 ≤ t → M t = 0) ∧
    IntegrableOn M (Ioi 0) volume ∧
    IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * M t) (Ioi 0) volume ∧
    4 * π * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β = ∫ t in Ioi 0, M t ∧
    4 * π * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
      ((β + 3) / (β + 2)) * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * M t := by
  intro u M
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hq : 0 < p * (β + 3) / (β + 2) := div_pos (mul_pos hp hβ3) hβ2
  have hh_q := memLp_succ_of_norm_rpow_mul_weight_le_one hp hβ hh_holo hh_lp hh_le
  have hu_nn : ∀ z : ℂ, 0 ≤ u z := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · dsimp only [u]
      rw [indicator_of_mem hz]
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h1z.le _)
    · dsimp only [u]
      rw [indicator_of_notMem hz]
  have hu_le1 : ∀ z : ℂ, u z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · dsimp only [u]; rw [indicator_of_mem hz]; exact hh_le z hz
    · dsimp only [u]; rw [indicator_of_notMem hz]; exact zero_le_one
  have hu_mble : Measurable u := by
    have hh_ind : Measurable ((ball (0 : ℂ) 1).indicator h) := by
      classical
      have hm := hh_holo.continuousOn.measurable_piecewise (g := 0)
        continuousOn_const isOpen_ball.measurableSet
      rwa [piecewise_eq_indicator] at hm
    have hm1 : Measurable fun z : ℂ ↦ ‖(ball (0 : ℂ) 1).indicator h z‖ ^ p :=
      hh_ind.norm.pow_const p
    have hm2 : Measurable fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (β + 2) :=
      (measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const _
    have heq : u = (ball (0 : ℂ) 1).indicator
        (fun z ↦ ‖(ball (0 : ℂ) 1).indicator h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [u, hz]
    rw [heq]
    exact (hm1.mul hm2).indicator isOpen_ball.measurableSet
  have hM_set_eq : ∀ t : ℝ, 0 < t →
      {z | t < u z} = {z ∈ ball (0 : ℂ) 1 | t < ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} := by
    intro t ht
    ext z
    simp only [mem_ofPred_eq]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [u, hz]
    · have hu0 : u z = 0 := indicator_of_notMem hz _
      simp [hz, hu0, ht.not_gt]
  have hM_lt_top : ∀ t : ℝ, 0 < t → hypAreaMeasure {z | t < u z} < ∞ ∧
      M t = HyperbolicGeometry.diskHypArea {z ∈ ball (0 : ℂ) 1 |
        t < ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} := by
    intro t ht
    let K : Set ℂ := {z ∈ ball (0 : ℂ) 1 | t ≤ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)}
    have hK : IsCompact K := isCompact_superlevel_norm_rpow_mul_weight hp hβ ht hh_holo hh_lp
    have hKB : K ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
    have hsK : {z | t < u z} ⊆ K := by
      rw [hM_set_eq t ht]
      exact fun z ⟨hzB, htz⟩ ↦ ⟨hzB, htz.le⟩
    have hs_meas : MeasurableSet {z | t < u z} := measurableSet_lt measurable_const hu_mble
    have hhyp := hypAreaMeasure_apply_eq_of_isCompact_subset hK hKB hs_meas hsK
    refine ⟨hhyp.2, ?_⟩
    dsimp only [M]
    rw [hhyp.1, ENNReal.toReal_ofReal (HyperbolicGeometry.diskHypArea_nonneg _), hM_set_eq t ht]
  have hM_ge1 : ∀ t : ℝ, 1 ≤ t → M t = 0 := fun t ht ↦ by
    have hempty : {z | t < u z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hu_le1 z).trans ht
    dsimp only [M]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq_ne : ENNReal.ofReal (p * (β + 3) / (β + 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hint_p : Integrable (fun z ↦ ‖h z‖ ^ p) (weightedDiskAreaMeasure β) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hh_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hint_q : Integrable (fun z ↦ ‖h z‖ ^ (p * (β + 3) / (β + 2)))
      (weightedDiskAreaMeasure (β + 1)) := by
    simpa [ENNReal.toReal_ofReal hq.le] using hh_q.integrable_norm_rpow hq_ne ENNReal.ofReal_ne_top
  have hM_mble : Measurable M :=
    (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
      lt_of_le_of_lt hst h).ennreal_toReal
  have hlc_congr : ∫⁻ t in Ioi 0, hypAreaMeasure {a | t < u a} =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (M t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      (ENNReal.ofReal_toReal (hM_lt_top t ht).1.ne).symm
  have hlint_1 : ENNReal.ofReal (4 * π * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) =
      ∫⁻ z, ENNReal.ofReal (u z) ∂hypAreaMeasure := by
    simpa only [mul_one, Real.rpow_one] using
      lintegral_hypAreaMeasure_rpow_eq_weightedDiskAreaMeasure hβ (mul_one (β + 2)) hu_mble
        (by simpa only [mul_one] using hint_p)
  have hlc1 :=
    lintegral_eq_lintegral_meas_lt hypAreaMeasure (ae_of_all _ hu_nn) hu_mble.aemeasurable
  rw [← hlint_1, hlc_congr] at hlc1
  have hM_int : IntegrableOn M (Ioi 0) volume := by
    refine ⟨hM_mble.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans_lt
      (hlc1.symm.trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hp_eq : 4 * π * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β = ∫ t in Ioi 0, M t := by
    have hM_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] M :=
      ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hM_int hM_nn] at hlc1
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ ENNReal.toReal_nonneg)).mp hlc1
  have hM_rpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * M t) (Ioi 0) volume := by
    refine hM_int.mono' (((measurable_id.pow_const _).mul hM_mble).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    by_cases ht1 : t < 1
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) ENNReal.toReal_nonneg)]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (Real.rpow_le_one ht0.le ht1.le (one_div_nonneg.mpr hβ2.le))
    · rw [not_lt] at ht1
      simp [hM_ge1 t ht1]
  have hq_eq : 4 * π * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
      ((β + 3) / (β + 2)) * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * M t := by
    let α : ℝ := (β + 3) / (β + 2)
    have hα_pos : 0 < α := div_pos hβ3 hβ2
    have hα_sub : α - 1 = 1 / (β + 2) := by dsimp only [α]; field_simp [hβ2.ne']; ring
    have hrel_q : (β + 2) * α = (β + 1) + 2 := by dsimp only [α]; field_simp [hβ2.ne']; ring
    have hint_α : Integrable (fun z ↦ ‖h z‖ ^ (p * α)) (weightedDiskAreaMeasure (β + 1)) := by
      simpa only [α, mul_div_assoc] using hint_q
    have hlint_lhs := lintegral_hypAreaMeasure_rpow_eq_weightedDiskAreaMeasure
      (by linarith : -1 < β + 1) hrel_q hu_mble hint_α
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul hypAreaMeasure (ae_of_all _ hu_nn)
      hu_mble.aemeasurable hα_pos
    rw [← hlint_lhs, hα_sub] at hlc
    have hlc_r :
        ENNReal.ofReal α * ∫⁻ t in Ioi 0,
            hypAreaMeasure {a | t < u a} * ENNReal.ofReal (t ^ (1 / (β + 2))) =
          ENNReal.ofReal (α * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * M t) := by
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ t ^ (1 / (β + 2)) * M t :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_mul hα_pos.le,
        ofReal_integral_eq_lintegral_ofReal hM_rpow_int hnn]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← ENNReal.ofReal_toReal (hM_lt_top t ht).1.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
    rw [hlc_r] at hlc
    have heq_r := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg hα_pos.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) ENNReal.toReal_nonneg))).mp hlc
    simpa [α, mul_div_assoc] using heq_r
  refine ⟨fun t ht ↦ (hM_lt_top t ht).2, hM_ge1, hM_int, hM_rpow_int, hp_eq, hq_eq⟩

private lemma kulikov_normalized_contractivity {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {h : ℂ → ℂ} (hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_lp : MemLp h (ENNReal.ofReal p) (weightedDiskAreaMeasure β))
    (hh0 : ‖h 0‖ = 1)
    (hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ 1) :
    (β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
      ((β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ∧
    (1 < (β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β →
      (β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) <
        ((β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2))) := by
  classical
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint_p : Integrable (fun z ↦ ‖h z‖ ^ p) (weightedDiskAreaMeasure β) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hh_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  set c : ℝ := (β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β
  have hc_ge1 : 1 ≤ c := by
    have h0 := norm_apply_zero_rpow_le_weightedDiskAreaMeasure hp hβ hh_holo hint_p
    rwa [hh0, Real.one_rpow] at h0
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  obtain ⟨hM_eq, hM_ge1, hM_int, hM_rpow_int, hp_lc, hq_lc⟩ :=
    weightedDiskAreaMeasure_integrals_eq_layercake hp hβ hh_holo hh_lp hh_le
  set u : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun z ↦ ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)
  set M : ℝ → ℝ := fun t ↦ (hypAreaMeasure {z | t < u z}).toReal
  let Mc : ℝ → ℝ := fun t ↦ if t < c then 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) else 0
  have hMc_mble : Measurable Mc := by
    have hm1 : Measurable fun t : ℝ ↦ 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) :=
      measurable_const.mul (((measurable_const.div measurable_id).pow_const _).sub measurable_const)
    exact hm1.ite measurableSet_Iio measurable_const
  have hMc_int : IntegrableOn Mc (Ioi 0) volume := by
    have hcongr : IntegrableOn Mc (Ioo 0 c) volume :=
      (integrableOn_Ioo_inv_rpow hβ hc_pos).congr_fun
        (fun t ht ↦ by simp [Mc, ht.2]) measurableSet_Ioo
    have h0 : IntegrableOn Mc (Ici c) volume :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici c) volume).congr_fun
        (fun t (ht : c ≤ t) ↦ by simp [Mc, not_lt.mpr ht]) measurableSet_Ici
    have hunion : Ioo (0 : ℝ) c ∪ Ici c = Ioi 0 := Ioo_union_Ici_eq_Ioi hc_pos
    rw [← hunion]
    exact hcongr.union h0
  have hMc_rpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * Mc t) (Ioi 0) volume := by
    have hi_Ioo : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * Mc t) (Ioo 0 c) volume := by
      have hc0 : ContinuousOn (fun t : ℝ ↦ 4 * π * (c ^ (1 / (β + 2)) - t ^ (1 / (β + 2))))
          (Icc 0 c) :=
        continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦
          Or.inr (one_div_nonneg.mpr hβ2.le)))
      have hint_Icc := (hc0.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
      refine hint_Icc.congr_fun (fun t ⟨ht0, htc⟩ ↦ ?_) measurableSet_Ioo
      simp only [Mc, htc, ↓reduceIte]
      rw [Real.div_rpow hc_pos.le ht0.le]
      have htp : t ^ (1 / (β + 2)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
      field_simp [htp]
    have hi_Ici : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * Mc t) (Ici c) volume :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici c) volume).congr_fun
        (fun t (ht : c ≤ t) ↦ by simp [Mc, not_lt.mpr ht]) measurableSet_Ici
    rw [← Ioo_union_Ici_eq_Ioi hc_pos]
    exact hi_Ioo.union hi_Ici
  have hdisj : Disjoint (Ioo (0 : ℝ) c) (Ici c) :=
    (Set.Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self
  have hMc_int_eq : ∫ t in Ioi 0, Mc t = 4 * π * c / (β + 1) := by
    rw [← Ioo_union_Ici_eq_Ioi hc_pos,
      setIntegral_union hdisj measurableSet_Ici
        ((integrableOn_Ioo_inv_rpow hβ hc_pos).congr_fun (fun t ht ↦ by simp [Mc, ht.2])
          measurableSet_Ioo)
        ((integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici c) volume).congr_fun
          (fun t (ht : c ≤ t) ↦ by simp [Mc, not_lt.mpr ht]) measurableSet_Ici)]
    have h0 : ∫ t in Ici c, Mc t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : c ≤ t) ↦ ?_
      simp [Mc, not_lt.mpr ht]
    rw [h0, add_zero, ← integral_Ioo_inv_rpow hβ hc_pos]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [Mc, ht.2]
  have hMc_rpow_eq : ((β + 3) / (β + 2)) * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * Mc t =
      4 * π * c ^ ((β + 3) / (β + 2)) / (β + 2) := by
    have hsplit : ∫ t in Ioi 0, t ^ (1 / (β + 2)) * Mc t =
        (∫ t in Ioo 0 c, t ^ (1 / (β + 2)) * Mc t) + ∫ t in Ici c, t ^ (1 / (β + 2)) * Mc t := by
      rw [← Ioo_union_Ici_eq_Ioi hc_pos]
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * Mc t) (Ioo 0 c) volume :=
        hMc_rpow_int.mono_set Ioo_subset_Ioi_self
      have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * Mc t) (Ici c) volume :=
        hMc_rpow_int.mono_set (Ici_subset_Ioi.mpr hc_pos)
      exact setIntegral_union hdisj measurableSet_Ici h1 h2
    have h0 : ∫ t in Ici c, t ^ (1 / (β + 2)) * Mc t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : c ≤ t) ↦ ?_
      simp [Mc, not_lt.mpr ht]
    rw [hsplit, h0, add_zero, ← integral_Ioo_rpow_mul_inv_rpow hβ hc_pos]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [Mc, ht.2]
  have hM_sub_Mc_zero : ∫ t in Ioi 0, (M t - Mc t) = 0 := by
    rw [integral_sub hM_int hMc_int, ← hp_lc, hMc_int_eq]
    dsimp only [c]
    field_simp [hβ1.ne']
    ring
  let S : Set ℝ := {t ∈ Ioo 0 1 | Mc t ≤ M t}
  let tStar : ℝ := if S.Nonempty then sSup S else 0
  have htStar_nn : 0 ≤ tStar := by
    dsimp only [tStar]
    split_ifs with hs
    · obtain ⟨t₀, ht₀⟩ := hs
      exact ht₀.1.1.le.trans (le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ht₀)
    · exact le_rfl
  have htStar_le1 : tStar ≤ 1 := by
    dsimp only [tStar]
    split_ifs with hs
    · exact csSup_le hs fun _ h ↦ h.1.2.le
    · exact zero_le_one
  have hMc_mono_formula : ∀ {t : ℝ}, 0 < t → t < c →
      t * (Mc t + 4 * π) ^ (β + 2) = c * (4 * π) ^ (β + 2) := fun {t} ht0 htc ↦ by
    simp only [Mc, htc, ↓reduceIte]
    have halg : 4 * π * ((c / t) ^ (1 / (β + 2)) - 1) + 4 * π =
        (4 * π) * (c / t) ^ (1 / (β + 2)) := by ring
    rw [halg, Real.mul_rpow (by positivity) (Real.rpow_nonneg (div_nonneg hc_pos.le ht0.le) _),
      ← Real.rpow_mul (div_nonneg hc_pos.le ht0.le), one_div_mul_cancel hβ2.ne', Real.rpow_one]
    field_simp [ht0.ne']
  have hbefore : ∀ t : ℝ, 0 < t → t < tStar → Mc t ≤ M t := fun t ht0 htts ↦ by
    have hs_ne : S.Nonempty := by
      by_contra hne
      simp [tStar, hne] at htts
      linarith
    have htts' : t < sSup S := by simpa [tStar, hs_ne] using htts
    obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hs_ne htts'
    have hs0 : 0 < s := hsS.1.1
    have hs1 : s < 1 := hsS.1.2
    have hsc : s < c := hs1.trans_le hc_ge1
    have htc : t < c := hts.trans hsc
    have hmono := kulikov_superlevel_area_mono hp hβ hh_holo hh_lp ht0 hts.le
      ⟨0, mem_ball_self zero_lt_one, by simpa [hh0] using hs1⟩
    rw [← hM_eq t ht0, ← hM_eq s hs0] at hmono
    have hMc_s : c * (4 * π) ^ (β + 2) ≤ s * (M s + 4 * π) ^ (β + 2) := by
      rw [← hMc_mono_formula hs0 hsc]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ (by linarith [hsS.2]) hβ2.le) hs0.le
      have h1 : 0 < (c / s) ^ (1 / (β + 2)) := Real.rpow_pos_of_pos (div_pos hc_pos hs0) _
      have h2 : 1 ≤ (c / s) ^ (1 / (β + 2)) :=
        Real.one_le_rpow ((one_le_div hs0).mpr hsc.le) (one_div_nonneg.mpr hβ2.le)
      have hMc_nn : 0 ≤ Mc s := by
        simp only [Mc, hsc, ↓reduceIte]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
      linarith [Real.pi_pos]
    have hMc_t : t * (Mc t + 4 * π) ^ (β + 2) ≤ t * (M t + 4 * π) ^ (β + 2) :=
      (hMc_mono_formula ht0 htc).symm ▸ (hMc_s.trans hmono)
    have hpow_le : (Mc t + 4 * π) ^ (β + 2) ≤ (M t + 4 * π) ^ (β + 2) :=
      le_of_mul_le_mul_left hMc_t ht0
    have hMc_nn : 0 ≤ Mc t := by
      simp only [Mc, htc, ↓reduceIte]
      have h2 : 1 ≤ (c / t) ^ (1 / (β + 2)) :=
        Real.one_le_rpow ((one_le_div ht0).mpr htc.le) (one_div_nonneg.mpr hβ2.le)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
    have hM_nn : 0 ≤ M t := ENNReal.toReal_nonneg
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [Real.pi_pos]) _) hpow_le
      (one_div_nonneg.mpr hβ2.le)
    rw [← Real.rpow_mul (by linarith [Real.pi_pos]), mul_one_div_cancel hβ2.ne', Real.rpow_one,
      ← Real.rpow_mul (by linarith [Real.pi_pos]), mul_one_div_cancel hβ2.ne',
      Real.rpow_one] at hrpow
    linarith
  have hafter : ∀ t : ℝ, tStar < t → M t ≤ Mc t := fun t htst ↦ by
    by_cases ht1 : t < 1
    · have hnotS : t ∉ S := fun htS ↦ by
        have hne : S.Nonempty := ⟨t, htS⟩
        have hbdd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2.le⟩
        have hle : t ≤ tStar := by
          simpa [tStar, hne] using le_csSup hbdd htS
        linarith
      by_contra hgt
      rw [not_le] at hgt
      exact hnotS ⟨⟨htStar_nn.trans_lt htst, ht1⟩, hgt.le⟩
    · rw [not_lt] at ht1
      rw [hM_ge1 t ht1]
      by_cases htc : t < c
      · simp only [Mc, htc, ↓reduceIte]
        have h2 : 1 ≤ (c / t) ^ (1 / (β + 2)) :=
          Real.one_le_rpow ((one_le_div (htStar_nn.trans_lt htst)).mpr htc.le)
            (one_div_nonneg.mpr hβ2.le)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)
      · simp [Mc, htc]
  have hpt_nonpos : ∀ t ∈ Ioi (0 : ℝ),
      (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t) ≤ 0 := fun t ht ↦ by
    rcases lt_trichotomy t tStar with hlt | rfl | hgt
    · have hf1 : t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2)) ≤ 0 :=
        sub_nonpos.mpr (Real.rpow_le_rpow (le_of_lt ht) hlt.le (one_div_nonneg.mpr hβ2.le))
      have hf2 : 0 ≤ M t - Mc t := sub_nonneg.mpr (hbefore t ht hlt)
      exact mul_nonpos_of_nonpos_of_nonneg hf1 hf2
    · simp
    · have hf1 : 0 ≤ t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2)) :=
        sub_nonneg.mpr (Real.rpow_le_rpow htStar_nn hgt.le (one_div_nonneg.mpr hβ2.le))
      have hf2 : M t - Mc t ≤ 0 := sub_nonpos.mpr (hafter t hgt)
      exact mul_nonpos_of_nonneg_of_nonpos hf1 hf2
  have hdiff_int : IntegrableOn
      (fun t : ℝ ↦ (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t))
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * M t - t ^ (1 / (β + 2)) * Mc t)
        (Ioi 0) volume := hM_rpow_int.sub hMc_rpow_int
    have h2 : IntegrableOn
        (fun t : ℝ ↦ tStar ^ (1 / (β + 2)) * M t - tStar ^ (1 / (β + 2)) * Mc t)
        (Ioi 0) volume := (hM_int.const_mul _).sub (hMc_int.const_mul _)
    exact (h1.sub h2).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_nonpos : ∫ t in Ioi 0,
      (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi hpt_nonpos
  have hint_expand :
      ∫ t in Ioi 0, (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t) =
      (∫ t in Ioi 0, t ^ (1 / (β + 2)) * M t) - ∫ t in Ioi 0, t ^ (1 / (β + 2)) * Mc t := by
    have h1 : ∫ t in Ioi 0, (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t) =
        ∫ t in Ioi 0, ((t ^ (1 / (β + 2)) * M t - t ^ (1 / (β + 2)) * Mc t) -
          tStar ^ (1 / (β + 2)) * (M t - Mc t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have ha : IntegrableOn (fun t : ℝ ↦ t ^ (1 / (β + 2)) * M t - t ^ (1 / (β + 2)) * Mc t)
        (Ioi 0) volume := hM_rpow_int.sub hMc_rpow_int
    have hb : IntegrableOn (fun t : ℝ ↦ tStar ^ (1 / (β + 2)) * (M t - Mc t))
        (Ioi 0) volume := (hM_int.sub hMc_int).const_mul _
    rw [h1, integral_sub ha hb, integral_sub hM_rpow_int hMc_rpow_int, integral_const_mul,
      hM_sub_Mc_zero, mul_zero, sub_zero]
  have hle_main : (β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
      c ^ ((β + 3) / (β + 2)) := by
    rw [hint_expand, sub_nonpos] at hint_nonpos
    have hmul := mul_le_mul_of_nonneg_left hint_nonpos (div_pos hβ3 hβ2).le
    rw [← hq_lc, hMc_rpow_eq] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (β + 2) / (4 * π))
    have hl : (β + 2) / (4 * π) * (4 * π * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2))
        ∂weightedDiskAreaMeasure (β + 1)) =
        (β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) := by
      field_simp [Real.pi_ne_zero]
    have hr : (β + 2) / (4 * π) * (4 * π * c ^ ((β + 3) / (β + 2)) / (β + 2)) =
        c ^ ((β + 3) / (β + 2)) := by
      field_simp [Real.pi_ne_zero, hβ2.ne']
    rwa [hl, hr] at hmul2
  refine ⟨hle_main, fun h1ltc ↦ ?_⟩
  refine lt_of_le_of_ne hle_main fun heq ↦ ?_
  have hint_zero : ∫ t in Ioi 0,
      (-(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) = 0 := by
    have hneg : ∫ t in Ioi 0,
        (-(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) =
        -(∫ t in Ioi 0, (t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hneg, hint_expand]
    have heq' : ((β + 3) / (β + 2)) * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * M t =
        ((β + 3) / (β + 2)) * ∫ t in Ioi 0, t ^ (1 / (β + 2)) * Mc t := by
      rw [← hq_lc, hMc_rpow_eq]
      calc 4 * π * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1)
          = 4 * π / (β + 2) * ((β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2))
              ∂weightedDiskAreaMeasure (β + 1)) := by field_simp [hβ2.ne']
        _ = 4 * π * c ^ ((β + 3) / (β + 2)) / (β + 2) := by rw [heq]; ring
    have hcancel := mul_left_cancel₀ (div_pos hβ3 hβ2).ne' heq'
    linarith
  have hdiff_int_neg : IntegrableOn
      (fun t : ℝ ↦ -(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t))
      (Ioi 0) volume :=
    hdiff_int.neg.congr_fun (fun t _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have hae0 : (fun t : ℝ ↦ -(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) =ᵐ[
      volume.restrict (Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht ↦ by
        change 0 ≤ -(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)
        rw [neg_mul]
        exact neg_nonneg.mpr (hpt_nonpos t ht))
      hdiff_int_neg).mp hint_zero
  have hae_Ioo : (fun t : ℝ ↦ -(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) =ᵐ[
      volume.restrict (Ioo 1 c)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))
      hae0
  have hvol0 : volume (Ioo 1 c) = 0 := by
    rw [← Measure.restrict_apply_self (μ := volume) (s := Ioo 1 c)]
    refine measure_mono_null (fun t (ht : t ∈ Ioo 1 c) ↦ ?_) (ae_iff.mp hae_Ioo)
    have ht1 : 1 < t := ht.1
    have htc : t < c := ht.2
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hM0 : M t = 0 := hM_ge1 t ht1.le
    have hMc_pos : 0 < Mc t := by
      simp only [Mc, htc, ↓reduceIte]
      have hdiv1 : 1 < c / t := (one_lt_div ht0).mpr htc
      have hpow1 : 1 < (c / t) ^ (1 / (β + 2)) :=
        Real.one_lt_rpow hdiv1 (one_div_pos.mpr hβ2)
      exact mul_pos (by positivity) (sub_pos.mpr hpow1)
    have hfac1 : 0 < t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2)) := by
      have hts_lt : tStar < t := htStar_le1.trans_lt ht1
      exact sub_pos.mpr (Real.rpow_lt_rpow htStar_nn hts_lt (one_div_pos.mpr hβ2))
    change (-(t ^ (1 / (β + 2)) - tStar ^ (1 / (β + 2))) * (M t - Mc t)) ≠ (0 : ℝ → ℝ) t
    rw [hM0, zero_sub, neg_mul_neg]
    exact (mul_pos hfac1 hMc_pos).ne'
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
  linarith

/-- **Kulikov contractive weighted Bergman theorem (2022, Theorem 1.1)**: for all `0 < p` and
`-1 < β`, every holomorphic `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` belonging to
`MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)` satisfies:
1. `MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1))`;
2. `(β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
   ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2))`;
3. equality holds if and only if there exist `c : ℂ` and `ζ ∈ Metric.ball (0 : ℂ) 1` such that
   `f z = c * (1 - conj ζ * z) ^ (-2 * (β + 2) / p)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem kulikov_weightedBergman_contractivity {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) ∧
      (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ∧
      ((β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
          ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) ↔
        ∃ c : ℂ, ∃ ζ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
          f z = c * (1 - (starRingEnd ℂ) ζ * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  let _ : Fact (-1 < β + 1) := ⟨by linarith⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hβ2 : 0 < β + 2 := by linarith
  have hβ3 : 0 < β + 3 := by linarith
  have hq : 0 < p * (β + 3) / (β + 2) := div_pos (mul_pos hp hβ3) hβ2
  have hrel_q : (p * (β + 3) / (β + 2)) * (β + 2) = p * ((β + 1) + 2) := by
    field_simp [hβ2.ne']; ring
  by_cases hzero : ∀ z ∈ ball (0 : ℂ) 1, f z = 0
  · have hmem_q :
        MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2))) (weightedDiskAreaMeasure (β + 1)) := by
      refine MemLp.of_bound
        (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hf_holo.continuousOn) 0 ?_
      filter_upwards [ae_mem_ball_weightedDiskAreaMeasure (β + 1)] with z hz
      simp [hzero z hz]
    have hi_p : ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β = 0 := by
      refine integral_eq_zero_of_ae (ae_mem_ball_weightedDiskAreaMeasure β |>.mono fun z hz ↦ ?_)
      simp [hzero z hz, Real.zero_rpow hp.ne']
    have hi_q : ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) = 0 := by
      refine integral_eq_zero_of_ae
        (ae_mem_ball_weightedDiskAreaMeasure (β + 1) |>.mono fun z hz ↦ ?_)
      simp [hzero z hz, Real.zero_rpow hq.ne']
    have heq : (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) := by
      rw [hi_p, hi_q, mul_zero, mul_zero, Real.zero_rpow (div_pos hβ3 hβ2).ne']
    refine ⟨hmem_q, heq.le, ⟨fun _ ↦ ⟨0, 0, mem_ball_self zero_lt_one, fun z hz ↦ by
      simp [hzero z hz]⟩, fun _ ↦ heq⟩⟩
  · push Not at hzero
    obtain ⟨z₀, hz₀B, hmax⟩ := exists_isMaxOn_norm_rpow_mul_weight hp hβ hf_holo hf_lp
    have hfz₀ : f z₀ ≠ 0 := by
      obtain ⟨w, hwB, hfw⟩ := hzero
      have hpos : 0 < ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2) :=
        mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfw) _)
          (Real.rpow_pos_of_pos (by nlinarith [mem_ball_zero_iff.mp hwB, norm_nonneg w]) _)
      have hmax0 := hpos.trans_le (hmax w hwB)
      intro h0
      simp [h0, Real.zero_rpow hp.ne'] at hmax0
    let g : ℂ → ℂ := weightedMoebiusTransform p β z₀ f
    have hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      differentiableOn_weightedMoebiusTransform hz₀B hf_holo
    have hg_lp : MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure β) :=
      (memLp_weightedMoebiusTransform_iff hp hp hβ hβ rfl hz₀B hf_holo).mpr hf_lp
    have hg0_ne : g 0 ≠ 0 := by
      dsimp only [g]
      rw [weightedMoebiusTransform_apply_zero]
      have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz₀B, norm_nonneg z₀]
      exact mul_ne_zero hfz₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1z₀ _).ne')
    have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0_ne
    let h : ℂ → ℂ := fun z ↦ (g 0)⁻¹ * g z
    have hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      (differentiableOn_const _).mul hg_holo
    have hh_lp : MemLp h (ENNReal.ofReal p) (weightedDiskAreaMeasure β) := hg_lp.const_mul _
    have hh0 : ‖h 0‖ = 1 := by simp [h, inv_mul_cancel₀ hg0_pos.ne']
    have hg0_pow_eq : ‖g 0‖ ^ p = ‖f z₀‖ ^ p * (1 - ‖z₀‖ ^ 2) ^ (β + 2) := by
      have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz₀B, norm_nonneg z₀]
      dsimp only [g]
      rw [weightedMoebiusTransform_apply_zero, norm_mul,
        Complex.norm_of_nonneg (Real.rpow_nonneg h1z₀.le _),
        Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1z₀.le _), ← Real.rpow_mul h1z₀.le,
        div_mul_cancel₀ (β + 2) hp.ne']
    have hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ 1 := fun z hz ↦ by
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hg_max : ‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ ‖g 0‖ ^ p := by
        dsimp only [g]
        rw [weightedMoebiusTransform_norm_rpow_mul_weight_eq hp rfl hz₀B hz f, hg0_pow_eq]
        have hmem_z : (z + z₀) / (1 + (starRingEnd ℂ) z₀ * z) ∈ ball (0 : ℂ) 1 := by
          have hz₀' : ‖-z₀‖ < 1 := by simpa using mem_ball_zero_iff.mp hz₀B
          simpa [sub_neg_eq_add, map_neg, neg_mul] using
            TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀' hz
        exact hmax _ hmem_z
      have hpow_pos : 0 < ‖g 0‖ ^ p := Real.rpow_pos_of_pos hg0_pos p
      dsimp only [h]
      rw [norm_mul, norm_inv, Real.mul_rpow (inv_nonneg.mpr hg0_pos.le) (norm_nonneg _),
        Real.inv_rpow hg0_pos.le, mul_assoc, ← div_eq_inv_mul, div_le_one hpow_pos]
      exact hg_max
    obtain ⟨hh_norm_le, hh_strict⟩ := kulikov_normalized_contractivity hp hβ hh_holo hh_lp hh0 hh_le
    have hh_q := memLp_succ_of_norm_rpow_mul_weight_le_one hp hβ hh_holo hh_lp hh_le
    have hg_q : MemLp g (ENNReal.ofReal (p * (β + 3) / (β + 2)))
        (weightedDiskAreaMeasure (β + 1)) := by
      have hg_eq : g = fun z ↦ g 0 * h z := by ext z; simp [h, mul_inv_cancel_left₀ hg0_ne]
      rw [hg_eq]
      exact hh_q.const_mul (g 0)
    have hf_q : MemLp f (ENNReal.ofReal (p * (β + 3) / (β + 2)))
        (weightedDiskAreaMeasure (β + 1)) :=
      (memLp_weightedMoebiusTransform_iff hp hq hβ (by linarith) hrel_q hz₀B hf_holo).mp hg_q
    have hint_f_p : ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β =
        ‖g 0‖ ^ p * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β := by
      have hgi := integral_norm_rpow_weightedMoebiusTransform (β := β) (γ := β) hp rfl hz₀B f
      rw [← hgi]
      have hc : ∫ z, ‖g z‖ ^ p ∂weightedDiskAreaMeasure β =
          ∫ z, ‖g 0‖ ^ p * ‖h z‖ ^ p ∂weightedDiskAreaMeasure β := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [h]
        rw [norm_mul, norm_inv, Real.mul_rpow (inv_nonneg.mpr hg0_pos.le) (norm_nonneg _),
          Real.inv_rpow hg0_pos.le]
        have hpos : 0 < ‖g 0‖ ^ p := Real.rpow_pos_of_pos hg0_pos p
        field_simp [hpos.ne']
      rw [hc, integral_const_mul]
    have hint_f_q : ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
        ‖g 0‖ ^ (p * (β + 3) / (β + 2)) *
          ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) := by
      have hgi := integral_norm_rpow_weightedMoebiusTransform hp hrel_q hz₀B f
      rw [← hgi]
      have hc : ∫ z, ‖g z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
          ∫ z, ‖g 0‖ ^ (p * (β + 3) / (β + 2)) * ‖h z‖ ^ (p * (β + 3) / (β + 2))
            ∂weightedDiskAreaMeasure (β + 1) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [h]
        rw [norm_mul, norm_inv, Real.mul_rpow (inv_nonneg.mpr hg0_pos.le) (norm_nonneg _),
          Real.inv_rpow hg0_pos.le]
        have hpos : 0 < ‖g 0‖ ^ (p * (β + 3) / (β + 2)) := Real.rpow_pos_of_pos hg0_pos _
        field_simp [hpos.ne']
      rw [hc, integral_const_mul]
    have hpow_g0 : (‖g 0‖ ^ p) ^ ((β + 3) / (β + 2)) = ‖g 0‖ ^ (p * (β + 3) / (β + 2)) := by
      rw [← Real.rpow_mul hg0_pos.le, mul_div_assoc]
    have hscale_lhs :
        (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) =
        ‖g 0‖ ^ (p * (β + 3) / (β + 2)) *
          ((β + 2) * ∫ z, ‖h z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1)) := by
      rw [hint_f_q]; ring
    have hscale_rhs :
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) =
        ‖g 0‖ ^ (p * (β + 3) / (β + 2)) *
          ((β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) := by
      rw [hint_f_p, show (β + 1) * (‖g 0‖ ^ p * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) =
          ‖g 0‖ ^ p * ((β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β) by ring,
        Real.mul_rpow (Real.rpow_nonneg hg0_pos.le _) (mul_nonneg hβ1.le
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)), hpow_g0]
    have hf_le :
        (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) ≤
        ((β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β) ^ ((β + 3) / (β + 2)) := by
      rw [hscale_lhs, hscale_rhs]
      exact mul_le_mul_of_nonneg_left hh_norm_le (Real.rpow_nonneg hg0_pos.le _)
    refine ⟨hf_q, hf_le, ?_⟩
    constructor
    · intro heq
      rw [hscale_lhs, hscale_rhs] at heq
      have hheq := mul_left_cancel₀ (Real.rpow_pos_of_pos hg0_pos _).ne' heq
      have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
      have hh_int : Integrable (fun z ↦ ‖h z‖ ^ p) (weightedDiskAreaMeasure β) := by
        simpa [ENNReal.toReal_ofReal hp.le] using
          hh_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
      have hc1 : (β + 1) * ∫ z, ‖h z‖ ^ p ∂weightedDiskAreaMeasure β = 1 := by
        have h0 := norm_apply_zero_rpow_le_weightedDiskAreaMeasure hp hβ hh_holo hh_int
        rw [hh0, Real.one_rpow] at h0
        rcases eq_or_lt_of_le h0 with h1 | hgt
        · exact h1.symm
        · exfalso; exact (hh_strict hgt).ne hheq
      have hconst_h : ∀ z ∈ ball (0 : ℂ) 1, h z = h 0 :=
        const_of_norm_apply_zero_rpow_eq_weightedDiskAreaMeasure hp hβ hh_holo hh_int
          (by rw [hh0, Real.one_rpow, hc1])
      have hconst_g : ∀ z ∈ ball (0 : ℂ) 1, g z = g 0 := fun z hz ↦ by
        have h1 := congrArg (fun w : ℂ ↦ g 0 * w) (hconst_h z hz)
        simpa [h, mul_inv_cancel_left₀ hg0_ne] using h1
      obtain ⟨c, hfz⟩ := exists_kernel_of_weightedMoebiusTransform_eq_const hz₀B hconst_g
      exact ⟨c, z₀, hz₀B, hfz⟩
    · rintro ⟨c, ζ, hζB, hfz⟩
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζB
      have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      let k₀ : ℝ := ‖c‖ * (1 - ‖ζ‖ ^ 2) ^ (-((β + 2) / p))
      have hk₀_nn : 0 ≤ k₀ := mul_nonneg (norm_nonneg c) (Real.rpow_nonneg h1ζ.le _)
      have hk_norm : ∀ w ∈ ball (0 : ℂ) 1, ‖weightedMoebiusTransform p β ζ f w‖ = k₀ :=
        fun w hw ↦ by
          let ψ : ℂ → ℂ := fun y ↦ (y + ζ) / (1 + (starRingEnd ℂ) ζ * y)
          have hψ_mem : ψ w ∈ ball (0 : ℂ) 1 := by
            simpa [ψ, sub_neg_eq_add, map_neg, neg_mul] using
              TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -ζ)
                (by simpa using hζ1) hw
          have hden_w_re : 0 < (1 + (starRingEnd ℂ) ζ * w).re := by
            have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            have hprod : ‖(starRingEnd ℂ) ζ * w‖ < 1 := by
              rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg ζ, norm_nonneg w]
            have hre := Complex.abs_re_le_norm ((starRingEnd ℂ) ζ * w)
            simp only [add_re, one_re]
            linarith [(abs_lt.mp (hre.trans_lt hprod)).1]
          have hden_w_ne : 1 + (starRingEnd ℂ) ζ * w ≠ 0 := by
            intro h0; rw [h0, zero_re] at hden_w_re; exact lt_irrefl 0 hden_w_re
          have hnum_ne : 1 - (starRingEnd ℂ) ζ * ψ w ≠ 0 := by
            intro h0
            have hz1 : ‖ψ w‖ < 1 := mem_ball_zero_iff.mp hψ_mem
            have hprod : ‖(starRingEnd ℂ) ζ * ψ w‖ < 1 := by
              rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg ζ, norm_nonneg (ψ w)]
            have heq1 : 1 = (starRingEnd ℂ) ζ * ψ w := sub_eq_zero.mp h0
            have hn : ‖(1 : ℂ)‖ = ‖(starRingEnd ℂ) ζ * ψ w‖ := congrArg norm heq1
            rw [norm_one] at hn
            linarith
          have hrel_den : 1 - (starRingEnd ℂ) ζ * ψ w =
              ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / (1 + (starRingEnd ℂ) ζ * w) := by
            dsimp only [ψ]
            have hζζ : (starRingEnd ℂ) ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
              simp [Complex.conj_mul']
            rw [eq_div_iff hden_w_ne, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden_w_ne]
            calc 1 + (starRingEnd ℂ) ζ * w - (starRingEnd ℂ) ζ * (w + ζ)
                = 1 - (starRingEnd ℂ) ζ * ζ := by ring
              _ = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by rw [hζζ]; push_cast; ring
          have hcp1 : ‖(1 - (starRingEnd ℂ) ζ * ψ w) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ =
              ((1 - ‖ζ‖ ^ 2) / ‖1 + (starRingEnd ℂ) ζ * w‖) ^ (-(2 * (β + 2) / p)) := by
            rw [Complex.norm_cpow_of_ne_zero hnum_ne]
            simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
            rw [hrel_den, norm_div, Complex.norm_of_nonneg h1ζ.le]
          have hcp2 : ‖(1 + (starRingEnd ℂ) ζ * w) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ =
              ‖1 + (starRingEnd ℂ) ζ * w‖ ^ (-(2 * (β + 2) / p)) := by
            rw [Complex.norm_cpow_of_ne_zero hden_w_ne]
            simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
          rw [weightedMoebiusTransform_apply]
          change ‖f (ψ w) * (((1 - ‖ζ‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
            (1 + (starRingEnd ℂ) ζ * w) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ = k₀
          rw [hfz (ψ w) hψ_mem, norm_mul, norm_mul, norm_mul, hcp1, hcp2,
            Complex.norm_of_nonneg (Real.rpow_nonneg h1ζ.le _),
            Real.div_rpow h1ζ.le (norm_nonneg _)]
          have hdw_pos : 0 < ‖1 + (starRingEnd ℂ) ζ * w‖ := norm_pos_iff.mpr hden_w_ne
          have hcancel : ‖1 + (starRingEnd ℂ) ζ * w‖ ^ (-(2 * (β + 2) / p)) ≠ 0 :=
            (Real.rpow_pos_of_pos hdw_pos _).ne'
          calc ‖c‖ * ((1 - ‖ζ‖ ^ 2) ^ (-(2 * (β + 2) / p)) /
                ‖1 + (starRingEnd ℂ) ζ * w‖ ^ (-(2 * (β + 2) / p))) *
              (1 - ‖ζ‖ ^ 2) ^ ((β + 2) / p) *
              ‖1 + (starRingEnd ℂ) ζ * w‖ ^ (-(2 * (β + 2) / p))
              = ‖c‖ * ((1 - ‖ζ‖ ^ 2) ^ (-(2 * (β + 2) / p)) * (1 - ‖ζ‖ ^ 2) ^ ((β + 2) / p)) := by
                field_simp [hcancel]
            _ = k₀ := by
                rw [← Real.rpow_add h1ζ]
                congr 2
                ring
      have hp_eval : (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β = k₀ ^ p := by
        rw [← integral_norm_rpow_weightedMoebiusTransform (β := β) (γ := β) hp rfl hζB f]
        have hc_int : ∫ w, ‖weightedMoebiusTransform p β ζ f w‖ ^ p ∂weightedDiskAreaMeasure β =
            ∫ _w, k₀ ^ p ∂weightedDiskAreaMeasure β :=
          integral_congr_ae (ae_mem_ball_weightedDiskAreaMeasure β |>.mono fun w hw ↦ by
            dsimp only; rw [hk_norm w hw])
        rw [hc_int, integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hβ1.ne', one_mul]
      have hq_eval : (β + 2) * ∫ z, ‖f z‖ ^ (p * (β + 3) / (β + 2))
          ∂weightedDiskAreaMeasure (β + 1) = k₀ ^ (p * (β + 3) / (β + 2)) := by
        rw [← integral_norm_rpow_weightedMoebiusTransform hp hrel_q hζB f]
        have hc_int : ∫ w, ‖weightedMoebiusTransform p β ζ f w‖ ^ (p * (β + 3) / (β + 2))
            ∂weightedDiskAreaMeasure (β + 1) =
            ∫ _w, k₀ ^ (p * (β + 3) / (β + 2)) ∂weightedDiskAreaMeasure (β + 1) :=
          integral_congr_ae (ae_mem_ball_weightedDiskAreaMeasure (β + 1) |>.mono fun w hw ↦ by
            dsimp only; rw [hk_norm w hw])
        rw [hc_int, integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul,
          show (β + 1) + 1 = β + 2 by ring, ← mul_assoc, mul_inv_cancel₀ hβ2.ne', one_mul]
      rw [hp_eval, hq_eval, ← Real.rpow_mul hk₀_nn, mul_div_assoc]

end ContractiveInequality

end Complex
