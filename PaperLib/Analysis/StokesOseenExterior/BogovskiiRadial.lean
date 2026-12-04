/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiRaw

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Representation and Weak-Singularity Integration by Parts for `bogovskiiRaw`

This module decomposes `bogovskiiRawCoord` into a Calderón--Zygmund radial part (homogeneous of
degree $-2$) and a weakly singular remainder (order $\|z\|^{-1} + 1$), establishes weak-singularity
integration by parts on $\mathbb{R}^3$ for compactly supported $C^1(\mathbb{R}^3 \setminus \{0\})$
kernels with $\|K(z)\| \le C_0 \|z\|^{-1}$ and $\|\partial_v K(z)\| \le C_1 \|z\|^{-2}$, and
proves uniform kernel derivative bounds for the weakly singular remainder.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.bogovskiiRawCoord_eq_radial_sum`: radial decomposition of
  `bogovskiiRawCoord`.
* `PaperLib.Analysis.StokesOseenExterior.integral_weakSingKernel_fderiv_eq`: weak-singularity
  integration by parts on $\mathbb{R}^3$ in an arbitrary normed algebra along any direction $v$.
* `PaperLib.Analysis.StokesOseenExterior.integral_kernel_mul_partialDerivComplex_eq`:
  complex coordinate specialization of weak-singularity integration by parts on $\mathbb{R}^3$.
* `PaperLib.Analysis.StokesOseenExterior.exists_bogovskiiRemainderKernel_bounds`: uniform
  derivative bounds for the weakly singular remainder kernel.
-/

public section

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open MeasureTheory Metric Set Filter Topology TauCeti.PDE
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

/-! ### Support Geometry and Radial Representation -/

/-- If `x - z ∈ ball 0 R₀` and `x + t • z ∈ ball 0 R₀` with `0 ≤ t`,
then `(1 + t) * ‖z‖ < 2 * R₀`. -/
private lemma one_add_mul_norm_lt_of_mem_ball {x z : Euclid3} {t R₀ : ℝ} (ht : 0 ≤ t)
    (h1 : x - z ∈ ball 0 R₀) (h2 : x + t • z ∈ ball 0 R₀) :
    (1 + t) * ‖z‖ < 2 * R₀ := by
  have hdiff : (x + t • z) - (x - z) = (1 + t) • z := by
    rw [add_smul, one_smul]; abel
  have hnorm : ‖(1 + t) • z‖ = (1 + t) * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [← hnorm, ← hdiff]
  calc ‖(x + t • z) - (x - z)‖
      ≤ ‖x + t • z‖ + ‖x - z‖ := norm_sub_le _ _
    _ < R₀ + R₀ := add_lt_add (mem_ball_zero_iff.mp h2) (mem_ball_zero_iff.mp h1)
    _ = 2 * R₀ := by ring

/-- Exact radial-sum representation of `bogovskiiRawCoord` separating the `‖z‖⁻²` Calderón--Zygmund
part from the weakly singular `‖z‖⁻¹ + 1` part. -/
theorem bogovskiiRawCoord_eq_radial_sum {η : Euclid3 → ℝ} (hη : Continuous η)
    {h : Euclid3 → ℂ} (hh : Continuous h) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hηR : tsupport η ⊆ ball 0 R₀) (hhR : tsupport h ⊆ ball 0 R₀)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ1 : ∀ r : ℝ, |r| ≤ 2 * R₀ → ψ r = 1)
    (j : Fin 3) (x : Euclid3) :
    bogovskiiRawCoord η h j x =
      (∫ ρ in Ioo (0 : ℝ) (2 * R₀), ((ρ ^ 2 : ℝ) : ℂ) *
        ∫ z : Euclid3, ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) *
          (η (x + (ρ / ‖z‖) • z) : ℂ) * h (x - z)) +
      (∫ ρ in Ioo (0 : ℝ) (2 * R₀),
        ∫ z : Euclid3, ((ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) : ℝ) : ℂ) *
          (η (x + (ρ / ‖z‖) • z) : ℂ) * h (x - z)) := by
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  have hhs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport h).trans (hhR.trans ball_subset_closedBall))
  obtain ⟨Mη, hMη⟩ := hη.norm.bddAbove_range_of_hasCompactSupport hηs.norm
  obtain ⟨Mh, hMh⟩ := hh.norm.bddAbove_range_of_hasCompactSupport hhs.norm
  have hMη0 : 0 ≤ Mη := (norm_nonneg (η 0)).trans (hMη ⟨0, rfl⟩)
  have hMh0 : 0 ≤ Mh := (norm_nonneg (h 0)).trans (hMh ⟨0, rfl⟩)
  let B := ball (0 : Euclid3) (2 * R₀)
  let Φ : ℝ × Euclid3 → ℂ := fun p ↦
    ((1 + p.1) ^ 2 : ℂ) * (h (x - p.2) * (η (x + p.1 • p.2) : ℂ) * (p.2 j : ℂ))
  have hΦ_supp : ∀ {t : ℝ} {z : Euclid3}, 0 ≤ t → Φ (t, z) ≠ 0 →
      z ∈ B ∧ t * ‖z‖ < 2 * R₀ := by
    intro t z ht hne
    have hh_ne : h (x - z) ≠ 0 := by intro h0; apply hne; simp [Φ, h0]
    have hη_ne : η (x + t • z) ≠ 0 := by intro h0; apply hne; simp [Φ, h0]
    have hlt := one_add_mul_norm_lt_of_mem_ball ht (hhR (subset_tsupport h hh_ne))
      (hηR (subset_tsupport η hη_ne))
    exact ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z]), by nlinarith [norm_nonneg z]⟩
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.add (Complex.continuous_ofReal.comp continuous_fst)).pow 2).mul
      (((hh.comp (continuous_const.sub continuous_snd)).mul
        (Complex.continuous_ofReal.comp
          (hη.comp (continuous_const.add (continuous_fst.smul continuous_snd))))).mul
        (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd)))
  have hΦ_int_t : ∀ z ∈ B, z ≠ 0 → IntegrableOn (fun t : ℝ ↦ Φ (t, z)) (Ioi 0) volume := by
    intro z _ hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Φ (t, z)) =
        (Ioc (0 : ℝ) (2 * R₀ / ‖z‖)).indicator (fun t : ℝ ↦ Φ (t, z)) := by
      ext t
      by_cases ht0 : 0 < t
      · by_cases htle : t ≤ 2 * R₀ / ‖z‖
        · rw [indicator_of_mem ht0, indicator_of_mem (⟨ht0, htle⟩ : t ∈ Ioc 0 (2 * R₀ / ‖z‖))]
        · rw [indicator_of_mem ht0,
            indicator_of_notMem (fun h' : t ∈ Ioc 0 (2 * R₀ / ‖z‖) ↦ htle h'.2)]
          by_contra hne
          exact htle ((lt_div_iff₀ hzn).mpr (hΦ_supp ht0.le hne).2).le
      · rw [indicator_of_notMem ht0,
          indicator_of_notMem (fun h' : t ∈ Ioc 0 (2 * R₀ / ‖z‖) ↦ ht0 h'.1)]
    rw [hind, integrable_indicator_iff measurableSet_Ioc]
    exact ((hΦ_cont.comp
      (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hne0_B : ∀ᵐ z ∂(volume.restrict B), z ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)))
  have hΦ_prod : Integrable Φ ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict B)) := by
    rw [integrable_prod_iff' hΦ_cont.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball, hne0_B] with z hzB hz0
      exact hΦ_int_t z hzB hz0
    · refine ((integrableOn_norm_rpow_neg_two_ball (2 * R₀)).const_mul
        (32 * R₀ ^ 3 * Mh * Mη)).mono'
        hΦ_cont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, hne0_B] with z hzB hz0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzlt : ‖z‖ < 2 * R₀ := mem_ball_zero_iff.mp hzB
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hind : (fun t : ℝ ↦ ‖Φ (t, z)‖) =ᵐ[volume.restrict (Ioi 0)]
          (Ioc (0 : ℝ) (2 * R₀ / ‖z‖)).indicator (fun t : ℝ ↦ ‖Φ (t, z)‖) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases htle : t ≤ 2 * R₀ / ‖z‖
        · rw [indicator_of_mem (⟨ht, htle⟩ : t ∈ Ioc (0 : ℝ) (2 * R₀ / ‖z‖))]
        · rw [indicator_of_notMem (fun h' : t ∈ Ioc (0 : ℝ) (2 * R₀ / ‖z‖) ↦ htle h'.2),
            norm_eq_zero]
          by_contra hne
          exact htle ((lt_div_iff₀ hzn).mpr (hΦ_supp ht.le hne).2).le
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
      have hpt : ∀ t ∈ Ioc (0 : ℝ) (2 * R₀ / ‖z‖),
          ‖Φ (t, z)‖ ≤ (1 + 2 * R₀ / ‖z‖) ^ 2 * Mh * Mη * ‖z‖ := by
        intro t ht
        have h1s : ‖((1 + t) ^ 2 : ℂ)‖ = (1 + t) ^ 2 := by
          rw [norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [ht.1])]
        have hzj : ‖(z j : ℂ)‖ ≤ ‖z‖ := by
          rw [Complex.norm_real]; exact PiLp.norm_apply_le z j
        have hηb : ‖(η (x + t • z) : ℂ)‖ ≤ Mη := by
          rw [Complex.norm_real]; exact hMη ⟨x + t • z, rfl⟩
        calc ‖Φ (t, z)‖
            = (1 + t) ^ 2 * (‖h (x - z)‖ * ‖(η (x + t • z) : ℂ)‖ * ‖(z j : ℂ)‖) := by
              simp only [Φ, norm_mul, h1s]
          _ ≤ (1 + 2 * R₀ / ‖z‖) ^ 2 * (Mh * Mη * ‖z‖) := by
              gcongr
              · linarith [ht.1]
              · exact ht.2
              · exact hMh ⟨x - z, rfl⟩
          _ = (1 + 2 * R₀ / ‖z‖) ^ 2 * Mh * Mη * ‖z‖ := by ring
      have hbd := setIntegral_mono_on ((hΦ_int_t z hzB hz0).mono_set Ioc_subset_Ioi_self).norm
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc hpt
      refine hbd.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
      have h1le : (1 : ℝ) ≤ 2 * R₀ / ‖z‖ := (one_le_div hzn).mpr hzlt.le
      have hsum : 1 + 2 * R₀ / ‖z‖ ≤ 4 * R₀ / ‖z‖ := by
        rw [show 4 * R₀ / ‖z‖ = 2 * R₀ / ‖z‖ + 2 * R₀ / ‖z‖ by ring]; linarith
      have hsq : (1 + 2 * R₀ / ‖z‖) ^ 2 ≤ (4 * R₀ / ‖z‖) ^ 2 := by nlinarith
      have hrpow : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hzn.le]; norm_cast
      rw [hrpow]
      have hcalc : (2 * R₀ / ‖z‖) * ((1 + 2 * R₀ / ‖z‖) ^ 2 * Mh * Mη * ‖z‖) ≤
          (2 * R₀ / ‖z‖) * ((4 * R₀ / ‖z‖) ^ 2 * Mh * Mη * ‖z‖) := by gcongr
      refine hcalc.trans_eq ?_
      field_simp [hzn.ne']; ring
  -- Step 1: Split `bogovskiiRawCoord` into `Ioo 0 1` and `Ioi 1`.
  have hraw_eq : bogovskiiRawCoord η h j x =
      (∫ s in Ioo (0 : ℝ) 1, ∫ z in B, Φ (s, z)) +
      (∫ t in Ioi (1 : ℝ), ∫ z in B, Φ (t, z)) := by
    rw [bogovskiiRawCoord_apply, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
    let g1 : ℝ → ℂ := fun s ↦ ((1 + s) ^ 2 : ℂ) *
      ∫ w : Euclid3, h (x + w) * (η (x - s • w) : ℂ) * (w j : ℂ)
    let g2 : ℝ → ℂ := fun s ↦ ((1 + s) ^ 2 : ℂ) *
      ∫ w : Euclid3, h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ)
    have hsplit : ∀ s ∈ Ioo (0 : ℝ) 1,
        ((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
          (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) =
        g1 s + g2 s := by
      intro s hs
      have hint1 : Integrable (fun w : Euclid3 ↦ h (x + w) * (η (x - s • w) : ℂ) * (w j : ℂ)) :=
        (((hh.comp (continuous_const.add continuous_id)).mul
          (Complex.continuous_ofReal.comp
            (hη.comp (continuous_const.sub (continuous_const_smul s))))).mul
          (Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 _ j))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀))
            fun w hw ↦ by
              rw [Function.mem_support] at hw; by_contra hnot
              have hne_h : h (x + w) ≠ 0 := by intro h0; apply hw; simp [h0]
              have hne_η : η (x - s • w) ≠ 0 := by intro h0; apply hw; simp [h0]
              have h1 := mem_ball_zero_iff.mp (hhR (subset_tsupport h hne_h))
              have h2 := mem_ball_zero_iff.mp (hηR (subset_tsupport η hne_η))
              have hsub : (x + w) - (x - s • w) = (1 + s) • w := by
                rw [add_smul, one_smul]; abel
              have hlt : (1 + s) * ‖w‖ < 2 * R₀ := by
                have hns : ‖(1 + s) • w‖ = (1 + s) * ‖w‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
                rw [← hns, ← hsub]
                calc ‖(x + w) - (x - s • w)‖ ≤ ‖x + w‖ + ‖x - s • w‖ := norm_sub_le _ _
                  _ < R₀ + R₀ := add_lt_add h1 h2
                  _ = 2 * R₀ := by ring
              exact hnot (mem_closedBall_zero_iff.mpr (by nlinarith [hs.1, norm_nonneg w])))
      have hint2 : Integrable (fun w : Euclid3 ↦ h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ)) :=
        (((hh.comp (continuous_const.add (continuous_const_smul s))).mul
          (Complex.continuous_ofReal.comp
            (hη.comp (continuous_const.sub continuous_id)))).mul
          (Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 _ j))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀))
            fun w hw ↦ by
              rw [Function.mem_support] at hw; by_contra hnot
              have hne_h : h (x + s • w) ≠ 0 := by intro h0; apply hw; simp [h0]
              have hne_η : η (x - w) ≠ 0 := by intro h0; apply hw; simp [h0]
              have h1 := mem_ball_zero_iff.mp (hhR (subset_tsupport h hne_h))
              have h2 := mem_ball_zero_iff.mp (hηR (subset_tsupport η hne_η))
              have hsub : (x + s • w) - (x - w) = (1 + s) • w := by
                rw [add_smul, one_smul]; abel
              have hlt : (1 + s) * ‖w‖ < 2 * R₀ := by
                have hns : ‖(1 + s) • w‖ = (1 + s) * ‖w‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
                rw [← hns, ← hsub]
                calc ‖(x + s • w) - (x - w)‖ ≤ ‖x + s • w‖ + ‖x - w‖ := norm_sub_le _ _
                  _ < R₀ + R₀ := add_lt_add h1 h2
                  _ = 2 * R₀ := by ring
              exact hnot (mem_closedBall_zero_iff.mpr (by nlinarith [hs.1, norm_nonneg w])))
      have hadd_f : (fun w : Euclid3 ↦
            (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) =
          fun w ↦ h (x + w) * (η (x - s • w) : ℂ) * (w j : ℂ) +
            h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ) := by ext w; ring
      rw [hadd_f, integral_add hint1 hint2, mul_add]
    have hg1_eq : ∀ s ∈ Ioo (0 : ℝ) 1, g1 s = -∫ z in B, Φ (s, z) := by
      intro s hs
      dsimp only [g1]
      rw [← integral_neg_eq_self (fun w : Euclid3 ↦ h (x + w) * (η (x - s • w) : ℂ) * (w j : ℂ))]
      have hsimp : (fun z : Euclid3 ↦ h (x + -z) * (η (x - s • -z) : ℂ) * ((-z) j : ℂ)) =
          fun z : Euclid3 ↦ -(h (x - z) * (η (x + s • z) : ℂ) * (z j : ℂ)) := by
        ext z; simp only [sub_eq_add_neg, smul_neg, neg_neg, PiLp.neg_apply,
          Complex.ofReal_neg]; ring
      rw [hsimp, integral_neg, mul_neg, ← integral_const_mul]
      congr 1
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]; by_contra hne; exact hz (hΦ_supp hs.1.le hne).1
    have hg2_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
        g2 s = -(((s ^ 2)⁻¹ : ℝ) • ∫ z in B, Φ (s⁻¹, z)) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      dsimp only [g2]
      have hsc := Measure.integral_comp_smul (μ := (volume : Measure Euclid3))
        (fun w : Euclid3 ↦ h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ)) (-s⁻¹)
      have hdet : |((-s⁻¹) ^ Module.finrank ℝ Euclid3)⁻¹| = s ^ 3 := by
        rw [finrank_euclideanSpace_fin, neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num,
          neg_one_mul, inv_neg, abs_neg, inv_pow, inv_inv, abs_of_pos (pow_pos hs0 3)]
      rw [hdet, Complex.real_smul] at hsc
      have hsub_w : (∫ w : Euclid3, h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ)) =
          ((s ^ 3)⁻¹ : ℝ) * ∫ z : Euclid3,
            h (x + s • ((-s⁻¹) • z)) * (η (x - (-s⁻¹) • z) : ℂ) * (((-s⁻¹) • z) j : ℂ) := by
        rw [hsc, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos hs0 3).ne',
          Complex.ofReal_one, one_mul]
      rw [hsub_w]
      have hsimp : (fun z : Euclid3 ↦
            h (x + s • ((-s⁻¹) • z)) * (η (x - (-s⁻¹) • z) : ℂ) * (((-s⁻¹) • z) j : ℂ)) =
          fun z : Euclid3 ↦ -(s⁻¹ : ℂ) * (h (x - z) * (η (x + s⁻¹ • z) : ℂ) * (z j : ℂ)) := by
        ext z
        have h1 : x + s • ((-s⁻¹) • z) = x - z := by
          rw [smul_smul, mul_neg, mul_inv_cancel₀ hs0.ne', neg_one_smul, sub_eq_add_neg]
        have h2 : x - (-s⁻¹) • z = x + s⁻¹ • z := by rw [neg_smul, sub_neg_eq_add]
        rw [h1, h2, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_inv]; ring
      rw [hsimp, integral_const_mul, Complex.real_smul]
      have hcoeff : ((1 + s) ^ 2 : ℂ) * (((s ^ 3)⁻¹ : ℝ) : ℂ) * (-(s⁻¹ : ℂ)) =
          -((((s ^ 2)⁻¹ : ℝ) : ℂ) * ((1 + s⁻¹) ^ 2 : ℂ)) := by
        push_cast; field_simp [hs0.ne']; ring
      rw [← mul_assoc, ← mul_assoc, hcoeff, neg_mul, mul_assoc, ← integral_const_mul]
      congr 2
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]; by_contra hne; exact hz (hΦ_supp (inv_pos.mpr hs0).le hne).1
    have himg : (fun t : ℝ ↦ t⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩
      · intro hs; exact ⟨s⁻¹, (one_lt_inv₀ hs.1).mpr hs.2, inv_inv s⟩
    have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) (Ioi 1) t :=
      fun t ht ↦ (hasDerivAt_inv (zero_lt_one.trans ht).ne').hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ t⁻¹) (Ioi (1 : ℝ)) := fun _ _ _ _ hab ↦ inv_injective hab
    have hint_g1 : IntegrableOn g1 (Ioo (0 : ℝ) 1) volume := by
      have hΦ1 := (hΦ_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0) le_rfl)
        le_rfl)).integral_prod_left
      exact IntegrableOn.congr_fun hΦ1.neg (fun s hs ↦ (hg1_eq s hs).symm) measurableSet_Ioo
    have hint_g2 : IntegrableOn g2 (Ioo (0 : ℝ) 1) volume := by
      have hΦ2 := (hΦ_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) le_rfl)).integral_prod_left
      have hg2_meas : AEStronglyMeasurable g2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have hm : Measurable (fun s : ℝ ↦ -(((s ^ 2)⁻¹ : ℝ) • ∫ z in B, Φ (s⁻¹, z))) :=
          ((measurable_id.pow_const 2).inv.smul
            (hΦ_cont.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_inv)).neg
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hg2_eq s hs).symm
      rw [IntegrableOn, ← integrable_norm_iff hg2_meas]
      have hch := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
        (g := fun s : ℝ ↦ ‖g2 s‖)
      rw [himg] at hch
      refine hch.mpr (IntegrableOn.congr_fun hΦ2.norm (fun t ht ↦ ?_) measurableSet_Ioi)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hmem : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht⟩
      rw [hg2_eq t⁻¹ hmem, inv_inv, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ht0 2)), inv_pow, inv_inv,
        ← mul_assoc, inv_mul_cancel₀ (pow_pos ht0 2).ne', one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hint_g1 hint_g2, neg_add]
    congr 1
    · rw [setIntegral_congr_fun measurableSet_Ioo hg1_eq, integral_neg, neg_neg]
    · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
        ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hmem : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht⟩
      rw [hg2_eq t⁻¹ hmem, inv_inv, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ht0 2)),
        smul_neg, smul_smul, inv_pow, inv_inv, inv_mul_cancel₀ (pow_pos ht0 2).ne', one_smul,
        neg_neg]
  -- Step 2: Swap `t` and `z` via Fubini and combine `Ioo 0 1 ∪ Ioi 1 =ᵐ Ioi 0`.
  have hΦ_Ioo := hΦ_prod.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0) le_rfl) le_rfl)
  have hΦ_Ioi1 := hΦ_prod.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) le_rfl)
  have hswap : bogovskiiRawCoord η h j x = ∫ z in B, ∫ t in Ioi (0 : ℝ), Φ (t, z) := by
    rw [hraw_eq, ← integral_prod Φ hΦ_Ioo, integral_prod_symm Φ hΦ_Ioo,
      ← integral_prod Φ hΦ_Ioi1, integral_prod_symm Φ hΦ_Ioi1,
      ← integral_add hΦ_Ioo.integral_prod_right hΦ_Ioi1.integral_prod_right]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hne0_B] with z hzB hz0
    have hintz := hΦ_int_t z hzB hz0
    rw [← setIntegral_union
      (Set.disjoint_left.mpr fun t (ht1 : t ∈ Ioo (0 : ℝ) 1) (ht2 : t ∈ Ioi (1 : ℝ)) ↦
        not_lt_of_gt ht2 ht1.2)
      measurableSet_Ioi (hintz.mono_set Ioo_subset_Ioi_self)
      (hintz.mono_set (Ioi_subset_Ioi zero_le_one))]
    refine setIntegral_congr_set ?_
    have hdiff : (Ioi (0 : ℝ)) \ (Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ)) = {1} := by
      ext t; simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro ⟨ht0, hnot⟩; push Not at hnot; linarith [hnot.1 ht0, hnot.2]
      · rintro rfl; exact ⟨zero_lt_one, by norm_num⟩
    have hsub : Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) :=
      union_subset Ioo_subset_Ioi_self (Ioi_subset_Ioi zero_le_one)
    rw [ae_eq_set, Set.sdiff_eq_empty.mpr hsub, measure_empty, hdiff, measure_singleton]
    exact ⟨rfl, rfl⟩
  -- Step 3: Change variables `t = ρ / ‖z‖` and apply Fubini back.
  let P1 : ℝ × Euclid3 → ℂ := fun p ↦ ((p.1 ^ 2 : ℝ) : ℂ) *
    (((ψ ‖p.2‖ * (p.2 j / ‖p.2‖ ^ 3) : ℝ) : ℂ) * (η (x + (p.1 / ‖p.2‖) • p.2) : ℂ) * h (x - p.2))
  let P2 : ℝ × Euclid3 → ℂ := fun p ↦
    ((ψ ‖p.2‖ * (2 * p.1 * (p.2 j / ‖p.2‖ ^ 2) + p.2 j / ‖p.2‖) : ℝ) : ℂ) *
      (η (x + (p.1 / ‖p.2‖) • p.2) : ℂ) * h (x - p.2)
  have hρ_eq : ∀ z ∈ B, z ≠ 0 →
      (∫ t in Ioi (0 : ℝ), Φ (t, z)) = ∫ ρ in Ioo (0 : ℝ) (2 * R₀), (P1 (ρ, z) + P2 (ρ, z)) := by
    intro z hzB hz0
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzlt : ‖z‖ < 2 * R₀ := mem_ball_zero_iff.mp hzB
    have hψz : ψ ‖z‖ = 1 := hψ1 ‖z‖ (by rw [abs_of_nonneg (norm_nonneg z)]; exact hzlt.le)
    have hch := MeasureTheory.integral_comp_mul_left_Ioi (fun t : ℝ ↦ Φ (t, z)) 0 (inv_pos.mpr hzn)
    rw [inv_inv, mul_zero] at hch
    have hsc : (∫ t in Ioi (0 : ℝ), Φ (t, z)) =
        (‖z‖⁻¹ : ℝ) • ∫ ρ in Ioi (0 : ℝ), Φ (‖z‖⁻¹ * ρ, z) := by
      rw [hch, smul_smul, inv_mul_cancel₀ hzn.ne', one_smul]
    rw [hsc, ← integral_smul]
    have hind : (fun ρ : ℝ ↦ (‖z‖⁻¹ : ℝ) • Φ (‖z‖⁻¹ * ρ, z)) =ᵐ[volume.restrict (Ioi 0)]
        (Ioo (0 : ℝ) (2 * R₀)).indicator (fun ρ : ℝ ↦ P1 (ρ, z) + P2 (ρ, z)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      by_cases hρlt : ρ < 2 * R₀
      · rw [indicator_of_mem (⟨hρ, hρlt⟩ : ρ ∈ Ioo (0 : ℝ) (2 * R₀))]
        simp only [Φ, P1, P2, hψz, one_mul, Complex.real_smul, div_eq_inv_mul]
        have hmul_eq : (‖z‖⁻¹ : ℝ) * ρ = ρ * ‖z‖⁻¹ := mul_comm _ _
        rw [hmul_eq]; push_cast; field_simp [hzn.ne']; ring
      · rw [indicator_of_notMem (fun h' : ρ ∈ Ioo (0 : ℝ) (2 * R₀) ↦ hρlt h'.2)]
        have hzero : Φ (‖z‖⁻¹ * ρ, z) = 0 := by
          by_contra hne
          have hnn : 0 ≤ ‖z‖⁻¹ * ρ := mul_nonneg (inv_nonneg.mpr hzn.le) (le_of_lt hρ)
          have hlt := (hΦ_supp hnn hne).2
          rw [mul_comm (‖z‖⁻¹) ρ, mul_assoc, inv_mul_cancel₀ hzn.ne', mul_one] at hlt
          exact hρlt hlt
        rw [hzero, smul_zero]
    rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
  have hmeas_prod : ∀ F : ℝ × Euclid3 → ℂ,
      ContinuousOn F (univ ×ˢ ({0}ᶜ : Set Euclid3)) →
      AEStronglyMeasurable F
        ((volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B)) := by
    intro F hFc
    have hmeas_open : MeasurableSet ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set Euclid3)) :=
      MeasurableSet.univ.prod (isClosed_singleton.measurableSet.compl)
    have hvol_eq :
        ((volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B)).restrict
          (univ ×ˢ ({0}ᶜ : Set Euclid3)) =
        (volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hne0_B] with p hp
      exact ⟨mem_univ _, hp⟩
    rw [← hvol_eq]
    exact hFc.aestronglyMeasurable hmeas_open
  have hη_cont : ContinuousOn (fun p : ℝ × Euclid3 ↦
      (η (x + (p.1 / ‖p.2‖) • p.2) : ℂ)) (univ ×ˢ ({0}ᶜ : Set Euclid3)) := by
    intro p hp
    have hzn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hp.2)
    have hdiv : ContinuousAt (fun q : ℝ × Euclid3 ↦ q.1 / ‖q.2‖) p :=
      continuous_fst.continuousAt.div continuous_snd.norm.continuousAt hzn
    exact ((Complex.continuous_ofReal.comp hη).continuousAt.comp
      (continuousAt_const.add (hdiv.smul continuous_snd.continuousAt))).continuousWithinAt
  have hh_cont : ContinuousOn (fun p : ℝ × Euclid3 ↦ h (x - p.2))
      (univ ×ˢ ({0}ᶜ : Set Euclid3)) :=
    (hh.comp (continuous_const.sub continuous_snd)).continuousOn
  have hP1_cont : ContinuousOn P1 (univ ×ˢ ({0}ᶜ : Set Euclid3)) := by
    refine ContinuousOn.mul
      ((Complex.continuous_ofReal.comp (continuous_fst.pow 2)).continuousOn)
      ((ContinuousOn.mul ?_ hη_cont).mul hh_cont)
    intro p hp
    have hzn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hp.2)
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((hψc.comp continuous_snd.norm).continuousAt.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd).continuousAt.div
          (continuous_snd.norm.pow 3).continuousAt (pow_ne_zero 3 hzn)))).continuousWithinAt
  have hP2_cont : ContinuousOn P2 (univ ×ˢ ({0}ᶜ : Set Euclid3)) := by
    refine (ContinuousOn.mul ?_ hη_cont).mul hh_cont
    intro p hp
    have hzn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hp.2)
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((hψc.comp continuous_snd.norm).continuousAt.mul
        (((continuous_const.mul continuous_fst).continuousAt.mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd).continuousAt.div
            (continuous_snd.norm.pow 2).continuousAt (pow_ne_zero 2 hzn))).add
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd).continuousAt.div
            continuous_snd.norm.continuousAt hzn)))).continuousWithinAt
  have hdom_prod : Integrable (fun p : ℝ × Euclid3 ↦ ‖p.2‖ ^ (-2 : ℝ))
      ((volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B)) := by
    have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (0 : ℝ) (2 * R₀)) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    simpa only [one_mul] using hone.mul_prod (integrableOn_norm_rpow_neg_two_ball (2 * R₀))
  have hP1_int : Integrable P1
      ((volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B)) := by
    refine (hdom_prod.const_mul (4 * R₀ ^ 2 * Mη * Mh)).mono' (hmeas_prod P1 hP1_cont) ?_
    have hae := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Ioo (0 : ℝ) (2 * R₀))) (ν := volume.restrict B)).ae
      (ae_restrict_mem (s := Ioo (0 : ℝ) (2 * R₀)) measurableSet_Ioo)
    have hae2 := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Ioo (0 : ℝ) (2 * R₀))) (ν := volume.restrict B)).ae
      ((ae_restrict_mem (s := B) measurableSet_ball).and hne0_B)
    filter_upwards [hae, hae2] with p hρ ⟨hzB, hz0⟩
    have hzn : 0 < ‖p.2‖ := norm_pos_iff.mpr hz0
    have hzlt : ‖p.2‖ < 2 * R₀ := mem_ball_zero_iff.mp hzB
    have hψz : ψ ‖p.2‖ = 1 := hψ1 ‖p.2‖ (by rw [abs_of_nonneg (norm_nonneg _)]; exact hzlt.le)
    have hzj : |p.2 j| ≤ ‖p.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 j
    have hηb : |η (x + (p.1 / ‖p.2‖) • p.2)| ≤ Mη := by
      simpa [Real.norm_eq_abs] using hMη ⟨_, rfl⟩
    simp only [P1, hψz, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_pow, abs_of_pos hzn, abs_of_pos hρ.1]
    rw [show ‖p.2‖ ^ (-2 : ℝ) = (‖p.2‖ ^ 2)⁻¹ by rw [Real.rpow_neg hzn.le]; norm_cast]
    have h1 : p.1 ^ 2 ≤ 4 * R₀ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have h2 : |p.2 j| / ‖p.2‖ ^ 3 ≤ (‖p.2‖ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hzn 3)]
      calc |p.2 j| ≤ ‖p.2‖ := hzj
        _ = (‖p.2‖ ^ 2)⁻¹ * ‖p.2‖ ^ 3 := by field_simp [hzn.ne']
    calc p.1 ^ 2 * (|p.2 j| / ‖p.2‖ ^ 3 * |η (x + (p.1 / ‖p.2‖) • p.2)| * ‖h (x - p.2)‖)
        ≤ (4 * R₀ ^ 2) * ((‖p.2‖ ^ 2)⁻¹ * Mη * Mh) := by
          gcongr; exact hMh ⟨_, rfl⟩
      _ = 4 * R₀ ^ 2 * Mη * Mh * (‖p.2‖ ^ 2)⁻¹ := by ring
  have hP2_int : Integrable P2
      ((volume.restrict (Ioo (0 : ℝ) (2 * R₀))).prod (volume.restrict B)) := by
    refine (hdom_prod.const_mul (12 * R₀ ^ 2 * Mη * Mh)).mono' (hmeas_prod P2 hP2_cont) ?_
    have hae := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Ioo (0 : ℝ) (2 * R₀))) (ν := volume.restrict B)).ae
      (ae_restrict_mem (s := Ioo (0 : ℝ) (2 * R₀)) measurableSet_Ioo)
    have hae2 := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Ioo (0 : ℝ) (2 * R₀))) (ν := volume.restrict B)).ae
      ((ae_restrict_mem (s := B) measurableSet_ball).and hne0_B)
    filter_upwards [hae, hae2] with p hρ ⟨hzB, hz0⟩
    have hzn : 0 < ‖p.2‖ := norm_pos_iff.mpr hz0
    have hzlt : ‖p.2‖ < 2 * R₀ := mem_ball_zero_iff.mp hzB
    have hψz : ψ ‖p.2‖ = 1 := hψ1 ‖p.2‖ (by rw [abs_of_nonneg (norm_nonneg _)]; exact hzlt.le)
    have hzj : |p.2 j| ≤ ‖p.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 j
    have hηb : |η (x + (p.1 / ‖p.2‖) • p.2)| ≤ Mη := by
      simpa [Real.norm_eq_abs] using hMη ⟨_, rfl⟩
    simp only [P2, hψz, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show ‖p.2‖ ^ (-2 : ℝ) = (‖p.2‖ ^ 2)⁻¹ by rw [Real.rpow_neg hzn.le]; norm_cast]
    have hmid : |2 * p.1 * (p.2 j / ‖p.2‖ ^ 2) + p.2 j / ‖p.2‖| ≤ 12 * R₀ ^ 2 * (‖p.2‖ ^ 2)⁻¹ := by
      calc |2 * p.1 * (p.2 j / ‖p.2‖ ^ 2) + p.2 j / ‖p.2‖|
          ≤ |2 * p.1 * (p.2 j / ‖p.2‖ ^ 2)| + |p.2 j / ‖p.2‖| := abs_add_le _ _
        _ = 2 * p.1 * (|p.2 j| / ‖p.2‖ ^ 2) + |p.2 j| / ‖p.2‖ := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ.1,
              abs_div, abs_div, abs_pow, abs_of_pos hzn]
        _ ≤ 2 * (2 * R₀) * (‖p.2‖ / ‖p.2‖ ^ 2) + ‖p.2‖ / ‖p.2‖ := by
            gcongr; exact hρ.2.le
        _ = 4 * R₀ * ‖p.2‖⁻¹ + 1 := by field_simp [hzn.ne']; ring
        _ ≤ 4 * R₀ * (2 * R₀ * (‖p.2‖ ^ 2)⁻¹) + 4 * R₀ ^ 2 * (‖p.2‖ ^ 2)⁻¹ := by
            have h1 : ‖p.2‖⁻¹ ≤ 2 * R₀ * (‖p.2‖ ^ 2)⁻¹ := by
              rw [show ‖p.2‖⁻¹ = ‖p.2‖ * (‖p.2‖ ^ 2)⁻¹ by field_simp [hzn.ne']]
              gcongr
            have h2 : (1 : ℝ) ≤ 4 * R₀ ^ 2 * (‖p.2‖ ^ 2)⁻¹ := by
              rw [show (1 : ℝ) = ‖p.2‖ ^ 2 * (‖p.2‖ ^ 2)⁻¹ by field_simp [hzn.ne']]
              gcongr; nlinarith
            nlinarith
        _ = 12 * R₀ ^ 2 * (‖p.2‖ ^ 2)⁻¹ := by ring
    calc |2 * p.1 * (p.2 j / ‖p.2‖ ^ 2) + p.2 j / ‖p.2‖| *
            |η (x + (p.1 / ‖p.2‖) • p.2)| * ‖h (x - p.2)‖
        ≤ (12 * R₀ ^ 2 * (‖p.2‖ ^ 2)⁻¹) * Mη * Mh := by gcongr; exact hMh ⟨_, rfl⟩
      _ = 12 * R₀ ^ 2 * Mη * Mh * (‖p.2‖ ^ 2)⁻¹ := by ring
  rw [hswap]
  have hcongr_z : (∫ z in B, ∫ t in Ioi (0 : ℝ), Φ (t, z)) =
      ∫ z in B, ∫ ρ in Ioo (0 : ℝ) (2 * R₀), (P1 (ρ, z) + P2 (ρ, z)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hne0_B] with z hzB hz0
    exact hρ_eq z hzB hz0
  rw [hcongr_z, ← integral_prod_symm (fun p ↦ P1 p + P2 p) (hP1_int.add hP2_int),
    integral_add hP1_int hP2_int, integral_prod P1 hP1_int, integral_prod P2 hP2_int]
  have hext : ∀ (F : ℝ → Euclid3 → ℂ) (ρ : ℝ), 0 < ρ →
      (∀ z ∉ B, F ρ z = 0) → (∫ z in B, F ρ z) = ∫ z : Euclid3, F ρ z := by
    intro F ρ _ hvan
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hvan z hz]
  have hvan_base : ∀ {ρ : ℝ} {z : Euclid3}, 0 < ρ → z ∉ B →
      (η (x + (ρ / ‖z‖) • z) : ℂ) * h (x - z) = 0 := by
    intro ρ z hρ hzB
    by_contra hne
    have hη_ne : η (x + (ρ / ‖z‖) • z) ≠ 0 := by intro h0; apply hne; simp [h0]
    have hh_ne : h (x - z) ≠ 0 := by intro h0; apply hne; simp [h0]
    have hlt := one_add_mul_norm_lt_of_mem_ball (by positivity : 0 ≤ ρ / ‖z‖)
      (hhR (subset_tsupport h hh_ne)) (hηR (subset_tsupport η hη_ne))
    have hdiv : 0 ≤ ρ / ‖z‖ := div_nonneg hρ.le (norm_nonneg z)
    exact hzB (mem_ball_zero_iff.mpr (by nlinarith [hdiv, norm_nonneg z]))
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only [P1]
    rw [integral_const_mul, ← hext (fun ρ z ↦ ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) *
      (η (x + (ρ / ‖z‖) • z) : ℂ) * h (x - z)) ρ hρ.1 (fun z hzB ↦ by
        rw [mul_assoc, hvan_base hρ.1 hzB, mul_zero])]
  · refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    exact hext (fun ρ z ↦
      ((ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) : ℝ) : ℂ) *
        (η (x + (ρ / ‖z‖) • z) : ℂ) * h (x - z)) ρ hρ.1 (fun z hzB ↦ by
      rw [mul_assoc, hvan_base hρ.1 hzB, mul_zero])

/-! ### Weak-Singularity Integration by Parts -/

/-- Vanishing of the integral of any directional derivative of a compactly supported $C^1$ map
on $\mathbb{R}^3$ taking values in a real normed space. -/
private lemma integral_fderiv_apply_eq_zero_of_hasCompactSupport
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : Euclid3 → A} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (v : Euclid3) :
    ∫ z : Euclid3, fderiv ℝ g z v = 0 := by
  obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  have hR' : tsupport g ⊆ closedBall (0 : Euclid3) R := hR
  let K : Set Euclid3 := closedBall (0 : Euclid3) (max R 0 + ‖v‖ + 1)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hzero : ∀ z ∉ K, ∀ t ∈ ball (0 : ℝ) 1, fderiv ℝ g (z + t • v) v = 0 := by
    intro z hz t ht
    have hnot : z + t • v ∉ tsupport g := by
      intro hm
      have hle : ‖z + t • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR' hm)
      have htv : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg v) (mem_ball_zero_iff.mp ht).le
      have hzn : ‖z‖ ≤ ‖z + t • v‖ + ‖t • v‖ := by
        calc ‖z‖ = ‖(z + t • v) - t • v‖ := by simp
          _ ≤ ‖z + t • v‖ + ‖t • v‖ := norm_sub_le _ _
      exact hz (mem_closedBall_zero_iff.mpr (by linarith [le_max_left R 0]))
    rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
  have hg1 : Continuous (fun z : Euclid3 ↦ fderiv ℝ g z v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgcs : HasCompactSupport (fun z : Euclid3 ↦ fderiv ℝ g z v) := hgs.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨M, hM⟩ := hg1.norm.bddAbove_range_of_hasCompactSupport hgcs.norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  let bound : Euclid3 → ℝ := K.indicator (fun _ ↦ M)
  have hbd_int : Integrable bound volume :=
    (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun z : Euclid3 ↦ g (z + t • v)) volume :=
    Eventually.of_forall fun t ↦
      (hg.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun z : Euclid3 ↦ g (z + (0 : ℝ) • v)) volume := by
    simpa only [zero_smul, add_zero] using hg.continuous.integrable_of_hasCompactSupport hgs
  have hF'_meas : AEStronglyMeasurable
      (fun z : Euclid3 ↦ fderiv ℝ g (z + (0 : ℝ) • v) v) volume := by
    simpa only [zero_smul, add_zero] using hg1.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ t ∈ ball (0 : ℝ) 1, ‖fderiv ℝ g (z + t • v) v‖ ≤ bound z := by
    refine ae_of_all _ fun z t ht ↦ ?_
    dsimp only [bound]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]; exact hM ⟨z + t • v, rfl⟩
    · rw [indicator_of_notMem hz, hzero z hz t ht, norm_zero]
  have h_diff : ∀ᵐ z ∂volume, ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (z + s • v)) (fderiv ℝ g (z + t • v) v) t := by
    refine ae_of_all _ fun z t _ ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact (hg.differentiable one_ne_zero (z + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas h_bound hbd_int h_diff
  have hconst : (fun t : ℝ ↦ ∫ z : Euclid3, g (z + t • v)) = fun _ ↦ ∫ z : Euclid3, g z :=
    funext fun t ↦ integral_add_right_eq_self g (t • v)
  rw [hconst] at hderiv
  have h0 : HasDerivAt (fun _ : ℝ ↦ ∫ z : Euclid3, g z) (0 : A) 0 := hasDerivAt_const 0 _
  simpa only [zero_smul, add_zero] using (hderiv.2.unique h0)

/-- Weak-singularity integration by parts on $\mathbb{R}^3$ in an arbitrary normed
$\mathbb{R}$-algebra $A$ along any direction $v \in \mathbb{R}^3$, for a compactly supported
kernel $K \in C^1(\mathbb{R}^3 \setminus \{0\}; A)$ satisfying $\|K(z)\| \le C_0 \|z\|^{-1}$
and $\|DK(z)(v)\| \le C_1 \|z\|^{-2}$. -/
theorem integral_weakSingKernel_fderiv_eq
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {R C₀ C₁ : ℝ} (hR : 0 < R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (v : Euclid3) {K h : Euclid3 → A}
    (hK_cd : ContDiffOn ℝ 1 K ({0}ᶜ : Set Euclid3))
    (hK_supp : ∀ z : Euclid3, R ≤ ‖z‖ → K z = 0)
    (hK_bd : ∀ z : Euclid3, z ≠ 0 → ‖K z‖ ≤ C₀ * ‖z‖⁻¹)
    (hKd_bd : ∀ z : Euclid3, z ≠ 0 → ‖fderiv ℝ K z v‖ ≤ C₁ * ‖z‖ ^ (-2 : ℝ))
    (hh : ContDiff ℝ 1 h) (hhs : HasCompactSupport h) (x : Euclid3) :
    ∫ z : Euclid3, K z * fderiv ℝ h (x - z) v =
      ∫ z : Euclid3, fderiv ℝ K z v * h (x - z) := by
  let b : ContDiffBump (0 : Euclid3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hb_cs : HasCompactSupport b := b.hasCompactSupport
  obtain ⟨Mdb, hMdb⟩ :=
    (hb_cd.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hb_cs.fderiv ℝ).norm
  have hMdb0 : 0 ≤ Mdb := (norm_nonneg _).trans (hMdb ⟨0, rfl⟩)
  have hdh_cont : Continuous (fun z : Euclid3 ↦ fderiv ℝ h z v) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdh_cs : HasCompactSupport (fun z : Euclid3 ↦ fderiv ℝ h z v) :=
    hhs.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨Mh, hMh⟩ := hh.continuous.norm.bddAbove_range_of_hasCompactSupport hhs.norm
  obtain ⟨Mdh, hMdh⟩ := hdh_cont.norm.bddAbove_range_of_hasCompactSupport hdh_cs.norm
  have hMh0 : 0 ≤ Mh := (norm_nonneg _).trans (hMh ⟨0, rfl⟩)
  have hMdh0 : 0 ≤ Mdh := (norm_nonneg _).trans (hMdh ⟨0, rfl⟩)
  have hvol_compl : volume.restrict ({0}ᶜ : Set Euclid3) = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)))
  have hK_meas : AEStronglyMeasurable K volume := by
    rw [← hvol_compl]
    exact hK_cd.continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  have hKd_meas : AEStronglyMeasurable (fun z : Euclid3 ↦ fderiv ℝ K z v) volume := by
    have hcont : ContinuousOn (fun z : Euclid3 ↦ fderiv ℝ K z v) ({0}ᶜ : Set Euclid3) := by
      intro z hz
      have hfd := hK_cd.continuousOn_fderivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl z hz
      have heq : fderivWithin ℝ K ({0}ᶜ : Set Euclid3) =ᶠ[𝓝 z] fderiv ℝ K := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
        exact fderivWithin_of_isOpen isOpen_compl_singleton hy
      have hcf : ContinuousAt (fderiv ℝ K) z :=
        (hfd.continuousAt (isOpen_compl_singleton.mem_nhds hz)).congr heq
      have hev_app : Continuous (ContinuousLinearMap.apply ℝ A v) :=
        (ContinuousLinearMap.apply ℝ A v).continuous
      exact (hev_app.continuousAt.comp hcf).continuousWithinAt
    rw [← hvol_compl]
    exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  have hKd_supp : ∀ z : Euclid3, R < ‖z‖ → fderiv ℝ K z v = 0 := by
    intro z hz
    have hev : K =ᶠ[𝓝 z] fun _ ↦ (0 : A) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
      exact hK_supp y hy.le
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  let χ : ℕ → Euclid3 → ℝ := fun n z ↦ b ((ε n)⁻¹ • z)
  let g : ℕ → Euclid3 → A := fun n z ↦ ((1 - χ n z) • K z) * h (x - z)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n ↦
    hb_cd.comp ((contDiff_const (c := (ε n)⁻¹)).smul contDiff_id)
  have hχ_range : ∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1 := fun n z ↦ ⟨b.nonneg, b.le_one⟩
  have hχ_one : ∀ n z, ‖z‖ ≤ ε n → χ n z = 1 := fun n z hz ↦
    b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le)]
      exact (inv_mul_le_iff₀ (hε_pos n)).mpr (by simpa [b] using hz))
  have hχ_zero : ∀ n z, 2 * ε n ≤ ‖z‖ → χ n z = 0 := fun n z hz ↦ by
    have hnot : (ε n)⁻¹ • z ∉ ball (0 : Euclid3) 2 := by
      rw [mem_ball_zero_iff, not_lt, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le)]
      exact (le_inv_mul_iff₀ (hε_pos n)).mpr (by linarith)
    exact b.zero_of_le_dist (by simpa [mem_ball_zero_iff, dist_zero_right] using hnot)
  have hg_cd : ∀ n : ℕ, ContDiff ℝ 1 (g n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < ε n
    · refine contDiffAt_const (c := (0 : A)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with y hy
      simp [g, hχ_one n y (mem_ball_zero_iff.mp hy).le]
    · have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz; linarith [hε_pos n]
      have hK_at : ContDiffAt ℝ 1 K z := hK_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz0)
      have h1_at : ContDiffAt ℝ 1 (fun y : Euclid3 ↦ 1 - χ n y) z :=
        contDiffAt_const.sub ((hχ_cd n).of_le (by simp)).contDiffAt
      have hh_at : ContDiffAt ℝ 1 (fun y : Euclid3 ↦ h (x - y)) z :=
        hh.contDiffAt.comp z (contDiffAt_const.sub contDiffAt_id)
      exact (h1_at.smul hK_at).mul hh_at
  have hg_cs : ∀ n : ℕ, HasCompactSupport (g n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ by
      rw [Function.mem_support] at hz; by_contra hnot
      have hge : R ≤ ‖z‖ := (not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot)).le
      exact hz (by simp [g, hK_supp z hge])
  have hibp_n : ∀ n : ℕ,
      ∫ z : Euclid3, ((1 - χ n z) • K z) * fderiv ℝ h (x - z) v =
        (∫ z : Euclid3, ((1 - χ n z) • fderiv ℝ K z v) * h (x - z)) -
        (∫ z : Euclid3, (fderiv ℝ (χ n) z v • K z) * h (x - z)) := by
    intro n
    have h0 := integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg_cd n) (hg_cs n) v
    have hpt : ∀ z : Euclid3, z ≠ 0 →
        fderiv ℝ (g n) z v =
          (((1 - χ n z) • fderiv ℝ K z v) * h (x - z) -
            (fderiv ℝ (χ n) z v • K z) * h (x - z)) -
          ((1 - χ n z) • K z) * fderiv ℝ h (x - z) v := by
      intro z hz0
      have h1 : HasFDerivAt (fun y : Euclid3 ↦ 1 - χ n y) (-(fderiv ℝ (χ n) z)) z :=
        ((hχ_cd n).differentiable (by simp) z).hasFDerivAt.const_sub 1
      have h2 : HasFDerivAt K (fderiv ℝ K z) z :=
        (hK_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz0)).differentiableAt (by simp)
          |>.hasFDerivAt
      have h3 : HasFDerivAt (fun y : Euclid3 ↦ h (x - y))
          ((fderiv ℝ h (x - z)).comp (-ContinuousLinearMap.id ℝ Euclid3)) z :=
        (hh.differentiable one_ne_zero _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
      have h12 : HasFDerivAt (fun y : Euclid3 ↦ (1 - χ n y) • K y)
          ((1 - χ n z) • fderiv ℝ K z + (-(fderiv ℝ (χ n) z)).smulRight (K z)) z :=
        h1.fun_smul h2
      have hfd := ((ContinuousLinearMap.mul ℝ A).hasFDerivAt.comp z h12).clm_apply h3
      refine (congrArg (fun L : Euclid3 →L[ℝ] A ↦ L v) hfd.fderiv).trans ?_
      simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        Function.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg, ContinuousLinearMap.mul_apply', add_mul,
        neg_mul, smul_mul_assoc, neg_smul, sub_eq_add_neg]
      abel
    have hdom_ball : IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ)) (ball 0 (R + 1)) volume :=
      integrableOn_norm_rpow_neg_two_ball (R + 1)
    have hdom_ind : Integrable
        ((ball (0 : Euclid3) (R + 1)).indicator (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hdom_ball
    have h1χ_m : AEStronglyMeasurable (fun z : Euclid3 ↦ 1 - χ n z) volume :=
      (continuous_const.sub (hχ_cd n).continuous).aestronglyMeasurable
    have hint_A : Integrable (fun z : Euclid3 ↦
        ((1 - χ n z) • K z) * fderiv ℝ h (x - z) v) := by
      refine (hdom_ind.const_mul (C₀ * (R + 1) * Mdh)).mono'
        ((h1χ_m.smul hK_meas).mul (hdh_cont.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      by_cases hzR : ‖z‖ < R
      · have hzB : z ∈ ball (0 : Euclid3) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
        rw [indicator_of_mem hzB]
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hr : ‖z‖⁻¹ ≤ (R + 1) * ‖z‖ ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hzn.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have : ‖z‖ ≤ R + 1 := by linarith
          calc ‖z‖⁻¹ = ‖z‖ * (‖z‖ ^ 2)⁻¹ := by field_simp [hzn.ne']
            _ ≤ (R + 1) * (‖z‖ ^ 2)⁻¹ := by gcongr
        have hmul : ‖((1 - χ n z) • K z) * fderiv ℝ h (x - z) v‖ ≤
            (1 - χ n z) * ‖K z‖ * ‖fderiv ℝ h (x - z) v‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχ_range n z).2])]
        calc ‖((1 - χ n z) • K z) * fderiv ℝ h (x - z) v‖
            ≤ (1 - χ n z) * ‖K z‖ * ‖fderiv ℝ h (x - z) v‖ := hmul
          _ ≤ 1 * (C₀ * ‖z‖⁻¹) * Mdh := by
              gcongr
              · linarith [(hχ_range n z).1]
              · exact hK_bd z hz0
              · exact hMdh ⟨_, rfl⟩
          _ ≤ 1 * (C₀ * ((R + 1) * ‖z‖ ^ (-2 : ℝ))) * Mdh := by gcongr
          _ = C₀ * (R + 1) * Mdh * ‖z‖ ^ (-2 : ℝ) := by ring
      · rw [hK_supp z (not_lt.mp hzR), smul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
    have hint_B : Integrable (fun z : Euclid3 ↦
        ((1 - χ n z) • fderiv ℝ K z v) * h (x - z)) := by
      refine (hdom_ind.const_mul (C₁ * Mh)).mono'
        ((h1χ_m.smul hKd_meas).mul
          (hh.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      by_cases hzR : ‖z‖ ≤ R
      · have hzB : z ∈ ball (0 : Euclid3) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
        rw [indicator_of_mem hzB]
        have hmul : ‖((1 - χ n z) • fderiv ℝ K z v) * h (x - z)‖ ≤
            (1 - χ n z) * ‖fderiv ℝ K z v‖ * ‖h (x - z)‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχ_range n z).2])]
        calc ‖((1 - χ n z) • fderiv ℝ K z v) * h (x - z)‖
            ≤ (1 - χ n z) * ‖fderiv ℝ K z v‖ * ‖h (x - z)‖ := hmul
          _ ≤ 1 * (C₁ * ‖z‖ ^ (-2 : ℝ)) * Mh := by
              gcongr
              · linarith [(hχ_range n z).1]
              · exact hKd_bd z hz0
              · exact hMh ⟨_, rfl⟩
          _ = C₁ * Mh * ‖z‖ ^ (-2 : ℝ) := by ring
      · rw [hKd_supp z (not_le.mp hzR), smul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
    have hint_C : Integrable (fun z : Euclid3 ↦ (fderiv ℝ (χ n) z v • K z) * h (x - z)) := by
      have hcd_C : ContDiff ℝ 0 (fun z : Euclid3 ↦ (fderiv ℝ (χ n) z v • K z) * h (x - z)) := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hz : ‖z‖ < ε n
        · refine contDiffAt_const (c := (0 : A)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with y hy
          have hev : χ n =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds hy] with w hw
            exact hχ_one n w (mem_ball_zero_iff.mp hw).le
          simp [hev.fderiv_eq]
        · have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz; linarith [hε_pos n]
          have hdχ_at : ContDiffAt ℝ 0 (fun y : Euclid3 ↦ fderiv ℝ (χ n) y v) z :=
            contDiffAt_zero.mpr ⟨univ, univ_mem,
              (((hχ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn⟩
          exact (hdχ_at.smul ((hK_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz0)).of_le
            (by simp))).mul ((hh.of_le (by simp)).contDiffAt.comp z
              (contDiffAt_const.sub contDiffAt_id))
      exact hcd_C.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦ by
          rw [Function.mem_support] at hz; by_contra hnot
          have hge : R ≤ ‖z‖ := (not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot)).le
          exact hz (by simp [hK_supp z hge]))
    have hcongr_g : (fun z : Euclid3 ↦ fderiv ℝ (g n) z v) =ᵐ[volume]
        fun z ↦ (((1 - χ n z) • fderiv ℝ K z v) * h (x - z) -
            (fderiv ℝ (χ n) z v • K z) * h (x - z)) -
          ((1 - χ n z) • K z) * fderiv ℝ h (x - z) v := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      exact hpt z hz0
    have hint_BC : Integrable (fun z : Euclid3 ↦
        ((1 - χ n z) • fderiv ℝ K z v) * h (x - z) -
          (fderiv ℝ (χ n) z v • K z) * h (x - z)) volume :=
      hint_B.sub hint_C
    rw [integral_congr_ae hcongr_g, integral_sub hint_BC hint_A, integral_sub hint_B hint_C] at h0
    exact (sub_eq_zero.mp h0).symm
  -- Pass `n → ∞` on all three terms.
  have hdom_ball : IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ)) (ball 0 (R + 1)) volume :=
    integrableOn_norm_rpow_neg_two_ball (R + 1)
  have hdom_ball_ind : Integrable
      ((ball (0 : Euclid3) (R + 1)).indicator (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hdom_ball
  have hlim_LHS : Tendsto (fun n : ℕ ↦
      ∫ z : Euclid3, ((1 - χ n z) • K z) * fderiv ℝ h (x - z) v)
      atTop (𝓝 (∫ z : Euclid3, K z * fderiv ℝ h (x - z) v)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun z ↦ C₀ * (R + 1) * Mdh * (ball (0 : Euclid3) (R + 1)).indicator
        (fun z ↦ ‖z‖ ^ (-2 : ℝ)) z) ?_
      (hdom_ball_ind.const_mul (C₀ * (R + 1) * Mdh)) ?_ ?_
    · intro n
      exact ((continuous_const.sub (hχ_cd n).continuous).aestronglyMeasurable.smul hK_meas).mul
        (hdh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro n
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      by_cases hzR : ‖z‖ < R
      · have hzB : z ∈ ball (0 : Euclid3) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
        rw [indicator_of_mem hzB]
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hr : ‖z‖⁻¹ ≤ (R + 1) * ‖z‖ ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hzn.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          calc ‖z‖⁻¹ = ‖z‖ * (‖z‖ ^ 2)⁻¹ := by field_simp [hzn.ne']
            _ ≤ (R + 1) * (‖z‖ ^ 2)⁻¹ := by gcongr; linarith
        have hmul : ‖((1 - χ n z) • K z) * fderiv ℝ h (x - z) v‖ ≤
            (1 - χ n z) * ‖K z‖ * ‖fderiv ℝ h (x - z) v‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχ_range n z).2])]
        calc ‖((1 - χ n z) • K z) * fderiv ℝ h (x - z) v‖
            ≤ (1 - χ n z) * ‖K z‖ * ‖fderiv ℝ h (x - z) v‖ := hmul
          _ ≤ 1 * (C₀ * ‖z‖⁻¹) * Mdh := by
              gcongr
              · linarith [(hχ_range n z).1]
              · exact hK_bd z hz0
              · exact hMdh ⟨_, rfl⟩
          _ ≤ 1 * (C₀ * ((R + 1) * ‖z‖ ^ (-2 : ℝ))) * Mdh := by gcongr
          _ = C₀ * (R + 1) * Mdh * ‖z‖ ^ (-2 : ℝ) := by ring
      · rw [hK_supp z (not_lt.mp hzR), smul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ n : ℕ in atTop, 2 * ε n ≤ ‖z‖ := by
        have h2ε : Tendsto (fun n : ℕ ↦ 2 * ε n) atTop (𝓝 0) := by
          simpa [ε, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact h2ε.eventually (Iic_mem_nhds hzn)
      filter_upwards [hev] with n hn
      rw [hχ_zero n z hn]; simp
  have hlim_B : Tendsto (fun n : ℕ ↦
      ∫ z : Euclid3, ((1 - χ n z) • fderiv ℝ K z v) * h (x - z))
      atTop (𝓝 (∫ z : Euclid3, fderiv ℝ K z v * h (x - z))) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun z ↦ C₁ * Mh * (ball (0 : Euclid3) (R + 1)).indicator
        (fun z ↦ ‖z‖ ^ (-2 : ℝ)) z) ?_
      (hdom_ball_ind.const_mul (C₁ * Mh)) ?_ ?_
    · intro n
      exact ((continuous_const.sub (hχ_cd n).continuous).aestronglyMeasurable.smul hKd_meas).mul
        (hh.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro n
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      by_cases hzR : ‖z‖ ≤ R
      · have hzB : z ∈ ball (0 : Euclid3) (R + 1) := mem_ball_zero_iff.mpr (by linarith)
        rw [indicator_of_mem hzB]
        have hmul : ‖((1 - χ n z) • fderiv ℝ K z v) * h (x - z)‖ ≤
            (1 - χ n z) * ‖fderiv ℝ K z v‖ * ‖h (x - z)‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχ_range n z).2])]
        calc ‖((1 - χ n z) • fderiv ℝ K z v) * h (x - z)‖
            ≤ (1 - χ n z) * ‖fderiv ℝ K z v‖ * ‖h (x - z)‖ := hmul
          _ ≤ 1 * (C₁ * ‖z‖ ^ (-2 : ℝ)) * Mh := by
              gcongr
              · linarith [(hχ_range n z).1]
              · exact hKd_bd z hz0
              · exact hMh ⟨_, rfl⟩
          _ = C₁ * Mh * ‖z‖ ^ (-2 : ℝ) := by ring
      · rw [hKd_supp z (not_le.mp hzR), smul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with z hz0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ n : ℕ in atTop, 2 * ε n ≤ ‖z‖ := by
        have h2ε : Tendsto (fun n : ℕ ↦ 2 * ε n) atTop (𝓝 0) := by
          simpa [ε, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact h2ε.eventually (Iic_mem_nhds hzn)
      filter_upwards [hev] with n hn
      rw [hχ_zero n z hn]; simp
  have hlim_C : Tendsto (fun n : ℕ ↦
      ∫ z : Euclid3, (fderiv ℝ (χ n) z v • K z) * h (x - z))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let V₁ : ℝ := volume.real (ball (0 : Euclid3) 1)
    have hbd_n : ∀ n : ℕ, ‖∫ z : Euclid3, (fderiv ℝ (χ n) z v • K z) * h (x - z)‖ ≤
        (8 * ‖v‖ * Mdb * C₀ * Mh * V₁) * ε n := by
      intro n
      have hsupp_C : (fun z : Euclid3 ↦ (fderiv ℝ (χ n) z v • K z) * h (x - z)) =
          (closedBall (0 : Euclid3) (2 * ε n)).indicator
            (fun z ↦ (fderiv ℝ (χ n) z v • K z) * h (x - z)) := by
        ext z
        by_cases hz : z ∈ closedBall (0 : Euclid3) (2 * ε n)
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz]
          have hgt : 2 * ε n < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz)
          have hev : χ n =ᶠ[𝓝 z] 0 := by
            filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hgt] with y hy
            exact hχ_zero n y hy.le
          simp [hev.fderiv_eq]
      rw [hsupp_C, integral_indicator measurableSet_closedBall]
      have hpt_C : ∀ z ∈ closedBall (0 : Euclid3) (2 * ε n),
          ‖(fderiv ℝ (χ n) z v • K z) * h (x - z)‖ ≤
            Mdb * ‖v‖ * (ε n)⁻¹ * (C₀ * (ε n)⁻¹) * Mh := by
        intro z _
        by_cases hsmall : ‖z‖ < ε n
        · have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hsmall)] with y hy
            exact hχ_one n y (mem_ball_zero_iff.mp hy).le
          rw [hev.fderiv_eq, fderiv_const_apply]
          simp only [zero_apply, zero_smul, zero_mul, norm_zero]
          positivity
        · have hge : ε n ≤ ‖z‖ := not_lt.mp hsmall
          have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hge; linarith [hε_pos n]
          have hdχ : ‖fderiv ℝ (χ n) z v‖ ≤ Mdb * ‖v‖ * (ε n)⁻¹ := by
            have hlin : HasFDerivAt (fun u : Euclid3 ↦ (ε n)⁻¹ • u)
                ((ε n)⁻¹ • ContinuousLinearMap.id ℝ Euclid3) z :=
              ((ε n)⁻¹ • ContinuousLinearMap.id ℝ Euclid3).hasFDerivAt
            have hcomp := (hb_cd.differentiable (by simp) _).hasFDerivAt.comp z hlin
            change ‖fderiv ℝ ((b : Euclid3 → ℝ) ∘ fun u : Euclid3 ↦ (ε n)⁻¹ • u) z v‖ ≤
              Mdb * ‖v‖ * (ε n)⁻¹
            rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
              smul_apply, ContinuousLinearMap.id_apply, map_smul, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hε_pos n).le)
            calc ‖fderiv ℝ b ((ε n)⁻¹ • z) v‖
                ≤ ‖fderiv ℝ b ((ε n)⁻¹ • z)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mdb * ‖v‖ := by gcongr; exact hMdb ⟨_, rfl⟩
          have hKz : ‖K z‖ ≤ C₀ * (ε n)⁻¹ :=
            (hK_bd z hz0).trans (mul_le_mul_of_nonneg_left
              (inv_anti₀ (hε_pos n) hge) hC₀)
          have hmul : ‖(fderiv ℝ (χ n) z v • K z) * h (x - z)‖ ≤
              |fderiv ℝ (χ n) z v| * ‖K z‖ * ‖h (x - z)‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            rw [norm_smul, Real.norm_eq_abs]
          refine hmul.trans ?_
          rw [← Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul hdχ hKz (norm_nonneg _) (by positivity))
            (hMh ⟨_, rfl⟩) (norm_nonneg _) (by positivity)
      have hvol : volume.real (closedBall (0 : Euclid3) (2 * ε n)) = (2 * ε n) ^ 3 * V₁ := by
        have h1 := Measure.addHaar_closedBall (μ := (volume : Measure Euclid3)) (0 : Euclid3)
          (show (0 : ℝ) ≤ 2 * ε n by positivity)
        simp only [Measure.real, h1, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (2 * ε n) ^ 3 by positivity), V₁]
      refine (norm_setIntegral_le_of_norm_le_const
        (isCompact_closedBall _ _).measure_lt_top hpt_C).trans_eq ?_
      rw [hvol]
      field_simp [(hε_pos n).ne']; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd_n ?_
    simpa [ε, mul_zero] using (tendsto_const_nhds (x := 8 * ‖v‖ * Mdb * C₀ * Mh * V₁)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_RHS : Tendsto (fun n : ℕ ↦
      (∫ z : Euclid3, ((1 - χ n z) • fderiv ℝ K z v) * h (x - z)) -
      (∫ z : Euclid3, (fderiv ℝ (χ n) z v • K z) * h (x - z)))
      atTop (𝓝 (∫ z : Euclid3, fderiv ℝ K z v * h (x - z))) := by
    simpa only [sub_zero] using hlim_B.sub hlim_C
  exact tendsto_nhds_unique (hlim_LHS.congr fun n ↦ hibp_n n) hlim_RHS

/-- Integration by parts on $\mathbb{R}^3$ against a complex kernel
$K \in C^1(\mathbb{R}^3 \setminus \{0\}; \mathbb{C})$ with compact support,
$\|K(z)\| \le C_0 \|z\|^{-1}$, and $\|\partial_k K(z)\| \le C_1 \|z\|^{-2}$. -/
theorem integral_kernel_mul_partialDerivComplex_eq {R C₀ C₁ : ℝ} (hR : 0 < R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {k : Fin 3} {K h : Euclid3 → ℂ}
    (hK_cd : ContDiffOn ℝ 1 K ({0}ᶜ : Set Euclid3))
    (hK_supp : ∀ z : Euclid3, R ≤ ‖z‖ → K z = 0)
    (hK_bd : ∀ z : Euclid3, z ≠ 0 → ‖K z‖ ≤ C₀ * ‖z‖⁻¹)
    (hKd_bd : ∀ z : Euclid3, z ≠ 0 → ‖partialDerivComplex k K z‖ ≤ C₁ * ‖z‖ ^ (-2 : ℝ))
    (hh : ContDiff ℝ 1 h) (hhs : HasCompactSupport h) (x : Euclid3) :
    ∫ z : Euclid3, K z * partialDerivComplex k h (x - z) =
      ∫ z : Euclid3, partialDerivComplex k K z * h (x - z) := by
  simpa only [partialDerivComplex_apply] using
    integral_weakSingKernel_fderiv_eq hR hC₀ hC₁ (EuclideanSpace.single k (1 : ℝ))
      hK_cd hK_supp hK_bd (by simpa only [partialDerivComplex_apply] using hKd_bd) hh hhs x

/-! ### Uniform $L^q$ Estimates for First and Second Derivatives -/

/-- Uniform kernel and derivative bounds for the weakly singular radial remainder in
`bogovskiiRawCoord_eq_radial_sum`, uniform in `x ∈ ℝ³` and `ρ ∈ (0, 2 R₀)`. -/
theorem exists_bogovskiiRemainderKernel_bounds {η : Euclid3 → ℝ} (hη : ContDiff ℝ 1 η)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Icc (-(4 * R₀)) (4 * R₀)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (j k : Fin 3) (x : Euclid3) (ρ : ℝ), ρ ∈ Ioo (0 : ℝ) (2 * R₀) →
        let K : Euclid3 → ℂ := fun z ↦
          ((ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) : ℝ) : ℂ) *
            (η (x + (ρ / ‖z‖) • z) : ℂ)
        ContDiffOn ℝ 1 K ({0}ᶜ : Set Euclid3) ∧
        (∀ z : Euclid3, 4 * R₀ ≤ ‖z‖ → K z = 0) ∧
        (∀ z : Euclid3, z ≠ 0 → ‖K z‖ ≤ C₀ * ‖z‖⁻¹) ∧
        (∀ z : Euclid3, z ≠ 0 → ‖partialDerivComplex k K z‖ ≤ C₁ * ‖z‖ ^ (-2 : ℝ)) := by
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hηs.norm
  obtain ⟨Mdη, hMdη⟩ :=
    (hη.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (hηs.fderiv ℝ).norm
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψs.norm
  obtain ⟨Mdψ, hMdψ⟩ :=
    (hψ.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport (hψs.deriv).norm
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη ⟨0, rfl⟩)
  have hMdη0 : 0 ≤ Mdη := (norm_nonneg _).trans (hMdη ⟨0, rfl⟩)
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ ⟨0, rfl⟩)
  have hMdψ0 : 0 ≤ Mdψ := (norm_nonneg _).trans (hMdψ ⟨0, rfl⟩)
  let C₀ : ℝ := 8 * R₀ * Mψ * Mη
  let C₁ : ℝ := 16 * R₀ * (Mdψ * (4 * R₀) + Mψ * (4 + 2 * R₀ * 0 + 1)) * Mη +
    (32 * R₀ ^ 2 * Mdψ + 48 * R₀ * Mψ) * Mη + 32 * R₀ ^ 2 * Mψ * Mdη
  refine ⟨C₀, C₁, by positivity, by positivity, fun j k x ρ hρ ↦ ?_⟩
  intro K
  have hψ_zero : ∀ z : Euclid3, 4 * R₀ ≤ ‖z‖ → ψ ‖z‖ = 0 := by
    intro z hz
    by_cases hgt : 4 * R₀ < ‖z‖
    · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ not_le.mpr hgt (hψ_sub hmem).2
    · have heq : ‖z‖ = 4 * R₀ := le_antisymm (not_lt.mp hgt) hz
      have hlim : Tendsto (fun t : ℝ ↦ ψ t) (𝓝[>] (4 * R₀)) (𝓝 (ψ (4 * R₀))) :=
        hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto (fun t : ℝ ↦ ψ t) (𝓝[>] (4 * R₀)) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
          (image_eq_zero_of_notMem_tsupport fun hmem ↦ not_le.mpr ht (hψ_sub hmem).2).symm)
      rw [heq]; exact tendsto_nhds_unique hlim hlim0
  have hK_cd : ContDiffOn ℝ 1 K ({0}ᶜ : Set Euclid3) := by
    intro z hz
    have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hn : ContDiffAt ℝ 1 (fun u : Euclid3 ↦ ‖u‖) z := contDiffAt_norm ℝ hz0
    have h1 : ContDiffAt ℝ 1 (fun u : Euclid3 ↦ ψ ‖u‖) z := hψ.contDiffAt.comp z hn
    have h2 : ContDiffAt ℝ 1 (fun u : Euclid3 ↦ 2 * ρ * (u j / ‖u‖ ^ 2) + u j / ‖u‖) z :=
      (contDiffAt_const.mul ((PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt.div
        (hn.pow 2) (pow_ne_zero 2 hzn))).add
        ((PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt.div hn hzn)
    have h3 : ContDiffAt ℝ 1 (fun u : Euclid3 ↦ η (x + (ρ / ‖u‖) • u)) z :=
      hη.contDiffAt.comp z
        (contDiffAt_const.add ((contDiffAt_const.div hn hzn).smul contDiffAt_id))
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (h1.mul h2)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z h3)).contDiffWithinAt
  refine ⟨hK_cd, fun z hz ↦ by simp [K, hψ_zero z hz], fun z hz0 ↦ ?_, fun z hz0 ↦ ?_⟩
  · by_cases hzR : 4 * R₀ ≤ ‖z‖
    · rw [show K z = 0 by simp [K, hψ_zero z hzR], norm_zero]; positivity
    · have hlt : ‖z‖ < 4 * R₀ := not_le.mp hzR
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
      have hψb : |ψ ‖z‖| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ ⟨‖z‖, rfl⟩
      have hηb : |η (x + (ρ / ‖z‖) • z)| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη ⟨_, rfl⟩
      have hmid : |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖| ≤ 8 * R₀ * ‖z‖⁻¹ := by
        calc |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖|
            ≤ |2 * ρ * (z j / ‖z‖ ^ 2)| + |z j / ‖z‖| := abs_add_le _ _
          _ = 2 * ρ * (|z j| / ‖z‖ ^ 2) + |z j| / ‖z‖ := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ.1,
                abs_div, abs_div, abs_pow, abs_of_pos hzn]
          _ ≤ 2 * (2 * R₀) * (‖z‖ / ‖z‖ ^ 2) + ‖z‖ / ‖z‖ := by gcongr; exact hρ.2.le
          _ = 4 * R₀ * ‖z‖⁻¹ + 1 := by field_simp [hzn.ne']; ring
          _ ≤ 4 * R₀ * ‖z‖⁻¹ + 4 * R₀ * ‖z‖⁻¹ := by
              have : (1 : ℝ) ≤ 4 * R₀ * ‖z‖⁻¹ := (le_mul_inv_iff₀ hzn).mpr (by linarith)
              linarith
          _ = 8 * R₀ * ‖z‖⁻¹ := by ring
      simp only [K, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |ψ ‖z‖| * |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖| * |η (x + (ρ / ‖z‖) • z)|
          ≤ Mψ * (8 * R₀ * ‖z‖⁻¹) * Mη := by gcongr
        _ = C₀ * ‖z‖⁻¹ := by simp only [C₀]; ring
  · by_cases hzR : 4 * R₀ < ‖z‖
    · have hev : K =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hzR] with y hy
        simp [K, hψ_zero y hy.le]
      rw [partialDerivComplex_apply, hev.fderiv_eq, fderiv_const_apply]
      simp only [zero_apply, norm_zero]; positivity
    · have hle : ‖z‖ ≤ 4 * R₀ := not_lt.mp hzR
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let ek : Euclid3 := EuclideanSpace.single k 1
      have hek_norm : ‖ek‖ = 1 := by rw [PiLp.norm_single, norm_one]
      -- Compute derivatives of the three factors along `ek`.
      have hn_fd : HasFDerivAt (fun u : Euclid3 ↦ ‖u‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
        have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
          Real.hasDerivAt_sqrt (pow_ne_zero 2 hzn.ne')
        have h2 := h1.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
        have heq : (Real.sqrt ∘ fun u : Euclid3 ↦ ‖u‖ ^ 2) = fun u ↦ ‖u‖ := by
          ext u; exact Real.sqrt_sq (norm_nonneg u)
        rw [heq] at h2
        convert h2 using 1
        rw [Real.sqrt_sq hzn.le]; ext w; simp [nsmul_eq_mul]; field_simp [hzn.ne']
      have hn_ek : (‖z‖⁻¹ • innerSL ℝ z) ek = z k / ‖z‖ := by
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul, ek, div_eq_inv_mul]
      have hψ_fd : HasFDerivAt (fun u : Euclid3 ↦ ψ ‖u‖)
          ((deriv ψ ‖z‖) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
        (hψ.differentiable one_ne_zero ‖z‖).hasDerivAt.comp_hasFDerivAt z hn_fd
      have hinv1_fd : HasFDerivAt (fun u : Euclid3 ↦ ‖u‖⁻¹)
          ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
        (hasDerivAt_inv hzn.ne').comp_hasFDerivAt z hn_fd
      have hinv2_fd : HasFDerivAt (fun u : Euclid3 ↦ (‖u‖ ^ 2)⁻¹)
          ((-2 * ‖z‖ ^ (-3 : ℤ)) • (‖z‖⁻¹ • innerSL ℝ z)) z := by
        have h0 := (hasDerivAt_zpow (-2 : ℤ) ‖z‖ (Or.inl hzn.ne')).comp_hasFDerivAt z hn_fd
        have heq : ((fun r : ℝ ↦ r ^ (-2 : ℤ)) ∘ fun u : Euclid3 ↦ ‖u‖) =
            fun u : Euclid3 ↦ (‖u‖ ^ 2)⁻¹ := by ext u; simp [zpow_neg]
        rw [heq] at h0; simpa using h0
      have hpj_fd : HasFDerivAt (fun u : Euclid3 ↦ u j)
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j) z :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
      have hq1_fd : HasFDerivAt (fun u : Euclid3 ↦ u j / ‖u‖)
          (‖z‖⁻¹ • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j +
            z j • ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z))) z := by
        convert hpj_fd.mul hinv1_fd using 1
        · ext u; exact div_eq_mul_inv _ _
        · exact add_comm _ _
      have hq2_fd : HasFDerivAt (fun u : Euclid3 ↦ u j / ‖u‖ ^ 2)
          ((‖z‖ ^ 2)⁻¹ • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j +
            z j • ((-2 * ‖z‖ ^ (-3 : ℤ)) • (‖z‖⁻¹ • innerSL ℝ z))) z := by
        convert hpj_fd.mul hinv2_fd using 1
        · ext u; exact div_eq_mul_inv _ _
        · exact add_comm _ _
      have hB_fd := (hq2_fd.const_mul (2 * ρ)).add hq1_fd
      have harg_fd : HasFDerivAt (fun u : Euclid3 ↦ x + (ρ / ‖u‖) • u)
          ((ρ * ‖z‖⁻¹) • ContinuousLinearMap.id ℝ Euclid3 +
            ((ρ • ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • innerSL ℝ z))).smulRight z)) z := by
        have hsc := (hinv1_fd.const_mul ρ).smul (hasFDerivAt_id z)
        have hconst := hsc.const_add x
        simpa [div_eq_mul_inv, add_comm] using hconst
      have hη_fd := (hη.differentiable one_ne_zero _).hasFDerivAt.comp z harg_fd
      have hprod_fd := ((Complex.ofRealCLM.hasFDerivAt.comp z (hψ_fd.mul hB_fd)).mul
        (Complex.ofRealCLM.hasFDerivAt.comp z hη_fd))
      have hval : partialDerivComplex k K z =
          (((deriv ψ ‖z‖ * (z k / ‖z‖)) * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) +
            ψ ‖z‖ * (2 * ρ * (ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4) +
              (ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3))) * η (x + (ρ / ‖z‖) • z) +
          (ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖)) *
            fderiv ℝ η (x + (ρ / ‖z‖) • z)
              ((ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z) : ℝ) := by
        rw [partialDerivComplex_apply]
        refine (congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L ek) hprod_fd.fderiv).trans ?_
        simp only [add_apply, smul_apply, Function.comp_apply, Pi.mul_apply, Pi.add_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, hn_ek, smul_eq_mul,
          zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        have hvec : (ρ * ‖z‖⁻¹) • ek + (ρ * (-(‖z‖ ^ 2)⁻¹ * (z k / ‖z‖))) • z =
            (ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z := by
          rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp [hzn.ne']
        rw [hvec]; push_cast; field_simp [hzn.ne']; ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
      have hzk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
      have hekj : |ek j| ≤ 1 := by
        simpa [Real.norm_eq_abs, hek_norm] using PiLp.norm_apply_le ek j
      have hψb : |ψ ‖z‖| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ ⟨‖z‖, rfl⟩
      have hdψb : |deriv ψ ‖z‖| ≤ Mdψ := by simpa [Real.norm_eq_abs] using hMdψ ⟨‖z‖, rfl⟩
      have hηb : |η (x + (ρ / ‖z‖) • z)| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη ⟨_, rfl⟩
      have hB_bd : |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖| ≤ 8 * R₀ * ‖z‖⁻¹ := by
        calc |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖|
            ≤ 2 * ρ * (|z j| / ‖z‖ ^ 2) + |z j| / ‖z‖ := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ.1,
                abs_div, abs_div, abs_pow, abs_of_pos hzn]
          _ ≤ 2 * (2 * R₀) * (‖z‖ / ‖z‖ ^ 2) + ‖z‖ / ‖z‖ := by gcongr; exact hρ.2.le
          _ = 4 * R₀ * ‖z‖⁻¹ + 1 := by field_simp [hzn.ne']; ring
          _ ≤ 4 * R₀ * ‖z‖⁻¹ + 4 * R₀ * ‖z‖⁻¹ := by
              have : (1 : ℝ) ≤ 4 * R₀ * ‖z‖⁻¹ := (le_mul_inv_iff₀ hzn).mpr (by linarith)
              linarith
          _ = 8 * R₀ * ‖z‖⁻¹ := by ring
      have hdB_bd : |2 * ρ * (ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4) +
          (ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3)| ≤ 20 * R₀ * (‖z‖ ^ 2)⁻¹ := by
        have h1 : |ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4| ≤ 3 * (‖z‖ ^ 2)⁻¹ := by
          calc |ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4|
              ≤ |ek j / ‖z‖ ^ 2| + |2 * z j * z k / ‖z‖ ^ 4| := abs_sub _ _
            _ = |ek j| / ‖z‖ ^ 2 + 2 * |z j| * |z k| / ‖z‖ ^ 4 := by
                rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hzn, abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 1 / ‖z‖ ^ 2 + 2 * ‖z‖ * ‖z‖ / ‖z‖ ^ 4 := by gcongr
            _ = 3 * (‖z‖ ^ 2)⁻¹ := by field_simp [hzn.ne']; ring
        have h2 : |ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3| ≤ 2 * ‖z‖⁻¹ := by
          calc |ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3|
              ≤ |ek j / ‖z‖| + |z j * z k / ‖z‖ ^ 3| := abs_sub _ _
            _ = |ek j| / ‖z‖ + |z j| * |z k| / ‖z‖ ^ 3 := by
                rw [abs_div, abs_div, abs_pow, abs_of_pos hzn, abs_mul]
            _ ≤ 1 / ‖z‖ + ‖z‖ * ‖z‖ / ‖z‖ ^ 3 := by gcongr
            _ = 2 * ‖z‖⁻¹ := by field_simp [hzn.ne']; ring
        have h3 : ‖z‖⁻¹ ≤ 4 * R₀ * (‖z‖ ^ 2)⁻¹ := by
          rw [show ‖z‖⁻¹ = ‖z‖ * (‖z‖ ^ 2)⁻¹ by field_simp [hzn.ne']]; gcongr
        calc |2 * ρ * (ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4) +
                (ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3)|
            ≤ 2 * ρ * |ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4| +
                |ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρ.1]
          _ ≤ 2 * (2 * R₀) * (3 * (‖z‖ ^ 2)⁻¹) + 2 * (4 * R₀ * (‖z‖ ^ 2)⁻¹) := by
              gcongr
              · exact hρ.2.le
              · exact h2.trans (by linarith)
          _ = 20 * R₀ * (‖z‖ ^ 2)⁻¹ := by ring
      have hvec_norm : ‖(ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z‖ ≤ 4 * R₀ * ‖z‖⁻¹ := by
        calc ‖(ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z‖
            ≤ ‖(ρ * ‖z‖⁻¹) • ek‖ + ‖(ρ * (z k / ‖z‖ ^ 3)) • z‖ := norm_sub_le _ _
          _ = ρ * ‖z‖⁻¹ * 1 + ρ * (|z k| / ‖z‖ ^ 3) * ‖z‖ := by
              rw [norm_smul, norm_smul, hek_norm,
                Real.norm_of_nonneg (mul_nonneg hρ.1.le (inv_nonneg.mpr hzn.le)),
                Real.norm_eq_abs, abs_mul, abs_of_pos hρ.1, abs_div, abs_pow, abs_of_pos hzn]
          _ ≤ (2 * R₀) * ‖z‖⁻¹ * 1 + (2 * R₀) * (‖z‖ / ‖z‖ ^ 3) * ‖z‖ := by
              gcongr
              · exact hρ.2.le
              · exact hρ.2.le
          _ = 4 * R₀ * ‖z‖⁻¹ := by field_simp [hzn.ne']; ring
      have hdη_term : |fderiv ℝ η (x + (ρ / ‖z‖) • z)
          ((ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z)| ≤ 4 * R₀ * Mdη * ‖z‖⁻¹ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ η (x + (ρ / ‖z‖) • z) _‖
            ≤ ‖fderiv ℝ η (x + (ρ / ‖z‖) • z)‖ *
                ‖(ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdη * (4 * R₀ * ‖z‖⁻¹) := by gcongr; exact hMdη ⟨_, rfl⟩
          _ = 4 * R₀ * Mdη * ‖z‖⁻¹ := by ring
      have hrpow : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hzn.le]; norm_cast
      have hinv_le : ‖z‖⁻¹ ≤ 4 * R₀ * (‖z‖ ^ 2)⁻¹ := by
        rw [show ‖z‖⁻¹ = ‖z‖ * (‖z‖ ^ 2)⁻¹ by field_simp [hzn.ne']]; gcongr
      rw [hrpow]
      calc |((deriv ψ ‖z‖ * (z k / ‖z‖)) * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖) +
              ψ ‖z‖ * (2 * ρ * (ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4) +
                (ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3))) * η (x + (ρ / ‖z‖) • z) +
            (ψ ‖z‖ * (2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖)) *
              fderiv ℝ η (x + (ρ / ‖z‖) • z)
                ((ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z)|
          ≤ (|deriv ψ ‖z‖| * (|z k| / ‖z‖) * |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖| +
              |ψ ‖z‖| * |2 * ρ * (ek j / ‖z‖ ^ 2 - 2 * z j * z k / ‖z‖ ^ 4) +
                (ek j / ‖z‖ - z j * z k / ‖z‖ ^ 3)|) * |η (x + (ρ / ‖z‖) • z)| +
            (|ψ ‖z‖| * |2 * ρ * (z j / ‖z‖ ^ 2) + z j / ‖z‖|) *
              |fderiv ℝ η (x + (ρ / ‖z‖) • z)
                ((ρ * ‖z‖⁻¹) • ek - (ρ * (z k / ‖z‖ ^ 3)) • z)| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq ?_) (abs_nonneg _)
              rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hzn]
            · rw [abs_mul, abs_mul]
        _ ≤ (Mdψ * (‖z‖ / ‖z‖) * (8 * R₀ * (4 * R₀ * (‖z‖ ^ 2)⁻¹)) +
              Mψ * (20 * R₀ * (‖z‖ ^ 2)⁻¹)) * Mη +
            (Mψ * (8 * R₀ * ‖z‖⁻¹)) * (4 * R₀ * Mdη * ‖z‖⁻¹) := by
            gcongr
            exact hB_bd.trans (by gcongr)
        _ = ((32 * R₀ ^ 2 * Mdψ + 20 * R₀ * Mψ) * Mη + 32 * R₀ ^ 2 * Mψ * Mdη) *
              (‖z‖ ^ 2)⁻¹ := by field_simp [hzn.ne']; ring
        _ ≤ C₁ * (‖z‖ ^ 2)⁻¹ := by
            gcongr; simp only [C₁]; nlinarith [mul_nonneg hMψ0 hMη0, mul_nonneg hMdψ0 hMη0]

end PaperLib.Analysis.StokesOseenExterior

