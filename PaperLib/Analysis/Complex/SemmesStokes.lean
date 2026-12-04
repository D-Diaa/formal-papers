/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesMollify

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Mollified Pullback Stokes Identity for Beltrami Solutions

This module establishes the averaged pullback jump formula for a compactly supported `k`-Beltrami
solution `ρ : ℂ ≃ₜ ℂ` satisfying Gehring's reverse Hölder estimate:

1. `avg_pullback_eq_outer_of_beltrami`: applying `rectPullbackIntegral_eq_of_annulus` and
   `rectPullbackIntegral_eq_zero_of_contDiff` to the `C²` mollifications `u n` from `SemmesMollify`,
   averaging over `ε ∈ [η, 2η]`, and letting `n → ∞` yields the exact identity equating the outer
   rectangular contour integral of `dslope F₁ (ρ z₀) (ρ z) * deriv ρ z` to the averaged horizontal
   strip difference plus vertical side integrals at `x = ±A`.
2. `tendsto_avg_pullback_jump`: sending `B → ∞` via `tendsto_outer_rectBoundaryIntegral_dslope`
   and then `η → 0⁺` (where the vertical sides are `O(η)`) yields
   `(η : ℂ)⁻¹ * ∫ ε in [η, 2η], ∫ x in [-A, A], (F₁(ρ(x+iε)) ∂_x ρ(x+iε) / (ρ(x+iε) - ρ z₀) - ...)`
   `→ F₁ (ρ z₀) * (2 * Real.pi * I)`.
-/

@[expose] public section

open MeasureTheory Measure Filter Topology Set Metric
open scoped ENNReal NNReal ComplexOrder

namespace Complex

open PaperLib.Complex

section AveragedPullbackIdentity

private lemma isCompact_semmesHorizStrip (A σ η : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsCompact (semmesHorizStrip A σ η) := by
  rcases hσ with rfl | rfl
  · rw [semmesHorizStrip_eq_preimage_pos]
    exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  · rw [semmesHorizStrip_eq_preimage_neg]
    exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

/-- Exact averaged pullback identity equating the outer rectangular contour integral of
`dslope F₁ (ρ z₀) (ρ z) * deriv ρ z` to the horizontal strip jump difference plus vertical side
integrals at `x = ±A`. -/
theorem avg_pullback_eq_outer_of_beltrami {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F₁ : ℂ → ℂ} (hF₁_diff : DifferentiableOn ℂ F₁ Eᶜ)
    {A η B : ℝ} (hA : 0 < A) (hη : 0 < η) (hAB : A < B) (h2ηB : 2 * η < B)
    (hA_μ : ∀ z ∈ tsupport μ, ‖z‖ < A) (hA_E : ∀ z ∈ ρ ⁻¹' E, ‖z‖ < A)
    {z₀ : ℂ} (h2η_im : 2 * η < |z₀.im|) :
    semmesRectBoundaryIntegral
      (fun z : ℂ ↦ dslope F₁ (ρ z₀) (ρ z) * deriv (ρ : ℂ → ℂ) z) (-B) B (-B) B =
      (η : ℂ)⁻¹ *
        ((∫ z in semmesHorizStrip A (-1) η,
            F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - ρ z₀)) -
         (∫ z in semmesHorizStrip A 1 η,
            F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - ρ z₀)) +
         (∫ ε in Icc η (2 * η),
            I * (∫ y in (-ε)..ε,
              F₁ (ρ ((A : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((A : ℂ) + (y : ℂ) * I) /
                (ρ ((A : ℂ) + (y : ℂ) * I) - ρ z₀))) -
         (∫ ε in Icc η (2 * η),
            I * (∫ y in (-ε)..ε,
              F₁ (ρ (((-A : ℝ) : ℂ) + (y : ℂ) * I)) *
                deriv (ρ : ℂ → ℂ) (((-A : ℝ) : ℂ) + (y : ℂ) * I) /
                (ρ (((-A : ℝ) : ℂ) + (y : ℂ) * I) - ρ z₀)))) := by
  set w₀ : ℂ := ρ z₀
  have hpre_real : ρ ⁻¹' E ⊆ Complex.ofReal '' Set.univ := fun z hz ↦ by
    rcases hE_sub hz with ⟨w, hw, hwz⟩
    exact ρ.injective hwz ▸ hw
  have hz₀_im : z₀.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at h2η_im; linarith
  have hw₀ : w₀ ∈ Eᶜ := fun hm ↦ by
    obtain ⟨t, _, ht⟩ := hpre_real hm
    have := congrArg Complex.im ht; simp at this; exact hz₀_im this.symm
  have hE_open : IsOpen Eᶜ := hE_comp.isClosed.isOpen_compl
  have hdsl_diff : DifferentiableOn ℂ (dslope F₁ w₀) Eᶜ :=
    (Complex.differentiableOn_dslope (hE_open.mem_nhds hw₀)).mpr hF₁_diff
  let G₁ : ℂ → ℂ := fun w ↦ F₁ w / (w - w₀)
  let G₂ : ℂ → ℂ := fun w ↦ F₁ w₀ / (w - w₀)
  have hG₁_cont : ContinuousOn G₁ (Eᶜ ∩ {w₀}ᶜ) :=
    (hF₁_diff.continuousOn.mono inter_subset_left).div
      (continuousOn_id.sub continuousOn_const) fun w hw ↦ sub_ne_zero.mpr hw.2
  have hG₂_diff : DifferentiableOn ℂ G₂ ({w₀}ᶜ : Set ℂ) :=
    (differentiableOn_const (F₁ w₀)).div (differentiableOn_id.sub (differentiableOn_const w₀))
      fun w hw ↦ sub_ne_zero.mpr hw
  have hV_open : IsOpen (Eᶜ ∩ ({w₀}ᶜ : Set ℂ)) := hE_open.inter isClosed_singleton.isOpen_compl
  obtain ⟨u, D, hu_c2, hD_cont, hfd_eq, hu_unif, hD_unif, hDρ_int, hD_L1⟩ :=
    exists_mollified_beltrami_approx hρ hA hAB hA_μ
  set S_ball : Set ℂ := closedBall (0 : ℂ) (2 * B + 2)
  set K_hol : Set ℂ := {z ∈ S_ball | A ≤ ‖z‖}
  have hrect_sub_ball : Icc (-B) B ×ℂ Icc (-B) B ⊆ S_ball := fun z ⟨hx, hy⟩ ↦ by
    rw [mem_closedBall_zero_iff]
    have hre : |z.re| ≤ B := abs_le.mpr hx
    have him : |z.im| ≤ B := abs_le.mpr hy
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  set K_ann : Set ℂ :=
    (Icc (-B) B ×ℂ Icc (-B) (-η)) ∪ (Icc (-B) B ×ℂ Icc η B) ∪
      (Icc (-B) (-A) ×ℂ Icc (-(2 * η)) (2 * η)) ∪ (Icc A B ×ℂ Icc (-(2 * η)) (2 * η))
  have hK_ann_comp : IsCompact K_ann :=
    (((isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_Icc.reProdIm isCompact_Icc)).union
      (isCompact_Icc.reProdIm isCompact_Icc)).union (isCompact_Icc.reProdIm isCompact_Icc)
  have hK_ann_sub_ball : K_ann ⊆ S_ball := fun z hz ↦ by
    refine hrect_sub_ball ?_
    rcases hz with ((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩
    · exact ⟨hx, hy.1, hy.2.trans (by linarith)⟩
    · exact ⟨hx, (by linarith : -B ≤ η).trans hy.1, hy.2⟩
    · exact ⟨⟨hx.1, hx.2.trans (by linarith)⟩,
        (by linarith : -B ≤ -(2 * η)).trans hy.1, hy.2.trans (by linarith)⟩
    · exact ⟨⟨(by linarith : -B ≤ A).trans hx.1, hx.2⟩,
        (by linarith : -B ≤ -(2 * η)).trans hy.1, hy.2.trans (by linarith)⟩
  have hK_ann_maps : MapsTo (ρ : ℂ → ℂ) K_ann Eᶜ := fun z hz hm ↦ by
    obtain ⟨t, _, ht⟩ := hpre_real hm
    have him0 : z.im = 0 := by have := congrArg Complex.im ht; simpa using this.symm
    have hnorm_lt : ‖z‖ < A := hA_E z hm
    rcases hz with ((⟨_, hy⟩ | ⟨_, hy⟩) | ⟨hx, _⟩) | ⟨hx, _⟩
    · linarith [hy.2]
    · linarith [hy.1]
    · have : A ≤ |z.re| := by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
      linarith [Complex.abs_re_le_norm z]
    · have : A ≤ |z.re| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
      linarith [Complex.abs_re_le_norm z]
  set R_in : Set ℂ := Icc (-A) A ×ℂ Icc (-(2 * η)) (2 * η)
  have hR_in_comp : IsCompact R_in := isCompact_Icc.reProdIm isCompact_Icc
  have hR_in_sub_ball : R_in ⊆ S_ball := fun z ⟨hx, hy⟩ ↦
    hrect_sub_ball ⟨⟨(by linarith : -B ≤ -A).trans hx.1, hx.2.trans hAB.le⟩,
      ⟨(by linarith : -B ≤ -(2 * η)).trans hy.1, hy.2.trans h2ηB.le⟩⟩
  have hR_in_maps : MapsTo (ρ : ℂ → ℂ) R_in ({w₀}ᶜ : Set ℂ) := fun z ⟨_, hy⟩ hw ↦ by
    have hzeq : z = z₀ := ρ.injective hw
    have hab : |z.im| ≤ 2 * η := abs_le.mpr hy
    rw [hzeq] at hab; linarith
  have hstrip_sub : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      semmesHorizStrip A σ η ⊆ K_ann ∩ R_in := fun hσ z hz ↦ by
    rw [mem_semmesHorizStrip_iff] at hz
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hz
      exact ⟨Or.inl (Or.inl (Or.inr ⟨⟨(by linarith : -B ≤ -A).trans hz.1.1,
          hz.1.2.trans hAB.le⟩, hz.2.1, hz.2.2.trans h2ηB.le⟩)),
        ⟨hz.1, (by linarith : -(2 * η) ≤ η).trans hz.2.1, hz.2.2⟩⟩
    · have hz2 : z.im ∈ Icc (-(2 * η)) (-η) := ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
      exact ⟨Or.inl (Or.inl (Or.inl ⟨⟨(by linarith : -B ≤ -A).trans hz.1.1,
          hz.1.2.trans hAB.le⟩, (by linarith : -B ≤ -(2 * η)).trans hz2.1, hz2.2⟩)),
        ⟨hz.1, hz2.1, hz2.2.trans (by linarith)⟩⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    (hK_ann_comp.image ρ.continuous).exists_cthickening_subset_open hE_open
      (image_subset_iff.mpr hK_ann_maps)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ :=
    (hR_in_comp.image ρ.continuous).exists_cthickening_subset_open isClosed_singleton.isOpen_compl
      (image_subset_iff.mpr hR_in_maps)
  have hev_maps : ∀ᶠ n : ℕ in atTop,
      MapsTo (u n) K_ann Eᶜ ∧ MapsTo (u n) R_in ({w₀}ᶜ : Set ℂ) := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp hu_unif (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
    filter_upwards [h1] with n hn
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hd : dist (u n z) (ρ z) ≤ δ₁ := by
        rw [dist_comm]; exact ((hn z (hK_ann_sub_ball hz)).trans_le (min_le_left _ _)).le
      exact hδ₁_sub (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem ρ hz) hd)
    · have hd : dist (u n z) (ρ z) ≤ δ₂ := by
        rw [dist_comm]; exact ((hn z (hR_in_sub_ball hz)).trans_le (min_le_right _ _)).le
      exact hδ₂_sub (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem ρ hz) hd)
  -- Step 1: Averaged Stokes identity for each sufficiently large `n`.
  have heq_n : ∀ᶠ n : ℕ in atTop,
      rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B =
        (η : ℂ)⁻¹ *
          ((∫ z in semmesHorizStrip A (-1) η, G₁ (u n z) * D n z 1) -
           (∫ z in semmesHorizStrip A 1 η, G₁ (u n z) * D n z 1) +
           (∫ ε in Icc η (2 * η),
              ∫ y in (-ε)..ε, G₁ (u n ((A : ℂ) + (y : ℂ) * I)) *
                D n ((A : ℂ) + (y : ℂ) * I) I) -
           (∫ ε in Icc η (2 * η),
              ∫ y in (-ε)..ε, G₁ (u n (((-A : ℝ) : ℂ) + (y : ℂ) * I)) *
                D n (((-A : ℝ) : ℂ) + (y : ℂ) * I) I)) := by
    filter_upwards [hev_maps] with n ⟨hmap_ann, hmap_in⟩
    have hpt_ε : ∀ ε ∈ Icc η (2 * η),
        rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B =
          rectPullbackIntegral G₁ (u n) (-A) A (-ε) ε := fun ε hε ↦ by
      have hε_pos : 0 < ε := hη.trans_le hε.1
      have hεB : ε < B := hε.2.trans_lt h2ηB
      have hbot : MapsTo (u n) (Icc (-B) B ×ℂ Icc (-B) (-ε)) Eᶜ := fun z ⟨hx, hy⟩ ↦
        hmap_ann (Or.inl (Or.inl (Or.inl ⟨hx, hy.1, hy.2.trans (by linarith [hε.1])⟩)))
      have htop : MapsTo (u n) (Icc (-B) B ×ℂ Icc ε B) Eᶜ := fun z ⟨hx, hy⟩ ↦
        hmap_ann (Or.inl (Or.inl (Or.inr ⟨hx, hε.1.trans hy.1, hy.2⟩)))
      have hleft : MapsTo (u n) (Icc (-B) (-A) ×ℂ Icc (-ε) ε) Eᶜ := fun z ⟨hx, hy⟩ ↦
        hmap_ann (Or.inl (Or.inr ⟨hx, (by linarith [hε.2] : -(2 * η) ≤ -ε).trans hy.1,
          hy.2.trans hε.2⟩))
      have hright : MapsTo (u n) (Icc A B ×ℂ Icc (-ε) ε) Eᶜ := fun z ⟨hx, hy⟩ ↦
        hmap_ann (Or.inr ⟨hx, (by linarith [hε.2] : -(2 * η) ≤ -ε).trans hy.1, hy.2.trans hε.2⟩)
      have hann := rectPullbackIntegral_eq_of_annulus hA hε_pos hAB hεB (hu_c2 n) hE_open
        hdsl_diff hbot htop hleft hright
      have hsub_in : Icc (-A) A ×ℂ Icc (-ε) ε ⊆ R_in := fun z ⟨hx, hy⟩ ↦
        ⟨hx, (by linarith [hε.2] : -(2 * η) ≤ -ε).trans hy.1, hy.2.trans hε.2⟩
      have hG2_zero : rectPullbackIntegral G₂ (u n) (-A) A (-ε) ε = 0 :=
        rectPullbackIntegral_eq_zero_of_contDiff (by linarith) (by linarith) (hu_c2 n)
          isClosed_singleton.isOpen_compl hG₂_diff (hmap_in.mono_left hsub_in)
      have hbh_V : ∀ s ∈ ({-ε, ε} : Set ℝ), ∀ x ∈ Icc (-A) A,
          u n ((x : ℂ) + (s : ℂ) * I) ∈ Eᶜ ∩ ({w₀}ᶜ : Set ℂ) := fun s hs x hx ↦ by
        rcases hs with hs | hs
        · rw [hs]
          exact ⟨hmap_ann (Or.inl (Or.inl (Or.inl ⟨⟨by simp; linarith [hx.1],
                by simp; linarith [hx.2]⟩, by simp; linarith,
                by simp; linarith [hε.1]⟩))),
            hmap_in ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
              ⟨by simp; linarith [hε.2], by simp; linarith⟩⟩⟩
        · rw [hs]
          exact ⟨hmap_ann (Or.inl (Or.inl (Or.inr ⟨⟨by simp; linarith [hx.1],
                by simp; linarith [hx.2]⟩, by simpa using hε.1, by simpa using hεB.le⟩))),
            hmap_in ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
              ⟨by simp; linarith, by simpa using hε.2⟩⟩⟩
      have hbv_V : ∀ s ∈ ({-A, A} : Set ℝ), ∀ y ∈ Icc (-ε) ε,
          u n ((s : ℂ) + (y : ℂ) * I) ∈ Eᶜ ∩ ({w₀}ᶜ : Set ℂ) := fun s hs y hy ↦ by
        have hym : y ∈ Icc (-(2 * η)) (2 * η) :=
          ⟨(by linarith [hε.2] : -(2 * η) ≤ -ε).trans hy.1, hy.2.trans hε.2⟩
        rcases hs with hs | hs
        · rw [hs]
          exact ⟨hmap_ann (Or.inl (Or.inr ⟨⟨by simp; linarith, by simp⟩,
              ⟨by simp; linarith [hym.1], by simp; linarith [hym.2]⟩⟩)),
            hmap_in ⟨⟨by simp, by simp; linarith⟩,
              ⟨by simp; linarith [hym.1], by simp; linarith [hym.2]⟩⟩⟩
        · rw [hs]
          exact ⟨hmap_ann (Or.inr ⟨⟨by simp, by simp; linarith⟩,
              ⟨by simp; linarith [hym.1], by simp; linarith [hym.2]⟩⟩),
            hmap_in ⟨⟨by simp; linarith, by simp⟩,
              ⟨by simp; linarith [hym.1], by simp; linarith [hym.2]⟩⟩⟩
      have hdsl_eq : ∀ {w : ℂ}, w ≠ w₀ → dslope F₁ w₀ w = G₁ w - G₂ w := fun hw ↦ by
        rw [dslope_of_ne _ hw, slope_def_field]; simp only [G₁, G₂]; ring
      have hcongr : rectPullbackIntegral (dslope F₁ w₀) (u n) (-A) A (-ε) ε =
          rectPullbackIntegral (fun w ↦ G₁ w - G₂ w) (u n) (-A) A (-ε) ε := by
        rw [rectPullbackIntegral_def, rectPullbackIntegral_def]
        have hc1 : ∀ s ∈ ({-ε, ε} : Set ℝ),
            (∫ x in -A..A, dslope F₁ w₀ (u n ((x : ℂ) + (s : ℂ) * I)) *
                fderiv ℝ (u n) ((x : ℂ) + (s : ℂ) * I) 1) =
              ∫ x in -A..A, (G₁ (u n ((x : ℂ) + (s : ℂ) * I)) -
                  G₂ (u n ((x : ℂ) + (s : ℂ) * I))) *
                fderiv ℝ (u n) ((x : ℂ) + (s : ℂ) * I) 1 := fun s hs ↦
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by linarith)] at hx; rw [hdsl_eq (hbh_V s hs x hx).2]
        have hc2 : ∀ s ∈ ({-A, A} : Set ℝ),
            (∫ y in -ε..ε, dslope F₁ w₀ (u n ((s : ℂ) + (y : ℂ) * I)) *
                fderiv ℝ (u n) ((s : ℂ) + (y : ℂ) * I) I) =
              ∫ y in -ε..ε, (G₁ (u n ((s : ℂ) + (y : ℂ) * I)) -
                  G₂ (u n ((s : ℂ) + (y : ℂ) * I))) *
                fderiv ℝ (u n) ((s : ℂ) + (y : ℂ) * I) I := fun s hs ↦
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le (by linarith)] at hy; rw [hdsl_eq (hbv_V s hs y hy).2]
        rw [hc1 (-ε) (Or.inl rfl), hc1 ε (Or.inr rfl), hc2 A (Or.inr rfl), hc2 (-A) (Or.inl rfl)]
      have hsub := rectPullbackIntegral_sub (by linarith) (by linarith)
        ((hu_c2 n).of_le (by norm_num)) hG₁_cont
        (hG₂_diff.continuousOn.mono inter_subset_right) hbh_V hbv_V
      rw [hann, hcongr, hsub, hG2_zero, sub_zero]
    have hstrip_int : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
        IntegrableOn (fun z : ℂ ↦ G₁ (u n z) * D n z 1) (semmesHorizStrip A σ η) volume := by
      intro σ hσ
      have hm : MapsTo (u n) (semmesHorizStrip A σ η) (Eᶜ ∩ {w₀}ᶜ) := fun z hz ↦
        ⟨hmap_ann (hstrip_sub hσ hz).1, hmap_in (hstrip_sub hσ hz).2⟩
      exact ((hG₁_cont.comp (hu_c2 n).continuous.continuousOn hm).mul
        ((hD_cont n).clm_apply continuous_const).continuousOn).integrableOn_compact
        (isCompact_semmesHorizStrip A σ η hσ)
    have hvert_cont : ∀ s ∈ ({-A, A} : Set ℝ),
        ContinuousOn (fun y : ℝ ↦ G₁ (u n ((s : ℂ) + (y : ℂ) * I)) *
          D n ((s : ℂ) + (y : ℂ) * I) I) (Icc (-(2 * η)) (2 * η)) := fun s hs ↦ by
      have hm : MapsTo (fun y : ℝ ↦ u n ((s : ℂ) + (y : ℂ) * I))
          (Icc (-(2 * η)) (2 * η)) (Eᶜ ∩ {w₀}ᶜ) := fun y hy ↦ by
        rcases hs with hs | hs
        · rw [hs]
          exact ⟨hmap_ann (Or.inl (Or.inr ⟨⟨by simp; linarith, by simp⟩,
              ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩)),
            hmap_in ⟨⟨by simp, by simp; linarith⟩,
              ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩⟩
        · rw [hs]
          exact ⟨hmap_ann (Or.inr ⟨⟨by simp, by simp; linarith⟩,
              ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩),
            hmap_in ⟨⟨by simp; linarith, by simp⟩,
              ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩⟩
      exact (hG₁_cont.comp ((hu_c2 n).continuous.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).continuousOn hm).mul
        (((hD_cont n).comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).clm_apply
            continuous_const).continuousOn
    have h1_int := (semmesHorizStrip_slice_integrable (Or.inr rfl) (hstrip_int (Or.inr rfl))).1
    have h2_int := (semmesHorizStrip_slice_integrable (Or.inl rfl) (hstrip_int (Or.inl rfl))).1
    have h3_int : IntegrableOn (fun ε : ℝ ↦ ∫ y in (-ε)..ε,
        G₁ (u n ((A : ℂ) + (y : ℂ) * I)) * D n ((A : ℂ) + (y : ℂ) * I) I)
        (Icc η (2 * η)) volume :=
      ((continuousOn_symm_intervalIntegral (by positivity) (hvert_cont A (Or.inr rfl))).mono
        (Icc_subset_Icc hη.le le_rfl)).integrableOn_compact isCompact_Icc
    have h4_int : IntegrableOn (fun ε : ℝ ↦ ∫ y in (-ε)..ε,
        G₁ (u n (((-A : ℝ) : ℂ) + (y : ℂ) * I)) * D n (((-A : ℝ) : ℂ) + (y : ℂ) * I) I)
        (Icc η (2 * η)) volume :=
      ((continuousOn_symm_intervalIntegral (by positivity) (hvert_cont (-A) (Or.inl rfl))).mono
        (Icc_subset_Icc hη.le le_rfl)).integrableOn_compact isCompact_Icc
    have havg_const : rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B =
        (η : ℂ)⁻¹ * ∫ _ in Icc η (2 * η),
          rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B ∂volume := by
      rw [setIntegral_const, Complex.real_smul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
      rw [show (2 * η - η : ℝ) = η by ring, ← mul_assoc, inv_mul_cancel₀ hηc, one_mul]
    rw [havg_const]
    congr 1
    have hcongr_ε : ∫ _ in Icc η (2 * η),
        rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B ∂volume =
      ∫ ε in Icc η (2 * η),
        ((∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1) -
         (∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1) +
         (∫ y in (-ε)..ε,
            G₁ (u n ((A : ℂ) + (y : ℂ) * I)) * D n ((A : ℂ) + (y : ℂ) * I) I) -
         (∫ y in (-ε)..ε,
            G₁ (u n (((-A : ℝ) : ℂ) + (y : ℂ) * I)) *
              D n (((-A : ℝ) : ℂ) + (y : ℂ) * I) I)) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun ε hε ↦ ?_
      rw [hpt_ε ε hε, rectPullbackIntegral_def]
      have hfd_h : ∀ (s : ℝ), s ∈ Icc (-(2 * η)) (2 * η) →
          (∫ x in -A..A, G₁ (u n ((x : ℂ) + (s : ℂ) * I)) *
              fderiv ℝ (u n) ((x : ℂ) + (s : ℂ) * I) 1) =
            ∫ x in Icc (-A) A, G₁ (u n ((x : ℂ) + (s : ℂ) * I)) *
              D n ((x : ℂ) + (s : ℂ) * I) 1 := fun s hs ↦ by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hfd_eq n _ (hR_in_sub_ball ⟨by simpa using hx, by simpa using hs⟩)]
      have hfd_v : ∀ (s : ℝ), s ∈ ({-A, A} : Set ℝ) →
          (∫ y in -ε..ε, G₁ (u n ((s : ℂ) + (y : ℂ) * I)) *
              fderiv ℝ (u n) ((s : ℂ) + (y : ℂ) * I) I) =
            ∫ y in -ε..ε, G₁ (u n ((s : ℂ) + (y : ℂ) * I)) *
              D n ((s : ℂ) + (y : ℂ) * I) I := fun s hs ↦
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le (by linarith [hε.1])] at hy
          rw [hfd_eq n _ (hR_in_sub_ball
            ⟨by rcases hs with hs | hs
                · rw [hs]; exact ⟨by simp, by simp; linarith⟩
                · rw [hs]; exact ⟨by simp; linarith, by simp⟩,
              by simpa using Icc_subset_Icc (by linarith [hε.2]) hε.2 hy⟩)]
      rw [hfd_h (-ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩,
        hfd_h ε ⟨by linarith [hε.1], hε.2⟩,
        hfd_v A (Or.inr rfl), hfd_v (-A) (Or.inl rfl)]
      simp only [neg_one_mul, one_mul]
    have h12_int : IntegrableOn (fun ε : ℝ ↦
        (∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1) -
         (∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1)) (Icc η (2 * η)) volume :=
      h1_int.sub h2_int
    have h123_int : IntegrableOn (fun ε : ℝ ↦
        ((∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((-1 : ℝ) * ε : ℝ) : ℂ) * I) 1) -
          (∫ x in Icc (-A) A,
            G₁ (u n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I)) *
              D n ((x : ℂ) + (((1 : ℝ) * ε : ℝ) : ℂ) * I) 1)) +
         (∫ y in (-ε)..ε,
            G₁ (u n ((A : ℂ) + (y : ℂ) * I)) * D n ((A : ℂ) + (y : ℂ) * I) I))
        (Icc η (2 * η)) volume := h12_int.add h3_int
    rw [hcongr_ε, integral_sub h123_int h4_int, integral_add h12_int h3_int,
      integral_sub h1_int h2_int,
      setIntegral_semmesHorizStrip_eq (Or.inr rfl) (hstrip_int (Or.inr rfl)),
      setIntegral_semmesHorizStrip_eq (Or.inl rfl) (hstrip_int (Or.inl rfl))]
  -- Step 2: Pass `n → ∞` on LHS and on each of the 4 terms on RHS.
  have hρ_fd_eq : ∀ {z : ℂ}, z ∉ tsupport μ →
      fderiv ℝ (ρ : ℂ → ℂ) z 1 = deriv (ρ : ℂ → ℂ) z ∧
      fderiv ℝ (ρ : ℂ → ℂ) z I = I * deriv (ρ : ℂ → ℂ) z := fun {z} hnot ↦ by
    have hd : DifferentiableAt ℂ (ρ : ℂ → ℂ) z :=
      hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hnot)
    have h := (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    exact ⟨by rw [h]; simp, by rw [h]; simp⟩
  have hD_cont_compl : ContinuousOn (fderiv ℝ (ρ : ℂ → ℂ)) (tsupport μ)ᶜ := by
    have hcd : ContDiffOn ℝ 1 (ρ : ℂ → ℂ) (tsupport μ)ᶜ :=
      (((analyticOnNhd_iff_differentiableOn (isClosed_tsupport μ).isOpen_compl).mpr
        hρ.differentiableOn_compl_tsupport).contDiffOn
          (isClosed_tsupport μ).isOpen_compl.uniqueDiffOn).restrict_scalars ℝ
    exact hcd.continuousOn_fderiv_of_isOpen (isClosed_tsupport μ).isOpen_compl le_rfl
  have hlhs_tendsto : Tendsto
      (fun n ↦ rectPullbackIntegral (dslope F₁ w₀) (u n) (-B) B (-B) B) atTop
      (𝓝 (semmesRectBoundaryIntegral
        (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z) (-B) B (-B) B)) := by
    have hside : ∀ (γ : ℝ → ℂ) (v : ℂ), Continuous γ →
        MapsTo γ (Icc (-B) B) K_hol → MapsTo γ (Icc (-B) B) K_ann →
        Tendsto (fun n ↦ ∫ t in -B..B, dslope F₁ w₀ (u n (γ t)) * fderiv ℝ (u n) (γ t) v) atTop
          (𝓝 (∫ t in -B..B, dslope F₁ w₀ (ρ (γ t)) * fderiv ℝ (ρ : ℂ → ℂ) (γ t) v)) := by
      intro γ v hγc hseg hseg_ann
      have hcongr_n : ∀ n, (∫ t in -B..B, dslope F₁ w₀ (u n (γ t)) * fderiv ℝ (u n) (γ t) v) =
          ∫ t in -B..B, dslope F₁ w₀ (u n (γ t)) * D n (γ t) v := fun n ↦
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; rw [hfd_eq n _ (hseg ht).1]
      simp_rw [hcongr_n]
      have hF_unif : TendstoUniformlyOn (fun n t ↦ dslope F₁ w₀ (u n (γ t)))
          (fun t ↦ dslope F₁ w₀ (ρ (γ t))) atTop (Icc (-B) B) := by
        refine (isCompact_Icc.image (ρ.continuous.comp hγc)).comp_tendstoUniformlyOn
          (fun w hw ↦ ?_) ((hu_unif.comp γ).mono fun t ht ↦ (hseg ht).1)
        rcases hw with ⟨t, ht, rfl⟩
        exact hdsl_diff.continuousOn.continuousAt (hE_open.mem_nhds (hK_ann_maps (hseg_ann ht)))
      have hD_s : TendstoUniformlyOn (fun n t ↦ D n (γ t) v)
          (fun t ↦ fderiv ℝ (ρ : ℂ → ℂ) (γ t) v) atTop (Icc (-B) B) :=
        (ContinuousLinearMap.apply ℝ ℂ v).uniformContinuous.comp_tendstoUniformlyOn
          ((hD_unif.comp γ).mono hseg)
      have hfc_f : ContinuousOn (fun t : ℝ ↦ dslope F₁ w₀ (ρ (γ t))) (Icc (-B) B) :=
        hdsl_diff.continuousOn.comp (ρ.continuous.comp hγc).continuousOn
          fun t ht ↦ hK_ann_maps (hseg_ann ht)
      have hfc_d : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) (γ t) v) (Icc (-B) B) :=
        (hD_cont_compl.comp hγc.continuousOn
          fun t ht hm ↦ not_lt.mpr (hseg ht).2 (hA_μ _ hm)).clm_apply continuousOn_const
      obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc_f
      obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc_d
      refine tendsto_intervalIntegral_of_ev_unif (by linarith) ?_ (hfc_f.mul hfc_d)
        (tendstoUniformlyOn_mul_of_bounded hF_unif hD_s hMf hMd)
      filter_upwards [hev_maps] with n ⟨hmap_ann, _⟩
      exact (hdsl_diff.continuousOn.comp ((hu_c2 n).continuous.comp hγc).continuousOn
        fun t ht ↦ hmap_ann (hseg_ann ht)).mul
        (((hD_cont n).comp hγc).clm_apply continuous_const).continuousOn
    have hside_h : ∀ s ∈ ({-B, B} : Set ℝ),
        Tendsto (fun n ↦ ∫ x in -B..B, dslope F₁ w₀ (u n ((x : ℂ) + (s : ℂ) * I)) *
            fderiv ℝ (u n) ((x : ℂ) + (s : ℂ) * I) 1) atTop
          (𝓝 (∫ x in -B..B, dslope F₁ w₀ (ρ ((x : ℂ) + (s : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((x : ℂ) + (s : ℂ) * I))) := fun s hs ↦ by
      have hseg : MapsTo (fun x : ℝ ↦ (x : ℂ) + (s : ℂ) * I) (Icc (-B) B) K_hol := fun x hx ↦ by
        have hsim : ((x : ℂ) + (s : ℂ) * I).im ∈ Icc (-B) B := by
          rcases hs with hs | hs
          · rw [hs]; exact ⟨by simp, by simp; linarith⟩
          · rw [hs]; exact ⟨by simp; linarith, by simp⟩
        refine ⟨hrect_sub_ball ⟨by simpa using hx, hsim⟩, ?_⟩
        have habs : |s| = B := hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos (hA.trans hAB)])
          (fun h ↦ by rw [h, abs_of_pos (hA.trans hAB)])
        have : B ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := by
          simpa [habs] using Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
        linarith
      have hseg_ann : MapsTo (fun x : ℝ ↦ (x : ℂ) + (s : ℂ) * I) (Icc (-B) B) K_ann :=
        fun x hx ↦ by
          rcases hs with hs | hs
          · rw [hs]
            exact Or.inl (Or.inl (Or.inl ⟨by simpa using hx, by simp,
              by simp; linarith⟩))
          · rw [hs]
            exact Or.inl (Or.inl (Or.inr ⟨by simpa using hx,
              by simp; linarith, by simp⟩))
      have heq : (∫ x in -B..B, dslope F₁ w₀ (ρ ((x : ℂ) + (s : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((x : ℂ) + (s : ℂ) * I)) =
          ∫ x in -B..B, dslope F₁ w₀ (ρ ((x : ℂ) + (s : ℂ) * I)) *
            fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (s : ℂ) * I) 1 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by linarith)] at hx
        have hnot : (x : ℂ) + (s : ℂ) * I ∉ tsupport μ := fun hm ↦
          not_lt.mpr (hseg hx).2 (hA_μ _ hm)
        exact congrArg (dslope F₁ w₀ (ρ ((x : ℂ) + (s : ℂ) * I)) * ·) (hρ_fd_eq hnot).1.symm
      rw [heq]
      exact hside _ 1 (Complex.continuous_ofReal.add continuous_const) hseg hseg_ann
    have hside_v : ∀ s ∈ ({-B, B} : Set ℝ),
        Tendsto (fun n ↦ ∫ y in -B..B, dslope F₁ w₀ (u n ((s : ℂ) + (y : ℂ) * I)) *
            fderiv ℝ (u n) ((s : ℂ) + (y : ℂ) * I) I) atTop
          (𝓝 (I * ∫ y in -B..B, dslope F₁ w₀ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I))) := fun s hs ↦ by
      have hsre : ∀ y : ℝ, ((s : ℂ) + (y : ℂ) * I).re ∈ Icc (-B) B := fun y ↦ by
        rcases hs with hs | hs
        · rw [hs]; exact ⟨by simp, by simp; linarith⟩
        · rw [hs]; exact ⟨by simp; linarith, by simp⟩
      have hseg : MapsTo (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I) (Icc (-B) B) K_hol := fun y hy ↦ by
        refine ⟨hrect_sub_ball ⟨hsre y, by simpa using hy⟩, ?_⟩
        have habs : |s| = B := hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos (hA.trans hAB)])
          (fun h ↦ by rw [h, abs_of_pos (hA.trans hAB)])
        have : B ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := by
          simpa [habs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
        linarith
      have hseg_ann : MapsTo (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I) (Icc (-B) B) K_ann :=
        fun y hy ↦ by
          by_cases hy1 : y ≤ -η
          · exact Or.inl (Or.inl (Or.inl ⟨hsre y, by simpa using hy.1, by simpa using hy1⟩))
          · by_cases hy2 : η ≤ y
            · exact Or.inl (Or.inl (Or.inr ⟨hsre y, by simpa using hy2, by simpa using hy.2⟩))
            · push Not at hy1 hy2
              rcases hs with hs | hs
              · rw [hs]
                exact Or.inl (Or.inr ⟨⟨by simp, by simp; linarith⟩,
                  by simp; linarith, by simp; linarith⟩)
              · rw [hs]
                exact Or.inr ⟨⟨by simp; linarith, by simp⟩,
                  by simp; linarith, by simp; linarith⟩
      have heq : (I * ∫ y in -B..B, dslope F₁ w₀ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I)) =
          ∫ y in -B..B, dslope F₁ w₀ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            fderiv ℝ (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) I := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by linarith)] at hy
        have hnot : (s : ℂ) + (y : ℂ) * I ∉ tsupport μ := fun hm ↦
          not_lt.mpr (hseg hy).2 (hA_μ _ hm)
        rw [(hρ_fd_eq hnot).2]; ring
      rw [heq]
      exact hside _ I (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        hseg hseg_ann
    simp_rw [rectPullbackIntegral_def]
    rw [semmesRectBoundaryIntegral_def]
    exact (((hside_h (-B) (Or.inl rfl)).sub (hside_h B (Or.inr rfl))).add
      (hside_v B (Or.inr rfl))).sub (hside_v (-B) (Or.inl rfl))
  have hstrip_lim : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      Tendsto (fun n ↦ ∫ z in semmesHorizStrip A σ η, G₁ (u n z) * D n z 1 ∂volume) atTop
        (𝓝 (∫ z in semmesHorizStrip A σ η,
          F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀) ∂volume)) := by
    intro σ hσ
    set ST : Set ℂ := semmesHorizStrip A σ η
    have hST_meas : MeasurableSet ST := measurableSet_semmesHorizStrip A σ η
    have hST_comp : IsCompact ST := isCompact_semmesHorizStrip A σ η hσ
    have hST_ball : ST ⊆ S_ball := fun z hz ↦ hR_in_sub_ball (hstrip_sub hσ hz).2
    have hST_V : MapsTo (ρ : ℂ → ℂ) ST (Eᶜ ∩ {w₀}ᶜ) := fun z hz ↦
      ⟨hK_ann_maps (hstrip_sub hσ hz).1, hR_in_maps (hstrip_sub hσ hz).2⟩
    have hg_unif : TendstoUniformlyOn (fun n z ↦ G₁ (u n z)) (fun z ↦ G₁ (ρ z)) atTop ST := by
      refine (hST_comp.image ρ.continuous).comp_tendstoUniformlyOn (fun w hw ↦ ?_)
        (hu_unif.mono hST_ball)
      rcases hw with ⟨z, hz, rfl⟩
      exact hG₁_cont.continuousAt (hV_open.mem_nhds (hST_V hz))
    have hh_int : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) ST volume :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp (hDρ_int.mono_set hST_ball)
    have hh_L1 : Tendsto (fun n ↦ ∫⁻ z in ST, ‖D n z 1 - fderiv ℝ (ρ : ℂ → ℂ) z 1‖ₑ ∂volume)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_L1
        (fun _ ↦ zero_le) fun n ↦
          (lintegral_mono fun z ↦ ?_).trans (lintegral_mono_set hST_ball)
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using (D n z - fderiv ℝ (ρ : ℂ → ℂ) z).le_opNorm (1 : ℂ)
    have heq_target : (∫ z in ST, F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀) ∂volume) =
        ∫ z in ST, G₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 ∂volume :=
      setIntegral_congr_fun hST_meas fun z _ ↦ by simp only [G₁]; ring
    rw [heq_target]
    have hev_gc : ∀ᶠ n : ℕ in atTop, ContinuousOn (fun z ↦ G₁ (u n z)) ST := by
      filter_upwards [hev_maps] with n ⟨hmap_ann, hmap_in⟩
      exact hG₁_cont.comp (hu_c2 n).continuous.continuousOn
        fun z hz ↦ ⟨hmap_ann (hstrip_sub hσ hz).1, hmap_in (hstrip_sub hσ hz).2⟩
    rw [eventually_atTop] at hev_gc
    obtain ⟨N, hN⟩ := hev_gc
    exact (tendsto_add_atTop_iff_nat N).mp (tendsto_setIntegral_mul_of_unif_L1 hST_meas hST_comp
      (hG₁_cont.comp ρ.continuous.continuousOn hST_V)
      (fun m ↦ hN (m + N) (Nat.le_add_left N m))
      (fun m ↦ ((hD_cont (m + N)).clm_apply continuous_const).continuousOn)
      hh_int (hg_unif.seq_tendstoUniformlyOn (· + N) (tendsto_add_atTop_nat N))
      (hh_L1.comp (tendsto_add_atTop_nat N)))
  have hvert_lim : ∀ s ∈ ({-A, A} : Set ℝ),
      Tendsto (fun n ↦ ∫ ε in Icc η (2 * η),
          ∫ y in (-ε)..ε, G₁ (u n ((s : ℂ) + (y : ℂ) * I)) *
            D n ((s : ℂ) + (y : ℂ) * I) I ∂volume) atTop
        (𝓝 (∫ ε in Icc η (2 * η),
          I * (∫ y in (-ε)..ε, F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
              (ρ ((s : ℂ) + (y : ℂ) * I) - w₀)) ∂volume)) := fun s hs ↦ by
    have hγc : Continuous (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hseg_K : MapsTo (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I)
        (Icc (-(2 * η)) (2 * η)) K_hol := fun y hy ↦ by
      have hsre : ((s : ℂ) + (y : ℂ) * I).re ∈ Icc (-A) A := by
        rcases hs with hs | hs
        · rw [hs]; exact ⟨by simp, by simp; linarith⟩
        · rw [hs]; exact ⟨by simp; linarith, by simp⟩
      refine ⟨hR_in_sub_ball ⟨hsre, by simpa using hy⟩, ?_⟩
      have habs : |s| = A := hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hA])
        (fun h ↦ by rw [h, abs_of_pos hA])
      simpa [habs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
    have hseg_V : MapsTo (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I)
        (Icc (-(2 * η)) (2 * η)) (K_ann ∩ R_in) := fun y hy ↦ by
      rcases hs with hs | hs
      · rw [hs]
        exact ⟨Or.inl (Or.inr ⟨⟨by simp; linarith, by simp⟩,
            by simpa using hy⟩),
          ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩⟩
      · rw [hs]
        exact ⟨Or.inr ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩,
          ⟨⟨by simp; linarith, by simp⟩, by simpa using hy⟩⟩
    have hcongr_lim : (∫ ε in Icc η (2 * η),
          I * (∫ y in (-ε)..ε, F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
              (ρ ((s : ℂ) + (y : ℂ) * I) - w₀)) ∂volume) =
        ∫ ε in Icc η (2 * η),
          ∫ y in (-ε)..ε, G₁ (ρ ((s : ℂ) + (y : ℂ) * I)) *
            fderiv ℝ (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) I ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun ε hε ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [hε.1])] at hy
      have hym : y ∈ Icc (-(2 * η)) (2 * η) := Icc_subset_Icc (by linarith [hε.2]) hε.2 hy
      have hnot : (s : ℂ) + (y : ℂ) * I ∉ tsupport μ := fun hm ↦
        not_lt.mpr (hseg_K hym).2 (hA_μ _ hm)
      rw [(hρ_fd_eq hnot).2]; simp only [G₁]; ring
    rw [hcongr_lim]
    have hG_unif : TendstoUniformlyOn (fun n (y : ℝ) ↦ G₁ (u n ((s : ℂ) + (y : ℂ) * I)))
        (fun y : ℝ ↦ G₁ (ρ ((s : ℂ) + (y : ℂ) * I))) atTop (Icc (-(2 * η)) (2 * η)) := by
      refine (isCompact_Icc.image (ρ.continuous.comp hγc)).comp_tendstoUniformlyOn
        (fun w hw ↦ ?_)
        ((hu_unif.comp (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I)).mono fun y hy ↦ (hseg_K hy).1)
      rcases hw with ⟨y, hy, rfl⟩
      exact hG₁_cont.continuousAt (hV_open.mem_nhds
        ⟨hK_ann_maps (hseg_V hy).1, hR_in_maps (hseg_V hy).2⟩)
    have hD_s : TendstoUniformlyOn (fun n (y : ℝ) ↦ D n ((s : ℂ) + (y : ℂ) * I) I)
        (fun y : ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) I) atTop
        (Icc (-(2 * η)) (2 * η)) :=
      (ContinuousLinearMap.apply ℝ ℂ I).uniformContinuous.comp_tendstoUniformlyOn
        ((hD_unif.comp (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I)).mono hseg_K)
    have hfc_g : ContinuousOn (fun y : ℝ ↦ G₁ (ρ ((s : ℂ) + (y : ℂ) * I)))
        (Icc (-(2 * η)) (2 * η)) :=
      hG₁_cont.comp (ρ.continuous.comp hγc).continuousOn
        fun y hy ↦ ⟨hK_ann_maps (hseg_V hy).1, hR_in_maps (hseg_V hy).2⟩
    have hfc_d : ContinuousOn (fun y : ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) I)
        (Icc (-(2 * η)) (2 * η)) :=
      (hD_cont_compl.comp hγc.continuousOn
        fun y hy hm ↦ not_lt.mpr (hseg_K hy).2 (hA_μ _ hm)).clm_apply continuousOn_const
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc_g
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc_d
    have hmul := tendstoUniformlyOn_mul_of_bounded hG_unif hD_s hMg hMd
    have hev_c : ∀ᶠ n : ℕ in atTop,
        ContinuousOn (fun y : ℝ ↦ G₁ (u n ((s : ℂ) + (y : ℂ) * I)) *
          D n ((s : ℂ) + (y : ℂ) * I) I) (Icc (-(2 * η)) (2 * η)) := by
      filter_upwards [hev_maps] with n ⟨hmap_ann, hmap_in⟩
      exact (hG₁_cont.comp ((hu_c2 n).continuous.comp hγc).continuousOn
        fun y hy ↦ ⟨hmap_ann (hseg_V hy).1, hmap_in (hseg_V hy).2⟩).mul
        (((hD_cont n).comp hγc).clm_apply continuous_const).continuousOn
    rw [eventually_atTop] at hev_c
    obtain ⟨N, hN⟩ := hev_c
    exact (tendsto_add_atTop_iff_nat N).mp (tendsto_avg_vert_integral_of_unif hη
      (fun m ↦ hN (m + N) (Nat.le_add_left N m)) (hfc_g.mul hfc_d)
      (hmul.seq_tendstoUniformlyOn (· + N) (tendsto_add_atTop_nat N)))
  have hrhs_tendsto :=
    ((((hstrip_lim (Or.inr rfl)).sub (hstrip_lim (Or.inl rfl))).add
      (hvert_lim A (Or.inr rfl))).sub (hvert_lim (-A) (Or.inl rfl))).const_mul (η : ℂ)⁻¹
  exact tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr' (heq_n.mono fun _ h ↦ h.symm))

/-- **Averaged pullback Stokes jump theorem**: for a compactly supported `k`-Beltrami solution
`ρ` satisfying Gehring's reverse Hölder estimate, `F₁` holomorphic on `Eᶜ` vanishing at `∞`,
`A > 0` bounding `tsupport μ` and `ρ ⁻¹' E`, and `z₀ ∈ ℂ` with `z₀.im ≠ 0`, the vertical-averaged
horizontal pullback jump across `[-A, A]` tends to `F₁ (ρ z₀) * (2 * Real.pi * I)` as `η → 0⁺`. -/
theorem tendsto_avg_pullback_jump {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {F₁ : ℂ → ℂ} (hF₁_diff : DifferentiableOn ℂ F₁ Eᶜ)
    (hF₁_zero : Tendsto F₁ (cocompact ℂ) (𝓝 0))
    {A : ℝ} (hA : 0 < A)
    (hA_μ : ∀ z ∈ tsupport μ, ‖z‖ < A) (hA_E : ∀ z ∈ ρ ⁻¹' E, ‖z‖ < A)
    {z₀ : ℂ} (hz₀_im : z₀.im ≠ 0) :
    Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
        ∫ x in Icc (-A) A,
          (F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) *
              fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
                (ρ ((x : ℂ) + (ε : ℂ) * I) - ρ z₀) -
           F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) *
              fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
                (ρ ((x : ℂ) - (ε : ℂ) * I) - ρ z₀)))
      (𝓝[>] 0) (𝓝 (F₁ (ρ z₀) * (2 * Real.pi * I))) := by
  set w₀ : ℂ := ρ z₀
  have hpre_real : ρ ⁻¹' E ⊆ Complex.ofReal '' Set.univ := fun z hz ↦ by
    rcases hE_sub hz with ⟨w, hw, hwz⟩
    exact ρ.injective hwz ▸ hw
  have hw₀ : w₀ ∈ Eᶜ := fun hm ↦ by
    obtain ⟨t, _, ht⟩ := hpre_real hm
    have := congrArg Complex.im ht; simp at this; exact hz₀_im this.symm
  have houter := tendsto_outer_rectBoundaryIntegral_dslope hρ hG hE_comp hF₁_diff hF₁_zero hw₀
  set η₀ : ℝ := min (|z₀.im| / 4) 1
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) zero_lt_one
  have hρ_an : AnalyticOnNhd ℂ (ρ : ℂ → ℂ) (tsupport μ)ᶜ :=
    (analyticOnNhd_iff_differentiableOn (isClosed_tsupport μ).isOpen_compl).mpr
      hρ.differentiableOn_compl_tsupport
  have hvert_cont : ∀ s ∈ ({-A, A} : Set ℝ),
      ContinuousOn (fun y : ℝ ↦
        F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
          (ρ ((s : ℂ) + (y : ℂ) * I) - w₀)) (Icc (-(2 * η₀)) (2 * η₀)) := fun s hs ↦ by
    have hγc : Continuous (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hnormA : ∀ y : ℝ, A ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := fun y ↦ by
      have habs : |s| = A := hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hA])
        (fun h ↦ by rw [h, abs_of_pos hA])
      simpa [habs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
    have hne_w0 : ∀ y ∈ Icc (-(2 * η₀)) (2 * η₀), ρ ((s : ℂ) + (y : ℂ) * I) - w₀ ≠ 0 :=
      fun y hy h0 ↦ by
        have hzeq : (s : ℂ) + (y : ℂ) * I = z₀ := ρ.injective (sub_eq_zero.mp h0)
        have him : |y| ≤ 2 * η₀ := abs_le.mpr hy
        have h2 : 2 * η₀ ≤ |z₀.im| / 2 := by linarith [min_le_left (|z₀.im| / 4) 1]
        have hzim : z₀.im = y := by have := congrArg Complex.im hzeq; simpa using this.symm
        rw [hzim] at h2; linarith [abs_pos.mpr hz₀_im]
    exact ((hF₁_diff.continuousOn.comp (ρ.continuous.comp hγc).continuousOn
        fun y _ hm ↦ not_lt.mpr (hnormA y) (hA_E _ hm)).mul
      (hρ_an.deriv.continuousOn.comp hγc.continuousOn
        fun y _ hm ↦ not_lt.mpr (hnormA y) (hA_μ _ hm))).div
      ((ρ.continuous.comp hγc).continuousOn.sub continuousOn_const) hne_w0
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hvert_cont A (Or.inr rfl))
  obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn (hvert_cont (-A) (Or.inl rfl))
  set Mv : ℝ := max (max MR ML) 0
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hDρ_loc : IntegrableOn (fderiv ℝ (ρ : ℂ → ℂ))
      (closedBall (0 : ℂ) (A + 2 * η₀ + 1)) volume :=
    (hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn
      hρ.isQuasiconformalHomeomorphOn).locallyIntegrableOn_deriv.integrableOn_compact_subset
      (subset_univ _) (isCompact_closedBall (0 : ℂ) (A + 2 * η₀ + 1))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδv_pos : 0 < δ / (8 * Mv + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη₀_pos hδv_pos)] with η ⟨hη_pos, hη_lt⟩
  have hη_le : η < η₀ := hη_lt.trans_le (min_le_left _ _)
  have h2η_im : 2 * η < |z₀.im| := by
    have h1 : η₀ ≤ |z₀.im| / 4 := min_le_left _ _
    linarith [abs_pos.mpr hz₀_im]
  let VR : ℂ := ∫ ε in Icc η (2 * η),
    I * (∫ y in (-ε)..ε,
      F₁ (ρ ((A : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((A : ℂ) + (y : ℂ) * I) /
        (ρ ((A : ℂ) + (y : ℂ) * I) - w₀)) ∂volume
  let VL : ℂ := ∫ ε in Icc η (2 * η),
    I * (∫ y in (-ε)..ε,
      F₁ (ρ (((-A : ℝ) : ℂ) + (y : ℂ) * I)) *
        deriv (ρ : ℂ → ℂ) (((-A : ℝ) : ℂ) + (y : ℂ) * I) /
        (ρ (((-A : ℝ) : ℂ) + (y : ℂ) * I) - w₀)) ∂volume
  let SP : ℂ := ∫ z in semmesHorizStrip A 1 η,
    F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀) ∂volume
  let SM : ℂ := ∫ z in semmesHorizStrip A (-1) η,
    F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀) ∂volume
  have hconst_eq : -(F₁ w₀ * (2 * Real.pi * I)) = (η : ℂ)⁻¹ * (SM - SP + VR - VL) := by
    refine tendsto_nhds_unique houter (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioi_mem_atTop (max A (2 * η))] with B hB
    exact (avg_pullback_eq_outer_of_beltrami hρ hE_comp hE_sub hF₁_diff hA hη_pos
      ((le_max_left A (2 * η)).trans_lt hB) ((le_max_right A (2 * η)).trans_lt hB)
      hA_μ hA_E h2η_im).symm
  have hstrip_int : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      IntegrableOn (fun z : ℂ ↦ F₁ (ρ z) * fderiv ℝ (ρ : ℂ → ℂ) z 1 / (ρ z - w₀))
        (semmesHorizStrip A σ η) volume := by
    intro σ hσ
    have hsub_ball : semmesHorizStrip A σ η ⊆ closedBall (0 : ℂ) (A + 2 * η₀ + 1) := by
      intro z hz
      rw [mem_semmesHorizStrip_iff] at hz
      rw [mem_closedBall_zero_iff]
      have hre : |z.re| ≤ A := abs_le.mpr hz.1
      have him : |z.im| ≤ 2 * η := by
        rcases hσ with rfl | rfl
        · rw [abs_of_pos (by linarith [hz.2.1])]; linarith [hz.2.2]
        · rw [abs_of_neg (by linarith [hz.2.1])]; linarith [hz.2.2]
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hmaps_E : MapsTo (ρ : ℂ → ℂ) (semmesHorizStrip A σ η) Eᶜ := fun z hz hm ↦ by
      obtain ⟨t, _, ht⟩ := hpre_real hm
      have him0 : z.im = 0 := by have := congrArg Complex.im ht; simpa using this.symm
      rw [mem_semmesHorizStrip_iff] at hz
      rcases hσ with rfl | rfl <;> linarith [hz.2.1]
    have hne_w0 : ∀ z ∈ semmesHorizStrip A σ η, ρ z - w₀ ≠ 0 := fun z hz h0 ↦ by
      have hzeq : z = z₀ := ρ.injective (sub_eq_zero.mp h0)
      rw [mem_semmesHorizStrip_iff] at hz
      have him : |z.im| ≤ 2 * η := by
        rcases hσ with rfl | rfl
        · rw [abs_of_pos (by linarith [hz.2.1])]; linarith [hz.2.2]
        · rw [abs_of_neg (by linarith [hz.2.1])]; linarith [hz.2.2]
      rw [hzeq] at him; linarith
    have hgc : ContinuousOn (fun z : ℂ ↦ F₁ (ρ z) / (ρ z - w₀)) (semmesHorizStrip A σ η) :=
      (hF₁_diff.continuousOn.comp ρ.continuous.continuousOn hmaps_E).div
        (ρ.continuous.continuousOn.sub continuousOn_const) hne_w0
    obtain ⟨Mg, hMg⟩ := (isCompact_semmesHorizStrip A σ η hσ).exists_bound_of_continuousOn hgc
    have hD1 : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1)
        (semmesHorizStrip A σ η) volume :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp (hDρ_loc.mono_set hsub_ball)
    refine ((hD1.norm.const_mul (max Mg 0)).mono'
      ((hgc.aestronglyMeasurable (measurableSet_semmesHorizStrip A σ η)).mul
        hD1.aestronglyMeasurable) ?_).congr (ae_of_all _ fun z ↦ by
          change (F₁ (ρ z) / (ρ z - w₀)) * fderiv ℝ (ρ : ℂ → ℂ) z 1 = _
          ring)
    filter_upwards [ae_restrict_mem (measurableSet_semmesHorizStrip A σ η)] with z hz
    change ‖(F₁ (ρ z) / (ρ z - w₀)) * fderiv ℝ (ρ : ℂ → ℂ) z 1‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMg z hz).trans (le_max_left Mg 0)) (norm_nonneg _)
  have hSP_eq := setIntegral_semmesHorizStrip_eq (Or.inl rfl) (hstrip_int (Or.inl rfl))
  have hSM_eq := setIntegral_semmesHorizStrip_eq (Or.inr rfl) (hstrip_int (Or.inr rfl))
  obtain ⟨hSP_int, hae_pos⟩ :=
    semmesHorizStrip_slice_integrable (Or.inl rfl) (hstrip_int (Or.inl rfl))
  obtain ⟨hSM_int, hae_neg⟩ :=
    semmesHorizStrip_slice_integrable (Or.inr rfl) (hstrip_int (Or.inr rfl))
  have hcomb : (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
      (F₁ (ρ ((x : ℂ) + (ε : ℂ) * I)) * fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 /
          (ρ ((x : ℂ) + (ε : ℂ) * I) - w₀) -
       F₁ (ρ ((x : ℂ) - (ε : ℂ) * I)) * fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) - (ε : ℂ) * I) 1 /
          (ρ ((x : ℂ) - (ε : ℂ) * I) - w₀))) = SP - SM := by
    dsimp only [SP, SM]
    rw [← hSP_eq, ← hSM_eq, ← integral_sub hSP_int hSM_int]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos, hae_neg] with ε hp hm
    rw [← integral_sub hp hm]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp [sub_eq_add_neg]
  have hdiff_eq : (η : ℂ)⁻¹ * (SP - SM) - F₁ w₀ * (2 * Real.pi * I) = (η : ℂ)⁻¹ * (VR - VL) := by
    linear_combination hconst_eq
  have hvert_bd : ∀ s ∈ ({-A, A} : Set ℝ),
      ‖∫ ε in Icc η (2 * η), I * (∫ y in (-ε)..ε,
        F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
          (ρ ((s : ℂ) + (y : ℂ) * I) - w₀)) ∂volume‖ ≤ 4 * Mv * η ^ 2 := fun s hs ↦ by
    have hcont_s : IntegrableOn (fun ε : ℝ ↦ I * (∫ y in (-ε)..ε,
        F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
          (ρ ((s : ℂ) + (y : ℂ) * I) - w₀))) (Icc η (2 * η)) volume :=
      (continuousOn_const.mul ((continuousOn_symm_intervalIntegral (by positivity)
        (hvert_cont s hs)).mono (Icc_subset_Icc hη_pos.le (by linarith)))).integrableOn_compact
        isCompact_Icc
    calc ‖∫ ε in Icc η (2 * η), _ ∂volume‖
        ≤ ∫ ε in Icc η (2 * η), ‖I * (∫ y in (-ε)..ε,
            F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
              (ρ ((s : ℂ) + (y : ℂ) * I) - w₀))‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc η (2 * η), (4 * η * Mv) ∂volume := by
          refine setIntegral_mono_on hcont_s.norm (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun ε hε ↦ ?_
          rw [norm_mul, Complex.norm_I, one_mul]
          have hbd_y : ∀ y ∈ uIoc (-ε) ε,
              ‖F₁ (ρ ((s : ℂ) + (y : ℂ) * I)) * deriv (ρ : ℂ → ℂ) ((s : ℂ) + (y : ℂ) * I) /
                (ρ ((s : ℂ) + (y : ℂ) * I) - w₀)‖ ≤ Mv := fun y hy ↦ by
            have hym : y ∈ Icc (-(2 * η₀)) (2 * η₀) := by
              have h1 := uIoc_subset_uIcc hy
              rw [uIcc_of_le (by linarith [hε.1])] at h1
              exact Icc_subset_Icc (by linarith [hε.2]) (by linarith [hε.2]) h1
            rcases hs with rfl | rfl
            · exact (hML y hym).trans ((le_max_right _ _).trans (le_max_left _ _))
            · exact (hMR y hym).trans ((le_max_left _ _).trans (le_max_left _ _))
          calc ‖∫ y in (-ε)..ε, _‖
              ≤ Mv * |ε - (-ε)| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
            _ = 2 * ε * Mv := by
                rw [show ε - (-ε) = 2 * ε by ring, abs_of_nonneg (by linarith [hε.1])]; ring
            _ ≤ 4 * η * Mv :=
                mul_le_mul_of_nonneg_right (by linarith [hε.2]) hMv_nn
      _ = 4 * Mv * η ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  rw [dist_eq_norm, hcomb, hdiff_eq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hη_pos.le]
  have hVR_le : ‖VR‖ ≤ 4 * Mv * η ^ 2 := hvert_bd A (Or.inr rfl)
  have hVL_le : ‖VL‖ ≤ 4 * Mv * η ^ 2 := hvert_bd (-A) (Or.inl rfl)
  have hlt2 : η < δ / (8 * Mv + 1) := hη_lt.trans_le (min_le_right _ _)
  calc η⁻¹ * ‖VR - VL‖
      ≤ η⁻¹ * (‖VR‖ + ‖VL‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ η⁻¹ * (4 * Mv * η ^ 2 + 4 * Mv * η ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hVR_le hVL_le) (by positivity)
    _ = 8 * Mv * η := by
        rw [show (4 * Mv * η ^ 2 + 4 * Mv * η ^ 2) = η * (8 * Mv * η) by ring,
          ← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
    _ ≤ (8 * Mv + 1) * η := by nlinarith
    _ < (8 * Mv + 1) * (δ / (8 * Mv + 1)) := mul_lt_mul_of_pos_left hlt2 (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

end AveragedPullbackIdentity

end Complex
