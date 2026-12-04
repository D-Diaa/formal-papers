/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.BorderedSubsurface

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Interval.Set.IsoIoo
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Exterior Bordered Manifolds, Two-Sided Bicollars, and Complementary Components

This module proves that for any compact bordered subsurface `P` of a topological surface `S`
without boundary:

1. `S \ interior P.carrier` is a topological `2`-manifold with boundary
   (`isSurfaceWithBoundary_compl_interior`).
2. `manifoldBoundary2 ↥P.carrier` admits a two-sided open bicollar embedding in `S`
   (`exists_boundaryBicollar`).
3. When `S` is connected, `P.carrierᶜ` has finitely many connected components
   (`finite_connectedComponents_compl`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Manifold unitInterval

namespace PaperLib

namespace CompactBorderedSubsurface

variable {S : Type*} [TopologicalSpace S]

private theorem chord_mem_ball {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t : ℂ) * p + (t : ℂ) * q) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  have hp2 : p.re ^ 2 + p.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hp
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  have hq2 : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hq
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  have hdiff : 0 < (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : (p.re - q.re) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
    have h2 : (p.im - q.im) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
    exact hpq (Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))
  have hprod : 0 < t * (1 - t) * ((p.re - q.re) ^ 2 + (p.im - q.im) ^ 2) :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hdiff
  rw [Complex.normSq_apply]
  have hid : ((1 - t) * p.re + t * q.re) ^ 2 + ((1 - t) * p.im + t * q.im) ^ 2 =
      (1 - t) * (p.re ^ 2 + p.im ^ 2) + t * (q.re ^ 2 + q.im ^ 2) -
        t * (1 - t) * ((p.re - q.re) ^ 2 + (p.im - q.im) ^ 2) := by ring
  have hre : (((1 - t : ℂ) * p + (t : ℂ) * q).re) = (1 - t) * p.re + t * q.re := by simp
  have him : (((1 - t : ℂ) * p + (t : ℂ) * q).im) = (1 - t) * p.im + t * q.im := by simp
  rw [hre, him, ← sq, ← sq, hid, hp2, hq2]
  linarith

private theorem exists_halfPlaneChart_at_frontier (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) {x : S} (hx : x ∈ frontier P.carrier) :
    ∃ φ : OpenPartialHomeomorph ↥(interior P.carrier)ᶜ (ℝ × Set.Ici (0 : ℝ)),
      (⟨x, hx.2⟩ : ↥(interior P.carrier)ᶜ) ∈ φ.source := by
  classical
  have : T2Space S := hS.1
  have hxP : x ∈ P.carrier := P.isClosed_carrier.frontier_eq ▸ hx |>.1
  have hxb : (⟨x, hxP⟩ : ↥P.carrier) ∈ TopologicalSpace.manifoldBoundary2 ↥P.carrier := by
    by_contra hnot
    exact hx.2 ((notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary hxP).1 hnot)
  obtain ⟨eb, heb_emb, r₀, hr₀⟩ :=
    exists_openEmbedding_real_boundary P.isSurfaceWithBoundary ⟨⟨x, hxP⟩, hxb⟩
  let γ : ℝ → S := fun t ↦ (eb (r₀ + t)).1.1
  have hγ_cont : Continuous γ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (heb_emb.continuous.comp (continuous_const.add continuous_id)))
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    have h1 := heb_emb.injective (Subtype.ext (Subtype.ext h))
    linarith
  have hγ0 : γ 0 = x := by
    dsimp only [γ]
    rw [add_zero, hr₀]
  have hγ_fr : ∀ t, γ t ∈ frontier P.carrier := fun t ↦ by
    rw [← val_manifoldBoundary2_eq_frontier hS P]
    exact ⟨(eb (r₀ + t)).1, (eb (r₀ + t)).2, rfl⟩
  let chartedS : ChartedSpace (ℝ × ℝ) S :=
    { atlas := Set.range (fun y : S ↦ Classical.choose (hS.exists_openPartialHomeomorph y))
      chartAt := fun y ↦ Classical.choose (hS.exists_openPartialHomeomorph y)
      mem_chart_source := fun y ↦ Classical.choose_spec (hS.exists_openPartialHomeomorph y)
      chart_mem_atlas := fun y ↦ mem_range_self y }
  obtain ⟨V₀, hV₀_open, -, hxV₀, φ₀, hφ₀_zero⟩ :=
    Homeomorph.MappingClassGroup.exists_chart_ball_three (E := ℝ × ℝ) (by simp) isOpen_univ
      (mem_univ x)
  have hγ_nhd : γ ⁻¹' V₀ ∈ 𝓝 (0 : ℝ) :=
    hγ_cont.continuousAt.preimage_mem_nhds (hV₀_open.mem_nhds (hγ0.symm ▸ hxV₀))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hγ_nhd
  -- Shrink `δ` if needed; using `δ / 2` gives `Icc (-δ') δ' ⊆ V₀`
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_sub : ∀ t ∈ Icc (-δ') δ', γ t ∈ V₀ := fun t ht ↦ by
    refine hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : -δ < -δ' := by dsimp [δ']; linarith
      have h2 : δ' < δ := by dsimp [δ']; linarith
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- Closed complement of `γ '' Ioo (-δ') δ'` inside `frontier P.carrier`
  have hM := P.isSurfaceWithBoundary
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp hM.isClosed_manifoldBoundary2.isCompact
  let U_b_sub : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    eb '' Ioo (r₀ - δ') (r₀ + δ')
  have hU_b_open : IsOpen U_b_sub := heb_emb.isOpenMap _ isOpen_Ioo
  let F_b : Set S := (fun b : TopologicalSpace.manifoldBoundary2 ↥P.carrier ↦ b.1.1) '' U_b_subᶜ
  have hF_b_closed : IsClosed F_b :=
    (hU_b_open.isClosed_compl.isCompact.image
      (continuous_subtype_val.comp continuous_subtype_val)).isClosed
  have hx_not_Fb : x ∉ F_b := by
    rintro ⟨b, hb_not, hbx⟩
    apply hb_not
    have hb_eq : b = eb r₀ := Subtype.ext (Subtype.ext (hbx.trans (congrArg (·.1.1) hr₀.symm)))
    rw [hb_eq]
    exact mem_image_of_mem eb ⟨by linarith, by linarith⟩
  have hFb_compl : ∀ t : ℝ, γ t ∉ F_b → t ∈ Ioo (-δ') δ' := fun t ht ↦ by
    by_contra hnot
    apply ht
    refine ⟨eb (r₀ + t), fun hmem ↦ ?_, rfl⟩
    obtain ⟨s, hs, hse⟩ := hmem
    have hst : s = r₀ + t := heb_emb.injective hse
    rw [hst] at hs
    exact hnot ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Open subset around `0` inside `ball (0 : ℂ) 3` avoiding `F_b`
  let V₁ : Set S := V₀ ∩ F_bᶜ
  have hV₁_open : IsOpen V₁ := hV₀_open.inter hF_b_closed.isOpen_compl
  have hxV₁ : x ∈ V₁ := ⟨hxV₀, hx_not_Fb⟩
  let W_C : Set (ball (0 : ℂ) 3) := φ₀.symm ⁻¹' {u : V₀ | u.1 ∈ V₁}
  have hW_C_open : IsOpen W_C :=
    (hV₁_open.preimage continuous_subtype_val).preimage φ₀.symm.continuous
  have h0_mem_WC : (⟨0, mem_ball_self (by norm_num)⟩ : ball (0 : ℂ) 3) ∈ W_C := by
    change (φ₀.symm ⟨0, mem_ball_self (by norm_num)⟩ : S) ∈ V₁
    have h0_eq : (⟨0, mem_ball_self (by norm_num)⟩ : ball (0 : ℂ) 3) = φ₀ ⟨x, hxV₀⟩ :=
      hφ₀_zero.symm
    rw [h0_eq, φ₀.symm_apply_apply]
    exact hxV₁
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.isOpenMap_subtype_val _ hW_C_open) 0 (by
      exact ⟨⟨0, mem_ball_self (by norm_num)⟩, h0_mem_WC, rfl⟩)
  let z_neg : ℂ := (φ₀ ⟨γ (-δ'), hδ'_sub (-δ') ⟨le_refl _, by linarith⟩⟩).1
  let z_pos : ℂ := (φ₀ ⟨γ δ', hδ'_sub δ' ⟨by linarith, le_refl _⟩⟩).1
  have hz_neg_ne : z_neg ≠ 0 := fun h ↦ by
    have h1 : φ₀ ⟨γ (-δ'), hδ'_sub (-δ') ⟨le_refl _, by linarith⟩⟩ = φ₀ ⟨x, hxV₀⟩ :=
      Subtype.ext (h.trans (congrArg Subtype.val hφ₀_zero.symm))
    have h2 : γ (-δ') = γ 0 := (congrArg Subtype.val (φ₀.injective h1)).trans hγ0.symm
    linarith [hγ_inj h2]
  have hz_pos_ne : z_pos ≠ 0 := fun h ↦ by
    have h1 : φ₀ ⟨γ δ', hδ'_sub δ' ⟨by linarith, le_refl _⟩⟩ = φ₀ ⟨x, hxV₀⟩ :=
      Subtype.ext (h.trans (congrArg Subtype.val hφ₀_zero.symm))
    have h2 : γ δ' = γ 0 := (congrArg Subtype.val (φ₀.injective h1)).trans hγ0.symm
    linarith [hγ_inj h2]
  let ρ : ℝ := min (min (r₁ / 2) 1) (min (‖z_neg‖ / 2) (‖z_pos‖ / 2))
  have hρ_pos : 0 < ρ := by
    refine lt_min (lt_min (half_pos hr₁_pos) one_pos)
      (lt_min (half_pos (norm_pos_iff.mpr hz_neg_ne)) (half_pos (norm_pos_iff.mpr hz_pos_ne)))
  have hρ_lt_r₁ : ρ < r₁ := lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _)
    (half_lt_self hr₁_pos))
  have hρ_le_one : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_lt_neg : ρ < ‖z_neg‖ := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (norm_pos_iff.mpr hz_neg_ne)))
  have hρ_lt_pos : ρ < ‖z_pos‖ := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (norm_pos_iff.mpr hz_pos_ne)))
  -- Map `Icc (-δ') δ'` into `ℂ` rescaled by `1 / ρ`
  let g : Icc (-δ') δ' → ℂ := fun t ↦ (φ₀ ⟨γ t.1, hδ'_sub t.1 t.2⟩).1 / (ρ : ℂ)
  have hg_cont : Continuous g := by
    refine Continuous.div_const ?_ _
    refine continuous_subtype_val.comp (φ₀.continuous.comp ?_)
    exact Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) _
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have h1 := mul_right_cancel₀ (inv_ne_zero hρc) h
    have h2 := φ₀.injective (Subtype.ext h1)
    have h3 : γ t₁.1 = γ t₂.1 := congrArg (Subtype.val : V₀ → S) h2
    exact Subtype.ext (hγ_inj h3)
  have hg0 : g ⟨0, ⟨by linarith, by linarith⟩⟩ = 0 := by
    dsimp [g]
    have h1 : (⟨γ 0, hδ'_sub 0 ⟨by linarith, by linarith⟩⟩ : V₀) = ⟨x, hxV₀⟩ := Subtype.ext hγ0
    rw [h1, hφ₀_zero]
    simp
  -- Exit times `s₋ ∈ [-δ', 0)` and `s₊ ∈ (0, δ']`
  have hIcc_compact : IsCompact (Icc (-δ') δ') := isCompact_Icc
  let S_neg : Set (Icc (-δ') δ') := {t | t.1 ≤ 0 ∧ 1 ≤ ‖g t‖}
  let S_pos : Set (Icc (-δ') δ') := {t | 0 ≤ t.1 ∧ 1 ≤ ‖g t‖}
  have hSneg_closed : IsClosed S_neg :=
    (isClosed_Iic.preimage continuous_subtype_val).inter
      (isClosed_Ici.preimage hg_cont.norm)
  have hSpos_closed : IsClosed S_pos :=
    (isClosed_Ici.preimage continuous_subtype_val).inter
      (isClosed_Ici.preimage hg_cont.norm)
  have hKneg_comp : IsCompact (Subtype.val '' S_neg) :=
    hSneg_closed.isCompact.image continuous_subtype_val
  have hKpos_comp : IsCompact (Subtype.val '' S_pos) :=
    hSpos_closed.isCompact.image continuous_subtype_val
  have hneg_mem : (-δ') ∈ Subtype.val '' S_neg := by
    refine ⟨⟨-δ', ⟨le_refl _, by linarith⟩⟩, ⟨by linarith, ?_⟩, rfl⟩
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      one_le_div hρ_pos]
    exact hρ_lt_neg.le
  have hpos_mem : δ' ∈ Subtype.val '' S_pos := by
    refine ⟨⟨δ', ⟨by linarith, le_refl _⟩⟩, ⟨by linarith, ?_⟩, rfl⟩
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      one_le_div hρ_pos]
    exact hρ_lt_pos.le
  let s_neg : ℝ := sSup (Subtype.val '' S_neg)
  let s_pos : ℝ := sInf (Subtype.val '' S_pos)
  obtain ⟨t_neg, ht_neg_S, ht_neg_val⟩ := hKneg_comp.sSup_mem ⟨-δ', hneg_mem⟩
  obtain ⟨t_pos, ht_pos_S, ht_pos_val⟩ := hKpos_comp.sInf_mem ⟨δ', hpos_mem⟩
  have hs_neg_mem : s_neg ∈ Icc (-δ') δ' := by
    dsimp only [s_neg]; rw [← ht_neg_val]; exact t_neg.2
  have hs_pos_mem : s_pos ∈ Icc (-δ') δ' := by
    dsimp only [s_pos]; rw [← ht_pos_val]; exact t_pos.2
  have hs_neg_lt0 : s_neg < 0 := by
    refine lt_of_le_of_ne (by dsimp only [s_neg]; rw [← ht_neg_val]; exact ht_neg_S.1) fun h0 ↦ ?_
    have hge1 : 1 ≤ ‖g ⟨0, ⟨by linarith, by linarith⟩⟩‖ := by
      have : t_neg = ⟨0, ⟨by linarith, by linarith⟩⟩ := Subtype.ext (ht_neg_val.trans h0)
      exact this ▸ ht_neg_S.2
    rw [hg0, norm_zero] at hge1
    linarith
  have hs_pos_gt0 : 0 < s_pos := by
    refine lt_of_le_of_ne (by dsimp only [s_pos]; rw [← ht_pos_val]; exact ht_pos_S.1) fun h0 ↦ ?_
    have hge1 : 1 ≤ ‖g ⟨0, ⟨by linarith, by linarith⟩⟩‖ := by
      have : t_pos = ⟨0, ⟨by linarith, by linarith⟩⟩ := Subtype.ext (ht_pos_val.trans h0.symm)
      exact this ▸ ht_pos_S.2
    rw [hg0, norm_zero] at hge1
    linarith
  have hgnorm_lt1 : ∀ (t : Icc (-δ') δ'), s_neg < t.1 → t.1 < s_pos → ‖g t‖ < 1 := by
    intro t hts1 hts2
    by_contra hge
    push Not at hge
    rcases le_or_gt t.1 0 with hle0 | hgt0
    · have hmem : t.1 ∈ Subtype.val '' S_neg := ⟨t, ⟨hle0, hge⟩, rfl⟩
      exact hts1.not_ge (le_csSup hKneg_comp.bddAbove hmem)
    · have hmem : t.1 ∈ Subtype.val '' S_pos := ⟨t, ⟨hgt0.le, hge⟩, rfl⟩
      exact hts2.not_ge (csInf_le hKpos_comp.bddBelow hmem)
  have hnorm_sneg : ‖g ⟨s_neg, hs_neg_mem⟩‖ = 1 := by
    refine le_antisymm ?_ (by
      have : t_neg = ⟨s_neg, hs_neg_mem⟩ := Subtype.ext ht_neg_val
      exact this ▸ ht_neg_S.2)
    by_contra hgt1
    push Not at hgt1
    have hopen : IsOpen {t : Icc (-δ') δ' | 1 < ‖g t‖} :=
      isOpen_Ioi.preimage hg_cont.norm
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hopen ⟨s_neg, hs_neg_mem⟩ hgt1
    let t₁_val : ℝ := min (s_neg + η / 2) (s_neg / 2)
    have ht₁_gt : s_neg < t₁_val := lt_min (by linarith) (by linarith)
    have ht₁_lt0 : t₁_val < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ht₁_mem : t₁_val ∈ Icc (-δ') δ' :=
      ⟨by linarith [hs_neg_mem.1], by linarith [hs_neg_mem.2]⟩
    have ht₁_dist : dist (⟨t₁_val, ht₁_mem⟩ : Icc (-δ') δ') ⟨s_neg, hs_neg_mem⟩ < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have hle : t₁_val ≤ s_neg + η / 2 := min_le_left _ _
      linarith
    have h1 : 1 < ‖g ⟨t₁_val, ht₁_mem⟩‖ := hη_ball ht₁_dist
    have h2 : ‖g ⟨t₁_val, ht₁_mem⟩‖ < 1 := hgnorm_lt1 ⟨t₁_val, ht₁_mem⟩ ht₁_gt (by linarith)
    linarith
  have hnorm_spos : ‖g ⟨s_pos, hs_pos_mem⟩‖ = 1 := by
    refine le_antisymm ?_ (by
      have : t_pos = ⟨s_pos, hs_pos_mem⟩ := Subtype.ext ht_pos_val
      exact this ▸ ht_pos_S.2)
    by_contra hgt1
    push Not at hgt1
    have hopen : IsOpen {t : Icc (-δ') δ' | 1 < ‖g t‖} :=
      isOpen_Ioi.preimage hg_cont.norm
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hopen ⟨s_pos, hs_pos_mem⟩ hgt1
    let t₂_val : ℝ := max (s_pos - η / 2) (s_pos / 2)
    have ht₂_lt : t₂_val < s_pos := max_lt (by linarith) (by linarith)
    have ht₂_gt0 : 0 < t₂_val := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht₂_mem : t₂_val ∈ Icc (-δ') δ' :=
      ⟨by linarith [hs_pos_mem.1], by linarith [hs_pos_mem.2]⟩
    have ht₂_dist : dist (⟨t₂_val, ht₂_mem⟩ : Icc (-δ') δ') ⟨s_pos, hs_pos_mem⟩ < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₂_lt), neg_sub]
      have hge : s_pos - η / 2 ≤ t₂_val := le_max_left _ _
      linarith
    have h1 : 1 < ‖g ⟨t₂_val, ht₂_mem⟩‖ := hη_ball ht₂_dist
    have h2 : ‖g ⟨t₂_val, ht₂_mem⟩‖ < 1 := hgnorm_lt1 ⟨t₂_val, ht₂_mem⟩ (by linarith) ht₂_lt
    linarith
  -- Crosscut `α` and straight chord `β`
  have hs_lt : s_neg < s_pos := lt_trans hs_neg_lt0 hs_pos_gt0
  let param : I → Icc (-δ') δ' := fun u ↦
    ⟨(1 - u.1) * s_neg + u.1 * s_pos, by
      have h1 : s_neg ≤ (1 - u.1) * s_neg + u.1 * s_pos := by nlinarith [u.2.1, u.2.2, hs_lt]
      have h2 : (1 - u.1) * s_neg + u.1 * s_pos ≤ s_pos := by nlinarith [u.2.1, u.2.2, hs_lt]
      exact ⟨h1.trans' hs_neg_mem.1, h2.trans hs_pos_mem.2⟩⟩
  have hparam_cont : Continuous param := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  have hparam_inj : Function.Injective param := fun u₁ u₂ h ↦ by
    have hv := congrArg Subtype.val h
    dsimp [param] at hv
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hs_lt.ne') (by linarith))
  let α : I → ℂ := fun u ↦ g (param u)
  have hα_cont : Continuous α := hg_cont.comp hparam_cont
  have hα_inj : Function.Injective α := hg_inj.comp hparam_inj
  have hα0 : α 0 ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hp0 : param 0 = ⟨s_neg, hs_neg_mem⟩ := Subtype.ext (by simp [param])
    dsimp [α]; rw [hp0]; exact hnorm_sneg
  have hα1 : α 1 ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hp1 : param 1 = ⟨s_pos, hs_pos_mem⟩ := Subtype.ext (by simp [param])
    dsimp [α]; rw [hp1]; exact hnorm_spos
  have hα_int : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro z ⟨u, hu, rfl⟩
    have hu0 : (0 : ℝ) < u.1 := hu.1
    have hu1 : u.1 < 1 := hu.2
    rw [mem_ball_zero_iff]
    refine hgnorm_lt1 (param u) ?_ ?_
    · dsimp [param]; nlinarith [hu0, hu1, hs_lt]
    · dsimp [param]; nlinarith [hu0, hu1, hs_lt]
  let β : I → ℂ := fun u ↦ (1 - (u.1 : ℂ)) * α 0 + (u.1 : ℂ) * α 1
  have hβ_cont : Continuous β :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  have hα01_ne : α 0 ≠ α 1 := fun h ↦ by
    have h01 : (0 : I) = 1 := hα_inj h
    exact zero_ne_one (congrArg Subtype.val h01)
  have hβ_inj : Function.Injective β := fun u₁ u₂ h ↦ by
    dsimp [β] at h
    have hsub : ((u₁.1 - u₂.1 : ℝ) : ℂ) * (α 1 - α 0) = 0 := by
      push_cast; linear_combination h
    rcases mul_eq_zero.mp hsub with h0 | hdiff
    · exact Subtype.ext (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))
    · exact absurd (sub_eq_zero.mp hdiff).symm hα01_ne
  have hβ0 : α 0 = β 0 := by simp [β]
  have hβ1 : α 1 = β 1 := by simp [β]
  have hβ_int : β '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro z ⟨u, hu, rfl⟩
    exact chord_mem_ball (mem_sphere_zero_iff_norm.mp hα0)
      (mem_sphere_zero_iff_norm.mp hα1) hα01_ne hu.1 hu.2
  obtain ⟨h, hh_sphere, hh_arc⟩ :=
    TauCeti.exists_homeomorph_closedBall_crosscut_rel_boundary
      hα_cont hα_inj hβ_cont hβ_inj hβ0 hβ1 hα0 hα1 hα_int hβ_int
  -- Avoid `K_rest` (the rest of `g` outside `Ioo s_neg s_pos`)
  let R_set : Set (Icc (-δ') δ') := {t | t.1 ≤ s_neg ∨ s_pos ≤ t.1}
  have hR_closed : IsClosed R_set :=
    (isClosed_Iic.preimage continuous_subtype_val).union
      (isClosed_Ici.preimage continuous_subtype_val)
  let K_rest : Set ℂ := g '' R_set
  have hK_rest_closed : IsClosed K_rest :=
    (hR_closed.isCompact.image hg_cont).isClosed
  have h0_not_Krest : (0 : ℂ) ∉ K_rest := by
    rintro ⟨t, htR, hgt⟩
    have ht0 : t = ⟨0, ⟨by linarith, by linarith⟩⟩ := hg_inj (hgt.trans hg0.symm)
    rcases htR with hle | hge
    · have : t.1 = 0 := congrArg Subtype.val ht0
      linarith
    · have : t.1 = 0 := congrArg Subtype.val ht0
      linarith
  let U_ball : Set ℂ := ball (0 : ℂ) 1 \ K_rest
  have hU_ball_open : IsOpen U_ball := isOpen_ball.sdiff hK_rest_closed
  have h0_U_ball : (0 : ℂ) ∈ U_ball := ⟨mem_ball_self one_pos, h0_not_Krest⟩
  -- Rigid motion `T` mapping `β` to `[0, ‖α 1 - α 0‖]` on the real axis
  let pC : ℂ := α 0
  let qC : ℂ := α 1
  let d : ℝ := ‖qC - pC‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hα01_ne.symm)
  let uDir : ℂ := (qC - pC) / (d : ℂ)
  have huDir_norm : ‖uDir‖ = 1 := by
    dsimp [uDir]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
  have huDir_mul : star uDir * uDir = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have hns : Complex.normSq uDir = 1 := by
      rw [Complex.normSq_eq_norm_sq, huDir_norm, one_pow]
    simp [hns]
  have huDir_mul' : uDir * star uDir = 1 := by rw [mul_comm, huDir_mul]
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ star uDir * (z - pC)
      invFun := fun w ↦ pC + uDir * w
      left_inv := fun z ↦ by
        calc pC + uDir * (star uDir * (z - pC))
            = pC + (uDir * star uDir) * (z - pC) := by ring
          _ = pC + 1 * (z - pC) := by rw [huDir_mul']
          _ = z := by ring
      right_inv := fun w ↦ by
        calc star uDir * (pC + uDir * w - pC)
            = (star uDir * uDir) * w := by ring
          _ = 1 * w := by rw [huDir_mul]
          _ = w := one_mul w
      continuous_toFun := continuous_const.mul (continuous_id.sub continuous_const)
      continuous_invFun := continuous_const.add (continuous_const.mul continuous_id) }
  have hT_β : ∀ u : I, T (β u) = ((u.1 * d : ℝ) : ℂ) := fun u ↦ by
    have hdiff : β u - pC = (u.1 : ℂ) * (qC - pC) := by
      dsimp [β, pC, qC]; ring
    have hqp : qC - pC = (d : ℂ) * uDir := by
      dsimp [uDir]
      have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      field_simp [hdc]
    dsimp [T]
    rw [hdiff, hqp]
    calc star uDir * ((u.1 : ℂ) * ((d : ℂ) * uDir))
        = ((u.1 : ℂ) * (d : ℂ)) * (star uDir * uDir) := by ring
      _ = ((u.1 * d : ℝ) : ℂ) := by rw [huDir_mul, mul_one]; push_cast; rfl
  let t₀_val : ℝ := -s_neg / (s_pos - s_neg)
  have ht₀_I : t₀_val ∈ I := ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩
  let t₀ : I := ⟨t₀_val, ht₀_I⟩
  have ht₀_gt0 : 0 < t₀.1 := div_pos (by linarith) (by linarith)
  have ht₀_lt1 : t₀.1 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hα_t₀ : α t₀ = 0 := by
    have hp : param t₀ = ⟨0, ⟨by linarith, by linarith⟩⟩ := Subtype.ext <| by
      dsimp [param, t₀, t₀_val]
      field_simp [(sub_pos.mpr hs_lt).ne']
      ring
    dsimp [α]; rw [hp, hg0]
  have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  let w₀ : ℂ := T (h ⟨0, h0_cb⟩).1
  have hw₀_eq : w₀ = ((t₀.1 * d : ℝ) : ℂ) := by
    dsimp [w₀]
    have hh0 : (h ⟨0, h0_cb⟩).1 = β t₀ := by
      have h0' : (⟨α t₀, hα_t₀ ▸ h0_cb⟩ : closedBall (0 : ℂ) 1) = ⟨0, h0_cb⟩ :=
        Subtype.ext hα_t₀
      rw [← h0']
      exact hh_arc t₀ (hα_t₀ ▸ h0_cb)
    rw [hh0, hT_β t₀]
  have hw₀_re_pos : 0 < w₀.re := by rw [hw₀_eq]; simpa using mul_pos ht₀_gt0 hd_pos
  have hw₀_re_lt : w₀.re < d := by
    rw [hw₀_eq]; simpa using (mul_lt_iff_lt_one_left hd_pos).mpr ht₀_lt1
  have hh_mem_ball : ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) ∈ ball (0 : ℂ) 1 ↔ ((h z : closedBall (0 : ℂ) 1) : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro z
    constructor
    · intro hz
      refine mem_ball_zero_iff.mpr
        (lt_of_le_of_ne (mem_closedBall_zero_iff.mp (h z).2) fun heq ↦ ?_)
      have hsph : (h z : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
      have hfix : h ⟨(h z : ℂ), (h z).2⟩ = ⟨(h z : ℂ), (h z).2⟩ := hh_sphere _ hsph
      have heq_z : z = ⟨(h z : ℂ), (h z).2⟩ := h.injective hfix.symm
      have hz_sph : (z : ℂ) ∈ sphere (0 : ℂ) 1 := heq_z ▸ hsph
      exact (mem_sphere_zero_iff_norm.mp hz_sph).not_lt (mem_ball_zero_iff.mp hz)
    · intro hhz
      refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2) fun heq ↦ ?_)
      have hsph : (z : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
      have hfix := congrArg Subtype.val (hh_sphere z hsph)
      rw [hfix] at hhz
      exact (mem_sphere_zero_iff_norm.mp hsph).not_lt (mem_ball_zero_iff.mp hhz)
  let U_sub : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∈ U_ball}
  have hU_sub_in_ball : U_sub ⊆ {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} :=
    fun _ hz ↦ hz.1
  have hU_sub_open_cb : IsOpen U_sub := hU_ball_open.preimage continuous_subtype_val
  have hIm_open_ball : IsOpen (Subtype.val '' (h '' U_sub)) := by
    have h1 : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (Subtype.val '' (h '' U_sub))) := by
      let f_b : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z ↦ ⟨z.1, ball_subset_closedBall z.2⟩
      have hf_cont : Continuous f_b := Continuous.subtype_mk continuous_subtype_val _
      have hpre : (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (Subtype.val '' (h '' U_sub)) =
          (h.symm ∘ f_b) ⁻¹' U_sub := by
        ext z
        simp only [mem_preimage, mem_image, Function.comp_apply, Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨z', hz', hzw⟩, hzeq⟩
          have hz'eq : h.symm (f_b z) = ⟨z', hz'⟩ := by
            apply h.injective
            rw [h.apply_symm_apply]
            exact Subtype.ext ((congrArg Subtype.val hzw.2).trans hzeq).symm
          rw [hz'eq]
          exact hzw.1
        · intro hz
          refine ⟨(h (h.symm (f_b z)) : ℂ), (h (h.symm (f_b z))).2, ?_,
            congrArg Subtype.val (h.apply_symm_apply (f_b z))⟩
          exact ⟨(h.symm (f_b z) : ℂ), (h.symm (f_b z)).2, hz, rfl⟩
      rw [hpre]
      exact hU_sub_open_cb.preimage (h.symm.continuous.comp hf_cont)
    have hsub : Subtype.val '' (h '' U_sub) ⊆ ball (0 : ℂ) 1 := by
      rintro w ⟨z, ⟨z₀, hz₀, rfl⟩, rfl⟩
      exact (hh_mem_ball z₀).mp hz₀.1
    obtain ⟨V_op, hV_op, hV_pre⟩ := isOpen_induced_iff.mp h1
    have heq : Subtype.val '' (h '' U_sub) = V_op ∩ ball (0 : ℂ) 1 := by
      ext w
      constructor
      · intro hw
        have hwb := hsub hw
        have hw' : w ∈ V_op := by
          change (⟨w, hwb⟩ : ball (0 : ℂ) 1) ∈ (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' V_op
          rw [hV_pre]; exact hw
        exact ⟨hw', hwb⟩
      · rintro ⟨hwV, hwb⟩
        change (⟨w, hwb⟩ : ball (0 : ℂ) 1) ∈
          (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (Subtype.val '' (h '' U_sub))
        rw [← hV_pre]; exact hwV
    rw [heq]
    exact hV_op.inter isOpen_ball
  let W_C_open : Set ℂ := T '' (Subtype.val '' (h '' U_sub))
  have hW_C_open' : IsOpen W_C_open := T.isOpenMap _ hIm_open_ball
  have hw₀_mem_WC : w₀ ∈ W_C_open :=
    ⟨(h ⟨0, h0_cb⟩).1, ⟨h ⟨0, h0_cb⟩, ⟨⟨0, h0_cb⟩, h0_U_ball, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp hW_C_open' w₀ hw₀_mem_WC
  let ε : ℝ := min ε₀ (min w₀.re (d - w₀.re))
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hw₀_re_pos (sub_pos.mpr hw₀_re_lt))
  have hε_ball : ball w₀ ε ⊆ W_C_open := (Metric.ball_subset_ball (min_le_left _ _)).trans hε₀_ball
  have hball_pre : ∀ w ∈ ball w₀ ε,
      ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ U_ball ∧ (h z : ℂ) = T.symm w := fun w hw ↦ by
    obtain ⟨w', ⟨z', ⟨z, hz, rfl⟩, rfl⟩, hTw⟩ := hε_ball hw
    refine ⟨z, hz, ?_⟩
    rw [← hTw, T.symm_apply_apply]
  have hw_im0_beta : ∀ w ∈ ball w₀ ε, w.im = 0 →
      ∃ u : Ioo (0 : I) 1, T.symm w = β u.1 := fun w hw him ↦ by
    have hdist : |w.re - w₀.re| < ε := by
      have hd : ‖w - w₀‖ < ε := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      exact lt_of_le_of_lt hre hd
    have hwre_gt0 : 0 < w.re := by
      have hle : ε ≤ w₀.re := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hdist).1]
    have hwre_lt_d : w.re < d := by
      have hle : ε ≤ d - w₀.re := (min_le_right _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hdist).2]
    let u_val : ℝ := w.re / d
    have hu_gt0 : 0 < u_val := div_pos hwre_gt0 hd_pos
    have hu_lt1 : u_val < 1 := (div_lt_one hd_pos).mpr hwre_lt_d
    let u : I := ⟨u_val, ⟨hu_gt0.le, hu_lt1.le⟩⟩
    refine ⟨⟨u, ⟨hu_gt0, hu_lt1⟩⟩, ?_⟩
    have hw_eq : w = ((u.1 * d : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [u, u_val, div_mul_cancel₀ _ hd_pos.ne']
      · simpa using him
    rw [hw_eq, ← hT_β u, T.symm_apply_apply]
  -- Map `ball w₀ ε → S`
  have hT_symm_cb : ∀ w ∈ ball w₀ ε, T.symm w ∈ closedBall (0 : ℂ) 1 := fun w hw ↦ by
    obtain ⟨z, _, hz⟩ := hball_pre w hw
    rw [← hz]
    exact (h z).2
  let mapC : ball w₀ ε → ℂ := fun w ↦
    (ρ : ℂ) * (h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ : ℂ)
  have hmapC_cont : Continuous mapC := by
    refine continuous_const.mul (continuous_subtype_val.comp (h.symm.continuous.comp ?_))
    exact Continuous.subtype_mk (T.symm.continuous.comp continuous_subtype_val) _
  have hmapC_inj : Function.Injective mapC := fun w₁ w₂ heq ↦ by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have h1 := mul_left_cancel₀ hρc heq
    have h2 := h.symm.injective (Subtype.ext h1)
    exact Subtype.ext (T.symm.injective (congrArg Subtype.val h2))
  have hmapC_sub : ∀ w : ball w₀ ε, mapC w ∈ ball (0 : ℂ) 3 := fun w ↦ by
    obtain ⟨z, hz, hz_eq⟩ := hball_pre w.1 w.2
    have hsymm : (h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ : ℂ) = z := by
      have : h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ = z := by
        apply h.injective; rw [h.apply_symm_apply]; exact Subtype.ext hz_eq.symm
      exact congrArg Subtype.val this
    rw [mem_ball_zero_iff]
    dsimp [mapC]
    rw [hsymm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hz1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp hz.1
    nlinarith
  have hmapC_r₁ : ∀ w : ball w₀ ε, mapC w ∈ ball (0 : ℂ) r₁ := fun w ↦ by
    obtain ⟨z, hz, hz_eq⟩ := hball_pre w.1 w.2
    have hsymm : (h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ : ℂ) = z := by
      have : h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ = z := by
        apply h.injective; rw [h.apply_symm_apply]; exact Subtype.ext hz_eq.symm
      exact congrArg Subtype.val this
    rw [mem_ball_zero_iff]
    dsimp [mapC]
    rw [hsymm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hz1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp hz.1
    calc ρ * ‖(z : ℂ)‖ < ρ * 1 := mul_lt_mul_of_pos_left hz1 hρ_pos
      _ = ρ := mul_one ρ
      _ < r₁ := hρ_lt_r₁
  let E_map : ball w₀ ε → S := fun w ↦ (φ₀.symm ⟨mapC w, hmapC_sub w⟩).1
  have hE_cont : Continuous E_map :=
    continuous_subtype_val.comp (φ₀.symm.continuous.comp (Continuous.subtype_mk hmapC_cont _))
  have hE_inj : Function.Injective E_map := fun w₁ w₂ heq ↦ by
    have h1 := φ₀.symm.injective (Subtype.ext heq)
    exact hmapC_inj (congrArg Subtype.val h1)
  have hE_openEmb : IsOpenEmbedding E_map := by
    let B : TopologicalSpace.Opens ℂ := ⟨ball w₀ ε, isOpen_ball⟩
    let fC : B → ℂ := fun w ↦ mapC ⟨w.1, w.2⟩
    have hfC_cont : Continuous fC :=
      hmapC_cont.comp (Continuous.subtype_mk continuous_subtype_val fun (w : B) ↦ w.2)
    have hfC_open : IsOpenEmbedding fC :=
      hfC_cont.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ)
        (fun w₁ w₂ heq ↦ Subtype.ext (congrArg Subtype.val (hmapC_inj heq))) rfl
    have hmapC_open : IsOpenEmbedding mapC := hfC_open
    have h_to_ball :
        IsOpenEmbedding (fun w : ball w₀ ε ↦ (⟨mapC w, hmapC_sub w⟩ : ball (0 : ℂ) 3)) :=
      (Topology.IsOpenEmbedding.of_comp_iff _ isOpen_ball.isOpenEmbedding_subtypeVal).mp hmapC_open
    have h_to_V₀ : IsOpenEmbedding (fun w : ball w₀ ε ↦ φ₀.symm ⟨mapC w, hmapC_sub w⟩) :=
      φ₀.symm.isOpenEmbedding.comp h_to_ball
    exact hV₀_open.isOpenEmbedding_subtypeVal.comp h_to_V₀
  -- Check `E_map w₀ = x`
  let w₀_ball : ball w₀ ε := ⟨w₀, mem_ball_self hε_pos⟩
  have hE_w₀ : E_map w₀_ball = x := by
    have hh0 : (⟨T.symm w₀, hT_symm_cb w₀ w₀_ball.2⟩ : closedBall (0 : ℂ) 1) =
        h ⟨0, h0_cb⟩ := Subtype.ext (by dsimp [w₀]; rw [T.symm_apply_apply])
    have hmap_w₀ : mapC w₀_ball = 0 := by
      dsimp [mapC]
      rw [hh0, h.symm_apply_apply]
      simp
    dsimp [E_map]
    have hsub0 : (⟨mapC w₀_ball, hmapC_sub w₀_ball⟩ : ball (0 : ℂ) 3) = φ₀ ⟨x, hxV₀⟩ :=
      Subtype.ext (hmap_w₀.trans (congrArg Subtype.val hφ₀_zero.symm))
    rw [hsub0, φ₀.symm_apply_apply]
  -- `E_map w ∈ frontier P.carrier ↔ w.1.im = 0`
  have hE_fr_iff : ∀ w : ball w₀ ε, E_map w ∈ frontier P.carrier ↔ w.1.im = 0 := fun w ↦ by
    constructor
    · intro hfr
      have hw_not_Fb : E_map w ∉ F_b := by
        obtain ⟨z_b, hz_b, hz_eq⟩ := hr₁_ball (hmapC_r₁ w)
        have hpt : (φ₀.symm ⟨mapC w, hmapC_sub w⟩ : V₀) = φ₀.symm z_b :=
          congrArg φ₀.symm (Subtype.ext hz_eq.symm)
        dsimp [E_map]
        rw [hpt]
        exact hz_b.2
      rw [← val_manifoldBoundary2_eq_frontier hS P] at hfr
      obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := hfr
      have hb_in_Ub :
          (⟨b₀, hb₀_mem⟩ : TopologicalSpace.manifoldBoundary2 ↥P.carrier) ∈ U_b_sub := by
        by_contra hnot
        apply hw_not_Fb
        exact ⟨⟨b₀, hb₀_mem⟩, hnot, hb₀_eq⟩
      obtain ⟨s, hs, hse⟩ := hb_in_Ub
      let t_val : ℝ := s - r₀
      have ht_Ioo : t_val ∈ Ioo (-δ') δ' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht_Icc : t_val ∈ Icc (-δ') δ' := Ioo_subset_Icc_self ht_Ioo
      have hγ_eq : γ t_val = E_map w := by
        dsimp [γ, t_val]
        rw [add_sub_cancel, hse]
        exact hb₀_eq
      have hmap_eq : mapC w = (φ₀ ⟨γ t_val, hδ'_sub t_val ht_Icc⟩).1 := by
        have hV : (⟨γ t_val, hδ'_sub t_val ht_Icc⟩ : V₀) = φ₀.symm ⟨mapC w, hmapC_sub w⟩ :=
          Subtype.ext hγ_eq
        have hV' := congrArg φ₀ hV
        rw [φ₀.apply_symm_apply] at hV'
        exact (congrArg Subtype.val hV').symm
      obtain ⟨z, hz_U, hz_eq⟩ := hball_pre w.1 w.2
      have hsymm_z : (h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ : ℂ) = z := by
        have : h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ = z := by
          apply h.injective; rw [h.apply_symm_apply]; exact Subtype.ext hz_eq.symm
        exact congrArg Subtype.val this
      have hz_gt : (z : ℂ) = g ⟨t_val, ht_Icc⟩ := by
        have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
        dsimp [g]
        rw [← hmap_eq]
        dsimp [mapC]
        rw [hsymm_z, mul_div_cancel_left₀ _ hρc]
      have ht_in_Ioo : s_neg < t_val ∧ t_val < s_pos := by
        by_contra hnot
        apply hz_U.2
        refine ⟨⟨t_val, ht_Icc⟩, ?_, hz_gt.symm⟩
        by_cases h1 : t_val ≤ s_neg
        · exact Or.inl h1
        · exact Or.inr (le_of_not_gt fun hgt ↦ hnot ⟨lt_of_not_ge h1, hgt⟩)
      let u_val : ℝ := (t_val - s_neg) / (s_pos - s_neg)
      have hu_gt0 : 0 < u_val := div_pos (sub_pos.mpr ht_in_Ioo.1) (sub_pos.mpr hs_lt)
      have hu_lt1 : u_val < 1 := (div_lt_one (sub_pos.mpr hs_lt)).mpr (by linarith [ht_in_Ioo.2])
      let u : I := ⟨u_val, ⟨hu_gt0.le, hu_lt1.le⟩⟩
      have hp_eq : param u = ⟨t_val, ht_Icc⟩ := Subtype.ext <| by
        dsimp [param, u, u_val]
        field_simp [(sub_pos.mpr hs_lt).ne']
        ring
      have hz_alpha : (z : ℂ) = α u := by dsimp [α]; rw [hp_eq, hz_gt]
      have hh_beta : (h z : ℂ) = β u := by
        have hz_eq' : z =
            ⟨α u, ball_subset_closedBall (hα_int (mem_image_of_mem α ⟨hu_gt0, hu_lt1⟩))⟩ :=
          Subtype.ext hz_alpha
        rw [hz_eq']
        exact hh_arc u (ball_subset_closedBall (hα_int (mem_image_of_mem α ⟨hu_gt0, hu_lt1⟩)))
      have hw_eq : w.1 = ((u.1 * d : ℝ) : ℂ) := by
        have hTw : w.1 = T (h z).1 := by rw [hz_eq, T.apply_symm_apply]
        rw [hTw, hh_beta, hT_β u]
      rw [hw_eq]
      simp
    · intro him
      obtain ⟨u, hu_eq⟩ := hw_im0_beta w.1 w.2 him
      have hsymm : h.symm ⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ =
          ⟨α u.1, ball_subset_closedBall (hα_int (mem_image_of_mem α u.2))⟩ := by
        apply h.injective
        rw [h.apply_symm_apply]
        have hsub : (⟨T.symm w.1, hT_symm_cb w.1 w.2⟩ : closedBall (0 : ℂ) 1) =
            ⟨β u.1, ball_subset_closedBall (hβ_int (mem_image_of_mem β u.2))⟩ := Subtype.ext hu_eq
        rw [hsub]
        apply Subtype.ext
        exact (hh_arc u.1 (ball_subset_closedBall (hα_int (mem_image_of_mem α u.2)))).symm
      have hmap_eq : mapC w = (φ₀ ⟨γ (param u.1).1, hδ'_sub _ (param u.1).2⟩).1 := by
        dsimp [mapC]
        rw [hsymm]
        dsimp [α, g]
        have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
        exact mul_div_cancel₀ _ hρc
      have hE_eq : E_map w = γ (param u.1).1 := by
        dsimp [E_map]
        have hsub : (⟨mapC w, hmapC_sub w⟩ : ball (0 : ℂ) 3) =
            φ₀ ⟨γ (param u.1).1, hδ'_sub _ (param u.1).2⟩ := Subtype.ext hmap_eq
        rw [hsub, φ₀.symm_apply_apply]
      rw [hE_eq]
      exact hγ_fr _
  -- Connected open half-balls `H_pos`, `H_neg` inside `ball w₀ ε`
  let H_pos : Set (ball w₀ ε) := {w | 0 < w.1.im}
  let H_neg : Set (ball w₀ ε) := {w | w.1.im < 0}
  have hHpos_ne : H_pos.Nonempty := ⟨⟨w₀ + (ε / 2 : ℝ) * Complex.I, by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε_pos).le]
    exact half_lt_self hε_pos⟩, by
      have hw0im : w₀.im = 0 := by rw [hw₀_eq]; simp
      simp [H_pos, hw0im, half_pos hε_pos]⟩
  have hHneg_ne : H_neg.Nonempty := ⟨⟨w₀ - (ε / 2 : ℝ) * Complex.I, by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε_pos).le]
    exact half_lt_self hε_pos⟩, by
      have hw0im : w₀.im = 0 := by rw [hw₀_eq]; simp
      simp [H_neg, hw0im, half_pos hε_pos]⟩
  have hconv_pos : Convex ℝ (ball w₀ ε ∩ {w : ℂ | 0 < w.im}) := by
    refine (convex_ball w₀ ε).inter ?_
    intro a ha b hb u v hu hv huv
    change 0 < (u • a + v • b).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases lt_or_eq_of_le hu with hu' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' ha) (mul_nonneg hv (le_of_lt hb))
    · rw [zero_add] at huv
      rw [huv, one_mul, zero_mul, zero_add]
      exact hb
  have hconv_neg : Convex ℝ (ball w₀ ε ∩ {w : ℂ | w.im < 0}) := by
    refine (convex_ball w₀ ε).inter ?_
    intro a ha b hb u v hu hv huv
    change (u • a + v • b).im < 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases lt_or_eq_of_le hu with hu' | rfl
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu' ha)
        (mul_nonpos_of_nonneg_of_nonpos hv (le_of_lt hb))
    · rw [zero_add] at huv
      rw [huv, one_mul, zero_mul, zero_add]
      exact hb
  have hHpos_conn : IsConnected (E_map '' H_pos) := by
    have hpre : IsPreconnected (ball w₀ ε ∩ {w : ℂ | 0 < w.im}) := hconv_pos.isPreconnected
    have him : Subtype.val '' H_pos = ball w₀ ε ∩ {w : ℂ | 0 < w.im} := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩
    have hconn : IsConnected H_pos :=
      ⟨hHpos_ne, (Topology.IsEmbedding.subtypeVal.isPreconnected_image).mp (him ▸ hpre)⟩
    exact hconn.image E_map hE_cont.continuousOn
  have hHneg_conn : IsConnected (E_map '' H_neg) := by
    have hpre : IsPreconnected (ball w₀ ε ∩ {w : ℂ | w.im < 0}) := hconv_neg.isPreconnected
    have him : Subtype.val '' H_neg = ball w₀ ε ∩ {w : ℂ | w.im < 0} := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩
    have hconn : IsConnected H_neg :=
      ⟨hHneg_ne, (Topology.IsEmbedding.subtypeVal.isPreconnected_image).mp (him ▸ hpre)⟩
    exact hconn.image E_map hE_cont.continuousOn
  have h_dich : ∀ A : Set (ball w₀ ε), IsConnected (E_map '' A) →
      (∀ w ∈ A, w.1.im ≠ 0) →
      E_map '' A ⊆ interior P.carrier ∨ E_map '' A ⊆ (P.carrier)ᶜ := fun A hA hne ↦ by
    have hsub : E_map '' A ⊆ interior P.carrier ∪ (P.carrier)ᶜ := by
      rintro y ⟨w, hw, rfl⟩
      by_cases hyP : E_map w ∈ P.carrier
      · by_cases hyint : E_map w ∈ interior P.carrier
        · exact Or.inl hyint
        · exfalso
          have hfr : E_map w ∈ frontier P.carrier := by
            rw [P.isClosed_carrier.frontier_eq]
            exact ⟨hyP, hyint⟩
          exact hne w hw ((hE_fr_iff w).mp hfr)
      · exact Or.inr hyP
    have hdisj : Disjoint (interior P.carrier) (P.carrier)ᶜ :=
      disjoint_compl_right.mono_left interior_subset
    rcases hA.isPreconnected.subset_or_subset isOpen_interior P.isClosed_carrier.isOpen_compl
        hdisj hsub with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hpos_dich := h_dich H_pos hHpos_conn fun w hw ↦ ne_of_gt hw
  have hneg_dich := h_dich H_neg hHneg_conn fun w hw ↦ ne_of_lt hw
  -- `H_pos` and `H_neg` lie on opposite sides of `frontier P.carrier`
  have h_opp : (E_map '' H_pos ⊆ (P.carrier)ᶜ ∧ E_map '' H_neg ⊆ interior P.carrier) ∨
      (E_map '' H_neg ⊆ (P.carrier)ᶜ ∧ E_map '' H_pos ⊆ interior P.carrier) := by
    rcases hpos_dich with hpos_in | hpos_out
    · rcases hneg_dich with hneg_in | hneg_out
      · exfalso
        have hrange_sub : Set.range E_map ⊆ P.carrier := by
          rintro y ⟨w, rfl⟩
          rcases lt_trichotomy w.1.im 0 with hlt | heq | hgt
          · exact interior_subset (hneg_in (mem_image_of_mem E_map hlt))
          · exact (P.isClosed_carrier.frontier_eq ▸ (hE_fr_iff w).mpr heq).1
          · exact interior_subset (hpos_in (mem_image_of_mem E_map hgt))
        exact hx.2 (mem_interior.mpr ⟨Set.range E_map, hrange_sub, hE_openEmb.isOpen_range,
          ⟨w₀_ball, hE_w₀⟩⟩)
      · exact Or.inr ⟨hneg_out, hpos_in⟩
    · rcases hneg_dich with hneg_in | hneg_out
      · exact Or.inl ⟨hpos_out, hneg_in⟩
      · exfalso
        have hcl : x ∈ closure (interior P.carrier) := by
          rw [closure_interior_carrier hS P]
          exact hxP
        rw [mem_closure_iff_nhds] at hcl
        obtain ⟨y, ⟨w, rfl⟩, hyint⟩ :=
          hcl (Set.range E_map) (hE_openEmb.isOpen_range.mem_nhds ⟨w₀_ball, hE_w₀⟩)
        rcases lt_trichotomy w.1.im 0 with hlt | heq | hgt
        · exact hneg_out (mem_image_of_mem E_map hlt) (interior_subset hyint)
        · exact ((hE_fr_iff w).mpr heq).2 hyint
        · exact hpos_out (mem_image_of_mem E_map hgt) (interior_subset hyint)
  -- Sign `sgn ∈ {1, -1}` selecting the exterior half-disk `{0 ≤ sgn * w.im}`
  let sgn : ℝ := if E_map '' H_pos ⊆ (P.carrier)ᶜ then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have h_mem_compl_iff : ∀ w : ball w₀ ε,
      E_map w ∈ (interior P.carrier)ᶜ ↔ 0 ≤ sgn * w.1.im := fun w ↦ by
    rcases h_opp with ⟨hpos_out, hneg_in⟩ | ⟨hneg_out, hpos_in⟩
    · have hsgn1 : sgn = 1 := by simp only [sgn, hpos_out, ↓reduceIte]
      rw [hsgn1, one_mul]
      constructor
      · intro hnot
        by_contra hlt
        push Not at hlt
        exact hnot (hneg_in (mem_image_of_mem E_map hlt))
      · intro hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact ((hE_fr_iff w).mpr heq.symm).2
        · exact fun hint ↦ hpos_out (mem_image_of_mem E_map hgt) (interior_subset hint)
    · have hnot : ¬ E_map '' H_pos ⊆ (P.carrier)ᶜ := fun hpos ↦ by
        obtain ⟨w₁, hw₁⟩ := hHpos_ne
        exact hpos (mem_image_of_mem E_map hw₁)
          (interior_subset (hpos_in (mem_image_of_mem E_map hw₁)))
      have hsgn1 : sgn = -1 := by simp only [sgn, hnot, ↓reduceIte]
      rw [hsgn1, neg_one_mul, Left.nonneg_neg_iff]
      constructor
      · intro hnot'
        by_contra hgt
        push Not at hgt
        exact hnot' (hpos_in (mem_image_of_mem E_map hgt))
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ((hE_fr_iff w).mpr heq).2
        · exact fun hint ↦ hneg_out (mem_image_of_mem E_map hlt) (interior_subset hint)
  -- Build the half-plane chart on `(interior P.carrier)ᶜ`
  let halfToC : ℝ × Set.Ici (0 : ℝ) → ℂ := fun q ↦ (q.1 : ℂ) + ((sgn * q.2.1 : ℝ) : ℂ) * Complex.I
  let cToHalf : ℂ → ℝ × Set.Ici (0 : ℝ) := fun w ↦ (w.re, ⟨max (sgn * w.im) 0, le_max_right _ _⟩)
  have h_source_open : IsOpen ((Subtype.val : ↥(interior P.carrier)ᶜ → S) ⁻¹' Set.range E_map) :=
    hE_openEmb.isOpen_range.preimage continuous_subtype_val
  let targetSet : Set (ℝ × Set.Ici (0 : ℝ)) := {q | halfToC q ∈ ball w₀ ε}
  have htarget_open : IsOpen targetSet := by
    refine isOpen_ball.preimage ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).mul continuous_const)
  let toF : ↥(interior P.carrier)ᶜ → ℝ × Set.Ici (0 : ℝ) := fun u ↦
    if hu : u.1 ∈ Set.range E_map then
      let w := Classical.choose hu
      (w.1.re, ⟨sgn * w.1.im, (h_mem_compl_iff w).mp
        (by rw [Classical.choose_spec hu]; exact u.2)⟩)
    else (0, ⟨0, le_rfl⟩)
  let invF : ℝ × Set.Ici (0 : ℝ) → ↥(interior P.carrier)ᶜ := fun q ↦
    if hq : halfToC q ∈ ball w₀ ε then
      ⟨E_map ⟨halfToC q, hq⟩, (h_mem_compl_iff ⟨halfToC q, hq⟩).mpr (by
        have him : (halfToC q).im = sgn * q.2.1 := by simp [halfToC]
        rw [him, ← mul_assoc, hsgn_sq, one_mul]
        exact q.2.2)⟩
    else ⟨x, hx.2⟩
  have hto_eq : ∀ (u : ↥(interior P.carrier)ᶜ) (w : ball w₀ ε) (hw : u.1 = E_map w),
      toF u = (w.1.re, ⟨sgn * w.1.im, (h_mem_compl_iff w).mp (hw ▸ u.2)⟩) := by
    intro u w hw
    have hu : u.1 ∈ Set.range E_map := ⟨w, hw.symm⟩
    have hch : Classical.choose hu = w := hE_inj ((Classical.choose_spec hu).trans hw)
    dsimp only [toF]
    simp only [hu, ↓reduceDIte]
    apply Prod.ext
    · exact congrArg (fun z : ball w₀ ε ↦ z.1.re) hch
    · exact Subtype.ext (congrArg (fun z : ball w₀ ε ↦ sgn * z.1.im) hch)
  have hinv_eq : ∀ (q : ℝ × Set.Ici (0 : ℝ)) (hq : halfToC q ∈ ball w₀ ε),
      (invF q).1 = E_map ⟨halfToC q, hq⟩ := fun q hq ↦ by
    dsimp only [invF]
    simp only [hq, ↓reduceDIte]
  have halfToC_re_im : ∀ q : ℝ × Set.Ici (0 : ℝ),
      (halfToC q).re = q.1 ∧ sgn * (halfToC q).im = q.2.1 := fun q ↦ by
    refine ⟨?_, ?_⟩
    · simp [halfToC]
    · have him : (halfToC q).im = sgn * q.2.1 := by simp [halfToC]
      rw [him, ← mul_assoc, hsgn_sq, one_mul]
  let halfChart : OpenPartialHomeomorph ↥(interior P.carrier)ᶜ (ℝ × Set.Ici (0 : ℝ)) :=
    { toFun := toF
      invFun := invF
      source := (Subtype.val : ↥(interior P.carrier)ᶜ → S) ⁻¹' Set.range E_map
      target := targetSet
      map_source' := fun u hu ↦ by
        obtain ⟨w, hw⟩ := hu
        rw [hto_eq u w hw.symm]
        have heq : halfToC (w.1.re, ⟨sgn * w.1.im, (h_mem_compl_iff w).mp (hw.symm ▸ u.2)⟩) =
            w.1 := by
          apply Complex.ext <;> simp [halfToC, ← mul_assoc, hsgn_sq]
        change halfToC _ ∈ ball w₀ ε
        rw [heq]; exact w.2
      map_target' := fun q hq ↦ by
        change (invF q).1 ∈ Set.range E_map
        rw [hinv_eq q hq]
        exact mem_range_self _
      left_inv' := fun u hu ↦ by
        obtain ⟨w, hw⟩ := hu
        rw [hto_eq u w hw.symm]
        have heq : halfToC (w.1.re, ⟨sgn * w.1.im, (h_mem_compl_iff w).mp (hw.symm ▸ u.2)⟩) =
            w.1 := by
          apply Complex.ext <;> simp [halfToC, ← mul_assoc, hsgn_sq]
        have hmem : halfToC (w.1.re, ⟨sgn * w.1.im, (h_mem_compl_iff w).mp (hw.symm ▸ u.2)⟩) ∈
            ball w₀ ε := by
          rw [heq]; exact w.2
        apply Subtype.ext
        rw [hinv_eq _ hmem]
        have hw_eq : (⟨halfToC (w.1.re, ⟨sgn * w.1.im,
            (h_mem_compl_iff w).mp (hw.symm ▸ u.2)⟩), hmem⟩ : ball w₀ ε) = w := Subtype.ext heq
        rw [hw_eq, hw]
      right_inv' := fun q hq ↦ by
        rw [hto_eq (invF q) ⟨halfToC q, hq⟩ (hinv_eq q hq)]
        exact Prod.ext (halfToC_re_im q).1 (Subtype.ext (halfToC_re_im q).2)
      open_source := h_source_open
      open_target := htarget_open
      continuousOn_toFun := by
        have : Nonempty (ball w₀ ε) := ⟨w₀_ball⟩
        let invE := Topology.IsOpenEmbedding.toOpenPartialHomeomorph E_map hE_openEmb
        have hcToHalf : Continuous cToHalf :=
          Continuous.prodMk Complex.continuous_re
            (Continuous.subtype_mk
              ((continuous_const.mul Complex.continuous_im).max continuous_const)
              fun _ ↦ le_max_right _ _)
        have hcomp : ContinuousOn
            (fun u : ↥(interior P.carrier)ᶜ ↦ cToHalf (invE.symm u.1).1)
            ((Subtype.val : ↥(interior P.carrier)ᶜ → S) ⁻¹' Set.range E_map) := by
          refine hcToHalf.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
          refine continuous_subtype_val.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
          refine invE.continuousOn_invFun.comp continuous_subtype_val.continuousOn fun u hu ↦ ?_
          simpa [invE] using hu
        refine hcomp.congr fun u hu ↦ ?_
        obtain ⟨w, hw⟩ := hu
        rw [hto_eq u w hw.symm]
        have hinv : invE.symm u.1 = w := by
          apply hE_inj
          have hu' : u.1 ∈ Set.range E_map := ⟨w, hw⟩
          have htgt : u.1 ∈ invE.target := by simpa [invE] using hu'
          calc E_map (invE.symm u.1) = invE (invE.symm u.1) := rfl
            _ = u.1 := invE.right_inv htgt
            _ = E_map w := hw.symm
        dsimp only
        rw [hinv]
        dsimp [cToHalf]
        have hnn : 0 ≤ sgn * w.1.im := (h_mem_compl_iff w).mp (hw.symm ▸ u.2)
        exact Prod.ext rfl (Subtype.ext (max_eq_left hnn).symm)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcont : Continuous (fun q : ↥targetSet ↦ E_map ⟨halfToC q.1, q.2⟩) := by
          refine hE_cont.comp (Continuous.subtype_mk ?_ _)
          exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).add
            ((Complex.continuous_ofReal.comp (continuous_const.mul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).mul
              continuous_const)
        refine (Continuous.subtype_mk hcont fun q ↦
          (h_mem_compl_iff ⟨halfToC q.1, q.2⟩).mpr (by
            rw [(halfToC_re_im q.1).2]; exact q.1.2.2)).congr fun q ↦ ?_
        apply Subtype.ext
        exact (hinv_eq q.1 q.2).symm }
  refine ⟨halfChart, ?_⟩
  exact ⟨w₀_ball, hE_w₀⟩

/-- If `P` is a compact bordered subsurface of a topological surface `S` without boundary, then
`S \ interior P.carrier` is a topological `2`-manifold with boundary. -/
theorem isSurfaceWithBoundary_compl_interior (hS : IsTopologicalSurface S)
    (P : CompactBorderedSubsurface S) :
    TopologicalSpace.IsSurfaceWithBoundary ↥(interior P.carrier)ᶜ := by
  classical
  have : T2Space S := hS.1
  have : SecondCountableTopology S := hS.2
  refine ⟨inferInstance, inferInstance, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hxP : x ∈ P.carrier
  · have hfr : x ∈ frontier P.carrier := by
      rw [P.isClosed_carrier.frontier_eq]
      exact ⟨hxP, hx⟩
    exact exists_halfPlaneChart_at_frontier hS P hfr
  · obtain ⟨φS, hxφ⟩ := hS.exists_openPartialHomeomorph x
    let U : Set S := φS.source ∩ (P.carrier)ᶜ
    have hU_open : IsOpen U := φS.open_source.inter P.isClosed_carrier.isOpen_compl
    let planeToHalf : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × Set.Ici (0 : ℝ)) :=
      { toFun := fun p ↦ (p.1, ⟨Real.exp p.2, (Real.exp_pos p.2).le⟩)
        invFun := fun q ↦ (q.1, Real.log q.2.1)
        source := univ
        target := {q : ℝ × Set.Ici (0 : ℝ) | 0 < q.2.1}
        map_source' := fun p _ ↦ Real.exp_pos p.2
        map_target' := fun _ _ ↦ mem_univ _
        left_inv' := fun p _ ↦ Prod.ext rfl (Real.log_exp p.2)
        right_inv' := fun q hq ↦ Prod.ext rfl (Subtype.ext (Real.exp_log hq))
        open_source := isOpen_univ
        open_target := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
        continuousOn_toFun := (continuous_fst.prodMk
          ((Real.continuous_exp.comp continuous_snd).subtype_mk _)).continuousOn
        continuousOn_invFun := by
          refine ContinuousOn.prodMk continuous_fst.continuousOn ?_
          refine Real.continuousOn_log.comp
            (continuous_subtype_val.comp continuous_snd).continuousOn fun q hq ↦ ne_of_gt hq }
    let ψ : OpenPartialHomeomorph ↥(interior P.carrier)ᶜ (ℝ × ℝ) :=
      { toFun := fun u ↦ φS u.1
        invFun := fun p ↦
          if hp : p ∈ φS.target ∩ φS.symm ⁻¹' (P.carrier)ᶜ then
            ⟨φS.symm p, fun hint ↦ hp.2 (interior_subset hint)⟩
          else ⟨x, hx⟩
        source := Subtype.val ⁻¹' U
        target := φS.target ∩ φS.symm ⁻¹' (P.carrier)ᶜ
        map_source' := fun u hu ↦ ⟨φS.map_source hu.1, by
          change φS.symm (φS u.1) ∉ P.carrier
          rw [φS.left_inv hu.1]; exact hu.2⟩
        map_target' := fun p hp ↦ by
          simp only [hp, ↓reduceDIte]
          exact ⟨φS.map_target hp.1, hp.2⟩
        left_inv' := fun u hu ↦ by
          have hp : φS u.1 ∈ φS.target ∩ φS.symm ⁻¹' (P.carrier)ᶜ :=
            ⟨φS.map_source hu.1, by
              change φS.symm (φS u.1) ∉ P.carrier
              rw [φS.left_inv hu.1]; exact hu.2⟩
          simp only [hp, ↓reduceDIte]
          exact Subtype.ext (φS.left_inv hu.1)
        right_inv' := fun p hp ↦ by
          simp only [hp, ↓reduceDIte]
          exact φS.right_inv hp.1
        open_source := hU_open.preimage continuous_subtype_val
        open_target :=
          φS.continuousOn_invFun.isOpen_inter_preimage φS.open_target
            P.isClosed_carrier.isOpen_compl
        continuousOn_toFun :=
          φS.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hu ↦ hu.1
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hbase : Continuous
              (fun p : ↥(φS.target ∩ φS.symm ⁻¹' (P.carrier)ᶜ) ↦
                (⟨φS.symm p.1, fun hint ↦ p.2.2 (interior_subset hint)⟩ :
                  ↥(interior P.carrier)ᶜ)) :=
            Continuous.subtype_mk
              (continuousOn_iff_continuous_domRestrict.mp
                (φS.continuousOn_invFun.mono inter_subset_left)) _
          exact hbase.congr fun p ↦ by
            dsimp [Set.domRestrict]
            split_ifs with hp
            · rfl
            · exact absurd p.2 hp }
    refine ⟨ψ.trans planeToHalf, ?_⟩
    exact ⟨⟨hxφ, hxP⟩, mem_univ _⟩

/-- Every compact bordered subsurface `P` of a topological surface `S` without boundary admits a
two-sided open boundary bicollar `b : manifoldBoundary2 ↥P.carrier × (-1, 1) → S` sending `(x, 0)`
to `x`, positive normal coordinates into `interior P.carrier`, and negative normal coordinates into
`P.carrierᶜ`. -/
theorem exists_boundaryBicollar (hS : IsTopologicalSurface S) (P : CompactBorderedSubsurface S) :
    ∃ b : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1 → S,
      IsOpenEmbedding b ∧
      (∀ x, b (x, ⟨0, by norm_num, by norm_num⟩) = x.1.1) ∧
      (∀ x (t : Set.Ioo (-1 : ℝ) 1), 0 < (t : ℝ) → b (x, t) ∈ interior P.carrier) ∧
      (∀ x (t : Set.Ioo (-1 : ℝ) 1), (t : ℝ) < 0 → b (x, t) ∈ (P.carrier)ᶜ) := by
  classical
  have : T2Space S := hS.1
  obtain ⟨c_in, hc_in_emb, hc_in_0, hc_in_int⟩ := exists_boundaryCollar_interior hS P
  let Q : Set S := (interior P.carrier)ᶜ
  have hQ_swb := isSurfaceWithBoundary_compl_interior hS P
  have hint_Q : interior Q = (P.carrier)ᶜ := by
    dsimp [Q]
    rw [interior_compl, closure_interior_carrier hS P]
  have hQ_bdy_iff : ∀ y : ↥Q,
      y ∉ TopologicalSpace.manifoldBoundary2 ↥Q ↔ y.1 ∈ (P.carrier)ᶜ := fun y ↦ by
    rw [notMem_manifoldBoundary2_iff_mem_interior hS hQ_swb y.2, hint_Q]
  have hQ_fr_eq : ∀ y : TopologicalSpace.manifoldBoundary2 ↥Q, y.1.1 ∈ P.carrier := fun y ↦ by
    by_contra hnot
    exact ((hQ_bdy_iff y.1).mpr hnot) y.2
  have hb_sub : ∀ x : TopologicalSpace.manifoldBoundary2 ↥P.carrier,
      x.1.1 ∈ Q := fun x hint ↦
    (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary x.1.2).2 hint x.2
  have hb_in_Q : ∀ x : TopologicalSpace.manifoldBoundary2 ↥P.carrier,
      (⟨x.1.1, hb_sub x⟩ : ↥Q) ∈ TopologicalSpace.manifoldBoundary2 ↥Q := fun x ↦ by
    by_contra hnot
    have hout : x.1.1 ∈ (P.carrier)ᶜ := (hQ_bdy_iff ⟨x.1.1, hb_sub x⟩).mp hnot
    exact hout x.1.2
  have hQ_in_b : ∀ y : TopologicalSpace.manifoldBoundary2 ↥Q,
      (⟨y.1.1, hQ_fr_eq y⟩ : ↥P.carrier) ∈ TopologicalSpace.manifoldBoundary2 ↥P.carrier :=
    fun y ↦ by
      by_contra hnot
      have hint : y.1.1 ∈ interior P.carrier :=
        (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary (hQ_fr_eq y)).1 hnot
      exact y.1.2 hint
  let bExtEquiv : TopologicalSpace.manifoldBoundary2 ↥P.carrier ≃ₜ
      TopologicalSpace.manifoldBoundary2 ↥Q :=
    { toFun := fun x ↦ ⟨⟨x.1.1, hb_sub x⟩, hb_in_Q x⟩
      invFun := fun y ↦ ⟨⟨y.1.1, hQ_fr_eq y⟩, hQ_in_b y⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _) _ }
  have hM := P.isSurfaceWithBoundary
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp hM.isClosed_manifoldBoundary2.isCompact
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥Q) :=
    bExtEquiv.compactSpace
  obtain ⟨c_ext, hc_ext_emb, hc_ext_0, hc_ext_int⟩ :=
    exists_collar_of_isSurfaceWithBoundary hQ_swb
  let b : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1 → S := fun p ↦
    if ht : 0 ≤ (p.2 : ℝ) then
      (c_in (p.1, ⟨p.2.1, ht, p.2.2.2⟩)).1
    else
      (c_ext (bExtEquiv p.1, ⟨-p.2.1, by linarith, by linarith [p.2.2.1]⟩)).1
  have hb0 : ∀ x, b (x, ⟨0, by norm_num, by norm_num⟩) = x.1.1 := fun x ↦ by
    dsimp [b]
    split_ifs with h
    · exact congrArg Subtype.val (hc_in_0 x)
    · exact absurd le_rfl h
  have hb_in : ∀ x (t : Set.Ioo (-1 : ℝ) 1), 0 < (t : ℝ) → b (x, t) ∈ interior P.carrier :=
    fun x t ht ↦ by
      dsimp [b]
      split_ifs with hge
      · exact hc_in_int x ⟨t.1, hge, t.2.2⟩ ht
      · exact absurd ht.le hge
  have hb_out : ∀ x (t : Set.Ioo (-1 : ℝ) 1), (t : ℝ) < 0 → b (x, t) ∈ (P.carrier)ᶜ :=
    fun x t ht ↦ by
      dsimp [b]
      split_ifs with hge
      · exact absurd ht (not_lt.mpr hge)
      · exact (hQ_bdy_iff _).mp (hc_ext_int (bExtEquiv x) ⟨-t.1, by linarith, by linarith [t.2.1]⟩
          (neg_pos.mpr ht))
  have hb_cont : Continuous b := by
    let S₁ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1) :=
      {p | 0 ≤ (p.2 : ℝ)}
    let S₂ : Set (TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1) :=
      {p | (p.2 : ℝ) ≤ 0}
    have hS₁_cl : IsClosed S₁ := isClosed_Ici.preimage (continuous_subtype_val.comp continuous_snd)
    have hS₂_cl : IsClosed S₂ := isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)
    have hunion : S₁ ∪ S₂ = univ := Set.eq_univ_of_forall fun p ↦ le_total 0 p.2.1
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁_cl hS₂_cl
    · let g₁ : S₁ → S := fun p ↦ (c_in (p.1.1, ⟨p.1.2.1, p.2, p.1.2.2.2⟩)).1
      have hg₁ : Continuous g₁ := continuous_subtype_val.comp (hc_in_emb.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)) _)))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hg₁.congr fun p ↦ by
        dsimp [Set.domRestrict, b, g₁]
        split_ifs with h
        · rfl
        · exact absurd p.2 h
    · let g₂ : S₂ → S := fun p ↦
        (c_ext (bExtEquiv p.1.1, ⟨-p.1.2.1, neg_nonneg.mpr p.2, by
          have hp2 : (p.1.2 : ℝ) ≤ 0 := p.2; linarith [p.1.2.2.1]⟩)).1
      have hg₂ : Continuous g₂ := continuous_subtype_val.comp (hc_ext_emb.continuous.comp
        ((bExtEquiv.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)).neg _)))
      rw [continuousOn_iff_continuous_domRestrict]
      exact hg₂.congr fun p ↦ by
        dsimp [Set.domRestrict, b, g₂]; split_ifs with h
        · have ht0 : p.1.2.1 = 0 := le_antisymm p.2 h
          have hp0 : (⟨p.1.2.1, h, p.1.2.2.2⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
            Subtype.ext ht0
          have hp0' : (⟨-p.1.2.1, neg_nonneg.mpr p.2, by
              have hp2 : (p.1.2 : ℝ) ≤ 0 := p.2; linarith [p.1.2.2.1]⟩ :
              Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext (by linarith)
          rw [hp0, hp0']
          exact (congrArg Subtype.val (hc_ext_0 (bExtEquiv p.1.1))).trans
            (congrArg Subtype.val (hc_in_0 p.1.1)).symm
        · rfl
  have hb_inj : Function.Injective b := by
    rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ heq
    rcases lt_trichotomy t₁.1 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy t₂.1 0 with h2 | h2 | h2
    · have hnt1 : ¬ (0 ≤ t₁.1) := not_le.mpr h1
      have hnt2 : ¬ (0 ≤ t₂.1) := not_le.mpr h2
      simp only [b, hnt1, hnt2, ↓reduceDIte] at heq
      have hpair := hc_ext_emb.injective (Subtype.ext heq)
      exact Prod.ext (bExtEquiv.injective (congrArg Prod.fst hpair)) (Subtype.ext (by
        have h := congrArg (fun p ↦ (p.2 : ℝ)) hpair; dsimp at h; linarith))
    · exfalso; have ht2 : t₂ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h2
      rw [ht2, hb0] at heq; exact hb_out x₁ t₁ h1 (heq ▸ x₂.1.2)
    · exfalso; exact (hb_out x₁ t₁ h1) (interior_subset (heq ▸ hb_in x₂ t₂ h2))
    · exfalso; have ht1 : t₁ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h1
      rw [ht1, hb0] at heq; exact (hb_out x₂ t₂ h2) (heq ▸ x₁.1.2)
    · have ht1 : t₁ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h1
      have ht2 : t₂ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h2
      rw [ht1, ht2, hb0, hb0] at heq
      exact Prod.ext (Subtype.ext (Subtype.ext heq)) (ht1.trans ht2.symm)
    · exfalso; have ht1 : t₁ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h1
      rw [ht1, hb0] at heq
      exact (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary x₁.1.2).2
        (heq ▸ hb_in x₂ t₂ h2) x₁.2
    · exfalso; exact (hb_out x₂ t₂ h2) (interior_subset (heq ▸ hb_in x₁ t₁ h1))
    · exfalso; have ht2 : t₂ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h2
      rw [ht2, hb0] at heq
      exact (notMem_manifoldBoundary2_iff_mem_interior hS P.isSurfaceWithBoundary x₂.1.2).2
        (heq ▸ hb_in x₁ t₁ h1) x₂.2
    · simp only [b, h1.le, h2.le, ↓reduceDIte] at heq
      have hpair := hc_in_emb.injective (Subtype.ext heq)
      exact Prod.ext
        (congrArg (fun p : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 ↦
          p.1) hpair)
        (Subtype.ext (congrArg
          (fun p : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 ↦
            (p.2 : ℝ)) hpair))
  have hb_openMap : IsOpenMap b := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨x₀, t₀⟩
    rw [Filter.le_def]
    intro V hV
    obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := mem_nhds_prod_iff.mp hV
    obtain ⟨U₁, hU₁W, hU₁_open, hx₀U₁⟩ := _root_.mem_nhds_iff.mp hW₁
    obtain ⟨U₂, hU₂W, hU₂_open, ht₀U₂⟩ := _root_.mem_nhds_iff.mp hW₂
    obtain ⟨ex, hex_emb, r₀, hr₀⟩ :=
      exists_openEmbedding_real_boundary P.isSurfaceWithBoundary x₀
    let et : ℝ ≃ₜ Set.Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
    let eprod : ℝ × ℝ → TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ioo (-1 : ℝ) 1 :=
      fun p ↦ (ex p.1, et p.2)
    have heprod_emb : IsOpenEmbedding eprod := hex_emb.prodMap et.isOpenEmbedding
    obtain ⟨φS, hxφS⟩ := hS.exists_openPartialHomeomorph (b (x₀, t₀))
    let W_R : Set (ℝ × ℝ) := eprod ⁻¹' (U₁ ×ˢ U₂) ∩ (b ∘ eprod) ⁻¹' φS.source
    have hW_R_open : IsOpen W_R :=
      ((hU₁_open.prod hU₂_open).preimage heprod_emb.continuous).inter
        (φS.open_source.preimage (hb_cont.comp heprod_emb.continuous))
    let B : TopologicalSpace.Opens (ℝ × ℝ) := ⟨W_R, hW_R_open⟩
    have h_p₀_mem : (r₀, et.symm t₀) ∈ B := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change ex r₀ ∈ U₁; rw [hr₀]; exact hx₀U₁
      · change et (et.symm t₀) ∈ U₂; rw [et.apply_symm_apply]; exact ht₀U₂
      · change b (ex r₀, et (et.symm t₀)) ∈ φS.source
        rw [hr₀, et.apply_symm_apply]; exact hxφS
    let f : B → ℝ × ℝ := fun p ↦ φS (b (eprod p.1))
    have hf_cont : Continuous f :=
      φS.continuousOn_toFun.comp_continuous (hb_cont.comp (heprod_emb.continuous.comp
        continuous_subtype_val)) fun p ↦ p.2.2
    have hf_inj : Function.Injective f := fun p₁ p₂ h ↦
      Subtype.ext (heprod_emb.injective (hb_inj (φS.injOn p₁.2.2 p₂.2.2 h)))
    have hf_open : IsOpenEmbedding f :=
      hf_cont.isOpenEmbedding_of_injective (E := ℝ × ℝ) (F := ℝ × ℝ) hf_inj rfl
    let V_S : Set S := φS.source ∩ φS ⁻¹' Set.range f
    have hV_S_open : IsOpen V_S :=
      φS.continuousOn_toFun.isOpen_inter_preimage φS.open_source hf_open.isOpen_range
    have hV_S_sub : V_S ⊆ b '' (U₁ ×ˢ U₂) := by
      rintro y ⟨hyφ, ⟨p, hyp⟩⟩
      exact ⟨eprod p.1, p.2.1, φS.injOn p.2.2 hyφ hyp⟩
    have hmem_VS : b (x₀, t₀) ∈ V_S := by
      refine ⟨hxφS, ⟨⟨(r₀, et.symm t₀), h_p₀_mem⟩, ?_⟩⟩
      dsimp [f, eprod]; rw [hr₀, et.apply_symm_apply]
    exact Filter.mem_of_superset (hV_S_open.mem_nhds hmem_VS)
      (hV_S_sub.trans (Set.image_subset_iff.mpr ((Set.prod_mono hU₁W hU₂W).trans hW_sub)))
  exact ⟨b, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hb_cont hb_inj hb_openMap,
    hb0, hb_in, hb_out⟩

/-- A compact bordered subsurface `P` of a connected topological surface `S` without boundary has
finitely many complementary connected components. -/
theorem finite_connectedComponents_compl (hS : IsTopologicalSurface S) [ConnectedSpace S]
    (P : CompactBorderedSubsurface S) :
    Finite (ConnectedComponents ↥P.carrierᶜ) := by
  classical
  have : T2Space S := hS.1
  have hlocS : LocallyConnectedSpace S := by
    refine locallyConnectedSpace_of_connected_bases
      (fun (_ : S) (U : Set S) ↦ U) (fun x U ↦ IsOpen U ∧ x ∈ U ∧ IsPreconnected U) ?_ ?_
    · intro x
      refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨U, ⟨hUo, hxU, _⟩, hUW⟩ ↦
        Filter.mem_of_superset (hUo.mem_nhds hxU) hUW⟩⟩
      obtain ⟨φS, hxφ⟩ := hS.exists_openPartialHomeomorph x
      have hpre : φS.symm ⁻¹' (φS.source ∩ W) ∈ 𝓝 (φS x) :=
        (φS.continuousOn_invFun.continuousAt
          (φS.open_target.mem_nhds (φS.map_source hxφ))).preimage_mem_nhds (by
            rw [show φS.invFun (φS x) = x from φS.left_inv hxφ]
            exact Filter.inter_mem (φS.open_source.mem_nhds hxφ) hW)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (φS.open_target.mem_nhds (φS.map_source hxφ)) hpre)
      let U : Set S := φS.source ∩ φS ⁻¹' Metric.ball (φS x) ε
      have hUo : IsOpen U := φS.continuousOn_toFun.isOpen_inter_preimage φS.open_source isOpen_ball
      have hxU : x ∈ U := ⟨hxφ, Metric.mem_ball_self hε⟩
      have hU_eq : U = φS.symm '' Metric.ball (φS x) ε := by
        ext y; constructor
        · rintro ⟨hyφ, hyb⟩; exact ⟨φS y, hyb, φS.left_inv hyφ⟩
        · rintro ⟨p, hp, rfl⟩
          have hp' := hball hp
          refine ⟨φS.map_target hp'.1, ?_⟩
          change φS (φS.symm p) ∈ Metric.ball (φS x) ε
          rw [φS.right_inv hp'.1]; exact hp
      have hU_pre : IsPreconnected U := by
        rw [hU_eq]
        exact (convex_ball (φS x) ε).isPreconnected.image φS.symm
          (φS.continuousOn_invFun.mono fun _ hp ↦ (hball hp).1)
      have hUW : U ⊆ W := fun y hy ↦ by
        rw [hU_eq] at hy; obtain ⟨p, hp, rfl⟩ := hy; exact (hball hp).2.2
      exact ⟨U, ⟨hUo, hxU, hU_pre⟩, hUW⟩
    · intro _ _ h; exact h.2.2
  have : LocallyConnectedSpace ↥P.carrierᶜ := P.isClosed_carrier.isOpen_compl.locallyConnectedSpace
  have hlocB : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
  obtain ⟨b, hb_emb, hb0, hb_in, hb_out⟩ := exists_boundaryBicollar hS P
  let U : ConnectedComponents ↥P.carrierᶜ → Set S :=
    fun c ↦ Subtype.val '' ((ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {c})
  have hU_open : ∀ c, IsOpen (U c) := fun c ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    have heq : (ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {ConnectedComponents.mk u} =
        connectedComponent u := by
      ext v; change ConnectedComponents.mk v = ConnectedComponents.mk u ↔ v ∈ connectedComponent u
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    dsimp only [U]
    change IsOpen (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk u}))
    rw [heq]
    exact P.isClosed_carrier.isOpen_compl.isOpenMap_subtype_val _ isOpen_connectedComponent
  have hU_conn : ∀ c, IsConnected (U c) := fun c ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    have heq : (ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {ConnectedComponents.mk u} =
        connectedComponent u := by
      ext v; change ConnectedComponents.mk v = ConnectedComponents.mk u ↔ v ∈ connectedComponent u
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    dsimp only [U]
    change IsConnected (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk u}))
    rw [heq]
    exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hU_fr : ∀ c, ∃ x : TopologicalSpace.manifoldBoundary2 ↥P.carrier,
      x.1.1 ∈ frontier (U c) := fun c ↦ by
    have hne : (U c).Nonempty := (hU_conn c).nonempty
    have hnu : U c ≠ univ := fun huniv ↦ by
      obtain ⟨p, hp⟩ := P.nonempty
      obtain ⟨u, _, rfl⟩ := huniv ▸ mem_univ p
      exact u.2 hp
    have hnot_cl : ¬ IsClosed (U c) := fun hcl ↦ by
      rcases isClopen_iff.mp ⟨hcl, hU_open c⟩ with h1 | h2
      · exact hne.ne_empty h1
      · exact hnu h2
    have hfr_ne : (frontier (U c)).Nonempty := by
      by_contra hnot
      rw [not_nonempty_iff_eq_empty] at hnot
      apply hnot_cl
      refine isClosed_of_closure_subset fun y hy ↦ ?_
      by_contra hyU
      have hyfr : y ∈ frontier (U c) := ⟨hy, by rwa [(hU_open c).interior_eq]⟩
      rw [hnot] at hyfr; exact hyfr
    obtain ⟨z, hz⟩ := hfr_ne
    have hz_P : z ∈ P.carrier := by
      by_contra hz_out
      obtain ⟨u₀, rfl⟩ := Quotient.exists_rep c
      have heq : (ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {ConnectedComponents.mk u₀} =
          connectedComponent u₀ := by
        ext v
        change ConnectedComponents.mk v = ConnectedComponents.mk u₀ ↔ v ∈ connectedComponent u₀
        rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
      have h_in_sub : (⟨z, hz_out⟩ : ↥P.carrierᶜ) ∈
          closure ((ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {ConnectedComponents.mk u₀}) := by
        rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]; exact hz.1
      rw [heq, isClosed_connectedComponent.closure_eq] at h_in_sub
      have hzU : z ∈ U (ConnectedComponents.mk u₀) := ⟨⟨z, hz_out⟩, heq ▸ h_in_sub, rfl⟩
      change z ∈ frontier (U (ConnectedComponents.mk u₀)) at hz
      rw [frontier, (hU_open (ConnectedComponents.mk u₀)).interior_eq] at hz
      exact hz.2 hzU
    have hz_nint : z ∉ interior P.carrier := fun hint ↦ by
      have hdisj : Disjoint (interior P.carrier) (U c) := by
        rw [Set.disjoint_left]; rintro y hy ⟨u, _, rfl⟩; exact u.2 (interior_subset hy)
      obtain ⟨w, hw_int, hw_U⟩ :=
        mem_closure_iff_nhds.mp hz.1 _ (isOpen_interior.mem_nhds hint)
      exact Set.disjoint_left.mp hdisj hw_int hw_U
    have hfrP : z ∈ frontier P.carrier := by
      rw [P.isClosed_carrier.frontier_eq]; exact ⟨hz_P, hz_nint⟩
    rw [← val_manifoldBoundary2_eq_frontier hS P] at hfrP
    obtain ⟨y, hy, hyz⟩ := hfrP
    exact ⟨⟨y, hy⟩, hyz ▸ hz⟩
  let negIoo : Set (Set.Ioo (-1 : ℝ) 1) := {t | (t : ℝ) < 0}
  have hnegIoo_conn : IsConnected negIoo := by
    have him : (Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) '' negIoo = Set.Ioo (-1 : ℝ) 0 := by
      ext r; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2.1, ht⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨r, h1, lt_trans h2 one_pos⟩, h2, rfl⟩
    refine ⟨⟨⟨-1 / 2, by norm_num, by norm_num⟩, by dsimp [negIoo]; norm_num⟩, ?_⟩
    exact (Topology.IsEmbedding.subtypeVal.isPreconnected_image).mp
      (him ▸ (convex_Ioo (-1 : ℝ) 0).isPreconnected)
  let pick : ConnectedComponents ↥P.carrierᶜ →
      ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    fun c ↦ ConnectedComponents.mk (Classical.choose (hU_fr c))
  have hpick_sub : ∀ c,
      b '' (((ConnectedComponents.mk : TopologicalSpace.manifoldBoundary2 ↥P.carrier → _) ⁻¹'
        {pick c}) ×ˢ negIoo) ⊆ U c := fun c ↦ by
    let x₀ := Classical.choose (hU_fr c)
    have hx₀_fr : x₀.1.1 ∈ frontier (U c) := Classical.choose_spec (hU_fr c)
    have hCeq : (ConnectedComponents.mk : TopologicalSpace.manifoldBoundary2 ↥P.carrier → _) ⁻¹'
        {pick c} = connectedComponent x₀ := by
      ext y; change ConnectedComponents.mk y = ConnectedComponents.mk x₀ ↔ y ∈ connectedComponent x₀
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    let W_nbd : Set S := b '' (connectedComponent x₀ ×ˢ (univ : Set (Set.Ioo (-1 : ℝ) 1)))
    have hW_open : IsOpen W_nbd := hb_emb.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)
    have hx₀_mem_W : x₀.1.1 ∈ W_nbd :=
      ⟨(x₀, ⟨0, by norm_num, by norm_num⟩), ⟨mem_connectedComponent, mem_univ _⟩, hb0 x₀⟩
    obtain ⟨w, hwW, hwU⟩ := mem_closure_iff_nhds.mp hx₀_fr.1 W_nbd (hW_open.mem_nhds hx₀_mem_W)
    obtain ⟨⟨x₁, t₁⟩, ⟨hx₁C, _⟩, rfl⟩ := hwW
    have ht₁_neg : t₁.1 < 0 := by
      by_contra hge; push Not at hge
      have hb_in_P : b (x₁, t₁) ∈ P.carrier := by
        rcases eq_or_lt_of_le hge with heq | hgt
        · have ht0 : t₁ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext heq.symm
          rw [ht0, hb0]; exact x₁.1.2
        · exact interior_subset (hb_in x₁ t₁ hgt)
      obtain ⟨u, _, hu⟩ := hwU; exact u.2 (hu ▸ hb_in_P)
    let A : Set ↥P.carrierᶜ :=
      (Subtype.val : ↥P.carrierᶜ → S) ⁻¹' (b '' (connectedComponent x₀ ×ˢ negIoo))
    have hA_sub : b '' (connectedComponent x₀ ×ˢ negIoo) ⊆ (P.carrier)ᶜ := by
      rintro _ ⟨⟨y, t⟩, ⟨_, ht⟩, rfl⟩; exact hb_out y t ht
    have hA_conn : IsConnected A := by
      have h_im_conn : IsConnected (b '' (connectedComponent x₀ ×ˢ negIoo)) :=
        (isConnected_connectedComponent.prod hnegIoo_conn).image b hb_emb.continuous.continuousOn
      have hA_eq : Subtype.val '' A = b '' (connectedComponent x₀ ×ˢ negIoo) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy; exact ⟨⟨y, hA_sub hy⟩, hy, rfl⟩
      obtain ⟨u, _, hu⟩ := hwU
      refine ⟨⟨u, ?_⟩, ?_⟩
      · change u.1 ∈ b '' (connectedComponent x₀ ×ˢ negIoo)
        rw [hu]; exact mem_image_of_mem b ⟨hx₁C, ht₁_neg⟩
      · exact (Topology.IsEmbedding.subtypeVal.isPreconnected_image).mp
          (hA_eq ▸ h_im_conn.isPreconnected)
    obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep c
    have heq_c : (ConnectedComponents.mk : ↥P.carrierᶜ → _) ⁻¹' {c} =
        connectedComponent u₀ := by
      rw [← hu₀]; ext v
      change ConnectedComponents.mk v = ConnectedComponents.mk u₀ ↔ v ∈ connectedComponent u₀
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    have hA_meet : ∃ u ∈ A, u ∈ connectedComponent u₀ := by
      obtain ⟨u, hu_eq, hu_b⟩ := hwU
      refine ⟨u, ?_, heq_c ▸ hu_eq⟩
      change u.1 ∈ b '' (connectedComponent x₀ ×ˢ negIoo)
      rw [hu_b]; exact mem_image_of_mem b ⟨hx₁C, ht₁_neg⟩
    obtain ⟨u_m, hu_mA, hu_mC⟩ := hA_meet
    have hA_sub_comp : A ⊆ connectedComponent u₀ :=
      (hA_conn.isPreconnected.subset_connectedComponent hu_mA).trans
        (by rw [connectedComponent_eq hu_mC])
    rw [hCeq]
    rintro y hy
    exact ⟨⟨y, hA_sub hy⟩, heq_c ▸ hA_sub_comp hy, rfl⟩
  have hpick_inj : Function.Injective pick := fun c₁ c₂ heq ↦ by
    let x₁ := Classical.choose (hU_fr c₁)
    let t_half : Set.Ioo (-1 : ℝ) 1 := ⟨-1 / 2, by norm_num, by norm_num⟩
    have ht_neg : t_half ∈ negIoo := by change (-1 / 2 : ℝ) < 0; norm_num
    have hmem₁ : (x₁, t_half) ∈
        ((ConnectedComponents.mk : TopologicalSpace.manifoldBoundary2 ↥P.carrier → _) ⁻¹'
          {pick c₁}) ×ˢ negIoo :=
      ⟨rfl, ht_neg⟩
    have hmem₂ : (x₁, t_half) ∈
        ((ConnectedComponents.mk : TopologicalSpace.manifoldBoundary2 ↥P.carrier → _) ⁻¹'
          {pick c₂}) ×ˢ negIoo :=
      ⟨heq, ht_neg⟩
    obtain ⟨u₁, hu₁, hpu₁⟩ := hpick_sub c₁ (mem_image_of_mem b hmem₁)
    obtain ⟨u₂, hu₂, hpu₂⟩ := hpick_sub c₂ (mem_image_of_mem b hmem₂)
    have h1 : ConnectedComponents.mk u₁ = c₁ := hu₁
    have h2 : ConnectedComponents.mk u₂ = c₂ := hu₂
    rw [← h1, ← h2, Subtype.ext (hpu₁.trans hpu₂.symm)]
  have : Finite (ConnectedComponents (TopologicalSpace.manifoldBoundary2 ↥P.carrier)) :=
    finite_connectedComponents_boundary P
  exact Finite.of_injective pick hpick_inj

end CompactBorderedSubsurface

end PaperLib
