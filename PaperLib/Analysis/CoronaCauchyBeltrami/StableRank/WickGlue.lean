/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickGrid

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pairwise Gluing, Compatibility, and Global Bounds of the Raw Skeleton

This module proves that the local evaluators `cellEval`, `topStripEval`, and the core disk value
glue identically across every shared edge, corner, T-junction, inner circle, and top boundary,
yielding:
1. Corner-collar identities (`cellEval_eq_of_near_{SW,SE,NW,NE,TM}`) and inner-circle core matching;
2. Exact pairwise compatibility (`cellEval_compat`, `topStripEval_compat`, `cell_topStrip_compat`);
3. Closed-piece agreement (`rawSkeleton_eq_{core, cellEval, topStripEval}`), global amplitude
   bounds (`norm_rawSkeleton_bounds`), and `rawSkeleton = g₁` wherever `‖g₁‖ ≥ alphaHi δ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickGlue

open Complex.WickDbar Complex.WickCutoff Complex.WickComplex Complex.WickDyadic
open PaperLib.Complex.WickTiles Complex.WickPacking Complex.WickDomain Complex.WickBridge
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge Complex.WickFrame
open Complex.WickGrid

/-! ### Section 4: Corner Collars, Inner/Top Boundary Compatibility, and Pairwise Gluing -/

lemma cellEval_eq_of_near_SW {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : (cellBoxCoords δ S z).1 ≤ -1 / 2) (hy : (cellBoxCoords δ S z).2 ≤ -15 / 16) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).left)
      then 1 else g₁ z := by
  rw [cellEval_eq_edgeB D hV hxc hz hy]
  refine edgeInterp_of_le_quarter _ _ (by linarith) fun hl1 hl2 ↦ ?_
  have hB : IsBdyCell δ D.maxLevel D.inDom S := by
    by_contra hnb
    by_cases hin : D.inDom S
    · have hSW : polar (cellRBot δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
        ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).left,
          ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
      rw [vLabel_eq_true_of_inDom_not_bdy hV hin hnb hSW] at hl1; exact Bool.noConfusion hl1
    · have hSE : polar (cellRBot δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
        ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).right,
          ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
      rw [vLabel_eq_false_of_not_inDom hV hin hSE] at hl2; exact Bool.noConfusion hl2
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
      (norm_ge_of_bdyCell D hB (edgeMidB_mem_cellSet δ S))),
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩

private lemma isBdyCell_of_vLabel_ne {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {S : RefCell}
    (hV : ValidCell δ K₀ S) {u v : ℂ} (hu : u ∈ cellSet δ S) (hv : v ∈ cellSet δ S)
    (hne : vLabel δ K₀ inDom u ≠ vLabel δ K₀ inDom v) :
    IsBdyCell δ K₀ inDom S := by
  by_contra hnb
  by_cases hin : inDom S
  · rw [vLabel_eq_true_of_inDom_not_bdy hV hin hnb hu,
      vLabel_eq_true_of_inDom_not_bdy hV hin hnb hv] at hne
    exact hne rfl
  · rw [vLabel_eq_false_of_not_inDom hV hin hu,
      vLabel_eq_false_of_not_inDom hV hin hv] at hne
    exact hne rfl

lemma cellEval_eq_of_near_SE {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : 1 / 2 ≤ (cellBoxCoords δ S z).1) (hy : (cellBoxCoords δ S z).2 ≤ -15 / 16) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).right)
      then 1 else g₁ z := by
  rw [cellEval_eq_edgeB D hV hxc hz hy]
  refine edgeInterp_of_three_quarters_le _ _ (by linarith) fun hl1 hl2 ↦ ?_
  have hSW : polar (cellRBot δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).left,
      ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
  have hSE : polar (cellRBot δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).right,
      ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
  have hB := isBdyCell_of_vLabel_ne hV hSW hSE (by rw [hl1, hl2]; decide)
  exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
      (norm_ge_of_bdyCell D hB (edgeMidB_mem_cellSet δ S))),
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩

private lemma two_mul_sub_mid_div_eq_neg_one {a b : ℝ} (hab : a < b) :
    2 * (a - (a + b) / 2) / (b - a) = -1 := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [h]; ring

private lemma two_mul_sub_mid_div_eq_one {a b : ℝ} (hab : a < b) :
    2 * (b - (a + b) / 2) / (b - a) = 1 := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [h]; ring

private lemma cornerNW_mem_cellSet (δ : ℝ) (S : RefCell) :
    polar (cellRTop δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
  ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).left,
    ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩

private lemma cornerNE_mem_cellSet (δ : ℝ) (S : RefCell) :
    polar (cellRTop δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
  ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).right,
    ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩

lemma cellEval_eq_of_near_NW {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : (cellBoxCoords δ S z).1 ≤ -3 / 4) (hy : 15 / 16 ≤ (cellBoxCoords δ S z).2) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).left)
      then 1 else g₁ z := by
  have hNW := cornerNW_mem_cellSet δ S
  have hNE := cornerNE_mem_cellSet δ S
  have hTM : polar (cellRTop δ S) (cellθMid δ S) ∈ cellSet δ S := edgeMidT_mem_cellSet δ S
  rw [cellEval_eq_edgeT D hV hxc hz hy]
  by_cases hsp : cellSplitTop δ D.maxLevel S = true
  · have hx0 : (cellBoxCoords δ S z).1 < 0 := by linarith
    simp only [hsp, hx0, ↓reduceIte]
    refine edgeInterp_of_le_quarter _ _ (by linarith) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hNW hTM (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidTL_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩
  · simp only [hsp]
    refine edgeInterp_of_le_quarter _ _ (by linarith) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hNW hNE (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidT_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩

lemma cellEval_eq_of_near_NE {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : 3 / 4 ≤ (cellBoxCoords δ S z).1) (hy : 15 / 16 ≤ (cellBoxCoords δ S z).2) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).right)
      then 1 else g₁ z := by
  have hNW := cornerNW_mem_cellSet δ S
  have hNE := cornerNE_mem_cellSet δ S
  have hTM : polar (cellRTop δ S) (cellθMid δ S) ∈ cellSet δ S := edgeMidT_mem_cellSet δ S
  rw [cellEval_eq_edgeT D hV hxc hz hy]
  by_cases hsp : cellSplitTop δ D.maxLevel S = true
  · have hx0 : ¬ (cellBoxCoords δ S z).1 < 0 := by linarith
    simp only [hsp, hx0, ↓reduceIte]
    refine edgeInterp_of_three_quarters_le _ _ (by linarith) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hTM hNE (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidTR_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩
  · simp only [hsp]
    refine edgeInterp_of_three_quarters_le _ _ (by linarith) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hNW hNE (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidT_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩

lemma cellEval_eq_of_near_TM {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hsp : cellSplitTop δ D.maxLevel S = true) {z : ℂ} (hz : z ∈ cellSet δ S)
    (hx : |(cellBoxCoords δ S z).1| ≤ 1 / 4) (hy : 15 / 16 ≤ (cellBoxCoords δ S z).2) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellθMid δ S)) then 1 else g₁ z := by
  have hNW := cornerNW_mem_cellSet δ S
  have hNE := cornerNE_mem_cellSet δ S
  have hTM : polar (cellRTop δ S) (cellθMid δ S) ∈ cellSet δ S := edgeMidT_mem_cellSet δ S
  rw [cellEval_eq_edgeT D hV hxc hz hy]
  simp only [hsp, ↓reduceIte]
  by_cases hx0 : (cellBoxCoords δ S z).1 < 0
  · simp only [hx0, ↓reduceIte]
    refine edgeInterp_of_three_quarters_le _ _ (by linarith [(abs_le.mp hx).1]) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hNW hTM (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidTL_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩
  · simp only [hx0, ↓reduceIte]
    refine edgeInterp_of_le_quarter _ _ (by linarith [(abs_le.mp hx).2]) fun hl1 hl2 ↦ ?_
    have hB := isBdyCell_of_vLabel_ne hV hTM hNE (by rw [hl1, hl2]; decide)
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
        (norm_ge_of_bdyCell D hB (edgeMidTR_mem_cellSet δ S))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hz))⟩

/-- On the inner circle `‖v‖ = rMin δ`, every valid cell containing `v` lies on the innermost
ring `⟨0, 2, c⟩`, so `vLabel v = decide D.coreIn`. -/
lemma vLabel_eq_coreIn_of_norm_eq_rMin {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {v : ℂ} (hv : ‖v‖ = rMin δ) :
    vLabel δ D.maxLevel D.inDom v = @decide D.coreIn (Classical.propDecidable _) := by
  have hinner : ∀ S, ValidCell δ D.maxLevel S → v ∈ cellSet δ S →
      S.band = 0 ∧ S.row = 2 := by
    intro S hV ⟨r, hr, θ, _, hveq⟩
    have hr_eq : r = rMin δ := by
      have h1 := congrArg norm hveq
      rw [hv, norm_polar ((cellRBot_pos hV).le.trans hr.1)] at h1
      exact h1.symm
    have hb0 : S.band = 0 := by
      by_contra hne
      have hb1 : 1 ≤ S.band := by omega
      have h12 : (1 / 2 : ℝ) ≤ cellRBot δ S := by
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S.band := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ S.band := pow_le_pow_right₀ (by norm_num) hb1
        have hdiv : 1 / (2 : ℝ) ^ S.band ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
        change (1 / 2 : ℝ) ≤ (if S.band = 0 then _ else _)
        simp only [hne, ↓reduceIte]
        have : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
        linarith
      linarith [rMin_le_inv32 δ, hr.1]
    have hrow2 : S.row = 2 := by
      have hge2 : 2 ≤ S.row := by
        have := hV.2.2; simp only [hb0, ↓reduceIte] at this; exact this.1
      by_contra hne2
      have hge3 : (3 : ℝ) ≤ (S.row : ℝ) := by exact_mod_cast (show 3 ≤ S.row by omega)
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have hbot : (S.row : ℝ) / (4 * (refN δ : ℝ)) ≤ 1 / (2 * (refN δ : ℝ)) := by
        have h1 : cellRBot δ S ≤ rMin δ := by linarith [hr.1]
        change (if S.band = 0 then (S.row : ℝ) / (4 * (refN δ : ℝ)) else _) ≤
          1 / (2 * (refN δ : ℝ)) at h1
        simpa only [hb0, ↓reduceIte] using h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hbot
      nlinarith
    exact ⟨hb0, hrow2⟩
  have hex : ∃ c < colCount δ 0, v ∈ cellSet δ ⟨0, 2, c⟩ := by
    obtain ⟨c, hc, hθ⟩ := exists_col_mem_toIcc δ 0 2 (modTwoPi_mem_Ico v)
    refine ⟨c, hc, rMin δ, ⟨?_, ?_⟩, modTwoPi v, hθ, ?_⟩
    · change (2 : ℝ) / (4 * (refN δ : ℝ)) ≤ 1 / (2 * (refN δ : ℝ))
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      field_simp [hN.ne']; linarith
    · change 1 / (2 * (refN δ : ℝ)) ≤ ((2 + 1 : ℕ) : ℝ) / (4 * (refN δ : ℝ))
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    · rw [← hv]; exact (polar_norm_modTwoPi v).symm
  rw [Bool.eq_iff_iff, vLabel_eq_true_iff, @decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · intro h
    obtain ⟨c, hc, hmem⟩ := hex
    have hV0 : ValidCell δ D.maxLevel ⟨0, 2, c⟩ :=
      ⟨Nat.zero_le _, hc, by simp only [↓reduceIte]; have := sixteen_le_refN δ; omega⟩
    exact (D.hinner_ring c hc).mp (h ⟨0, 2, c⟩ hV0 hmem)
  · intro hcore S hV hvS
    obtain ⟨hb0, hr2⟩ := hinner S hV hvS
    have hc : S.col < colCount δ 0 := by simpa [hb0] using hV.2.1
    have hSeq : S = ⟨0, 2, S.col⟩ := by cases S; simp_all
    rw [hSeq]
    exact (D.hinner_ring S.col hc).mpr hcore

/-- Core–Cell collar agreement: on any innermost cell `⟨0, 2, c⟩`, for every point in its bottom
collar `y ≤ -15/16`, `cellEval` equals `if D.coreIn then 1 else g₁ z`. -/
lemma cellEval_eq_core_of_inner_collar {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hb0 : S.band = 0) (hr2 : S.row = 2) {z : ℂ} (hz : z ∈ cellSet δ S)
    (hy : (cellBoxCoords δ S z).2 ≤ -15 / 16) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if @decide D.coreIn (Classical.propDecidable _) then 1 else g₁ z := by
  have hrbot : cellRBot δ S = rMin δ := by
    change (if S.band = 0 then (S.row : ℝ) / (4 * (refN δ : ℝ)) else _) = 1 / (2 * (refN δ : ℝ))
    simp only [hb0, hr2, ↓reduceIte]
    have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    field_simp [hN.ne']; norm_num
  have hnorm_l : ‖polar (cellRBot δ S) (cellAngInt δ S).left‖ = rMin δ := by
    rw [norm_polar (cellRBot_pos hV).le, hrbot]
  have hnorm_r : ‖polar (cellRBot δ S) (cellAngInt δ S).right‖ = rMin δ := by
    rw [norm_polar (cellRBot_pos hV).le, hrbot]
  rw [cellEval_eq_edgeB D hV hxc hz hy,
    vLabel_eq_coreIn_of_norm_eq_rMin D hnorm_l,
    vLabel_eq_coreIn_of_norm_eq_rMin D hnorm_r]
  by_cases hc : D.coreIn
  · simp [@decide_eq_true _ (Classical.propDecidable _) hc]
  · simp [@decide_eq_false _ (Classical.propDecidable _) hc]

/-- Every point in `topStripSet δ K₀ σ c` lies in `extrudedCoarseSet K₀ σ (c / refN δ)`. -/
lemma topStripSet_subset_extrudedCoarse {δ σ : ℝ} {K₀ c : ℕ} (hK : 1 ≤ K₀)
    (hc : c < colCount δ K₀) :
    topStripSet δ K₀ σ c ⊆ extrudedCoarseSet K₀ σ (c / refN δ) := by
  have hb0 : K₀ ≠ 0 := by omega
  have hS_V : ValidCell δ K₀ ⟨K₀, refN δ - 1, c⟩ :=
    ⟨le_rfl, hc, by simp only [hb0, ↓reduceIte]; exact Nat.sub_lt (refN_pos δ) zero_lt_one⟩
  have hsub_ang := cellAngInt_subset_parentCoarse (δ := δ) (S := ⟨K₀, refN δ - 1, c⟩) hK
  set aL := (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).left
  set aR := (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).right
  set cR := (CoarseTile.angInt ⟨K₀, c / refN δ⟩).right
  have haLR : aL < aR := (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).left_lt_right
  have hleft_le : (CoarseTile.angInt ⟨K₀, c / refN δ⟩).left ≤ aL :=
    (hsub_ang ⟨le_rfl, haLR⟩).1
  have hright_le : aR ≤ cR := by
    by_contra hgt; push Not at hgt
    set m := (max aL cR + aR) / 2
    have hmax_lt : max aL cR < aR := max_lt haLR hgt
    have hm_mem : m ∈ (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).toSet := by
      change aL ≤ m ∧ m < aR
      dsimp only [m]; exact ⟨by linarith [le_max_left aL cR], by linarith⟩
    have hm_gt : cR < m := by dsimp only [m]; linarith [le_max_right aL cR]
    have hm_lt : m < cR := (hsub_ang hm_mem).2
    linarith
  rintro z ⟨r, hr, θ, hθ, rfl⟩
  have hpow : 1 / (2 : ℝ) ^ (K₀ + 1) ≤ 1 / (2 : ℝ) ^ K₀ :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K₀))
  refine ⟨r, ⟨by rw [rTopGrid_eq] at hr; linarith [hr.1], hr.2⟩,
    θ, ⟨hleft_le.trans hθ.1, hθ.2.trans hright_le⟩, rfl⟩

lemma cellRTop_topRow_eq_rTopGrid {δ : ℝ} {K₀ c : ℕ} (hK : 1 ≤ K₀) :
    cellRTop δ ⟨K₀, refN δ - 1, c⟩ = rTopGrid K₀ := by
  have hb0 : K₀ ≠ 0 := by omega
  have hNpos : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  change (if K₀ = 0 then _ else 1 - 1 / (2 : ℝ) ^ K₀ +
    (((refN δ - 1) + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (K₀ + 1) * (refN δ : ℝ))) =
    1 - 1 / (2 : ℝ) ^ (K₀ + 1)
  simp only [hb0, ↓reduceIte, Nat.sub_add_cancel (refN_pos δ)]
  rw [pow_succ]
  have h2 : (2 : ℝ) ^ K₀ ≠ 0 := by positivity
  field_simp [hNpos.ne', h2]; ring

/-- Amplitude lower bound and oscillation bound on a mixed top extruded sub-column (`lNW ≠ lNE`). -/
lemma norm_ge_of_topStrip_mixed {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {c : ℕ} (hc : c < colCount δ D.maxLevel)
    (hmix : vLabel δ D.maxLevel D.inDom
        (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).left) ≠
      vLabel δ D.maxLevel D.inDom
        (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).right))
    {z : ℂ} (hz : z ∈ topStripSet δ D.maxLevel D.sigma c) :
    (15 / 16) * epsLo δ ≤ ‖g₁ z‖ ∧
    (∀ w ∈ topStripSet δ D.maxLevel D.sigma c, ‖g₁ z - g₁ w‖ ≤ epsLo δ / 16) := by
  set K₀ := D.maxLevel
  set S : RefCell := ⟨K₀, refN δ - 1, c⟩
  have hK : 1 ≤ K₀ := D.hmaxLevel
  have hb0 : K₀ ≠ 0 := by omega
  have hj_lt : c / refN δ < 2 ^ (K₀ + 3) := by
    have hcc : colCount δ K₀ = 2 ^ (K₀ + 3) * refN δ := by
      change (if K₀ = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
    rw [hcc] at hc
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hosc_all := (D.htop_coarse (c / refN δ) hj_lt).2.1
  have hsub := topStripSet_subset_extrudedCoarse (δ := δ) (σ := D.sigma) hK hc
  have hosc : ∀ w ∈ topStripSet δ K₀ D.sigma c, ‖g₁ z - g₁ w‖ ≤ epsLo δ / 16 :=
    fun w hw ↦ hosc_all z (hsub hz) w (hsub hw)
  have hfalse : ∃ v ∈ topStripSet δ K₀ D.sigma c, vLabel δ K₀ D.inDom v = false := by
    set vL := polar (rTopGrid K₀) (cellAngInt δ S).left
    set vR := polar (rTopGrid K₀) (cellAngInt δ S).right
    have hvL : vL ∈ topStripSet δ K₀ D.sigma c :=
      ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩,
        (cellAngInt δ S).left, ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
    have hvR : vR ∈ topStripSet δ K₀ D.sigma c :=
      ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩,
        (cellAngInt δ S).right, ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
    cases h1 : vLabel δ K₀ D.inDom vL
    · exact ⟨vL, hvL, h1⟩
    · cases h2 : vLabel δ K₀ D.inDom vR
      · exact ⟨vR, hvR, h2⟩
      · exact absurd (h1.trans h2.symm) hmix
  obtain ⟨v, hv_mem, hv_false⟩ := hfalse
  have hnot_all : ¬ ∀ S', ValidCell δ K₀ S' → v ∈ cellSet δ S' → D.inDom S' := by
    exact vLabel_eq_false_iff.mp hv_false
  push Not at hnot_all
  obtain ⟨S', hV', hvS', hnotS'⟩ := hnot_all
  have hv_ge : epsLo δ ≤ ‖g₁ v‖ := (D.hcell_bd S' hV' v hvS').2 hnotS'
  have htri : ‖g₁ v‖ - ‖g₁ z‖ ≤ ‖g₁ v - g₁ z‖ := norm_sub_norm_le _ _
  have hosc_vz : ‖g₁ v - g₁ z‖ ≤ epsLo δ / 16 := hosc_all v (hsub hv_mem) z (hsub hz)
  exact ⟨by linarith, hosc⟩

/-- Same-band angular collision: if two distinct columns `c₁ ≠ c₂` in band `b` share a point
`polar r θ₁ = polar r θ₂` (`0 < r`), then `(θ₁, θ₂)` are opposite endpoints (`right/left` or
`left/right`). -/
lemma sameBand_diffCol_endpoints {δ : ℝ} {b r₁ r₂ c₁ c₂ : ℕ} {θ₁ θ₂ : ℝ}
    (hc₁ : c₁ < colCount δ b) (hc₂ : c₂ < colCount δ b) (hne : c₁ ≠ c₂)
    (hθ₁ : θ₁ ∈ (cellAngInt δ ⟨b, r₁, c₁⟩).toIcc)
    (hθ₂ : θ₂ ∈ (cellAngInt δ ⟨b, r₂, c₂⟩).toIcc)
    (hmod : ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * π)) :
    (θ₁ = (cellAngInt δ ⟨b, r₁, c₁⟩).right ∧ θ₂ = (cellAngInt δ ⟨b, r₂, c₂⟩).left) ∨
    (θ₁ = (cellAngInt δ ⟨b, r₁, c₁⟩).left ∧ θ₂ = (cellAngInt δ ⟨b, r₂, c₂⟩).right) := by
  set Δ := (cellAngInt δ ⟨b, r₁, c₁⟩).len
  have hΔ_pos : 0 < Δ := (cellAngInt δ ⟨b, r₁, c₁⟩).len_pos
  set M := colCount δ b
  have hM_eq : (M : ℝ) * Δ = 2 * π := by
    change (colCount δ b : ℝ) * (2 * π / (2 : ℝ) ^ colExp δ b) = 2 * π
    rw [colCount_eq_two_pow]; push_cast
    have h2 : (2 : ℝ) ^ colExp δ b ≠ 0 := by positivity
    field_simp [h2]
  have h1lo : (c₁ : ℝ) * Δ ≤ θ₁ := by
    have := hθ₁.1; change ((c₁ : ℤ) : ℝ) * Δ ≤ θ₁ at this; push_cast at this; exact this
  have h1hi : θ₁ ≤ ((c₁ : ℝ) + 1) * Δ := by
    have := hθ₁.2
    change θ₁ ≤ (((c₁ : ℤ) + 1 : ℤ) : ℝ) * Δ at this
    push_cast at this; exact this
  have h2lo : (c₂ : ℝ) * Δ ≤ θ₂ := by
    have := hθ₂.1; change ((c₂ : ℤ) : ℝ) * Δ ≤ θ₂ at this; push_cast at this; exact this
  have h2hi : θ₂ ≤ ((c₂ : ℝ) + 1) * Δ := by
    have := hθ₂.2
    change θ₂ ≤ (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ at this
    push_cast at this; exact this
  have hc1M : ((c₁ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hc₁
  have hc2M : ((c₂ : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hc₂
  have h1lo0 : 0 ≤ θ₁ := by nlinarith
  have h1hiM : θ₁ ≤ (M : ℝ) * Δ := by nlinarith
  have h2lo0 : 0 ≤ θ₂ := by nlinarith
  have h2hiM : θ₂ ≤ (M : ℝ) * Δ := by nlinarith
  obtain ⟨k, hk⟩ := hmod
  have hk_bd : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h1 : (k : ℝ) * ((M : ℝ) * Δ) = θ₁ - θ₂ := by rw [hk, hM_eq]; ring
    have hlo : -((M : ℝ) * Δ) ≤ (k : ℝ) * ((M : ℝ) * Δ) := by linarith
    have hhi : (k : ℝ) * ((M : ℝ) * Δ) ≤ (M : ℝ) * Δ := by linarith
    have hMpos : (0 : ℝ) < (M : ℝ) * Δ := by linarith [Real.two_pi_pos]
    have hk_le : (k : ℝ) ≤ 1 := by nlinarith
    have hk_ge : -1 ≤ (k : ℝ) := by nlinarith
    have hk_leZ : k ≤ 1 := by exact_mod_cast hk_le
    have hk_geZ : -1 ≤ k := by exact_mod_cast hk_ge
    omega
  rcases hk_bd with rfl | rfl | rfl
  · have heq : θ₁ = θ₂ := by simpa using hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hle : ((c₁ : ℝ) + 1) ≤ (c₂ : ℝ) := by exact_mod_cast hlt
      have hmid : θ₁ = ((c₁ : ℝ) + 1) * Δ ∧ θ₂ = (c₂ : ℝ) * Δ := by
        constructor <;> nlinarith
      refine ⟨?_, ?_⟩
      · change θ₁ = (((c₁ : ℤ) + 1 : ℤ) : ℝ) * Δ; push_cast; exact hmid.1
      · change θ₂ = ((c₂ : ℤ) : ℝ) * Δ; push_cast; exact hmid.2
    · right
      have hle : ((c₂ : ℝ) + 1) ≤ (c₁ : ℝ) := by exact_mod_cast hgt
      have hmid : θ₁ = (c₁ : ℝ) * Δ ∧ θ₂ = ((c₂ : ℝ) + 1) * Δ := by
        constructor <;> nlinarith
      refine ⟨?_, ?_⟩
      · change θ₁ = ((c₁ : ℤ) : ℝ) * Δ; push_cast; exact hmid.1
      · change θ₂ = (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ; push_cast; exact hmid.2
  · left
    have hdiff : θ₁ = θ₂ + (M : ℝ) * Δ := by simpa [hM_eq] using hk
    have hθ1_eq : θ₁ = (M : ℝ) * Δ := by linarith
    have hθ2_eq : θ₂ = 0 := by linarith
    have hc1_eq : (c₁ : ℝ) + 1 = (M : ℝ) := by nlinarith
    have hc2_eq : (c₂ : ℝ) = 0 := by nlinarith
    refine ⟨?_, ?_⟩
    · change θ₁ = (((c₁ : ℤ) + 1 : ℤ) : ℝ) * Δ; push_cast; nlinarith
    · change θ₂ = ((c₂ : ℤ) : ℝ) * Δ; push_cast; nlinarith
  · right
    have hdiff : θ₁ = θ₂ - (M : ℝ) * Δ := by
      have hk' : θ₁ = θ₂ + (-1 : ℝ) * ((M : ℝ) * Δ) := by simpa [hM_eq] using hk
      linarith
    have hθ1_eq : θ₁ = 0 := by linarith
    have hθ2_eq : θ₂ = (M : ℝ) * Δ := by linarith
    have hc1_eq : (c₁ : ℝ) = 0 := by nlinarith
    have hc2_eq : (c₂ : ℝ) + 1 = (M : ℝ) := by nlinarith
    refine ⟨?_, ?_⟩
    · change θ₁ = ((c₁ : ℤ) : ℝ) * Δ; push_cast; nlinarith
    · change θ₂ = (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ; push_cast; nlinarith

/-- Parent–child angular collision across a `1 : 2` band transition (`b ≥ 1`, `b' = b + 1`):
if `c₂ ∉ {2 * c₁, 2 * c₁ + 1}`, then `(θ₁, θ₂)` are opposite endpoints of `S₁` and `S₂`. -/
lemma parentChild_diffCol_endpoints {δ : ℝ} {b r₁ r₂ c₁ c₂ : ℕ} {θ₁ θ₂ : ℝ}
    (hb : 1 ≤ b) (hc₁ : c₁ < colCount δ b) (hc₂ : c₂ < colCount δ (b + 1))
    (hneL : c₂ ≠ 2 * c₁) (hneR : c₂ ≠ 2 * c₁ + 1)
    (hθ₁ : θ₁ ∈ (cellAngInt δ ⟨b, r₁, c₁⟩).toIcc)
    (hθ₂ : θ₂ ∈ (cellAngInt δ ⟨b + 1, r₂, c₂⟩).toIcc)
    (hmod : ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * π)) :
    (θ₁ = (cellAngInt δ ⟨b, r₁, c₁⟩).right ∧ θ₂ = (cellAngInt δ ⟨b + 1, r₂, c₂⟩).left) ∨
    (θ₁ = (cellAngInt δ ⟨b, r₁, c₁⟩).left ∧ θ₂ = (cellAngInt δ ⟨b + 1, r₂, c₂⟩).right) := by
  set Δ₂ := (cellAngInt δ ⟨b + 1, r₂, c₂⟩).len
  have hΔ₂_pos : 0 < Δ₂ := (cellAngInt δ ⟨b + 1, r₂, c₂⟩).len_pos
  have hb0 : b ≠ 0 := by omega
  have hb1 : b + 1 ≠ 0 := by omega
  have hlen1 : (cellAngInt δ ⟨b, r₁, c₁⟩).len = 2 * Δ₂ := by
    change 2 * π / (2 : ℝ) ^ colExp δ b = 2 * (2 * π / (2 : ℝ) ^ colExp δ (b + 1))
    have hexp : colExp δ (b + 1) = colExp δ b + 1 := by
      change (if b + 1 = 0 then _ else _) = (if b = 0 then _ else _) + 1
      simp only [hb0, hb1, ↓reduceIte]; omega
    rw [hexp, pow_succ]; ring
  set M₂ := colCount δ (b + 1)
  have hM₂_eq : (M₂ : ℝ) * Δ₂ = 2 * π := by
    change (colCount δ (b + 1) : ℝ) * (2 * π / (2 : ℝ) ^ colExp δ (b + 1)) = 2 * π
    rw [colCount_eq_two_pow]; push_cast
    have h2 : (2 : ℝ) ^ colExp δ (b + 1) ≠ 0 := by positivity
    field_simp [h2]
  have h1lo : (2 * (c₁ : ℝ)) * Δ₂ ≤ θ₁ := by
    have := hθ₁.1; change ((c₁ : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len ≤ θ₁ at this
    rw [hlen1] at this; push_cast at this; linarith
  have h1hi : θ₁ ≤ (2 * (c₁ : ℝ) + 2) * Δ₂ := by
    have := hθ₁.2; change θ₁ ≤ (((c₁ : ℤ) + 1 : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len at this
    rw [hlen1] at this; push_cast at this; linarith
  have h2lo : (c₂ : ℝ) * Δ₂ ≤ θ₂ := by
    have := hθ₂.1; change ((c₂ : ℤ) : ℝ) * Δ₂ ≤ θ₂ at this; push_cast at this; exact this
  have h2hi : θ₂ ≤ ((c₂ : ℝ) + 1) * Δ₂ := by
    have := hθ₂.2; change θ₂ ≤ (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ₂ at this
    push_cast at this; exact this
  have h2c1M : 2 * (c₁ : ℝ) + 2 ≤ (M₂ : ℝ) := by
    have hM2 : M₂ = 2 * colCount δ b := colCount_succ δ hb
    have : 2 * c₁ + 2 ≤ M₂ := by omega
    exact_mod_cast this
  have hc2M : (c₂ : ℝ) + 1 ≤ (M₂ : ℝ) := by exact_mod_cast hc₂
  have h1lo0 : 0 ≤ θ₁ := by nlinarith
  have h1hiM : θ₁ ≤ (M₂ : ℝ) * Δ₂ := by nlinarith
  have h2lo0 : 0 ≤ θ₂ := by nlinarith
  have h2hiM : θ₂ ≤ (M₂ : ℝ) * Δ₂ := by nlinarith
  obtain ⟨k, hk⟩ := hmod
  have hk_bd : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h1 : (k : ℝ) * ((M₂ : ℝ) * Δ₂) = θ₁ - θ₂ := by rw [hk, hM₂_eq]; ring
    have hlo : -((M₂ : ℝ) * Δ₂) ≤ (k : ℝ) * ((M₂ : ℝ) * Δ₂) := by linarith
    have hhi : (k : ℝ) * ((M₂ : ℝ) * Δ₂) ≤ (M₂ : ℝ) * Δ₂ := by linarith
    have hMpos : (0 : ℝ) < (M₂ : ℝ) * Δ₂ := by linarith [Real.two_pi_pos]
    have hk_leZ : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by nlinarith)
    have hk_geZ : -1 ≤ k := by exact_mod_cast (show -1 ≤ (k : ℝ) by nlinarith)
    omega
  rcases hk_bd with rfl | rfl | rfl
  · have heq : θ₁ = θ₂ := by simpa using hk
    have hcases : 2 * c₁ + 2 ≤ c₂ ∨ c₂ + 1 ≤ 2 * c₁ := by omega
    rcases hcases with hle | hge
    · left
      have hleR : 2 * (c₁ : ℝ) + 2 ≤ (c₂ : ℝ) := by exact_mod_cast hle
      refine ⟨?_, ?_⟩
      · change θ₁ = (((c₁ : ℤ) + 1 : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len
        rw [hlen1]; push_cast; nlinarith
      · change θ₂ = ((c₂ : ℤ) : ℝ) * Δ₂; push_cast; nlinarith
    · right
      have hgeR : (c₂ : ℝ) + 1 ≤ 2 * (c₁ : ℝ) := by exact_mod_cast hge
      refine ⟨?_, ?_⟩
      · change θ₁ = ((c₁ : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len
        rw [hlen1]; push_cast; nlinarith
      · change θ₂ = (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ₂; push_cast; nlinarith
  · left
    have hdiff : θ₁ = θ₂ + (M₂ : ℝ) * Δ₂ := by simpa [hM₂_eq] using hk
    have hθ1_eq : θ₁ = (M₂ : ℝ) * Δ₂ := by linarith
    have hθ2_eq : θ₂ = 0 := by linarith
    have hc1_eq : 2 * (c₁ : ℝ) + 2 = (M₂ : ℝ) := by nlinarith
    have hc2_eq : (c₂ : ℝ) = 0 := by nlinarith
    refine ⟨?_, ?_⟩
    · change θ₁ = (((c₁ : ℤ) + 1 : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len
      rw [hlen1, hθ1_eq]; push_cast; rw [← hc1_eq]; ring
    · change θ₂ = ((c₂ : ℤ) : ℝ) * Δ₂; push_cast; rw [hθ2_eq, hc2_eq]; ring
  · right
    have hdiff : θ₁ = θ₂ - (M₂ : ℝ) * Δ₂ := by
      have hk' : θ₁ = θ₂ + (-1 : ℝ) * ((M₂ : ℝ) * Δ₂) := by simpa [hM₂_eq] using hk
      linarith
    have hθ1_eq : θ₁ = 0 := by linarith
    have hθ2_eq : θ₂ = (M₂ : ℝ) * Δ₂ := by linarith
    have hc1_eq : (c₁ : ℝ) = 0 := by nlinarith
    have hc2_eq : (c₂ : ℝ) + 1 = (M₂ : ℝ) := by nlinarith
    refine ⟨?_, ?_⟩
    · change θ₁ = ((c₁ : ℤ) : ℝ) * (cellAngInt δ ⟨b, r₁, c₁⟩).len
      rw [hlen1, hθ1_eq]; push_cast; rw [hc1_eq]; ring
    · change θ₂ = (((c₂ : ℤ) + 1 : ℤ) : ℝ) * Δ₂; push_cast; rw [hθ2_eq, ← hc2_eq]

/-! ### Section 5: Pairwise Compatibility and Global Raw-Skeleton Properties -/

lemma cellBoxCoords_polar_mem {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {r θ : ℝ} (hr : r ∈ Icc (cellRBot δ S) (cellRTop δ S)) (hθ : θ ∈ (cellAngInt δ S).toIcc) :
    cellBoxCoords δ S (polar r θ) =
      (2 * (θ - cellθMid δ S) / cellΔθ δ S, 2 * (r - cellRMid δ S) / cellΔr δ S) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (cellRBot_pos hV) hr.1
  have hlen := (cellAngInt δ S).right_sub_left
  have hθ_lt : |θ - cellθMid δ S| < π := by
    have hle : |θ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
      rw [cellθMid_eq, cellΔθ_eq]; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
  exact boxCoords_polar hr_pos hθ_lt

private lemma cellEval_eq_at_endpoint {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {r θ : ℝ} (hr : r = cellRBot δ S ∨ r = cellRTop δ S)
    (hθ : θ = (cellAngInt δ S).left ∨ θ = (cellAngInt δ S).right) :
    cellEval δ D.maxLevel D.inDom g₁ xc S (polar r θ) =
      if vLabel δ D.maxLevel D.inDom (polar r θ) then 1 else g₁ (polar r θ) := by
  have hlen := (cellAngInt δ S).right_sub_left
  have hltθ := (cellAngInt δ S).left_lt_right
  have hltr := cellRBot_lt_cellRTop δ S
  have hrmem : r ∈ Icc (cellRBot δ S) (cellRTop δ S) := by
    rcases hr with rfl | rfl
    · exact ⟨le_rfl, hltr.le⟩
    · exact ⟨hltr.le, le_rfl⟩
  have hθmem : θ ∈ (cellAngInt δ S).toIcc := by
    rcases hθ with rfl | rfl
    · exact ⟨le_rfl, hltθ.le⟩
    · exact ⟨hltθ.le, le_rfl⟩
  have hz : polar r θ ∈ cellSet δ S := ⟨r, hrmem, θ, hθmem, rfl⟩
  have hbc := cellBoxCoords_polar_mem hV hrmem hθmem
  rcases hr with rfl | rfl <;> rcases hθ with rfl | rfl
  · refine cellEval_eq_of_near_SW D hV hxc hz ?_ ?_
    · rw [hbc]; dsimp only; rw [cellθMid_eq, cellΔθ_eq, ← hlen,
        two_mul_sub_mid_div_eq_neg_one hltθ]; norm_num
    · rw [hbc]; dsimp only; rw [cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one hltr]; norm_num
  · refine cellEval_eq_of_near_SE D hV hxc hz ?_ ?_
    · rw [hbc]; dsimp only; rw [cellθMid_eq, cellΔθ_eq, ← hlen,
        two_mul_sub_mid_div_eq_one hltθ]; norm_num
    · rw [hbc]; dsimp only; rw [cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one hltr]; norm_num
  · refine cellEval_eq_of_near_NW D hV hxc hz ?_ ?_
    · rw [hbc]; dsimp only; rw [cellθMid_eq, cellΔθ_eq, ← hlen,
        two_mul_sub_mid_div_eq_neg_one hltθ]; norm_num
    · rw [hbc]; dsimp only; rw [cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_one hltr]; norm_num
  · refine cellEval_eq_of_near_NE D hV hxc hz ?_ ?_
    · rw [hbc]; dsimp only; rw [cellθMid_eq, cellΔθ_eq, ← hlen,
        two_mul_sub_mid_div_eq_one hltθ]; norm_num
    · rw [hbc]; dsimp only; rw [cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_one hltr]; norm_num

private lemma cellEval_compat_ordered {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ D.maxLevel S₁) (hV₂ : ValidCell δ D.maxLevel S₂)
    (hle : S₁.band < S₂.band ∨ (S₁.band = S₂.band ∧ S₁.row ≤ S₂.row))
    {z : ℂ} (hz₁ : z ∈ cellSet δ S₁) (hz₂ : z ∈ cellSet δ S₂) :
    cellEval δ D.maxLevel D.inDom g₁ xc S₁ z = cellEval δ D.maxLevel D.inDom g₁ xc S₂ z := by
  by_cases heqS : S₁ = S₂
  · rw [heqS]
  rcases hz₁ with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hz₂ with ⟨r₂, hr₂, θ₂, hθ₂, hz_eq⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (cellRBot_pos hV₁) hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le (cellRBot_pos hV₂) hr₂.1
  obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₁_pos hr₂_pos).mp hz_eq
  have hz₁' : polar r₁ θ₁ ∈ cellSet δ S₁ := ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  have hz₂' : polar r₁ θ₁ ∈ cellSet δ S₂ := ⟨r₁, hr₂, θ₂, hθ₂, hz_eq⟩
  have hbc₁ := cellBoxCoords_polar_mem hV₁ hr₁ hθ₁
  have hbc₂ := cellBoxCoords_polar_mem hV₂ hr₂ hθ₂
  have hΔθ₁ := cellΔθ_pos δ S₁
  have hΔθ₂ := cellΔθ_pos δ S₂
  -- Helper for vertical edge equality in the same band and row
  by_cases hbr : S₁.band = S₂.band ∧ S₁.row = S₂.row
  · have hcne : S₁.col ≠ S₂.col := fun hc ↦ heqS (by cases S₁; cases S₂; simp_all)
    have hbd_eq : cellRBot δ S₁ = cellRBot δ S₂ ∧ cellRTop δ S₁ = cellRTop δ S₂ := by
      cases S₁; cases S₂; dsimp only at hbr; rcases hbr with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    have hrm_eq : cellRMid δ S₁ = cellRMid δ S₂ ∧ cellΔr δ S₁ = cellΔr δ S₂ := by
      rw [cellRMid_eq, cellRMid_eq, cellΔr_eq, cellΔr_eq, hbd_eq.1, hbd_eq.2]; exact ⟨rfl, rfl⟩
    have hc₂' : S₂.col < colCount δ S₁.band := by rw [hbr.1]; exact hV₂.2.1
    have hθ₂' : θ₂ ∈ (cellAngInt δ ⟨S₁.band, S₂.row, S₂.col⟩).toIcc := by
      cases S₂; simp_all
    have hend := sameBand_diffCol_endpoints hV₁.2.1 hc₂' hcne hθ₁ hθ₂' hmod
    have hθ_eq_pol : ∀ ρ : ℝ, polar ρ θ₁ = polar ρ θ₂ := fun ρ ↦ by
      rcases hmod with ⟨k, rfl⟩; exact polar_add_int_mul_two_pi ρ θ₂ k
    have hlen₁ := (cellAngInt δ S₁).right_sub_left
    have hlen₂ := (cellAngInt δ S₂).right_sub_left
    rcases hend with ⟨h1R, h2L⟩ | ⟨h1L, h2R⟩
    · have h1R' : θ₁ = (cellAngInt δ S₁).right := h1R
      have h2L' : θ₂ = (cellAngInt δ S₂).left := by cases S₂; simp_all
      have hx₁ : 15 / 16 ≤ (cellBoxCoords δ S₁ (polar r₁ θ₁)).1 := by
        rw [hbc₁]; dsimp only; rw [h1R', cellθMid_eq, cellΔθ_eq, ← hlen₁,
          two_mul_sub_mid_div_eq_one (cellAngInt δ S₁).left_lt_right]; norm_num
      have hx₂ : (cellBoxCoords δ S₂ (polar r₁ θ₁)).1 ≤ -15 / 16 := by
        rw [hz_eq, hbc₂]; dsimp only; rw [h2L', cellθMid_eq, cellΔθ_eq, ← hlen₂,
          two_mul_sub_mid_div_eq_neg_one (cellAngInt δ S₂).left_lt_right]; norm_num
      rw [cellEval_eq_edgeR D hV₁ (hxc S₁) hz₁' hx₁,
        cellEval_eq_edgeL D hV₂ (hxc S₂) hz₂' hx₂,
        cellBoxCoords_snd_add_one_div_two, cellBoxCoords_snd_add_one_div_two,
        hbd_eq.1, hrm_eq.2]
      have he1 : polar (cellRBot δ S₂) (cellAngInt δ S₁).right =
          polar (cellRBot δ S₂) (cellAngInt δ S₂).left := by
        rw [← h1R', ← h2L', hθ_eq_pol]
      have he2 : polar (cellRTop δ S₁) (cellAngInt δ S₁).right =
          polar (cellRTop δ S₂) (cellAngInt δ S₂).left := by
        rw [← h1R', ← h2L', hbd_eq.2, hθ_eq_pol]
      have hem : edgeMidR δ S₁ = edgeMidL δ S₂ := by
        rw [edgeMidR_eq, edgeMidL_eq, ← h1R', ← h2L', hrm_eq.1, hθ_eq_pol]
      rw [he1, he2, hem]
    · have h1L' : θ₁ = (cellAngInt δ S₁).left := h1L
      have h2R' : θ₂ = (cellAngInt δ S₂).right := by cases S₂; simp_all
      have hx₁ : (cellBoxCoords δ S₁ (polar r₁ θ₁)).1 ≤ -15 / 16 := by
        rw [hbc₁]; dsimp only; rw [h1L', cellθMid_eq, cellΔθ_eq, ← hlen₁,
          two_mul_sub_mid_div_eq_neg_one (cellAngInt δ S₁).left_lt_right]; norm_num
      have hx₂ : 15 / 16 ≤ (cellBoxCoords δ S₂ (polar r₁ θ₁)).1 := by
        rw [hz_eq, hbc₂]; dsimp only; rw [h2R', cellθMid_eq, cellΔθ_eq, ← hlen₂,
          two_mul_sub_mid_div_eq_one (cellAngInt δ S₂).left_lt_right]; norm_num
      rw [cellEval_eq_edgeL D hV₁ (hxc S₁) hz₁' hx₁,
        cellEval_eq_edgeR D hV₂ (hxc S₂) hz₂' hx₂,
        cellBoxCoords_snd_add_one_div_two, cellBoxCoords_snd_add_one_div_two,
        hbd_eq.1, hrm_eq.2]
      have he1 : polar (cellRBot δ S₂) (cellAngInt δ S₁).left =
          polar (cellRBot δ S₂) (cellAngInt δ S₂).right := by
        rw [← h1L', ← h2R', hθ_eq_pol]
      have he2 : polar (cellRTop δ S₁) (cellAngInt δ S₁).left =
          polar (cellRTop δ S₂) (cellAngInt δ S₂).right := by
        rw [← h1L', ← h2R', hbd_eq.2, hθ_eq_pol]
      have hem : edgeMidL δ S₁ = edgeMidR δ S₂ := by
        rw [edgeMidL_eq, edgeMidR_eq, ← h1L', ← h2R', hrm_eq.1, hθ_eq_pol]
      rw [he1, he2, hem]
  · -- Strictly lower cell `S₁` vs higher cell `S₂`: must share `r₁ = cellRTop δ S₁ = cellRBot δ S₂`
    have hr_le : cellRTop δ S₁ ≤ cellRBot δ S₂ := by
      rcases hle with hblt | ⟨hbeq, hrle⟩
      · by_cases hb10 : S₁.band = 0
        · have htop1 : cellRTop δ S₁ ≤ 1 / 2 := cellRTop_le_half_of_band_zero hV₁ hb10
          have hb2_ne : S₂.band ≠ 0 := by omega
          have hbot2 : (1 / 2 : ℝ) ≤ cellRBot δ S₂ := by
            have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S₂.band := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ S₂.band := pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
            change (1 / 2 : ℝ) ≤ (if S₂.band = 0 then _ else _)
            simp only [hb2_ne, ↓reduceIte]
            have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
            linarith
          linarith
        · have hb1_ge : 1 ≤ S₁.band := by omega
          have hb2_ne : S₂.band ≠ 0 := by omega
          have htop1 : cellRTop δ S₁ ≤ 1 - 1 / (2 : ℝ) ^ (S₁.band + 1) := by
            have hsub := cellSet_subset_parentCoarse hV₁ hb1_ge
            have hmem : polar (cellRTop δ S₁) (cellθMid δ S₁) ∈ cellSet δ S₁ :=
              edgeMidT_mem_cellSet δ S₁
            have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S₁)) (hsub hmem)
            rw [mem_closedBall_zero_iff,
              norm_polar ((cellRBot_pos hV₁).trans (cellRBot_lt_cellRTop δ S₁)).le] at hnorm
            exact hnorm
          have hbot2 : 1 - 1 / (2 : ℝ) ^ S₂.band ≤ cellRBot δ S₂ := by
            change _ ≤ (if S₂.band = 0 then _ else _)
            simp only [hb2_ne, ↓reduceIte]
            have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
            linarith
          have hpow : (2 : ℝ) ^ (S₁.band + 1) ≤ (2 : ℝ) ^ S₂.band :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / (2 : ℝ) ^ (S₁.band + 1) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
          linarith
      · have hrlt : S₁.row < S₂.row := by omega
        have hleR : ((S₁.row + 1 : ℕ) : ℝ) ≤ (S₂.row : ℝ) := by exact_mod_cast hrlt
        by_cases hb0 : S₁.band = 0
        · have hb20 : S₂.band = 0 := by omega
          change (if S₁.band = 0 then _ else _) ≤ (if S₂.band = 0 then _ else _)
          simp only [hb0, hb20, ↓reduceIte]
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          exact div_le_div_of_nonneg_right hleR (by positivity)
        · have hb20 : S₂.band ≠ 0 := by omega
          change (if S₁.band = 0 then _ else _) ≤ (if S₂.band = 0 then _ else _)
          simp only [hb20, ↓reduceIte, hbeq]
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have hdiv := div_le_div_of_nonneg_right hleR
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ))
          linarith
    have hr1_top : r₁ = cellRTop δ S₁ := by linarith [hr₁.2, hr₂.1]
    have hr1_bot : r₁ = cellRBot δ S₂ := by linarith [hr₁.2, hr₂.1]
    have hy₁ : 15 / 16 ≤ (cellBoxCoords δ S₁ (polar r₁ θ₁)).2 := by
      rw [hbc₁]; dsimp only; rw [hr1_top, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_one (cellRBot_lt_cellRTop δ S₁)]; norm_num
    have hy₂ : (cellBoxCoords δ S₂ (polar r₁ θ₁)).2 ≤ -15 / 16 := by
      rw [hz_eq, hbc₂]; dsimp only; rw [hr1_bot, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one (cellRBot_lt_cellRTop δ S₂)]; norm_num
    -- Check whether S₁ has split top edge
    by_cases hsp : cellSplitTop δ D.maxLevel S₁ = true
    · -- S₁ has `1 ≤ S₁.band < K₀` and `S₁.row = refN δ - 1`, so `S₂.band = S₁.band + 1`
      have hsp_p : 1 ≤ S₁.band ∧ S₁.band < D.maxLevel ∧ S₁.row = refN δ - 1 :=
        of_decide_eq_true hsp
      have hb1_ne : S₁.band ≠ 0 := by omega
      have hb2_eq : S₂.band = S₁.band + 1 := by
        have htop1 : cellRTop δ S₁ = 1 - 1 / (2 : ℝ) ^ (S₁.band + 1) := by
          change (if S₁.band = 0 then _ else _) = _
          simp only [hb1_ne, ↓reduceIte, hsp_p.2.2, Nat.sub_add_cancel (refN_pos δ)]
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have h2 : (2 : ℝ) ^ S₁.band ≠ 0 := by positivity
          rw [pow_succ]; field_simp [hN.ne', h2]; ring
        have hgt : S₁.band < S₂.band := by
          rcases hle with h | ⟨hbeq, hrle⟩
          · exact h
          · exfalso
            have hrow2 : S₂.row < refN δ := by
              have := hV₂.2.2; simp only [← hbeq, hb1_ne, ↓reduceIte] at this; exact this
            omega
        by_contra hne
        have hge2 : S₁.band + 2 ≤ S₂.band := by omega
        have hb2_ne : S₂.band ≠ 0 := by omega
        have hbot2 : 1 - 1 / (2 : ℝ) ^ S₂.band ≤ cellRBot δ S₂ := by
          change _ ≤ (if S₂.band = 0 then _ else _)
          simp only [hb2_ne, ↓reduceIte]
          have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
          linarith
        have hpow : (2 : ℝ) ^ (S₁.band + 1) < (2 : ℝ) ^ S₂.band :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        have hdiv : 1 / (2 : ℝ) ^ S₂.band < 1 / (2 : ℝ) ^ (S₁.band + 1) :=
          div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
        linarith
      -- Split on whether `S₂.col` is `2 * S₁.col`, `2 * S₁.col + 1`, or neither
      have hc₂' : S₂.col < colCount δ (S₁.band + 1) := by rw [← hb2_eq]; exact hV₂.2.1
      have hθ₂' : θ₂ ∈ (cellAngInt δ ⟨S₁.band + 1, S₂.row, S₂.col⟩).toIcc := by
        cases S₂; simp_all
      have hlen1_eq : cellΔθ δ S₁ = 2 * cellΔθ δ S₂ := by
        change 2 * π / (2 : ℝ) ^ colExp δ S₁.band = 2 * (2 * π / (2 : ℝ) ^ colExp δ S₂.band)
        have hexp : colExp δ S₂.band = colExp δ S₁.band + 1 := by
          change (if S₂.band = 0 then _ else _) = (if S₁.band = 0 then _ else _) + 1
          simp only [hb1_ne, hb2_eq, Nat.succ_ne_zero, ↓reduceIte]; omega
        rw [hexp, pow_succ]; ring
      by_cases hcL : S₂.col = 2 * S₁.col
      · -- Left child
        have hL_eq : (cellAngInt δ S₂).left = (cellAngInt δ S₁).left := by
          change ((S₂.col : ℤ) : ℝ) * cellΔθ δ S₂ = ((S₁.col : ℤ) : ℝ) * cellΔθ δ S₁
          rw [hcL, hlen1_eq]; push_cast; ring
        have hR_eq : (cellAngInt δ S₂).right = cellθMid δ S₁ := by
          have hlen1 := (cellAngInt δ S₁).right_sub_left
          have hlen2 := (cellAngInt δ S₂).right_sub_left
          rw [cellθMid_eq]; change (cellAngInt δ S₁).right - (cellAngInt δ S₁).left = cellΔθ δ S₁
            at hlen1
          change (cellAngInt δ S₂).right - (cellAngInt δ S₂).left = cellΔθ δ S₂ at hlen2
          linarith
        have hθ_eq : θ₁ = θ₂ := by
          obtain ⟨k, hk⟩ := hmod
          have hsub1 : (cellAngInt δ S₁).left ≤ θ₁ ∧ θ₁ ≤ (cellAngInt δ S₁).right := hθ₁
          have hsub2 : (cellAngInt δ S₁).left ≤ θ₂ ∧ θ₂ ≤ (cellAngInt δ S₁).right := by
            have := (cellθMid_mem_Ioo δ S₁).2
            exact ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
          have hdiff : |θ₁ - θ₂| ≤ π / 4 := by
            have hlen := (cellAngInt δ S₁).right_sub_left
            have hle4 := cellΔθ_le_pi_div_4 δ S₁
            rw [cellΔθ_eq] at hle4
            rw [abs_le]; constructor <;> linarith
          have hk0 : k = 0 := by
            have h1 : |(k : ℝ)| * (2 * π) ≤ π / 4 := by
              have : (k : ℝ) * (2 * π) = θ₁ - θ₂ := by linarith
              rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, this]; exact hdiff
            have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
            have hkZ : |k| < 1 := by
              have : ((|k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
              exact_mod_cast this
            have := abs_lt.mp hkZ; omega
          simpa [hk0] using hk
        subst hθ_eq
        have hmid_eq : edgeMidTL δ S₁ = edgeMidB δ S₂ := by
          rw [edgeMidTL_eq, edgeMidB_eq, hr1_top.symm.trans hr1_bot,
            cellθMid_eq (S := S₂), hL_eq, hR_eq]
        by_cases hx0 : (cellBoxCoords δ S₁ (polar r₁ θ₁)).1 < 0
        · rw [cellEval_eq_edgeT D hV₁ (hxc S₁) hz₁' hy₁]
          simp only [hsp, hx0, ↓reduceIte]
          rw [cellEval_eq_edgeB D hV₂ (hxc S₂) hz₂' hy₂,
            hr1_top.symm.trans hr1_bot, hL_eq, hR_eq, hmid_eq]
          congr 1
          rw [hbc₁, hz_eq, hbc₂]; dsimp only
          have hlen2 : (cellAngInt δ S₂).right - (cellAngInt δ S₂).left = cellΔθ δ S₂ :=
            (cellAngInt δ S₂).right_sub_left
          rw [cellθMid_eq (S := S₂), ← hR_eq, hlen1_eq]
          field_simp [hΔθ₂.ne']; linarith
        · have hθ_mid : θ₁ = cellθMid δ S₁ := by
            rw [hbc₁] at hx0; dsimp only at hx0; push Not at hx0
            have hge : cellθMid δ S₁ ≤ θ₁ := by
              have hpos := (div_nonneg_iff.mp hx0).resolve_right (fun h ↦ by linarith [h.2, hΔθ₁])
              linarith [hpos.1]
            linarith [hθ₂.2]
          have hx1_0 : |(cellBoxCoords δ S₁ (polar r₁ θ₁)).1| ≤ 1 / 4 := by
            rw [hbc₁]; dsimp only; rw [hθ_mid]; simp
          rw [cellEval_eq_of_near_TM D hV₁ (hxc S₁) hsp hz₁' hx1_0 hy₁,
            ← hr1_top, ← hθ_mid]
          exact (cellEval_eq_at_endpoint D hV₂ (hxc S₂)
            (Or.inl hr1_bot) (Or.inr (hθ_mid.trans hR_eq.symm))).symm
      · by_cases hcR : S₂.col = 2 * S₁.col + 1
        · -- Right child
          have hL_eq : (cellAngInt δ S₂).left = cellθMid δ S₁ := by
            have hlen1 := (cellAngInt δ S₁).right_sub_left
            change ((S₂.col : ℤ) : ℝ) * cellΔθ δ S₂ =
              (((S₁.col : ℤ) : ℝ) * cellΔθ δ S₁ + (((S₁.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S₁) / 2
            rw [hcR, hlen1_eq]; push_cast; ring
          have hR_eq : (cellAngInt δ S₂).right = (cellAngInt δ S₁).right := by
            change (((S₂.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S₂ =
              (((S₁.col : ℤ) + 1 : ℤ) : ℝ) * cellΔθ δ S₁
            rw [hcR, hlen1_eq]; push_cast; ring
          have hθ_eq : θ₁ = θ₂ := by
            obtain ⟨k, hk⟩ := hmod
            have hsub2 : (cellAngInt δ S₁).left ≤ θ₂ ∧ θ₂ ≤ (cellAngInt δ S₁).right := by
              have := (cellθMid_mem_Ioo δ S₁).1
              exact ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
            have hdiff : |θ₁ - θ₂| ≤ π / 4 := by
              have hlen := (cellAngInt δ S₁).right_sub_left
              have hle4 := cellΔθ_le_pi_div_4 δ S₁
              rw [cellΔθ_eq] at hle4
              rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2]
            have hk0 : k = 0 := by
              have h1 : |(k : ℝ)| * (2 * π) ≤ π / 4 := by
                have : (k : ℝ) * (2 * π) = θ₁ - θ₂ := by linarith
                rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, this]; exact hdiff
              have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
              have hkZ : |k| < 1 := by
                have : ((|k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
                exact_mod_cast this
              have := abs_lt.mp hkZ; omega
            simpa [hk0] using hk
          subst hθ_eq
          have hmid_eq : edgeMidTR δ S₁ = edgeMidB δ S₂ := by
            rw [edgeMidTR_eq, edgeMidB_eq, hr1_top.symm.trans hr1_bot,
              cellθMid_eq (S := S₂), hL_eq, hR_eq]
          have hx0 : ¬ (cellBoxCoords δ S₁ (polar r₁ θ₁)).1 < 0 := by
            rw [hbc₁]; dsimp only; push Not
            exact div_nonneg (by linarith [hθ₂.1]) hΔθ₁.le
          rw [cellEval_eq_edgeT D hV₁ (hxc S₁) hz₁' hy₁]
          simp only [hsp, hx0, ↓reduceIte]
          rw [cellEval_eq_edgeB D hV₂ (hxc S₂) hz₂' hy₂,
            hr1_top.symm.trans hr1_bot, hL_eq, hR_eq, hmid_eq]
          congr 1
          rw [hbc₁, hz_eq, hbc₂]; dsimp only
          have hlen2 : (cellAngInt δ S₂).right - (cellAngInt δ S₂).left = cellΔθ δ S₂ :=
            (cellAngInt δ S₂).right_sub_left
          rw [cellθMid_eq (S := S₂), ← hL_eq, hlen1_eq]
          field_simp [hΔθ₂.ne']; linarith
        · -- Disjoint columns across parent-child transition: meet only at shared corner
          have hend := parentChild_diffCol_endpoints hsp_p.1 hV₁.2.1 hc₂' hcL hcR hθ₁ hθ₂' hmod
          rcases hend with ⟨h1R, h2L⟩ | ⟨h1L, h2R⟩
          · have h2L' : θ₂ = (cellAngInt δ S₂).left := by cases S₂; simp_all
            rw [cellEval_eq_at_endpoint D hV₁ (hxc S₁) (Or.inr hr1_top) (Or.inr h1R),
              hz_eq, cellEval_eq_at_endpoint D hV₂ (hxc S₂) (Or.inl hr1_bot) (Or.inl h2L'),
              ← hz_eq]
          · have h2R' : θ₂ = (cellAngInt δ S₂).right := by cases S₂; simp_all
            rw [cellEval_eq_at_endpoint D hV₁ (hxc S₁) (Or.inr hr1_top) (Or.inl h1L),
              hz_eq, cellEval_eq_at_endpoint D hV₂ (hxc S₂) (Or.inl hr1_bot) (Or.inr h2R'),
              ← hz_eq]
    · -- Unsplit top edge (`same band` OR `band 0 ↔ band 1`): identical angular grid!
      have hsp_f : cellSplitTop δ D.maxLevel S₁ = false := Bool.eq_false_iff.mpr hsp
      have hexp_eq : colExp δ S₁.band = colExp δ S₂.band := by
        rcases hle with hblt | ⟨hbeq, _⟩
        · have hb10 : S₁.band = 0 := by
            by_contra hb1_ne
            have hb1_ge : 1 ≤ S₁.band := by omega
            have hb1_lt : S₁.band < D.maxLevel := lt_of_lt_of_le hblt hV₂.1
            have hrow_ne : S₁.row ≠ refN δ - 1 := fun hreq ↦ by
              have : cellSplitTop δ D.maxLevel S₁ = true :=
                decide_eq_true ⟨hb1_ge, hb1_lt, hreq⟩
              rw [hsp_f] at this; exact Bool.noConfusion this
            have hrow_lt : S₁.row + 1 < refN δ := by
              have := hV₁.2.2; simp only [hb1_ne, ↓reduceIte] at this; omega
            have htop1 : cellRTop δ S₁ < 1 - 1 / (2 : ℝ) ^ (S₁.band + 1) := by
              change (if S₁.band = 0 then _ else _) < _
              simp only [hb1_ne, ↓reduceIte]
              have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
              have hltR : ((S₁.row + 1 : ℕ) : ℝ) < (refN δ : ℝ) := by exact_mod_cast hrow_lt
              have hdiv : ((S₁.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S₁.band + 1) * (refN δ : ℝ)) <
                  1 / (2 : ℝ) ^ (S₁.band + 1) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                have : 0 < (2 : ℝ) ^ (S₁.band + 1) := by positivity
                nlinarith
              have hpow : 1 / (2 : ℝ) ^ S₁.band = 2 * (1 / (2 : ℝ) ^ (S₁.band + 1)) := by
                rw [pow_succ]; ring
              linarith
            have hb2_ne : S₂.band ≠ 0 := by omega
            have hbot2 : 1 - 1 / (2 : ℝ) ^ S₂.band ≤ cellRBot δ S₂ := by
              change _ ≤ (if S₂.band = 0 then _ else _)
              simp only [hb2_ne, ↓reduceIte]
              have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
              linarith
            have hpow : (2 : ℝ) ^ (S₁.band + 1) ≤ (2 : ℝ) ^ S₂.band :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / (2 : ℝ) ^ (S₁.band + 1) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
            linarith
          have hb21 : S₂.band = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ S₂.band := by omega
            have hb2_ne : S₂.band ≠ 0 := by omega
            have htop1 : cellRTop δ S₁ ≤ 1 / 2 := cellRTop_le_half_of_band_zero hV₁ hb10
            have hbot2 : (3 / 4 : ℝ) ≤ cellRBot δ S₂ := by
              have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ S₂.band := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ S₂.band := pow_le_pow_right₀ (by norm_num) hge2
              have hdiv : 1 / (2 : ℝ) ^ S₂.band ≤ 1 / 4 :=
                div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
              change _ ≤ (if S₂.band = 0 then _ else _)
              simp only [hb2_ne, ↓reduceIte]
              have : 0 ≤ (S₂.row : ℝ) / ((2 : ℝ) ^ (S₂.band + 1) * (refN δ : ℝ)) := by positivity
              linarith
            linarith
          change (if S₁.band = 0 then _ else _) = (if S₂.band = 0 then _ else _)
          simp only [hb10, hb21, ↓reduceIte, one_ne_zero]; omega
        · rw [hbeq]
      have hcc_eq : colCount δ S₁.band = colCount δ S₂.band := by
        rw [colCount_eq_two_pow, colCount_eq_two_pow, hexp_eq]
      have hang_eq : ∀ c, cellAngInt δ ⟨S₁.band, S₁.row, c⟩ = cellAngInt δ ⟨S₂.band, S₂.row, c⟩ :=
        fun c ↦ by
          change DyadicInt.mk (colExp δ S₁.band) _ = DyadicInt.mk (colExp δ S₂.band) _
          rw [hexp_eq]
      by_cases hceq : S₁.col = S₂.col
      · have hAI : cellAngInt δ S₁ = cellAngInt δ S₂ := by
          have h1 : S₁ = ⟨S₁.band, S₁.row, S₁.col⟩ := rfl
          have h2 : S₂ = ⟨S₂.band, S₂.row, S₂.col⟩ := rfl
          rw [h1, h2, hceq]; exact hang_eq S₂.col
        have hθM : cellθMid δ S₁ = cellθMid δ S₂ := by rw [cellθMid_eq, cellθMid_eq, hAI]
        have hΔθ : cellΔθ δ S₁ = cellΔθ δ S₂ := by rw [cellΔθ_eq, cellΔθ_eq, hAI]
        have hmid : edgeMidT δ S₁ = edgeMidB δ S₂ := by
          rw [edgeMidT_eq, edgeMidB_eq, hr1_top.symm.trans hr1_bot, hθM]
        rw [cellEval_eq_edgeT D hV₁ (hxc S₁) hz₁' hy₁]
        simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
        rw [cellEval_eq_edgeB D hV₂ (hxc S₂) hz₂' hy₂,
          hr1_top.symm.trans hr1_bot, hAI, hmid,
          cellBoxCoords_fst_add_one_div_two, cellBoxCoords_fst_add_one_div_two,
          hθM, hAI, hΔθ]
      · have hc₂' : S₂.col < colCount δ S₁.band := by rw [hcc_eq]; exact hV₂.2.1
        have hθ₂' : θ₂ ∈ (cellAngInt δ ⟨S₁.band, S₁.row, S₂.col⟩).toIcc := by
          rw [hang_eq S₂.col]; exact hθ₂
        have hend := sameBand_diffCol_endpoints hV₁.2.1 hc₂' hceq hθ₁ hθ₂' hmod
        rcases hend with ⟨h1R, h2L⟩ | ⟨h1L, h2R⟩
        · have h2L' : θ₂ = (cellAngInt δ S₂).left := by rw [← hang_eq S₂.col]; exact h2L
          rw [cellEval_eq_at_endpoint D hV₁ (hxc S₁) (Or.inr hr1_top) (Or.inr h1R),
            hz_eq, cellEval_eq_at_endpoint D hV₂ (hxc S₂) (Or.inl hr1_bot) (Or.inl h2L'),
            ← hz_eq]
        · have h2R' : θ₂ = (cellAngInt δ S₂).right := by rw [← hang_eq S₂.col]; exact h2R
          rw [cellEval_eq_at_endpoint D hV₁ (hxc S₁) (Or.inr hr1_top) (Or.inl h1L),
            hz_eq, cellEval_eq_at_endpoint D hV₂ (hxc S₂) (Or.inl hr1_bot) (Or.inr h2R'),
            ← hz_eq]

/-- Pairwise compatibility of `cellEval` across any two touching valid cells. -/
lemma cellEval_compat {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S₁ S₂ : RefCell}
    (hV₁ : ValidCell δ D.maxLevel S₁) (hV₂ : ValidCell δ D.maxLevel S₂)
    {z : ℂ} (hz₁ : z ∈ cellSet δ S₁) (hz₂ : z ∈ cellSet δ S₂) :
    cellEval δ D.maxLevel D.inDom g₁ xc S₁ z = cellEval δ D.maxLevel D.inDom g₁ xc S₂ z := by
  by_cases h : S₁.band < S₂.band ∨ (S₁.band = S₂.band ∧ S₁.row ≤ S₂.row)
  · exact cellEval_compat_ordered D hxc hV₁ hV₂ h hz₁ hz₂
  · have h2 : S₂.band < S₁.band ∨ (S₂.band = S₁.band ∧ S₂.row ≤ S₁.row) := by omega
    exact (cellEval_compat_ordered D hxc hV₂ hV₁ h2 hz₂ hz₁).symm

/-- Pairwise compatibility of `topStripEval` across two adjacent top extruded sub-columns. -/
lemma topStripEval_compat {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < colCount δ D.maxLevel) (hc₂ : c₂ < colCount δ D.maxLevel)
    {z : ℂ} (hz₁ : z ∈ topStripSet δ D.maxLevel D.sigma c₁)
    (hz₂ : z ∈ topStripSet δ D.maxLevel D.sigma c₂) :
    topStripEval δ D.maxLevel D.inDom g₁ c₁ z = topStripEval δ D.maxLevel D.inDom g₁ c₂ z := by
  by_cases hceq : c₁ = c₂
  · rw [hceq]
  set K₀ := D.maxLevel
  set S₁ : RefCell := ⟨K₀, refN δ - 1, c₁⟩
  set S₂ : RefCell := ⟨K₀, refN δ - 1, c₂⟩
  rcases hz₁ with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hz₂ with ⟨r₂, hr₂, θ₂, hθ₂, hz_eq⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₂.1
  obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₁_pos hr₂_pos).mp hz_eq
  have hend := sameBand_diffCol_endpoints hc₁ hc₂ hceq hθ₁ hθ₂ hmod
  have hθ_eq_pol : ∀ ρ : ℝ, polar ρ θ₁ = polar ρ θ₂ := fun ρ ↦ by
    rcases hmod with ⟨k, rfl⟩; exact polar_add_int_mul_two_pi ρ θ₂ k
  have hrt₁ : cellRTop δ S₁ = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
  have hrt₂ : cellRTop δ S₂ = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
  have hz₁' : polar r₁ θ₁ ∈ topStripSet δ K₀ D.sigma c₁ := ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  have hz₂' : polar r₁ θ₁ ∈ topStripSet δ K₀ D.sigma c₂ := ⟨r₁, hr₂, θ₂, hθ₂, hz_eq⟩
  have hmid₁ : edgeMidT δ S₁ ∈ topStripSet δ K₀ D.sigma c₁ :=
    ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩, cellθMid δ S₁,
      ⟨(cellθMid_mem_Ioo δ S₁).1.le, (cellθMid_mem_Ioo δ S₁).2.le⟩, by rw [edgeMidT_eq, hrt₁]⟩
  have hmid₂ : edgeMidT δ S₂ ∈ topStripSet δ K₀ D.sigma c₂ :=
    ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩, cellθMid δ S₂,
      ⟨(cellθMid_mem_Ioo δ S₂).1.le, (cellθMid_mem_Ioo δ S₂).2.le⟩, by rw [edgeMidT_eq, hrt₂]⟩
  have hwrap : ∀ (S : RefCell) {θ : ℝ}, θ ∈ (cellAngInt δ S).toIcc →
      polarWrap (cellθMid δ S) (Complex.arg (polar r₁ θ)) = θ := by
    intro S θ hθ
    have hθ_lt : |θ - cellθMid δ S| < π := by
      have hlen := (cellAngInt δ S).right_sub_left
      have hle : |θ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
        rw [cellθMid_eq, cellΔθ_eq]; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
    have hbc := boxCoords_polar (rMid := 0) (Δr := 1) (θMid := cellθMid δ S)
      (Δθ := cellΔθ δ S) hr₁_pos hθ_lt
    have h1 := congrArg Prod.fst hbc
    change 2 * (polarWrap (cellθMid δ S) (Complex.arg (polar r₁ θ)) - cellθMid δ S) / cellΔθ δ S =
      2 * (θ - cellθMid δ S) / cellΔθ δ S at h1
    have hΔ := (cellΔθ_pos δ S).ne'
    field_simp [hΔ] at h1; linarith
  have htop_end : ∀ (c : ℕ) (hc : c < colCount δ K₀) {θ : ℝ}
      (hθ : θ ∈ (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).toIcc)
      (he : θ = (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).left ∨
        θ = (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).right),
      polar r₁ θ ∈ topStripSet δ K₀ D.sigma c →
      topStripEval δ K₀ D.inDom g₁ c (polar r₁ θ) =
        if vLabel δ K₀ D.inDom (polar (rTopGrid K₀) θ) then 1 else g₁ (polar r₁ θ) := by
    intro c hc θ hθ he hmem
    set S : RefCell := ⟨K₀, refN δ - 1, c⟩
    have hrt : cellRTop δ S = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
    have hmid : edgeMidT δ S ∈ topStripSet δ K₀ D.sigma c :=
      ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩, cellθMid δ S,
        ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩, by rw [edgeMidT_eq, hrt]⟩
    rw [topStripEval_eq]
    dsimp only
    rw [hrt, hwrap S hθ]
    rcases he with rfl | rfl
    · refine edgeInterp_of_le_quarter _ _
        (by dsimp only [S]; rw [sub_self, zero_div]; norm_num) fun hl1 hl2 ↦ ?_
      have hmix : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left) ≠
          vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).right) := by
        rw [hl1, hl2]; decide
      exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
          (norm_ge_of_topStrip_mixed D hc hmix hmid).1),
        norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
          (norm_ge_of_topStrip_mixed D hc hmix hmem).1)⟩
    · have ht1 : ((cellAngInt δ S).right - (cellAngInt δ S).left) / cellΔθ δ S = 1 := by
        rw [(cellAngInt δ S).right_sub_left]; exact div_self (cellΔθ_pos δ S).ne'
      refine edgeInterp_of_three_quarters_le _ _ (by linarith) fun hl1 hl2 ↦ ?_
      have hmix : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left) ≠
          vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).right) := by
        rw [hl1, hl2]; decide
      exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
          (norm_ge_of_topStrip_mixed D hc hmix hmid).1),
        norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ])
          (norm_ge_of_topStrip_mixed D hc hmix hmem).1)⟩
  rcases hend with ⟨h1R, h2L⟩ | ⟨h1L, h2R⟩
  · rw [htop_end c₁ hc₁ hθ₁ (Or.inr h1R) hz₁', hz_eq,
      htop_end c₂ hc₂ hθ₂ (Or.inl h2L) (by rw [← hz_eq]; exact hz₂'), ← hz_eq, hθ_eq_pol]
  · rw [htop_end c₁ hc₁ hθ₁ (Or.inl h1L) hz₁', hz_eq,
      htop_end c₂ hc₂ hθ₂ (Or.inr h2R) (by rw [← hz_eq]; exact hz₂'), ← hz_eq, hθ_eq_pol]

/-- Compatibility between a valid refined cell and a top extruded sub-column along `rTopGrid`. -/
lemma cell_topStrip_compat {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell} {c : ℕ}
    (hV : ValidCell δ D.maxLevel S) (hc : c < colCount δ D.maxLevel)
    {z : ℂ} (hzS : z ∈ cellSet δ S) (hzT : z ∈ topStripSet δ D.maxLevel D.sigma c) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z = topStripEval δ D.maxLevel D.inDom g₁ c z := by
  set K₀ := D.maxLevel
  have hK : 1 ≤ K₀ := D.hmaxLevel
  have hb0 : K₀ ≠ 0 := by omega
  set S_top : RefCell := ⟨K₀, refN δ - 1, c⟩
  have hV_top : ValidCell δ K₀ S_top :=
    ⟨le_rfl, hc, by
      dsimp only [S_top]; simp only [hb0, ↓reduceIte]
      exact Nat.sub_lt (refN_pos δ) zero_lt_one⟩
  have hrt : cellRTop δ S_top = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid hK
  rcases hzS with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hzT with ⟨r₂, hr₂, θ₂, hθ₂, hz_eq⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (cellRBot_pos hV) hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₂.1
  obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₁_pos hr₂_pos).mp hz_eq
  have hr_eq : r₁ = rTopGrid K₀ := le_antisymm (hr₁.2.trans (cellRTop_le_rTopGrid hV)) hr₂.1
  have hz_in_top : polar r₁ θ₁ ∈ cellSet δ S_top :=
    ⟨r₁, ⟨by linarith [cellRBot_lt_cellRTop δ S_top], by linarith⟩, θ₂, hθ₂, hz_eq⟩
  rw [cellEval_compat D hxc hV hV_top ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩ hz_in_top]
  have hy : 15 / 16 ≤ (cellBoxCoords δ S_top (polar r₁ θ₁)).2 := by
    rw [hz_eq, cellBoxCoords_polar_mem hV_top
      ⟨by linarith [cellRBot_lt_cellRTop δ S_top], by linarith⟩ hθ₂]
    dsimp only; rw [hr_eq, ← hrt, cellRMid_eq, cellΔr_eq,
      two_mul_sub_mid_div_eq_one (cellRBot_lt_cellRTop δ S_top)]
    norm_num
  have hsp : cellSplitTop δ D.maxLevel S_top = false := cellSplitTop_of_band_eq rfl
  rw [cellEval_eq_edgeT D hV_top (hxc S_top) hz_in_top hy]
  simp only [hsp, Bool.false_eq_true, ↓reduceIte, cellBoxCoords_fst_add_one_div_two]
  rfl

/-- `rawSkeleton` equals `if D.coreIn then 1 else g₁ z` on the closed core disk. -/
lemma rawSkeleton_eq_core {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc : RefCell → ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (rMin δ)) :
    rawSkeleton D xc z = if @decide D.coreIn (Classical.propDecidable _) then 1 else g₁ z := by
  exact rawSkeleton_eq_core_raw D xc (mem_closedBall_zero_iff.mp hz)

/-- `rawSkeleton` equals `cellEval S z` on the entire closed cell `cellSet δ S`. -/
lemma rawSkeleton_eq_cellEval {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) {z : ℂ} (hz : z ∈ cellSet δ S) :
    rawSkeleton D xc z = cellEval δ D.maxLevel D.inDom g₁ xc S z := by
  by_cases hcore : ‖z‖ ≤ rMin δ
  · rw [rawSkeleton_eq_core_raw D xc hcore]
    rcases hz with ⟨r, hr, θ, hθ, rfl⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (cellRBot_pos hV) hr.1
    rw [norm_polar hr_pos.le] at hcore
    have hr_eq : r = rMin δ := le_antisymm hcore ((cellRBot_ge_rMin hV).trans hr.1)
    have hr_bot : r = cellRBot δ S := le_antisymm (by linarith [cellRBot_ge_rMin hV]) hr.1
    have hb0 : S.band = 0 := by
      by_contra hne
      have h12 : (1 / 2 : ℝ) ≤ cellRBot δ S := by
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S.band := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ S.band := pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv : 1 / (2 : ℝ) ^ S.band ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
        change (1 / 2 : ℝ) ≤ (if S.band = 0 then _ else _)
        simp only [hne, ↓reduceIte]
        have : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
        linarith
      linarith [rMin_le_inv32 δ]
    have hr2 : S.row = 2 := by
      have hge2 : 2 ≤ S.row := by
        have := hV.2.2; simp only [hb0, ↓reduceIte] at this; exact this.1
      by_contra hne2
      have hge3 : (3 : ℝ) ≤ (S.row : ℝ) := by exact_mod_cast (show 3 ≤ S.row by omega)
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have hbot : (S.row : ℝ) / (4 * (refN δ : ℝ)) = 1 / (2 * (refN δ : ℝ)) := by
        have h1 : cellRBot δ S = rMin δ := by linarith
        change (if S.band = 0 then (S.row : ℝ) / (4 * (refN δ : ℝ)) else _) =
          1 / (2 * (refN δ : ℝ)) at h1
        simpa only [hb0, ↓reduceIte] using h1
      rw [div_eq_div_iff (by positivity) (by positivity)] at hbot; nlinarith
    have hy : (cellBoxCoords δ S (polar r θ)).2 ≤ -15 / 16 := by
      rw [cellBoxCoords_polar_mem hV hr hθ]; dsimp only; rw [hr_bot, cellRMid_eq, cellΔr_eq,
        two_mul_sub_mid_div_eq_neg_one (cellRBot_lt_cellRTop δ S)]
      norm_num
    exact (cellEval_eq_core_of_inner_collar D hV (hxc S) hb0 hr2
      ⟨r, hr, θ, hθ, rfl⟩ hy).symm
  · have hex : ∃ S', ValidCell δ D.maxLevel S' ∧ z ∈ cellSet δ S' := ⟨S, hV, hz⟩
    rw [rawSkeleton_eq_choose_cell D xc hcore hex]
    exact cellEval_compat D hxc (Classical.choose_spec hex).1 hV (Classical.choose_spec hex).2 hz

/-- `rawSkeleton` equals `topStripEval c z` on the entire closed top strip `topStripSet`. -/
lemma rawSkeleton_eq_topStripEval {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {c : ℕ}
    (hc : c < colCount δ D.maxLevel) {z : ℂ} (hz : z ∈ topStripSet δ D.maxLevel D.sigma c) :
    rawSkeleton D xc z = topStripEval δ D.maxLevel D.inDom g₁ c z := by
  have hz_gt : ¬ ‖z‖ ≤ rMin δ := by
    rcases hz with ⟨r, hr, θ, _, rfl⟩
    rw [norm_polar ((rTopGrid_pos D.maxLevel).le.trans hr.1)]
    linarith [rMin_le_inv32 δ, rTopGrid_ge_three_quarters D.hmaxLevel, hr.1]
  by_cases hC : ∃ S, ValidCell δ D.maxLevel S ∧ z ∈ cellSet δ S
  · rw [rawSkeleton_eq_choose_cell D xc hz_gt hC]
    exact cell_topStrip_compat D hxc (Classical.choose_spec hC).1 hc
      (Classical.choose_spec hC).2 hz
  · have hT : ∃ c', c' < colCount δ D.maxLevel ∧ z ∈ topStripSet δ D.maxLevel D.sigma c' :=
      ⟨c, hc, hz⟩
    rw [rawSkeleton_eq_choose_top D xc hz_gt hC hT]
    exact topStripEval_compat D (Classical.choose_spec hT).1 hc (Classical.choose_spec hT).2 hz

/-- Amplitude bounds for `rawSkeleton`: lower bound `(15/16) * epsLo δ` on `ball 0 (1 + D.sigma)`
away from `punctureDisk`, and upper bound `≤ 1` on `ball 0 1` away from `punctureDisk`. -/
lemma norm_rawSkeleton_bounds {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 + D.sigma))
    (hpunc : ∀ S ∈ bdyCells δ D.maxLevel D.inDom, z ∉ punctureDisk δ xc S) :
    (15 / 16) * epsLo δ ≤ ‖rawSkeleton D xc z‖ ∧
    (z ∈ ball (0 : ℂ) 1 → ‖rawSkeleton D xc z‖ ≤ 1) := by
  have hc₀_pos : 0 < (15 / 16 : ℝ) * epsLo δ := by linarith [epsLo_pos δ]
  have hc₀_le1 : (15 / 16 : ℝ) * epsLo δ ≤ 1 := by linarith [epsLo_le_inv64 hδ0 hδ1]
  rcases mem_grid_cover D.hmaxLevel (ball_subset_closedBall hz) with
    hcore | ⟨S, hV, hzS⟩ | ⟨c, hc, hzT⟩
  · rw [rawSkeleton_eq_core D xc hcore]
    by_cases hci : D.coreIn
    · simp only [@decide_eq_true _ (Classical.propDecidable _) hci, ↓reduceIte, norm_one]
      exact ⟨hc₀_le1, fun _ ↦ le_rfl⟩
    · simp only [@decide_eq_false _ (Classical.propDecidable _) hci, Bool.false_eq_true, ↓reduceIte]
      have hge := (D.hcore_bd z hcore).2 hci
      exact ⟨by linarith [epsLo_pos δ], fun hz1 ↦ hg₁_bd z (ball_subset_closedBall hz1)⟩
  · rw [rawSkeleton_eq_cellEval D hxc hV hzS]
    by_cases hin : D.inDom S
    · by_cases hB : IsBdyCell δ D.maxLevel D.inDom S
      · rw [cellEval_eq_of_bdy hB]
        have hζ_ne : frameZeta (xc S) (cellBoxCoords δ S z) ≠ 0 := by
          intro h0
          apply hpunc S (mem_bdyCells_iff.mpr hB)
          exact ⟨hzS, by rw [h0, norm_zero]; norm_num⟩
        have hg_lo := norm_ge_of_bdyCell D hB hzS
        have hg_hi : ‖g₁ z‖ ≤ 1 :=
          hg₁_bd z (ball_subset_closedBall (cellSet_subset_ball_one hV hzS))
        have hC_ne : g₁ (cellCenter δ S) ≠ 0 :=
          norm_pos_iff.mp (hc₀_pos.trans_le (norm_ge_of_bdyCell D hB (cellCenter_mem_cellSet δ S)))
        have hbd := norm_cellModel_bounds (cellSpec δ D.maxLevel D.inDom g₁ xc S)
          hc₀_pos hC_ne hg_lo hg_hi hζ_ne
        exact ⟨hbd.1, fun _ ↦ hbd.2⟩
      · rw [cellEval_eq_of_inDom_not_bdy hin hB, norm_one]
        exact ⟨hc₀_le1, fun _ ↦ le_rfl⟩
    · rw [cellEval_eq_of_not_inDom hin]
      have hge := (D.hcell_bd S hV z hzS).2 hin
      exact ⟨by linarith [epsLo_pos δ], fun hz1 ↦ hg₁_bd z (ball_subset_closedBall hz1)⟩
  · rw [rawSkeleton_eq_topStripEval D hxc hc hzT]
    set K₀ := D.maxLevel
    set S : RefCell := ⟨K₀, refN δ - 1, c⟩
    have hK : 1 ≤ K₀ := D.hmaxLevel
    have hrt : cellRTop δ S = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid hK
    rw [topStripEval_eq]; dsimp only; rw [hrt]
    rw [edgeInterp_eq_ite]
    split_ifs with hTT hFF
    · rw [norm_one]; exact ⟨hc₀_le1, fun _ ↦ le_rfl⟩
    · have hj_lt : c / refN δ < 2 ^ (K₀ + 3) := by
        have hb0 : K₀ ≠ 0 := by omega
        have hcc : colCount δ K₀ = 2 ^ (K₀ + 3) * refN δ := by
          change (if K₀ = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
        rw [hcc] at hc; exact Nat.div_lt_of_lt_mul (by linarith)
      have hvL : polar (rTopGrid K₀) (cellAngInt δ S).left ∈ topStripSet δ K₀ D.sigma c :=
        ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩,
          (cellAngInt δ S).left, ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
      have hfl := hFF.1
      have hnot_all := vLabel_eq_false_iff.mp hfl
      push Not at hnot_all
      obtain ⟨S', hV', hvS', hnotS'⟩ := hnot_all
      have hge' := (D.hcell_bd S' hV' _ hvS').2 hnotS'
      have hsub := topStripSet_subset_extrudedCoarse (δ := δ) (σ := D.sigma) D.hmaxLevel hc
      have hosc := (D.htop_coarse (c / refN δ) hj_lt).2.1 _ (hsub hvL) z (hsub hzT)
      have htri : ‖g₁ (polar (rTopGrid K₀) (cellAngInt δ S).left)‖ - ‖g₁ z‖ ≤ _ :=
        norm_sub_norm_le _ _
      exact ⟨by linarith, fun hz1 ↦ hg₁_bd z (ball_subset_closedBall hz1)⟩
    · have hmix : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left) ≠
          vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).right) := by
        intro heq
        cases h1 : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left)
        · exact hFF ⟨h1, by rwa [← heq]⟩
        · exact hTT ⟨h1, by rwa [← heq]⟩
      have hmid : edgeMidT δ S ∈ topStripSet δ K₀ D.sigma c :=
        ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩, cellθMid δ S,
          ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩, by rw [edgeMidT_eq, hrt]⟩
      have hge_z := (norm_ge_of_topStrip_mixed D hc hmix hzT).1
      have hge_m := (norm_ge_of_topStrip_mixed D hc hmix hmid).1
      have hm_ne : g₁ (edgeMidT δ S) ≠ 0 := norm_pos_iff.mp (hc₀_pos.trans_le hge_m)
      have hwt := edgeWeight_mem_Icc
        (vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).left))
        (vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S).right))
        ((polarWrap (cellθMid δ S) (Complex.arg z) - (cellAngInt δ S).left) / cellΔθ δ S)
      refine ⟨norm_cexp_real_mul_smallLog_ge hc₀_pos hc₀_le1 hm_ne hge_z hwt.1 hwt.2, fun hz1 ↦ ?_⟩
      exact (norm_cexp_real_mul_smallLog_le_of_le_one hc₀_pos hm_ne hge_z
        (hg₁_bd z (ball_subset_closedBall hz1)) hwt.1 hwt.2).2

/-- `rawSkeleton` equals `g₁` wherever `alphaHi δ ≤ ‖g₁ z‖` on `ball 0 (1 + D.sigma)`. -/
lemma rawSkeleton_eq_g1_of_norm_ge_alphaHi {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 + D.sigma)) (hge : alphaHi δ ≤ ‖g₁ z‖) :
    rawSkeleton D xc z = g₁ z := by
  rcases mem_grid_cover D.hmaxLevel (ball_subset_closedBall hz) with
    hcore | ⟨S, hV, hzS⟩ | ⟨c, hc, hzT⟩
  · rw [rawSkeleton_eq_core D xc hcore]
    have hnot : ¬ D.coreIn := fun hci ↦ not_lt.mpr hge ((D.hcore_bd z hcore).1 hci)
    simp only [@decide_eq_false _ (Classical.propDecidable _) hnot, Bool.false_eq_true, ↓reduceIte]
  · rw [rawSkeleton_eq_cellEval D hxc hV hzS]
    have hnot : ¬ D.inDom S := fun hin ↦ not_lt.mpr hge ((D.hcell_bd S hV z hzS).1 hin)
    exact cellEval_eq_of_not_inDom hnot z
  · rw [rawSkeleton_eq_topStripEval D hxc hc hzT]
    set K₀ := D.maxLevel
    set S : RefCell := ⟨K₀, refN δ - 1, c⟩
    have hK : 1 ≤ K₀ := D.hmaxLevel
    have hb0 : K₀ ≠ 0 := by omega
    have hj_lt : c / refN δ < 2 ^ (K₀ + 3) := by
      have hcc : colCount δ K₀ = 2 ^ (K₀ + 3) * refN δ := by
        change (if K₀ = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
      rw [hcc] at hc; exact Nat.div_lt_of_lt_mul (by linarith)
    have hsub := topStripSet_subset_extrudedCoarse (δ := δ) (σ := D.sigma) D.hmaxLevel hc
    have hnot0 : ¬ D.inDom ⟨K₀, 0, (c / refN δ) * refN δ⟩ :=
      fun hin ↦ not_lt.mpr hge ((D.htop_coarse (c / refN δ) hj_lt).2.2 z (hsub hzT) |>.1 hin)
    have hnotS : ¬ D.inDom S := by
      intro hinS
      have hrem : c = (c / refN δ) * refN δ + c % refN δ := by
        rw [mul_comm]; exact (Nat.div_add_mod c (refN δ)).symm
      have hiff := (D.htop_coarse (c / refN δ) hj_lt).1 (refN δ - 1)
        (Nat.sub_lt (refN_pos δ) zero_lt_one) (c % refN δ) (Nat.mod_lt c (refN_pos δ))
        0 (refN_pos δ) 0 (refN_pos δ)
      have hSeq : S = ⟨K₀, refN δ - 1, (c / refN δ) * refN δ + c % refN δ⟩ := by
        change RefCell.mk K₀ (refN δ - 1) c = _; rw [← hrem]
      rw [hSeq] at hinS
      exact hnot0 (by simpa [← refN_eq_two_pow_refExp] using hiff.mp hinS)
    have hS_V : ValidCell δ K₀ S :=
      ⟨le_rfl, hc, by
        dsimp only [S]; simp only [hb0, ↓reduceIte]
        exact Nat.sub_lt (refN_pos δ) zero_lt_one⟩
    have hNW := cornerNW_mem_cellSet δ S
    have hNE := cornerNE_mem_cellSet δ S
    rw [topStripEval_eq]; dsimp only
    rw [vLabel_eq_false_of_not_inDom hS_V hnotS hNW,
      vLabel_eq_false_of_not_inDom hS_V hnotS hNE, edgeInterp_false_false]


end Complex.WickGlue
