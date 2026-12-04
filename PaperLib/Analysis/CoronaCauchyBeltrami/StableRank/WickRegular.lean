/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickSkeleton
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Edge Localization and Global `C²` Regularity of the Raw Skeleton

This module proves edge localization and global `C²` / support-aware `∂̄` regularity for
`rawSkeleton D xc`:

1. **Edge Localization**: `rawSkeleton_local_vert_edge`, `cellSplitTop_false_of_max_band`, and
   `rawSkeleton_local_horiz_edge`.
2. **Global `C²` & Support-Aware `∂̄` Regularity**: `contDiffAt_and_dbar_rawSkeleton` shows that
   `rawSkeleton D xc` is `C²` on `ball 0 (1 + D.sigma)` away from boundary-cell punctures and
   controls `‖∂̄ (rawSkeleton D xc) z 1‖` on boundary cells and mixed top strips.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickRegular

open Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickInterior
open Complex.WickReduce Complex.WickCutoff Complex.WickDyadic PaperLib.Complex.WickTiles
open Complex.WickPacking Complex.WickDomain
open Complex.WickComplex Complex.WickBridge Complex.WickFrame
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge
open Complex.WickGrid Complex.WickGlue Complex.WickSkeleton

/-! ### Section 1: Vertical and Horizontal Edge Localization -/

/-- Exact aspect-ratio identity `cellΔr δ S = (2 / π) * cellΔθ δ S` across all bands. -/
lemma cellΔr_eq_two_div_pi_mul_Δθ (δ : ℝ) (S : RefCell) :
    cellΔr δ S = (2 / π) * cellΔθ δ S := by
  have h1 := cellRTop_sub_rBot δ S
  rw [← cellΔr_eq] at h1
  have h2 := colCount_eq_mul_Δθ δ S
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  by_cases hb : S.band = 0
  · rw [hb] at h1 h2
    simp only [↓reduceIte] at h1
    have hcc_nat : colCount δ 0 = 16 * refN δ := rfl
    have hcc : (colCount δ 0 : ℝ) = 16 * (refN δ : ℝ) := by rw [hcc_nat]; push_cast; rfl
    rw [hcc] at h2
    have hθ : cellΔθ δ S = π / (8 * (refN δ : ℝ)) := by
      have hne : (16 * (refN δ : ℝ)) ≠ 0 := by positivity
      field_simp [hne]; linarith
    rw [h1, hθ]; field_simp [hpi, hN.ne']; ring
  · simp only [hb, ↓reduceIte] at h1
    have hcc_nat : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
      change (if S.band = 0 then _ else _) = _; simp only [hb, ↓reduceIte]
    have hcc : (colCount δ S.band : ℝ) = (2 : ℝ) ^ (S.band + 3) * (refN δ : ℝ) := by
      rw [hcc_nat]; push_cast; rfl
    rw [hcc] at h2
    have hθ : cellΔθ δ S = π / ((2 : ℝ) ^ (S.band + 2) * (refN δ : ℝ)) := by
      have hpow : (2 : ℝ) ^ (S.band + 3) = 2 * (2 : ℝ) ^ (S.band + 2) := by
        rw [show S.band + 3 = (S.band + 2) + 1 by omega, pow_succ']
      rw [hpow] at h2
      field_simp [(show (2 : ℝ) ^ (S.band + 2) * (refN δ : ℝ) ≠ 0 by positivity)]
      linarith
    rw [h1, hθ]
    have hpow : (2 : ℝ) ^ (S.band + 2) = 2 * (2 : ℝ) ^ (S.band + 1) := by
      rw [show S.band + 2 = (S.band + 1) + 1 by omega, pow_succ']
    rw [hpow]
    field_simp [hpi, (show (2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ) ≠ 0 by positivity)]

private lemma isBdyCell_of_vLabel_ne {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {S : RefCell}
    (hV : ValidCell δ K₀ S) {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ cellSet δ S) (hv₂ : v₂ ∈ cellSet δ S)
    (hne : vLabel δ K₀ inDom v₁ ≠ vLabel δ K₀ inDom v₂) :
    IsBdyCell δ K₀ inDom S := by
  have hcase : (vLabel δ K₀ inDom v₁ = true ∧ vLabel δ K₀ inDom v₂ = false) ∨
      (vLabel δ K₀ inDom v₁ = false ∧ vLabel δ K₀ inDom v₂ = true) := by
    cases h1 : vLabel δ K₀ inDom v₁ <;> cases h2 : vLabel δ K₀ inDom v₂ <;> simp_all
  rcases hcase with ⟨ht, hf⟩ | ⟨hf, ht⟩
  · have hin : inDom S := (vLabel_eq_true_iff.mp ht) S hV hv₁
    have hnot := vLabel_eq_false_iff.mp hf; push Not at hnot
    obtain ⟨S', hV', hv₂', hnot'⟩ := hnot
    exact ⟨hV, hin, S', hV', ⟨v₂, hv₂, hv₂'⟩, hnot'⟩
  · have hin : inDom S := (vLabel_eq_true_iff.mp ht) S hV hv₂
    have hnot := vLabel_eq_false_iff.mp hf; push Not at hnot
    obtain ⟨S', hV', hv₁', hnot'⟩ := hnot
    exact ⟨hV, hin, S', hV', ⟨v₁, hv₁, hv₁'⟩, hnot'⟩

lemma rawSkeleton_local_vert_edge {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma)) (hncore : z₀ ∉ closedBall (0 : ℂ) (rMin δ))
    {S_hi : RefCell} (hV_hi : ValidCell δ D.maxLevel S_hi) (hz_hi : z₀ ∈ cellSet δ S_hi)
    (hx_hi : |(cellBoxCoords δ S_hi z₀).1| = 1) (hy_hi : |(cellBoxCoords δ S_hi z₀).2| < 1) :
    ∃ r₀ θ₀ : ℝ, r₀ ∈ Ioo (cellRBot δ S_hi) (cellRTop δ S_hi) ∧
      (θ₀ = (cellAngInt δ S_hi).left ∨ θ₀ = (cellAngInt δ S_hi).right) ∧
      z₀ = polar r₀ θ₀ ∧
      rawSkeleton D xc =ᶠ[𝓝 z₀]
        fun z ↦ edgeInterp
          (vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S_hi) θ₀))
          (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S_hi) θ₀))
          (((cellBoxCoords δ S_hi z).2 + 1) / 2)
          (g₁ (polar (cellRMid δ S_hi) θ₀)) (g₁ z) := by
  set K₀ := D.maxLevel
  rcases hz_hi with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (cellRBot_pos hV_hi) hr₀.1
  have hθ₀_end : θ₀ = (cellAngInt δ S_hi).left ∨ θ₀ = (cellAngInt δ S_hi).right := by
    have hiff := cellBoxCoords_fst_eq_iff hV_hi hr₀ hθ₀
    rcases eq_or_eq_neg_of_abs_eq hx_hi with h1 | h1
    · exact Or.inr (hiff.2.1.mp h1)
    · exact Or.inl (hiff.1.mp h1)
  have hr₀_ioo : r₀ ∈ Ioo (cellRBot δ S_hi) (cellRTop δ S_hi) := by
    have hiff := cellBoxCoords_snd_eq_iff hV_hi hr₀ hθ₀
    refine ⟨lt_of_le_of_ne hr₀.1 fun h ↦ ?_, lt_of_le_of_ne hr₀.2 fun h ↦ ?_⟩
    · have := hiff.1.mpr h.symm; rw [this] at hy_hi; norm_num at hy_hi
    · have := hiff.2.mpr h; rw [this] at hy_hi; norm_num at hy_hi
  refine ⟨r₀, θ₀, hr₀_ioo, hθ₀_end, rfl, ?_⟩
  refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
    (fun h ↦ absurd h hncore) ?_ ?_
  · intro S hV hzS
    have hbr : S.band = S_hi.band ∧ S.row = S_hi.row := by
      by_contra hne
      have := (radial_boundary_of_band_row_ne hV hV_hi hne hzS ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩).2
      linarith
    have hr_eq : cellRBot δ S = cellRBot δ S_hi ∧ cellRTop δ S = cellRTop δ S_hi ∧
        cellRMid δ S = cellRMid δ S_hi ∧ cellΔr δ S = cellΔr δ S_hi := by
      cases S; cases S_hi; dsimp only at hbr; rcases hbr with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hy_eq : ∀ z : ℂ, (cellBoxCoords δ S z).2 = (cellBoxCoords δ S_hi z).2 := fun z ↦ by
      change 2 * (‖z‖ - cellRMid δ S) / cellΔr δ S =
        2 * (‖z‖ - cellRMid δ S_hi) / cellΔr δ S_hi
      rw [hr_eq.2.2.1, hr_eq.2.2.2]
    rcases hzS with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (cellRBot_pos hV) hr'.1
    obtain ⟨rfl, k, hk⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    have hpol_all : ∀ r : ℝ, polar r θ' = polar r θ₀ := fun r ↦ by
      rw [hk]; exact (polar_add_int_mul_two_pi r θ' k).symm
    have hθ'_end : θ' = (cellAngInt δ S).left ∨ θ' = (cellAngInt δ S).right := by
      by_cases hcol : S.col = S_hi.col
      · have hSeq : S = S_hi := by
          cases S; cases S_hi; dsimp only at hbr hcol
          rcases hbr with ⟨rfl, rfl⟩; subst hcol; rfl
        subst hSeq
        have hlen := (cellAngInt δ S).right_sub_left
        have hle4 := cellΔθ_le_pi_div_4 δ S; rw [cellΔθ_eq] at hle4
        have hdiff : |θ₀ - θ'| ≤ π / 4 := by
          rw [abs_le]; constructor <;> linarith [hθ₀.1, hθ₀.2, hθ'.1, hθ'.2]
        have hk0 : k = 0 := by
          have h1 : |(k : ℝ)| * (2 * π) ≤ π / 4 := by
            calc |(k : ℝ)| * (2 * π)
                = |(k : ℝ) * (2 * π)| := by
                  rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
              _ = |θ₀ - θ'| := by rw [show (k : ℝ) * (2 * π) = θ₀ - θ' by linarith]
              _ ≤ π / 4 := hdiff
          have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
          have hkZ : |k| < 1 := by
            have : ((|k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
            exact_mod_cast this
          have := abs_lt.mp hkZ; omega
        have hθeq : θ' = θ₀ := by simpa [hk0] using hk.symm
        rwa [hθeq]
      · have hc₂ : S.col < colCount δ S_hi.band := by rw [← hbr.1]; exact hV.2.1
        have hθ'₂ : θ' ∈ (cellAngInt δ ⟨S_hi.band, S.row, S.col⟩).toIcc := by
          have : cellAngInt δ ⟨S_hi.band, S.row, S.col⟩ = cellAngInt δ S := by
            cases S; dsimp only at hbr; rw [hbr.1]
          rwa [this]
        have hend := sameBand_diffCol_endpoints hV_hi.2.1 hc₂ (Ne.symm hcol) hθ₀ hθ'₂ ⟨k, hk⟩
        have hAI : cellAngInt δ ⟨S_hi.band, S.row, S.col⟩ = cellAngInt δ S := by
          cases S; dsimp only at hbr; rw [hbr.1]
        rw [hAI] at hend
        rcases hend with ⟨_, hL⟩ | ⟨_, hR⟩
        · exact Or.inl hL
        · exact Or.inr hR
    have hcont1 : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).1) (polar r₀ θ₀) :=
      continuous_fst.continuousAt.comp
        (contDiffAt_cellBoxCoords hV ⟨r₀, hr', θ', hθ', hpol⟩).continuousAt
    have hiff := cellBoxCoords_fst_eq_iff hV hr' hθ'
    rcases hθ'_end with hL | hR
    · have hx0 : (cellBoxCoords δ S (polar r₀ θ₀)).1 = -1 := by rw [hpol]; exact hiff.1.mpr hL
      have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (cellBoxCoords δ S z).1 < -15 / 16 :=
        hcont1.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hx0]; norm_num))
      filter_upwards [hnhd] with z hx hz
      rw [cellEval_eq_edgeL D hV (hxc S) hz hx.le, edgeMidL_eq, ← hL, hy_eq,
        hr_eq.1, hr_eq.2.1, hr_eq.2.2.1, hpol_all, hpol_all, hpol_all]
    · have hx0 : (cellBoxCoords δ S (polar r₀ θ₀)).1 = 1 := by rw [hpol]; exact hiff.2.1.mpr hR
      have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (15 / 16 : ℝ) < (cellBoxCoords δ S z).1 :=
        hcont1.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hx0]; norm_num))
      filter_upwards [hnhd] with z hx hz
      rw [cellEval_eq_edgeR D hV (hxc S) hz hx.le, edgeMidR_eq, ← hR, hy_eq,
        hr_eq.1, hr_eq.2.1, hr_eq.2.2.1, hpol_all, hpol_all, hpol_all]
  · intro c _ hzT
    exfalso
    rcases hzT with ⟨r', hr', _, _, hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
    obtain ⟨rfl, _⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    linarith [cellRTop_le_rTopGrid hV_hi, hr₀_ioo.2, hr'.1]

lemma cellSplitTop_false_of_max_band {δ : ℝ} {K₀ : ℕ} {S_hi : RefCell} {z₀ : ℂ}
    (hV_hi : ValidCell δ K₀ S_hi) (hz_hi : z₀ ∈ cellSet δ S_hi)
    (hmax : ∀ S, ValidCell δ K₀ S → z₀ ∈ cellSet δ S → S.band ≤ S_hi.band)
    (hy_hi : (cellBoxCoords δ S_hi z₀).2 = 1) :
    cellSplitTop δ K₀ S_hi = false := by
  cases hsp : cellSplitTop δ K₀ S_hi
  · rfl
  · exfalso
    obtain ⟨hb1, hbK, hrow⟩ := cellSplitTop_eq_true_iff.mp hsp
    rcases hz_hi with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
    have hr_top : r₀ = cellRTop δ S_hi := (cellBoxCoords_snd_eq_iff hV_hi hr₀ hθ₀).2.mp hy_hi
    have hb_ne : S_hi.band ≠ 0 := by omega
    have hrt_val : cellRTop δ S_hi = 1 - 1 / (2 : ℝ) ^ (S_hi.band + 1) := by
      change (if S_hi.band = 0 then _ else _) = _
      simp only [hb_ne, ↓reduceIte, hrow, Nat.sub_add_cancel (refN_pos δ)]
      have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
      have h2 : (2 : ℝ) ^ S_hi.band ≠ 0 := by positivity
      rw [pow_succ]; field_simp [h2, hN.ne']; ring
    have hcol2 : colCount δ (S_hi.band + 1) = 2 * colCount δ S_hi.band := by
      rw [colCount_eq_two_pow, colCount_eq_two_pow]
      change 2 ^ (if S_hi.band + 1 = 0 then _ else _) = 2 * 2 ^ (if S_hi.band = 0 then _ else _)
      simp only [hb_ne, Nat.succ_ne_zero, ↓reduceIte,
        show S_hi.band + 1 + 3 + refExp δ = (S_hi.band + 3 + refExp δ) + 1 by omega, pow_succ']
    set c' : ℕ := if θ₀ ≤ cellθMid δ S_hi then 2 * S_hi.col else 2 * S_hi.col + 1
    set S' : RefCell := ⟨S_hi.band + 1, 0, c'⟩
    have hV' : ValidCell δ K₀ S' := by
      refine ⟨by dsimp only [S']; omega, ?_, ?_⟩
      · have hlt := hV_hi.2.1; dsimp only [S', c']; rw [hcol2]; split_ifs <;> omega
      · dsimp only [S']; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact refN_pos δ
    have hΔ2 : cellΔθ δ S_hi = 2 * cellΔθ δ S' := by
      have h1 := colCount_eq_mul_Δθ δ S_hi
      have h2 := colCount_eq_mul_Δθ δ S'
      have hcolR : (colCount δ S'.band : ℝ) = 2 * (colCount δ S_hi.band : ℝ) := by
        dsimp only [S']; exact_mod_cast hcol2
      rw [hcolR] at h2
      have hMpos : (0 : ℝ) < colCount δ S_hi.band := by
        have := cellΔθ_pos δ S_hi; nlinarith [Real.pi_pos]
      nlinarith
    have hbot' : cellRBot δ S' = r₀ := by
      rw [hr_top, hrt_val]
      dsimp only [S']
      change (if S_hi.band + 1 = 0 then _ else _) = _
      simp
    have hθ' : θ₀ ∈ (cellAngInt δ S').toIcc := by
      have hL_hi : (cellAngInt δ S_hi).left = (S_hi.col : ℝ) * cellΔθ δ S_hi := rfl
      have hR_hi : (cellAngInt δ S_hi).right = ((S_hi.col : ℝ) + 1) * cellΔθ δ S_hi := by
        have h1 := (cellAngInt δ S_hi).right_sub_left
        rw [← cellΔθ_eq] at h1; linarith
      have hmid : cellθMid δ S_hi = (2 * (S_hi.col : ℝ) + 1) * cellΔθ δ S' := by
        rw [cellθMid_eq, hL_hi, hR_hi, hΔ2]; ring
      have hL : (cellAngInt δ S_hi).left = (2 * (S_hi.col : ℝ)) * cellΔθ δ S' := by
        rw [hL_hi, hΔ2]; ring
      have hR : (cellAngInt δ S_hi).right = (2 * (S_hi.col : ℝ) + 2) * cellΔθ δ S' := by
        rw [hR_hi, hΔ2]; ring
      have hL' : (cellAngInt δ S').left = (c' : ℝ) * cellΔθ δ S' := rfl
      have hR' : (cellAngInt δ S').right = ((c' : ℝ) + 1) * cellΔθ δ S' := by
        have h1 := (cellAngInt δ S').right_sub_left
        rw [← cellΔθ_eq] at h1; linarith
      constructor
      · rw [hL']; dsimp only [c']; split_ifs with hle <;> push_cast <;> linarith [hθ₀.1]
      · rw [hR']; dsimp only [c']; split_ifs with hle <;> push_cast <;> linarith [hθ₀.2]
    have hz' : polar r₀ θ₀ ∈ cellSet δ S' :=
      ⟨r₀, ⟨hbot'.le, hbot'.symm.le.trans (cellRBot_lt_cellRTop δ S').le⟩, θ₀, hθ', rfl⟩
    have := hmax S' hV' hz'
    dsimp only [S'] at this; omega

lemma rawSkeleton_local_horiz_edge {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ}
    (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma)) (hncore : z₀ ∉ closedBall (0 : ℂ) (rMin δ))
    {S_hi : RefCell} (hV_hi : ValidCell δ D.maxLevel S_hi) (hz_hi : z₀ ∈ cellSet δ S_hi)
    (hmax : ∀ S, ValidCell δ D.maxLevel S → z₀ ∈ cellSet δ S → S.band ≤ S_hi.band)
    (hx_hi : |(cellBoxCoords δ S_hi z₀).1| < 1) (hy_hi : |(cellBoxCoords δ S_hi z₀).2| = 1) :
    ∃ r₀ θ₀ : ℝ, (r₀ = cellRBot δ S_hi ∨ r₀ = cellRTop δ S_hi) ∧
      θ₀ ∈ Ioo (cellAngInt δ S_hi).left (cellAngInt δ S_hi).right ∧
      z₀ = polar r₀ θ₀ ∧
      rawSkeleton D xc =ᶠ[𝓝 z₀]
        fun z ↦ edgeInterp
          (vLabel δ D.maxLevel D.inDom (polar r₀ (cellAngInt δ S_hi).left))
          (vLabel δ D.maxLevel D.inDom (polar r₀ (cellAngInt δ S_hi).right))
          (((cellBoxCoords δ S_hi z).1 + 1) / 2)
          (g₁ (polar r₀ (cellθMid δ S_hi))) (g₁ z) := by
  set K₀ := D.maxLevel
  rcases hz_hi with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (cellRBot_pos hV_hi) hr₀.1
  have hr₀_end : r₀ = cellRBot δ S_hi ∨ r₀ = cellRTop δ S_hi := by
    have hiff := cellBoxCoords_snd_eq_iff hV_hi hr₀ hθ₀
    rcases eq_or_eq_neg_of_abs_eq hy_hi with h1 | h1
    · exact Or.inr (hiff.2.mp h1)
    · exact Or.inl (hiff.1.mp h1)
  have hθ₀_ioo : θ₀ ∈ Ioo (cellAngInt δ S_hi).left (cellAngInt δ S_hi).right := by
    have hiff := cellBoxCoords_fst_eq_iff hV_hi hr₀ hθ₀
    refine ⟨lt_of_le_of_ne hθ₀.1 fun h ↦ ?_, lt_of_le_of_ne hθ₀.2 fun h ↦ ?_⟩
    · have := hiff.1.mpr h.symm; rw [this] at hx_hi; norm_num at hx_hi
    · have := hiff.2.1.mpr h; rw [this] at hx_hi; norm_num at hx_hi
  have hθ₀_02pi : 0 < θ₀ ∧ θ₀ < 2 * π := by
    have hsub := cellAngInt_toSet_subset_Ico hV_hi
    have hL0 : 0 ≤ (cellAngInt δ S_hi).left := (hsub ⟨le_rfl, (cellAngInt δ S_hi).left_lt_right⟩).1
    have hR2 : (cellAngInt δ S_hi).right ≤ 2 * π := by
      by_contra hgt; push Not at hgt
      have hmid := (cellAngInt δ S_hi).left_lt_right
      have h1 : max (cellAngInt δ S_hi).left (2 * π) < (cellAngInt δ S_hi).right :=
        max_lt hmid hgt
      have ht : (max (cellAngInt δ S_hi).left (2 * π) + (cellAngInt δ S_hi).right) / 2 ∈
          (cellAngInt δ S_hi).toSet :=
        ⟨le_trans (le_max_left (cellAngInt δ S_hi).left (2 * π)) (by linarith), by linarith⟩
      linarith [(hsub ht).2, le_max_right (cellAngInt δ S_hi).left (2 * π)]
    exact ⟨lt_of_le_of_lt hL0 hθ₀_ioo.1, lt_of_lt_of_le hθ₀_ioo.2 hR2⟩
  have hR_cell : ∀ S : RefCell, (cellAngInt δ S).right = ((S.col : ℝ) + 1) * cellΔθ δ S := by
    intro S
    have hL_eq : (cellAngInt δ S).left = (S.col : ℝ) * cellΔθ δ S := rfl
    have h1 := (cellAngInt δ S).right_sub_left
    rw [← cellΔθ_eq] at h1; linarith
  have hθ_eq_of_mem : ∀ {S : RefCell}, ValidCell δ K₀ S → ∀ {θ' : ℝ},
      θ' ∈ (cellAngInt δ S).toIcc → (∃ k : ℤ, θ₀ = θ' + (k : ℝ) * (2 * π)) → θ' = θ₀ := by
    intro S hV θ' hθ' ⟨k, hk⟩
    have hsub := cellAngInt_toSet_subset_Ico hV
    have hL0 : 0 ≤ (cellAngInt δ S).left := (hsub ⟨le_rfl, (cellAngInt δ S).left_lt_right⟩).1
    have hR2 : (cellAngInt δ S).right ≤ 2 * π := by
      have hM := colCount_eq_mul_Δθ δ S
      have hcol : (S.col : ℝ) + 1 ≤ (colCount δ S.band : ℝ) := by exact_mod_cast hV.2.1
      have hΔ := cellΔθ_pos δ S
      rw [hR_cell S]
      nlinarith
    have hdiff : |θ₀ - θ'| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [hθ₀_02pi.1, hθ₀_02pi.2, hθ'.1, hθ'.2]
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| * (2 * π) < 2 * π := by
        calc |(k : ℝ)| * (2 * π)
            = |(k : ℝ) * (2 * π)| := by
              rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
          _ = |θ₀ - θ'| := by rw [show (k : ℝ) * (2 * π) = θ₀ - θ' by linarith]
          _ < 2 * π := hdiff
      have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hkZ : |k| < 1 := by
        have : ((|k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hk_lt
        exact_mod_cast this
      have := abs_lt.mp hkZ; omega
    simpa [hk0] using hk.symm
  refine ⟨r₀, θ₀, hr₀_end, hθ₀_ioo, rfl, ?_⟩
  refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
    (fun h ↦ absurd h hncore) ?_ ?_
  · intro S hV hzS
    rcases hzS with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (cellRBot_pos hV) hr'.1
    obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    have hθ'eq : θ' = θ₀ := hθ_eq_of_mem hV hθ' hmod
    rcases hθ'eq.symm with rfl
    have hcont2 : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).2) (polar r₀ θ₀) :=
      continuous_snd.continuousAt.comp
        (contDiffAt_cellBoxCoords hV ⟨r₀, hr', θ₀, hθ', rfl⟩).continuousAt
    by_cases hSeq : S = S_hi
    · subst hSeq
      rcases hr₀_end with hB | hT
      · have hy0 : (cellBoxCoords δ S (polar r₀ θ₀)).2 = -1 :=
          (cellBoxCoords_snd_eq_iff hV hr₀ hθ₀).1.mpr hB
        have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (cellBoxCoords δ S z).2 < -15 / 16 :=
          hcont2.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hy0]; norm_num))
        filter_upwards [hnhd] with z hy hz
        rw [cellEval_eq_edgeB D hV (hxc S) hz hy.le, edgeMidB_eq, ← hB]
      · have hy0 : (cellBoxCoords δ S (polar r₀ θ₀)).2 = 1 :=
          (cellBoxCoords_snd_eq_iff hV hr₀ hθ₀).2.mpr hT
        have hsp : cellSplitTop δ D.maxLevel S = false :=
          cellSplitTop_false_of_max_band hV ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩ hmax hy0
        have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
          hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
        filter_upwards [hnhd] with z hy hz
        rw [cellEval_eq_edgeT D hV (hxc S) hz hy.le, hsp]
        simp only [Bool.false_eq_true, ↓reduceIte, edgeMidT_eq, ← hT]; rfl
    · have hbr_ne : ¬ (S.band = S_hi.band ∧ S.row = S_hi.row) := fun ⟨hb, hrw⟩ ↦ by
        have hcol : S.col ≠ S_hi.col := fun hc ↦ hSeq (by cases S; cases S_hi; simp_all)
        have hc₂ : S.col < colCount δ S_hi.band := by rw [← hb]; exact hV.2.1
        have hAI : cellAngInt δ ⟨S_hi.band, S.row, S.col⟩ = cellAngInt δ S := by
          cases S; dsimp only at hb; rw [hb]
        have hend := sameBand_diffCol_endpoints hV_hi.2.1 hc₂ (Ne.symm hcol) hθ₀
          (by rwa [hAI]) ⟨0, by ring⟩
        rcases hend with ⟨hR, _⟩ | ⟨hL, _⟩
        · linarith [hθ₀_ioo.2]
        · linarith [hθ₀_ioo.1]
      have hyS : |(cellBoxCoords δ S (polar r₀ θ₀)).2| = 1 :=
        (radial_boundary_of_band_row_ne hV hV_hi hbr_ne
          ⟨r₀, hr', θ₀, hθ', rfl⟩ ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩).1
      have hry : r₀ = cellRBot δ S ∨ r₀ = cellRTop δ S := by
        rcases eq_or_eq_neg_of_abs_eq hyS with h1 | h1
        · exact Or.inr ((cellBoxCoords_snd_eq_iff hV hr' hθ').2.mp h1)
        · exact Or.inl ((cellBoxCoords_snd_eq_iff hV hr' hθ').1.mp h1)
      have hble : S.band ≤ S_hi.band := hmax S hV ⟨r₀, hr', θ₀, hθ', rfl⟩
      have hble1 : S_hi.band ≤ S.band + 1 := band_le_succ_of_inter hV hV_hi
        ⟨r₀, hr', θ₀, hθ', rfl⟩ ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
      by_cases hsame : colCount δ S.band = colCount δ S_hi.band
      · have hΔeq : cellΔθ δ S_hi = cellΔθ δ S := by
          have h1 := colCount_eq_mul_Δθ δ S_hi; have h2 := colCount_eq_mul_Δθ δ S
          rw [hsame] at h2
          have hMpos : (0 : ℝ) < colCount δ S_hi.band := by
            have := cellΔθ_pos δ S_hi; nlinarith [Real.pi_pos]
          nlinarith
        have hcol_eq : S.col = S_hi.col := by
          have hΔpos := cellΔθ_pos δ S_hi
          have h1 : (S.col : ℝ) * cellΔθ δ S_hi < ((S_hi.col : ℝ) + 1) * cellΔθ δ S_hi := by
            have ha : (S.col : ℝ) * cellΔθ δ S ≤ θ₀ := hθ'.1
            have hb : θ₀ < ((S_hi.col : ℝ) + 1) * cellΔθ δ S_hi := by
              rw [← hR_cell S_hi]; exact hθ₀_ioo.2
            rw [← hΔeq] at ha; linarith
          have h2 : (S_hi.col : ℝ) * cellΔθ δ S_hi < ((S.col : ℝ) + 1) * cellΔθ δ S_hi := by
            have ha : θ₀ ≤ ((S.col : ℝ) + 1) * cellΔθ δ S := by
              rw [← hR_cell S]; exact hθ'.2
            have hb : (S_hi.col : ℝ) * cellΔθ δ S_hi < θ₀ := hθ₀_ioo.1
            rw [← hΔeq] at ha; linarith
          have h1' : (S.col : ℝ) < (S_hi.col : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hΔpos.le
          have h2' : (S_hi.col : ℝ) < (S.col : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hΔpos.le
          have h1N : S.col < S_hi.col + 1 := by exact_mod_cast h1'
          have h2N : S_hi.col < S.col + 1 := by exact_mod_cast h2'
          omega
        have hAI_eq : cellAngInt δ S = cellAngInt δ S_hi := by
          have hce : colExp δ S.band = colExp δ S_hi.band := by
            have h1 := colCount_eq_two_pow δ S.band; have h2 := colCount_eq_two_pow δ S_hi.band
            rw [hsame, h2] at h1
            exact Nat.pow_right_injective (show 2 ≤ 2 by norm_num) h1.symm
          change DyadicInt.mk (colExp δ S.band) (S.col : ℤ) =
            DyadicInt.mk (colExp δ S_hi.band) (S_hi.col : ℤ)
          rw [hce, hcol_eq]
        have hx_eq : ∀ z : ℂ, (cellBoxCoords δ S z).1 = (cellBoxCoords δ S_hi z).1 := fun z ↦ by
          change 2 * (polarWrap (cellθMid δ S) (Complex.arg z) - cellθMid δ S) / cellΔθ δ S =
            2 * (polarWrap (cellθMid δ S_hi) (Complex.arg z) - cellθMid δ S_hi) / cellΔθ δ S_hi
          rw [cellθMid_eq, cellθMid_eq, cellΔθ_eq, cellΔθ_eq, hAI_eq]
        have hmid_eq : cellθMid δ S = cellθMid δ S_hi := by
          rw [cellθMid_eq, cellθMid_eq, hAI_eq]
        rcases hry with hB | hT
        · have hy0 : (cellBoxCoords δ S (polar r₀ θ₀)).2 = -1 :=
            (cellBoxCoords_snd_eq_iff hV hr' hθ').1.mpr hB
          have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (cellBoxCoords δ S z).2 < -15 / 16 :=
            hcont2.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change _ < _; rw [hy0]; norm_num))
          filter_upwards [hnhd] with z hy hz
          rw [cellEval_eq_edgeB D hV (hxc S) hz hy.le, edgeMidB_eq, ← hB, hAI_eq, hmid_eq, hx_eq]
        · have hsp : cellSplitTop δ D.maxLevel S = false := by
            cases hsp' : cellSplitTop δ D.maxLevel S
            · rfl
            · exfalso
              obtain ⟨hb1, _, hrow⟩ := cellSplitTop_eq_true_iff.mp hsp'
              have hbeq : S.band = S_hi.band := by
                by_contra hne_b
                have hb_hi : S_hi.band = S.band + 1 := by omega
                have hcol2 : colCount δ S_hi.band = 2 * colCount δ S.band := by
                  have hbS0 : S.band ≠ 0 := by omega
                  rw [colCount_eq_two_pow, colCount_eq_two_pow]
                  change 2 ^ (if S_hi.band = 0 then _ else _) =
                    2 * 2 ^ (if S.band = 0 then _ else _)
                  simp only [hbS0, hb_hi, Nat.succ_ne_zero, ↓reduceIte,
                    show S.band + 1 + 3 + refExp δ = (S.band + 3 + refExp δ) + 1 by omega,
                    pow_succ']
                have hpos : 0 < colCount δ S.band := by
                  rw [colCount_eq_two_pow]; positivity
                omega
              have hrow_hi : S_hi.row < refN δ := by
                have := hV_hi.2.2; simp only [show S_hi.band ≠ 0 by omega, ↓reduceIte] at this
                exact this
              have hlt_row : S_hi.row < S.row := by omega
              have hle_r := cellRTop_le_cellRBot_of_lt hV_hi hV (Or.inr ⟨hbeq.symm, hlt_row⟩)
              linarith [hr₀.2, cellRBot_lt_cellRTop δ S]
          have hy0 : (cellBoxCoords δ S (polar r₀ θ₀)).2 = 1 :=
            (cellBoxCoords_snd_eq_iff hV hr' hθ').2.mpr hT
          have hnhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
            hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
          filter_upwards [hnhd] with z hy hz
          rw [cellEval_eq_edgeT D hV (hxc S) hz hy.le, hsp]
          simp only [Bool.false_eq_true, ↓reduceIte, edgeMidT_eq, ← hT, hAI_eq, hmid_eq, hx_eq]
          rfl
      · have hne_b : S.band ≠ S_hi.band := fun h ↦ hsame (by rw [h])
        have hb1 : 1 ≤ S.band ∧ S_hi.band = S.band + 1 := by
          by_cases hb0 : S.band = 0
          · exfalso; apply hsame; rw [hb0]
            have h1 : S_hi.band = 0 ∨ S_hi.band = 1 := by omega
            rcases h1 with h0 | h1
            · rw [h0]
            · rw [h1]; change 16 * refN δ = (if (1 : ℕ) = 0 then _ else _)
              simp only [Nat.one_ne_zero, ↓reduceIte]; norm_num
          · omega
        have hr_top : r₀ = cellRTop δ S :=
          le_antisymm hr'.2 ((cellRTop_le_cellRBot_of_lt hV hV_hi (Or.inl (by omega))).trans hr₀.1)
        have hrow_top : S.row = refN δ - 1 := by
          have hbS0 : S.band ≠ 0 := by omega
          have hbH0 : S_hi.band ≠ 0 := by omega
          have hbot_hi : 1 - 1 / (2 : ℝ) ^ (S.band + 1) ≤ cellRBot δ S_hi := by
            rw [← hb1.2]; change _ ≤ (if S_hi.band = 0 then _ else _)
            simp only [hbH0, ↓reduceIte]
            have : 0 ≤ (S_hi.row : ℝ) / ((2 : ℝ) ^ (S_hi.band + 1) * (refN δ : ℝ)) := by positivity
            linarith
          have htop_S : cellRTop δ S =
              1 - 1 / (2 : ℝ) ^ S.band +
                ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
            change (if S.band = 0 then _ else _) = _; simp only [hbS0, ↓reduceIte]
          have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (S.band + 1) := by positivity
          have hpow : 1 / (2 : ℝ) ^ S.band - 1 / (2 : ℝ) ^ (S.band + 1) =
              1 / (2 : ℝ) ^ (S.band + 1) := by
            rw [pow_succ]; field_simp [(show (2 : ℝ) ^ S.band ≠ 0 by positivity)]; ring
          have hge : (refN δ : ℝ) ≤ ((S.row + 1 : ℕ) : ℝ) := by
            have h1 : 1 / (2 : ℝ) ^ (S.band + 1) ≤
                ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by
              linarith [hr₀.1]
            rw [div_le_div_iff₀ h2 (by positivity)] at h1; nlinarith
          have hgeN : refN δ ≤ S.row + 1 := by exact_mod_cast hge
          have hrow_lt : S.row < refN δ := by
            have := hV.2.2; simp only [hbS0, ↓reduceIte] at this; exact this
          omega
        have hsp : cellSplitTop δ D.maxLevel S = true :=
          cellSplitTop_eq_true_iff.mpr ⟨hb1.1, by have := hV_hi.1; omega, hrow_top⟩
        have hΔ2 : cellΔθ δ S = 2 * cellΔθ δ S_hi := by
          have h1 := colCount_eq_mul_Δθ δ S; have h2 := colCount_eq_mul_Δθ δ S_hi
          have hcol2 : colCount δ S_hi.band = 2 * colCount δ S.band := by
            have hbS0 : S.band ≠ 0 := by omega
            rw [colCount_eq_two_pow, colCount_eq_two_pow]
            change 2 ^ (if S_hi.band = 0 then _ else _) = 2 * 2 ^ (if S.band = 0 then _ else _)
            simp only [hbS0, hb1.2, Nat.succ_ne_zero, ↓reduceIte,
              show S.band + 1 + 3 + refExp δ = (S.band + 3 + refExp δ) + 1 by omega, pow_succ']
          have hcolR : (colCount δ S_hi.band : ℝ) = 2 * (colCount δ S.band : ℝ) := by
            exact_mod_cast hcol2
          rw [hcolR] at h2
          have hMpos : (0 : ℝ) < colCount δ S.band := by
            have := cellΔθ_pos δ S; nlinarith [Real.pi_pos]
          nlinarith
        have hcol_cases : S_hi.col = 2 * S.col ∨ S_hi.col = 2 * S.col + 1 := by
          have hΔhi := cellΔθ_pos δ S_hi
          have h1 : (2 * (S.col : ℝ)) * cellΔθ δ S_hi < ((S_hi.col : ℝ) + 1) * cellΔθ δ S_hi := by
            have ha : (S.col : ℝ) * cellΔθ δ S ≤ θ₀ := hθ'.1
            have hb : θ₀ < ((S_hi.col : ℝ) + 1) * cellΔθ δ S_hi := by
              rw [← hR_cell S_hi]; exact hθ₀_ioo.2
            rw [hΔ2] at ha; linarith
          have h2 : (S_hi.col : ℝ) * cellΔθ δ S_hi < (2 * (S.col : ℝ) + 2) * cellΔθ δ S_hi := by
            have ha : θ₀ ≤ ((S.col : ℝ) + 1) * cellΔθ δ S := by
              rw [← hR_cell S]; exact hθ'.2
            have hb : (S_hi.col : ℝ) * cellΔθ δ S_hi < θ₀ := hθ₀_ioo.1
            rw [hΔ2] at ha; linarith
          have h1' : 2 * (S.col : ℝ) < (S_hi.col : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hΔhi.le
          have h2' : (S_hi.col : ℝ) < 2 * (S.col : ℝ) + 2 := lt_of_mul_lt_mul_right h2 hΔhi.le
          have h1N : 2 * S.col < S_hi.col + 1 := by exact_mod_cast h1'
          have h2N : S_hi.col < 2 * S.col + 2 := by exact_mod_cast h2'
          omega
        have hwrap : ∀ᶠ z in 𝓝 (polar r₀ θ₀),
            polarWrap (cellθMid δ S) (Complex.arg z) =
              polarWrap (cellθMid δ S_hi) (Complex.arg z) := by
          refine polarWrap_eq_polarWrap_near hr₀_pos ?_ ?_
          · have hlen := (cellAngInt δ S).right_sub_left
            have hle : |θ₀ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
              rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ'.1, hθ'.2]
            linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
          · have hlen := (cellAngInt δ S_hi).right_sub_left
            have hle : |θ₀ - cellθMid δ S_hi| ≤ cellΔθ δ S_hi / 2 := by
              rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ₀.1, hθ₀.2]
            linarith [cellΔθ_le_pi_div_4 δ S_hi, Real.pi_pos]
        have hy0 : (cellBoxCoords δ S (polar r₀ θ₀)).2 = 1 :=
          (cellBoxCoords_snd_eq_iff hV hr' hθ').2.mpr hr_top
        have hy_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (15 / 16 : ℝ) < (cellBoxCoords δ S z).2 :=
          hcont2.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by change _ < _; rw [hy0]; norm_num))
        have hcont1 : ContinuousAt (fun z ↦ (cellBoxCoords δ S z).1) (polar r₀ θ₀) :=
          continuous_fst.continuousAt.comp
            (contDiffAt_cellBoxCoords hV ⟨r₀, hr', θ₀, hθ', rfl⟩).continuousAt
        have hLS : (cellAngInt δ S).left = (2 * (S.col : ℝ)) * cellΔθ δ S_hi := by
          change (S.col : ℝ) * cellΔθ δ S = _; rw [hΔ2]; ring
        have hRS : (cellAngInt δ S).right = (2 * (S.col : ℝ) + 2) * cellΔθ δ S_hi := by
          rw [hR_cell S, hΔ2]; ring
        have hmidS : cellθMid δ S = (2 * (S.col : ℝ) + 1) * cellΔθ δ S_hi := by
          rw [cellθMid_eq, hLS, hRS]; ring
        rcases hcol_cases with hcolL | hcolR
        · have hL_eq : (cellAngInt δ S).left = (cellAngInt δ S_hi).left := by
            rw [hLS]; change _ = (S_hi.col : ℝ) * cellΔθ δ S_hi; rw [hcolL]; push_cast; ring
          have hM_eq : cellθMid δ S = (cellAngInt δ S_hi).right := by
            rw [hmidS, hR_cell S_hi, hcolL]; push_cast; ring
          have hTL_eq : edgeMidTL δ S = polar r₀ (cellθMid δ S_hi) := by
            rw [edgeMidTL_eq, ← hr_top, hL_eq, hM_eq, ← cellθMid_eq]
          have hx0_lt : (cellBoxCoords δ S (polar r₀ θ₀)).1 < 0 := by
            rw [cellBoxCoords_polar_mem hV hr' hθ']; dsimp only
            rw [div_neg_iff]; right; refine ⟨?_, cellΔθ_pos δ S⟩
            have : θ₀ < (cellAngInt δ S_hi).right := hθ₀_ioo.2
            linarith [hM_eq]
          have hx_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), (cellBoxCoords δ S z).1 < 0 :=
            hcont1.preimage_mem_nhds (isOpen_Iio.mem_nhds hx0_lt)
          filter_upwards [hy_nhd, hx_nhd, hwrap] with z hy hx hw hz
          rw [cellEval_eq_edgeT D hV (hxc S) hz hy.le, hsp]
          simp only [↓reduceIte, hx, ← hr_top, hL_eq, hM_eq, hTL_eq]
          congr 1
          change 2 * (polarWrap (cellθMid δ S) (Complex.arg z) - cellθMid δ S) / cellΔθ δ S + 1 =
            (2 * (polarWrap (cellθMid δ S_hi) (Complex.arg z) - cellθMid δ S_hi) /
              cellΔθ δ S_hi + 1) / 2
          rw [hw, hΔ2, cellθMid_eq, ← hL_eq, ← hM_eq]
          have hne := (cellΔθ_pos δ S_hi).ne'
          rw [hmidS, hLS]; field_simp [hne]; ring
        · have hM_eq : cellθMid δ S = (cellAngInt δ S_hi).left := by
            rw [hmidS]; change _ = (S_hi.col : ℝ) * cellΔθ δ S_hi; rw [hcolR]; push_cast; ring
          have hR_eq : (cellAngInt δ S).right = (cellAngInt δ S_hi).right := by
            rw [hRS, hR_cell S_hi, hcolR]; push_cast; ring
          have hTR_eq : edgeMidTR δ S = polar r₀ (cellθMid δ S_hi) := by
            rw [edgeMidTR_eq, ← hr_top, hM_eq, hR_eq, ← cellθMid_eq]
          have hx0_gt : 0 < (cellBoxCoords δ S (polar r₀ θ₀)).1 := by
            rw [cellBoxCoords_polar_mem hV hr' hθ']; dsimp only
            rw [div_pos_iff]; left; refine ⟨?_, cellΔθ_pos δ S⟩
            have : (cellAngInt δ S_hi).left < θ₀ := hθ₀_ioo.1
            linarith [hM_eq]
          have hx_nhd : ∀ᶠ z in 𝓝 (polar r₀ θ₀), 0 < (cellBoxCoords δ S z).1 :=
            hcont1.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx0_gt)
          filter_upwards [hy_nhd, hx_nhd, hwrap] with z hy hx hw hz
          rw [cellEval_eq_edgeT D hV (hxc S) hz hy.le, hsp]
          simp only [↓reduceIte, not_lt.mpr hx.le, ← hr_top, hM_eq, hR_eq, hTR_eq]
          congr 1
          change 2 * (polarWrap (cellθMid δ S) (Complex.arg z) - cellθMid δ S) / cellΔθ δ S =
            (2 * (polarWrap (cellθMid δ S_hi) (Complex.arg z) - cellθMid δ S_hi) /
              cellΔθ δ S_hi + 1) / 2
          rw [hw, hΔ2, cellθMid_eq, ← hM_eq, ← hR_eq]
          have hne := (cellΔθ_pos δ S_hi).ne'
          rw [hmidS, hRS]; field_simp [hne]; ring
  · intro c hc hzT
    rcases hzT with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (rTopGrid_pos K₀) hr'.1
    obtain ⟨rfl, hmod⟩ := (polar_eq_polar_iff hr₀_pos hr'_pos).mp hpol
    have hr_top : r₀ = rTopGrid K₀ := le_antisymm (hr₀.2.trans (cellRTop_le_rTopGrid hV_hi)) hr'.1
    have hbK : S_hi.band = K₀ := by
      by_contra hne
      have hlt : S_hi.band < K₀ := lt_of_le_of_ne hV_hi.1 hne
      have htop1 : cellRTop δ S_hi ≤ 1 - 1 / (2 : ℝ) ^ (S_hi.band + 1) := by
        by_cases hb0 : S_hi.band = 0
        · rw [hb0]; norm_num; exact cellRTop_le_half_of_band_zero hV_hi hb0
        · have hsub := cellSet_subset_parentCoarse hV_hi (by omega)
          have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S_hi))
            (hsub (edgeMidT_mem_cellSet δ S_hi))
          rw [mem_closedBall_zero_iff, edgeMidT_eq,
            norm_polar ((cellRBot_pos hV_hi).trans (cellRBot_lt_cellRTop δ S_hi)).le] at hnorm
          exact hnorm
      have hpow : (2 : ℝ) ^ (S_hi.band + 1) < (2 : ℝ) ^ (K₀ + 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) < 1 / (2 : ℝ) ^ (S_hi.band + 1) :=
        div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
      rw [rTopGrid_eq] at hr_top; linarith [hr₀.2]
    have hV_c : ValidCell δ K₀ ⟨K₀, refN δ - 1, c⟩ := by
      refine ⟨le_rfl, hc, ?_⟩
      simp only [show K₀ ≠ 0 by have := D.hmaxLevel; omega, ↓reduceIte]
      exact Nat.sub_lt (refN_pos δ) Nat.one_pos
    have hθ'eq : θ' = θ₀ := hθ_eq_of_mem hV_c hθ' hmod
    rcases hθ'eq.symm with rfl
    have hc_eq : c = S_hi.col := by
      by_contra hne
      have hc_hi : S_hi.col < colCount δ K₀ := by rw [← hbK]; exact hV_hi.2.1
      have hAI : cellAngInt δ ⟨K₀, S_hi.row, S_hi.col⟩ = cellAngInt δ S_hi := by
        cases S_hi; dsimp only at hbK; rw [hbK]
      have hend := sameBand_diffCol_endpoints hc_hi hc (Ne.symm hne) (by rwa [hAI]) hθ' ⟨0, by ring⟩
      rw [hAI] at hend
      rcases hend with ⟨hR, _⟩ | ⟨hL, _⟩
      · linarith [hθ₀_ioo.2]
      · linarith [hθ₀_ioo.1]
    subst hc_eq
    have hAI_eq : cellAngInt δ ⟨K₀, refN δ - 1, S_hi.col⟩ = cellAngInt δ S_hi := by
      cases S_hi; dsimp only at hbK; rw [hbK]; rfl
    have hrt_c : cellRTop δ ⟨K₀, refN δ - 1, S_hi.col⟩ = r₀ := by
      rw [hr_top]; exact cellRTop_topRow_eq_rTopGrid D.hmaxLevel
    refine Filter.Eventually.of_forall fun z _ ↦ ?_
    rw [topStripEval_eq]; dsimp only
    rw [← cellBoxCoords_fst_add_one_div_two, edgeMidT_eq, hrt_c]
    have hmid : cellθMid δ ⟨K₀, refN δ - 1, S_hi.col⟩ = cellθMid δ S_hi := by
      rw [cellθMid_eq, cellθMid_eq, hAI_eq]
    have hx_eq : (cellBoxCoords δ ⟨K₀, refN δ - 1, S_hi.col⟩ z).1 =
        (cellBoxCoords δ S_hi z).1 := by
      change 2 * (polarWrap (cellθMid δ ⟨K₀, refN δ - 1, S_hi.col⟩) (Complex.arg z) -
          cellθMid δ ⟨K₀, refN δ - 1, S_hi.col⟩) / cellΔθ δ ⟨K₀, refN δ - 1, S_hi.col⟩ =
        2 * (polarWrap (cellθMid δ S_hi) (Complex.arg z) - cellθMid δ S_hi) / cellΔθ δ S_hi
      rw [hmid, cellΔθ_eq, cellΔθ_eq, hAI_eq]
    rw [hAI_eq, hmid, hx_eq]

/-! ### Section 2: Global `C²` Regularity and Support-Aware `∂̄` Bounds -/

/-- Uniform derivative constant `M₀(δ)` controlling `‖∂̄ (rawSkeleton D xc) z 1‖ * len(S)` on
boundary cells and mixed top strips. -/
def skeletonM0 (δ : ℝ) : ℝ :=
  4 * (refN δ : ℝ) * frameDerivConst * (1 + |Real.log ((15 / 16) * epsLo δ)|)

lemma skeletonM0_pos (δ : ℝ) : 0 < skeletonM0 δ := by
  unfold skeletonM0
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hF : (0 : ℝ) < frameDerivConst := by change (0 : ℝ) < 6400; norm_num
  have hL : 0 < 1 + |Real.log ((15 / 16) * epsLo δ)| := by
    linarith [abs_nonneg (Real.log ((15 / 16) * epsLo δ))]
  positivity

@[simp]
lemma skeletonM0_ne_zero (δ : ℝ) : skeletonM0 δ ≠ 0 := (skeletonM0_pos δ).ne'

private lemma contDiffAt_and_dbar_const_or_holo {R₀ : ℝ} {g₁ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) R₀)
    (b : Bool) :
    ContDiffAt ℝ 2 (fun z ↦ if b then (1 : ℂ) else g₁ z) z₀ ∧
      TauCeti.conjWirtingerDeriv (fun z ↦ if b then (1 : ℂ) else g₁ z) z₀ 1 = 0 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hana : AnalyticAt ℂ g₁ z₀ :=
      hg₁.analyticAt (isOpen_ball.mem_nhds hz₀)
    exact ⟨(hana.contDiffAt (n := 2)).restrict_scalars ℝ,
      conjWirtingerDeriv_holo_apply (hg₁.differentiableAt (isOpen_ball.mem_nhds hz₀))⟩
  · simp only [↓reduceIte]
    exact ⟨contDiffAt_const,
      conjWirtingerDeriv_holo_apply (differentiableAt_const (1 : ℂ))⟩

private lemma inv_Δr_add_inv_rΔθ_le {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S)
    {r₀ : ℝ} (hr₀ : cellRBot δ S ≤ r₀) :
    1 / cellΔr δ S + 1 / (r₀ * cellΔθ δ S) ≤ 4 * (refN δ : ℝ) / (cellAngInt δ S).len := by
  have hΔθ := cellΔθ_pos δ S
  have hΔr := cellΔr_eq_two_div_pi_mul_Δθ δ S
  have hN : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
  have hr_ge : 1 / (2 * (refN δ : ℝ)) ≤ r₀ := (cellRBot_ge_rMin hV).trans hr₀
  have hr_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr_ge
  have h1 : 1 / cellΔr δ S ≤ 2 / cellΔθ δ S := by
    rw [hΔr, show 1 / (2 / π * cellΔθ δ S) = (π / 2) / cellΔθ δ S by
      field_simp [Real.pi_ne_zero, hΔθ.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hΔθ.le
  have h2 : 1 / (r₀ * cellΔθ δ S) ≤ (2 * (refN δ : ℝ)) / cellΔθ δ S := by
    rw [div_le_div_iff₀ (by positivity) hΔθ]
    have hmul : 1 ≤ 2 * (refN δ : ℝ) * r₀ := by
      have := mul_le_mul_of_nonneg_left hr_ge (show (0 : ℝ) ≤ 2 * (refN δ : ℝ) by positivity)
      have hne : (2 * (refN δ : ℝ)) ≠ 0 := by positivity
      field_simp [hne] at this; linarith
    nlinarith [hΔθ]
  rw [← cellΔθ_eq, show 4 * (refN δ : ℝ) / cellΔθ δ S =
    (2 * (refN δ : ℝ) + 2 * (refN δ : ℝ)) / cellΔθ δ S by ring]
  have h3 : (2 + 2 * (refN δ : ℝ)) / cellΔθ δ S ≤
      (2 * (refN δ : ℝ) + 2 * (refN δ : ℝ)) / cellΔθ δ S :=
    div_le_div_of_nonneg_right (by linarith) hΔθ.le
  linarith [add_div (2 : ℝ) (2 * (refN δ : ℝ)) (cellΔθ δ S)]

private lemma fourteen_le_frameDerivConst : (14 : ℝ) ≤ frameDerivConst := by
  change (14 : ℝ) ≤ 6400; norm_num

/-- **Global `C²` regularity and support-aware `∂̄` estimate** for `rawSkeleton D xc` on
`ball 0 (1 + D.sigma)` away from boundary-cell puncture centers. -/
theorem contDiffAt_and_dbar_rawSkeleton {R₀ δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    {xc : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) (1 + D.sigma))
    (hnpunc : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
      frameZeta (xc S) (cellBoxCoords δ S z₀) ≠ 0) :
    ContDiffAt ℝ 2 (rawSkeleton D xc) z₀ ∧
    (‖g₁ z₀‖ ≤ 1 →
      (∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
        1 / 16 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z₀)‖) →
      TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1 = 0 ∨
      (∃ S, IsBdyCell δ D.maxLevel D.inDom S ∧ z₀ ∈ cellSet δ S ∧
        ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1‖ ≤
          skeletonM0 δ / (cellAngInt δ S).len) ∨
      (∃ c < colCount δ D.maxLevel, z₀ ∈ topStripSet δ D.maxLevel D.sigma c ∧
        vLabel δ D.maxLevel D.inDom
            (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).left) ≠
          vLabel δ D.maxLevel D.inDom
            (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).right) ∧
        ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1‖ ≤
          skeletonM0 δ / (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).len)) := by
  classical
  set K₀ := D.maxLevel
  have hz₀_R₀ : z₀ ∈ ball (0 : ℂ) R₀ := ball_subset_ball hR₀ hz₀
  have hg₁_nhd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g₁ z := by
    filter_upwards [isOpen_ball.mem_nhds hz₀_R₀] with z hz
    exact hg₁.differentiableAt (isOpen_ball.mem_nhds hz)
  have hc₀_pos : 0 < (15 / 16 : ℝ) * epsLo δ := by linarith [epsLo_pos δ]
  have hL₀_pos : 0 < 1 + |Real.log ((15 / 16) * epsLo δ)| := by
    linarith [abs_nonneg (Real.log ((15 / 16) * epsLo δ))]
  have hN_ge : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
  have hsame_interp : ∀ (b : Bool) (t : ℝ) (w₀ w : ℂ),
      edgeInterp b b t w₀ w = if b then (1 : ℂ) else w := fun b t w₀ w ↦ by
    cases b
    · exact edgeInterp_false_false t w₀ w
    · exact edgeInterp_true_true t w₀ w
  have hwrap_eq : ∀ {f : ℂ → ℂ}, rawSkeleton D xc =ᶠ[𝓝 z₀] f →
      TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1 =
        TauCeti.conjWirtingerDeriv f z₀ 1 := fun {f} hev ↦ by
    rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq, ← TauCeti.conjWirtingerDeriv_apply]
  -- Case 1: Core disk `‖z₀‖ ≤ rMin δ`
  by_cases hcore : z₀ ∈ closedBall (0 : ℂ) (rMin δ)
  · have hev := rawSkeleton_local_core D hxc hcore
    obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀
      (@decide D.coreIn (Classical.propDecidable _))
    exact ⟨hcd.congr_of_eventuallyEq hev, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev, hdbar])⟩
  -- Case 2: Above the refined grid `rTopGrid K₀ < ‖z₀‖`
  by_cases hgt : rTopGrid K₀ < ‖z₀‖
  · rcases rawSkeleton_local_above_grid D hxc hz₀ hgt with ⟨b, hev⟩ | ⟨c, hc, hzT, hev⟩
    · obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ b
      exact ⟨hcd.congr_of_eventuallyEq hev, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev, hdbar])⟩
    · set S_c : RefCell := ⟨K₀, refN δ - 1, c⟩
      set lL := vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).left)
      set lR := vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).right)
      have hrt : cellRTop δ S_c = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
      by_cases hmix : lL = lR
      · have hev2 : rawSkeleton D xc =ᶠ[𝓝 z₀] fun z ↦ if lL then 1 else g₁ z := by
          refine hev.trans (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [topStripEval_eq]; dsimp only; rw [hrt]
          change edgeInterp lL lR _ _ _ = _
          rw [hmix, hsame_interp]
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ lL
        exact ⟨hcd.congr_of_eventuallyEq hev2, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev2, hdbar])⟩
      · rcases hzT with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (rTopGrid_pos K₀) hr₀.1
        have hθ_lt : |θ₀ - cellθMid δ S_c| < π := by
          have hlen := (cellAngInt δ S_c).right_sub_left
          have hle : |θ₀ - cellθMid δ S_c| ≤ cellΔθ δ S_c / 2 := by
            rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ₀.1, hθ₀.2]
          linarith [cellΔθ_le_pi_div_4 δ S_c, Real.pi_pos]
        have hmid_mem : edgeMidT δ S_c ∈ topStripSet δ K₀ D.sigma c :=
          ⟨rTopGrid K₀, ⟨le_rfl, by linarith [rTopGrid_lt_one K₀, D.hsigma_pos]⟩,
            cellθMid δ S_c, ⟨(cellθMid_mem_Ioo δ S_c).1.le, (cellθMid_mem_Ioo δ S_c).2.le⟩,
            by rw [edgeMidT_eq, hrt]⟩
        have hbd_z := norm_ge_of_topStrip_mixed D hc hmix ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
        have hbd_m := norm_ge_of_topStrip_mixed D hc hmix hmid_mem
        have hw₀ : g₁ (edgeMidT δ S_c) ≠ 0 := norm_pos_iff.mp (hc₀_pos.trans_le hbd_m.1)
        have hosc : ‖g₁ (polar r₀ θ₀) - g₁ (edgeMidT δ S_c)‖ < ‖g₁ (edgeMidT δ S_c)‖ := by
          have h1 := hbd_z.2 (edgeMidT δ S_c) hmid_mem
          linarith [epsLo_pos δ, hbd_m.1]
        have hev_edge : rawSkeleton D xc =ᶠ[𝓝 (polar r₀ θ₀)]
            fun z ↦ edgeInterp lL lR (((cellBoxCoords δ S_c z).1 + 1) / 2)
              (g₁ (edgeMidT δ S_c)) (g₁ z) := by
          refine hev.trans (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [topStripEval_eq]; dsimp only
          rw [hrt, ← cellBoxCoords_fst_add_one_div_two]
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeInterp_horiz (lu := lL) (lv := lR)
          hr₀_pos (cellΔr_pos δ S_c) (cellΔθ_pos δ S_c) hθ_lt hc₀_pos hw₀ hg₁_nhd hbd_z.1 hosc
        refine ⟨hcd.congr_of_eventuallyEq hev_edge, fun hg_hi _ ↦ Or.inr (Or.inr ?_)⟩
        refine ⟨c, hc, ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩, hmix, ?_⟩
        rw [hwrap_eq hev_edge]
        refine (hdbar hg_hi).trans ?_
        have hhalf : (1 / 2 : ℝ) ≤ r₀ := by
          have h1 : (1 / 2 : ℝ) ≤ rTopGrid K₀ := by
            rw [rTopGrid_eq]
            have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) :=
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow]
          linarith [hr₀.1]
        have hΔθ := cellΔθ_pos δ S_c
        have h1 : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) / (r₀ * cellΔθ δ S_c) ≤
            28 * (1 + |Real.log ((15 / 16) * epsLo δ)|) / cellΔθ δ S_c := by
          rw [div_le_div_iff₀ (by positivity) hΔθ]
          have h2r : (1 : ℝ) ≤ 2 * r₀ := by linarith
          have hprod : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) * cellΔθ δ S_c ≤
              (2 * r₀) * (14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) * cellΔθ δ S_c) :=
            le_mul_of_one_le_left (by positivity) h2r
          linarith
        refine h1.trans ?_
        rw [← cellΔθ_eq, skeletonM0]
        refine div_le_div_of_nonneg_right ?_ hΔθ.le
        have hF := fourteen_le_frameDerivConst
        have hcoeff : (28 : ℝ) ≤ 4 * (refN δ : ℝ) * frameDerivConst := by nlinarith [hN_ge, hF]
        exact mul_le_mul_of_nonneg_right hcoeff hL₀_pos.le
  -- Case 3: Inside the refined grid (`rMin δ < ‖z₀‖ ≤ rTopGrid K₀`), choose max-band cell `S_hi`
  push Not at hgt
  have hcells_ne : ((allValidCells δ K₀).filter (fun S ↦ z₀ ∈ cellSet δ S)).Nonempty := by
    rcases mem_grid_cover D.hmaxLevel (ball_subset_closedBall hz₀) with
      h1 | ⟨S, hV, hzS⟩ | ⟨c, hc, hzT⟩
    · exact absurd h1 hcore
    · exact ⟨S, Finset.mem_filter.mpr ⟨mem_allValidCells_iff.mpr hV, hzS⟩⟩
    · rcases hzT with ⟨r, hr, θ, hθ, rfl⟩
      have hr_eq : r = rTopGrid K₀ := by
        rw [norm_polar ((rTopGrid_pos K₀).le.trans hr.1)] at hgt; exact le_antisymm hgt hr.1
      set S_c : RefCell := ⟨K₀, refN δ - 1, c⟩
      have hV_c : ValidCell δ K₀ S_c := ⟨le_rfl, hc, by
        dsimp only [S_c]
        simp only [show K₀ ≠ 0 by have := D.hmaxLevel; omega, ↓reduceIte]
        exact Nat.sub_lt (refN_pos δ) Nat.one_pos⟩
      have hrt : cellRTop δ S_c = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
      have hzS : polar r θ ∈ cellSet δ S_c :=
        ⟨r, ⟨by rw [hr_eq, ← hrt]; exact (cellRBot_lt_cellRTop δ S_c).le,
          by rw [hr_eq, hrt]⟩, θ, hθ, rfl⟩
      exact ⟨S_c, Finset.mem_filter.mpr ⟨mem_allValidCells_iff.mpr hV_c, hzS⟩⟩
  obtain ⟨S_hi, hS_hi_mem, hS_hi_max⟩ := Finset.exists_max_image _ (fun S : RefCell ↦ S.band)
    hcells_ne
  have hV_hi : ValidCell δ K₀ S_hi := mem_allValidCells_iff.mp (Finset.mem_filter.mp hS_hi_mem).1
  have hz_hi : z₀ ∈ cellSet δ S_hi := (Finset.mem_filter.mp hS_hi_mem).2
  have hmax : ∀ S, ValidCell δ K₀ S → z₀ ∈ cellSet δ S → S.band ≤ S_hi.band := fun S hV hzS ↦
    hS_hi_max S (Finset.mem_filter.mpr ⟨mem_allValidCells_iff.mpr hV, hzS⟩)
  have hle_bc := cellBoxCoords_mem_Icc_of_mem_cellSet hV_hi hz_hi
  have hx_le : |(cellBoxCoords δ S_hi z₀).1| ≤ 1 := hle_bc.1
  have hy_le : |(cellBoxCoords δ S_hi z₀).2| ≤ 1 := hle_bc.2
  rcases hx_le.lt_or_eq with hx_lt | hx_eq
  · rcases hy_le.lt_or_eq with hy_lt | hy_eq
    · -- Subcase 3a: Strict interior of `S_hi` (`|x| < 1 ∧ |y| < 1`)
      have huniq := mem_cellSet_interior_unique (σ := D.sigma) hV_hi hz_hi hx_lt hy_lt
      have hev : rawSkeleton D xc =ᶠ[𝓝 z₀] cellEval δ K₀ D.inDom g₁ xc S_hi := by
        refine rawSkeleton_eq_of_pieces_eventually D hxc hz₀
          (fun h ↦ absurd h hcore) ?_ (fun c hc h ↦ absurd h (huniq.2.2 c hc))
        intro S hV hzS
        by_cases hEq : S = S_hi
        · subst hEq; exact Filter.Eventually.of_forall fun _ _ ↦ rfl
        · exact absurd hzS (huniq.2.1 S hV hEq)
      by_cases hB : IsBdyCell δ K₀ D.inDom S_hi
      · have hev_m : rawSkeleton D xc =ᶠ[𝓝 z₀]
            cellModelPolar (cellSpec δ K₀ D.inDom g₁ xc S_hi)
              (cellRMid δ S_hi) (cellΔr δ S_hi) (cellθMid δ S_hi) (cellΔθ δ S_hi)
              (g₁ (cellCenter δ S_hi)) g₁ := by
          refine hev.trans (Filter.Eventually.of_forall fun z ↦ ?_)
          exact cellEval_eq_of_bdy hB z
        rcases hz_hi with ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (cellRBot_pos hV_hi) hr₀.1
        have hθ_lt : |θ₀ - cellθMid δ S_hi| < π := by
          have hlen := (cellAngInt δ S_hi).right_sub_left
          have hle : |θ₀ - cellθMid δ S_hi| ≤ cellΔθ δ S_hi / 2 := by
            rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ₀.1, hθ₀.2]
          linarith [cellΔθ_le_pi_div_4 δ S_hi, Real.pi_pos]
        have hbc := cellBoxCoords_polar_mem hV_hi hr₀ hθ₀
        have hx17 : |2 * (θ₀ - cellθMid δ S_hi) / cellΔθ δ S_hi| < 17 / 16 := by
          rw [hbc] at hx_lt; dsimp only at hx_lt; linarith
        have hy17 : |2 * (r₀ - cellRMid δ S_hi) / cellΔr δ S_hi| < 17 / 16 := by
          rw [hbc] at hy_lt; dsimp only at hy_lt; linarith
        have hζ_ne : frameZeta (cellSpec δ K₀ D.inDom g₁ xc S_hi).xc
            (2 * (θ₀ - cellθMid δ S_hi) / cellΔθ δ S_hi,
              2 * (r₀ - cellRMid δ S_hi) / cellΔr δ S_hi) ≠ 0 := by
          have h := hnpunc S_hi hB ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
          rwa [hbc] at h
        have hcen_mem : cellCenter δ S_hi ∈ cellSet δ S_hi := cellCenter_mem_cellSet δ S_hi
        have hwS : g₁ (cellCenter δ S_hi) ≠ 0 :=
          norm_pos_iff.mp (hc₀_pos.trans_le (norm_ge_of_bdyCell D hB hcen_mem))
        have hosc := osc_lt_norm_of_bdyCell D hB ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩ hcen_mem
        have hcd := contDiffAt_cellModelPolar (cellSpec_valid D hB (hxc S_hi))
          hr₀_pos hθ_lt hx17 hy17 hζ_ne hwS hg₁_nhd hosc
        refine ⟨hcd.congr_of_eventuallyEq hev_m, fun hg_hi hζ_ge ↦ Or.inr (Or.inl ?_)⟩
        refine ⟨S_hi, hB, ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩, ?_⟩
        rw [hwrap_eq hev_m]
        have hζ16 : 1 / 16 ≤ ‖frameZeta (cellSpec δ K₀ D.inDom g₁ xc S_hi).xc
            (2 * (θ₀ - cellθMid δ S_hi) / cellΔθ δ S_hi,
              2 * (r₀ - cellRMid δ S_hi) / cellΔr δ S_hi)‖ := by
          have h := hζ_ge S_hi hB ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
          rwa [hbc] at h
        have hdbar := norm_conjWirtingerDeriv_cellModelPolar_le (cellSpec_valid D hB (hxc S_hi))
          hr₀_pos (cellΔr_pos δ S_hi) (cellΔθ_pos δ S_hi) hθ_lt hx17 hy17 hζ16 hc₀_pos hwS
          hg₁_nhd.self_of_nhds (norm_ge_of_bdyCell D hB ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩) hg_hi hosc
        refine hdbar.trans ?_
        have hinv := inv_Δr_add_inv_rΔθ_le hV_hi hr₀.1
        have hF_nn : (0 : ℝ) ≤ frameDerivConst := by linarith [fourteen_le_frameDerivConst]
        have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ frameDerivConst *
          (1 + |Real.log ((15 / 16) * epsLo δ)|) by positivity)
        have h2 : frameDerivConst * (1 + |Real.log ((15 / 16) * epsLo δ)|) *
            (4 * (refN δ : ℝ) / (cellAngInt δ S_hi).len) =
            skeletonM0 δ / (cellAngInt δ S_hi).len := by unfold skeletonM0; ring
        linarith
      · -- Non-boundary cell interior: identically `1` or `g₁`
        by_cases hin : D.inDom S_hi
        · have hev1 : rawSkeleton D xc =ᶠ[𝓝 z₀] fun z ↦ if true then (1 : ℂ) else g₁ z :=
            hev.trans (Filter.Eventually.of_forall fun z ↦ cellEval_eq_of_inDom_not_bdy hin hB z)
          obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ true
          exact ⟨hcd.congr_of_eventuallyEq hev1, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev1, hdbar])⟩
        · have hev0 : rawSkeleton D xc =ᶠ[𝓝 z₀] fun z ↦ if false then (1 : ℂ) else g₁ z :=
            hev.trans (Filter.Eventually.of_forall fun z ↦ cellEval_eq_of_not_inDom hin z)
          obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ false
          exact ⟨hcd.congr_of_eventuallyEq hev0, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev0, hdbar])⟩
    · -- Subcase 3b: Horizontal edge interior (`|x| < 1 ∧ |y| = 1`)
      obtain ⟨r₀, θ₀, hr₀_end, hθ₀_ioo, rfl, hev⟩ :=
        rawSkeleton_local_horiz_edge D hxc hz₀ hcore hV_hi hz_hi hmax hx_lt hy_eq
      set lL := vLabel δ K₀ D.inDom (polar r₀ (cellAngInt δ S_hi).left)
      set lR := vLabel δ K₀ D.inDom (polar r₀ (cellAngInt δ S_hi).right)
      by_cases hmix : lL = lR
      · have hev2 : rawSkeleton D xc =ᶠ[𝓝 (polar r₀ θ₀)] fun z ↦ if lL then 1 else g₁ z := by
          refine hev.trans (Filter.Eventually.of_forall fun z ↦ ?_)
          change edgeInterp lL lR _ _ _ = _; rw [hmix, hsame_interp]
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ lL
        exact ⟨hcd.congr_of_eventuallyEq hev2, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev2, hdbar])⟩
      · have hr₀_mem : r₀ ∈ Icc (cellRBot δ S_hi) (cellRTop δ S_hi) := by
          rcases hr₀_end with rfl | rfl
          · exact ⟨le_rfl, (cellRBot_lt_cellRTop δ S_hi).le⟩
          · exact ⟨(cellRBot_lt_cellRTop δ S_hi).le, le_rfl⟩
        have hB : IsBdyCell δ K₀ D.inDom S_hi := isBdyCell_of_vLabel_ne hV_hi
          ⟨r₀, hr₀_mem, (cellAngInt δ S_hi).left, ⟨le_rfl, (cellAngInt δ S_hi).left_lt_right.le⟩,
            rfl⟩
          ⟨r₀, hr₀_mem, (cellAngInt δ S_hi).right, ⟨(cellAngInt δ S_hi).left_lt_right.le, le_rfl⟩,
            rfl⟩ hmix
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (cellRBot_pos hV_hi) hr₀_mem.1
        have hθ_lt : |θ₀ - cellθMid δ S_hi| < π := by
          have hlen := (cellAngInt δ S_hi).right_sub_left
          have hle : |θ₀ - cellθMid δ S_hi| ≤ cellΔθ δ S_hi / 2 := by
            rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ₀_ioo.1, hθ₀_ioo.2]
          linarith [cellΔθ_le_pi_div_4 δ S_hi, Real.pi_pos]
        have hmid_mem : polar r₀ (cellθMid δ S_hi) ∈ cellSet δ S_hi :=
          ⟨r₀, hr₀_mem, cellθMid δ S_hi,
            ⟨(cellθMid_mem_Ioo δ S_hi).1.le, (cellθMid_mem_Ioo δ S_hi).2.le⟩, rfl⟩
        have hw₀ : g₁ (polar r₀ (cellθMid δ S_hi)) ≠ 0 :=
          norm_pos_iff.mp (hc₀_pos.trans_le (norm_ge_of_bdyCell D hB hmid_mem))
        have hosc := osc_lt_norm_of_bdyCell D hB hz_hi hmid_mem
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeInterp_horiz (lu := lL) (lv := lR)
          hr₀_pos (cellΔr_pos δ S_hi) (cellΔθ_pos δ S_hi) hθ_lt hc₀_pos hw₀ hg₁_nhd
          (norm_ge_of_bdyCell D hB hz_hi) hosc
        refine ⟨hcd.congr_of_eventuallyEq hev, fun hg_hi _ ↦ Or.inr (Or.inl ?_)⟩
        refine ⟨S_hi, hB, hz_hi, ?_⟩
        rw [hwrap_eq hev]
        refine (hdbar hg_hi).trans ?_
        have hinv := inv_Δr_add_inv_rΔθ_le hV_hi hr₀_mem.1
        have h1 : 1 / (r₀ * cellΔθ δ S_hi) ≤ 4 * (refN δ : ℝ) / (cellAngInt δ S_hi).len := by
          have : 0 ≤ 1 / cellΔr δ S_hi := div_nonneg zero_le_one (cellΔr_pos δ S_hi).le
          linarith
        have hF := fourteen_le_frameDerivConst
        have h2 : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) / (r₀ * cellΔθ δ S_hi) =
            14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) * (1 / (r₀ * cellΔθ δ S_hi)) := by ring
        rw [h2, skeletonM0]
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 14 *
          (1 + |Real.log ((15 / 16) * epsLo δ)|) by positivity)
        have h4 : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) *
            (4 * (refN δ : ℝ) / (cellAngInt δ S_hi).len) ≤
            4 * (refN δ : ℝ) * frameDerivConst * (1 + |Real.log ((15 / 16) * epsLo δ)|) /
              (cellAngInt δ S_hi).len := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (cellAngInt δ S_hi).len_pos.le
          have hcoeff : 14 * (4 * (refN δ : ℝ)) ≤ 4 * (refN δ : ℝ) * frameDerivConst := by
            nlinarith [hN_ge, hF]
          have hmul := mul_le_mul_of_nonneg_right hcoeff hL₀_pos.le
          linarith
        linarith
  · rcases hy_le.lt_or_eq with hy_lt | hy_eq
    · -- Subcase 3c: Vertical edge interior (`|x| = 1 ∧ |y| < 1`)
      obtain ⟨r₀, θ₀, hr₀_ioo, hθ₀_end, rfl, hev⟩ :=
        rawSkeleton_local_vert_edge D hxc hz₀ hcore hV_hi hz_hi hx_eq hy_lt
      set lB := vLabel δ K₀ D.inDom (polar (cellRBot δ S_hi) θ₀)
      set lT := vLabel δ K₀ D.inDom (polar (cellRTop δ S_hi) θ₀)
      by_cases hmix : lB = lT
      · have hev2 : rawSkeleton D xc =ᶠ[𝓝 (polar r₀ θ₀)] fun z ↦ if lB then 1 else g₁ z := by
          refine hev.trans (Filter.Eventually.of_forall fun z ↦ ?_)
          change edgeInterp lB lT _ _ _ = _; rw [hmix, hsame_interp]
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀ lB
        exact ⟨hcd.congr_of_eventuallyEq hev2, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev2, hdbar])⟩
      · have hθ₀_mem : θ₀ ∈ (cellAngInt δ S_hi).toIcc := by
          rcases hθ₀_end with rfl | rfl
          · exact ⟨le_rfl, (cellAngInt δ S_hi).left_lt_right.le⟩
          · exact ⟨(cellAngInt δ S_hi).left_lt_right.le, le_rfl⟩
        have hB : IsBdyCell δ K₀ D.inDom S_hi := isBdyCell_of_vLabel_ne hV_hi
          ⟨cellRBot δ S_hi, ⟨le_rfl, (cellRBot_lt_cellRTop δ S_hi).le⟩, θ₀, hθ₀_mem, rfl⟩
          ⟨cellRTop δ S_hi, ⟨(cellRBot_lt_cellRTop δ S_hi).le, le_rfl⟩, θ₀, hθ₀_mem, rfl⟩ hmix
        have hr₀_pos : 0 < r₀ := (cellRBot_pos hV_hi).trans hr₀_ioo.1
        have hθ_lt : |θ₀ - cellθMid δ S_hi| < π := by
          have hlen := (cellAngInt δ S_hi).right_sub_left
          have hle : |θ₀ - cellθMid δ S_hi| ≤ cellΔθ δ S_hi / 2 := by
            rw [cellθMid_eq, cellΔθ_eq, abs_le]; constructor <;> linarith [hθ₀_mem.1, hθ₀_mem.2]
          linarith [cellΔθ_le_pi_div_4 δ S_hi, Real.pi_pos]
        have hmid_mem : polar (cellRMid δ S_hi) θ₀ ∈ cellSet δ S_hi :=
          ⟨cellRMid δ S_hi,
            by rw [cellRMid_eq]; constructor <;> linarith [cellRBot_lt_cellRTop δ S_hi],
            θ₀, hθ₀_mem, rfl⟩
        have hw₀ : g₁ (polar (cellRMid δ S_hi) θ₀) ≠ 0 :=
          norm_pos_iff.mp (hc₀_pos.trans_le (norm_ge_of_bdyCell D hB hmid_mem))
        have hosc := osc_lt_norm_of_bdyCell D hB hz_hi hmid_mem
        obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_edgeInterp_vert (lu := lB) (lv := lT)
          hr₀_pos (cellΔr_pos δ S_hi) (cellΔθ_pos δ S_hi) hθ_lt hc₀_pos hw₀ hg₁_nhd
          (norm_ge_of_bdyCell D hB hz_hi) hosc
        refine ⟨hcd.congr_of_eventuallyEq hev, fun hg_hi _ ↦ Or.inr (Or.inl ?_)⟩
        refine ⟨S_hi, hB, hz_hi, ?_⟩
        rw [hwrap_eq hev]
        refine (hdbar hg_hi).trans ?_
        have hinv := inv_Δr_add_inv_rΔθ_le hV_hi hr₀_ioo.1.le
        have h1 : 1 / cellΔr δ S_hi ≤ 4 * (refN δ : ℝ) / (cellAngInt δ S_hi).len := by
          have : 0 ≤ 1 / (r₀ * cellΔθ δ S_hi) :=
            div_nonneg zero_le_one (mul_nonneg hr₀_pos.le (cellΔθ_pos δ S_hi).le)
          linarith
        have hF := fourteen_le_frameDerivConst
        have h2 : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) / cellΔr δ S_hi =
            14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) * (1 / cellΔr δ S_hi) := by ring
        rw [h2, skeletonM0]
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 14 *
          (1 + |Real.log ((15 / 16) * epsLo δ)|) by positivity)
        have h4 : 14 * (1 + |Real.log ((15 / 16) * epsLo δ)|) *
            (4 * (refN δ : ℝ) / (cellAngInt δ S_hi).len) ≤
            4 * (refN δ : ℝ) * frameDerivConst * (1 + |Real.log ((15 / 16) * epsLo δ)|) /
              (cellAngInt δ S_hi).len := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (cellAngInt δ S_hi).len_pos.le
          have hcoeff : 14 * (4 * (refN δ : ℝ)) ≤ 4 * (refN δ : ℝ) * frameDerivConst := by
            nlinarith [hN_ge, hF]
          have hmul := mul_le_mul_of_nonneg_right hcoeff hL₀_pos.le
          linarith
        linarith
    · -- Subcase 3d: Grid vertex (`|x| = 1 ∧ |y| = 1`)
      have hev := rawSkeleton_local_grid_vertex D hxc hz₀ hcore hV_hi hz_hi hmax hx_eq hy_eq
      obtain ⟨hcd, hdbar⟩ := contDiffAt_and_dbar_const_or_holo hg₁ hz₀_R₀
        (vLabel δ K₀ D.inDom z₀)
      exact ⟨hcd.congr_of_eventuallyEq hev, fun _ _ ↦ Or.inl (by rw [hwrap_eq hev, hdbar])⟩

end Complex.WickRegular
