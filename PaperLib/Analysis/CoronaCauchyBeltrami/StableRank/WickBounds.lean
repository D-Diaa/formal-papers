/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickRegular
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Boundary Packing, Pointwise $\bar{\partial}$, and Carleson Bounds for the Raw Skeleton

This module establishes quantitative boundary-cell Carleson packing, pointwise
boundary-weighted $\bar{\partial}$ estimates, and global disc Carleson measure bounds for
`rawSkeleton D xc`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds.skeletonPointwiseBound`:
  uniform pointwise boundary-weighted $\bar{\partial}$ bound `8 * refN δ * skeletonM0 δ`.
- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds.bdyCellsCarlesonConst`:
  disc Carleson constant `72 * (π + 1) * max C₀ 0 * (max K_bdy 0 + 2 * refN δ)` for
  boundary-cell supported weights.
- `PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds.skeletonCarlesonConst`:
  disc Carleson constant for `‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖` on
  `ball (0 : ℂ) 1` away from boundary-cell puncture disks.

## Main results

- `WickBounds.bdyCells_carleson_packing_of_bandPos`, `WickBounds.bdyCells_carleson_packing`:
  unified Carleson packing of `bdyCells` across band `0` and bands `1 ≤ band ≤ K₀`.
- `WickBounds.pointwise_dbar_rawSkeleton`:
  uniform pointwise bound `(1 - ‖z‖) * ‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖`
  on `ball (0 : ℂ) 1` away from puncture disks `{‖ζ_S‖ < r_punc}` (`1 / 16 ≤ r_punc`).
- `WickBounds.bdyCells_packed_carleson_of_bandPos`, `WickBounds.bdyCells_packed_carleson`,
  `WickBounds.carleson_dbar_rawSkeleton`:
  global disc Carleson measure bounds for boundary-cell supported weights and for
  `‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖` away from punctures.

## References

- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007 (doi:10.1007/0-387-49763-3).
- J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge Univ. Press, 2005
  (doi:10.1017/cbo9780511546617).
- L. Carleson, *Interpolations by bounded analytic functions and the corona problem*,
  Ann. of Math. (2) **76** (1962), 547–559 (doi:10.2307/1970375).
- S. Treil, *The stable rank of the algebra $H^\infty$ equals 1*,
  J. Funct. Anal. **109** (1992), 130–154 (doi:10.1016/0022-1236(92)90015-b).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds

open Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickInterior
open Complex.WickReduce Complex.WickCutoff Complex.WickDyadic PaperLib.Complex.WickTiles
open Complex.WickPacking Complex.WickDomain
open Complex.WickComplex Complex.WickBridge
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge Complex.WickFrame
open Complex.WickGrid Complex.WickGlue Complex.WickSkeleton Complex.WickRegular

/-! ### Section 1: Unified Boundary-Cell Packing and Mixed Top-Strip Characterization -/

private lemma bandZero_carleson_packing {δ : ℝ} {K₀ : ℕ}
    (L : DyadicInt) (T : Finset RefCell)
    (hT : ∀ S ∈ T, ValidCell δ K₀ S ∧ S.band = 0 ∧ (cellAngInt δ S).toSet ⊆ L.toSet) :
    ∑ S ∈ T, (cellAngInt δ S).len ≤ 2 * (refN δ : ℝ) * L.len := by
  classical
  have hfib : ∑ S ∈ T, (cellAngInt δ S).len =
      ∑ r ∈ Finset.range (2 * refN δ),
        ∑ S ∈ T.filter (fun S ↦ S.row = r), (cellAngInt δ S).len := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : RefCell ↦ S.row)
      (t := Finset.range (2 * refN δ))]
    intro S hS
    obtain ⟨hV, hb0, _⟩ := hT S hS
    have hr := hV.2.2
    simp only [hb0, ↓reduceIte] at hr
    exact Finset.mem_range.mpr hr.2
  rw [hfib]
  have hrow_le : ∀ r ∈ Finset.range (2 * refN δ),
      ∑ S ∈ T.filter (fun S ↦ S.row = r), (cellAngInt δ S).len ≤ L.len := by
    intro r _
    set Tr := T.filter (fun S ↦ S.row = r)
    have hdisj : Set.PairwiseDisjoint (↑Tr : Set RefCell) (fun S ↦ (cellAngInt δ S).toSet) := by
      intro S₁ h₁ S₂ h₂ hne
      have h1T := Finset.mem_filter.mp h₁
      have h2T := Finset.mem_filter.mp h₂
      have hb1 : S₁.band = 0 := (hT S₁ h1T.1).2.1
      have hb2 : S₂.band = 0 := (hT S₂ h2T.1).2.1
      have hcol_ne : S₁.col ≠ S₂.col := by
        intro hc
        apply hne
        cases S₁; cases S₂; simp_all
      have hlen_eq : (cellAngInt δ S₁).len = (cellAngInt δ S₂).len := by
        change 2 * π / (2 : ℝ) ^ colExp δ S₁.band = 2 * π / (2 : ℝ) ^ colExp δ S₂.band
        rw [hb1, hb2]
      have hdisj_lt : ∀ {A B : RefCell}, A.col < B.col →
          (cellAngInt δ A).len = (cellAngInt δ B).len →
          Disjoint (cellAngInt δ A).toSet (cellAngInt δ B).toSet := by
        intro A B hlt hlen
        rw [Set.disjoint_left]
        intro x hxA hxB
        have hA_r : (cellAngInt δ A).right = ((A.col : ℝ) + 1) * (cellAngInt δ A).len := by
          have h1 := (cellAngInt δ A).right_sub_left
          have h2 : (cellAngInt δ A).left = (A.col : ℝ) * (cellAngInt δ A).len := rfl
          linarith
        have hB_l : (cellAngInt δ B).left = (B.col : ℝ) * (cellAngInt δ B).len := rfl
        have hc_le : (A.col : ℝ) + 1 ≤ (B.col : ℝ) := by exact_mod_cast hlt
        have hle : (cellAngInt δ A).right ≤ (cellAngInt δ B).left := by
          rw [hA_r, hB_l, hlen]
          exact mul_le_mul_of_nonneg_right hc_le (cellAngInt δ B).len_pos.le
        linarith [hxA.2, hxB.1]
      rcases Nat.lt_or_gt_of_ne hcol_ne with hlt | hgt
      · exact hdisj_lt hlt hlen_eq
      · exact (hdisj_lt hgt hlen_eq.symm).symm
    have hvol_sum : ENNReal.ofReal (∑ S ∈ Tr, (cellAngInt δ S).len) ≤ ENNReal.ofReal L.len := by
      have h1 : ∑ S ∈ Tr, volume (cellAngInt δ S).toSet =
          volume (⋃ S ∈ Tr, (cellAngInt δ S).toSet) :=
        (measure_biUnion_finset hdisj fun S _ ↦ measurableSet_Ico).symm
      have h2 : volume (⋃ S ∈ Tr, (cellAngInt δ S).toSet) ≤ volume L.toSet :=
        measure_mono (Set.iUnion₂_subset fun S hS ↦ (hT S (Finset.mem_filter.mp hS).1).2.2)
      have hvol_eq : ∀ I : DyadicInt, volume I.toSet = ENNReal.ofReal I.len := fun I ↦ by
        change volume (Ico I.left I.right) = _
        rw [Real.volume_Ico, I.right_sub_left]
      rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ (cellAngInt δ S).len_pos.le]
      calc ∑ S ∈ Tr, ENNReal.ofReal (cellAngInt δ S).len
          = ∑ S ∈ Tr, volume (cellAngInt δ S).toSet :=
            Finset.sum_congr rfl fun S _ ↦ (hvol_eq _).symm
        _ ≤ volume L.toSet := h1.le.trans h2
        _ = ENNReal.ofReal L.len := hvol_eq L
    exact (ENNReal.ofReal_le_ofReal_iff L.len_pos.le).mp hvol_sum
  calc ∑ r ∈ Finset.range (2 * refN δ),
          ∑ S ∈ T.filter (fun S ↦ S.row = r), (cellAngInt δ S).len
      ≤ ∑ _r ∈ Finset.range (2 * refN δ), L.len := Finset.sum_le_sum hrow_le
    _ = 2 * (refN δ : ℝ) * L.len := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Unified Carleson Packing of `bdyCells`** across both band `0` and bands `1 ≤ band ≤ K₀`,
assuming only a Carleson packing bound `K_bdy` on positive-band boundary cells. -/
theorem bdyCells_carleson_packing_of_bandPos {δ K_bdy : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop}
    (hbdy : ∀ L : DyadicInt, ∀ T : Finset RefCell,
      (∀ S ∈ T, IsBdyCell δ K₀ inDom S ∧ 1 ≤ S.band ∧ (cellAngInt δ S).toSet ⊆ L.toSet) →
      ∑ S ∈ T, (cellAngInt δ S).len ≤ K_bdy * L.len)
    (L : DyadicInt) (T : Finset RefCell)
    (hT : T ⊆ bdyCells δ K₀ inDom)
    (hsub : ∀ S ∈ T, (cellAngInt δ S).toSet ⊆ L.toSet) :
    ∑ S ∈ T, (cellAngInt δ S).len ≤ (K_bdy + 2 * (refN δ : ℝ)) * L.len := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T (fun S ↦ S.band = 0)]
  have h0 : ∑ S ∈ T.filter (fun S ↦ S.band = 0), (cellAngInt δ S).len ≤
      2 * (refN δ : ℝ) * L.len := by
    refine bandZero_carleson_packing (K₀ := K₀) L _ fun S hS ↦ ?_
    have hST := (Finset.mem_filter.mp hS).1
    exact ⟨(mem_bdyCells_iff.mp (hT hST)).1, (Finset.mem_filter.mp hS).2, hsub S hST⟩
  have h1 : ∑ S ∈ T.filter (fun S ↦ S.band ≠ 0), (cellAngInt δ S).len ≤ K_bdy * L.len := by
    refine hbdy L _ fun S hS ↦ ?_
    have hST := (Finset.mem_filter.mp hS).1
    have hne := (Finset.mem_filter.mp hS).2
    exact ⟨mem_bdyCells_iff.mp (hT hST), by omega, hsub S hST⟩
  linarith

/-- **Unified Carleson Packing of `bdyCells`** across both band `0` and bands `1 ≤ band ≤ K₀`. -/
theorem bdyCells_carleson_packing {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse)
    (L : DyadicInt) (T : Finset RefCell)
    (hT : T ⊆ bdyCells δ D.maxLevel D.inDom)
    (hsub : ∀ S ∈ T, (cellAngInt δ S).toSet ⊆ L.toSet) :
    ∑ S ∈ T, (cellAngInt δ S).len ≤ (K_bdy + 2 * (refN δ : ℝ)) * L.len :=
  bdyCells_carleson_packing_of_bandPos D.hbdy_carleson L T hT hsub

private lemma K_nonneg_of_bandPos_packing {δ K_bdy : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop}
    (hbdy : ∀ L : DyadicInt, ∀ T : Finset RefCell,
      (∀ S ∈ T, IsBdyCell δ K₀ inDom S ∧ 1 ≤ S.band ∧ (cellAngInt δ S).toSet ⊆ L.toSet) →
      ∑ S ∈ T, (cellAngInt δ S).len ≤ K_bdy * L.len) :
    0 ≤ K_bdy := by
  have hL : 0 < (DyadicInt.mk 0 0).len := (DyadicInt.mk 0 0).len_pos
  have h1 := hbdy (DyadicInt.mk 0 0) ∅ (by simp)
  simp only [Finset.sum_empty] at h1
  exact nonneg_of_mul_nonneg_left h1 hL

private lemma carlesonDomain_K_nonneg {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) : 0 ≤ K_bdy ∧ 0 ≤ K_coarse := by
  have hL : 0 < (DyadicInt.mk 0 0).len := (DyadicInt.mk 0 0).len_pos
  have h2 := D.htop_bdy_carleson (DyadicInt.mk 0 0) ∅ (by simp)
  simp only [Finset.sum_empty] at h2
  exact ⟨K_nonneg_of_bandPos_packing D.hbdy_carleson, nonneg_of_mul_nonneg_left h2 hL⟩

private lemma dyadic_toIcc_subset_of_toSet_subset {I J : DyadicInt} (h : I.toSet ⊆ J.toSet) :
    I.toIcc ⊆ J.toIcc := by
  have hL : J.left ≤ I.left := (h ⟨le_rfl, I.left_lt_right⟩).1
  have hR : I.right ≤ J.right := by
    by_contra hgt; push Not at hgt
    have hlt : max I.left J.right < I.right := max_lt I.left_lt_right hgt
    have hm : (max I.left J.right + I.right) / 2 ∈ I.toSet :=
      ⟨le_trans (le_max_left I.left J.right) (by linarith), by linarith⟩
    linarith [(h hm).2, le_max_right I.left J.right]
  intro θ hθ
  exact ⟨hL.trans hθ.1, hθ.2.trans hR⟩

private lemma mixed_topStrip_mem_topBdyCoarse {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {c : ℕ} (hc : c < colCount δ D.maxLevel)
    (hmix : vLabel δ D.maxLevel D.inDom
        (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).left) ≠
      vLabel δ D.maxLevel D.inDom
        (polar (rTopGrid D.maxLevel) (cellAngInt δ ⟨D.maxLevel, refN δ - 1, c⟩).right)) :
    let K₀ := D.maxLevel
    let N := refN δ
    let M := 2 ^ (K₀ + 3)
    let j := c / N
    j < M ∧
      D.inDom ⟨K₀, 0, j * N⟩ ∧
      (¬ D.inDom ⟨K₀, 0, ((j + M - 1) % M) * N⟩ ∨
        ¬ D.inDom ⟨K₀, 0, ((j + 1) % M) * N⟩) ∧
      (c = j * N ∨ c = j * N + (N - 1)) := by
  set K₀ := D.maxLevel
  set N := refN δ
  set M := 2 ^ (K₀ + 3)
  set j := c / N
  set b := c % N
  have hK0 : K₀ ≠ 0 := by have := D.hmaxLevel; omega
  have hN_pos : 0 < N := refN_pos δ
  have hM_pos : 0 < M := by positivity
  have hcc : colCount δ K₀ = M * N := by
    change (if K₀ = 0 then _ else 2 ^ (K₀ + 3) * refN δ) = M * N
    simp only [hK0, ↓reduceIte]; rfl
  have hc_lt : c < M * N := by rwa [← hcc]
  have hj_lt : j < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hb_lt : b < N := Nat.mod_lt c hN_pos
  have hc_eq : c = j * N + b := by
    have h1 := Nat.div_add_mod c N
    rw [Nat.mul_comm] at h1
    exact h1.symm
  set S_c : RefCell := ⟨K₀, N - 1, c⟩
  have hV_c : ValidCell δ K₀ S_c := ⟨le_rfl, hc, by
    dsimp only [S_c]; simp only [hK0, ↓reduceIte]; exact Nat.sub_lt hN_pos Nat.one_pos⟩
  have hrt : cellRTop δ S_c = rTopGrid K₀ := cellRTop_topRow_eq_rTopGrid D.hmaxLevel
  have hmem_L : polar (rTopGrid K₀) (cellAngInt δ S_c).left ∈ cellSet δ S_c :=
    ⟨rTopGrid K₀, ⟨by rw [← hrt]; exact (cellRBot_lt_cellRTop δ S_c).le, by rw [hrt]⟩,
      (cellAngInt δ S_c).left, ⟨le_rfl, (cellAngInt δ S_c).left_lt_right.le⟩, rfl⟩
  have hmem_R : polar (rTopGrid K₀) (cellAngInt δ S_c).right ∈ cellSet δ S_c :=
    ⟨rTopGrid K₀, ⟨by rw [← hrt]; exact (cellRBot_lt_cellRTop δ S_c).le, by rw [hrt]⟩,
      (cellAngInt δ S_c).right, ⟨(cellAngInt δ S_c).left_lt_right.le, le_rfl⟩, rfl⟩
  have hin_Sc : D.inDom S_c := by
    cases hL : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).left)
    · have hR : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).right) = true := by
        cases hR' : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).right)
        · exact absurd (hL.trans hR'.symm) hmix
        · rfl
      exact (vLabel_eq_true_iff.mp hR) S_c hV_c hmem_R
    · exact (vLabel_eq_true_iff.mp hL) S_c hV_c hmem_L
  have hin_j : D.inDom ⟨K₀, 0, j * N⟩ := by
    have h := (D.htop_coarse j hj_lt).1 (N - 1) (Nat.sub_lt hN_pos Nat.one_pos) b hb_lt
      0 hN_pos 0 hN_pos
    simp only [add_zero, ← refN_eq_two_pow_refExp] at h
    exact h.mp (by rw [← hc_eq]; exact hin_Sc)
  have hfalse_end : ∀ (isLeft : Bool),
      vLabel δ K₀ D.inDom (polar (rTopGrid K₀)
        (if isLeft then (cellAngInt δ S_c).left else (cellAngInt δ S_c).right)) = false →
      (¬ D.inDom ⟨K₀, 0, ((j + M - 1) % M) * N⟩ ∨
        ¬ D.inDom ⟨K₀, 0, ((j + 1) % M) * N⟩) ∧
      (c = j * N ∨ c = j * N + (N - 1)) := by
    intro isLeft hfl
    set θ₀ := if isLeft then (cellAngInt δ S_c).left else (cellAngInt δ S_c).right
    have hnot_all := vLabel_eq_false_iff.mp hfl; push Not at hnot_all
    obtain ⟨S', hV', hz', hnot⟩ := hnot_all
    rcases hz' with ⟨r', hr', θ', hθ', hpol⟩
    have hr'_pos : 0 < r' := lt_of_lt_of_le (cellRBot_pos hV') hr'.1
    obtain ⟨hr_eq, hmod⟩ := (polar_eq_polar_iff (rTopGrid_pos K₀) hr'_pos).mp hpol
    have hbK : S'.band = K₀ := by
      by_contra hne
      have hlt : S'.band < K₀ := lt_of_le_of_ne hV'.1 hne
      have htop1 : cellRTop δ S' ≤ 1 - 1 / (2 : ℝ) ^ (S'.band + 1) := by
        by_cases hb0 : S'.band = 0
        · rw [hb0]; norm_num; exact cellRTop_le_half_of_band_zero hV' hb0
        · have hsub := cellSet_subset_parentCoarse hV' (by omega)
          have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S'))
            (hsub (edgeMidT_mem_cellSet δ S'))
          rw [mem_closedBall_zero_iff, edgeMidT_eq,
            norm_polar ((cellRBot_pos hV').trans (cellRBot_lt_cellRTop δ S')).le] at hnorm
          exact hnorm
      have hpow : (2 : ℝ) ^ (S'.band + 1) < (2 : ℝ) ^ (K₀ + 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) < 1 / (2 : ℝ) ^ (S'.band + 1) :=
        div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
      rw [rTopGrid_eq] at hr_eq; linarith [hr'.2]
    have hc'_lt : S'.col < M * N := by rw [← hcc, ← hbK]; exact hV'.2.1
    set j' := S'.col / N
    set b' := S'.col % N
    have hj'_lt : j' < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hb'_lt : b' < N := Nat.mod_lt S'.col hN_pos
    have hrow'_lt : S'.row < N := by
      have h := hV'.2.2; rw [hbK] at h; simp only [hK0, ↓reduceIte] at h; exact h
    have hc'_eq : S'.col = j' * N + b' := by
      have h1 := Nat.div_add_mod S'.col N
      rw [Nat.mul_comm] at h1
      exact h1.symm
    have hnot_j' : ¬ D.inDom ⟨K₀, 0, j' * N⟩ := by
      have h := (D.htop_coarse j' hj'_lt).1 S'.row hrow'_lt b' hb'_lt 0 hN_pos 0 hN_pos
      simp only [add_zero, ← refN_eq_two_pow_refExp] at h
      intro hin'
      apply hnot
      have hS' : S' = ⟨K₀, S'.row, j' * N + b'⟩ := by cases S'; simp_all
      rw [hS']; exact h.mpr hin'
    have hj_ne : j' ≠ j := fun h ↦ hnot_j' (by rwa [h])
    have hcol_ne : c ≠ S'.col := fun h ↦ hj_ne (by simp [j', j, ← h])
    have hθ₀_mem : θ₀ ∈ (cellAngInt δ S_c).toIcc := by
      cases isLeft
      · exact ⟨(cellAngInt δ S_c).left_lt_right.le, le_rfl⟩
      · exact ⟨le_rfl, (cellAngInt δ S_c).left_lt_right.le⟩
    have hAI' : cellAngInt δ ⟨K₀, S'.row, S'.col⟩ = cellAngInt δ S' := by
      cases S'; dsimp only at hbK; rw [hbK]
    have hend := sameBand_diffCol_endpoints hc (by rw [← hbK]; exact hV'.2.1) hcol_ne hθ₀_mem
      (by rwa [hAI']) hmod
    rcases hmod with ⟨k, hk⟩
    set Δ := (cellAngInt δ S_c).len
    have hΔ_pos : 0 < Δ := (cellAngInt δ S_c).len_pos
    have h2pi : 2 * π = (M * N : ℝ) * Δ := by
      have h1 := colCount_eq_mul_Δθ δ S_c
      rw [cellΔθ_eq, hcc] at h1; push_cast at h1 ⊢; linarith
    have hΔ' : (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).len = Δ := rfl
    rcases hend with ⟨hR, hL⟩ | ⟨hL, hR⟩
    · have hrel : ((c : ℤ) + 1) = (S'.col : ℤ) + k * ((M * N : ℕ) : ℤ) := by
        have h1 : (cellAngInt δ S_c).right = ((c : ℝ) + 1) * Δ := by
          have hl : (cellAngInt δ S_c).left = (c : ℝ) * Δ := rfl
          linarith [(cellAngInt δ S_c).right_sub_left]
        have h2 : (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).left = (S'.col : ℝ) * Δ := by
          change (S'.col : ℝ) * (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).len = _; rw [hΔ']
        have hreal : ((c : ℝ) + 1) * Δ = ((S'.col : ℝ) + (k : ℝ) * (M * N : ℝ)) * Δ := by
          rw [← h1, ← hR, hk, hL, h2, h2pi]; ring
        have heq := mul_right_cancel₀ hΔ_pos.ne' hreal
        exact_mod_cast heq
      have hmod_c : (c + 1) % (M * N) = S'.col := by
        have h1 : ((c + 1 : ℕ) : ℤ) % ((M * N : ℕ) : ℤ) = (S'.col : ℤ) := by
          have : ((c + 1 : ℕ) : ℤ) = (S'.col : ℤ) + ((M * N : ℕ) : ℤ) * k := by
            push_cast at hrel ⊢; linarith
          rw [this, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hc'_lt)]
        exact_mod_cast h1
      have hb_top : b = N - 1 := by
        by_contra hnb
        have hc1_lt : c + 1 < M * N := by
          have hle : (j + 1) * N ≤ M * N := Nat.mul_le_mul_right N (by omega)
          have hadd : (j + 1) * N = j * N + N := by ring
          omega
        have hS'col : S'.col = c + 1 := by rw [← hmod_c, Nat.mod_eq_of_lt hc1_lt]
        have : j' = j := by
          have h1 : S'.col = j * N + (b + 1) := by omega
          have h2 : (j * N + (b + 1)) / N = j := by
            rw [Nat.mul_comm j N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (by omega), add_zero]
          simpa [j', h1] using h2
        exact hj_ne this
      have hj'_eq : j' = (j + 1) % M := by
        have hc1 : c + 1 = (j + 1) * N := by
          have hadd : (j + 1) * N = j * N + N := by ring
          omega
        rw [hc1] at hmod_c
        by_cases hj1 : j + 1 < M
        · have hS'col : S'.col = (j + 1) * N := by
            rw [← hmod_c, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hj1 hN_pos)]
          simp [j', hS'col, Nat.mul_div_cancel _ hN_pos, Nat.mod_eq_of_lt hj1]
        · have hjM : j + 1 = M := by omega
          have hS'col : S'.col = 0 := by rw [← hmod_c, hjM, Nat.mod_self]
          simp [j', hS'col, hjM]
      exact ⟨Or.inr (by rwa [← hj'_eq]), Or.inr (by omega)⟩
    · have hrel : (c : ℤ) = ((S'.col : ℤ) + 1) + k * ((M * N : ℕ) : ℤ) := by
        have h1 : (cellAngInt δ S_c).left = (c : ℝ) * Δ := rfl
        have h2 : (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).right = ((S'.col : ℝ) + 1) * Δ := by
          have hl : (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).left = (S'.col : ℝ) * Δ := by
            change (S'.col : ℝ) * (cellAngInt δ ⟨K₀, S'.row, S'.col⟩).len = _; rw [hΔ']
          linarith [(cellAngInt δ ⟨K₀, S'.row, S'.col⟩).right_sub_left, hΔ']
        have hreal : (c : ℝ) * Δ = (((S'.col : ℝ) + 1) + (k : ℝ) * (M * N : ℝ)) * Δ := by
          rw [← h1, ← hL, hk, hR, h2, h2pi]; ring
        have heq := mul_right_cancel₀ hΔ_pos.ne' hreal
        exact_mod_cast heq
      have hmod_s : (S'.col + 1) % (M * N) = c := by
        have h1 : ((S'.col + 1 : ℕ) : ℤ) % ((M * N : ℕ) : ℤ) = (c : ℤ) := by
          have : ((S'.col + 1 : ℕ) : ℤ) = (c : ℤ) + ((M * N : ℕ) : ℤ) * (-k) := by
            push_cast at hrel ⊢; linarith
          rw [this, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hc_lt)]
        exact_mod_cast h1
      have hb_zero : b = 0 := by
        by_contra hnb
        have hS'col : S'.col + 1 = c := by
          by_cases hlt' : S'.col + 1 < M * N
          · rwa [Nat.mod_eq_of_lt hlt'] at hmod_s
          · have h0 : c = 0 := by
              rw [show S'.col + 1 = M * N by omega, Nat.mod_self] at hmod_s; exact hmod_s.symm
            omega
        have : j' = j := by
          have h1 : S'.col = j * N + (b - 1) := by omega
          have h2 : (j * N + (b - 1)) / N = j := by
            rw [Nat.mul_comm j N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (by omega), add_zero]
          simpa [j', h1] using h2
        exact hj_ne this
      have hj'_eq : j' = (j + M - 1) % M := by
        have hc0 : c = j * N := by omega
        by_cases hj0 : j = 0
        · have hc_zero : c = 0 := by simp [hc0, hj0]
          have hS'col : S'.col = M * N - 1 := by
            by_cases hlt' : S'.col + 1 < M * N
            · rw [Nat.mod_eq_of_lt hlt'] at hmod_s; omega
            · omega
          have hdiv : (M * N - 1) / N = M - 1 := by
            have hM1 : 1 ≤ M := hM_pos
            have hMN : M * N = (M - 1) * N + N := by
              conv_lhs => rw [← Nat.sub_add_cancel hM1]
              rw [Nat.add_mul, one_mul]
            have h1 : M * N - 1 = (M - 1) * N + (N - 1) := by omega
            rw [h1, Nat.mul_comm (M - 1) N, Nat.mul_add_div hN_pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmodM : (0 + M - 1) % M = M - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hj0, hmodM]; simp [j', hS'col, hdiv]
        · have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj0
          have hS'col : S'.col = (j - 1) * N + (N - 1) := by
            have h1 : S'.col + 1 = c := by
              by_cases hlt' : S'.col + 1 < M * N
              · rwa [Nat.mod_eq_of_lt hlt'] at hmod_s
              · rw [show S'.col + 1 = M * N by omega, Nat.mod_self] at hmod_s
                have : 0 < j * N := Nat.mul_pos hj_pos hN_pos
                omega
            have hjN : j * N = (j - 1) * N + N := by
              conv_lhs => rw [← Nat.sub_add_cancel hj_pos]
              rw [Nat.add_mul, one_mul]
            omega
          have hdiv : ((j - 1) * N + (N - 1)) / N = j - 1 := by
            rw [Nat.mul_comm (j - 1) N, Nat.mul_add_div hN_pos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmodM : (j + M - 1) % M = j - 1 := by
            rw [show j + M - 1 = (j - 1) + M by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          simp [j', hS'col, hdiv, hmodM]
      exact ⟨Or.inl (by rwa [← hj'_eq]), Or.inl (by omega)⟩
  refine ⟨hj_lt, hin_j, ?_⟩
  cases hL : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).left)
  · exact hfalse_end true (by simpa using hL)
  · have hR : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).right) = false := by
      cases hR' : vLabel δ K₀ D.inDom (polar (rTopGrid K₀) (cellAngInt δ S_c).right)
      · rfl
      · exact absurd (hL.trans hR'.symm) hmix
    exact hfalse_end false (by simpa using hR)

/-! ### Section 2: Pointwise Boundary-Weighted `∂̄` Estimate -/

/-- Pointwise boundary-weighted `∂̄` bound constant `8 * refN δ * skeletonM0 δ`. -/
@[expose]
def skeletonPointwiseBound (δ : ℝ) : ℝ :=
  8 * (refN δ : ℝ) * skeletonM0 δ

/-- Positivity of `skeletonPointwiseBound δ`. -/
lemma skeletonPointwiseBound_pos (δ : ℝ) : 0 < skeletonPointwiseBound δ := by
  unfold skeletonPointwiseBound
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hM := skeletonM0_pos δ
  positivity

/-- **Pointwise `(1 - ‖z‖) * ‖∂̄ (rawSkeleton D xc) z‖` Bound** on `ball 0 1` away from
boundary-cell puncture disks `{‖ζ_S‖ < r_punc}` (`1 / 16 ≤ r_punc`). -/
theorem pointwise_dbar_rawSkeleton {R₀ δ K_bdy K_coarse r_punc : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    {xc : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hr_punc : 1 / 16 ≤ r_punc)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hg_hi : ‖g₁ z₀‖ ≤ 1)
    (hζ_ge : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
      r_punc ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z₀)‖) :
    (1 - ‖z₀‖) * ‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z₀‖ ≤
      skeletonPointwiseBound δ := by
  have hz₀_sig : z₀ ∈ ball (0 : ℂ) (1 + D.sigma) :=
    ball_subset_ball (by linarith [D.hsigma_pos]) hz₀
  have hζ_16 : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
      1 / 16 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z₀)‖ := fun S hB hzS ↦
    hr_punc.trans (hζ_ge S hB hzS)
  have hnpunc : ∀ S, IsBdyCell δ D.maxLevel D.inDom S → z₀ ∈ cellSet δ S →
      frameZeta (xc S) (cellBoxCoords δ S z₀) ≠ 0 := fun S hB hzS h0 ↦ by
    have h := hζ_16 S hB hzS; rw [h0, norm_zero] at h; norm_num at h
  have hmain := (contDiffAt_and_dbar_rawSkeleton D hR₀ hg₁ hxc hz₀_sig hnpunc).2 hg_hi hζ_16
  have h1m_nn : 0 ≤ 1 - ‖z₀‖ := by rw [mem_ball_zero_iff] at hz₀; linarith
  have hM_nn : 0 ≤ skeletonM0 δ := (skeletonM0_pos δ).le
  rw [Complex.planarWirtingerDerivBar_apply]
  rcases hmain with hd0 | ⟨S, hB, hzS, hdS⟩ | ⟨c, _, hzT, _, hdT⟩
  · rw [hd0, norm_zero, mul_zero]; exact (skeletonPointwiseBound_pos δ).le
  · have hlen_pos : 0 < (cellAngInt δ S).len := (cellAngInt δ S).len_pos
    have hratio : 1 - ‖z₀‖ ≤ 8 * (refN δ : ℝ) * (cellAngInt δ S).len := by
      have hcc := colCount_eq_mul_Δθ δ S
      rw [cellΔθ_eq] at hcc
      by_cases hb0 : S.band = 0
      · have h1m_le : 1 - ‖z₀‖ ≤ 1 := by linarith [norm_nonneg z₀]
        have hcc_nat : colCount δ S.band = 16 * refN δ := by rw [hb0]; rfl
        have hcc0 : (colCount δ S.band : ℝ) = 16 * (refN δ : ℝ) := by
          rw [hcc_nat]; push_cast; rfl
        rw [hcc0] at hcc
        nlinarith [Real.two_le_pi]
      · have hsub := cellSet_subset_parentCoarse hB.1 (by omega)
        rcases hsub hzS with ⟨r, hr, θ, _, rfl⟩
        have hr_nn : 0 ≤ r := (CoarseTile.rBot_nonneg _).trans hr.1
        rw [norm_polar hr_nn]
        have h1m_le : 1 - r ≤ 1 / (2 : ℝ) ^ S.band := by
          have : (parentCoarse δ S).rBot = 1 - 1 / (2 : ℝ) ^ S.band := rfl
          linarith [hr.1]
        have hcc_nat : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
          change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
        have hcc1 : (colCount δ S.band : ℝ) = (2 : ℝ) ^ (S.band + 3) * (refN δ : ℝ) := by
          rw [hcc_nat]; push_cast; rfl
        rw [hcc1] at hcc
        have hpow : (2 : ℝ) ^ (S.band + 3) = 8 * (2 : ℝ) ^ S.band := by
          rw [pow_add]; norm_num; ring
        rw [hpow] at hcc
        have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ S.band := by positivity
        have hlen_ge : 1 / (2 : ℝ) ^ S.band ≤ 8 * (refN δ : ℝ) * (cellAngInt δ S).len := by
          rw [div_le_iff₀ h2b_pos]
          nlinarith [Real.two_le_pi]
        linarith
    calc (1 - ‖z₀‖) * ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z₀ 1‖
        ≤ (1 - ‖z₀‖) * (skeletonM0 δ / (cellAngInt δ S).len) :=
          mul_le_mul_of_nonneg_left hdS h1m_nn
      _ = ((1 - ‖z₀‖) / (cellAngInt δ S).len) * skeletonM0 δ := by ring
      _ ≤ (8 * (refN δ : ℝ)) * skeletonM0 δ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hlen_pos).mpr hratio) hM_nn
      _ = skeletonPointwiseBound δ := rfl
  · set S_c : RefCell := ⟨D.maxLevel, refN δ - 1, c⟩
    have hlen_pos : 0 < (cellAngInt δ S_c).len := (cellAngInt δ S_c).len_pos
    rcases hzT with ⟨r, hr, θ, _, rfl⟩
    have hr_nn : 0 ≤ r := (rTopGrid_pos D.maxLevel).le.trans hr.1
    rw [norm_polar hr_nn]
    have h1m_le : 1 - r ≤ 1 / (2 : ℝ) ^ (D.maxLevel + 1) := by
      rw [rTopGrid_eq] at hr; linarith [hr.1]
    have hcc := colCount_eq_mul_Δθ δ S_c
    rw [cellΔθ_eq] at hcc
    have hK0 : D.maxLevel ≠ 0 := by have := D.hmaxLevel; omega
    have hcc_nat : colCount δ S_c.band = 2 ^ (D.maxLevel + 3) * refN δ := by
      dsimp only [S_c]
      change (if D.maxLevel = 0 then _ else _) = _; simp only [hK0, ↓reduceIte]
    have hccK : (colCount δ S_c.band : ℝ) = (2 : ℝ) ^ (D.maxLevel + 3) * (refN δ : ℝ) := by
      rw [hcc_nat]; push_cast; rfl
    rw [hccK] at hcc
    have hpow : (2 : ℝ) ^ (D.maxLevel + 3) = 4 * (2 : ℝ) ^ (D.maxLevel + 1) := by
      rw [show D.maxLevel + 3 = (D.maxLevel + 1) + 2 by omega, pow_add]; norm_num; ring
    rw [hpow] at hcc
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ (D.maxLevel + 1) := by positivity
    have hratio : 1 - r ≤ 8 * (refN δ : ℝ) * (cellAngInt δ S_c).len := by
      have hlen_ge : 1 / (2 : ℝ) ^ (D.maxLevel + 1) ≤
          8 * (refN δ : ℝ) * (cellAngInt δ S_c).len := by
        rw [div_le_iff₀ h2K_pos]
        nlinarith [Real.two_le_pi, hlen_pos]
      linarith
    have h1mr_nn : 0 ≤ 1 - r := by
      have h1 : ‖polar r θ‖ < 1 := mem_ball_zero_iff.mp hz₀
      rw [norm_polar hr_nn] at h1; linarith
    calc (1 - r) * ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) (polar r θ) 1‖
        ≤ (1 - r) * (skeletonM0 δ / (cellAngInt δ S_c).len) :=
          mul_le_mul_of_nonneg_left hdT h1mr_nn
      _ = ((1 - r) / (cellAngInt δ S_c).len) * skeletonM0 δ := by ring
      _ ≤ (8 * (refN δ : ℝ)) * skeletonM0 δ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hlen_pos).mpr hratio) hM_nn
      _ = skeletonPointwiseBound δ := rfl

/-! ### Section 3: Global Disc Carleson Measure Estimates -/

/-- Disc Carleson constant `72 * (π + 1) * max C₀ 0 * (max K_bdy 0 + 2 * refN δ)` for a
boundary-cell supported weight of density `≤ C₀ / len(S)`. -/
@[expose]
def bdyCellsCarlesonConst (δ K_bdy C₀ : ℝ) : ℝ≥0 :=
  ⟨72 * (π + 1) * max C₀ 0 * (max K_bdy 0 + 2 * (refN δ : ℝ)), by positivity⟩

/-- Vanishing of `bdyCellsCarlesonConst` at zero density `C₀ = 0`. -/
@[simp]
lemma bdyCellsCarlesonConst_zero (δ K_bdy : ℝ) : bdyCellsCarlesonConst δ K_bdy 0 = 0 := by
  apply NNReal.eq
  change 72 * (π + 1) * max (0 : ℝ) 0 * (max K_bdy 0 + 2 * (refN δ : ℝ)) = 0
  simp

/-- **Boundary-Cell Packed Carleson Estimate** (domain-independent): any weight dominated on
`ball 0 1 \ {0}` by `∑ S ∈ bdyCells δ K₀ inDom, (cellSet δ S).indicator (C₀ / len(S))` is a disc
Carleson measure with constant `bdyCellsCarlesonConst δ K_bdy C₀`, assuming only a Carleson
packing bound `K_bdy` on positive-band boundary cells. -/
theorem bdyCells_packed_carleson_of_bandPos {δ K_bdy C₀ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop}
    (hbdy : ∀ L : DyadicInt, ∀ T : Finset RefCell,
      (∀ S ∈ T, IsBdyCell δ K₀ inDom S ∧ 1 ≤ S.band ∧ (cellAngInt δ S).toSet ⊆ L.toSet) →
      ∑ S ∈ T, (cellAngInt δ S).len ≤ K_bdy * L.len)
    (hC₀ : 0 ≤ C₀) {w : ℂ → ℝ≥0∞}
    (hw_le : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      w z ≤ ∑ S ∈ bdyCells δ K₀ inDom,
        (cellSet δ S).indicator (fun _ ↦ ENNReal.ofReal (C₀ / (cellAngInt δ S).len)) z) :
    IsDiscCarlesonWith (bdyCellsCarlesonConst δ K_bdy C₀) ((ball (0 : ℂ) 1).indicator w) := by
  have hK_nn := K_nonneg_of_bandPos_packing hbdy
  have hconst_eq : bdyCellsCarlesonConst δ K_bdy C₀ =
      ⟨3 * C₀ * 1 * (K_bdy + 2 * (refN δ : ℝ)) *
        max (2 * π) (12 * (2 * π + 1 / (1 / 2))), by positivity⟩ := by
    ext
    have hmax : max (2 * π) (12 * (2 * π + 1 / (1 / 2 : ℝ))) = 24 * (π + 1) := by
      have h1 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      have h2 : 2 * π ≤ 12 * (2 * π + 2) := by linarith [Real.pi_pos]
      rw [h1, max_eq_right h2]
      ring
    change 72 * (π + 1) * max C₀ 0 * (max K_bdy 0 + 2 * (refN δ : ℝ)) =
      3 * C₀ * 1 * (K_bdy + 2 * (refN δ : ℝ)) * max (2 * π) (12 * (2 * π + 1 / (1 / 2)))
    rw [max_eq_left hC₀, max_eq_left hK_nn, hmax]
    ring
  rw [hconst_eq]
  refine isDiscCarlesonWith_of_packed_cells (bdyCells δ K₀ inDom)
    (cellAngInt δ) (cellRBot δ) (cellRTop δ)
    (c_lo := 1 / 2) (c_rat := 1) (K := K_bdy + 2 * (refN δ : ℝ)) (C₀ := C₀)
    (by norm_num) zero_le_one (by positivity) hC₀
    (fun S hS ↦ cellAngInt_toSet_subset_Ico (mem_bdyCells_iff.mp hS).1)
    (fun S hS ↦ by
      have hV := (mem_bdyCells_iff.mp hS).1
      exact ⟨cellRBot_pos hV, (cellRBot_lt_cellRTop δ S).le,
        (cellRTop_le_rTopGrid hV).trans_lt (rTopGrid_lt_one K₀)⟩)
    (fun S _ ↦ by
      have h1 := cellΔr_eq_two_div_pi_mul_Δθ δ S
      rw [cellΔr_eq, cellΔθ_eq] at h1
      rw [h1, one_mul]
      have h2pi : 2 / π ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
      nlinarith [(cellAngInt δ S).len_pos])
    (fun S hS ↦ by
      have hV := (mem_bdyCells_iff.mp hS).1
      by_cases hb0 : S.band = 0
      · have htop : cellRTop δ S ≤ 1 / 2 := cellRTop_le_half_of_band_zero hV hb0
        have hlen : (cellAngInt δ S).len ≤ π / 4 := by
          rw [← cellΔθ_eq]; exact cellΔθ_le_pi_div_4 δ S
        linarith [Real.pi_lt_four]
      · have hsub := cellSet_subset_parentCoarse hV (by omega)
        have hnorm := (CoarseTile.toSet_subset_closedBall (parentCoarse δ S))
          (hsub (edgeMidT_mem_cellSet δ S))
        rw [mem_closedBall_zero_iff, edgeMidT_eq,
          norm_polar ((cellRBot_pos hV).trans (cellRBot_lt_cellRTop δ S)).le] at hnorm
        have htop : 1 / (2 : ℝ) ^ (S.band + 1) ≤ 1 - cellRTop δ S := by
          have : (parentCoarse δ S).rTop = 1 - 1 / (2 : ℝ) ^ (S.band + 1) := rfl
          linarith
        have hcc := colCount_eq_mul_Δθ δ S
        rw [cellΔθ_eq] at hcc
        have hcc_nat : colCount δ S.band = 2 ^ (S.band + 3) * refN δ := by
          change (if S.band = 0 then _ else _) = _; simp only [hb0, ↓reduceIte]
        have hcc1 : (colCount δ S.band : ℝ) = (2 : ℝ) ^ (S.band + 3) * (refN δ : ℝ) := by
          rw [hcc_nat]; push_cast; rfl
        rw [hcc1] at hcc
        have hpow : (2 : ℝ) ^ (S.band + 3) = 4 * (2 : ℝ) ^ (S.band + 1) := by
          rw [show S.band + 3 = (S.band + 1) + 2 by omega, pow_add]; norm_num; ring
        rw [hpow] at hcc
        have hN : (1 : ℝ) ≤ refN δ := by exact_mod_cast refN_pos δ
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (S.band + 1) := by positivity
        have hlen_le : (1 / 2 : ℝ) * (cellAngInt δ S).len ≤ 1 / (2 : ℝ) ^ (S.band + 1) := by
          rw [le_div_iff₀ h2pos]
          nlinarith [Real.pi_lt_four, (cellAngInt δ S).len_pos]
        linarith)
    (fun L T hTF hsub ↦ bdyCells_carleson_packing_of_bandPos hbdy L T hTF hsub)
    (fun z hz hne ↦ hw_le z hz hne)

/-- **Boundary-Cell Packed Carleson Estimate**: any weight dominated on `ball 0 1 \ {0}` by
`∑ S ∈ bdyCells, (cellSet δ S).indicator (C₀ / len(S))` is a disc Carleson measure with
constant `bdyCellsCarlesonConst δ K_bdy C₀`. -/
theorem bdyCells_packed_carleson {δ K_bdy K_coarse C₀ : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hC₀ : 0 ≤ C₀) {w : ℂ → ℝ≥0∞}
    (hw_le : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      w z ≤ ∑ S ∈ bdyCells δ D.maxLevel D.inDom,
        (cellSet δ S).indicator (fun _ ↦ ENNReal.ofReal (C₀ / (cellAngInt δ S).len)) z) :
    IsDiscCarlesonWith (bdyCellsCarlesonConst δ K_bdy C₀) ((ball (0 : ℂ) 1).indicator w) :=
  bdyCells_packed_carleson_of_bandPos D.hbdy_carleson hC₀ hw_le

/-- Disc Carleson constant for `‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖` on
`ball 0 1` away from boundary-cell puncture disks. -/
@[expose]
def skeletonCarlesonConst (δ K_bdy K_coarse : ℝ) : ℝ≥0 :=
  bdyCellsCarlesonConst δ K_bdy (skeletonM0 δ) +
    ⟨864 * π * skeletonM0 δ * max K_coarse 0,
      by have := (skeletonM0_pos δ).le; positivity⟩

/-- **Global Disc Carleson Measure Estimate** for
`‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖` on `ball 0 1` away from boundary-cell
puncture disks `{‖ζ_S‖ < r_punc}` (`1 / 16 ≤ r_punc`). -/
theorem carleson_dbar_rawSkeleton {R₀ δ K_bdy K_coarse r_punc : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (hR₀ : 1 + D.sigma ≤ R₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀))
    (hg₁_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    {xc : RefCell → ℝ} (hxc : ∀ S, -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    (hr_punc : 1 / 16 ≤ r_punc)
    {w : ℂ → ℝ≥0∞}
    (hw_out : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (∀ S, IsBdyCell δ D.maxLevel D.inDom S → z ∈ cellSet δ S →
        r_punc ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖) →
      w z ≤ ENNReal.ofReal ‖Complex.planarWirtingerDerivBar (rawSkeleton D xc) z‖)
    (hw_in : ∀ z ∈ ball (0 : ℂ) 1,
      (∃ S, IsBdyCell δ D.maxLevel D.inDom S ∧ z ∈ cellSet δ S ∧
        ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < r_punc) →
      w z = 0) :
    IsDiscCarlesonWith (skeletonCarlesonConst δ K_bdy K_coarse) ((ball (0 : ℂ) 1).indicator w) := by
  classical
  set K₀ := D.maxLevel
  set N := refN δ
  set M := 2 ^ (K₀ + 3)
  have hK_nn := carlesonDomain_K_nonneg D
  have hM0_nn : 0 ≤ skeletonM0 δ := (skeletonM0_pos δ).le
  have hN_pos : 0 < N := refN_pos δ
  set F_top : Finset ℕ := (Finset.range M).filter fun j ↦
    D.inDom ⟨K₀, 0, j * N⟩ ∧
      (¬ D.inDom ⟨K₀, 0, ((j + M - 1) % M) * N⟩ ∨
        ¬ D.inDom ⟨K₀, 0, ((j + 1) % M) * N⟩)
  let topCell : Bool → ℕ → RefCell := fun isLeft j ↦
    ⟨K₀, N - 1, if isLeft then j * N else j * N + (N - 1)⟩
  let wBdy : ℂ → ℝ≥0∞ := fun z ↦ ∑ S ∈ bdyCells δ K₀ D.inDom,
    (cellSet δ S).indicator (fun _ ↦ ENNReal.ofReal (skeletonM0 δ / (cellAngInt δ S).len)) z
  let wTop : Bool → ℂ → ℝ≥0∞ := fun isLeft z ↦ ∑ j ∈ F_top,
    (polarBox (1 - 1 / (2 : ℝ) ^ (K₀ + 1)) 1
      (cellAngInt δ (topCell isLeft j)).left (cellAngInt δ (topCell isLeft j)).right).indicator
      (fun _ ↦ ENNReal.ofReal (skeletonM0 δ /
        ((cellAngInt δ (topCell isLeft j)).right - (cellAngInt δ (topCell isLeft j)).left))) z
  have hm_bdy : Measurable ((ball (0 : ℂ) 1).indicator wBdy) :=
    (Finset.measurable_sum _ fun S _ ↦
      measurable_const.indicator (measurableSet_polarBox _ _ _ _)).indicator measurableSet_ball
  have hm_top : ∀ isLeft : Bool, Measurable ((ball (0 : ℂ) 1).indicator (wTop isLeft)) :=
    fun isLeft ↦ (Finset.measurable_sum _ fun j _ ↦
      measurable_const.indicator (measurableSet_polarBox _ _ _ _)).indicator measurableSet_ball
  have hC_bdy : IsDiscCarlesonWith (bdyCellsCarlesonConst δ K_bdy (skeletonM0 δ))
      ((ball (0 : ℂ) 1).indicator wBdy) :=
    bdyCells_packed_carleson D hM0_nn fun _ _ _ ↦ le_rfl
  have hC_top : ∀ isLeft : Bool,
      IsDiscCarlesonWith
        ⟨3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18, by positivity⟩
        ((ball (0 : ℂ) 1).indicator (wTop isLeft)) := fun isLeft ↦ by
    have hconst : (⟨3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18, by positivity⟩ :
        ℝ≥0) = ⟨3 * skeletonM0 δ * K_coarse * max (2 * (72 * π)) 18,
        by have := hK_nn.2; positivity⟩ := by
      ext; simp [max_eq_left hK_nn.2]
    rw [hconst]
    refine isDiscCarlesonWith_of_sameLevel_strips F_top (K₀ + 3)
      (fun j ↦ CoarseTile.angInt ⟨K₀, j⟩)
      (fun j ↦ (cellAngInt δ (topCell isLeft j)).left)
      (fun j ↦ (cellAngInt δ (topCell isLeft j)).right)
      (h_top := 1 / (2 : ℝ) ^ (K₀ + 1)) (c_rat := 2) (K := K_coarse) (C₀ := skeletonM0 δ)
      (by positivity)
      (by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) < 2 := by norm_num
        exact one_lt_pow₀ this (by omega))
      (by norm_num) hK_nn.2 hM0_nn
      (fun _ _ ↦ rfl)
      (fun j hj ↦ by
        have hj_lt : j < M := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        intro θ hθ
        have hlen : (CoarseTile.angInt ⟨K₀, j⟩).len = 2 * π / (M : ℝ) := by
          change 2 * π / (2 : ℝ) ^ (K₀ + 3) = _; dsimp only [M]; push_cast; rfl
        have hL : (CoarseTile.angInt ⟨K₀, j⟩).left = (j : ℝ) * (2 * π / (M : ℝ)) := by
          change (j : ℝ) * (CoarseTile.angInt ⟨K₀, j⟩).len = _; rw [hlen]
        have hR : (CoarseTile.angInt ⟨K₀, j⟩).right = ((j : ℝ) + 1) * (2 * π / (M : ℝ)) := by
          linarith [(CoarseTile.angInt ⟨K₀, j⟩).right_sub_left, hlen, hL]
        have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
        have hL_nn : 0 ≤ (CoarseTile.angInt ⟨K₀, j⟩).left := by rw [hL]; positivity
        refine ⟨hL_nn.trans hθ.1, lt_of_lt_of_le hθ.2 ?_⟩
        rw [hR]
        have hj1 : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hj_lt
        calc ((j : ℝ) + 1) * (2 * π / (M : ℝ))
            ≤ (M : ℝ) * (2 * π / (M : ℝ)) := mul_le_mul_of_nonneg_right hj1 (by positivity)
          _ = 2 * π := by field_simp [hM_pos.ne'])
      (fun j _ ↦ (cellAngInt δ (topCell isLeft j)).left_lt_right)
      (fun j _ ↦ by
        have hpc : parentCoarse δ (topCell isLeft j) = ⟨K₀, j⟩ := by
          cases isLeft
          · change CoarseTile.mk K₀ ((j * N + (N - 1)) / N) = ⟨K₀, j⟩
            rw [Nat.mul_comm j N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt (by omega), add_zero]
          · change CoarseTile.mk K₀ ((j * N) / N) = ⟨K₀, j⟩
            rw [Nat.mul_div_cancel _ hN_pos]
        have hsub := dyadic_toIcc_subset_of_toSet_subset
          (cellAngInt_subset_parentCoarse (δ := δ) (S := topCell isLeft j) D.hmaxLevel)
        rw [hpc] at hsub
        exact hsub)
      (by
        have hpow : (2 : ℝ) ^ (K₀ + 3) = 4 * (2 : ℝ) ^ (K₀ + 1) := by
          rw [show K₀ + 3 = (K₀ + 1) + 2 by omega, pow_add]; norm_num; ring
        rw [hpow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K₀ + 1) := by positivity
        rw [show 2 * (2 * π / (4 * (2 : ℝ) ^ (K₀ + 1))) = π / (2 : ℝ) ^ (K₀ + 1) by
          field_simp [h2pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) h2pos.le)
      (fun L T hTF hsub ↦ D.htop_bdy_carleson L T fun j hj ↦ by
        have hmem := Finset.mem_filter.mp (hTF hj)
        exact ⟨Finset.mem_range.mp hmem.1, hmem.2.1, hmem.2.2, hsub j hj⟩)
      (fun _ _ _ ↦ le_rfl)
  have hC_sum_raw := isDiscCarlesonWith_add (isDiscCarlesonWith_add hC_bdy (hC_top true)
    hm_bdy (hm_top true)) (hC_top false) (hm_bdy.add (hm_top true)) (hm_top false)
  have hC_eq :
      bdyCellsCarlesonConst δ K_bdy (skeletonM0 δ) +
        ⟨3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18, by positivity⟩ +
        ⟨3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18, by positivity⟩ =
      skeletonCarlesonConst δ K_bdy K_coarse := by
    ext
    have hmax : max (2 * (72 * π)) 18 = 144 * π := by
      have h1 : (18 : ℝ) ≤ 2 * (72 * π) := by linarith [Real.two_le_pi]
      rw [max_eq_left h1]; ring
    change ((bdyCellsCarlesonConst δ K_bdy (skeletonM0 δ) : ℝ≥0) : ℝ) +
        3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18 +
        3 * skeletonM0 δ * max K_coarse 0 * max (2 * (72 * π)) 18 =
      ((bdyCellsCarlesonConst δ K_bdy (skeletonM0 δ) : ℝ≥0) : ℝ) +
        864 * π * skeletonM0 δ * max K_coarse 0
    rw [hmax]
    ring
  have hC_sum : IsDiscCarlesonWith (skeletonCarlesonConst δ K_bdy K_coarse)
      ((ball (0 : ℂ) 1).indicator wBdy + (ball (0 : ℂ) 1).indicator (wTop true) +
        (ball (0 : ℂ) 1).indicator (wTop false)) := by
    rwa [← hC_eq]
  refine isDiscCarlesonWith_mono ?_ hC_sum
  intro z hz hne
  simp only [Pi.add_apply, indicator_of_mem hz]
  by_cases hpunc : ∃ S, IsBdyCell δ K₀ D.inDom S ∧ z ∈ cellSet δ S ∧
      ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < r_punc
  · rw [hw_in z hz hpunc]; exact zero_le
  · push Not at hpunc
    have hz_sig : z ∈ ball (0 : ℂ) (1 + D.sigma) :=
      ball_subset_ball (by linarith [D.hsigma_pos]) hz
    have hpunc16 : ∀ S, IsBdyCell δ K₀ D.inDom S → z ∈ cellSet δ S →
        1 / 16 ≤ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ := fun S hB hzS ↦
      hr_punc.trans (hpunc S hB hzS)
    have hnpunc : ∀ S, IsBdyCell δ K₀ D.inDom S → z ∈ cellSet δ S →
        frameZeta (xc S) (cellBoxCoords δ S z) ≠ 0 := fun S hB hzS h0 ↦ by
      have h := hpunc16 S hB hzS; rw [h0, norm_zero] at h; norm_num at h
    have hmain := (contDiffAt_and_dbar_rawSkeleton D hR₀ hg₁ hxc hz_sig hnpunc).2
      (hg₁_le z hz) hpunc16
    refine (hw_out z hz hne hpunc).trans ?_
    rw [Complex.planarWirtingerDerivBar_apply]
    rcases hmain with hd0 | ⟨S, hB, hzS, hdS⟩ | ⟨c, hc, hzT, hmix, hdT⟩
    · rw [hd0, norm_zero, ENNReal.ofReal_zero]; exact zero_le
    · have hterm : ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖ ≤
          wBdy z := by
        calc ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) z 1‖
            ≤ ENNReal.ofReal (skeletonM0 δ / (cellAngInt δ S).len) :=
              ENNReal.ofReal_le_ofReal hdS
          _ = (cellSet δ S).indicator
                (fun _ ↦ ENNReal.ofReal (skeletonM0 δ / (cellAngInt δ S).len)) z := by
              rw [indicator_of_mem hzS]
          _ ≤ wBdy z := Finset.single_le_sum (f := fun S' ↦ (cellSet δ S').indicator
                (fun _ ↦ ENNReal.ofReal (skeletonM0 δ / (cellAngInt δ S').len)) z)
                (fun _ _ ↦ zero_le) (mem_bdyCells_iff.mpr hB)
      exact hterm.trans (le_add_right (le_add_right le_rfl))
    · obtain ⟨hj_lt, hin_j, hadj, hc_end⟩ := mixed_topStrip_mem_topBdyCoarse D hc hmix
      set j := c / N
      have hj_mem : j ∈ F_top := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hin_j, hadj⟩
      rcases hzT with ⟨r, hr, θ, hθ, rfl⟩
      have hr_nn : 0 ≤ r := (rTopGrid_pos K₀).le.trans hr.1
      have hr_lt1 : r < 1 := by
        have h := mem_ball_zero_iff.mp hz; rwa [norm_polar hr_nn] at h
      have hbox_mem : ∀ isLeft : Bool, (if isLeft then j * N else j * N + (N - 1)) = c →
          polar r θ ∈ polarBox (1 - 1 / (2 : ℝ) ^ (K₀ + 1)) 1
            (cellAngInt δ (topCell isLeft j)).left (cellAngInt δ (topCell isLeft j)).right := by
        intro isLeft hc'
        have htc : topCell isLeft j = ⟨K₀, N - 1, c⟩ := by dsimp only [topCell]; rw [hc']
        rw [htc]
        exact ⟨r, ⟨by rw [← rTopGrid_eq]; exact hr.1, hr_lt1.le⟩, θ, hθ, rfl⟩
      have hterm_top : ∀ isLeft : Bool, (if isLeft then j * N else j * N + (N - 1)) = c →
          ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) (polar r θ) 1‖ ≤
            wTop isLeft (polar r θ) := fun isLeft hc' ↦ by
        have htc : topCell isLeft j = ⟨K₀, N - 1, c⟩ := by dsimp only [topCell]; rw [hc']
        calc ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv (rawSkeleton D xc) (polar r θ) 1‖
            ≤ ENNReal.ofReal (skeletonM0 δ / (cellAngInt δ ⟨K₀, N - 1, c⟩).len) :=
              ENNReal.ofReal_le_ofReal hdT
          _ = (polarBox (1 - 1 / (2 : ℝ) ^ (K₀ + 1)) 1
                (cellAngInt δ (topCell isLeft j)).left
                (cellAngInt δ (topCell isLeft j)).right).indicator
                (fun _ ↦ ENNReal.ofReal (skeletonM0 δ /
                  ((cellAngInt δ (topCell isLeft j)).right -
                    (cellAngInt δ (topCell isLeft j)).left))) (polar r θ) := by
              rw [indicator_of_mem (hbox_mem isLeft hc'),
                (cellAngInt δ (topCell isLeft j)).right_sub_left, htc]
          _ ≤ wTop isLeft (polar r θ) := Finset.single_le_sum
                (f := fun j' ↦ (polarBox (1 - 1 / (2 : ℝ) ^ (K₀ + 1)) 1
                  (cellAngInt δ (topCell isLeft j')).left
                  (cellAngInt δ (topCell isLeft j')).right).indicator
                  (fun _ ↦ ENNReal.ofReal (skeletonM0 δ /
                    ((cellAngInt δ (topCell isLeft j')).right -
                      (cellAngInt δ (topCell isLeft j')).left))) (polar r θ))
                (fun _ _ ↦ zero_le) hj_mem
      rcases hc_end with hcL | hcR
      · exact (hterm_top true hcL.symm).trans (le_add_right (le_add_left le_rfl))
      · exact (hterm_top false hcR.symm).trans (le_add_left le_rfl)

end PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBounds
