/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDomain
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickFrame

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Refined Polar Grid, Cell Frame Assignments, and Raw Skeleton Function

This module constructs the global raw skeleton function `rawSkeleton` on `ball 0 (1 + D.sigma)`
from a `CarlesonDomain` `D` and escape abscissas `xc : RefCell → ℝ`:

1. **Grid Geometry & Finite Closed Cover**: defines `allValidCells`, `bdyCells`, `rTopGrid`,
   cell centers/widths (`cellRMid`, `cellΔr`, `cellθMid`, `cellΔθ`, `cellBoxCoords`), and
   `topStripSet`, proving that `coreSet`, `cellSet`, and `topStripSet` form a finite closed cover
   of `ball 0 (1 + D.sigma)`.
2. **Vertex Labels, Edge Anchors & `cellSpec`**: defines the geometric vertex label `vLabel` and
   cell specification `cellSpec`, proving `(cellSpec ...).Valid` on every boundary cell and
   exact anchor-change identities for `smallLog`.
3. **Global Raw Skeleton & Compatibility**: defines `cellEval`, `topStripEval`, and `rawSkeleton`,
   proving exact agreement on every closed piece (`rawSkeleton_eq_core`, `rawSkeleton_eq_cellEval`,
   `rawSkeleton_eq_topStripEval`), amplitude bounds, and `rawSkeleton = g₁` on `{‖g₁‖ ≥ alphaHi δ}`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickGrid

open Complex.WickDbar Complex.WickCutoff Complex.WickComplex Complex.WickDyadic
open PaperLib.Complex.WickTiles Complex.WickPacking Complex.WickDomain Complex.WickBridge
open Complex.WickFrame
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge

/-! ### Section 1: Refined Polar Grid Geometry and Finite Closed Cover -/

/-- Top radius `1 - 2^{-(K₀ + 1)}` of the refined polar grid of depth `K₀`. -/
def rTopGrid (K₀ : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ (K₀ + 1)

/-- Radial midpoint of a refined cell `S`. -/
def cellRMid (δ : ℝ) (S : RefCell) : ℝ := (cellRBot δ S + cellRTop δ S) / 2

/-- Radial width `cellRTop δ S - cellRBot δ S` of a refined cell `S`. -/
def cellΔr (δ : ℝ) (S : RefCell) : ℝ := cellRTop δ S - cellRBot δ S

/-- Angular midpoint of a refined cell `S`. -/
def cellθMid (δ : ℝ) (S : RefCell) : ℝ := ((cellAngInt δ S).left + (cellAngInt δ S).right) / 2

/-- Angular width `(cellAngInt δ S).len` of a refined cell `S`. -/
def cellΔθ (δ : ℝ) (S : RefCell) : ℝ := (cellAngInt δ S).len

/-- Geometric polar center of a refined cell `S`. -/
def cellCenter (δ : ℝ) (S : RefCell) : ℂ := polar (cellRMid δ S) (cellθMid δ S)

/-- Normalized box coordinates `(x, y) ∈ [-1, 1]²` of `z` relative to refined cell `S`. -/
def cellBoxCoords (δ : ℝ) (S : RefCell) (z : ℂ) : ℝ × ℝ :=
  boxCoords (cellRMid δ S) (cellΔr δ S) (cellθMid δ S) (cellΔθ δ S) z

/-- Whether the top edge of `S` is split into two child cells at the band transition. -/
def cellSplitTop (δ : ℝ) (K₀ : ℕ) (S : RefCell) : Bool :=
  decide (1 ≤ S.band ∧ S.band < K₀ ∧ S.row = refN δ - 1)

/-- Finite set of all valid refined cells up to depth `K₀`. -/
def allValidCells (δ : ℝ) (K₀ : ℕ) : Finset RefCell :=
  ((Finset.range (2 * refN δ)).filter (fun r ↦ 2 ≤ r)).biUnion (fun r ↦
    (Finset.range (colCount δ 0)).image fun c ↦ RefCell.mk 0 r c) ∪
  (Finset.Icc 1 K₀).biUnion fun b ↦
    (Finset.range (refN δ)).biUnion fun r ↦
      (Finset.range (colCount δ b)).image fun c ↦ RefCell.mk b r c

/-- Finite set of all boundary cells `IsBdyCell δ K₀ inDom S` up to depth `K₀`. -/
def bdyCells (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) : Finset RefCell :=
  @Finset.filter _ (IsBdyCell δ K₀ inDom) (Classical.decPred _) (allValidCells δ K₀)

/-- Closed polar strip `[rTopGrid K₀, 1 + σ] × I(K₀, c)` extruded above a level-`K₀` sub-column. -/
def topStripSet (δ : ℝ) (K₀ : ℕ) (σ : ℝ) (c : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Icc (rTopGrid K₀) (1 + σ),
    ∃ θ ∈ (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).toIcc, z = polar r θ}

/-- Inner puncture disk `{z ∈ cellSet δ S | ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < 1/8}`
around the escape center `(xc S, 0)` of a boundary cell `S`. -/
def punctureDisk (δ : ℝ) (xc : RefCell → ℝ) (S : RefCell) : Set ℂ :=
  {z : ℂ | z ∈ cellSet δ S ∧ ‖frameZeta (xc S) (cellBoxCoords δ S z)‖ < 1 / 8}

/-- Canonical representative in `[0, 2π)` of the argument of a nonzero complex number `z`. -/
def modTwoPi (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * π

@[simp]
lemma mem_allValidCells_iff {δ : ℝ} {K₀ : ℕ} {S : RefCell} :
    S ∈ allValidCells δ K₀ ↔ ValidCell δ K₀ S := by
  simp only [allValidCells, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨r, ⟨hr2, hr1⟩, c, hc, rfl⟩ | ⟨b, ⟨hb1, hb2⟩, r, hr, c, hc, rfl⟩)
    · exact ⟨Nat.zero_le _, hc, by simp only [↓reduceIte]; exact ⟨hr1, hr2⟩⟩
    · have hb0 : b ≠ 0 := by omega
      exact ⟨hb2, hc, by simp only [hb0, ↓reduceIte]; exact hr⟩
  · rintro ⟨hbK, hc, hrow⟩
    by_cases hb0 : S.band = 0
    · left
      simp only [hb0, ↓reduceIte] at hrow
      refine ⟨S.row, ⟨hrow.2, hrow.1⟩, S.col, by simpa [hb0] using hc, ?_⟩
      cases S; simp_all
    · right
      simp only [hb0, ↓reduceIte] at hrow
      refine ⟨S.band, ⟨by omega, hbK⟩, S.row, hrow, S.col, hc, ?_⟩
      cases S; rfl

@[simp]
lemma mem_bdyCells_iff {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {S : RefCell} :
    S ∈ bdyCells δ K₀ inDom ↔ IsBdyCell δ K₀ inDom S := by
  unfold bdyCells
  simp only [Finset.mem_filter, mem_allValidCells_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

lemma rTopGrid_pos (K₀ : ℕ) : 0 < rTopGrid K₀ := by
  unfold rTopGrid
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
  linarith

lemma rTopGrid_ge_three_quarters {K₀ : ℕ} (hK : 1 ≤ K₀) : (3 / 4 : ℝ) ≤ rTopGrid K₀ := by
  unfold rTopGrid
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
  linarith

lemma rTopGrid_lt_one (K₀ : ℕ) : rTopGrid K₀ < 1 := by
  unfold rTopGrid
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ (K₀ + 1) := by positivity
  linarith

lemma cellΔr_pos (δ : ℝ) (S : RefCell) : 0 < cellΔr δ S :=
  sub_pos.mpr (cellRBot_lt_cellRTop δ S)

lemma cellΔθ_pos (δ : ℝ) (S : RefCell) : 0 < cellΔθ δ S :=
  (cellAngInt δ S).len_pos

lemma cellΔθ_le_pi_div_4 (δ : ℝ) (S : RefCell) : cellΔθ δ S ≤ π / 4 := by
  have hexp : 4 ≤ (cellAngInt δ S).level := by
    change 4 ≤ if S.band = 0 then refExp δ + 4 else S.band + 3 + refExp δ
    have h4 := four_le_refExp δ
    split_ifs <;> omega
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (cellAngInt δ S).level := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (cellAngInt δ S).level := pow_le_pow_right₀ (by norm_num) (by omega)
  change 2 * π / (2 : ℝ) ^ (cellAngInt δ S).level ≤ π / 4
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos]

lemma cellRBot_ge_rMin {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    rMin δ ≤ cellRBot δ S := by
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  by_cases hb0 : S.band = 0
  · have hrow : 2 ≤ S.row := by
      have := hV.2.2; simp only [hb0, ↓reduceIte] at this; exact this.1
    have hrowR : (2 : ℝ) ≤ (S.row : ℝ) := by exact_mod_cast hrow
    change 1 / (2 * (refN δ : ℝ)) ≤ (if S.band = 0 then (S.row : ℝ) / (4 * (refN δ : ℝ)) else _)
    simp only [hb0, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hb1 : 1 ≤ S.band := by omega
    have h12 : (1 / 2 : ℝ) ≤ cellRBot δ S := by
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ S.band := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ S.band := pow_le_pow_right₀ (by norm_num) hb1
      have hdiv : 1 / (2 : ℝ) ^ S.band ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
      change (1 / 2 : ℝ) ≤ (if S.band = 0 then _ else _)
      simp only [hb0, ↓reduceIte]
      have hnn : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
      linarith
    linarith [rMin_le_inv32 δ]

lemma cellRBot_pos {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    0 < cellRBot δ S :=
  lt_of_lt_of_le (rMin_pos δ) (cellRBot_ge_rMin hV)

lemma cellRTop_le_rTopGrid {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    cellRTop δ S ≤ rTopGrid K₀ := by
  by_cases hb0 : S.band = 0
  · have h12 := cellRTop_le_half_of_band_zero hV hb0
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (K₀ + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (K₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
    unfold rTopGrid; linarith
  · have hb1 : 1 ≤ S.band := by omega
    have hbK : S.band ≤ K₀ := hV.1
    have hsub := cellSet_subset_parentCoarse hV hb1
    have hmem : polar (cellRTop δ S) (cellθMid δ S) ∈ cellSet δ S :=
      ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, cellθMid δ S,
        ⟨by unfold cellθMid; linarith [(cellAngInt δ S).left_lt_right],
         by unfold cellθMid; linarith [(cellAngInt δ S).left_lt_right]⟩, rfl⟩
    have hnorm := CoarseTile.toSet_subset_closedBall (parentCoarse δ S) (hsub hmem)
    rw [mem_closedBall_zero_iff,
      norm_polar ((cellRBot_pos hV).trans (cellRBot_lt_cellRTop δ S)).le]
      at hnorm
    have hpow : (2 : ℝ) ^ (S.band + 1) ≤ (2 : ℝ) ^ (K₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (2 : ℝ) ^ (K₀ + 1) ≤ 1 / (2 : ℝ) ^ (S.band + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    change cellRTop δ S ≤ 1 - 1 / (2 : ℝ) ^ (S.band + 1) at hnorm
    unfold rTopGrid; linarith

lemma cellRMid_mem_Ioo (δ : ℝ) (S : RefCell) :
    cellRMid δ S ∈ Ioo (cellRBot δ S) (cellRTop δ S) := by
  have h := cellRBot_lt_cellRTop δ S
  unfold cellRMid; exact ⟨by linarith, by linarith⟩

lemma cellθMid_mem_Ioo (δ : ℝ) (S : RefCell) :
    cellθMid δ S ∈ Ioo (cellAngInt δ S).left (cellAngInt δ S).right := by
  have h := (cellAngInt δ S).left_lt_right
  unfold cellθMid; exact ⟨by linarith, by linarith⟩

lemma cellCenter_mem_cellSet (δ : ℝ) (S : RefCell) : cellCenter δ S ∈ cellSet δ S :=
  ⟨cellRMid δ S, ⟨(cellRMid_mem_Ioo δ S).1.le, (cellRMid_mem_Ioo δ S).2.le⟩,
    cellθMid δ S, ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩, rfl⟩

lemma cellSet_subset_ball_one {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    cellSet δ S ⊆ ball (0 : ℂ) 1 := by
  rintro z ⟨r, hr, θ, _, rfl⟩
  rw [mem_ball_zero_iff, norm_polar ((cellRBot_pos hV).le.trans hr.1)]
  exact (hr.2.trans (cellRTop_le_rTopGrid hV)).trans_lt (rTopGrid_lt_one K₀)

lemma modTwoPi_mem_Ico (z : ℂ) : modTwoPi z ∈ Ico (0 : ℝ) (2 * π) := by
  unfold modTwoPi
  split_ifs with h
  · exact ⟨h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩

lemma polar_norm_modTwoPi (z : ℂ) : polar ‖z‖ (modTwoPi z) = z := by
  unfold modTwoPi
  split_ifs
  · rw [polar_def]; exact Complex.norm_mul_exp_arg_mul_I z
  · rw [polar_add_two_pi, polar_def]; exact Complex.norm_mul_exp_arg_mul_I z

lemma polar_eq_polar_iff {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    polar r₁ θ₁ = polar r₂ θ₂ ↔ r₁ = r₂ ∧ ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * π) := by
  constructor
  · intro h
    have hr : r₁ = r₂ := by
      have := congrArg norm h
      rwa [norm_polar hr₁.le, norm_polar hr₂.le] at this
    subst hr
    have hrne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hexp : cexp ((θ₁ : ℂ) * I) = cexp ((θ₂ : ℂ) * I) := by
      have h' : (r₁ : ℂ) * cexp ((θ₁ : ℂ) * I) = (r₁ : ℂ) * cexp ((θ₂ : ℂ) * I) := h
      exact mul_left_cancel₀ hrne h'
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add] at him
    refine ⟨rfl, k, ?_⟩
    have h2 : ((k : ℂ) * (2 * ↑π * I)).im = (k : ℝ) * (2 * π) := by simp [mul_assoc]
    have him' := congrArg Complex.im hk
    rw [Complex.add_im, h2] at him'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him'
    linarith
  · rintro ⟨rfl, k, rfl⟩
    exact polar_add_int_mul_two_pi r₁ θ₂ k

lemma cellAngInt_toSet_subset_Ico {δ : ℝ} {K₀ : ℕ} {S : RefCell} (hV : ValidCell δ K₀ S) :
    (cellAngInt δ S).toSet ⊆ Ico (0 : ℝ) (2 * π) := by
  intro θ hθ
  have hlen : (cellAngInt δ S).len = 2 * π / (colCount δ S.band : ℝ) := by
    change 2 * π / (2 : ℝ) ^ colExp δ S.band = _
    rw [colCount_eq_two_pow]; push_cast; rfl
  have hcol_pos : (0 : ℝ) < (colCount δ S.band : ℝ) := by
    rw [colCount_eq_two_pow]; positivity
  have hleft : (0 : ℝ) ≤ (cellAngInt δ S).left := by
    change 0 ≤ ((S.col : ℤ) : ℝ) * (cellAngInt δ S).len
    exact mul_nonneg (by positivity) (cellAngInt δ S).len_pos.le
  have hright : (cellAngInt δ S).right ≤ 2 * π := by
    change (((S.col : ℤ) + 1 : ℤ) : ℝ) * (cellAngInt δ S).len ≤ 2 * π
    rw [hlen]
    have h1 : ((S.col + 1 : ℕ) : ℝ) ≤ (colCount δ S.band : ℝ) := by exact_mod_cast hV.2.1
    rw [mul_div_assoc', div_le_iff₀ hcol_pos]
    have hcast : (((S.col : ℤ) + 1 : ℤ) : ℝ) = ((S.col + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; nlinarith [Real.pi_pos]
  exact ⟨hleft.trans hθ.1, hθ.2.trans_le hright⟩

private lemma continuous_polar_prod : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp ((p.2 : ℂ) * I))
  fun_prop

lemma isClosed_cellSet (δ : ℝ) (S : RefCell) : IsClosed (cellSet δ S) := by
  have heq : cellSet δ S =
      (fun p : ℝ × ℝ ↦ polar p.1 p.2) ''
        (Icc (cellRBot δ S) (cellRTop δ S) ×ˢ (cellAngInt δ S).toIcc) := by
    ext z
    simp only [mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, θ, ⟨hr, hθ⟩, hz.symm⟩,
      fun ⟨r, θ, ⟨hr, hθ⟩, hz⟩ ↦ ⟨r, hr, θ, hθ, hz.symm⟩⟩
  rw [heq]
  exact ((isCompact_Icc.prod isCompact_Icc).image continuous_polar_prod).isClosed

lemma isClosed_topStripSet (δ : ℝ) (K₀ : ℕ) (σ : ℝ) (c : ℕ) :
    IsClosed (topStripSet δ K₀ σ c) := by
  have heq : topStripSet δ K₀ σ c =
      (fun p : ℝ × ℝ ↦ polar p.1 p.2) ''
        (Icc (rTopGrid K₀) (1 + σ) ×ˢ (cellAngInt δ ⟨K₀, refN δ - 1, c⟩).toIcc) := by
    ext z
    simp only [topStripSet, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨r, hr, θ, hθ, hz⟩ ↦ ⟨r, θ, ⟨hr, hθ⟩, hz.symm⟩,
      fun ⟨r, θ, ⟨hr, hθ⟩, hz⟩ ↦ ⟨r, hr, θ, hθ, hz.symm⟩⟩
  rw [heq]
  exact ((isCompact_Icc.prod isCompact_Icc).image continuous_polar_prod).isClosed

lemma cellBoxCoords_mem_Icc_of_mem_cellSet {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) {z : ℂ} (hz : z ∈ cellSet δ S) :
    |(cellBoxCoords δ S z).1| ≤ 1 ∧ |(cellBoxCoords δ S z).2| ≤ 1 := by
  rcases hz with ⟨r, hr, θ, hθ, rfl⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (cellRBot_pos hV) hr.1
  have hθ_lt : |θ - cellθMid δ S| < π := by
    have hlen := (cellAngInt δ S).right_sub_left
    have hle : |θ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
      unfold cellθMid cellΔθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    linarith [cellΔθ_le_pi_div_4 δ S, Real.pi_pos]
  unfold cellBoxCoords
  rw [boxCoords_polar hr_pos hθ_lt]
  have hΔθ := cellΔθ_pos δ S
  have hΔr := cellΔr_pos δ S
  have hlen := (cellAngInt δ S).right_sub_left
  constructor
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hΔθ,
      div_le_one hΔθ]
    have hle : |θ - cellθMid δ S| ≤ cellΔθ δ S / 2 := by
      unfold cellθMid cellΔθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    linarith
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hΔr,
      div_le_one hΔr]
    have hle : |r - cellRMid δ S| ≤ cellΔr δ S / 2 := by
      unfold cellRMid cellΔr; rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
    linarith

/-! ### Section 2: Grid Covering, Vertex Labels, and Cell Specifications -/

private lemma exists_row_band_zero {δ : ℝ} {r : ℝ} (hr1 : rMin δ ≤ r) (hr2 : r ≤ 1 / 2) :
    ∃ row, 2 ≤ row ∧ row < 2 * refN δ ∧
      r ∈ Icc (cellRBot δ ⟨0, row, 0⟩) (cellRTop δ ⟨0, row, 0⟩) := by
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hr0 : 0 ≤ r := (rMin_pos δ).le.trans hr1
  set k := min (2 * refN δ - 1) (Nat.floor (4 * (refN δ : ℝ) * r))
  have hk_lt : k < 2 * refN δ := by
    have h16 := sixteen_le_refN δ
    exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hk_ge2 : 2 ≤ k := by
    refine le_min (by have := sixteen_le_refN δ; omega) ?_
    refine Nat.le_floor ?_
    change (2 : ℝ) ≤ 4 * (refN δ : ℝ) * r
    have hr1' : 1 / (2 * (refN δ : ℝ)) ≤ r := hr1
    rw [div_le_iff₀ (by positivity)] at hr1'
    linarith
  refine ⟨k, hk_ge2, hk_lt, ?_, ?_⟩
  · change (k : ℝ) / (4 * (refN δ : ℝ)) ≤ r
    rw [div_le_iff₀ (by positivity)]
    have hk_leN : k ≤ Nat.floor (4 * (refN δ : ℝ) * r) := min_le_right _ _
    have hk_le : (k : ℝ) ≤ (Nat.floor (4 * (refN δ : ℝ) * r) : ℝ) := by exact_mod_cast hk_leN
    have hfl : (Nat.floor (4 * (refN δ : ℝ) * r) : ℝ) ≤ 4 * (refN δ : ℝ) * r :=
      Nat.floor_le (by positivity)
    linarith
  · change r ≤ ((k + 1 : ℕ) : ℝ) / (4 * (refN δ : ℝ))
    rw [le_div_iff₀ (by positivity)]
    by_cases hm : Nat.floor (4 * (refN δ : ℝ) * r) ≤ 2 * refN δ - 1
    · have hk_eq : k = Nat.floor (4 * (refN δ : ℝ) * r) := min_eq_right hm
      rw [hk_eq]
      have hlt := Nat.lt_floor_add_one (4 * (refN δ : ℝ) * r)
      push_cast; linarith
    · have hk_eq : k = 2 * refN δ - 1 := min_eq_left (by omega)
      have h16 := sixteen_le_refN δ
      have hk1 : k + 1 = 2 * refN δ := by omega
      rw [hk1]; push_cast; nlinarith

private lemma exists_band_row_pos {δ : ℝ} {K₀ : ℕ} {r : ℝ} (hK : 1 ≤ K₀)
    (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ rTopGrid K₀) :
    ∃ b row, 1 ≤ b ∧ b ≤ K₀ ∧ row < refN δ ∧
      r ∈ Icc (cellRBot δ ⟨b, row, 0⟩) (cellRTop δ ⟨b, row, 0⟩) := by
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hex_b : ∃ b, 1 ≤ b ∧ b ≤ K₀ ∧
      1 - 1 / (2 : ℝ) ^ b ≤ r ∧ r ≤ 1 - 1 / (2 : ℝ) ^ (b + 1) := by
    induction K₀, hK using Nat.le_induction with
    | base =>
      refine ⟨1, le_rfl, le_rfl, by norm_num; linarith, ?_⟩
      simpa [rTopGrid] using hr2
    | succ k hk ih =>
      by_cases hle : r ≤ rTopGrid k
      · obtain ⟨b, hb1, hbk, hlo, hhi⟩ := ih hle
        exact ⟨b, hb1, by omega, hlo, hhi⟩
      · push Not at hle
        refine ⟨k + 1, by omega, le_rfl, ?_, hr2⟩
        unfold rTopGrid at hle; linarith
  obtain ⟨b, hb1, hbK, hlo, hhi⟩ := hex_b
  have hb0 : b ≠ 0 := by omega
  set S_sc : ℝ := (2 : ℝ) ^ (b + 1) * (refN δ : ℝ)
  have hS_pos : 0 < S_sc := by positivity
  set t : ℝ := r - (1 - 1 / (2 : ℝ) ^ b)
  have ht_nn : 0 ≤ t := sub_nonneg.mpr hlo
  have ht_hi : t ≤ 1 / (2 : ℝ) ^ (b + 1) := by
    have hpow : 1 / (2 : ℝ) ^ b = 2 * (1 / (2 : ℝ) ^ (b + 1)) := by rw [pow_succ]; ring
    linarith
  set row := min (refN δ - 1) (Nat.floor (S_sc * t))
  have hrow_lt : row < refN δ :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (refN_pos δ) zero_lt_one)
  refine ⟨b, row, hb1, hbK, hrow_lt, ?_, ?_⟩
  · change (if b = 0 then _ else 1 - 1 / (2 : ℝ) ^ b + (row : ℝ) / S_sc) ≤ r
    simp only [hb0, ↓reduceIte]
    have hdiv : (row : ℝ) / S_sc ≤ t := by
      rw [div_le_iff₀ hS_pos]
      have h1N : row ≤ Nat.floor (S_sc * t) := min_le_right _ _
      have h1 : (row : ℝ) ≤ (Nat.floor (S_sc * t) : ℝ) := by exact_mod_cast h1N
      have h2 : (Nat.floor (S_sc * t) : ℝ) ≤ S_sc * t := Nat.floor_le (by positivity)
      linarith
    linarith
  · change r ≤ (if b = 0 then _ else 1 - 1 / (2 : ℝ) ^ b + ((row + 1 : ℕ) : ℝ) / S_sc)
    simp only [hb0, ↓reduceIte]
    have hdiv : t ≤ ((row + 1 : ℕ) : ℝ) / S_sc := by
      rw [le_div_iff₀ hS_pos]
      by_cases hm : Nat.floor (S_sc * t) ≤ refN δ - 1
      · have hrow_eq : row = Nat.floor (S_sc * t) := min_eq_right hm
        rw [hrow_eq]
        have hlt := Nat.lt_floor_add_one (S_sc * t)
        push_cast; linarith
      · have hrow_eq : row = refN δ - 1 := min_eq_left (by omega)
        rw [hrow_eq]
        have hr1' : refN δ - 1 + 1 = refN δ := Nat.sub_add_cancel (refN_pos δ)
        rw [hr1']
        have hmul : S_sc * (1 / (2 : ℝ) ^ (b + 1)) = (refN δ : ℝ) := by
          dsimp only [S_sc]; field_simp
        nlinarith
    linarith

lemma exists_col_mem_toIcc (δ : ℝ) (b r : ℕ) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) (2 * π)) :
    ∃ c < colCount δ b, θ ∈ (cellAngInt δ ⟨b, r, c⟩).toIcc := by
  have hM_pos : 0 < colCount δ b := by rw [colCount_eq_two_pow]; positivity
  have hMR_pos : (0 : ℝ) < (colCount δ b : ℝ) := by exact_mod_cast hM_pos
  set c := min (colCount δ b - 1) (Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)))
  have hc_lt : c < colCount δ b :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
  have hlen : (cellAngInt δ ⟨b, r, c⟩).len = 2 * π / (colCount δ b : ℝ) := by
    change 2 * π / (2 : ℝ) ^ colExp δ b = _
    rw [colCount_eq_two_pow]; push_cast; rfl
  refine ⟨c, hc_lt, ?_, ?_⟩
  · change ((c : ℤ) : ℝ) * (cellAngInt δ ⟨b, r, c⟩).len ≤ θ
    rw [hlen]
    have h1N : c ≤ Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)) := min_le_right _ _
    have h1 : (c : ℝ) ≤ (Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)) : ℝ) := by exact_mod_cast h1N
    have h2 : (Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)) : ℝ) ≤
        θ * (colCount δ b : ℝ) / (2 * π) :=
      Nat.floor_le (by have := hθ.1; positivity)
    have hle : (c : ℝ) * (2 * π / (colCount δ b : ℝ)) ≤ θ := by
      rw [mul_div_assoc', div_le_iff₀ hMR_pos]
      have h3 : (c : ℝ) ≤ θ * (colCount δ b : ℝ) / (2 * π) := h1.trans h2
      rw [le_div_iff₀ Real.two_pi_pos] at h3
      linarith
    simpa using hle
  · change θ ≤ (((c : ℤ) + 1 : ℤ) : ℝ) * (cellAngInt δ ⟨b, r, c⟩).len
    rw [hlen]
    have hlt_M : θ * (colCount δ b : ℝ) / (2 * π) < (colCount δ b : ℝ) := by
      rw [div_lt_iff₀ Real.two_pi_pos]; nlinarith [hθ.2]
    have hfl_lt : Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)) < colCount δ b :=
      (Nat.floor_lt (by have := hθ.1; positivity)).mpr hlt_M
    have hc_eq : c = Nat.floor (θ * (colCount δ b : ℝ) / (2 * π)) :=
      min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
    have hgt := Nat.lt_floor_add_one (θ * (colCount δ b : ℝ) / (2 * π))
    rw [← hc_eq, div_lt_iff₀ Real.two_pi_pos] at hgt
    have hcast : (((c : ℤ) + 1 : ℤ) : ℝ) = (c : ℝ) + 1 := by push_cast; ring
    rw [hcast, mul_div_assoc', le_div_iff₀ hMR_pos]
    linarith

/-- Finite closed cover of `ball 0 (1 + σ)`: every `z ∈ closedBall 0 (1 + σ)` belongs to the
core disk, a valid refined cell `S`, or a top extruded strip `topStripSet`. -/
lemma mem_grid_cover {δ σ : ℝ} {K₀ : ℕ} (hK : 1 ≤ K₀) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (1 + σ)) :
    z ∈ closedBall (0 : ℂ) (rMin δ) ∨
    (∃ S, ValidCell δ K₀ S ∧ z ∈ cellSet δ S) ∨
    (∃ c < colCount δ K₀, z ∈ topStripSet δ K₀ σ c) := by
  rw [mem_closedBall_zero_iff] at hz
  by_cases hcore : ‖z‖ ≤ rMin δ
  · exact Or.inl (mem_closedBall_zero_iff.mpr hcore)
  · push Not at hcore
    set θ := modTwoPi z
    have hθ := modTwoPi_mem_Ico z
    have hpol : polar ‖z‖ θ = z := polar_norm_modTwoPi z
    by_cases htop : ‖z‖ ≤ rTopGrid K₀
    · right; left
      by_cases hhalf : ‖z‖ ≤ 1 / 2
      · obtain ⟨row, hr2, hrhi, hrmem⟩ := exists_row_band_zero hcore.le hhalf
        obtain ⟨c, hc, hθmem⟩ := exists_col_mem_toIcc δ 0 row hθ
        refine ⟨⟨0, row, c⟩, ⟨Nat.zero_le _, hc, by simp only [↓reduceIte]; exact ⟨hr2, hrhi⟩⟩,
          ‖z‖, hrmem, θ, hθmem, hpol.symm⟩
      · push Not at hhalf
        obtain ⟨b, row, hb1, hbK, hrhi, hrmem⟩ := exists_band_row_pos hK hhalf.le htop
        have hb0 : b ≠ 0 := by omega
        obtain ⟨c, hc, hθmem⟩ := exists_col_mem_toIcc δ b row hθ
        refine ⟨⟨b, row, c⟩, ⟨hbK, hc, by simp only [hb0, ↓reduceIte]; exact hrhi⟩,
          ‖z‖, hrmem, θ, hθmem, hpol.symm⟩
    · right; right
      push Not at htop
      obtain ⟨c, hc, hθmem⟩ := exists_col_mem_toIcc δ K₀ (refN δ - 1) hθ
      exact ⟨c, hc, ‖z‖, ⟨htop.le, hz⟩, θ, hθmem, hpol.symm⟩

/-- Geometric vertex label: `true` (`1`) iff every valid refined cell containing `v` lies in
`inDom`, and `false` (`g₁`) otherwise. -/
def vLabel (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) (v : ℂ) : Bool :=
  @decide (∀ S, ValidCell δ K₀ S → v ∈ cellSet δ S → inDom S) (Classical.propDecidable _)

/-- Bottom-edge geometric midpoint of refined cell `S`. -/
def edgeMidB (δ : ℝ) (S : RefCell) : ℂ := polar (cellRBot δ S) (cellθMid δ S)

/-- Right-edge geometric midpoint of refined cell `S`. -/
def edgeMidR (δ : ℝ) (S : RefCell) : ℂ := polar (cellRMid δ S) (cellAngInt δ S).right

/-- Left-edge geometric midpoint of refined cell `S`. -/
def edgeMidL (δ : ℝ) (S : RefCell) : ℂ := polar (cellRMid δ S) (cellAngInt δ S).left

/-- Top-edge geometric midpoint (unsplit top) of refined cell `S`. -/
def edgeMidT (δ : ℝ) (S : RefCell) : ℂ := polar (cellRTop δ S) (cellθMid δ S)

/-- Top-left child edge midpoint (at `x = -1/2, y = 1`) of refined cell `S`. -/
def edgeMidTL (δ : ℝ) (S : RefCell) : ℂ :=
  polar (cellRTop δ S) (((cellAngInt δ S).left + cellθMid δ S) / 2)

/-- Top-right child edge midpoint (at `x = 1/2, y = 1`) of refined cell `S`. -/
def edgeMidTR (δ : ℝ) (S : RefCell) : ℂ :=
  polar (cellRTop δ S) ((cellθMid δ S + (cellAngInt δ S).right) / 2)

/-- Geometric `CellFrameSpec` assigned to a refined cell `S` for domain `inDom`, function `g₁`,
and escape abscissa `xc S`. -/
def cellSpec (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) (g₁ : ℂ → ℂ) (xc : RefCell → ℝ)
    (S : RefCell) : CellFrameSpec :=
  let wS := g₁ (cellCenter δ S)
  let spl := cellSplitTop δ K₀ S
  { lSW := vLabel δ K₀ inDom (polar (cellRBot δ S) (cellAngInt δ S).left)
    lSE := vLabel δ K₀ inDom (polar (cellRBot δ S) (cellAngInt δ S).right)
    lNE := vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).right)
    lNW := vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).left)
    lTM := vLabel δ K₀ inDom (polar (cellRTop δ S) (cellθMid δ S))
    splitTop := spl
    kB := logJump wS (g₁ (edgeMidB δ S))
    kR := logJump wS (g₁ (edgeMidR δ S))
    kTR := if spl then logJump wS (g₁ (edgeMidTR δ S)) else logJump wS (g₁ (edgeMidT δ S))
    kTL := logJump wS (g₁ (edgeMidTL δ S))
    kL := logJump wS (g₁ (edgeMidL δ S))
    xc := xc S }

lemma edgeMidB_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidB δ S ∈ cellSet δ S :=
  ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, cellθMid δ S,
    ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩, rfl⟩

lemma edgeMidR_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidR δ S ∈ cellSet δ S :=
  ⟨cellRMid δ S, ⟨(cellRMid_mem_Ioo δ S).1.le, (cellRMid_mem_Ioo δ S).2.le⟩,
    (cellAngInt δ S).right, ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩

lemma edgeMidL_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidL δ S ∈ cellSet δ S :=
  ⟨cellRMid δ S, ⟨(cellRMid_mem_Ioo δ S).1.le, (cellRMid_mem_Ioo δ S).2.le⟩,
    (cellAngInt δ S).left, ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩

lemma edgeMidT_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidT δ S ∈ cellSet δ S :=
  ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, cellθMid δ S,
    ⟨(cellθMid_mem_Ioo δ S).1.le, (cellθMid_mem_Ioo δ S).2.le⟩, rfl⟩

lemma edgeMidTL_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidTL δ S ∈ cellSet δ S := by
  have hm := cellθMid_mem_Ioo δ S
  exact ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩,
    ((cellAngInt δ S).left + cellθMid δ S) / 2,
    ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩, rfl⟩

lemma edgeMidTR_mem_cellSet (δ : ℝ) (S : RefCell) : edgeMidTR δ S ∈ cellSet δ S := by
  have hm := cellθMid_mem_Ioo δ S
  exact ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩,
    (cellθMid δ S + (cellAngInt δ S).right) / 2,
    ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩, rfl⟩

lemma vLabel_eq_false_of_not_inDom {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hnot : ¬ inDom S) {v : ℂ} (hv : v ∈ cellSet δ S) :
    vLabel δ K₀ inDom v = false := by
  unfold vLabel
  rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
  exact fun h ↦ hnot (h S hV hv)

lemma vLabel_eq_true_of_inDom_not_bdy {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hin : inDom S) (hnb : ¬ IsBdyCell δ K₀ inDom S)
    {v : ℂ} (hv : v ∈ cellSet δ S) :
    vLabel δ K₀ inDom v = true := by
  unfold vLabel
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  intro S' hV' hv'
  by_contra hnot
  exact hnb ⟨hV, hin, S', hV', ⟨v, hv, hv'⟩, hnot⟩

lemma norm_ge_of_bdyCell {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) {z : ℂ} (hz : z ∈ cellSet δ S) :
    (15 / 16) * epsLo δ ≤ ‖g₁ z‖ := by
  obtain ⟨hV, _, S', hV', ⟨w, hwS, hwS'⟩, hnot'⟩ := hB
  have hw_ge : epsLo δ ≤ ‖g₁ w‖ := (D.hcell_bd S' hV' w hwS').2 hnot'
  have hosc : ‖g₁ w - g₁ z‖ ≤ epsLo δ / 16 := D.hcell_osc S hV w hwS z hz
  have htri : ‖g₁ w‖ - ‖g₁ z‖ ≤ ‖g₁ w - g₁ z‖ := norm_sub_norm_le _ _
  linarith

lemma osc_lt_norm_of_bdyCell {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) {z w : ℂ}
    (hz : z ∈ cellSet δ S) (hw : w ∈ cellSet δ S) :
    ‖g₁ z - g₁ w‖ < ‖g₁ w‖ := by
  have hosc := D.hcell_osc S hB.1 z hz w hw
  have hge := norm_ge_of_bdyCell D hB hw
  linarith [epsLo_pos δ]

lemma cellSpec_valid {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0) :
    (cellSpec δ D.maxLevel D.inDom g₁ xc S).Valid := by
  have hC := cellCenter_mem_cellSet δ S
  have hne : ∀ u ∈ cellSet δ S, g₁ u ≠ 0 := fun u hu ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hu))
  have hjump : ∀ u ∈ cellSet δ S, |logJump (g₁ (cellCenter δ S)) (g₁ u)| ≤ 1 := fun u hu ↦
    (smallLog_eq_add_logJump (hne _ hC) (hne _ hu) (hne _ hC)
      (osc_lt_norm_of_bdyCell D hB hC hu)
      (osc_lt_norm_of_bdyCell D hB hC hC)
      (osc_lt_norm_of_bdyCell D hB hC hu)).2
  refine ⟨hjump _ (edgeMidB_mem_cellSet δ S), hjump _ (edgeMidR_mem_cellSet δ S), ?_,
    hjump _ (edgeMidTL_mem_cellSet δ S), hjump _ (edgeMidL_mem_cellSet δ S), hxc.1, hxc.2⟩
  change |if cellSplitTop δ D.maxLevel S then logJump _ (g₁ (edgeMidTR δ S))
    else logJump _ (g₁ (edgeMidT δ S))| ≤ 1
  split_ifs
  · exact hjump _ (edgeMidTR_mem_cellSet δ S)
  · exact hjump _ (edgeMidT_mem_cellSet δ S)

/-! ### Section 3: Edge Interpolation, Local Evaluators, and Collar Identities -/

/-- Unified edge interpolation formula matching `1` when both endpoints are `true`, `w` when both
are `false`, and `cexp (edgeWeight lu lv t * smallLog w₀ w)` across mixed edges. -/
def edgeInterp (lu lv : Bool) (t : ℝ) (w₀ w : ℂ) : ℂ :=
  if lu = true ∧ lv = true then 1
  else if lu = false ∧ lv = false then w
  else cexp ((edgeWeight lu lv t : ℂ) * smallLog w₀ w)

@[simp]
lemma edgeInterp_true_true (t : ℝ) (w₀ w : ℂ) : edgeInterp true true t w₀ w = 1 := rfl

@[simp]
lemma edgeInterp_false_false (t : ℝ) (w₀ w : ℂ) : edgeInterp false false t w₀ w = w := rfl

lemma edgeInterp_eq_cexp (lu lv : Bool) (t : ℝ) {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    edgeInterp lu lv t w₀ w = cexp ((edgeWeight lu lv t : ℂ) * smallLog w₀ w) := by
  unfold edgeInterp
  cases lu <;> cases lv <;> simp [cexp_smallLog hw₀ hw]

lemma edgeInterp_of_le_quarter (lu lv : Bool) {t : ℝ} {w₀ w : ℂ} (ht : t ≤ 1 / 4)
    (hne : lu = false → lv = true → w₀ ≠ 0 ∧ w ≠ 0) :
    edgeInterp lu lv t w₀ w = if lu then 1 else w := by
  unfold edgeInterp
  cases lu <;> cases lv
  · simp
  · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
    rw [edgeWeight_of_le_quarter false true ht, boolBit_false, Complex.ofReal_one, one_mul]
    exact cexp_smallLog (hne rfl rfl).1 (hne rfl rfl).2
  · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
    rw [edgeWeight_of_le_quarter true false ht, boolBit_true, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  · simp

lemma edgeInterp_of_three_quarters_le (lu lv : Bool) {t : ℝ} {w₀ w : ℂ} (ht : 3 / 4 ≤ t)
    (hne : lv = false → lu = true → w₀ ≠ 0 ∧ w ≠ 0) :
    edgeInterp lu lv t w₀ w = if lv then 1 else w := by
  unfold edgeInterp
  cases lu <;> cases lv
  · simp
  · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
    rw [edgeWeight_of_three_quarters_le false true ht, boolBit_true, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
    rw [edgeWeight_of_three_quarters_le true false ht, boolBit_false, Complex.ofReal_one, one_mul]
    exact cexp_smallLog (hne rfl rfl).1 (hne rfl rfl).2
  · simp

/-- Cell-local evaluator: `g₁` outside `inDom`, `1` on interior cells, and `cellModelPolar` on
boundary cells. -/
def cellEval (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) (g₁ : ℂ → ℂ) (xc : RefCell → ℝ)
    (S : RefCell) (z : ℂ) : ℂ :=
  if @decide (¬ inDom S) (Classical.propDecidable _) then g₁ z
  else if @decide (¬ IsBdyCell δ K₀ inDom S) (Classical.propDecidable _) then 1
  else cellModelPolar (cellSpec δ K₀ inDom g₁ xc S)
    (cellRMid δ S) (cellΔr δ S) (cellθMid δ S) (cellΔθ δ S) (g₁ (cellCenter δ S)) g₁ z

/-- Top-extruded sub-column evaluator above `⟨K₀, refN δ - 1, c⟩` on `[rTopGrid K₀, 1 + σ]`. -/
def topStripEval (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) (g₁ : ℂ → ℂ) (c : ℕ) (z : ℂ) : ℂ :=
  let S := RefCell.mk K₀ (refN δ - 1) c
  let lNW := vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).left)
  let lNE := vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).right)
  edgeInterp lNW lNE
    ((polarWrap (cellθMid δ S) (Complex.arg z) - (cellAngInt δ S).left) / cellΔθ δ S)
    (g₁ (edgeMidT δ S)) (g₁ z)

/-- Global raw skeleton function on `ball 0 (1 + D.sigma)`, defined piecewise on the core disk
`‖z‖ ≤ rMin δ`, valid refined cells via `cellEval`, and top extruded strips via `topStripEval`. -/
def rawSkeleton {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc : RefCell → ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ rMin δ then
    if @decide D.coreIn (Classical.propDecidable _) then 1 else g₁ z
  else @dite ℂ (∃ S, ValidCell δ D.maxLevel S ∧ z ∈ cellSet δ S) (Classical.propDecidable _)
    (fun hC ↦ cellEval δ D.maxLevel D.inDom g₁ xc (Classical.choose hC) z)
    (fun _ ↦ @dite ℂ (∃ c, c < colCount δ D.maxLevel ∧ z ∈ topStripSet δ D.maxLevel D.sigma c)
      (Classical.propDecidable _)
      (fun hT ↦ topStripEval δ D.maxLevel D.inDom g₁ (Classical.choose hT) z)
      (fun _ ↦ g₁ z))

private lemma cellEval_bdy_collar_aux {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {S : RefCell}
    (hB : IsBdyCell δ D.maxLevel D.inDom S) {z m : ℂ}
    (hz : z ∈ cellSet δ S) (hm : m ∈ cellSet δ S) :
    smallLog (g₁ (cellCenter δ S)) (g₁ z) +
        (logJump (g₁ (cellCenter δ S)) (g₁ m) : ℂ) * (2 * π * I) =
      smallLog (g₁ m) (g₁ z) ∧ g₁ m ≠ 0 ∧ g₁ z ≠ 0 := by
  have hC := cellCenter_mem_cellSet δ S
  have hne : ∀ u ∈ cellSet δ S, g₁ u ≠ 0 := fun u hu ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [epsLo_pos δ]) (norm_ge_of_bdyCell D hB hu))
  have h1 := (smallLog_eq_add_logJump (hne _ hC) (hne _ hm) (hne _ hz)
    (osc_lt_norm_of_bdyCell D hB hC hm)
    (osc_lt_norm_of_bdyCell D hB hz hC)
    (osc_lt_norm_of_bdyCell D hB hz hm)).1
  exact ⟨h1.symm, hne _ hm, hne _ hz⟩

lemma cellBoxCoords_fst_add_one_div_two {δ : ℝ} {S : RefCell} {z : ℂ} :
    ((cellBoxCoords δ S z).1 + 1) / 2 =
      (polarWrap (cellθMid δ S) (Complex.arg z) - (cellAngInt δ S).left) / cellΔθ δ S := by
  have hΔθ : cellΔθ δ S ≠ 0 := (cellΔθ_pos δ S).ne'
  have hlen : (cellAngInt δ S).right - (cellAngInt δ S).left = cellΔθ δ S :=
    (cellAngInt δ S).right_sub_left
  change (2 * (polarWrap (cellθMid δ S) (Complex.arg z) - cellθMid δ S) / cellΔθ δ S + 1) / 2 = _
  unfold cellθMid
  field_simp [hΔθ]
  linarith

lemma cellBoxCoords_snd_add_one_div_two {δ : ℝ} {S : RefCell} {z : ℂ} :
    ((cellBoxCoords δ S z).2 + 1) / 2 = (‖z‖ - cellRBot δ S) / cellΔr δ S := by
  have hΔr : cellRTop δ S - cellRBot δ S ≠ 0 := (cellΔr_pos δ S).ne'
  change (2 * (‖z‖ - cellRMid δ S) / cellΔr δ S + 1) / 2 = _
  unfold cellRMid cellΔr
  field_simp [hΔr]
  ring

lemma cellEval_eq_of_bdy {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {g₁ : ℂ → ℂ}
    {xc : RefCell → ℝ} {S : RefCell} (hB : IsBdyCell δ K₀ inDom S) (z : ℂ) :
    cellEval δ K₀ inDom g₁ xc S z =
      cellModel (cellSpec δ K₀ inDom g₁ xc S) (g₁ (cellCenter δ S))
        (cellBoxCoords δ S z) (g₁ z) := by
  unfold cellEval
  have h1 : @decide (¬ inDom S) (Classical.propDecidable _) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hB.2.1)
  have h2 : @decide (¬ IsBdyCell δ K₀ inDom S) (Classical.propDecidable _) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hB)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rfl

lemma cellEval_eq_edgeB {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S) (hy : (cellBoxCoords δ S z).2 ≤ -15 / 16) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      edgeInterp
        (vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).left))
        (vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).right))
        (((cellBoxCoords δ S z).1 + 1) / 2) (g₁ (edgeMidB δ S)) (g₁ z) := by
  have hSW_mem : polar (cellRBot δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).left,
      ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
  have hSE_mem : polar (cellRBot δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).right,
      ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
  by_cases hin : D.inDom S
  · by_cases hB : IsBdyCell δ D.maxLevel D.inDom S
    · rw [cellEval_eq_of_bdy hB]
      obtain ⟨hx1, hy1⟩ := cellBoxCoords_mem_Icc_of_mem_cellSet hV hz
      rw [cellModel_eq_edgeB (cellSpec_valid D hB hxc) _ _ hx1 (abs_le.mp hy1).1 hy]
      obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidB_mem_cellSet δ S)
      rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne]
      dsimp only [cellSpec]
      rw [hlog]; rfl
    · rw [vLabel_eq_true_of_inDom_not_bdy hV hin hB hSW_mem,
        vLabel_eq_true_of_inDom_not_bdy hV hin hB hSE_mem, edgeInterp_true_true]
      unfold cellEval
      simp only [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hin),
        @decide_eq_true _ (Classical.propDecidable _) hB, Bool.false_eq_true, ↓reduceIte]
  · rw [vLabel_eq_false_of_not_inDom hV hin hSW_mem,
      vLabel_eq_false_of_not_inDom hV hin hSE_mem, edgeInterp_false_false]
    unfold cellEval
    simp only [@decide_eq_true _ (Classical.propDecidable _) hin, ↓reduceIte]

lemma cellEval_eq_edgeR {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S) (hx : 15 / 16 ≤ (cellBoxCoords δ S z).1) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      edgeInterp
        (vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).right))
        (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).right))
        (((cellBoxCoords δ S z).2 + 1) / 2) (g₁ (edgeMidR δ S)) (g₁ z) := by
  have hSE_mem : polar (cellRBot δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).right,
      ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
  have hNE_mem : polar (cellRTop δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
    ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).right,
      ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
  by_cases hin : D.inDom S
  · by_cases hB : IsBdyCell δ D.maxLevel D.inDom S
    · rw [cellEval_eq_of_bdy hB]
      obtain ⟨hx1, hy1⟩ := cellBoxCoords_mem_Icc_of_mem_cellSet hV hz
      rw [cellModel_eq_edgeR (cellSpec_valid D hB hxc) _ _ hx (abs_le.mp hx1).2 hy1]
      obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidR_mem_cellSet δ S)
      rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne]
      dsimp only [cellSpec]
      rw [hlog]; rfl
    · rw [vLabel_eq_true_of_inDom_not_bdy hV hin hB hSE_mem,
        vLabel_eq_true_of_inDom_not_bdy hV hin hB hNE_mem, edgeInterp_true_true]
      unfold cellEval
      simp only [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hin),
        @decide_eq_true _ (Classical.propDecidable _) hB, Bool.false_eq_true, ↓reduceIte]
  · rw [vLabel_eq_false_of_not_inDom hV hin hSE_mem,
      vLabel_eq_false_of_not_inDom hV hin hNE_mem, edgeInterp_false_false]
    unfold cellEval
    simp only [@decide_eq_true _ (Classical.propDecidable _) hin, ↓reduceIte]

lemma cellEval_eq_edgeL {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S) (hx : (cellBoxCoords δ S z).1 ≤ -15 / 16) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      edgeInterp
        (vLabel δ D.maxLevel D.inDom (polar (cellRBot δ S) (cellAngInt δ S).left))
        (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).left))
        (((cellBoxCoords δ S z).2 + 1) / 2) (g₁ (edgeMidL δ S)) (g₁ z) := by
  have hSW_mem : polar (cellRBot δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
    ⟨cellRBot δ S, ⟨le_rfl, (cellRBot_lt_cellRTop δ S).le⟩, (cellAngInt δ S).left,
      ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
  have hNW_mem : polar (cellRTop δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
    ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).left,
      ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
  by_cases hin : D.inDom S
  · by_cases hB : IsBdyCell δ D.maxLevel D.inDom S
    · rw [cellEval_eq_of_bdy hB]
      obtain ⟨hx1, hy1⟩ := cellBoxCoords_mem_Icc_of_mem_cellSet hV hz
      rw [cellModel_eq_edgeL (cellSpec_valid D hB hxc) _ _ (abs_le.mp hx1).1 hx hy1]
      obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidL_mem_cellSet δ S)
      rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne]
      dsimp only [cellSpec]
      rw [hlog]; rfl
    · rw [vLabel_eq_true_of_inDom_not_bdy hV hin hB hSW_mem,
        vLabel_eq_true_of_inDom_not_bdy hV hin hB hNW_mem, edgeInterp_true_true]
      unfold cellEval
      simp only [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hin),
        @decide_eq_true _ (Classical.propDecidable _) hB, Bool.false_eq_true, ↓reduceIte]
  · rw [vLabel_eq_false_of_not_inDom hV hin hSW_mem,
      vLabel_eq_false_of_not_inDom hV hin hNW_mem, edgeInterp_false_false]
    unfold cellEval
    simp only [@decide_eq_true _ (Classical.propDecidable _) hin, ↓reduceIte]

lemma cellEval_eq_edgeT {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) {xc : RefCell → ℝ} {S : RefCell}
    (hV : ValidCell δ D.maxLevel S) (hxc : -1 / 2 ≤ xc S ∧ xc S ≤ 0)
    {z : ℂ} (hz : z ∈ cellSet δ S) (hy : 15 / 16 ≤ (cellBoxCoords δ S z).2) :
    cellEval δ D.maxLevel D.inDom g₁ xc S z =
      if cellSplitTop δ D.maxLevel S then
        if (cellBoxCoords δ S z).1 < 0 then
          edgeInterp
            (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).left))
            (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellθMid δ S)))
            ((cellBoxCoords δ S z).1 + 1) (g₁ (edgeMidTL δ S)) (g₁ z)
        else
          edgeInterp
            (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellθMid δ S)))
            (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).right))
            (cellBoxCoords δ S z).1 (g₁ (edgeMidTR δ S)) (g₁ z)
      else
        edgeInterp
          (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).left))
          (vLabel δ D.maxLevel D.inDom (polar (cellRTop δ S) (cellAngInt δ S).right))
          (((cellBoxCoords δ S z).1 + 1) / 2) (g₁ (edgeMidT δ S)) (g₁ z) := by
  have hNW_mem : polar (cellRTop δ S) (cellAngInt δ S).left ∈ cellSet δ S :=
    ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).left,
      ⟨le_rfl, (cellAngInt δ S).left_lt_right.le⟩, rfl⟩
  have hNE_mem : polar (cellRTop δ S) (cellAngInt δ S).right ∈ cellSet δ S :=
    ⟨cellRTop δ S, ⟨(cellRBot_lt_cellRTop δ S).le, le_rfl⟩, (cellAngInt δ S).right,
      ⟨(cellAngInt δ S).left_lt_right.le, le_rfl⟩, rfl⟩
  have hTM_mem : polar (cellRTop δ S) (cellθMid δ S) ∈ cellSet δ S := edgeMidT_mem_cellSet δ S
  by_cases hin : D.inDom S
  · by_cases hB : IsBdyCell δ D.maxLevel D.inDom S
    · rw [cellEval_eq_of_bdy hB]
      obtain ⟨hx1, hy1⟩ := cellBoxCoords_mem_Icc_of_mem_cellSet hV hz
      rw [cellModel_eq_edgeT (cellSpec_valid D hB hxc) _ _ hx1 hy (abs_le.mp hy1).2]
      by_cases hsp : cellSplitTop δ D.maxLevel S = true
      · simp only [cellSpec, hsp, ↓reduceIte]
        by_cases hx0 : (cellBoxCoords δ S z).1 < 0
        · simp only [hx0, ↓reduceIte]
          obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidTL_mem_cellSet δ S)
          rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne, hlog]
        · simp only [hx0, ↓reduceIte]
          obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidTR_mem_cellSet δ S)
          rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne, hlog]
      · simp only [cellSpec, hsp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlog, hm_ne, hz_ne⟩ := cellEval_bdy_collar_aux D hB hz (edgeMidT_mem_cellSet δ S)
        rw [edgeInterp_eq_cexp _ _ _ hm_ne hz_ne, hlog]
    · rw [vLabel_eq_true_of_inDom_not_bdy hV hin hB hNW_mem,
        vLabel_eq_true_of_inDom_not_bdy hV hin hB hNE_mem,
        vLabel_eq_true_of_inDom_not_bdy hV hin hB hTM_mem]
      unfold cellEval
      simp only [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hin),
        @decide_eq_true _ (Classical.propDecidable _) hB, Bool.false_eq_true, ↓reduceIte,
        edgeInterp_true_true, ite_self]
  · rw [vLabel_eq_false_of_not_inDom hV hin hNW_mem,
      vLabel_eq_false_of_not_inDom hV hin hNE_mem,
      vLabel_eq_false_of_not_inDom hV hin hTM_mem]
    unfold cellEval
    simp only [@decide_eq_true _ (Classical.propDecidable _) hin, ↓reduceIte,
      edgeInterp_false_false, ite_self]

lemma rTopGrid_eq (K₀ : ℕ) : rTopGrid K₀ = 1 - 1 / (2 : ℝ) ^ (K₀ + 1) := rfl

lemma cellRMid_eq (δ : ℝ) (S : RefCell) : cellRMid δ S = (cellRBot δ S + cellRTop δ S) / 2 := rfl

lemma cellΔr_eq (δ : ℝ) (S : RefCell) : cellΔr δ S = cellRTop δ S - cellRBot δ S := rfl

lemma cellθMid_eq (δ : ℝ) (S : RefCell) :
    cellθMid δ S = ((cellAngInt δ S).left + (cellAngInt δ S).right) / 2 := rfl

lemma cellΔθ_eq (δ : ℝ) (S : RefCell) : cellΔθ δ S = (cellAngInt δ S).len := rfl

lemma edgeMidB_eq (δ : ℝ) (S : RefCell) : edgeMidB δ S = polar (cellRBot δ S) (cellθMid δ S) := rfl

lemma edgeMidR_eq (δ : ℝ) (S : RefCell) :
    edgeMidR δ S = polar (cellRMid δ S) (cellAngInt δ S).right := rfl

lemma edgeMidL_eq (δ : ℝ) (S : RefCell) :
    edgeMidL δ S = polar (cellRMid δ S) (cellAngInt δ S).left := rfl

lemma edgeMidT_eq (δ : ℝ) (S : RefCell) : edgeMidT δ S = polar (cellRTop δ S) (cellθMid δ S) := rfl

lemma edgeMidTL_eq (δ : ℝ) (S : RefCell) :
    edgeMidTL δ S = polar (cellRTop δ S) (((cellAngInt δ S).left + cellθMid δ S) / 2) := rfl

lemma edgeMidTR_eq (δ : ℝ) (S : RefCell) :
    edgeMidTR δ S = polar (cellRTop δ S) ((cellθMid δ S + (cellAngInt δ S).right) / 2) := rfl

lemma vLabel_eq_true_iff {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {v : ℂ} :
    vLabel δ K₀ inDom v = true ↔ ∀ S, ValidCell δ K₀ S → v ∈ cellSet δ S → inDom S := by
  unfold vLabel; exact @decide_eq_true_iff _ (Classical.propDecidable _)

lemma vLabel_eq_false_iff {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {v : ℂ} :
    vLabel δ K₀ inDom v = false ↔ ¬ ∀ S, ValidCell δ K₀ S → v ∈ cellSet δ S → inDom S := by
  unfold vLabel; exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

lemma cellSplitTop_eq_true_iff {δ : ℝ} {K₀ : ℕ} {S : RefCell} :
    cellSplitTop δ K₀ S = true ↔ 1 ≤ S.band ∧ S.band < K₀ ∧ S.row = refN δ - 1 := by
  unfold cellSplitTop; exact decide_eq_true_iff

lemma cellSplitTop_of_band_eq {δ : ℝ} {K₀ : ℕ} {S : RefCell} (h : S.band = K₀) :
    cellSplitTop δ K₀ S = false := by
  unfold cellSplitTop; simp [h]

lemma cellEval_eq_of_not_inDom {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {g₁ : ℂ → ℂ}
    {xc : RefCell → ℝ} {S : RefCell} (hnot : ¬ inDom S) (z : ℂ) :
    cellEval δ K₀ inDom g₁ xc S z = g₁ z := by
  unfold cellEval
  simp only [@decide_eq_true _ (Classical.propDecidable _) hnot, ↓reduceIte]

lemma cellEval_eq_of_inDom_not_bdy {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {g₁ : ℂ → ℂ}
    {xc : RefCell → ℝ} {S : RefCell} (hin : inDom S) (hnb : ¬ IsBdyCell δ K₀ inDom S) (z : ℂ) :
    cellEval δ K₀ inDom g₁ xc S z = 1 := by
  unfold cellEval
  simp only [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hin),
    @decide_eq_true _ (Classical.propDecidable _) hnb, Bool.false_eq_true, ↓reduceIte]

lemma topStripEval_eq {δ : ℝ} {K₀ : ℕ} {inDom : RefCell → Prop} {g₁ : ℂ → ℂ} (c : ℕ) (z : ℂ) :
    topStripEval δ K₀ inDom g₁ c z =
      let S := RefCell.mk K₀ (refN δ - 1) c
      edgeInterp
        (vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).left))
        (vLabel δ K₀ inDom (polar (cellRTop δ S) (cellAngInt δ S).right))
        ((polarWrap (cellθMid δ S) (Complex.arg z) - (cellAngInt δ S).left) / cellΔθ δ S)
        (g₁ (edgeMidT δ S)) (g₁ z) := rfl

lemma edgeInterp_eq_ite (lu lv : Bool) (t : ℝ) (w₀ w : ℂ) :
    edgeInterp lu lv t w₀ w =
      if lu = true ∧ lv = true then 1
      else if lu = false ∧ lv = false then w
      else cexp ((edgeWeight lu lv t : ℂ) * smallLog w₀ w) := rfl

lemma rawSkeleton_eq_core_raw {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc : RefCell → ℝ) {z : ℂ} (hz : ‖z‖ ≤ rMin δ) :
    rawSkeleton D xc z = if @decide D.coreIn (Classical.propDecidable _) then 1 else g₁ z := by
  unfold rawSkeleton; simp only [hz, ↓reduceIte]

lemma rawSkeleton_eq_choose_cell {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc : RefCell → ℝ) {z : ℂ}
    (hcore : ¬ ‖z‖ ≤ rMin δ) (hC : ∃ S, ValidCell δ D.maxLevel S ∧ z ∈ cellSet δ S) :
    rawSkeleton D xc z = cellEval δ D.maxLevel D.inDom g₁ xc (Classical.choose hC) z := by
  unfold rawSkeleton; simp only [hcore, ↓reduceIte, hC, ↓reduceDIte]

lemma rawSkeleton_eq_choose_top {δ K_bdy K_coarse : ℝ} {g₁ : ℂ → ℂ}
    (D : CarlesonDomain δ g₁ K_bdy K_coarse) (xc : RefCell → ℝ) {z : ℂ}
    (hcore : ¬ ‖z‖ ≤ rMin δ) (hnotC : ¬ ∃ S, ValidCell δ D.maxLevel S ∧ z ∈ cellSet δ S)
    (hT : ∃ c, c < colCount δ D.maxLevel ∧ z ∈ topStripSet δ D.maxLevel D.sigma c) :
    rawSkeleton D xc z = topStripEval δ D.maxLevel D.inDom g₁ (Classical.choose hT) z := by
  unfold rawSkeleton; simp only [hcore, ↓reduceIte, hnotC, hT, ↓reduceDIte]

end Complex.WickGrid
