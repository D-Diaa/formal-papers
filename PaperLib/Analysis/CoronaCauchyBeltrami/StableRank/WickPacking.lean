/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WickTiles
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log

/-!
# Coarse Tile Hierarchy, Wraparound Touching, and Carleson Packing Algebra

This module provides the combinatorial and Carleson-packing infrastructure for Lemma G
(`WickDomain`):

1. **Coarse Tile Hierarchy**: defines `subTile`, `strictSubTile`, `parentOf`, `leftNb`,
   `rightNb`, and characterizes dyadic containment by floor division (`subTile_iff_div`).
2. **Wraparound Touching**: characterizes intersecting valid coarse tiles (`coarse_touching_cases`)
   including `0 ≡ 2π` wraparound.
3. **Carleson Packing Algebra**: proves `IsCoarsePacked` preservation under unions, left/right
   neighbors (`C → 3 * C`), parents (`C → 2 * C`), children (`C → 1 + C`), and boundary-column
   descendants (`C → 4 + 4 * C`), plus `wall_endpoint_of_nb_not_sub`.
4. **Thresholds and Refined Polar Grid Instantiation**: defines the `δ`-parameterized thresholds
   (`alphaHi`, `alphaMid`, `epsLo`), dyadic refinement (`refExp`, `refN`, `rMin`), refined-cell
   wrappers (`colCount`, `colExp`, `cellRBot`, `cellRTop`, `cellAngInt`, `cellSet`, `ValidCell`,
   `TouchingCells`, `IsBdyCell`, `parentCoarse`), and `CarlesonDomain`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MeasureTheory Real Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Complex.WickPacking

open Complex.WickDyadic PaperLib.Complex.WickTiles
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape

/-! ### Section 1: Coarse Tile Hierarchy, Touching, and Carleson Packing Algebra -/

/-- Dyadic containment of coarse tiles: `T` lies at or above `T'` radially and inside `T'`
angularly. -/
def subTile (T T' : CoarseTile) : Prop :=
  T'.level ≤ T.level ∧ T.angInt.toSet ⊆ T'.angInt.toSet

/-- Strict dyadic containment of coarse tiles (`T'.level < T.level`). -/
def strictSubTile (T T' : CoarseTile) : Prop :=
  T'.level < T.level ∧ T.angInt.toSet ⊆ T'.angInt.toSet

/-- Dyadic parent of a coarse tile (`level - 1`, `idx / 2`). -/
def parentOf (T : CoarseTile) : CoarseTile :=
  ⟨T.level - 1, T.idx / 2⟩

/-- Cyclic left angular neighbor of a coarse tile at the same level. -/
def leftNb (T : CoarseTile) : CoarseTile :=
  ⟨T.level, (T.idx + 2 ^ (T.level + 3) - 1) % 2 ^ (T.level + 3)⟩

/-- Cyclic right angular neighbor of a coarse tile at the same level. -/
def rightNb (T : CoarseTile) : CoarseTile :=
  ⟨T.level, (T.idx + 1) % 2 ^ (T.level + 3)⟩

@[simp] lemma subTile_refl (T : CoarseTile) : subTile T T :=
  ⟨le_rfl, Subset.rfl⟩

lemma subTile_trans {T₁ T₂ T₃ : CoarseTile} (h12 : subTile T₁ T₂) (h23 : subTile T₂ T₃) :
    subTile T₁ T₃ :=
  ⟨h23.1.trans h12.1, h12.2.trans h23.2⟩

lemma strictSubTile.subTile {T T' : CoarseTile} (h : strictSubTile T T') : subTile T T' :=
  ⟨h.1.le, h.2⟩

lemma strictSubTile_trans_sub {T₁ T₂ T₃ : CoarseTile}
    (h12 : strictSubTile T₁ T₂) (h23 : subTile T₂ T₃) : strictSubTile T₁ T₃ :=
  ⟨lt_of_le_of_lt h23.1 h12.1, h12.2.trans h23.2⟩

lemma sub_trans_strictSubTile {T₁ T₂ T₃ : CoarseTile}
    (h12 : subTile T₁ T₂) (h23 : strictSubTile T₂ T₃) : strictSubTile T₁ T₃ :=
  ⟨lt_of_lt_of_le h23.1 h12.1, h12.2.trans h23.2⟩

lemma coarse_angInt_nonempty (T : CoarseTile) : T.angInt.toSet.Nonempty :=
  ⟨T.angInt.left, left_mem_Ico.mpr T.angInt.left_lt_right⟩

/-- Characterization of dyadic interval inclusion by integer floor division. -/
lemma dyadic_subset_iff_div {I J : DyadicInt} (hlev : J.level ≤ I.level) :
    I.toSet ⊆ J.toSet ↔
      J.idx * (2 : ℤ) ^ (I.level - J.level) ≤ I.idx ∧
      I.idx < (J.idx + 1) * (2 : ℤ) ^ (I.level - J.level) := by
  set d := I.level - J.level
  have hpow : (2 : ℝ) ^ I.level = (2 : ℝ) ^ d * (2 : ℝ) ^ J.level := by
    rw [← pow_add, Nat.sub_add_cancel hlev]
  have hlen : J.len = ((2 : ℤ) ^ d : ℝ) * I.len := by
    change 2 * π / (2 : ℝ) ^ J.level = ((2 : ℤ) ^ d : ℝ) * (2 * π / (2 : ℝ) ^ I.level)
    rw [hpow]; push_cast
    have h1 : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ J.level ≠ 0 := by positivity
    field_simp [h1, h2]
  have hJl : J.left = ((J.idx * (2 : ℤ) ^ d : ℤ) : ℝ) * I.len := by
    change (J.idx : ℝ) * J.len = _; rw [hlen]; push_cast; ring
  have hJr : J.right = (((J.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) * I.len := by
    change ((J.idx + 1 : ℤ) : ℝ) * J.len = _; rw [hlen]; push_cast; ring
  have hIpos : 0 < I.len := I.len_pos
  constructor
  · intro hsub
    have hmem : I.left ∈ J.toSet := hsub (left_mem_Ico.mpr I.left_lt_right)
    have hl : J.left ≤ I.left := hmem.1
    have hr : I.left < J.right := hmem.2
    rw [hJl] at hl; rw [hJr] at hr
    have h1 : ((J.idx * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (I.idx : ℝ) :=
      le_of_mul_le_mul_right hl hIpos
    have h2 : (I.idx : ℝ) < (((J.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) :=
      lt_of_mul_lt_mul_right hr hIpos.le
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩ x hx
    change x ∈ Ico _ _ at hx ⊢; rw [mem_Ico] at hx ⊢
    rw [hJl, hJr]
    have hle1 : ((J.idx * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (I.idx : ℝ) := by exact_mod_cast h1
    have hle2 : ((I.idx + 1 : ℤ) : ℝ) ≤ (((J.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr h2
    exact ⟨(mul_le_mul_of_nonneg_right hle1 hIpos.le).trans hx.1,
      hx.2.trans_le (mul_le_mul_of_nonneg_right hle2 hIpos.le)⟩

lemma subTile_iff_div {T T' : CoarseTile} :
    subTile T T' ↔ T'.level ≤ T.level ∧ T.idx / 2 ^ (T.level - T'.level) = T'.idx := by
  constructor
  · rintro ⟨hlev, hsub⟩
    have hlev' : T'.angInt.level ≤ T.angInt.level := by
      change T'.level + 3 ≤ T.level + 3; omega
    have hiff := (dyadic_subset_iff_div hlev').mp hsub
    have hd : T.angInt.level - T'.angInt.level = T.level - T'.level := by
      change T.level + 3 - (T'.level + 3) = _; omega
    rw [hd] at hiff
    have hiff1 : (T'.idx : ℤ) * ↑(2 ^ (T.level - T'.level)) ≤ (T.idx : ℤ) := hiff.1
    have hiff2 : (T.idx : ℤ) < ((T'.idx : ℤ) + 1) * ↑(2 ^ (T.level - T'.level)) := hiff.2
    have h1 : T'.idx * 2 ^ (T.level - T'.level) ≤ T.idx := by exact_mod_cast hiff1
    have h2 : T.idx < (T'.idx + 1) * 2 ^ (T.level - T'.level) := by exact_mod_cast hiff2
    refine ⟨hlev, ?_⟩
    have hpos : 0 < 2 ^ (T.level - T'.level) := Nat.pos_of_ne_zero (by positivity)
    have hlo : T'.idx ≤ T.idx / 2 ^ (T.level - T'.level) :=
      (Nat.le_div_iff_mul_le hpos).mpr h1
    have hhi : T.idx / 2 ^ (T.level - T'.level) < T'.idx + 1 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr h2
    omega
  · rintro ⟨hlev, hdiv⟩
    refine ⟨hlev, ?_⟩
    have hlev' : T'.angInt.level ≤ T.angInt.level := by
      change T'.level + 3 ≤ T.level + 3; omega
    rw [dyadic_subset_iff_div hlev']
    have hd : T.angInt.level - T'.angInt.level = T.level - T'.level := by
      change T.level + 3 - (T'.level + 3) = _; omega
    rw [hd]
    have hpos : 0 < 2 ^ (T.level - T'.level) := Nat.pos_of_ne_zero (by positivity)
    have h1 : T'.idx * 2 ^ (T.level - T'.level) ≤ T.idx := by
      rw [← hdiv, mul_comm]; exact Nat.mul_div_le _ _
    have h2 : T.idx < (T'.idx + 1) * 2 ^ (T.level - T'.level) := by
      rw [← hdiv, add_mul, one_mul, mul_comm]
      have hmod := Nat.div_add_mod T.idx (2 ^ (T.level - T'.level))
      have hlt := Nat.mod_lt T.idx hpos
      omega
    change (T'.idx : ℤ) * ↑(2 ^ (T.level - T'.level)) ≤ (T.idx : ℤ) ∧
      (T.idx : ℤ) < ((T'.idx : ℤ) + 1) * ↑(2 ^ (T.level - T'.level))
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma subTile_antisymm {T T' : CoarseTile} (h1 : subTile T T') (h2 : subTile T' T) : T = T' := by
  have hlev : T.level = T'.level := le_antisymm h2.1 h1.1
  have hdiv := (subTile_iff_div.mp h1).2
  rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at hdiv
  cases T; cases T'; simp only at hlev hdiv; subst hlev; subst hdiv; rfl

lemma strictSubTile_of_ne {T T' : CoarseTile} (h : subTile T T') (hne : T ≠ T') :
    strictSubTile T T' := by
  refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
  intro heq
  apply hne
  have hdiv := (subTile_iff_div.mp h).2
  rw [heq, Nat.sub_self, pow_zero, Nat.div_one] at hdiv
  cases T; cases T'; simp only at heq hdiv; subst heq; subst hdiv; rfl

lemma coarse_trichotomy (T T' : CoarseTile) :
    subTile T T' ∨ subTile T' T ∨ Disjoint T.angInt.toSet T'.angInt.toSet := by
  by_cases hlev : T'.level ≤ T.level
  · have hlev' : T'.angInt.level ≤ T.angInt.level := by
      change T'.level + 3 ≤ T.level + 3; omega
    rcases DyadicInt.dyadic_subset_or_disjoint hlev' with hsub | hdisj
    · exact Or.inl ⟨hlev, hsub⟩
    · exact Or.inr (Or.inr hdisj.symm)
  · have hlev' : T.level ≤ T'.level := by omega
    have hlev'' : T.angInt.level ≤ T'.angInt.level := by
      change T.level + 3 ≤ T'.level + 3; omega
    rcases DyadicInt.dyadic_subset_or_disjoint hlev'' with hsub | hdisj
    · exact Or.inr (Or.inl ⟨hlev', hsub⟩)
    · exact Or.inr (Or.inr hdisj)

lemma parentOf_valid {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) (h2 : 2 ≤ T.level) :
    (parentOf T).valid K₀ := by
  refine ⟨by change 1 ≤ T.level - 1; omega, by change T.level - 1 ≤ K₀; have := hV.2.1; omega, ?_⟩
  change T.idx / 2 < 2 ^ (T.level - 1 + 3)
  have hpow : 2 ^ (T.level + 3) = 2 ^ (T.level - 1 + 3) * 2 := by
    rw [show T.level + 3 = (T.level - 1 + 3) + 1 by omega, pow_succ]
  have hidx := hV.2.2; rw [hpow] at hidx
  exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr hidx

lemma strictSubTile_parentOf {T : CoarseTile} (h2 : 2 ≤ T.level) :
    strictSubTile T (parentOf T) := by
  have hsub : subTile T (parentOf T) := subTile_iff_div.mpr
    ⟨by change T.level - 1 ≤ T.level; omega,
     by change T.idx / 2 ^ (T.level - (T.level - 1)) = T.idx / 2
        rw [show T.level - (T.level - 1) = 1 by omega, pow_one]⟩
  exact ⟨by change T.level - 1 < T.level; omega, hsub.2⟩

lemma strictSubTile_iff_subTile_parentOf {T T' : CoarseTile} (h2 : 2 ≤ T.level) :
    strictSubTile T T' ↔ subTile (parentOf T) T' := by
  constructor
  · intro h
    have hlev : T'.level ≤ T.level - 1 := by have := h.1; omega
    have hdiv := (subTile_iff_div.mp h.subTile).2
    refine subTile_iff_div.mpr ⟨hlev, ?_⟩
    change (T.idx / 2) / 2 ^ (T.level - 1 - T'.level) = T'.idx
    rw [Nat.div_div_eq_div_mul, ← pow_succ',
      show T.level - 1 - T'.level + 1 = T.level - T'.level by omega]
    exact hdiv
  · intro h
    exact strictSubTile_trans_sub (strictSubTile_parentOf h2) h

lemma parentOf_angInt_len {T : CoarseTile} (h2 : 2 ≤ T.level) :
    (parentOf T).angInt.len = 2 * T.angInt.len := by
  rw [CoarseTile.angInt_len, CoarseTile.angInt_len]
  change (π / 4) / (2 : ℝ) ^ (T.level - 1) = 2 * ((π / 4) / (2 : ℝ) ^ T.level)
  have hlev : T.level - 1 + 1 = T.level := by omega
  have hpow : (2 : ℝ) ^ T.level = 2 * (2 : ℝ) ^ (T.level - 1) := by
    conv_lhs => rw [← hlev]
    rw [pow_succ]; ring
  have hne : (2 : ℝ) ^ (T.level - 1) ≠ 0 := by positivity
  rw [hpow]; field_simp [hne]

lemma leftNb_valid {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) : (leftNb T).valid K₀ :=
  ⟨hV.1, hV.2.1, Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩

lemma rightNb_valid {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) : (rightNb T).valid K₀ :=
  ⟨hV.1, hV.2.1, Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩

@[simp] lemma leftNb_angInt_len (T : CoarseTile) : (leftNb T).angInt.len = T.angInt.len := by
  rw [CoarseTile.angInt_len, CoarseTile.angInt_len]; rfl

@[simp] lemma rightNb_angInt_len (T : CoarseTile) : (rightNb T).angInt.len = T.angInt.len := by
  rw [CoarseTile.angInt_len, CoarseTile.angInt_len]; rfl

lemma rightNb_leftNb {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) : rightNb (leftNb T) = T := by
  cases T with | mk n j =>
  have hj : j < 2 ^ (n + 3) := hV.2.2
  have hM : 1 ≤ 2 ^ (n + 3) := Nat.one_le_pow _ _ (by norm_num)
  simp only [leftNb, rightNb, CoarseTile.mk.injEq, true_and]
  by_cases hj0 : j = 0
  · subst hj0; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ (n + 3) - 1 < 2 ^ (n + 3)),
      Nat.sub_add_cancel hM, Nat.mod_self]
  · rw [show j + 2 ^ (n + 3) - 1 = (j - 1) + 2 ^ (n + 3) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < 2 ^ (n + 3)),
      Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hj]

lemma leftNb_rightNb {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) : leftNb (rightNb T) = T := by
  cases T with | mk n j =>
  have hj : j < 2 ^ (n + 3) := hV.2.2
  have hM : 1 ≤ 2 ^ (n + 3) := Nat.one_le_pow _ _ (by norm_num)
  simp only [leftNb, rightNb, CoarseTile.mk.injEq, true_and]
  by_cases htop : j + 1 = 2 ^ (n + 3)
  · rw [htop, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : 2 ^ (n + 3) - 1 < 2 ^ (n + 3))]; omega
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ (n + 3)),
      show j + 1 + 2 ^ (n + 3) - 1 = j + 2 ^ (n + 3) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma angInt_toIcc_subset_two_pi {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) :
    T.angInt.toIcc ⊆ Icc 0 (2 * π) := by
  intro θ hθ
  have hlen : T.angInt.len = 2 * π / (2 : ℝ) ^ (T.level + 3) := rfl
  have hpos : 0 < T.angInt.len := T.angInt.len_pos
  have hM : ((2 ^ (T.level + 3) : ℕ) : ℝ) * T.angInt.len = 2 * π := by
    rw [hlen]; push_cast
    have hne : (2 : ℝ) ^ (T.level + 3) ≠ 0 := by positivity
    field_simp [hne]
  constructor
  · exact le_trans (mul_nonneg (Nat.cast_nonneg _) hpos.le) hθ.1
  · have hle : ((T.idx + 1 : ℕ) : ℝ) ≤ ((2 ^ (T.level + 3) : ℕ) : ℝ) := by
      exact_mod_cast hV.2.2
    have hr : T.angInt.right ≤ 2 * π := by
      change (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len ≤ 2 * π
      rw [← hM]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      simpa [Nat.cast_add, Int.cast_add, Int.cast_natCast] using hle
    exact hθ.2.trans hr

private lemma angTouch_same_level {K₀ : ℕ} {T T' : CoarseTile}
    (hV : T.valid K₀) (hV' : T'.valid K₀) (hlev : T.level = T'.level)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ T.angInt.toIcc) (hθ₂ : θ₂ ∈ T'.angInt.toIcc)
    (hexp : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I)) :
    T' = T ∨ T' = leftNb T ∨ T' = rightNb T := by
  have hsub : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = 1 := by
    have h1 : (((θ₁ - θ₂ : ℝ) : ℂ) * I) = (θ₁ : ℂ) * I - (θ₂ : ℂ) * I := by push_cast; ring
    rw [h1, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
  have hkR : θ₁ - θ₂ = (k : ℝ) * (2 * π) := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have h1_bd := angInt_toIcc_subset_two_pi hV hθ₁
  have h2_bd := angInt_toIcc_subset_two_pi hV' hθ₂
  have hk_bd : -1 ≤ k ∧ k ≤ 1 := by
    have hpi : 0 < 2 * π := Real.two_pi_pos
    have hlo : (-1 : ℝ) * (2 * π) ≤ (k : ℝ) * (2 * π) := by linarith [h1_bd.1, h2_bd.2]
    have hhi : (k : ℝ) * (2 * π) ≤ (1 : ℝ) * (2 * π) := by linarith [h1_bd.2, h2_bd.1]
    exact ⟨by exact_mod_cast le_of_mul_le_mul_right hlo hpi,
      by exact_mod_cast le_of_mul_le_mul_right hhi hpi⟩
  set M := 2 ^ (T.level + 3)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hTidx : T.idx < M := hV.2.2
  have hT'idx : T'.idx < M := by simpa [M, hlev] using hV'.2.2
  have hlen_eq : T.angInt.len = T'.angInt.len := by
    rw [CoarseTile.angInt_len, CoarseTile.angInt_len, hlev]
  have hpos : 0 < T.angInt.len := T.angInt.len_pos
  have hMlen : (M : ℝ) * T.angInt.len = 2 * π := by
    rw [CoarseTile.angInt_len]; simp only [M]; push_cast; rw [pow_add]
    have hne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
    field_simp [hne]; ring
  have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hθeq : θ₁ = θ₂ := by simp at hkR; linarith
    subst hθeq
    have hle1 : T.angInt.left ≤ T'.angInt.right := hθ₁.1.trans hθ₂.2
    have hle2 : T'.angInt.left ≤ T.angInt.right := hθ₂.1.trans hθ₁.2
    change (T.idx : ℝ) * T.angInt.len ≤ (((T'.idx : ℤ) + 1 : ℤ) : ℝ) * T'.angInt.len at hle1
    change (T'.idx : ℝ) * T'.angInt.len ≤ (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len at hle2
    rw [← hlen_eq] at hle1 hle2
    have hi1 : T.idx ≤ T'.idx + 1 := by
      have := le_of_mul_le_mul_right hle1 hpos; push_cast at this; exact_mod_cast this
    have hi2 : T'.idx ≤ T.idx + 1 := by
      have := le_of_mul_le_mul_right hle2 hpos; push_cast at this; exact_mod_cast this
    cases T with | mk n j =>
    cases T' with | mk n' j' =>
    simp only at hlev hi1 hi2 hTidx hT'idx M hM1 ⊢
    subst hlev
    by_cases heq : j = j'
    · left; subst heq; rfl
    · by_cases hlt : j' + 1 = j
      · right; left
        have hMpos : 1 ≤ 2 ^ (n + 3) := Nat.one_le_pow _ _ (by norm_num)
        simp only [leftNb, CoarseTile.mk.injEq, true_and]
        rw [show j + 2 ^ (n + 3) - 1 = j' + 2 ^ (n + 3) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hT'idx]
      · right; right
        simp only [rightNb, CoarseTile.mk.injEq, true_and]
        rw [show j + 1 = j' by omega, Nat.mod_eq_of_lt hT'idx]
  · have h1 : θ₁ = 2 * π ∧ θ₂ = 0 := by
      simp only [Int.cast_one, one_mul] at hkR; constructor <;> linarith [h1_bd.2, h2_bd.1]
    have hTtop : T.idx = M - 1 := by
      have hle : (M : ℝ) * T.angInt.len ≤ (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len := by
        rw [hMlen, ← h1.1]; exact hθ₁.2
      have := le_of_mul_le_mul_right hle hpos; push_cast at this
      have : M ≤ T.idx + 1 := by exact_mod_cast this
      omega
    have hT'bot : T'.idx = 0 := by
      have hle : (T'.idx : ℝ) * T.angInt.len ≤ 0 * T.angInt.len := by
        rw [zero_mul, ← h1.2, hlen_eq]; exact hθ₂.1
      have := le_of_mul_le_mul_right hle hpos
      have : T'.idx ≤ 0 := by exact_mod_cast this
      omega
    right; right
    cases T with | mk n j =>
    cases T' with | mk n' j' =>
    simp only [rightNb, CoarseTile.mk.injEq] at hlev hTtop hT'bot M hM1 ⊢
    subst hlev; refine ⟨rfl, ?_⟩
    rw [hTtop, hT'bot, Nat.sub_add_cancel hM1, Nat.mod_self]
  · have h1 : θ₁ = 0 ∧ θ₂ = 2 * π := by
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hkR
      constructor <;> linarith [h1_bd.1, h2_bd.2]
    have hTbot : T.idx = 0 := by
      have hle : (T.idx : ℝ) * T.angInt.len ≤ 0 * T.angInt.len := by
        rw [zero_mul, ← h1.1]; exact hθ₁.1
      have := le_of_mul_le_mul_right hle hpos
      have : T.idx ≤ 0 := by exact_mod_cast this
      omega
    have hT'top : T'.idx = M - 1 := by
      have hle : (M : ℝ) * T.angInt.len ≤ (((T'.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len := by
        rw [hMlen, ← h1.2, hlen_eq]; exact hθ₂.2
      have := le_of_mul_le_mul_right hle hpos; push_cast at this
      have : M ≤ T'.idx + 1 := by exact_mod_cast this
      omega
    right; left
    cases T with | mk n j =>
    cases T' with | mk n' j' =>
    simp only [leftNb, CoarseTile.mk.injEq] at hlev hTbot hT'top M hM1 ⊢
    subst hlev; refine ⟨rfl, ?_⟩
    have hltM : 2 ^ (n + 3) - 1 < 2 ^ (n + 3) :=
      Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos
    rw [hTbot, hT'top, zero_add, Nat.mod_eq_of_lt hltM]

/-- Complete characterization of touching valid coarse tiles (including `0 ≡ 2π` wraparound). -/
lemma coarse_touching_cases {K₀ : ℕ} {T T' : CoarseTile}
    (hV : T.valid K₀) (hV' : T'.valid K₀) (ht : (T.toSet ∩ T'.toSet).Nonempty) :
    (T.level = T'.level ∧ (T' = T ∨ T' = leftNb T ∨ T' = rightNb T)) ∨
    (T.level = T'.level + 1 ∧
      (T' = parentOf T ∨ T' = leftNb (parentOf T) ∨ T' = rightNb (parentOf T))) ∨
    (T'.level = T.level + 1 ∧
      (parentOf T' = T ∨ parentOf T' = leftNb T ∨ parentOf T' = rightNb T)) := by
  rcases ht with ⟨z, ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩, ⟨r₂, hr₂, θ₂, hθ₂, hzeq⟩⟩
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) ((CoarseTile.half_le_rBot hV.1).trans hr₁.1)
  have hr₂_pos : 0 < r₂ :=
    lt_of_lt_of_le (by norm_num) ((CoarseTile.half_le_rBot hV'.1).trans hr₂.1)
  have hreq : r₁ = r₂ := by
    have := congrArg norm hzeq
    rw [norm_polar hr₁_pos.le, norm_polar hr₂_pos.le] at this
    exact this
  subst hreq
  have hexp : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) := by
    change (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) = (r₁ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) at hzeq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁_pos.ne') hzeq
  have hdiff : T.level ≤ T'.level + 1 ∧ T'.level ≤ T.level + 1 := by
    constructor <;> by_contra hgt <;> push Not at hgt
    · have h1 : T'.rTop < T.rBot := by
        change 1 - 1 / (2 : ℝ) ^ (T'.level + 1) < 1 - 1 / (2 : ℝ) ^ T.level
        have hpow : (2 : ℝ) ^ (T'.level + 1) < (2 : ℝ) ^ T.level :=
          pow_lt_pow_right₀ (by norm_num) hgt
        have := div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
        linarith
      linarith [hr₁.1, hr₂.2]
    · have h1 : T.rTop < T'.rBot := by
        change 1 - 1 / (2 : ℝ) ^ (T.level + 1) < 1 - 1 / (2 : ℝ) ^ T'.level
        have hpow : (2 : ℝ) ^ (T.level + 1) < (2 : ℝ) ^ T'.level :=
          pow_lt_pow_right₀ (by norm_num) hgt
        have := div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
        linarith
      linarith [hr₂.1, hr₁.2]
  have hsub_toIcc : ∀ {A B : CoarseTile}, subTile A B → A.angInt.toIcc ⊆ B.angInt.toIcc := by
    intro A B hAB θ hθ
    have h1 : B.angInt.left ≤ A.angInt.left := (hAB.2 (left_mem_Ico.mpr A.angInt.left_lt_right)).1
    have h2 : A.angInt.right ≤ B.angInt.right := by
      by_contra hgt; push Not at hgt
      set m := max A.angInt.left B.angInt.right
      have hm_lt : m < A.angInt.right := max_lt A.angInt.left_lt_right hgt
      have hm_in : m ∈ A.angInt.toSet := ⟨le_max_left _ _, hm_lt⟩
      exact (not_le_of_gt (hAB.2 hm_in).2) (le_max_right _ _)
    exact ⟨h1.trans hθ.1, hθ.2.trans h2⟩
  by_cases heq : T.level = T'.level
  · exact Or.inl ⟨heq, angTouch_same_level hV hV' heq hθ₁ hθ₂ hexp⟩
  · by_cases hgt : T.level = T'.level + 1
    · have h2 : 2 ≤ T.level := by have := hV'.1; omega
      have hP : (parentOf T).valid K₀ := parentOf_valid hV h2
      have hPlev : (parentOf T).level = T'.level := by change T.level - 1 = T'.level; omega
      have hθ₁P : θ₁ ∈ (parentOf T).angInt.toIcc :=
        hsub_toIcc (strictSubTile_parentOf h2).subTile hθ₁
      exact Or.inr (Or.inl ⟨hgt, angTouch_same_level hP hV' hPlev hθ₁P hθ₂ hexp⟩)
    · have hlt : T'.level = T.level + 1 := by omega
      have h2 : 2 ≤ T'.level := by have := hV.1; omega
      have hP' : (parentOf T').valid K₀ := parentOf_valid hV' h2
      have hP'lev : T.level = (parentOf T').level := by change T.level = T'.level - 1; omega
      have hθ₂P : θ₂ ∈ (parentOf T').angInt.toIcc :=
        hsub_toIcc (strictSubTile_parentOf h2).subTile hθ₂
      exact Or.inr (Or.inr ⟨hlt, angTouch_same_level hV hP' hP'lev hθ₁ hθ₂P hexp⟩)

/-- Sum of lengths of pairwise-disjoint dyadic intervals contained in `I` is at most `I.len`. -/
lemma sum_len_le_of_pairwiseDisjoint {ι : Type*} (F : Finset ι) (g : ι → DyadicInt)
    (I : DyadicInt)
    (hsub : ∀ a ∈ F, (g a).toSet ⊆ I.toSet)
    (hdisj : (F : Set ι).PairwiseDisjoint (fun a ↦ (g a).toSet)) :
    ∑ a ∈ F, (g a).len ≤ I.len := by
  have hvol : ENNReal.ofReal (∑ a ∈ F, (g a).len) ≤ ENNReal.ofReal I.len := by
    calc ENNReal.ofReal (∑ a ∈ F, (g a).len)
        = ∑ a ∈ F, ENNReal.ofReal (g a).len :=
            ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (g a).len_pos.le
      _ = ∑ a ∈ F, volume (g a).toSet :=
            Finset.sum_congr rfl fun a _ ↦ (DyadicInt.volume_toSet (g a)).symm
      _ = volume (⋃ a ∈ F, (g a).toSet) :=
            (measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_Ico)).symm
      _ ≤ volume I.toSet := measure_mono (Set.iUnion₂_subset hsub)
      _ = ENNReal.ofReal I.len := DyadicInt.volume_toSet I
  exact (ENNReal.ofReal_le_ofReal_iff I.len_pos.le).mp hvol

/-- Carleson packing predicate for a family `P` of valid coarse tiles. -/
def IsCoarsePacked (K₀ : ℕ) (P : CoarseTile → Prop) (C : ℝ) : Prop :=
  ∀ L : DyadicInt, ∀ F : Finset CoarseTile,
    (∀ T ∈ F, T.valid K₀ ∧ P T ∧ T.angInt.toSet ⊆ L.toSet) →
    ∑ T ∈ F, T.angInt.len ≤ C * L.len

lemma isCoarsePacked_mono {K₀ : ℕ} {P Q : CoarseTile → Prop} {C₁ C₂ : ℝ}
    (hPQ : ∀ T, T.valid K₀ → P T → Q T) (hC : C₁ ≤ C₂)
    (hQ : IsCoarsePacked K₀ Q C₁) : IsCoarsePacked K₀ P C₂ := by
  intro L F hF
  exact (hQ L F fun T hT ↦ ⟨(hF T hT).1, hPQ T (hF T hT).1 (hF T hT).2.1, (hF T hT).2.2⟩).trans
    (mul_le_mul_of_nonneg_right hC L.len_pos.le)

private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

lemma isCoarsePacked_or {K₀ : ℕ} {P Q : CoarseTile → Prop} {C₁ C₂ : ℝ}
    (hP : IsCoarsePacked K₀ P C₁) (hQ : IsCoarsePacked K₀ Q C₂) :
    IsCoarsePacked K₀ (fun T ↦ P T ∨ Q T) (C₁ + C₂) := by
  classical
  intro L F hF
  set FP := F.filter P
  set FQ := F.filter Q
  have hle : ∑ T ∈ F, T.angInt.len ≤ ∑ T ∈ FP, T.angInt.len + ∑ T ∈ FQ, T.angInt.len := by
    calc ∑ T ∈ F, T.angInt.len
        ≤ ∑ T ∈ FP ∪ FQ, T.angInt.len := Finset.sum_le_sum_of_subset_of_nonneg
            (fun T hT ↦ by
              rcases (hF T hT).2.1 with hp | hq
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hp⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hq⟩))
            (fun T _ _ ↦ T.angInt.len_pos.le)
      _ ≤ ∑ T ∈ FP, T.angInt.len + ∑ T ∈ FQ, T.angInt.len :=
            sum_union_le_add (fun T ↦ T.angInt.len_pos.le)
  have h1 := hP L FP fun T hT ↦
    ⟨(hF T (Finset.mem_filter.mp hT).1).1, (Finset.mem_filter.mp hT).2,
      (hF T (Finset.mem_filter.mp hT).1).2.2⟩
  have h2 := hQ L FQ fun T hT ↦
    ⟨(hF T (Finset.mem_filter.mp hT).1).1, (Finset.mem_filter.mp hT).2,
      (hF T (Finset.mem_filter.mp hT).1).2.2⟩
  linarith

lemma dyadic_level_le_of_subset {I J : DyadicInt} (hsub : I.toSet ⊆ J.toSet) :
    J.level ≤ I.level := by
  by_contra hgt; push Not at hgt
  have hvol : volume I.toSet ≤ volume J.toSet := measure_mono hsub
  rw [DyadicInt.volume_toSet, DyadicInt.volume_toSet] at hvol
  have hle : I.len ≤ J.len := (ENNReal.ofReal_le_ofReal_iff J.len_pos.le).mp hvol
  have hlt : J.len < I.len := by
    change 2 * π / (2 : ℝ) ^ J.level < 2 * π / (2 : ℝ) ^ I.level
    exact div_lt_div_of_pos_left Real.two_pi_pos (by positivity)
      (pow_lt_pow_right₀ (by norm_num) hgt)
  linarith

private lemma leftNb_subset_three {K₀ : ℕ} {T : CoarseTile} {L : DyadicInt}
    (hV : T.valid K₀) (hsub : T.angInt.toSet ⊆ L.toSet) :
    (leftNb T).angInt.toSet ⊆ L.toSet ∨
    (leftNb T).angInt.toSet ⊆ (DyadicInt.mk L.level (L.idx - 1)).toSet ∨
    (leftNb T).angInt.toSet ⊆ (DyadicInt.mk L.level ((2 : ℤ) ^ L.level - 1)).toSet := by
  have hlev : L.level ≤ T.angInt.level := dyadic_level_le_of_subset hsub
  have hlevL : L.level ≤ (leftNb T).angInt.level := hlev
  have hbd := (dyadic_subset_iff_div hlev).mp hsub
  set d := T.angInt.level - L.level
  change L.idx * (2 : ℤ) ^ d ≤ (T.idx : ℤ) ∧ (T.idx : ℤ) < (L.idx + 1) * (2 : ℤ) ^ d at hbd
  have hd_eq : (leftNb T).angInt.level - L.level = d := rfl
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  by_cases hj0 : T.idx = 0
  · right; right
    rw [dyadic_subset_iff_div (J := ⟨L.level, (2 : ℤ) ^ L.level - 1⟩) hlevL, hd_eq]
    have hidx : (leftNb T).idx = 2 ^ (T.level + 3) - 1 := by
      simp only [leftNb, hj0, zero_add]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos)
    have hpow : (2 : ℤ) ^ (T.level + 3) = (2 : ℤ) ^ L.level * (2 : ℤ) ^ d := by
      rw [← pow_add, show L.level + d = T.level + 3 by
        change L.level + (T.level + 3 - L.level) = _
        change L.level ≤ T.level + 3 at hlev; omega]
    have hcast : ((leftNb T).idx : ℤ) = (2 : ℤ) ^ (T.level + 3) - 1 := by
      rw [hidx, Int.ofNat_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; rfl
    change _ ≤ ((leftNb T).idx : ℤ) ∧ ((leftNb T).idx : ℤ) < _
    rw [hcast, hpow]
    constructor <;> nlinarith
  · have hM1 : 1 ≤ 2 ^ (T.level + 3) := Nat.one_le_pow _ _ (by norm_num)
    have hidx : (leftNb T).idx = T.idx - 1 := by
      simp only [leftNb]
      rw [show T.idx + 2 ^ (T.level + 3) - 1 = (T.idx - 1) + 2 ^ (T.level + 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hV.2.2; omega)]
    have hcast : ((leftNb T).idx : ℤ) = (T.idx : ℤ) - 1 := by
      rw [hidx, Int.ofNat_sub (by omega)]; rfl
    by_cases hleft : L.idx * (2 : ℤ) ^ d ≤ (T.idx : ℤ) - 1
    · left; rw [dyadic_subset_iff_div hlevL, hd_eq]
      change _ ≤ ((leftNb T).idx : ℤ) ∧ ((leftNb T).idx : ℤ) < _
      rw [hcast]; exact ⟨hleft, by linarith [hbd.2]⟩
    · right; left; rw [dyadic_subset_iff_div (J := ⟨L.level, L.idx - 1⟩) hlevL, hd_eq]
      change _ ≤ ((leftNb T).idx : ℤ) ∧ ((leftNb T).idx : ℤ) < _
      rw [hcast]
      constructor <;> nlinarith [hbd.1]

private lemma rightNb_subset_three {K₀ : ℕ} {T : CoarseTile} {L : DyadicInt}
    (hV : T.valid K₀) (hsub : T.angInt.toSet ⊆ L.toSet) :
    (rightNb T).angInt.toSet ⊆ L.toSet ∨
    (rightNb T).angInt.toSet ⊆ (DyadicInt.mk L.level (L.idx + 1)).toSet ∨
    (rightNb T).angInt.toSet ⊆ (DyadicInt.mk L.level 0).toSet := by
  have hlev : L.level ≤ T.angInt.level := dyadic_level_le_of_subset hsub
  have hlevR : L.level ≤ (rightNb T).angInt.level := hlev
  have hbd := (dyadic_subset_iff_div hlev).mp hsub
  set d := T.angInt.level - L.level
  change L.idx * (2 : ℤ) ^ d ≤ (T.idx : ℤ) ∧ (T.idx : ℤ) < (L.idx + 1) * (2 : ℤ) ^ d at hbd
  have hd_eq : (rightNb T).angInt.level - L.level = d := rfl
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  by_cases htop : T.idx + 1 = 2 ^ (T.level + 3)
  · right; right
    rw [dyadic_subset_iff_div (J := ⟨L.level, 0⟩) hlevR, hd_eq]
    have hidx : (rightNb T).idx = 0 := by simp only [rightNb, htop, Nat.mod_self]
    change _ ≤ ((rightNb T).idx : ℤ) ∧ ((rightNb T).idx : ℤ) < _
    rw [hidx]; simp [hpos]
  · have hidx : (rightNb T).idx = T.idx + 1 := by
      simp only [rightNb]
      exact Nat.mod_eq_of_lt (by have := hV.2.2; omega)
    have hcast : ((rightNb T).idx : ℤ) = (T.idx : ℤ) + 1 := by rw [hidx]; push_cast; rfl
    by_cases hright : (T.idx : ℤ) + 1 < (L.idx + 1) * (2 : ℤ) ^ d
    · left; rw [dyadic_subset_iff_div hlevR, hd_eq]
      change _ ≤ ((rightNb T).idx : ℤ) ∧ ((rightNb T).idx : ℤ) < _
      rw [hcast]; exact ⟨by linarith [hbd.1], hright⟩
    · right; left; rw [dyadic_subset_iff_div (J := ⟨L.level, L.idx + 1⟩) hlevR, hd_eq]
      change _ ≤ ((rightNb T).idx : ℤ) ∧ ((rightNb T).idx : ℤ) < _
      rw [hcast]
      constructor <;> nlinarith [hbd.2]

/-- Wraparound-safe Carleson packing for left neighbors (`C → 3 * C`). -/
lemma isCoarsePacked_leftNb {K₀ : ℕ} {P : CoarseTile → Prop} {C : ℝ}
    (hP : IsCoarsePacked K₀ P C) :
    IsCoarsePacked K₀ (fun T ↦ P (leftNb T)) (3 * C) := by
  classical
  intro L F hF
  let L₁ : DyadicInt := L
  let L₂ : DyadicInt := ⟨L.level, L.idx - 1⟩
  let L₃ : DyadicInt := ⟨L.level, (2 : ℤ) ^ L.level - 1⟩
  have hbound : ∀ L' : DyadicInt, L'.len = L.len →
      ∑ T ∈ F.filter (fun T ↦ (leftNb T).angInt.toSet ⊆ L'.toSet), T.angInt.len ≤ C * L.len := by
    intro L' hL'
    set G := F.filter (fun T ↦ (leftNb T).angInt.toSet ⊆ L'.toSet)
    have hinj : Set.InjOn leftNb (G : Set CoarseTile) := fun T₁ h₁ T₂ h₂ heq ↦ by
      have hV1 := (hF T₁ (Finset.mem_filter.mp h₁).1).1
      have hV2 := (hF T₂ (Finset.mem_filter.mp h₂).1).1
      have := congrArg rightNb heq
      rwa [rightNb_leftNb hV1, rightNb_leftNb hV2] at this
    have hsum : ∑ T ∈ G, T.angInt.len = ∑ S ∈ G.image leftNb, S.angInt.len := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun T _ ↦ (leftNb_angInt_len T).symm
    rw [hsum, ← hL']
    refine hP L' (G.image leftNb) fun S hS ↦ ?_
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hTF := (Finset.mem_filter.mp hT).1
    exact ⟨leftNb_valid (hF T hTF).1, (hF T hTF).2.1, (Finset.mem_filter.mp hT).2⟩
  set G₁ := F.filter (fun T ↦ (leftNb T).angInt.toSet ⊆ L₁.toSet)
  set G₂ := F.filter (fun T ↦ (leftNb T).angInt.toSet ⊆ L₂.toSet)
  set G₃ := F.filter (fun T ↦ (leftNb T).angInt.toSet ⊆ L₃.toSet)
  have hcov : F ⊆ G₁ ∪ G₂ ∪ G₃ := fun T hT ↦ by
    rcases leftNb_subset_three (hF T hT).1 (hF T hT).2.2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h3⟩)
  have h1 := hbound L₁ rfl
  have h2 := hbound L₂ rfl
  have h3 := hbound L₃ rfl
  have hsum_le : ∑ T ∈ F, T.angInt.len ≤
      ∑ T ∈ G₁, T.angInt.len + ∑ T ∈ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len := by
    calc ∑ T ∈ F, T.angInt.len
        ≤ ∑ T ∈ G₁ ∪ G₂ ∪ G₃, T.angInt.len :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun T _ _ ↦ T.angInt.len_pos.le
      _ ≤ ∑ T ∈ G₁ ∪ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len :=
            sum_union_le_add fun T ↦ T.angInt.len_pos.le
      _ ≤ ∑ T ∈ G₁, T.angInt.len + ∑ T ∈ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len :=
            add_le_add (sum_union_le_add fun T ↦ T.angInt.len_pos.le) le_rfl
  linarith

/-- Wraparound-safe Carleson packing for right neighbors (`C → 3 * C`). -/
lemma isCoarsePacked_rightNb {K₀ : ℕ} {P : CoarseTile → Prop} {C : ℝ}
    (hP : IsCoarsePacked K₀ P C) :
    IsCoarsePacked K₀ (fun T ↦ P (rightNb T)) (3 * C) := by
  classical
  intro L F hF
  let L₁ : DyadicInt := L
  let L₂ : DyadicInt := ⟨L.level, L.idx + 1⟩
  let L₃ : DyadicInt := ⟨L.level, 0⟩
  have hbound : ∀ L' : DyadicInt, L'.len = L.len →
      ∑ T ∈ F.filter (fun T ↦ (rightNb T).angInt.toSet ⊆ L'.toSet), T.angInt.len ≤ C * L.len := by
    intro L' hL'
    set G := F.filter (fun T ↦ (rightNb T).angInt.toSet ⊆ L'.toSet)
    have hinj : Set.InjOn rightNb (G : Set CoarseTile) := fun T₁ h₁ T₂ h₂ heq ↦ by
      have hV1 := (hF T₁ (Finset.mem_filter.mp h₁).1).1
      have hV2 := (hF T₂ (Finset.mem_filter.mp h₂).1).1
      have := congrArg leftNb heq
      rwa [leftNb_rightNb hV1, leftNb_rightNb hV2] at this
    have hsum : ∑ T ∈ G, T.angInt.len = ∑ S ∈ G.image rightNb, S.angInt.len := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun T _ ↦ (rightNb_angInt_len T).symm
    rw [hsum, ← hL']
    refine hP L' (G.image rightNb) fun S hS ↦ ?_
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hTF := (Finset.mem_filter.mp hT).1
    exact ⟨rightNb_valid (hF T hTF).1, (hF T hTF).2.1, (Finset.mem_filter.mp hT).2⟩
  set G₁ := F.filter (fun T ↦ (rightNb T).angInt.toSet ⊆ L₁.toSet)
  set G₂ := F.filter (fun T ↦ (rightNb T).angInt.toSet ⊆ L₂.toSet)
  set G₃ := F.filter (fun T ↦ (rightNb T).angInt.toSet ⊆ L₃.toSet)
  have hcov : F ⊆ G₁ ∪ G₂ ∪ G₃ := fun T hT ↦ by
    rcases rightNb_subset_three (hF T hT).1 (hF T hT).2.2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h3⟩)
  have h1 := hbound L₁ rfl
  have h2 := hbound L₂ rfl
  have h3 := hbound L₃ rfl
  have hsum_le : ∑ T ∈ F, T.angInt.len ≤
      ∑ T ∈ G₁, T.angInt.len + ∑ T ∈ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len := by
    calc ∑ T ∈ F, T.angInt.len
        ≤ ∑ T ∈ G₁ ∪ G₂ ∪ G₃, T.angInt.len :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun T _ _ ↦ T.angInt.len_pos.le
      _ ≤ ∑ T ∈ G₁ ∪ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len :=
            sum_union_le_add fun T ↦ T.angInt.len_pos.le
      _ ≤ ∑ T ∈ G₁, T.angInt.len + ∑ T ∈ G₂, T.angInt.len + ∑ T ∈ G₃, T.angInt.len :=
            add_le_add (sum_union_le_add fun T ↦ T.angInt.len_pos.le) le_rfl
  linarith

/-- Carleson packing for parents of a packed family (`C → 2 * C`). -/
lemma isCoarsePacked_parents {K₀ : ℕ} {P : CoarseTile → Prop} {C : ℝ}
    (hP : IsCoarsePacked K₀ P C) :
    IsCoarsePacked K₀
      (fun T ↦ ∃ T', T'.valid K₀ ∧ P T' ∧ 2 ≤ T'.level ∧ parentOf T' = T) (2 * C) := by
  classical
  intro L F hF
  let ch : CoarseTile → CoarseTile := fun T ↦
    if h : T ∈ F then Classical.choose (hF T h).2.1 else T
  have hch : ∀ T ∈ F, (ch T).valid K₀ ∧ P (ch T) ∧ 2 ≤ (ch T).level ∧ parentOf (ch T) = T :=
    fun T hT ↦ by simpa only [ch, hT, ↓reduceDIte] using Classical.choose_spec (hF T hT).2.1
  have hinj : Set.InjOn ch (F : Set CoarseTile) := fun T₁ h₁ T₂ h₂ heq ↦ by
    rw [← (hch T₁ h₁).2.2.2, ← (hch T₂ h₂).2.2.2, heq]
  have hsum : ∑ T ∈ F, T.angInt.len = 2 * ∑ S ∈ F.image ch, S.angInt.len := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have heq := (hch T hT).2.2.2
    have hlen := parentOf_angInt_len (hch T hT).2.2.1
    rw [heq] at hlen; exact hlen
  rw [hsum]
  have hbound : ∑ S ∈ F.image ch, S.angInt.len ≤ C * L.len := by
    refine hP L (F.image ch) fun S hS ↦ ?_
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hc := hch T hT
    have hsub : (ch T).angInt.toSet ⊆ T.angInt.toSet := by
      have h1 := (strictSubTile_parentOf hc.2.2.1).2
      rwa [hc.2.2.2] at h1
    exact ⟨hc.1, hc.2.1, hsub.trans (hF T hT).2.2⟩
  linarith

/-- Carleson packing for children of a packed family (`C → 1 + C`). -/
lemma isCoarsePacked_children {K₀ : ℕ} {P : CoarseTile → Prop} {C : ℝ}
    (hP : IsCoarsePacked K₀ P C) :
    IsCoarsePacked K₀ (fun T ↦ 2 ≤ T.level ∧ P (parentOf T)) (1 + C) := by
  classical
  intro L F hF
  set F_in := F.filter (fun T ↦ (parentOf T).angInt.toSet ⊆ L.toSet)
  set F_out := F.filter (fun T ↦ ¬ (parentOf T).angInt.toSet ⊆ L.toSet)
  have hpart : ∑ T ∈ F, T.angInt.len =
      ∑ T ∈ F_in, T.angInt.len + ∑ T ∈ F_out, T.angInt.len := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun T ↦ (parentOf T).angInt.toSet ⊆ L.toSet)]
  rw [hpart]
  have hin : ∑ T ∈ F_in, T.angInt.len ≤ C * L.len := by
    set Parents := F_in.image parentOf
    have hfib : ∑ T ∈ F_in, T.angInt.len =
        ∑ P₀ ∈ Parents, ∑ T ∈ F_in.filter (fun T ↦ parentOf T = P₀), T.angInt.len :=
      (Finset.sum_fiberwise_of_maps_to (fun T hT ↦ Finset.mem_image_of_mem parentOf hT) _).symm
    rw [hfib]
    have hterm : ∀ P₀ ∈ Parents,
        ∑ T ∈ F_in.filter (fun T ↦ parentOf T = P₀), T.angInt.len ≤ P₀.angInt.len := by
      intro P₀ _
      set G := F_in.filter (fun T ↦ parentOf T = P₀)
      refine sum_len_le_of_pairwiseDisjoint G CoarseTile.angInt P₀.angInt ?_ ?_
      · intro T hT
        have hTF := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
        rw [← (Finset.mem_filter.mp hT).2]
        exact (strictSubTile_parentOf (hF T hTF).2.1.1).2
      · intro T₁ h₁ T₂ h₂ hne
        have hp1 := (Finset.mem_filter.mp h₁).2
        have hp2 := (Finset.mem_filter.mp h₂).2
        have h1_2 := (hF T₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2.1.1
        have h2_2 := (hF T₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2.1.1
        have hlev : T₁.level = T₂.level := by
          have := congrArg CoarseTile.level (hp1.trans hp2.symm)
          change T₁.level - 1 = T₂.level - 1 at this; omega
        rcases coarse_trichotomy T₁ T₂ with hsub | hsub | hdisj
        · exfalso; exact hne (subTile_antisymm hsub (subTile_iff_div.mpr
            ⟨hlev.le, by rw [hlev, Nat.sub_self, pow_zero, Nat.div_one]
                         have := (subTile_iff_div.mp hsub).2
                         rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at this
                         exact this.symm⟩))
        · exfalso; exact hne (subTile_antisymm (subTile_iff_div.mpr
            ⟨hlev.symm.le, by rw [hlev, Nat.sub_self, pow_zero, Nat.div_one]
                              have := (subTile_iff_div.mp hsub).2
                              rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at this
                              exact this.symm⟩) hsub)
        · exact hdisj
    have hP_bd : ∑ P₀ ∈ Parents, P₀.angInt.len ≤ C * L.len := by
      refine hP L Parents fun P₀ hP₀ ↦ ?_
      rcases Finset.mem_image.mp hP₀ with ⟨T, hT, rfl⟩
      have hTF := (Finset.mem_filter.mp hT).1
      exact ⟨parentOf_valid (hF T hTF).1 (hF T hTF).2.1.1,
        (hF T hTF).2.1.2, (Finset.mem_filter.mp hT).2⟩
    exact (Finset.sum_le_sum hterm).trans hP_bd
  have hout : ∑ T ∈ F_out, T.angInt.len ≤ L.len := by
    refine sum_len_le_of_pairwiseDisjoint F_out CoarseTile.angInt L
      (fun T hT ↦ (hF T (Finset.mem_filter.mp hT).1).2.2) ?_
    intro T₁ h₁ T₂ h₂ hne
    have hlev_eq : ∀ T ∈ F_out, T.angInt.level = L.level := fun T hT ↦ by
      have hTF := (Finset.mem_filter.mp hT).1
      have hnot := (Finset.mem_filter.mp hT).2
      have h2 := (hF T hTF).2.1.1
      have hge : L.level ≤ T.angInt.level := dyadic_level_le_of_subset (hF T hTF).2.2
      by_contra hneL
      have hleP : L.level ≤ (parentOf T).angInt.level := by
        change L.level ≤ T.level - 1 + 3
        change ¬ T.level + 3 = L.level at hneL
        change L.level ≤ T.level + 3 at hge; omega
      rcases DyadicInt.dyadic_subset_or_disjoint hleP with hsub | hdisj
      · exact hnot hsub
      · obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
        exact Set.disjoint_left.mp hdisj ((hF T hTF).2.2 hx)
          ((strictSubTile_parentOf h2).2 hx)
    have h1L := hlev_eq T₁ h₁
    have h2L := hlev_eq T₂ h₂
    have hlev : T₁.level = T₂.level := by
      change T₁.level + 3 = L.level at h1L
      change T₂.level + 3 = L.level at h2L; omega
    rcases coarse_trichotomy T₁ T₂ with hsub | hsub | hdisj
    · exfalso; exact hne (subTile_antisymm hsub (subTile_iff_div.mpr
        ⟨hlev.le, by rw [hlev, Nat.sub_self, pow_zero, Nat.div_one]
                     have := (subTile_iff_div.mp hsub).2
                     rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at this
                     exact this.symm⟩))
    · exfalso; exact hne (subTile_antisymm (subTile_iff_div.mpr
        ⟨hlev.symm.le, by rw [hlev, Nat.sub_self, pow_zero, Nat.div_one]
                          have := (subTile_iff_div.mp hsub).2
                          rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at this
                          exact this.symm⟩) hsub)
    · exact hdisj
  linarith

private lemma sum_inv_two_pow_le_two (S : Finset ℕ) :
    ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ 2 := by
  by_cases hne : S.Nonempty
  · set N := S.sup id + 1
    have hsub : S ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    calc ∑ k ∈ S, (1 / 2 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 2 - 2 * (1 / 2 : ℝ) ^ N := hgeom N
      _ ≤ 2 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num

private lemma sum_wall_of_dyadic_le {I : DyadicInt} (F : Finset CoarseTile)
    (hF : ∀ T ∈ F, T.angInt.toSet ⊆ I.toSet ∧
      (T.angInt.left = I.left ∨ T.angInt.right = I.right)) :
    ∑ T ∈ F, T.angInt.len ≤ 4 * I.len := by
  classical
  set FL := F.filter (fun T ↦ T.angInt.left = I.left)
  set FR := F.filter (fun T ↦ T.angInt.right = I.right)
  have hbound : ∀ G : Finset CoarseTile, G ⊆ F →
      Set.InjOn (fun T : CoarseTile ↦ T.angInt.level - I.level) (G : Set CoarseTile) →
      ∑ T ∈ G, T.angInt.len ≤ 2 * I.len := by
    intro G hGF hinj
    have hterm : ∀ T ∈ G, T.angInt.len = I.len * (1 / 2 : ℝ) ^ (T.angInt.level - I.level) := by
      intro T hT
      have hlev : I.level ≤ T.angInt.level := dyadic_level_le_of_subset (hF T (hGF hT)).1
      change 2 * π / (2 : ℝ) ^ T.angInt.level =
        (2 * π / (2 : ℝ) ^ I.level) * (1 / 2 : ℝ) ^ (T.angInt.level - I.level)
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hlev]
    calc ∑ T ∈ G, T.angInt.len
        = ∑ T ∈ G, I.len * (1 / 2 : ℝ) ^ (T.angInt.level - I.level) := Finset.sum_congr rfl hterm
      _ = I.len * ∑ T ∈ G, (1 / 2 : ℝ) ^ (T.angInt.level - I.level) := (Finset.mul_sum _ _ _).symm
      _ = I.len * ∑ k ∈ G.image (fun T ↦ T.angInt.level - I.level), (1 / 2 : ℝ) ^ k := by
            rw [Finset.sum_image hinj]
      _ ≤ I.len * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two _) I.len_pos.le
      _ = 2 * I.len := by ring
  have hinjL : Set.InjOn (fun T : CoarseTile ↦ T.angInt.level - I.level) (FL : Set CoarseTile) := by
    intro T₁ h₁ T₂ h₂ heq
    have hlev1 : I.level ≤ T₁.angInt.level :=
      dyadic_level_le_of_subset (hF T₁ (Finset.mem_filter.mp h₁).1).1
    have hlev2 : I.level ≤ T₂.angInt.level :=
      dyadic_level_le_of_subset (hF T₂ (Finset.mem_filter.mp h₂).1).1
    have hlev : T₁.level = T₂.level := by
      change T₁.level + 3 - I.level = T₂.level + 3 - I.level at heq
      change I.level ≤ T₁.level + 3 at hlev1
      change I.level ≤ T₂.level + 3 at hlev2; omega
    have hlen : T₁.angInt.len = T₂.angInt.len := by
      rw [CoarseTile.angInt_len, CoarseTile.angInt_len, hlev]
    have hl : T₁.angInt.left = T₂.angInt.left :=
      (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    change (T₁.idx : ℝ) * T₁.angInt.len = (T₂.idx : ℝ) * T₂.angInt.len at hl
    rw [hlen] at hl
    have hidx : T₁.idx = T₂.idx := by
      exact_mod_cast mul_right_cancel₀ T₂.angInt.len_pos.ne' hl
    cases T₁; cases T₂; simp only at hlev hidx; subst hlev; subst hidx; rfl
  have hinjR : Set.InjOn (fun T : CoarseTile ↦ T.angInt.level - I.level) (FR : Set CoarseTile) := by
    intro T₁ h₁ T₂ h₂ heq
    have hlev1 : I.level ≤ T₁.angInt.level :=
      dyadic_level_le_of_subset (hF T₁ (Finset.mem_filter.mp h₁).1).1
    have hlev2 : I.level ≤ T₂.angInt.level :=
      dyadic_level_le_of_subset (hF T₂ (Finset.mem_filter.mp h₂).1).1
    have hlev : T₁.level = T₂.level := by
      change T₁.level + 3 - I.level = T₂.level + 3 - I.level at heq
      change I.level ≤ T₁.level + 3 at hlev1
      change I.level ≤ T₂.level + 3 at hlev2; omega
    have hlen : T₁.angInt.len = T₂.angInt.len := by
      rw [CoarseTile.angInt_len, CoarseTile.angInt_len, hlev]
    have hr : T₁.angInt.right = T₂.angInt.right :=
      (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    change (((T₁.idx : ℤ) + 1 : ℤ) : ℝ) * T₁.angInt.len =
      (((T₂.idx : ℤ) + 1 : ℤ) : ℝ) * T₂.angInt.len at hr
    rw [hlen] at hr
    have hidx : T₁.idx = T₂.idx := by
      have := mul_right_cancel₀ T₂.angInt.len_pos.ne' hr
      push_cast at this; exact_mod_cast (by linarith : (T₁.idx : ℝ) = (T₂.idx : ℝ))
    cases T₁; cases T₂; simp only at hlev hidx; subst hlev; subst hidx; rfl
  have hcov : F ⊆ FL ∪ FR := fun T hT ↦ by
    rcases (hF T hT).2 with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hr⟩)
  have hL := hbound FL (Finset.filter_subset _ _) hinjL
  have hR := hbound FR (Finset.filter_subset _ _) hinjR
  have htot : ∑ T ∈ F, T.angInt.len ≤ ∑ T ∈ FL, T.angInt.len + ∑ T ∈ FR, T.angInt.len :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun T _ _ ↦ T.angInt.len_pos.le).trans
      (sum_union_le_add fun T ↦ T.angInt.len_pos.le)
  linarith

/-- Boundary-column descendants of any Carleson-packed family are Carleson-packed (`C → 4 + 4*C`).
-/
lemma isCoarsePacked_bdyWall {K₀ : ℕ} {P : CoarseTile → Prop} {C : ℝ}
    (hP : IsCoarsePacked K₀ P C) :
    IsCoarsePacked K₀
      (fun T ↦ ∃ T₀, T₀.valid K₀ ∧ P T₀ ∧ subTile T T₀ ∧
        (T.angInt.left = T₀.angInt.left ∨ T.angInt.right = T₀.angInt.right)) (4 + 4 * C) := by
  classical
  intro L F hF
  let anc : CoarseTile → CoarseTile := fun T ↦
    if h : T ∈ F then Classical.choose (hF T h).2.1 else T
  have hanc : ∀ T ∈ F, (anc T).valid K₀ ∧ P (anc T) ∧ subTile T (anc T) ∧
      (T.angInt.left = (anc T).angInt.left ∨ T.angInt.right = (anc T).angInt.right) :=
    fun T hT ↦ by simpa only [anc, hT, ↓reduceDIte] using Classical.choose_spec (hF T hT).2.1
  set F_in := F.filter (fun T ↦ (anc T).angInt.toSet ⊆ L.toSet)
  set F_out := F.filter (fun T ↦ ¬ (anc T).angInt.toSet ⊆ L.toSet)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun T ↦ (anc T).angInt.toSet ⊆ L.toSet)]
  have hin : ∑ T ∈ F_in, T.angInt.len ≤ 4 * C * L.len := by
    set A := F_in.image anc
    have hfib : ∑ T ∈ F_in, T.angInt.len =
        ∑ T₀ ∈ A, ∑ T ∈ F_in.filter (fun T ↦ anc T = T₀), T.angInt.len :=
      (Finset.sum_fiberwise_of_maps_to (fun T hT ↦ Finset.mem_image_of_mem anc hT) _).symm
    rw [hfib]
    have hterm : ∀ T₀ ∈ A,
        ∑ T ∈ F_in.filter (fun T ↦ anc T = T₀), T.angInt.len ≤ 4 * T₀.angInt.len := by
      intro T₀ _
      refine sum_wall_of_dyadic_le _ fun T hT ↦ ?_
      have hTF := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
      have ha := hanc T hTF
      rw [(Finset.mem_filter.mp hT).2] at ha
      exact ⟨ha.2.2.1.2, ha.2.2.2⟩
    have hA : ∑ T₀ ∈ A, T₀.angInt.len ≤ C * L.len := by
      refine hP L A fun T₀ hT₀ ↦ ?_
      rcases Finset.mem_image.mp hT₀ with ⟨T, hT, rfl⟩
      have hTF := (Finset.mem_filter.mp hT).1
      exact ⟨(hanc T hTF).1, (hanc T hTF).2.1, (Finset.mem_filter.mp hT).2⟩
    calc ∑ T₀ ∈ A, ∑ T ∈ F_in.filter (fun T ↦ anc T = T₀), T.angInt.len
        ≤ ∑ T₀ ∈ A, 4 * T₀.angInt.len := Finset.sum_le_sum hterm
      _ = 4 * ∑ T₀ ∈ A, T₀.angInt.len := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (C * L.len) := by linarith
      _ = 4 * C * L.len := by ring
  have hout : ∑ T ∈ F_out, T.angInt.len ≤ 4 * L.len := by
    refine sum_wall_of_dyadic_le F_out fun T hT ↦ ?_
    have hTF := (Finset.mem_filter.mp hT).1
    have hnot := (Finset.mem_filter.mp hT).2
    have hTL := (hF T hTF).2.2
    have ha := hanc T hTF
    refine ⟨hTL, ?_⟩
    have hLsub : L.toSet ⊆ (anc T).angInt.toSet := by
      by_cases hlev : L.level ≤ (anc T).angInt.level
      · rcases DyadicInt.dyadic_subset_or_disjoint hlev with hsub | hdisj
        · exfalso; exact hnot hsub
        · exfalso
          obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
          exact Set.disjoint_left.mp hdisj (hTL hx) (ha.2.2.1.2 hx)
      · rcases DyadicInt.dyadic_subset_or_disjoint (show (anc T).angInt.level ≤ L.level by omega)
          with hsub | hdisj
        · exact hsub
        · exfalso
          obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
          exact Set.disjoint_left.mp hdisj (ha.2.2.1.2 hx) (hTL hx)
    have hL_le : (anc T).angInt.left ≤ L.left :=
      (hLsub (left_mem_Ico.mpr L.left_lt_right)).1
    have hT_le : L.left ≤ T.angInt.left :=
      (hTL (left_mem_Ico.mpr T.angInt.left_lt_right)).1
    have hT_ri : T.angInt.right ≤ L.right := by
      by_contra hgt; push Not at hgt
      set m := max T.angInt.left L.right
      exact (not_le_of_gt (hTL ⟨le_max_left _ _, max_lt T.angInt.left_lt_right hgt⟩).2)
        (le_max_right _ _)
    have hL_ri : L.right ≤ (anc T).angInt.right := by
      by_contra hgt; push Not at hgt
      set m := max L.left (anc T).angInt.right
      exact (not_le_of_gt (hLsub ⟨le_max_left _ _, max_lt L.left_lt_right hgt⟩).2)
        (le_max_right _ _)
    rcases ha.2.2.2 with hl | hr
    · left; linarith
    · right; linarith
  linarith


/-- If a valid tile `T ⊆ T₀` has a same-level neighbor `T'` not in `T₀`, then `T` lies on the
left or right boundary column of `T₀`. -/
lemma wall_endpoint_of_nb_not_sub {K₀ : ℕ} {T T' T₀ : CoarseTile}
    (hV : T.valid K₀) (hV₀ : T₀.valid K₀)
    (hnb : T' = leftNb T ∨ T' = rightNb T)
    (hsub : subTile T T₀) (hnot : ¬ subTile T' T₀) :
    T.angInt.left = T₀.angInt.left ∨ T.angInt.right = T₀.angInt.right := by
  set d := T.level - T₀.level
  have hdiv : T.idx / 2 ^ d = T₀.idx := (subTile_iff_div.mp hsub).2
  have hlev : T₀.level ≤ T.level := hsub.1
  have hpow : (2 : ℝ) ^ T.angInt.level = (2 : ℝ) ^ d * (2 : ℝ) ^ T₀.angInt.level := by
    rw [← pow_add]; congr 1; change T.level + 3 = (T.level - T₀.level) + (T₀.level + 3); omega
  have hlen : T₀.angInt.len = (2 : ℝ) ^ d * T.angInt.len := by
    change 2 * π / (2 : ℝ) ^ T₀.angInt.level = (2 : ℝ) ^ d * (2 * π / (2 : ℝ) ^ T.angInt.level)
    rw [hpow]
    have h1 : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ T₀.angInt.level ≠ 0 := by positivity
    field_simp [h1, h2]
  have hpos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
  have hM1 : 1 ≤ 2 ^ (T.level + 3) := Nat.one_le_pow _ _ (by norm_num)
  rcases hnb with rfl | rfl
  · left
    have hT0 : T.idx = T₀.idx * 2 ^ d := by
      by_cases hj0 : T.idx = 0
      · have h0 : T₀.idx = 0 := by rw [← hdiv, hj0, Nat.zero_div]
        rw [hj0, h0, zero_mul]
      · have hLidx : (leftNb T).idx = T.idx - 1 := by
          simp only [leftNb]
          rw [show T.idx + 2 ^ (T.level + 3) - 1 = (T.idx - 1) + 2 ^ (T.level + 3) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hV.2.2; omega)]
        have hnotdiv : (T.idx - 1) / 2 ^ d ≠ T₀.idx := by
          intro heq; apply hnot
          exact subTile_iff_div.mpr
            ⟨hlev, by change (leftNb T).idx / 2 ^ d = T₀.idx; rw [hLidx]; exact heq⟩
        have h1 : T₀.idx * 2 ^ d ≤ T.idx := by rw [← hdiv, mul_comm]; exact Nat.mul_div_le _ _
        have h2 : T.idx < (T₀.idx + 1) * 2 ^ d := by
          rw [← hdiv, add_mul, one_mul, mul_comm]
          have := Nat.div_add_mod T.idx (2 ^ d); have := Nat.mod_lt T.idx hpos; omega
        by_contra hne
        have hlt : T₀.idx * 2 ^ d ≤ T.idx - 1 := by omega
        have hlo : T₀.idx ≤ (T.idx - 1) / 2 ^ d := (Nat.le_div_iff_mul_le hpos).mpr hlt
        have hhi : (T.idx - 1) / 2 ^ d < T₀.idx + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        exact hnotdiv (by omega)
    change (T.idx : ℝ) * T.angInt.len = (T₀.idx : ℝ) * T₀.angInt.len
    rw [hT0, hlen]; push_cast; ring
  · right
    have hT1 : T.idx + 1 = (T₀.idx + 1) * 2 ^ d := by
      by_cases htop : T.idx + 1 = 2 ^ (T.level + 3)
      · have hM : 2 ^ (T.level + 3) = 2 ^ (T₀.level + 3) * 2 ^ d := by
          rw [← pow_add]; congr 1; omega
        have hT₀top : T₀.idx + 1 = 2 ^ (T₀.level + 3) := by
          have h1 : T.idx < (T₀.idx + 1) * 2 ^ d := by
            rw [← hdiv, add_mul, one_mul, mul_comm]
            have := Nat.div_add_mod T.idx (2 ^ d); have := Nat.mod_lt T.idx hpos; omega
          have h2 : T₀.idx + 1 ≤ 2 ^ (T₀.level + 3) := hV₀.2.2
          have h3 : 2 ^ (T₀.level + 3) * 2 ^ d ≤ (T₀.idx + 1) * 2 ^ d := by omega
          have h4 := Nat.le_of_mul_le_mul_right h3 hpos
          omega
        rw [htop, hM, hT₀top]
      · have hRidx : (rightNb T).idx = T.idx + 1 := by
          simp only [rightNb]; exact Nat.mod_eq_of_lt (by have := hV.2.2; omega)
        have hnotdiv : (T.idx + 1) / 2 ^ d ≠ T₀.idx := by
          intro heq; apply hnot
          exact subTile_iff_div.mpr
            ⟨hlev, by change (rightNb T).idx / 2 ^ d = T₀.idx; rw [hRidx]; exact heq⟩
        have h1 : T₀.idx * 2 ^ d ≤ T.idx := by rw [← hdiv, mul_comm]; exact Nat.mul_div_le _ _
        have h2 : T.idx < (T₀.idx + 1) * 2 ^ d := by
          rw [← hdiv, add_mul, one_mul, mul_comm]
          have := Nat.div_add_mod T.idx (2 ^ d); have := Nat.mod_lt T.idx hpos; omega
        by_contra hne
        have hlo : T₀.idx ≤ (T.idx + 1) / 2 ^ d := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have hhi : (T.idx + 1) / 2 ^ d < T₀.idx + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        exact hnotdiv (by omega)
    change (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len =
      (((T₀.idx : ℤ) + 1 : ℤ) : ℝ) * T₀.angInt.len
    rw [hlen]
    have hcast : ((T.idx + 1 : ℕ) : ℝ) = (((T₀.idx + 1) * 2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast hT1
    push_cast at hcast ⊢
    rw [hcast]; ring

/-! ### Section 4: Thresholds and Refined Polar Grid Instantiation -/

/-- Upper threshold `δ / 8` inside the Carleson domain `Ω₁`. -/
def alphaHi (δ : ℝ) : ℝ := δ / 8

/-- Intermediate escape threshold from Theorem D at `α = (3 / 4) * alphaHi δ`, `c₁ = 1/2`,
`ε₀ = 1/4`. -/
def alphaMid (δ : ℝ) : ℝ := escapeEta ((3 / 4) * alphaHi δ) (1 / 2) (1 / 4)

/-- Lower threshold `alphaMid δ / 3` outside `Ω₁`. -/
def epsLo (δ : ℝ) : ℝ := alphaMid δ / 3

/-- Power-of-two refinement exponent (`≥ 4`, `2^(refExp δ) ≥ 512 / epsLo δ`). -/
def refExp (δ : ℝ) : ℕ := max 4 (Nat.log 2 (Nat.ceil (512 / epsLo δ)) + 1)

/-- Dyadic refinement factor `N = 2^(refExp δ)` (`≥ 16`). -/
def refN (δ : ℝ) : ℕ := 2 ^ refExp δ

/-- Inner core disk radius `1 / (2 * N)`. -/
def rMin (δ : ℝ) : ℝ := 1 / (2 * (refN δ : ℝ))

lemma alphaHi_pos {δ : ℝ} (hδ : 0 < δ) : 0 < alphaHi δ := by
  unfold alphaHi; positivity

lemma alphaHi_le_one {δ : ℝ} (hδ1 : δ ≤ 1 / 2) : alphaHi δ ≤ 1 := by
  unfold alphaHi; linarith

lemma alphaMid_pos (δ : ℝ) : 0 < alphaMid δ :=
  escapeEta_pos ((3 / 4) * alphaHi δ) (1 / 2) (1 / 4)

lemma alphaMid_le_half_alphaHi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    alphaMid δ ≤ alphaHi δ / 2 := by
  have h1 : alphaMid δ ≤ ((3 / 4) * alphaHi δ) / 2 :=
    escapeEta_le_half (by linarith [alphaHi_pos hδ0]) (by linarith [alphaHi_le_one hδ1])
      (by norm_num) (by norm_num)
  linarith [alphaHi_pos hδ0]

lemma epsLo_pos (δ : ℝ) : 0 < epsLo δ := by
  unfold epsLo; linarith [alphaMid_pos δ]

lemma epsLo_le_quarter_alphaHi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    epsLo δ ≤ alphaHi δ / 4 := by
  unfold epsLo; linarith [alphaMid_le_half_alphaHi hδ0 hδ1, alphaHi_pos hδ0]

lemma epsLo_le_inv64 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : epsLo δ ≤ 1 / 64 := by
  have h1 := epsLo_le_quarter_alphaHi hδ0 hδ1
  unfold alphaHi at h1; linarith

lemma four_le_refExp (δ : ℝ) : 4 ≤ refExp δ := le_max_left _ _

lemma refN_eq_two_pow_refExp (δ : ℝ) : refN δ = 2 ^ refExp δ := rfl

lemma sixteen_le_refN (δ : ℝ) : 16 ≤ refN δ := by
  have h := four_le_refExp δ
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ refExp δ := Nat.pow_le_pow_right (by norm_num) h

lemma refN_pos (δ : ℝ) : 0 < refN δ := lt_of_lt_of_le (by norm_num) (sixteen_le_refN δ)

lemma div_epsLo_le_refN (δ : ℝ) : 512 / epsLo δ ≤ (refN δ : ℝ) := by
  have h1 : Nat.ceil (512 / epsLo δ) ≤ 2 ^ (Nat.log 2 (Nat.ceil (512 / epsLo δ)) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
  have h2 : 2 ^ (Nat.log 2 (Nat.ceil (512 / epsLo δ)) + 1) ≤ refN δ :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h3 : (Nat.ceil (512 / epsLo δ) : ℝ) ≤ (refN δ : ℝ) := by exact_mod_cast h1.trans h2
  exact (Nat.le_ceil _).trans h3

lemma inv_refN_le_epsLo (δ : ℝ) : 1 / (refN δ : ℝ) ≤ epsLo δ / 512 := by
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  have hε : 0 < epsLo δ := epsLo_pos δ
  have h := div_epsLo_le_refN δ
  rw [div_le_iff₀ hε] at h
  rw [div_le_div_iff₀ hN (by norm_num)]
  linarith

lemma rMin_pos (δ : ℝ) : 0 < rMin δ := by
  unfold rMin
  have hN : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
  positivity

lemma rMin_le_inv32 (δ : ℝ) : rMin δ ≤ 1 / 32 := by
  unfold rMin
  have hN : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Number of angular sub-columns in band `b`. -/
def colCount (δ : ℝ) (b : ℕ) : ℕ :=
  if b = 0 then 16 * refN δ else 2 ^ (b + 3) * refN δ

/-- Dyadic exponent `k` such that `colCount δ b = 2^k`. -/
def colExp (δ : ℝ) (b : ℕ) : ℕ :=
  if b = 0 then refExp δ + 4 else b + 3 + refExp δ

/-- Bottom radius of a refined cell `S`. -/
def cellRBot (δ : ℝ) (S : RefCell) : ℝ :=
  if S.band = 0 then (S.row : ℝ) / (4 * (refN δ : ℝ))
  else 1 - 1 / (2 : ℝ) ^ S.band + (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ))

/-- Top radius of a refined cell `S`. -/
def cellRTop (δ : ℝ) (S : RefCell) : ℝ :=
  if S.band = 0 then ((S.row + 1 : ℕ) : ℝ) / (4 * (refN δ : ℝ))
  else 1 - 1 / (2 : ℝ) ^ S.band +
    ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ))

/-- Dyadic angular interval of a refined cell `S`. -/
def cellAngInt (δ : ℝ) (S : RefCell) : DyadicInt :=
  ⟨colExp δ S.band, (S.col : ℤ)⟩

/-- Closed polar rectangle of a refined cell `S`. -/
def cellSet (δ : ℝ) (S : RefCell) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Icc (cellRBot δ S) (cellRTop δ S),
    ∃ θ ∈ (cellAngInt δ S).toIcc, z = polar r θ}

/-- Validity predicate for refined cells up to depth `K₀`. -/
def ValidCell (δ : ℝ) (K₀ : ℕ) (S : RefCell) : Prop :=
  S.band ≤ K₀ ∧ S.col < colCount δ S.band ∧
    (if S.band = 0 then 2 ≤ S.row ∧ S.row < 2 * refN δ else S.row < refN δ)

/-- Two refined cells touch if their closed polar rectangles intersect. -/
def TouchingCells (δ : ℝ) (S S' : RefCell) : Prop :=
  (cellSet δ S ∩ cellSet δ S').Nonempty

/-- Boundary layer `B_∂` of a refined domain `inDom`: valid cells inside `inDom` touching some
valid cell outside `inDom`. -/
def IsBdyCell (δ : ℝ) (K₀ : ℕ) (inDom : RefCell → Prop) (S : RefCell) : Prop :=
  ValidCell δ K₀ S ∧ inDom S ∧ ∃ S', ValidCell δ K₀ S' ∧ TouchingCells δ S S' ∧ ¬ inDom S'

/-- Coarse parent tile of a refined cell in band `n ≥ 1`. -/
def parentCoarse (δ : ℝ) (S : RefCell) : CoarseTile :=
  ⟨S.band, S.col / refN δ⟩

lemma colCount_eq_two_pow (δ : ℝ) (b : ℕ) : colCount δ b = 2 ^ colExp δ b :=
  RefCell.colCount_eq_two_pow (refExp δ) b

lemma colCount_zero_eq_one (δ : ℝ) : colCount δ 0 = colCount δ 1 :=
  RefCell.colCount_zero_eq_one (refExp δ)

lemma colCount_succ (δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    colCount δ (n + 1) = 2 * colCount δ n :=
  RefCell.colCount_succ (refExp δ) hn

lemma cellRBot_nonneg (δ : ℝ) (S : RefCell) : 0 ≤ cellRBot δ S :=
  RefCell.rBot_nonneg (refExp δ) S

lemma cellRTop_sub_rBot (δ : ℝ) (S : RefCell) :
    cellRTop δ S - cellRBot δ S =
      if S.band = 0 then 1 / (4 * (refN δ : ℝ))
      else 1 / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) :=
  RefCell.rTop_sub_rBot (refExp δ) S

lemma cellRBot_lt_cellRTop (δ : ℝ) (S : RefCell) : cellRBot δ S < cellRTop δ S :=
  RefCell.rBot_lt_rTop (refExp δ) S

lemma cellRTop_le_half_of_band_zero {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hb : S.band = 0) : cellRTop δ S ≤ 1 / 2 :=
  RefCell.rTop_le_half_of_band_zero hV hb

lemma cellAngInt_subset_parentCoarse {δ : ℝ} {S : RefCell} (hb : 1 ≤ S.band) :
    (cellAngInt δ S).toSet ⊆ (parentCoarse δ S).angInt.toSet :=
  RefCell.angInt_subset_parentCoarse hb

lemma cellSet_subset_parentCoarse {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hb : 1 ≤ S.band) :
    cellSet δ S ⊆ (parentCoarse δ S).toSet :=
  RefCell.toSet_subset_parentCoarse hV hb

/-- `δ`-instantiated finite-depth refined polar grid Carleson domain bundle. -/
abbrev CarlesonDomain (δ : ℝ) (f : ℂ → ℂ) (K_bdy K_coarse : ℝ) :=
  RefinedCarlesonDomain (refExp δ) (epsLo δ) (alphaHi δ) (epsLo δ / 16) f K_bdy K_coarse

end Complex.WickPacking
