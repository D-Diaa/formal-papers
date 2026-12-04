/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HoffmanMajorization

import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Hoffman Matrices and Block-Averaging Polytopes

Building on `PaperLib.Analysis.Convex.HoffmanMajorization`, this module develops Hoffman's
special class of symmetric doubly stochastic matrices (Hoffman 1969):

1. **Hoffman matrices and convex-hull decomposition (`Matrix.entryOrZero`, `Matrix.IsHoffman`,
   `Matrix.setOf_isHoffman_eq_convexHull_blockAvgMatrix`,
   `Matrix.IsHoffman.exists_convexComb_blockAvgMatrix`)**:
   zero-padded integer-indexed matrix access, upper-triangular supermodular inequalities,
   entrywise nonnegativity and double stochasticity, decomposition into consecutive
   block-averaging matrices `Matrix.blockAvgMatrix S`, invariance of antitone cones and
   `HoffmanMajorization.NonincreasingSimplex`, and majorization `R *ᵥ y ≺ y`.
2. **Sorted majorization via Hoffman matrices and two-dimensional classification
   (`HoffmanMajorization.majorizedBy_iff_exists_isHoffman_mulVec`,
   `Matrix.isHoffman_fin_two_iff`)**:
   for antitone `x, y : Fin d → ℝ`, `x ≺ y` holds if and only if `x = R *ᵥ y` for some Hoffman
   matrix `R`, proved via Hahn–Banach separation and upper concave-hull block averaging; explicit
   parametrization of `2 × 2` Hoffman matrices.
3. **Strict containment and separation witnesses**:
   non-extremal `3 × 3` Hoffman matrix outside `Set.range Matrix.blockAvgMatrix`, and symmetric
   doubly stochastic `2 × 2` swap matrix failing `Matrix.IsHoffman`.

## Main declarations

* `Matrix.entryOrZero`, `Matrix.IsHoffman`, `Matrix.IsHoffman.topRight_nonneg`,
  `Matrix.IsHoffman.nonneg`, `Matrix.IsHoffman.mem_doublyStochastic`,
  `Matrix.convex_setOf_isHoffman`, `Matrix.blockAvgMatrix_univ`,
  `Matrix.isHoffman_blockAvgMatrix`, `Matrix.isHoffman_one`
* `Matrix.IsHoffman.exists_convexComb_blockAvgMatrix`,
  `Matrix.setOf_isHoffman_eq_convexHull_blockAvgMatrix`,
  `Matrix.IsHoffman.mulVec_antitone`, `Matrix.IsHoffman.mulVec_mem_nonincreasingSimplex`,
  `Matrix.IsHoffman.mulVec_majorizedBy`
* `HoffmanMajorization.dotProduct_eq_sum_Iic_mul_diff`,
  `HoffmanMajorization.dotProduct_nonneg_of_prefix_nonneg_of_sum_zero`,
  `HoffmanMajorization.prefix_le_and_sum_eq_of_majorizedBy_antitone`,
  `HoffmanMajorization.majorizedBy_iff_exists_isHoffman_mulVec`, `Matrix.isHoffman_fin_two_iff`
* `Matrix.exists_isHoffman_fin3_not_blockAvgMatrix`,
  `Matrix.exists_symm_doublyStochastic_not_isHoffman_fin2`

## References

- A. J. Hoffman, *A special class of doubly stochastic matrices*, Aequationes Mathematicae **2**
  (1969), 319–326.
- A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, Chapters 2 and 16.
-/

public section

open Finset Function

/-! ### 1. Hoffman matrices and convex hull of block-averaging matrices -/

namespace Matrix

/-- Zero-padded integer-indexed entry access on `R : Matrix (Fin d) (Fin d) ℝ`: returns the matrix
entry at `(r, c)` when `0 ≤ r < d` and `0 ≤ c < d`, and `0` outside `{0, …, d - 1}²`. -/
def entryOrZero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) : ℝ :=
  if h : 0 ≤ r ∧ r < d ∧ 0 ≤ c ∧ c < d then
    R ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
  else 0

/-- Definitional unfolding of `Matrix.entryOrZero`. -/
theorem entryOrZero_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    R.entryOrZero r c =
      if h : 0 ≤ r ∧ r < d ∧ 0 ≤ c ∧ c < d then
        R ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
      else 0 := by
  rw [entryOrZero]

@[simp, grind =]
theorem entryOrZero_coe {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    R.entryOrZero i.val j.val = R i j := by
  have h : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < d ∧ 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < d := by omega
  simp [entryOrZero_def, h]

@[simp]
theorem entryOrZero_of_lt_zero_left {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) {r : ℤ} (hr : r < 0)
    (c : ℤ) : R.entryOrZero r c = 0 := by
  rw [entryOrZero_def]; split_ifs with h <;> first | omega | rfl

/-- `Matrix.entryOrZero` vanishes when the row index is at least `d`. -/
theorem entryOrZero_of_le_left {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) {r : ℤ} (hr : (d : ℤ) ≤ r)
    (c : ℤ) : R.entryOrZero r c = 0 := by
  rw [entryOrZero_def]; split_ifs with h <;> first | omega | rfl

@[simp]
theorem entryOrZero_of_lt_zero_right {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r : ℤ) {c : ℤ}
    (hc : c < 0) : R.entryOrZero r c = 0 := by
  rw [entryOrZero_def]; split_ifs with h <;> first | omega | rfl

/-- `Matrix.entryOrZero` vanishes when the column index is at least `d`. -/
theorem entryOrZero_of_le_right {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r : ℤ) {c : ℤ}
    (hc : (d : ℤ) ≤ c) : R.entryOrZero r c = 0 := by
  rw [entryOrZero_def]; split_ifs with h <;> first | omega | rfl

private lemma entryOrZero_zero {d : ℕ} (r c : ℤ) :
    (0 : Matrix (Fin d) (Fin d) ℝ).entryOrZero r c = 0 := by
  rw [entryOrZero_def]; split_ifs <;> rfl

private lemma entryOrZero_add {d : ℕ} (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    (R₁ + R₂).entryOrZero r c = R₁.entryOrZero r c + R₂.entryOrZero r c := by
  simp only [entryOrZero_def]; split_ifs <;> simp

private lemma entryOrZero_neg {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    (-R).entryOrZero r c = -R.entryOrZero r c := by
  simp only [entryOrZero_def]; split_ifs <;> simp

private lemma entryOrZero_sub {d : ℕ} (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    (R₁ - R₂).entryOrZero r c = R₁.entryOrZero r c - R₂.entryOrZero r c := by
  simp only [entryOrZero_def]; split_ifs <;> simp

private lemma entryOrZero_smul {d : ℕ} (a : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    (a • R).entryOrZero r c = a * R.entryOrZero r c := by
  simp only [entryOrZero_def]; split_ifs <;> simp

private lemma entryOrZero_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (r c : ℤ) :
    (∑ x ∈ s, f x).entryOrZero r c = ∑ x ∈ s, (f x).entryOrZero r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entryOrZero_zero]
  | insert x s hxs ih => simp [Finset.sum_insert hxs, entryOrZero_add, ih]

/-- A real `d × d` matrix `R` is a *Hoffman matrix* (Hoffman 1969) if it is symmetric, has unit
row sums, and satisfies the upper-triangular supermodular difference inequalities with zero
boundary padding outside `{0, …, d - 1}²`. -/
def IsHoffman {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  R.IsSymm ∧ (∀ i : Fin d, ∑ j : Fin d, R i j = 1) ∧
    ∀ i j : Fin d, i ≤ j →
      R.entryOrZero i.val (j.val + 1) + R.entryOrZero (i.val - 1) j.val ≤
        R.entryOrZero i.val j.val + R.entryOrZero (i.val - 1) (j.val + 1)

/-- Definitional unfolding of `Matrix.IsHoffman`. -/
theorem isHoffman_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    R.IsHoffman ↔
      R.IsSymm ∧ (∀ i : Fin d, ∑ j : Fin d, R i j = 1) ∧
        ∀ i j : Fin d, i ≤ j →
          R.entryOrZero i.val (j.val + 1) + R.entryOrZero (i.val - 1) j.val ≤
            R.entryOrZero i.val j.val + R.entryOrZero (i.val - 1) (j.val + 1) := by
  rw [IsHoffman]

@[simp, grind =]
theorem isHoffman_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R.IsHoffman ↔
      R.IsSymm ∧ (∀ i : Fin d, ∑ j : Fin d, R i j = 1) ∧
        ∀ i j : Fin d, i ≤ j →
          R.entryOrZero i.val (j.val + 1) + R.entryOrZero (i.val - 1) j.val ≤
            R.entryOrZero i.val j.val + R.entryOrZero (i.val - 1) (j.val + 1) := by
  rw [IsHoffman]

/-- Every Hoffman matrix is symmetric. -/
theorem IsHoffman.isSymm {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman) :
    R.IsSymm :=
  (isHoffman_iff.mp hR).1

/-- Every row of a Hoffman matrix sums to `1`. -/
theorem IsHoffman.sum_row {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    (i : Fin d) : ∑ j : Fin d, R i j = 1 :=
  (isHoffman_iff.mp hR).2.1 i

/-- Every column of a Hoffman matrix sums to `1`. -/
theorem IsHoffman.sum_col {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    (j : Fin d) : ∑ i : Fin d, R i j = 1 := by
  have hcongr : ∑ i : Fin d, R i j = ∑ i : Fin d, R j i :=
    sum_congr rfl fun i _ ↦ hR.isSymm.apply j i
  rw [hcongr, hR.sum_row]

/-- The top-right corner entry `R_{0, d - 1}` of a Hoffman matrix is nonnegative (Hoffman's
boundary condition at `i = 0, j = d - 1`). -/
theorem IsHoffman.topRight_nonneg {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    (hd : 0 < d) : 0 ≤ R ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  let i₀ : Fin d := ⟨0, hd⟩
  let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hij : i₀ ≤ j₀ := Fin.le_def.mpr (Nat.zero_le _)
  have hrect := (isHoffman_iff.mp hR).2.2 i₀ j₀ hij
  have h1 : R.entryOrZero i₀.val (j₀.val + 1) = 0 :=
    entryOrZero_of_le_right R _ (by dsimp [j₀]; omega)
  have h2 : R.entryOrZero (i₀.val - 1) j₀.val = 0 :=
    entryOrZero_of_lt_zero_left R (by dsimp [i₀]; omega) _
  have h3 : R.entryOrZero (i₀.val - 1) (j₀.val + 1) = 0 :=
    entryOrZero_of_lt_zero_left R (by dsimp [i₀]; omega) _
  have h4 : R.entryOrZero i₀.val j₀.val = R i₀ j₀ := entryOrZero_coe R i₀ j₀
  linarith

private def rectDiff {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : ℝ :=
  R.entryOrZero i.val j.val + R.entryOrZero (i.val - 1) (j.val + 1) -
    R.entryOrZero i.val (j.val + 1) - R.entryOrZero (i.val - 1) j.val

private lemma rectDiff_sub {d : ℕ} (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    rectDiff (R₁ - R₂) i j = rectDiff R₁ i j - rectDiff R₂ i j := by
  simp only [rectDiff, entryOrZero_sub]; ring

private lemma rectDiff_neg {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    rectDiff (-R) i j = -rectDiff R i j := by
  simp only [rectDiff, entryOrZero_neg]; ring

private lemma rectDiff_smul {d : ℕ} (a : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    rectDiff (a • R) i j = a * rectDiff R i j := by
  simp only [rectDiff, entryOrZero_smul]; ring

private lemma rectDiff_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    rectDiff (∑ x ∈ s, f x) i j = ∑ x ∈ s, rectDiff (f x) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectDiff, entryOrZero_zero]
  | insert x s hxs ih =>
    simp only [Finset.sum_insert hxs]
    change rectDiff (f x + ∑ y ∈ s, f y) i j =
      rectDiff (f x) i j + ∑ y ∈ s, rectDiff (f y) i j
    rw [← ih]
    simp only [rectDiff, entryOrZero_add]
    ring

private lemma nonneg_of_isSymm_of_rectDiff_nonneg {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hsym : R.IsSymm) (hrect : ∀ i j : Fin d, i ≤ j → 0 ≤ rectDiff R i j) (i j : Fin d) :
    0 ≤ R i j := by
  have hstep : ∀ (m : ℕ) (j' : Fin d), m ≤ j'.val →
      R.entryOrZero m (j'.val + 1) ≤ R.entryOrZero m j'.val := by
    intro m j' hmj
    induction m with
    | zero =>
      let i₀ : Fin d := ⟨0, lt_of_le_of_lt hmj j'.isLt⟩
      have h0 := hrect i₀ j' (Fin.le_def.mpr (Nat.zero_le _))
      have hi₀ : (i₀.val : ℤ) = 0 := rfl
      have hm1 : R.entryOrZero ((0 : ℤ) - 1) j'.val = 0 :=
        entryOrZero_of_lt_zero_left R (by omega) _
      have hm2 : R.entryOrZero ((0 : ℤ) - 1) (j'.val + 1) = 0 :=
        entryOrZero_of_lt_zero_left R (by omega) _
      dsimp [rectDiff] at h0
      rw [hi₀, hm1, hm2] at h0
      norm_cast at h0 ⊢
      linarith
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hmj)
      let im : Fin d := ⟨m + 1, lt_of_le_of_lt hmj j'.isLt⟩
      have hm := hrect im j' (Fin.le_def.mpr hmj)
      have hcast1 : ((im.val : ℤ) - 1) = (m : ℤ) := by dsimp [im]; omega
      have hcast2 : (im.val : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
      dsimp [rectDiff] at hm
      rw [hcast1, hcast2] at hm
      linarith
  have hupper : ∀ a b : Fin d, a ≤ b → 0 ≤ R a b := by
    intro a b hab
    have hchain : ∀ n : ℕ, b.val ≤ n → n ≤ d →
        R.entryOrZero a.val n ≤ R.entryOrZero a.val b.val := by
      intro n hbn
      induction n, hbn using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ n hbn ih =>
        intro hn1
        let bn : Fin d := ⟨n, hn1⟩
        have h1 : R.entryOrZero a.val ((n + 1 : ℕ) : ℤ) ≤ R.entryOrZero a.val n := by
          simpa [bn] using hstep a.val bn (le_trans (Fin.le_def.mp hab) hbn)
        exact h1.trans (ih (Nat.le_of_succ_le hn1))
    have hd0 := hchain d b.isLt.le le_rfl
    rw [entryOrZero_of_le_right R _ le_rfl, entryOrZero_coe] at hd0
    exact hd0
  rcases le_total i j with hij | hji
  · exact hupper i j hij
  · rw [← hsym.apply i j]
    exact hupper j i hji

private lemma eq_zero_of_isSymm_of_rectDiff_eq_zero {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hsym : D.IsSymm) (hrect : ∀ i j : Fin d, i ≤ j → rectDiff D i j = 0) : D = 0 := by
  ext i j
  have h1 : 0 ≤ D i j :=
    nonneg_of_isSymm_of_rectDiff_nonneg hsym (fun a b hab ↦ (hrect a b hab).ge) i j
  have h2 : 0 ≤ (-D) i j :=
    nonneg_of_isSymm_of_rectDiff_nonneg hsym.neg
      (fun a b hab ↦ by rw [rectDiff_neg, hrect a b hab, neg_zero]) i j
  have h2' : 0 ≤ -D i j := h2
  change D i j = (0 : ℝ)
  linarith

/-- Every entry of a Hoffman matrix is nonnegative. -/
theorem IsHoffman.nonneg {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    (i j : Fin d) : 0 ≤ R i j :=
  nonneg_of_isSymm_of_rectDiff_nonneg hR.isSymm
    (fun a b hab ↦ by
      have h := (isHoffman_iff.mp hR).2.2 a b hab
      dsimp [rectDiff]
      linarith) i j

/-- Every Hoffman matrix is doubly stochastic. -/
theorem IsHoffman.mem_doublyStochastic {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHoffman) : R ∈ doublyStochastic ℝ (Fin d) :=
  mem_doublyStochastic_iff_sum.mpr ⟨hR.nonneg, hR.sum_row, hR.sum_col⟩

/-- The set of `d × d` Hoffman matrices is convex. -/
theorem convex_setOf_isHoffman (d : ℕ) :
    Convex ℝ {R : Matrix (Fin d) (Fin d) ℝ | R.IsHoffman} := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isHoffman_iff] at hR₁ hR₂ ⊢
  rcases hR₁ with ⟨hs₁, hr₁, hd₁⟩
  rcases hR₂ with ⟨hs₂, hr₂, hd₂⟩
  refine ⟨(hs₁.smul a).add (hs₂.smul b), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [sum_add_distrib, ← mul_sum, hr₁ i, hr₂ i, hab]
  · simp only [entryOrZero_add, entryOrZero_smul]
    have h1 := mul_le_mul_of_nonneg_left (hd₁ i j hij) ha
    have h2 := mul_le_mul_of_nonneg_left (hd₂ i j hij) hb
    linarith

/-- For the full cut set `Finset.univ : ConsecutivePartition d`, the block-averaging matrix is the
identity matrix `1`. -/
@[simp]
theorem blockAvgMatrix_univ (d : ℕ) :
    blockAvgMatrix (Finset.univ : HoffmanMajorization.ConsecutivePartition d) = 1 := by
  ext i j
  rw [blockAvgMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hblk : HoffmanMajorization.blockOf Finset.univ i = {i} := by
      ext k
      simp only [HoffmanMajorization.mem_blockOf_iff, mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ HoffmanMajorization.sameBlock_refl _ _⟩
      by_contra hne
      have hlt : min i.val k.val < max i.val k.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt <;> omega
      let c : Fin (d - 1) := ⟨min i.val k.val, by omega⟩
      exact HoffmanMajorization.sameBlock_iff.mp h c le_rfl hlt (mem_univ c)
    simp [hblk]
  · have hnot : ¬ HoffmanMajorization.sameBlock Finset.univ i j := by
      intro h
      have hlt : min i.val j.val < max i.val j.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt <;> omega
      let c : Fin (d - 1) := ⟨min i.val j.val, by omega⟩
      exact HoffmanMajorization.sameBlock_iff.mp h c le_rfl hlt (mem_univ c)
    simp [hnot, hij]

private def intervalInd {d : ℕ} (a b : Fin d) (r : ℤ) : ℝ :=
  if (a.val : ℤ) ≤ r ∧ r ≤ (b.val : ℤ) then 1 else 0

private def intervalMat {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b then 1 else 0

private noncomputable def normIntervalMat {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  ((b.val + 1 - a.val : ℕ) : ℝ)⁻¹ • intervalMat a b

private lemma isSymm_intervalMat {d : ℕ} (a b : Fin d) : (intervalMat a b).IsSymm := by
  ext i j
  simp only [transpose_apply, intervalMat, of_apply]
  by_cases hai : a ≤ i <;> by_cases hib : i ≤ b <;>
    by_cases haj : a ≤ j <;> by_cases hjb : j ≤ b <;>
    simp [hai, hib, haj, hjb]

private lemma isSymm_normIntervalMat {d : ℕ} (a b : Fin d) : (normIntervalMat a b).IsSymm :=
  (isSymm_intervalMat a b).smul _

private lemma entryOrZero_intervalMat {d : ℕ} (a b : Fin d) (r c : ℤ) :
    (intervalMat a b).entryOrZero r c = intervalInd a b r * intervalInd a b c := by
  rw [entryOrZero_def]
  dsimp only [intervalInd, intervalMat]
  by_cases hrc : 0 ≤ r ∧ r < d ∧ 0 ≤ c ∧ c < d
  · simp only [hrc, of_apply]
    have ha_le_r : (a ≤ ⟨r.toNat, by omega⟩) ↔ (a.val : ℤ) ≤ r := by
      simp only [Fin.le_def]; omega
    have hr_le_b : (⟨r.toNat, by omega⟩ ≤ b) ↔ r ≤ (b.val : ℤ) := by
      simp only [Fin.le_def]; omega
    have ha_le_c : (a ≤ ⟨c.toNat, by omega⟩) ↔ (a.val : ℤ) ≤ c := by
      simp only [Fin.le_def]; omega
    have hc_le_b : (⟨c.toNat, by omega⟩ ≤ b) ↔ c ≤ (b.val : ℤ) := by
      simp only [Fin.le_def]; omega
    simp only [ha_le_r, hr_le_b, ha_le_c, hc_le_b]
    by_cases hr : (a.val : ℤ) ≤ r ∧ r ≤ (b.val : ℤ) <;>
      by_cases hc : (a.val : ℤ) ≤ c ∧ c ≤ (b.val : ℤ) <;>
      simp [hr, hc]
  · simp only [hrc, ↓reduceDIte]
    have hnot : ¬ ((a.val : ℤ) ≤ r ∧ r ≤ (b.val : ℤ)) ∨
        ¬ ((a.val : ℤ) ≤ c ∧ c ≤ (b.val : ℤ)) := by
      by_contra hboth
      push Not at hboth
      exact hrc ⟨by omega, by omega, by omega, by omega⟩
    rcases hnot with hr | hc
    · simp [hr]
    · simp [hc]

private lemma intervalInd_diff_left {a b : ℤ} (hab : a ≤ b) (r : ℤ) :
    (if a ≤ r ∧ r ≤ b then (1 : ℝ) else 0) - (if a ≤ r - 1 ∧ r - 1 ≤ b then 1 else 0) =
      (if r = a then 1 else 0) - (if r = b + 1 then 1 else 0) := by
  split_ifs <;> first | omega | norm_num

private lemma intervalInd_diff_right {a b : ℤ} (hab : a ≤ b) (c : ℤ) :
    (if a ≤ c ∧ c ≤ b then (1 : ℝ) else 0) - (if a ≤ c + 1 ∧ c + 1 ≤ b then 1 else 0) =
      (if c = b then 1 else 0) - (if c = a - 1 then 1 else 0) := by
  split_ifs <;> first | omega | norm_num

private lemma rectDiff_intervalMat {d : ℕ} {a b i j : Fin d} (hab : a ≤ b) (hij : i ≤ j) :
    rectDiff (intervalMat a b) i j = if i = a ∧ j = b then 1 else 0 := by
  have hfac : rectDiff (intervalMat a b) i j =
      (intervalInd a b i.val - intervalInd a b (i.val - 1)) *
        (intervalInd a b j.val - intervalInd a b (j.val + 1)) := by
    simp only [rectDiff, entryOrZero_intervalMat]; ring
  have hab' : (a.val : ℤ) ≤ b.val := Nat.cast_le.mpr (Fin.le_def.mp hab)
  have hij' : (i.val : ℤ) ≤ j.val := Nat.cast_le.mpr (Fin.le_def.mp hij)
  have hL : intervalInd a b i.val - intervalInd a b (i.val - 1) =
      (if i = a then (1 : ℝ) else 0) - if (i.val : ℤ) = b.val + 1 then 1 else 0 := by
    dsimp [intervalInd]
    rw [intervalInd_diff_left hab' i.val]
    have hieq : ((i.val : ℤ) = a.val) ↔ i = a :=
      ⟨fun h ↦ Fin.ext (Int.ofNat.inj h), fun h ↦ h ▸ rfl⟩
    simp [hieq]
  have hR : intervalInd a b j.val - intervalInd a b (j.val + 1) =
      (if j = b then (1 : ℝ) else 0) - if (j.val : ℤ) = a.val - 1 then 1 else 0 := by
    dsimp [intervalInd]
    rw [intervalInd_diff_right hab' j.val]
    have hjeq : ((j.val : ℤ) = b.val) ↔ j = b :=
      ⟨fun h ↦ Fin.ext (Int.ofNat.inj h), fun h ↦ h ▸ rfl⟩
    simp [hjeq]
  rw [hfac, hL, hR]
  by_cases hi1 : i = a <;> by_cases hi2 : (i.val : ℤ) = b.val + 1 <;>
    by_cases hj1 : j = b <;> by_cases hj2 : (j.val : ℤ) = a.val - 1 <;>
    first
    | (exfalso; have := congrArg Fin.val hi1; omega)
    | (exfalso; have := congrArg Fin.val hj1; omega)
    | (exfalso; omega)
    | simp [hi1, hi2, hj1, hj2]
  · have hne1 : ¬ (a.val : ℤ) = b.val + 1 := by omega
    have hne2 : ¬ (b.val : ℤ) = a.val - 1 := by omega
    simp [hne1, hne2]

private def upperPairs (d : ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun p ↦ p.1 ≤ p.2

private def partitionBlocks {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    Finset (Fin d × Fin d) :=
  (upperPairs d).filter fun p ↦
    HoffmanMajorization.blockStart S p.1 = p.1 ∧ HoffmanMajorization.blockEnd S p.1 = p.2

private lemma mem_partitionBlocks_iff {d : ℕ} {S : HoffmanMajorization.ConsecutivePartition d}
    {p : Fin d × Fin d} :
    p ∈ partitionBlocks S ↔
      HoffmanMajorization.blockStart S p.1 = p.1 ∧ HoffmanMajorization.blockEnd S p.1 = p.2 := by
  simp only [partitionBlocks, upperPairs, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨h1, h2⟩
  rw [← h1, ← h2]
  exact HoffmanMajorization.blockStart_le_blockEnd S p.1

private lemma unique_partitionBlocks_containing {d : ℕ}
    (S : HoffmanMajorization.ConsecutivePartition d) (i : Fin d) :
    (partitionBlocks S).filter (fun p ↦ p.1 ≤ i ∧ i ≤ p.2) =
      {(HoffmanMajorization.blockStart S i, HoffmanMajorization.blockEnd S i)} := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_partitionBlocks_iff, mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨⟨ha, hb⟩, hai, hib⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hi_mem : i ∈ HoffmanMajorization.blockOf S a := by
      rw [HoffmanMajorization.blockOf_eq_Icc, ha, hb]
      exact mem_Icc.mpr ⟨hai, hib⟩
    have hsame : HoffmanMajorization.sameBlock S a i :=
      HoffmanMajorization.mem_blockOf_iff.mp hi_mem
    exact ⟨ha.symm.trans (HoffmanMajorization.blockStart_eq_of_sameBlock hsame),
      hb.symm.trans (HoffmanMajorization.blockEnd_eq_of_sameBlock hsame)⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨⟨HoffmanMajorization.blockStart_blockStart S i,
      HoffmanMajorization.blockEnd_blockStart S i⟩,
      HoffmanMajorization.blockStart_le_self S i, HoffmanMajorization.self_le_blockEnd S i⟩

private lemma blockAvgMatrix_eq_sum_partitionBlocks {d : ℕ}
    (S : HoffmanMajorization.ConsecutivePartition d) :
    blockAvgMatrix S = ∑ p ∈ partitionBlocks S, normIntervalMat p.1 p.2 := by
  ext i j
  simp only [Matrix.sum_apply]
  have hsplit : ∀ p : Fin d × Fin d,
      (normIntervalMat p.1 p.2 i j) =
        if p.1 ≤ i ∧ i ≤ p.2 then
          if p.1 ≤ j ∧ j ≤ p.2 then ((p.2.val + 1 - p.1.val : ℕ) : ℝ)⁻¹ else 0
        else 0 := fun p ↦ by
    dsimp only [normIntervalMat, intervalMat]
    rw [Matrix.smul_apply, smul_eq_mul, of_apply]
    by_cases hi : p.1 ≤ i ∧ i ≤ p.2 <;> by_cases hj : p.1 ≤ j ∧ j ≤ p.2 <;>
      simp [hi, hj]
  rw [sum_congr rfl fun p _ ↦ hsplit p, ← sum_filter, unique_partitionBlocks_containing S i,
    sum_singleton, blockAvgMatrix_apply]
  have hmem : (HoffmanMajorization.blockStart S i ≤ j ∧ j ≤ HoffmanMajorization.blockEnd S i) ↔
      HoffmanMajorization.sameBlock S i j := by
    rw [← mem_Icc, ← HoffmanMajorization.blockOf_eq_Icc, HoffmanMajorization.mem_blockOf_iff]
  by_cases h : HoffmanMajorization.sameBlock S i j
  · simp [h, hmem.mpr h, HoffmanMajorization.card_blockOf_eq]
  · simp [h, show ¬(HoffmanMajorization.blockStart S i ≤ j ∧
      j ≤ HoffmanMajorization.blockEnd S i) from fun hj ↦ h (hmem.mp hj)]

/-- Every consecutive block-averaging matrix `Matrix.blockAvgMatrix S` is a Hoffman matrix. -/
theorem isHoffman_blockAvgMatrix {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    (blockAvgMatrix S).IsHoffman := by
  rw [isHoffman_iff]
  refine ⟨blockAvgMatrix_isSymm S, blockAvgMatrix_sum_row S, fun i j hij ↦ ?_⟩
  suffices h : 0 ≤ rectDiff (blockAvgMatrix S) i j by dsimp [rectDiff] at h; linarith
  rw [blockAvgMatrix_eq_sum_partitionBlocks S, rectDiff_sum]
  refine sum_nonneg fun p hp ↦ ?_
  have hab : p.1 ≤ p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
  rw [normIntervalMat, rectDiff_smul, rectDiff_intervalMat hab hij]
  split_ifs <;> positivity

/-- The `d × d` identity matrix `1` is a Hoffman matrix. -/
theorem isHoffman_one (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).IsHoffman := by
  rw [← blockAvgMatrix_univ d]
  exact isHoffman_blockAvgMatrix Finset.univ

private lemma sum_row_normIntervalMat {d : ℕ} {a b : Fin d} (hab : a ≤ b) (i : Fin d) :
    ∑ j : Fin d, normIntervalMat a b i j = if a ≤ i ∧ i ≤ b then 1 else 0 := by
  by_cases hi : a ≤ i ∧ i ≤ b
  · have hsimp : ∀ j : Fin d, normIntervalMat a b i j =
        if j ∈ Icc a b then ((b.val + 1 - a.val : ℕ) : ℝ)⁻¹ else 0 := fun j ↦ by
      dsimp only [normIntervalMat, intervalMat]
      rw [Matrix.smul_apply, smul_eq_mul, of_apply]
      by_cases hj : a ≤ j ∧ j ≤ b
      · have hj' : j ∈ Icc a b := mem_Icc.mpr hj
        simp [hi.1, hi.2, hj.1, hj.2, hj']
      · have hj' : j ∉ Icc a b := fun h ↦ hj (mem_Icc.mp h)
        simp [hi.1, hi.2, hj, hj']
    rw [sum_congr rfl (fun j _ ↦ hsimp j), ← sum_filter]
    have hfilt : (univ.filter fun j : Fin d ↦ j ∈ Icc a b) = Icc a b := by ext j; simp
    rw [hfilt, sum_const, Fin.card_Icc, nsmul_eq_mul]; simp only [hi]
    have hpos : 0 < b.val + 1 - a.val := by have := Fin.le_def.mp hab; omega
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  · have h0 : ∀ j : Fin d, normIntervalMat a b i j = 0 := fun j ↦ by
      dsimp only [normIntervalMat, intervalMat]
      rw [Matrix.smul_apply, smul_eq_mul, of_apply]
      have hnot : ¬ (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b) := fun h ↦ hi ⟨h.1, h.2.1⟩
      simp [hnot]
    rw [sum_eq_zero (fun j _ ↦ h0 j)]; simp [hi]

private lemma eq_of_Icc_eq_Icc {d : ℕ} {a₁ b₁ a₂ b₂ : Fin d} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (h : Icc a₁ b₁ = Icc a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁ : a₁ ∈ Icc a₂ b₂ := h ▸ mem_Icc.mpr ⟨le_rfl, h₁⟩
  have hb₁ : b₁ ∈ Icc a₂ b₂ := h ▸ mem_Icc.mpr ⟨h₁, le_rfl⟩
  have ha₂ : a₂ ∈ Icc a₁ b₁ := h.symm ▸ mem_Icc.mpr ⟨le_rfl, h₂⟩
  have hb₂ : b₂ ∈ Icc a₁ b₁ := h.symm ▸ mem_Icc.mpr ⟨h₂, le_rfl⟩
  exact ⟨le_antisymm (mem_Icc.mp ha₂).1 (mem_Icc.mp ha₁).1,
    le_antisymm (mem_Icc.mp hb₁).2 (mem_Icc.mp hb₂).2⟩

private lemma blockOf_tail_cut {d : ℕ} {a b : Fin d} (hab : a ≤ b) (hb : b.val = d - 1) :
    let S : HoffmanMajorization.ConsecutivePartition d :=
      if h0 : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅
    (∀ h0 : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin (d - 1)) ∈ S) ∧
      (∀ c ∈ S, a.val ≤ c.val + 1) ∧
      ∀ i : Fin d, a ≤ i → HoffmanMajorization.blockOf S i = Icc a b := by
  intro S
  refine ⟨fun h0 ↦ by simp [S, h0], fun c hc ↦ ?_, fun i hai ↦ ?_⟩
  · dsimp [S] at hc
    split_ifs at hc with h0
    · simp only [mem_singleton] at hc
      have hcval : c.val = a.val - 1 := by simp [hc]
      omega
    · simp at hc
  · ext j
    simp only [HoffmanMajorization.mem_blockOf_iff, mem_Icc]
    refine ⟨fun hij ↦ ⟨?_, Fin.le_def.mpr (by omega)⟩, fun ⟨haj, _⟩ ↦ ?_⟩
    · by_contra! hja
      have h0 : 0 < a.val := by have := Fin.lt_def.mp hja; omega
      let c₀ : Fin (d - 1) := ⟨a.val - 1, by omega⟩
      have hc₀ : c₀ ∈ S := by simp [S, h0, c₀]
      have hai' := Fin.le_def.mp hai
      have hja' := Fin.lt_def.mp hja
      have hc₀val : c₀.val = a.val - 1 := rfl
      exact HoffmanMajorization.sameBlock_iff.mp hij c₀ (by omega) (by omega) hc₀
    · rw [HoffmanMajorization.sameBlock_iff]
      intro c hmin _ hc
      dsimp [S] at hc
      split_ifs at hc with h0
      · simp only [mem_singleton] at hc
        have hcval : c.val = a.val - 1 := by simp [hc]
        have hai' := Fin.le_def.mp hai
        have haj' := Fin.le_def.mp haj
        omega
      · simp at hc

private lemma blockOf_insert_cut {d : ℕ} {a b : Fin d} (hab : a ≤ b) (hb : b.val < d - 1)
    {S' : HoffmanMajorization.ConsecutivePartition d}
    (hb_mem : (⟨b.val, hb⟩ : Fin (d - 1)) ∈ S') (hS'_ge : ∀ c ∈ S', b.val ≤ c.val) :
    let S : HoffmanMajorization.ConsecutivePartition d :=
      if h0 : 0 < a.val then insert ⟨a.val - 1, by omega⟩ S' else S'
    (∀ h0 : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin (d - 1)) ∈ S) ∧
      (∀ c ∈ S, a.val ≤ c.val + 1) ∧
      (∀ i ∈ Icc a b, HoffmanMajorization.blockOf S i = Icc a b) ∧
      (∀ i : Fin d, b < i →
        HoffmanMajorization.blockOf S i = HoffmanMajorization.blockOf S' i) := by
  intro S
  have hb_in_S : (⟨b.val, hb⟩ : Fin (d - 1)) ∈ S := by
    dsimp [S]; split_ifs <;> simp [hb_mem]
  have hab' := Fin.le_def.mp hab
  refine ⟨fun h0 ↦ by simp [S, h0], fun c hc ↦ ?_, fun i hi ↦ ?_, fun i hbi ↦ ?_⟩
  · dsimp [S] at hc
    split_ifs at hc with h0
    · rcases mem_insert.mp hc with rfl | hc'
      · change a.val ≤ (a.val - 1) + 1; omega
      · have := hS'_ge c hc'; omega
    · have := hS'_ge c hc; omega
  · rcases mem_Icc.mp hi with ⟨hai, hib⟩
    have hai' := Fin.le_def.mp hai
    have hib' := Fin.le_def.mp hib
    ext j
    simp only [HoffmanMajorization.mem_blockOf_iff, mem_Icc]
    refine ⟨fun hij ↦ ⟨?_, ?_⟩, fun ⟨haj, hjb⟩ ↦ ?_⟩
    · by_contra! hja
      have hja' := Fin.lt_def.mp hja
      have h0 : 0 < a.val := by omega
      let c₀ : Fin (d - 1) := ⟨a.val - 1, by omega⟩
      have hc₀ : c₀ ∈ S := by simp [S, h0, c₀]
      have hc₀val : c₀.val = a.val - 1 := rfl
      exact HoffmanMajorization.sameBlock_iff.mp hij c₀ (by omega) (by omega) hc₀
    · by_contra! hbj
      have hbj' := Fin.lt_def.mp hbj
      let c_b : Fin (d - 1) := ⟨b.val, hb⟩
      have hcb_val : c_b.val = b.val := rfl
      exact HoffmanMajorization.sameBlock_iff.mp hij c_b (by omega) (by omega) hb_in_S
    · rw [HoffmanMajorization.sameBlock_iff]
      intro c hmin hmax hc
      have haj' := Fin.le_def.mp haj
      have hjb' := Fin.le_def.mp hjb
      dsimp [S] at hc
      split_ifs at hc with h0
      · rcases mem_insert.mp hc with hc_eq | hc'
        · have hcval : c.val = a.val - 1 := by simp [hc_eq]
          omega
        · have := hS'_ge c hc'; omega
      · have := hS'_ge c hc; omega
  · have hbi' := Fin.lt_def.mp hbi
    ext j
    simp only [HoffmanMajorization.mem_blockOf_iff]
    rcases le_or_gt j b with hjb | hbj
    · have hjb' := Fin.le_def.mp hjb
      let c_b : Fin (d - 1) := ⟨b.val, hb⟩
      have hcb_val : c_b.val = b.val := rfl
      have h1 : ¬ HoffmanMajorization.sameBlock S i j := fun h ↦
        HoffmanMajorization.sameBlock_iff.mp h c_b (by omega) (by omega) hb_in_S
      have h2 : ¬ HoffmanMajorization.sameBlock S' i j := fun h ↦
        HoffmanMajorization.sameBlock_iff.mp h c_b (by omega) (by omega) hb_mem
      simp [h1, h2]
    · have hbj' := Fin.lt_def.mp hbj
      simp only [HoffmanMajorization.sameBlock_iff]
      refine forall_congr' fun c ↦ imp_congr_right fun hmin ↦ imp_congr_right fun _ ↦ not_congr ?_
      dsimp [S]
      split_ifs with h0
      · simp only [mem_insert, Fin.ext_iff]
        have hlt_min : b.val < min i.val j.val := lt_min hbi' hbj'
        have hneq : c.val ≠ a.val - 1 := by omega
        exact ⟨fun h ↦ h.resolve_left hneq, Or.inr⟩
      · rfl

private lemma flow_conservation_step {d : ℕ} {w : Fin d × Fin d → ℝ} {lam : ℝ}
    (hw0 : ∀ p ∈ upperPairs d, 0 ≤ w p)
    (hcover : ∀ i : Fin d, (∑ p ∈ upperPairs d with p.1 ≤ i ∧ i ≤ p.2, w p) = lam)
    {a b : Fin d} (hab : a ≤ b) (hwb : 0 < w (a, b)) (hb : b.val < d - 1) :
    let a' : Fin d := ⟨b.val + 1, by omega⟩
    ∃ b' : Fin d, a' ≤ b' ∧ 0 < w (a', b') := by
  intro a'
  let A := (upperPairs d).filter fun p ↦ p.1 ≤ b ∧ b ≤ p.2
  let B := (upperPairs d).filter fun p ↦ p.1 ≤ a' ∧ a' ≤ p.2
  have hA : ∑ p ∈ A, w p = ∑ p ∈ A \ B, w p + ∑ p ∈ A ∩ B, w p := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have hB : ∑ p ∈ B, w p = ∑ p ∈ B \ A, w p + ∑ p ∈ A ∩ B, w p := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
  have heq : ∑ p ∈ A \ B, w p = ∑ p ∈ B \ A, w p := by
    have hcA : ∑ p ∈ A, w p = lam := hcover b
    have hcB : ∑ p ∈ B, w p = lam := hcover a'
    linarith
  have hmemAB : (a, b) ∈ A \ B := by
    simp only [A, B, upperPairs, mem_sdiff, mem_filter, mem_univ, true_and, Fin.le_def, a']
    have := Fin.le_def.mp hab
    omega
  have hposA : 0 < ∑ p ∈ A \ B, w p :=
    lt_of_lt_of_le hwb
      (single_le_sum (fun p hp ↦ hw0 p (mem_filter.mp (mem_sdiff.mp hp).1).1) hmemAB)
  rw [heq] at hposA
  have hpos_ex : ∃ p ∈ B \ A, 0 < w p := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ p ∈ B \ A, w p ≤ 0 := sum_nonpos hle
    linarith
  obtain ⟨p, hp, hwp⟩ := hpos_ex
  have hpB := (mem_sdiff.mp hp).1
  have hpnotA := (mem_sdiff.mp hp).2
  have hp_eq : p.1 = a' := by
    simp only [A, B, upperPairs, mem_filter, mem_univ, true_and, Fin.le_def, a'] at hpB hpnotA
    have ha'val : a'.val = b.val + 1 := rfl
    exact Fin.ext (by omega)
  exact ⟨p.2, hp_eq ▸ (mem_filter.mp hpB).2.2, hp_eq ▸ hwp⟩

private lemma exists_positive_partition_from {d : ℕ} {w : Fin d × Fin d → ℝ} {lam : ℝ}
    (hw0 : ∀ p ∈ upperPairs d, 0 ≤ w p)
    (hcover : ∀ i : Fin d, (∑ p ∈ upperPairs d with p.1 ≤ i ∧ i ≤ p.2, w p) = lam) :
    ∀ k : ℕ, ∀ a : Fin d, d - a.val = k → (∃ b : Fin d, a ≤ b ∧ 0 < w (a, b)) →
      ∃ S : HoffmanMajorization.ConsecutivePartition d,
        (∀ h0 : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin (d - 1)) ∈ S) ∧
        (∀ c ∈ S, a.val ≤ c.val + 1) ∧
        (∀ p ∈ partitionBlocks S, a ≤ p.1 → 0 < w p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk ⟨b, hab, hwb⟩
    by_cases hb : b.val = d - 1
    · obtain ⟨hc1, hc2, hblk⟩ := blockOf_tail_cut hab hb
      let S : HoffmanMajorization.ConsecutivePartition d :=
        if h0 : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅
      refine ⟨S, hc1, hc2, fun p hp hap ↦ ?_⟩
      rcases mem_partitionBlocks_iff.mp hp with ⟨hp1, hp2⟩
      have hIcc : Icc (HoffmanMajorization.blockStart S p.1)
          (HoffmanMajorization.blockEnd S p.1) = Icc a b := by
        rw [← HoffmanMajorization.blockOf_eq_Icc, hblk p.1 hap]
      rcases eq_of_Icc_eq_Icc (HoffmanMajorization.blockStart_le_blockEnd S p.1) hab hIcc
        with ⟨ha_eq, hb_eq⟩
      have hp_eq : p = (a, b) := Prod.ext (hp1.symm.trans ha_eq) (hp2.symm.trans hb_eq)
      rwa [hp_eq]
    · have hb_lt : b.val < d - 1 := by omega
      let a' : Fin d := ⟨b.val + 1, by omega⟩
      have hk' : d - a'.val < k := by
        have := Fin.le_def.mp hab; dsimp [a']; omega
      obtain ⟨S', hS'1, hS'2, hS'pos⟩ :=
        ih (d - a'.val) hk' a' rfl (flow_conservation_step hw0 hcover hab hwb hb_lt)
      have hb_mem : (⟨b.val, hb_lt⟩ : Fin (d - 1)) ∈ S' := by
        simpa [a'] using hS'1 (by dsimp [a']; omega)
      have hS'_ge : ∀ c ∈ S', b.val ≤ c.val := fun c hc ↦ by
        have := hS'2 c hc; dsimp [a'] at this; omega
      obtain ⟨hc1, hc2, hleft, hright⟩ := blockOf_insert_cut hab hb_lt hb_mem hS'_ge
      let S : HoffmanMajorization.ConsecutivePartition d :=
        if h0 : 0 < a.val then insert ⟨a.val - 1, by omega⟩ S' else S'
      refine ⟨S, hc1, hc2, fun p hp hap ↦ ?_⟩
      rcases mem_partitionBlocks_iff.mp hp with ⟨hp1, hp2⟩
      rcases le_or_gt p.1 b with hpb | hbp
      · have hIcc : Icc (HoffmanMajorization.blockStart S p.1)
            (HoffmanMajorization.blockEnd S p.1) = Icc a b := by
          rw [← HoffmanMajorization.blockOf_eq_Icc, hleft p.1 (mem_Icc.mpr ⟨hap, hpb⟩)]
        rcases eq_of_Icc_eq_Icc (HoffmanMajorization.blockStart_le_blockEnd S p.1) hab hIcc
          with ⟨ha_eq, hb_eq⟩
        have hp_eq : p = (a, b) := Prod.ext (hp1.symm.trans ha_eq) (hp2.symm.trans hb_eq)
        rwa [hp_eq]
      · have hIcc : Icc (HoffmanMajorization.blockStart S p.1)
            (HoffmanMajorization.blockEnd S p.1) =
            Icc (HoffmanMajorization.blockStart S' p.1)
              (HoffmanMajorization.blockEnd S' p.1) := by
          rw [← HoffmanMajorization.blockOf_eq_Icc, hright p.1 hbp,
            HoffmanMajorization.blockOf_eq_Icc]
        rcases eq_of_Icc_eq_Icc (HoffmanMajorization.blockStart_le_blockEnd S p.1)
          (HoffmanMajorization.blockStart_le_blockEnd S' p.1) hIcc with ⟨ha_eq, hb_eq⟩
        have hpS' : p ∈ partitionBlocks S' :=
          mem_partitionBlocks_iff.mpr ⟨ha_eq.symm.trans hp1, hb_eq.symm.trans hp2⟩
        have ha'p : a' ≤ p.1 := by
          have hbp' := Fin.lt_def.mp hbp
          exact Fin.le_def.mpr (by dsimp [a']; omega)
        exact hS'pos p hpS' ha'p

private lemma exists_conic_blockAvgMatrix {d : ℕ} (hd : 0 < d) :
    ∀ (n : ℕ) (w : Fin d × Fin d → ℝ) (lam : ℝ),
      ((upperPairs d).filter fun p ↦ 0 < w p).card = n →
      (∀ p ∈ upperPairs d, 0 ≤ w p) →
      (∀ i : Fin d, (∑ p ∈ upperPairs d with p.1 ≤ i ∧ i ≤ p.2, w p) = lam) →
      ∃ α : HoffmanMajorization.ConsecutivePartition d → ℝ,
        (∀ S, 0 ≤ α S) ∧ ∑ S, α S = lam ∧
          ∑ p ∈ upperPairs d, w p • normIntervalMat p.1 p.2 =
            ∑ S, α S • blockAvgMatrix S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w lam hn hw0 hcover
    by_cases hne : ((upperPairs d).filter fun p ↦ 0 < w p).Nonempty
    · obtain ⟨p_pos, hp_pos⟩ := hne
      have hlam_pos : 0 < lam := by
        have hp_up := (mem_filter.mp hp_pos).1
        have hp_w := (mem_filter.mp hp_pos).2
        have hab : p_pos.1 ≤ p_pos.2 := (mem_filter.mp hp_up).2
        rw [← hcover p_pos.1]
        exact lt_of_lt_of_le hp_w
          (single_le_sum (fun q hq ↦ hw0 q (mem_filter.mp hq).1)
            (mem_filter.mpr ⟨hp_up, le_rfl, hab⟩))
      let i₀ : Fin d := ⟨0, hd⟩
      have hex0 : ∃ b : Fin d, i₀ ≤ b ∧ 0 < w (i₀, b) := by
        have hsum0 : 0 < ∑ p ∈ upperPairs d with p.1 ≤ i₀ ∧ i₀ ≤ p.2, w p := by
          rw [hcover i₀]; exact hlam_pos
        have hpos_ex : ∃ p ∈ (upperPairs d).filter (fun p ↦ p.1 ≤ i₀ ∧ i₀ ≤ p.2), 0 < w p := by
          by_contra hle
          push Not at hle
          have hsum0' : ∑ p ∈ upperPairs d with p.1 ≤ i₀ ∧ i₀ ≤ p.2, w p ≤ 0 := sum_nonpos hle
          linarith
        obtain ⟨p, hp, hwp⟩ := hpos_ex
        have hp1 : p.1 = i₀ := le_antisymm (mem_filter.mp hp).2.1 (Fin.le_def.mpr (Nat.zero_le _))
        exact ⟨p.2, hp1 ▸ (mem_filter.mp hp).2.2, hp1 ▸ hwp⟩
      obtain ⟨S, _, _, hSpos⟩ :=
        exists_positive_partition_from hw0 hcover (d - i₀.val) i₀ rfl hex0
      have hS_ne : (partitionBlocks S).Nonempty :=
        ⟨(HoffmanMajorization.blockStart S i₀, HoffmanMajorization.blockEnd S i₀),
          mem_partitionBlocks_iff.mpr
            ⟨HoffmanMajorization.blockStart_blockStart S i₀,
              HoffmanMajorization.blockEnd_blockStart S i₀⟩⟩
      let μ : ℝ := ((partitionBlocks S).image w).min' (hS_ne.image w)
      obtain ⟨p₀, hp₀S, hp₀μ⟩ := mem_image.mp (min'_mem ((partitionBlocks S).image w) _)
      have hμ_pos : 0 < μ := by
        have hp₀_pos : 0 < w p₀ := hSpos p₀ hp₀S (Fin.le_def.mpr (Nat.zero_le _))
        linarith
      have hμ_le : ∀ p ∈ partitionBlocks S, μ ≤ w p :=
        fun p hp ↦ min'_le _ _ (mem_image_of_mem w hp)
      let w' : Fin d × Fin d → ℝ := fun p ↦ if p ∈ partitionBlocks S then w p - μ else w p
      have hw'0 : ∀ p ∈ upperPairs d, 0 ≤ w' p := fun p hp ↦ by
        dsimp [w']
        split_ifs with hpS
        · exact sub_nonneg.mpr (hμ_le p hpS)
        · exact hw0 p hp
      have hcover' : ∀ i : Fin d,
          (∑ p ∈ upperPairs d with p.1 ≤ i ∧ i ≤ p.2, w' p) = lam - μ := fun i ↦ by
        have hsub : ∀ p : Fin d × Fin d,
            w' p = w p - if p ∈ partitionBlocks S then μ else 0 := fun p ↦ by
          dsimp [w']; split_ifs <;> ring
        simp_rw [hsub, sum_sub_distrib, hcover i, ← sum_filter]
        have hfilt : ((upperPairs d).filter (fun p ↦ p.1 ≤ i ∧ i ≤ p.2)).filter
            (fun p ↦ p ∈ partitionBlocks S) =
            (partitionBlocks S).filter (fun p ↦ p.1 ≤ i ∧ i ≤ p.2) := by
          ext p
          simp only [mem_filter, partitionBlocks]
          tauto
        rw [hfilt, unique_partitionBlocks_containing S i, sum_singleton]
      have hcard_lt : ((upperPairs d).filter fun p ↦ 0 < w' p).card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [mem_filter] at hp ⊢
          refine ⟨hp.1, lt_of_lt_of_le hp.2 ?_⟩
          dsimp [w']; split_ifs <;> linarith
        · have hp₀_in : p₀ ∈ (upperPairs d).filter (fun p ↦ 0 < w p) :=
            mem_filter.mpr ⟨(mem_filter.mp hp₀S).1, by linarith⟩
          have hp₀_w' := (mem_filter.mp (hsub hp₀_in)).2
          simp only [w', hp₀S, ↓reduceIte] at hp₀_w'
          linarith
      obtain ⟨α', hα'0, hα'sum, hα'mat⟩ :=
        ih _ hcard_lt w' (lam - μ) rfl hw'0 hcover'
      classical
      let α : HoffmanMajorization.ConsecutivePartition d → ℝ :=
        fun T ↦ α' T + if T = S then μ else 0
      refine ⟨α, fun T ↦ ?_, ?_, ?_⟩
      · dsimp [α]; split_ifs <;> linarith [hα'0 T]
      · simp only [α, sum_add_distrib, hα'sum, sum_ite_eq', mem_univ, ↓reduceIte]
        ring
      · have hmat : ∑ p ∈ upperPairs d, w p • normIntervalMat p.1 p.2 =
            ∑ p ∈ upperPairs d, w' p • normIntervalMat p.1 p.2 +
              μ • ∑ p ∈ partitionBlocks S, normIntervalMat p.1 p.2 := by
          have hterm : ∀ p ∈ upperPairs d, w p • normIntervalMat p.1 p.2 =
              w' p • normIntervalMat p.1 p.2 +
                (if p ∈ partitionBlocks S then μ else 0) • normIntervalMat p.1 p.2 := by
            intro p _; dsimp [w']; split_ifs <;> simp [sub_smul]
          rw [sum_congr rfl hterm, sum_add_distrib, smul_sum]
          congr 1
          have hite : ∀ p ∈ upperPairs d,
              (if p ∈ partitionBlocks S then μ else 0) • normIntervalMat p.1 p.2 =
                if p ∈ partitionBlocks S then μ • normIntervalMat p.1 p.2 else 0 := by
            intro p _; split_ifs <;> simp
          rw [sum_congr rfl hite, ← sum_filter]
          have hfilt : (upperPairs d).filter (fun p ↦ p ∈ partitionBlocks S) =
              partitionBlocks S := by
            ext p; simp only [mem_filter, partitionBlocks]; tauto
          rw [hfilt]
        rw [hmat, hα'mat, ← blockAvgMatrix_eq_sum_partitionBlocks S]
        simp only [α, add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_eq', mem_univ,
          ↓reduceIte]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hw_zero : ∀ p ∈ upperPairs d, w p = 0 := fun p hp ↦ by
        have hnot : p ∉ (upperPairs d).filter (fun q ↦ 0 < w q) := by rw [hne]; simp
        have hle : w p ≤ 0 := le_of_not_gt fun hpos ↦ hnot (mem_filter.mpr ⟨hp, hpos⟩)
        exact le_antisymm hle (hw0 p hp)
      have hlam0 : lam = 0 := by
        rw [← hcover ⟨0, hd⟩]
        exact sum_eq_zero fun p hp ↦ hw_zero p (mem_filter.mp hp).1
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [hlam0], ?_⟩
      rw [sum_eq_zero (fun p hp ↦ by rw [hw_zero p hp, zero_smul])]
      simp

/-- **Hoffman's convex-hull decomposition (explicit convex-combination form):** every `d × d`
Hoffman matrix is a convex combination of the consecutive block-averaging matrices
`Matrix.blockAvgMatrix S`. -/
theorem IsHoffman.exists_convexComb_blockAvgMatrix {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHoffman) :
    ∃ α : HoffmanMajorization.ConsecutivePartition d → ℝ,
      (∀ S, 0 ≤ α S) ∧ ∑ S, α S = 1 ∧ R = ∑ S, α S • blockAvgMatrix S := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, Subsingleton.elim _ _⟩
    have hcard : (univ : Finset (HoffmanMajorization.ConsecutivePartition 0)).card = 1 := by
      rw [card_univ, HoffmanMajorization.card_consecutivePartition]; rfl
    simp [hcard]
  · let w₀ : Fin d × Fin d → ℝ :=
      fun p ↦ ((p.2.val + 1 - p.1.val : ℕ) : ℝ) * rectDiff R p.1 p.2
    have hw₀ : ∀ p ∈ upperPairs d, 0 ≤ w₀ p := fun p hp ↦ by
      have hab : p.1 ≤ p.2 := (mem_filter.mp hp).2
      have hrect := (isHoffman_iff.mp hR).2.2 p.1 p.2 hab
      refine mul_nonneg (by positivity) ?_
      dsimp [rectDiff]; linarith
    have hR_eq : R = ∑ p ∈ upperPairs d, w₀ p • normIntervalMat p.1 p.2 := by
      let M := ∑ p ∈ upperPairs d, w₀ p • normIntervalMat p.1 p.2
      have hMsym : M.IsSymm := by
        ext i j
        simp only [M, transpose_apply, Matrix.sum_apply]
        exact sum_congr rfl fun p _ ↦ by
          rw [Matrix.smul_apply, Matrix.smul_apply, (isSymm_normIntervalMat _ _).apply i j]
      have hdiff : ∀ i j : Fin d, i ≤ j → rectDiff (R - M) i j = 0 := fun i j hij ↦ by
        rw [rectDiff_sub]
        dsimp only [M]
        rw [rectDiff_sum]
        have hterm : ∀ p ∈ upperPairs d,
            rectDiff (w₀ p • normIntervalMat p.1 p.2) i j =
              if p = (i, j) then rectDiff R i j else 0 := fun p hp ↦ by
          have hab : p.1 ≤ p.2 := (mem_filter.mp hp).2
          rw [normIntervalMat, smul_smul, rectDiff_smul, rectDiff_intervalMat hab hij]
          by_cases heq : i = p.1 ∧ j = p.2
          · rcases heq with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, mul_one, w₀]
            have hpos : 0 < p.2.val + 1 - p.1.val := by
              have := Fin.le_def.mp hab; omega
            rw [mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
          · have hpne : p ≠ (i, j) := fun h ↦ heq ⟨congr_arg Prod.fst h.symm,
              congr_arg Prod.snd h.symm⟩
            simp [heq, hpne]
        rw [sum_congr rfl hterm, ← sum_filter]
        have hfilt : (upperPairs d).filter (fun p ↦ p = (i, j)) = {(i, j)} := by
          ext p
          simp only [upperPairs, mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hij, h⟩⟩
        rw [hfilt, sum_singleton, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_isSymm_of_rectDiff_eq_zero (hR.isSymm.sub hMsym) hdiff)
    have hcover : ∀ i : Fin d,
        (∑ p ∈ upperPairs d with p.1 ≤ i ∧ i ≤ p.2, w₀ p) = 1 := fun i ↦ by
      have hrow' : ∑ j : Fin d, R i j = 1 := hR.sum_row i
      conv_lhs at hrow' => rw [hR_eq]
      simp_rw [Matrix.sum_apply] at hrow'
      rw [sum_comm] at hrow'
      have hinner : ∀ p ∈ upperPairs d, ∑ j : Fin d, (w₀ p • normIntervalMat p.1 p.2) i j =
          if p.1 ≤ i ∧ i ≤ p.2 then w₀ p else 0 := fun p hp ↦ by
        simp_rw [Matrix.smul_apply, smul_eq_mul, ← mul_sum,
          sum_row_normIntervalMat (mem_filter.mp hp).2 i, mul_ite, mul_one, mul_zero]
      rw [sum_congr rfl hinner, ← sum_filter] at hrow'
      exact hrow'
    obtain ⟨α, hα0, hα1, hαmat⟩ := exists_conic_blockAvgMatrix hd _ w₀ 1 rfl hw₀ hcover
    exact ⟨α, hα0, hα1, hR_eq.trans hαmat⟩

/-- **Hoffman's convex-hull theorem (Hoffman 1969):** the set of `d × d` Hoffman matrices equals
the convex hull of the `2 ^ (d - 1)` consecutive block-averaging matrices `Matrix.blockAvgMatrix S`.
-/
theorem setOf_isHoffman_eq_convexHull_blockAvgMatrix (d : ℕ) :
    {R : Matrix (Fin d) (Fin d) ℝ | R.IsHoffman} =
      convexHull ℝ (Set.range (blockAvgMatrix (d := d))) := by
  refine Set.Subset.antisymm (fun R hR ↦ ?_)
    (convexHull_min (by rintro _ ⟨S, rfl⟩; exact isHoffman_blockAvgMatrix S)
      (convex_setOf_isHoffman d))
  obtain ⟨α, hα0, hα1, hR_eq⟩ := IsHoffman.exists_convexComb_blockAvgMatrix hR
  exact mem_convexHull_of_exists_fintype α blockAvgMatrix hα0 hα1
    (fun S ↦ Set.mem_range_self S) hR_eq.symm

/-- Multiplying an antitone vector by a Hoffman matrix preserves antitonicity. -/
theorem IsHoffman.mulVec_antitone {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    {y : Fin d → ℝ} (hy : Antitone y) : Antitone (R *ᵥ y) := by
  obtain ⟨α, hα0, _, rfl⟩ := hR.exists_convexComb_blockAvgMatrix
  intro i j hij
  have hmv : (∑ S, α S • blockAvgMatrix S) *ᵥ y = ∑ S, α S • (blockAvgMatrix S *ᵥ y) := by
    ext k
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [hmv]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_le_sum fun S _ ↦
    mul_le_mul_of_nonneg_left (blockAvgMatrix_mulVec_antitone S hy hij) (hα0 S)

/-- Every Hoffman matrix maps `HoffmanMajorization.NonincreasingSimplex d` into itself. -/
theorem IsHoffman.mulVec_mem_nonincreasingSimplex {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHoffman) {p : Fin d → ℝ} (hp : p ∈ HoffmanMajorization.NonincreasingSimplex d) :
    R *ᵥ p ∈ HoffmanMajorization.NonincreasingSimplex d := by
  obtain ⟨α, hα0, hα1, rfl⟩ := hR.exists_convexComb_blockAvgMatrix
  have hmv : (∑ S, α S • blockAvgMatrix S) *ᵥ p = ∑ S, α S • (blockAvgMatrix S *ᵥ p) := by
    ext k
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [hmv]
  exact (HoffmanMajorization.convex_nonincreasingSimplex d).sum_mem (fun S _ ↦ hα0 S) hα1
    fun S _ ↦ blockAvgMatrix_mulVec_mem_nonincreasingSimplex S hp

/-- For every Hoffman matrix `R` and every vector `y : Fin d → ℝ`, `R *ᵥ y` is majorized by `y`. -/
theorem IsHoffman.mulVec_majorizedBy {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHoffman)
    (y : Fin d → ℝ) : TauCeti.MajorizedBy (R *ᵥ y) y :=
  TauCeti.majorizedBy_iff_exists_doublyStochastic.mpr ⟨R, hR.mem_doublyStochastic, rfl⟩

/-! ### 2. Sorted majorization via Hoffman matrices and `Fin 2` classification -/

/-- Explicit characterization of `2 × 2` Hoffman matrices as symmetric convex combinations of the
identity and uniform `2 × 2` matrices with diagonal parameter `t ∈ [1 / 2, 1]`. -/
theorem isHoffman_fin_two_iff {R : Matrix (Fin 2) (Fin 2) ℝ} :
    R.IsHoffman ↔ ∃ t : ℝ, 1 / 2 ≤ t ∧ t ≤ 1 ∧ R = Matrix.of ![![t, 1 - t], ![1 - t, t]] := by
  constructor
  · intro hR
    let t : ℝ := R 0 0
    have hrow0 : R 0 0 + R 0 1 = 1 := by simpa [Fin.sum_univ_two] using hR.sum_row 0
    have hrow1 : R 1 0 + R 1 1 = 1 := by simpa [Fin.sum_univ_two] using hR.sum_row 1
    have hsym01 : R 1 0 = R 0 1 := hR.isSymm.apply 0 1
    have h01 : R 0 1 = 1 - t := by dsimp [t]; linarith
    have h10 : R 1 0 = 1 - t := by linarith
    have h11 : R 1 1 = t := by linarith
    have hrect00 := (isHoffman_iff.mp hR).2.2 0 0 le_rfl
    have h1 : R.entryOrZero (0 : Fin 2).val ((0 : Fin 2).val + 1) = R 0 1 :=
      entryOrZero_coe R 0 1
    have h2 : R.entryOrZero ((0 : Fin 2).val - 1) (0 : Fin 2).val = 0 :=
      entryOrZero_of_lt_zero_left R (by decide) _
    have h3 : R.entryOrZero (0 : Fin 2).val (0 : Fin 2).val = R 0 0 :=
      entryOrZero_coe R 0 0
    have h4 : R.entryOrZero ((0 : Fin 2).val - 1) ((0 : Fin 2).val + 1) = 0 :=
      entryOrZero_of_lt_zero_left R (by decide) _
    have ht_lo : 1 / 2 ≤ t := by linarith
    have ht_hi : t ≤ 1 := by
      have hnn := hR.nonneg 0 1
      linarith
    refine ⟨t, ht_lo, ht_hi, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, h01, h10, h11]
  · rintro ⟨t, ht_lo, ht_hi, rfl⟩
    let u : ℝ := 2 * t - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
    have hdecomp : Matrix.of ![![t, 1 - t], ![1 - t, t]] =
        u • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 - u) • blockAvgMatrix (∅ : HoffmanMajorization.ConsecutivePartition 2) := by
      have hblk0 : HoffmanMajorization.blockOf
          (∅ : HoffmanMajorization.ConsecutivePartition 2) 0 = univ := by
        ext k; simp [HoffmanMajorization.mem_blockOf_iff, HoffmanMajorization.sameBlock_iff]
      have hblk1 : HoffmanMajorization.blockOf
          (∅ : HoffmanMajorization.ConsecutivePartition 2) 1 = univ := by
        ext k; simp [HoffmanMajorization.mem_blockOf_iff, HoffmanMajorization.sameBlock_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u, blockAvgMatrix_apply, HoffmanMajorization.sameBlock_iff, hblk0, hblk1] <;> ring
    rw [hdecomp]
    exact convex_setOf_isHoffman 2 (isHoffman_one 2) (isHoffman_blockAvgMatrix ∅)
      hu0 hu1 (by ring)

end Matrix

namespace HoffmanMajorization

open Matrix

/-- Abel summation by parts relating `u ⬝ᵥ z` to prefix sums `∑ j ≤ k, u j` and forward
differences `z k - z (k + 1)`. -/
theorem dotProduct_eq_sum_Iic_mul_diff {d : ℕ} (u z : Fin d → ℝ) :
    u ⬝ᵥ z = ∑ k : Fin d, (∑ j ∈ Iic k, u j) *
      (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < d then z ⟨m, hm⟩ else 0
  have htele : ∀ a b : ℕ, a ≤ b → ∑ m ∈ Ico a b, (g m - g (m + 1)) = g a - g b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring
  have hz_eq : ∀ j : Fin d,
      z j = ∑ k ∈ univ.filter (fun k : Fin d ↦ j ≤ k),
        (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) := fun j ↦ by
    have hbij : ∑ k ∈ univ.filter (fun k : Fin d ↦ j ≤ k),
          (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) =
        ∑ m ∈ Ico j.val d, (g m - g (m + 1)) := by
      refine sum_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (mem_Ico.mp hm).2⟩, ?_, ?_⟩) (fun k _ ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hk
        exact mem_Ico.mpr ⟨hk, k.isLt⟩
      · simp only [mem_filter, mem_univ, true_and, Fin.le_def]
        exact (mem_Ico.mp hm).1
      · rfl
      · simp [g, k.isLt]
    rw [hbij, htele j.val d j.isLt.le]
    simp [g, j.isLt]
  simp only [dotProduct]
  have hterm : ∀ j : Fin d, u j * z j = ∑ k : Fin d,
      if j ≤ k then u j * (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) else 0 :=
    fun j ↦ by
      conv_lhs => rw [hz_eq j, mul_sum]
      rw [← sum_filter]
  simp_rw [hterm]
  have hswap : ∑ j : Fin d, ∑ k : Fin d,
        (if j ≤ k then u j * (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) else 0) =
      ∑ k : Fin d, ∑ j : Fin d,
        (if j ≤ k then u j else 0) *
          (z k - if hk : k.val + 1 < d then z ⟨k.val + 1, hk⟩ else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_mul, ← sum_filter]
  have hIic : (univ.filter fun j : Fin d ↦ j ≤ k) = Iic k := by ext j; simp
  rw [hIic]

/-- Nonnegativity of `u ⬝ᵥ z` when `u` has nonnegative prefix sums, zero total sum, and `z` is
antitone. -/
theorem dotProduct_nonneg_of_prefix_nonneg_of_sum_zero {d : ℕ} {u z : Fin d → ℝ}
    (hpref : ∀ k : Fin d, 0 ≤ ∑ j ∈ Iic k, u j) (hsum : ∑ j : Fin d, u j = 0)
    (hz : Antitone z) : 0 ≤ u ⬝ᵥ z := by
  rw [dotProduct_eq_sum_Iic_mul_diff]
  refine sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · exact mul_nonneg (hpref k) (sub_nonneg.mpr (hz (Fin.le_def.mpr (Nat.le_succ k.val))))
  · have hIic : Iic k = univ := by
      ext j; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def]; omega
    rw [hIic, hsum, zero_mul]

/-- Prefix-sum and total-sum characterization extracted from `TauCeti.MajorizedBy x y` for
antitone `x` and `y`. -/
theorem prefix_le_and_sum_eq_of_majorizedBy_antitone {d : ℕ} {x y : Fin d → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hxy : TauCeti.MajorizedBy x y) :
    (∀ k : Fin d, ∑ j ∈ Iic k, x j ≤ ∑ j ∈ Iic k, y j) ∧ ∑ j : Fin d, x j = ∑ j : Fin d, y j := by
  rcases TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mp hxy with ⟨hsub, hsum⟩
  refine ⟨fun k ↦ ?_, hsum⟩
  have hk := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp hsub k
  rwa [TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy] at hk

private noncomputable def avgSlope {d : ℕ} (c : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ((b.val + 1 - a.val : ℕ) : ℝ)⁻¹ * ∑ i ∈ Icc a b, c i

private lemma sum_Icc_eq_mul_avgSlope {d : ℕ} (c : Fin d → ℝ) {a b : Fin d} (hab : a ≤ b) :
    ∑ i ∈ Icc a b, c i = ((b.val + 1 - a.val : ℕ) : ℝ) * avgSlope c a b := by
  dsimp [avgSlope]
  have hpos : 0 < b.val + 1 - a.val := by have := Fin.le_def.mp hab; omega
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]

private lemma exists_concaveHull_from {d : ℕ} (c : Fin d → ℝ) :
    ∀ k : ℕ, ∀ a : Fin d, d - a.val = k →
      ∃ S : ConsecutivePartition d,
        (∀ h0 : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin (d - 1)) ∈ S) ∧
        (∀ c₀ ∈ S, a.val ≤ c₀.val + 1) ∧
        (∀ i j : Fin d, a ≤ i → i ≤ j →
          (Matrix.blockAvgMatrix S *ᵥ c) j ≤ (Matrix.blockAvgMatrix S *ᵥ c) i) ∧
        (∀ m : Fin d, a ≤ m →
          ∑ i ∈ Icc a m, c i ≤ ∑ i ∈ Icc a m, (Matrix.blockAvgMatrix S *ᵥ c) i) ∧
        (∀ m : Fin d, a ≤ m → avgSlope c a m ≤ (Matrix.blockAvgMatrix S *ᵥ c) a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a hk
    obtain ⟨b, hb_mem, hb_max⟩ :=
      exists_max_image (Ici a) (avgSlope c a) ⟨a, mem_Ici.mpr le_rfl⟩
    have hab : a ≤ b := mem_Ici.mp hb_mem
    let μ₁ : ℝ := avgSlope c a b
    have hμ₁_ge : ∀ m : Fin d, a ≤ m → avgSlope c a m ≤ μ₁ :=
      fun m hm ↦ hb_max m (mem_Ici.mpr hm)
    have hpref_ab : ∀ m : Fin d, a ≤ m → m ≤ b →
        ∑ i ∈ Icc a m, c i ≤ ((m.val + 1 - a.val : ℕ) : ℝ) * μ₁ := fun m ham hmb ↦ by
      rw [sum_Icc_eq_mul_avgSlope c ham]
      exact mul_le_mul_of_nonneg_left (hμ₁_ge m ham) (Nat.cast_nonneg _)
    by_cases hb : b.val = d - 1
    · obtain ⟨hc1, hc2, hblk⟩ := Matrix.blockOf_tail_cut hab hb
      set S : ConsecutivePartition d :=
        if h0 : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅
      have hval : ∀ i : Fin d, a ≤ i → (Matrix.blockAvgMatrix S *ᵥ c) i = μ₁ := fun i hai ↦ by
        rw [Matrix.blockAvgMatrix_mulVec_apply, hblk i hai, Fin.card_Icc]
        rfl
      refine ⟨S, hc1, hc2, fun i j hai hij ↦ ?_, fun m ham ↦ ?_, fun m ham ↦ ?_⟩
      · rw [hval i hai, hval j (hai.trans hij)]
      · have hmb : m ≤ b := Fin.le_def.mpr (by omega)
        have hsum_const : ∑ i ∈ Icc a m, (Matrix.blockAvgMatrix S *ᵥ c) i =
            ((m.val + 1 - a.val : ℕ) : ℝ) * μ₁ := by
          rw [sum_congr rfl (fun i hi ↦ hval i (mem_Icc.mp hi).1), sum_const, Fin.card_Icc,
            nsmul_eq_mul]
        rw [hsum_const]
        exact hpref_ab m ham hmb
      · rw [hval a le_rfl]
        exact hμ₁_ge m ham
    · have hb_lt : b.val < d - 1 := by omega
      let a' : Fin d := ⟨b.val + 1, by omega⟩
      have hk' : d - a'.val < k := by
        have := Fin.le_def.mp hab; dsimp [a']; omega
      obtain ⟨S', hS'1, hS'2, hS'anti, hS'pref, _⟩ := ih (d - a'.val) hk' a' rfl
      have hb_cut : (⟨b.val, hb_lt⟩ : Fin (d - 1)) ∈ S' := by
        simpa [a'] using hS'1 (by dsimp [a']; omega)
      have hS'_ge : ∀ c₀ ∈ S', b.val ≤ c₀.val := fun c₀ hc₀ ↦ by
        have := hS'2 c₀ hc₀; dsimp [a'] at this; omega
      obtain ⟨hc1, hc2, hleft, hright⟩ := Matrix.blockOf_insert_cut hab hb_lt hb_cut hS'_ge
      set S : ConsecutivePartition d :=
        if h0 : 0 < a.val then insert ⟨a.val - 1, by omega⟩ S' else S'
      have hval_L : ∀ i ∈ Icc a b, (Matrix.blockAvgMatrix S *ᵥ c) i = μ₁ := fun i hi ↦ by
        rw [Matrix.blockAvgMatrix_mulVec_apply, hleft i hi, Fin.card_Icc]
        rfl
      have hval_R : ∀ i : Fin d, b < i →
          (Matrix.blockAvgMatrix S *ᵥ c) i = (Matrix.blockAvgMatrix S' *ᵥ c) i := fun i hbi ↦ by
        rw [Matrix.blockAvgMatrix_mulVec_apply, Matrix.blockAvgMatrix_mulVec_apply, hright i hbi]
      have hstep_le : (Matrix.blockAvgMatrix S' *ᵥ c) a' ≤ μ₁ := by
        let b' : Fin d := blockEnd S' a'
        have ha'_val : a'.val = b.val + 1 := rfl
        have ha'_start : blockStart S' a' = a' := by
          refine le_antisymm (blockStart_le_self S' a') ?_
          by_contra! hlt
          have hlt' := Fin.lt_def.mp hlt
          have hmem := blockStart_mem_blockOf S' a'
          rw [mem_blockOf_iff, sameBlock_iff] at hmem
          let c_b : Fin (d - 1) := ⟨b.val, hb_lt⟩
          have hcb_val : c_b.val = b.val := rfl
          have hmin : min a'.val (blockStart S' a').val = (blockStart S' a').val :=
            min_eq_right hlt'.le
          have hmax : max a'.val (blockStart S' a').val = a'.val := max_eq_left hlt'.le
          exact hmem c_b (by omega) (by omega) hb_cut
        have ha'b' : a' ≤ b' := self_le_blockEnd S' a'
        have hval_a' : (Matrix.blockAvgMatrix S' *ᵥ c) a' = avgSlope c a' b' := by
          rw [Matrix.blockAvgMatrix_mulVec_apply, blockOf_eq_Icc, ha'_start, Fin.card_Icc]
          rfl
        rw [hval_a']
        have hab' : a ≤ b' := (Fin.le_def.mpr (by omega : a.val ≤ a'.val)).trans ha'b'
        have hab_val := Fin.le_def.mp hab
        have ha'b'_val := Fin.le_def.mp ha'b'
        have hsplit_set : Icc a b' = Icc a b ∪ Icc a' b' := by
          ext x
          simp only [mem_Icc, mem_union, Fin.le_def]
          omega
        have hdisj : Disjoint (Icc a b) (Icc a' b') := by
          rw [disjoint_left]
          intro x hx1 hx2
          simp only [mem_Icc, Fin.le_def] at hx1 hx2
          omega
        have hsum_tot : ∑ i ∈ Icc a b', c i ≤ ((b'.val + 1 - a.val : ℕ) : ℝ) * μ₁ := by
          rw [sum_Icc_eq_mul_avgSlope c hab']
          exact mul_le_mul_of_nonneg_left (hμ₁_ge b' hab') (Nat.cast_nonneg _)
        rw [hsplit_set, sum_union hdisj, sum_Icc_eq_mul_avgSlope c hab,
          sum_Icc_eq_mul_avgSlope c ha'b'] at hsum_tot
        have hlen : ((b'.val + 1 - a.val : ℕ) : ℝ) =
            ((b.val + 1 - a.val : ℕ) : ℝ) + ((b'.val + 1 - a'.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : b'.val + 1 - a.val =
            (b.val + 1 - a.val) + (b'.val + 1 - a'.val))
        rw [hlen, add_mul] at hsum_tot
        have hle_mul : ((b'.val + 1 - a'.val : ℕ) : ℝ) * avgSlope c a' b' ≤
            ((b'.val + 1 - a'.val : ℕ) : ℝ) * μ₁ := by linarith
        have hpos : (0 : ℝ) < (b'.val + 1 - a'.val : ℕ) :=
          Nat.cast_pos.mpr (by omega)
        exact le_of_mul_le_mul_left hle_mul hpos
      refine ⟨S, hc1, hc2, fun i j hai hij ↦ ?_, fun m ham ↦ ?_, fun m ham ↦ ?_⟩
      · rcases le_or_gt j b with hjb | hbj
        · rw [hval_L i (mem_Icc.mpr ⟨hai, hij.trans hjb⟩),
            hval_L j (mem_Icc.mpr ⟨hai.trans hij, hjb⟩)]
        · rcases le_or_gt i b with hib | hbi
          · rw [hval_L i (mem_Icc.mpr ⟨hai, hib⟩), hval_R j hbj]
            have ha'j : a' ≤ j := Fin.le_def.mpr (by have := Fin.lt_def.mp hbj; dsimp [a']; omega)
            exact (hS'anti a' j le_rfl ha'j).trans hstep_le
          · rw [hval_R i hbi, hval_R j hbj]
            have ha'i : a' ≤ i := Fin.le_def.mpr (by have := Fin.lt_def.mp hbi; dsimp [a']; omega)
            exact hS'anti i j ha'i hij
      · rcases le_or_gt m b with hmb | hbm
        · have hsum_const : ∑ i ∈ Icc a m, (Matrix.blockAvgMatrix S *ᵥ c) i =
              ((m.val + 1 - a.val : ℕ) : ℝ) * μ₁ := by
            rw [sum_congr rfl (fun i hi ↦ hval_L i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
              (mem_Icc.mp hi).2.trans hmb⟩)), sum_const, Fin.card_Icc, nsmul_eq_mul]
          rw [hsum_const]
          exact hpref_ab m ham hmb
        · have ha'm : a' ≤ m := Fin.le_def.mpr (by have := Fin.lt_def.mp hbm; dsimp [a']; omega)
          have hsplit_set : Icc a m = Icc a b ∪ Icc a' m := by
            ext x
            simp only [mem_Icc, mem_union, Fin.le_def, a']
            have := Fin.le_def.mp hab
            have := Fin.le_def.mp ha'm
            omega
          have hdisj : Disjoint (Icc a b) (Icc a' m) := by
            rw [disjoint_left]
            intro x hx1 hx2
            simp only [mem_Icc, Fin.le_def, a'] at hx1 hx2
            omega
          rw [hsplit_set, sum_union hdisj, sum_union hdisj]
          have hL_eq : ∑ i ∈ Icc a b, c i = ∑ i ∈ Icc a b, (Matrix.blockAvgMatrix S *ᵥ c) i := by
            rw [sum_congr rfl (fun i hi ↦ hval_L i hi), sum_const, Fin.card_Icc, nsmul_eq_mul,
              sum_Icc_eq_mul_avgSlope c hab]
          have hR_le : ∑ i ∈ Icc a' m, c i ≤ ∑ i ∈ Icc a' m, (Matrix.blockAvgMatrix S *ᵥ c) i := by
            have hcongr : ∑ i ∈ Icc a' m, (Matrix.blockAvgMatrix S *ᵥ c) i =
                ∑ i ∈ Icc a' m, (Matrix.blockAvgMatrix S' *ᵥ c) i :=
              sum_congr rfl fun i hi ↦ hval_R i (Fin.lt_def.mpr
                (by have := Fin.le_def.mp (mem_Icc.mp hi).1; dsimp [a'] at this; omega))
            rw [hcongr]
            exact hS'pref m ha'm
          linarith
      · rw [hval_L a (mem_Icc.mpr ⟨le_rfl, hab⟩)]
        exact hμ₁_ge m ham

/-- **Hoffman's sorted majorization theorem (Hoffman 1969):** for antitone vectors
`x, y : Fin d → ℝ`, `x` is majorized by `y` if and only if `x = R *ᵥ y` for some Hoffman matrix `R`.
-/
theorem majorizedBy_iff_exists_isHoffman_mulVec {d : ℕ} {x y : Fin d → ℝ}
    (hx : Antitone x) (hy : Antitone y) :
    TauCeti.MajorizedBy x y ↔ ∃ R : Matrix (Fin d) (Fin d) ℝ, R.IsHoffman ∧ x = R *ᵥ y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨R, hR, hEq⟩ ↦ hEq ▸ hR.mulVec_majorizedBy y⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ?_, Subsingleton.elim _ _⟩
    rw [Matrix.isHoffman_iff]
    exact ⟨Matrix.isSymm_zero, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hlin : IsLinearMap ℝ (fun R : Matrix (Fin d) (Fin d) ℝ ↦ R *ᵥ y) :=
      ⟨fun R₁ R₂ ↦ Matrix.add_mulVec R₁ R₂ y, fun a R ↦ Matrix.smul_mulVec a R y⟩
    let K : Set (Fin d → ℝ) :=
      convexHull ℝ (Set.range fun S : ConsecutivePartition d ↦ Matrix.blockAvgMatrix S *ᵥ y)
    have hK_eq : (fun R : Matrix (Fin d) (Fin d) ℝ ↦ R *ᵥ y) ''
        {R | R.IsHoffman} = K := by
      rw [Matrix.setOf_isHoffman_eq_convexHull_blockAvgMatrix d, hlin.image_convexHull]
      congr 1
      ext z
      simp
    suffices hxK : x ∈ K by
      rw [← hK_eq] at hxK
      rcases hxK with ⟨R, hR, hRy⟩
      exact ⟨R, hR, hRy.symm⟩
    by_contra hxK
    obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range _).isClosed_convexHull ℝ) hxK
    let c : Fin d → ℝ := fun i ↦ f (Pi.single i 1)
    have hf_dot : ∀ z : Fin d → ℝ, f z = c ⬝ᵥ z := fun z ↦ by
      have hz_eq : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hz_eq]
      simp [map_sum, map_smul, dotProduct, c, mul_comm]
    let i₀ : Fin d := ⟨0, hd⟩
    obtain ⟨S, _, _, hanti_S, hpref_S, _⟩ := exists_concaveHull_from c (d - i₀.val) i₀ rfl
    let chat : Fin d → ℝ := Matrix.blockAvgMatrix S *ᵥ c
    have hchat_anti : Antitone chat :=
      fun i j hij ↦ hanti_S i j (Fin.le_def.mpr (Nat.zero_le _)) hij
    have hchat_pref : ∀ k : Fin d, 0 ≤ ∑ j ∈ Iic k, (chat j - c j) := fun k ↦ by
      have hIcc : Icc i₀ k = Iic k := by
        ext j; simp only [mem_Icc, mem_Iic, Fin.le_def]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le _, h⟩⟩
      have hk := hpref_S k (Fin.le_def.mpr (Nat.zero_le _))
      rw [hIcc] at hk
      rw [sum_sub_distrib, sub_nonneg]
      exact hk
    have hchat_sum : ∑ j : Fin d, (chat j - c j) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Matrix.sum_blockAvgMatrix_mulVec S c
    have hle1 : c ⬝ᵥ x ≤ chat ⬝ᵥ x := by
      have h0 := dotProduct_nonneg_of_prefix_nonneg_of_sum_zero hchat_pref hchat_sum hx
      change 0 ≤ (chat - c) ⬝ᵥ x at h0
      rw [sub_dotProduct] at h0
      linarith
    rcases prefix_le_and_sum_eq_of_majorizedBy_antitone hx hy hxy with ⟨hxy_pref, hxy_sum⟩
    have hle2 : chat ⬝ᵥ x ≤ chat ⬝ᵥ y := by
      have hpref' : ∀ k : Fin d, 0 ≤ ∑ j ∈ Iic k, (y j - x j) := fun k ↦ by
        rw [sum_sub_distrib, sub_nonneg]; exact hxy_pref k
      have hsum' : ∑ j : Fin d, (y j - x j) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]; exact hxy_sum.symm
      have h0 := dotProduct_nonneg_of_prefix_nonneg_of_sum_zero hpref' hsum' hchat_anti
      change 0 ≤ (y - x) ⬝ᵥ chat at h0
      rw [sub_dotProduct, dotProduct_comm y chat, dotProduct_comm x chat] at h0
      linarith
    have hsym_dot : chat ⬝ᵥ y = c ⬝ᵥ (Matrix.blockAvgMatrix S *ᵥ y) := by
      dsimp [chat]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.blockAvgMatrix_transpose,
        dotProduct_comm]
    have hlt_S : c ⬝ᵥ (Matrix.blockAvgMatrix S *ᵥ y) < c ⬝ᵥ x := by
      have hSu : f (Matrix.blockAvgMatrix S *ᵥ y) < u :=
        hfK _ (subset_convexHull ℝ _ ⟨S, rfl⟩)
      rw [hf_dot] at hSu hfx
      exact hSu.trans hfx
    linarith

end HoffmanMajorization

namespace Matrix

/-- Strict containment witness on `Fin 3`: the midpoint `(1/2) • blockAvgMatrix ∅ + (1/2) • 1` is a
Hoffman matrix that does not equal `blockAvgMatrix S` for any consecutive partition `S`. -/
theorem exists_isHoffman_fin3_not_blockAvgMatrix :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R.IsHoffman ∧ ∀ S : HoffmanMajorization.ConsecutivePartition 3, R ≠ blockAvgMatrix S := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 2 : ℝ) • blockAvgMatrix (∅ : HoffmanMajorization.ConsecutivePartition 3) +
      (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hR : R.IsHoffman :=
    convex_setOf_isHoffman 3 (isHoffman_blockAvgMatrix ∅) (isHoffman_one 3)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R, hR, fun S hEq ↦ ?_⟩
  have hblk0 : HoffmanMajorization.blockOf
      (∅ : HoffmanMajorization.ConsecutivePartition 3) 0 = univ := by
    ext k; simp [HoffmanMajorization.mem_blockOf_iff, HoffmanMajorization.sameBlock_iff]
  have hR00 : R 0 0 = 2 / 3 := by
    simp [R, blockAvgMatrix_apply, hblk0]
    norm_num
  have hS00 : blockAvgMatrix S 0 0 = ((HoffmanMajorization.blockOf S 0).card : ℝ)⁻¹ := by
    simp [blockAvgMatrix_apply]
  have hc1 : 1 ≤ (HoffmanMajorization.blockOf S 0).card :=
    HoffmanMajorization.card_blockOf_pos S 0
  have hc3 : (HoffmanMajorization.blockOf S 0).card ≤ 3 :=
    (card_le_univ _).trans (by simp)
  have h00 := congr_fun (congr_fun hEq 0) 0
  rw [hR00, hS00] at h00
  interval_cases (HoffmanMajorization.blockOf S 0).card <;> norm_num at h00

/-- Separation witness on `Fin 2`: the `2 × 2` swap matrix is symmetric and doubly stochastic, yet
is not a Hoffman matrix. -/
theorem exists_symm_doublyStochastic_not_isHoffman_fin2 :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ,
      R.IsSymm ∧ R ∈ doublyStochastic ℝ (Fin 2) ∧ ¬ R.IsHoffman := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  refine ⟨R, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [R]
    · fin_cases i <;> simp [R, Fin.sum_univ_two]
    · fin_cases j <;> simp [R, Fin.sum_univ_two]
  · intro hR
    rcases isHoffman_fin_two_iff.mp hR with ⟨t, ht_lo, _, hEq⟩
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [R] at h00
    linarith

end Matrix
