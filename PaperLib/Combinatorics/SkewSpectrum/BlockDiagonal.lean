/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SkewSpectrum.SkewEnergy
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Block-Diagonal Disjoint Sums, Isolated Vertices, and Reindexing for Skew Spectra

This module provides isolated-vertex reduction, equivalence reindexing invariance, and
block-diagonal Cauchy-convolution and quasi-order monotonicity lemmas for
`Matrix.skewCharpolyCoeff`, `Matrix.SkewCoeffLe`, and `Matrix.SkewCoeffLt`, together with
induced-subgraph and disjoint-union `SimpleGraph.IsSkewAdjMatrix` constructors and
graph-isomorphism transfer lemmas.

## Main declarations

* **Isolated vertices and reindexing (`Matrix`)**:
  `Matrix.charpoly_eq_X_mul_submatrix_erase`, `Matrix.skewCharpolyCoeff_submatrix_erase`,
  `Matrix.skewCharpolyCoeff_submatrix_equiv`, `Matrix.skewCharpolyCoeff_reindex`,
  `Matrix.SkewCoeffLe.reindex`, `Matrix.SkewCoeffLt.reindex`.
* **Block-diagonal disjoint sums (`Matrix`)**:
  `Matrix.skewCharpolyCoeff_fromBlocks_zero`, `Matrix.skewCharpolyCoeff_fromBlocks_zero_two_mul`,
  `Matrix.SkewCoeffLe.fromBlocks_zero`, `Matrix.SkewCoeffLt.fromBlocks_zero_left`,
  `Matrix.SkewCoeffLt.fromBlocks_zero_right`.
* **Induced subgraphs, disjoint sums, and isomorphism transfer (`SimpleGraph`)**:
  `SimpleGraph.IsSkewAdjMatrix.induce`, `SimpleGraph.IsSkewAdjMatrix.sum`,
  `SimpleGraph.IsSkewAdjMatrix.charpoly_eq_X_mul_induce_of_degree_eq_zero`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_induce_of_degree_eq_zero`,
  `SimpleGraph.Iso.skewCoeffLe_reindex_iff`, `SimpleGraph.Iso.skewCoeffLt_reindex_iff`.
* **Concrete witness (`SimpleGraph`)**:
  `SimpleGraph.isSkewAdjMatrix_sum_cycleGraph_four_neg`,
  `SimpleGraph.skewCharpolyCoeff_fromBlocks_cycleGraph_four_neg_four`,
  `SimpleGraph.skewCoeffLt_fromBlocks_cycleGraph_four_left`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

namespace Matrix

section IsolatedAndReindex

variable {V W : Type*} [Fintype V] [DecidableEq V]

private def optionEraseEquiv (v : V) : V ≃ Unit ⊕ {w : V | w ≠ v} where
  toFun x := if h : x = v then Sum.inl () else Sum.inr ⟨x, h⟩
  invFun
    | Sum.inl _ => v
    | Sum.inr w => w.1
  left_inv x := by
    by_cases h : x = v <;> simp [h]
  right_inv x := by
    rcases x with u | ⟨w, hw⟩
    · simp
    · simp [show w ≠ v from hw]

/-- Removing an isolated vertex `v` (all entries in row `v` and column `v` equal `0`) divides the
characteristic polynomial by `X`. -/
theorem charpoly_eq_X_mul_submatrix_erase (S : Matrix V V ℝ) (v : V)
    (hv : ∀ w : V, S v w = 0 ∧ S w v = 0) :
    S.charpoly =
      Polynomial.X *
        (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val).charpoly := by
  let e := optionEraseEquiv v
  let f : {w : V | w ≠ v} → V := Subtype.val
  have hmat :
      Matrix.reindex e e S =
        Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (S.submatrix f f) := by
    ext (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) <;> simp [e, optionEraseEquiv, f, (hv _).1, (hv _).2]
  change S.charpoly = Polynomial.X * (S.submatrix f f).charpoly
  rw [← Matrix.charpoly_reindex e S, hmat, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, Fintype.card_unit, pow_one]

/-- Removing an isolated vertex leaves every `skewCharpolyCoeff` unchanged. -/
theorem skewCharpolyCoeff_submatrix_erase (S : Matrix V V ℝ) (v : V)
    (hv : ∀ w : V, S v w = 0 ∧ S w v = 0) (k : ℕ) :
    (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val).skewCharpolyCoeff k =
      S.skewCharpolyCoeff k := by
  let P := {w : V | w ≠ v}
  let f : P → V := Subtype.val
  let S' := S.submatrix f f
  have hcard : Fintype.card V = Fintype.card P + 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp [P]),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hchar := charpoly_eq_X_mul_submatrix_erase S v hv
  change S.charpoly = Polynomial.X * S'.charpoly at hchar
  by_cases hk : k ≤ Fintype.card P
  · rw [Matrix.skewCharpolyCoeff_of_le S' hk, Matrix.skewCharpolyCoeff_of_le S (by omega), hchar,
      hcard, show Fintype.card P + 1 - k = (Fintype.card P - k) + 1 by omega,
      Polynomial.coeff_X_mul]
  · have hgt : Fintype.card P < k := Nat.lt_of_not_le hk
    rw [Matrix.skewCharpolyCoeff_of_gt S' hgt]
    by_cases hkV : k ≤ Fintype.card V
    · have hkeq : k = Fintype.card V := by omega
      rw [Matrix.skewCharpolyCoeff_of_le S hkV, hkeq, Nat.sub_self, hchar,
        Polynomial.coeff_X_mul_zero]
    · rw [Matrix.skewCharpolyCoeff_of_gt S (Nat.lt_of_not_le hkV)]

/-- Reindexing a square matrix along an equivalence `e : W ≃ V` via `submatrix` preserves
`Matrix.skewCharpolyCoeff`. -/
@[simp]
theorem skewCharpolyCoeff_submatrix_equiv [Fintype W] [DecidableEq W] {R : Type*} [CommRing R]
    (e : W ≃ V) (S : Matrix V V R) (k : ℕ) :
    (S.submatrix e e).skewCharpolyCoeff k = S.skewCharpolyCoeff k := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e
  have hre : S.submatrix e e = Matrix.reindex e.symm e.symm S := rfl
  by_cases hk : k ≤ Fintype.card V
  · rw [skewCharpolyCoeff_of_le _ (hcard ▸ hk), skewCharpolyCoeff_of_le S hk,
      hre, Matrix.charpoly_reindex, hcard]
  · have hgt : Fintype.card V < k := Nat.lt_of_not_le hk
    rw [skewCharpolyCoeff_of_gt _ (hcard ▸ hgt), skewCharpolyCoeff_of_gt S hgt]

/-- Reindexing a square matrix along an equivalence preserves `Matrix.skewCharpolyCoeff`. -/
theorem skewCharpolyCoeff_reindex [Fintype W] [DecidableEq W] {R : Type*} [CommRing R]
    (e : V ≃ W) (S : Matrix V V R) (k : ℕ) :
    (Matrix.reindex e e S).skewCharpolyCoeff k = S.skewCharpolyCoeff k :=
  skewCharpolyCoeff_submatrix_equiv e.symm S k

/-- Reindexing preserves `Matrix.SkewCoeffLe`. -/
theorem SkewCoeffLe.reindex {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} :
    (Matrix.reindex e₁ e₁ S₁).SkewCoeffLe (Matrix.reindex e₂ e₂ S₂) ↔ S₁.SkewCoeffLe S₂ := by
  simp only [skewCoeffLe_iff, skewCharpolyCoeff_reindex]

/-- Reindexing preserves `Matrix.SkewCoeffLt`. -/
theorem SkewCoeffLt.reindex {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} :
    (Matrix.reindex e₁ e₁ S₁).SkewCoeffLt (Matrix.reindex e₂ e₂ S₂) ↔ S₁.SkewCoeffLt S₂ := by
  simp only [skewCoeffLt_iff, SkewCoeffLe.reindex, skewCharpolyCoeff_reindex]

end IsolatedAndReindex

section BlockDiagonal

variable {V W U Y : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Skew characteristic polynomial coefficients of a block-diagonal matrix `fromBlocks S₁ 0 0 S₂`
are the Cauchy convolution of those of `S₁` and `S₂`. -/
theorem skewCharpolyCoeff_fromBlocks_zero (S₁ : Matrix V V ℝ) (S₂ : Matrix W W ℝ) (k : ℕ) :
    (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂).skewCharpolyCoeff k =
      ∑ i ∈ Finset.range (k + 1), S₁.skewCharpolyCoeff i * S₂.skewCharpolyCoeff (k - i) := by
  let M := Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂
  set n₁ := Fintype.card V
  set n₂ := Fintype.card W
  have hchar : M.charpoly = S₁.charpoly * S₂.charpoly :=
    Matrix.charpoly_fromBlocks_zero₁₂ S₁ 0 S₂
  by_cases hk : k ≤ n₁ + n₂
  · have hm : Fintype.card (V ⊕ W) = n₁ + n₂ := Fintype.card_sum
    rw [Matrix.skewCharpolyCoeff_of_le M (by omega), hm, hchar,
      S₁.charpoly_eq_sum_skewCharpolyCoeff, S₂.charpoly_eq_sum_skewCharpolyCoeff,
      Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial_apply]
    have hsplit : ∀ i ∈ Finset.range (n₁ + 1),
        (∑ j ∈ Finset.range (n₂ + 1),
          if n₁ - i + (n₂ - j) = n₁ + n₂ - k then
            S₁.skewCharpolyCoeff i * S₂.skewCharpolyCoeff j
          else 0) =
          if i ≤ k ∧ k - i ≤ n₂ then
            S₁.skewCharpolyCoeff i * S₂.skewCharpolyCoeff (k - i)
          else 0 := by
      intro i hi
      have hi1 : i ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hik : i ≤ k ∧ k - i ≤ n₂
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hik).elim, Finset.sum_eq_single (k - i)
          (fun j hj hne ↦ by
            have hj2 : j ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (by omega)))
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hik ⟨by omega, by omega⟩)
    rw [Finset.sum_congr rfl hsplit]
    have hsub1 : (Finset.range (n₁ + 1)).filter (fun i ↦ i ≤ k ∧ k - i ≤ n₂) =
        (Finset.range (k + 1)).filter (fun i ↦ i ≤ n₁ ∧ k - i ≤ n₂) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hsub1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hcond : i ≤ n₁ ∧ k - i ≤ n₂
    · simp [hcond]
    · simp only [hcond, ↓reduceIte]
      rcases not_and_or.mp hcond with h1 | h2
      · rw [Matrix.skewCharpolyCoeff_of_gt S₁ (Nat.lt_of_not_le h1), zero_mul]
      · rw [Matrix.skewCharpolyCoeff_of_gt S₂ (Nat.lt_of_not_le h2), mul_zero]
  · have hgt : Fintype.card (V ⊕ W) < k := by rw [Fintype.card_sum]; omega
    rw [Matrix.skewCharpolyCoeff_of_gt M hgt]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ≤ n₁
    · rw [Matrix.skewCharpolyCoeff_of_gt S₂ (by omega), mul_zero]
    · rw [Matrix.skewCharpolyCoeff_of_gt S₁ (Nat.lt_of_not_le hi), zero_mul]

/-- Even-indexed skew characteristic polynomial coefficients of `fromBlocks S₁ 0 0 S₂` when `S₁`
is real skew-symmetric (`S₁ᵀ = -S₁`). -/
theorem skewCharpolyCoeff_fromBlocks_zero_two_mul {S₁ : Matrix V V ℝ} (S₂ : Matrix W W ℝ)
    (hS₁ : S₁ᵀ = -S₁) (k : ℕ) :
    (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂).skewCharpolyCoeff (2 * k) =
      ∑ i ∈ Finset.range (k + 1),
        S₁.skewCharpolyCoeff (2 * i) * S₂.skewCharpolyCoeff (2 * (k - i)) := by
  rw [skewCharpolyCoeff_fromBlocks_zero]
  have hsub : (Finset.range (k + 1)).image (2 * ·) ⊆ Finset.range (2 * k + 1) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range] at hi ⊢; omega
  rw [← Finset.sum_sdiff hsub]
  have hodd1 :
      ∑ i ∈ Finset.range (2 * k + 1) \ (Finset.range (k + 1)).image (2 * ·),
        S₁.skewCharpolyCoeff i * S₂.skewCharpolyCoeff (2 * k - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hi
    have hodd : Odd i := by
      rw [Nat.odd_iff]
      by_contra hev
      exact hi.2 ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 := ((isAlternating_iff_transpose_eq_neg (fun _ hx ↦ by linarith) S₁).mpr
      hS₁).skewCharpolyCoeff_eq_zero_of_odd hodd
    rw [h1, zero_mul]
  rw [hodd1, zero_add, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.mul_sub_left_distrib]

/-- Block-diagonal composition preserves `Matrix.SkewCoeffLe` when `S₁`, `S₂`, and `T₁` are real
skew-symmetric. -/
theorem SkewCoeffLe.fromBlocks_zero [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
    {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {T₁ : Matrix U U ℝ} {T₂ : Matrix Y Y ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) (hT₁ : T₁ᵀ = -T₁)
    (h₁ : S₁.SkewCoeffLe T₁) (h₂ : S₂.SkewCoeffLe T₂) :
    (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂).SkewCoeffLe
      (Matrix.fromBlocks T₁ (0 : Matrix U Y ℝ) 0 T₂) := by
  intro k
  rw [skewCharpolyCoeff_fromBlocks_zero_two_mul S₂ hS₁,
    skewCharpolyCoeff_fromBlocks_zero_two_mul T₂ hT₁]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul (h₁ i) (h₂ (k - i))
    (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS₂ _)
    (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hT₁ _)

/-- Left strictness propagates through block-diagonal composition (`S₁ ≺ T₁` and `S₂ ≼ T₂` imply
`diag(S₁, S₂) ≺ diag(T₁, T₂)`). -/
theorem SkewCoeffLt.fromBlocks_zero_left [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
    {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {T₁ : Matrix U U ℝ} {T₂ : Matrix Y Y ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) (hT₁ : T₁ᵀ = -T₁)
    (h₁ : S₁.SkewCoeffLt T₁) (h₂ : S₂.SkewCoeffLe T₂) :
    (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂).SkewCoeffLt
      (Matrix.fromBlocks T₁ (0 : Matrix U Y ℝ) 0 T₂) := by
  refine ⟨h₁.1.fromBlocks_zero hS₁ hS₂ hT₁ h₂, ?_⟩
  obtain ⟨k, hk⟩ := h₁.2
  refine ⟨k, ?_⟩
  rw [skewCharpolyCoeff_fromBlocks_zero_two_mul S₂ hS₁,
    skewCharpolyCoeff_fromBlocks_zero_two_mul T₂ hT₁]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
  · exact mul_le_mul (h₁.1 i) (h₂ (k - i))
      (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS₂ _)
      (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hT₁ _)
  · rw [Nat.sub_self, Nat.mul_zero, skewCharpolyCoeff_zero, skewCharpolyCoeff_zero, mul_one,
      mul_one]
    exact hk

/-- Right strictness propagates through block-diagonal composition (`S₁ ≼ T₁` and `S₂ ≺ T₂` imply
`diag(S₁, S₂) ≺ diag(T₁, T₂)`). -/
theorem SkewCoeffLt.fromBlocks_zero_right [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
    {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ} {T₁ : Matrix U U ℝ} {T₂ : Matrix Y Y ℝ}
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) (hT₁ : T₁ᵀ = -T₁)
    (h₁ : S₁.SkewCoeffLe T₁) (h₂ : S₂.SkewCoeffLt T₂) :
    (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂).SkewCoeffLt
      (Matrix.fromBlocks T₁ (0 : Matrix U Y ℝ) 0 T₂) := by
  refine ⟨h₁.fromBlocks_zero hS₁ hS₂ hT₁ h₂.1, ?_⟩
  obtain ⟨k, hk⟩ := h₂.2
  refine ⟨k, ?_⟩
  rw [skewCharpolyCoeff_fromBlocks_zero_two_mul S₂ hS₁,
    skewCharpolyCoeff_fromBlocks_zero_two_mul T₂ hT₁]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
  · exact mul_le_mul (h₁ i) (h₂.1 (k - i))
      (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hS₂ _)
      (skewCharpolyCoeff_nonneg_of_transpose_eq_neg hT₁ _)
  · rw [Nat.sub_zero, Nat.mul_zero, skewCharpolyCoeff_zero, skewCharpolyCoeff_zero, one_mul,
      one_mul]
    exact hk

end BlockDiagonal

end Matrix

namespace SimpleGraph

section SkewSubgraphs

variable {V W : Type*}

/-- Restricting a skew adjacency matrix of `G` to an induced subgraph `G.induce s` yields a skew
adjacency matrix of `G.induce s`. -/
theorem IsSkewAdjMatrix.induce {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (s : Set V) :
    (G.induce s).IsSkewAdjMatrix (S.submatrix Subtype.val Subtype.val) := by
  refine ⟨?_, fun i j hij ↦ hS.eq_one_or_neg_one_of_adj hij,
    fun i j hij ↦ hS.eq_zero_of_not_adj hij⟩
  ext i j
  exact hS.apply_symm i.1 j.1

/-- Block-diagonal composition of skew adjacency matrices of `G` and `H` is a skew adjacency
matrix of the disjoint union `G ⊕g H`. -/
theorem IsSkewAdjMatrix.sum {G : SimpleGraph V} {H : SimpleGraph W}
    {S₁ : Matrix V V ℝ} {S₂ : Matrix W W ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : H.IsSkewAdjMatrix S₂) :
    (G ⊕g H).IsSkewAdjMatrix (Matrix.fromBlocks S₁ (0 : Matrix V W ℝ) 0 S₂) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_zero, neg_zero,
      hS₁.transpose_eq_neg, hS₂.transpose_eq_neg]
  · rcases i with i | i <;> rcases j with j | j
    · simpa using hS₁.eq_one_or_neg_one_of_adj (by simpa using hij)
    · simp at hij
    · simp at hij
    · simpa using hS₂.eq_one_or_neg_one_of_adj (by simpa using hij)
  · rcases i with i | i <;> rcases j with j | j
    · simpa using hS₁.eq_zero_of_not_adj (by simpa using hij)
    · simp
    · simp
    · simpa using hS₂.eq_zero_of_not_adj (by simpa using hij)

/-- Deleting an isolated vertex `v` (`G.degree v = 0`) leaves every skew characteristic polynomial
coefficient unchanged and divides `S.charpoly` by `X`. -/
theorem IsSkewAdjMatrix.charpoly_eq_X_mul_induce_of_degree_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {v : V} (hv : G.degree v = 0) :
    S.charpoly =
      Polynomial.X *
        (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val).charpoly := by
  refine Matrix.charpoly_eq_X_mul_submatrix_erase S v fun w ↦ ?_
  have hna : ¬ G.Adj v w := fun h ↦ by
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr h⟩
    omega
  exact ⟨hS.eq_zero_of_not_adj hna, hS.eq_zero_of_not_adj (fun h ↦ hna h.symm)⟩

/-- Deleting an isolated vertex `v` (`G.degree v = 0`) preserves `skewCharpolyCoeff`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_induce_of_degree_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {v : V} (hv : G.degree v = 0) (k : ℕ) :
    (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val).skewCharpolyCoeff k =
      S.skewCharpolyCoeff k := by
  refine Matrix.skewCharpolyCoeff_submatrix_erase S v (fun w ↦ ?_) k
  have hna : ¬ G.Adj v w := fun h ↦ by
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr h⟩
    omega
  exact ⟨hS.eq_zero_of_not_adj hna, hS.eq_zero_of_not_adj (fun h ↦ hna h.symm)⟩

/-- Graph isomorphism reindexing preserves `Matrix.SkewCoeffLe`. -/
theorem Iso.skewCoeffLe_reindex_iff {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁} {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} :
    (Matrix.reindex e₁.toEquiv e₁.toEquiv S₁).SkewCoeffLe
        (Matrix.reindex e₂.toEquiv e₂.toEquiv S₂) ↔
      S₁.SkewCoeffLe S₂ :=
  Matrix.SkewCoeffLe.reindex e₁.toEquiv e₂.toEquiv

/-- Graph isomorphism reindexing preserves `Matrix.SkewCoeffLt`. -/
theorem Iso.skewCoeffLt_reindex_iff {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁} {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} :
    (Matrix.reindex e₁.toEquiv e₁.toEquiv S₁).SkewCoeffLt
        (Matrix.reindex e₂.toEquiv e₂.toEquiv S₂) ↔
      S₁.SkewCoeffLt S₂ :=
  Matrix.SkewCoeffLt.reindex e₁.toEquiv e₂.toEquiv

end SkewSubgraphs

section Witnesses

/-- Block-diagonal composition of `C_4^-` with itself is a skew adjacency matrix of
`cycleGraph 4 ⊕g cycleGraph 4`. -/
theorem isSkewAdjMatrix_sum_cycleGraph_four_neg :
    (cycleGraph 4 ⊕g cycleGraph 4).IsSkewAdjMatrix
      (Matrix.fromBlocks skewAdjMatrixCycleGraphFourNeg 0 0 skewAdjMatrixCycleGraphFourNeg) :=
  isSkewAdjMatrix_cycleGraph_four_neg.sum isSkewAdjMatrix_cycleGraph_four_neg

/-- Concrete block-diagonal evaluation: `(C_4^- ⊕ C_4^-)` has `c_4 = 16`. -/
theorem skewCharpolyCoeff_fromBlocks_cycleGraph_four_neg_four :
    (Matrix.fromBlocks skewAdjMatrixCycleGraphFourNeg (0 : Matrix (Fin 4) (Fin 4) ℝ) 0
      skewAdjMatrixCycleGraphFourNeg).skewCharpolyCoeff 4 = 16 := by
  have hc2 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 2 = 4 := by
    rw [isSkewAdjMatrix_cycleGraph_four_neg.skewCharpolyCoeff_two]
    have he : (cycleGraph 4).edgeFinset.card = 4 := by decide
    rw [he]; norm_num
  have hc4 : skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff 4 = 0 := by
    rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Fintype.card_fin, Nat.sub_self,
      charpoly_cycleGraph_four_neg]
    norm_num [Polynomial.coeff_X_pow]
  have hmul :
      (Matrix.fromBlocks skewAdjMatrixCycleGraphFourNeg (0 : Matrix (Fin 4) (Fin 4) ℝ) 0
        skewAdjMatrixCycleGraphFourNeg).skewCharpolyCoeff (2 * 2) =
        ∑ i ∈ Finset.range (2 + 1),
          skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff (2 * i) *
            skewAdjMatrixCycleGraphFourNeg.skewCharpolyCoeff (2 * (2 - i)) :=
    Matrix.skewCharpolyCoeff_fromBlocks_zero_two_mul _
      isSkewAdjMatrix_cycleGraph_four_neg.transpose_eq_neg 2
  change (Matrix.fromBlocks skewAdjMatrixCycleGraphFourNeg (0 : Matrix (Fin 4) (Fin 4) ℝ) 0
    skewAdjMatrixCycleGraphFourNeg).skewCharpolyCoeff (2 * 2) = 16
  rw [hmul]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.mul_zero, Nat.sub_zero, Nat.reduceSub, Nat.mul_one, show (2 * 2 : ℕ) = 4 from rfl,
    hc2, hc4, Matrix.skewCharpolyCoeff_zero]
  norm_num

/-- Strict block-diagonal dominance witness: `C_4^- ⊕ C_4^- ≺ C_4^+ ⊕ C_4^-`
(`16 < 20` at `c_4`). -/
theorem skewCoeffLt_fromBlocks_cycleGraph_four_left :
    (Matrix.fromBlocks skewAdjMatrixCycleGraphFourNeg (0 : Matrix (Fin 4) (Fin 4) ℝ) 0
        skewAdjMatrixCycleGraphFourNeg).SkewCoeffLt
      (Matrix.fromBlocks skewAdjMatrixCycleGraphFourPos (0 : Matrix (Fin 4) (Fin 4) ℝ) 0
        skewAdjMatrixCycleGraphFourNeg) := by
  have hle : skewAdjMatrixCycleGraphFourNeg.SkewCoeffLe skewAdjMatrixCycleGraphFourPos := by
    intro k
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · simp
    · rw [isSkewAdjMatrix_cycleGraph_four_neg.skewCharpolyCoeff_two,
        isSkewAdjMatrix_cycleGraph_four_pos.skewCharpolyCoeff_two]
    · rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
        Fintype.card_fin, charpoly_cycleGraph_four_neg, charpoly_cycleGraph_four_pos]
      norm_num [Polynomial.coeff_X_pow]
    · rw [Matrix.skewCharpolyCoeff_of_gt _ (by rw [Fintype.card_fin]; omega),
        Matrix.skewCharpolyCoeff_of_gt _ (by rw [Fintype.card_fin]; omega)]
  have hlt : skewAdjMatrixCycleGraphFourNeg.SkewCoeffLt skewAdjMatrixCycleGraphFourPos := by
    refine ⟨hle, 2, ?_⟩
    rw [Matrix.skewCharpolyCoeff_of_le _ (by simp), Matrix.skewCharpolyCoeff_of_le _ (by simp),
      Fintype.card_fin, charpoly_cycleGraph_four_neg, charpoly_cycleGraph_four_pos]
    norm_num [Polynomial.coeff_X_pow]
  exact Matrix.SkewCoeffLt.fromBlocks_zero_left
    isSkewAdjMatrix_cycleGraph_four_neg.transpose_eq_neg
    isSkewAdjMatrix_cycleGraph_four_neg.transpose_eq_neg
    isSkewAdjMatrix_cycleGraph_four_pos.transpose_eq_neg
    hlt (Matrix.SkewCoeffLe.refl _)

end Witnesses

end SimpleGraph
