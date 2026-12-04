/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Combinatorics.Hall.Finite

/-!
# Magic Matrices and Birkhoff–von Neumann Decomposition

This module develops the theory of nonnegative magic matrices (square matrices whose row sums are
all equal and whose column sums are all equal) over `ℕ` and `ℝ`, together with their connections
to doubly stochastic matrices and permutation-matrix decompositions under standard Lean axioms:

1. **Definitions and algebraic closure**:
   `PaperLib.Matrix.IsNatMagic` (for `Matrix ι ι ℕ`) and `PaperLib.Matrix.IsNonnegMagic`
   (for `Matrix ι ι ℝ`), together with unfolding characterizations, closure under zero, addition,
   nonnegative real scaling, transposition, and permutation matrices, and bridges
   `PaperLib.Matrix.IsNatMagic.toNonnegMagic` and
   `PaperLib.Matrix.mem_doublyStochastic_toNonnegMagic`.
2. **Equality of common row and column sums**:
   `PaperLib.Matrix.IsNatMagic.row_sum_eq_col_sum`,
   `PaperLib.Matrix.row_sum_eq_col_sum_of_nonempty_nat`,
   `PaperLib.Matrix.IsNatMagic.exists_common_sum`, and their real counterparts
   `PaperLib.Matrix.IsNonnegMagic.row_sum_eq_col_sum`,
   `PaperLib.Matrix.row_sum_eq_col_sum_of_nonempty_real`, and
   `PaperLib.Matrix.IsNonnegMagic.exists_common_sum`.
3. **Positive-diagonal permutation existence via Hall's marriage theorem**:
   `PaperLib.Matrix.IsNonnegMagic.exists_perm_pos` and `PaperLib.Matrix.IsNatMagic.exists_perm_pos`,
   showing that every nonzero magic matrix over `ℝ` or `ℕ` admits a permutation `σ : Equiv.Perm ι`
   whose associated diagonal entries `M i (σ i)` are all strictly positive.
4. **Birkhoff–von Neumann decomposition theorems**:
   `PaperLib.Matrix.IsNatMagic.exists_eq_sum_permMatrix` (every `ℕ`-magic matrix is a finite sum
   of permutation matrices), `PaperLib.Matrix.IsNonnegMagic.exists_eq_sum_smul_permMatrix` (every
   nonnegative real magic matrix is a nonnegative linear combination of permutation matrices), their
   biconditional characterizations, and the convex-combination corollary
   `PaperLib.Matrix.exists_eq_convex_sum_permMatrix_of_mem_doublyStochastic` for doubly stochastic
   matrices.
5. **Concrete examples and sharpness separations**:
   explicit positive and negative finite-dimensional examples verifying non-vacuity and sharpness
   of the defining conditions under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.IsNatMagic`
* `PaperLib.Matrix.IsNonnegMagic`

## Main results

* `PaperLib.Matrix.IsNatMagic.toNonnegMagic`,
  `PaperLib.Matrix.mem_doublyStochastic_toNonnegMagic`
* `PaperLib.Matrix.IsNatMagic.row_sum_eq_col_sum`,
  `PaperLib.Matrix.IsNonnegMagic.row_sum_eq_col_sum`
* `PaperLib.Matrix.IsNatMagic.exists_perm_pos`,
  `PaperLib.Matrix.IsNonnegMagic.exists_perm_pos`
* `PaperLib.Matrix.IsNatMagic.exists_eq_sum_permMatrix`
* `PaperLib.Matrix.IsNonnegMagic.exists_eq_sum_smul_permMatrix`
* `PaperLib.Matrix.exists_eq_convex_sum_permMatrix_of_mem_doublyStochastic`

## References

* R. B. Bapat and T. E. S. Raghavan, *Nonnegative Matrices and Applications*, Cambridge University
  Press, 1997, `doi:10.1017/cbo9780511529979`, ISBN `978-0-521-57167-8`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`, ISBN `978-0-521-55309-4`.
* R. Sinkhorn and P. Knopp, *Concerning nonnegative matrices and doubly stochastic matrices*,
  Pacific J. Math. 21 (1967), 343–348, `doi:10.2140/pjm.1967.21.343`.
-/

public section

open Finset
open scoped Matrix

namespace PaperLib.Matrix

variable {ι : Type*} [Fintype ι]

/-! ### Definitions and basic properties -/

/-- A square matrix over `ℕ` is magic (semi-magic) if all its row sums are equal and all its
column sums are equal. -/
@[expose] def IsNatMagic (M : Matrix ι ι ℕ) : Prop :=
  (∃ r : ℕ, ∀ i : ι, ∑ j : ι, M i j = r) ∧ (∃ c : ℕ, ∀ j : ι, ∑ i : ι, M i j = c)

/-- Unfolding characterization of `PaperLib.Matrix.IsNatMagic`. -/
theorem isNatMagic_def {M : Matrix ι ι ℕ} :
    IsNatMagic M ↔
      (∃ r : ℕ, ∀ i : ι, ∑ j : ι, M i j = r) ∧ (∃ c : ℕ, ∀ j : ι, ∑ i : ι, M i j = c) :=
  Iff.rfl

/-- A square matrix over `ℝ` is nonnegative magic if all its entries are nonnegative, all its
row sums are equal, and all its column sums are equal. -/
@[expose] def IsNonnegMagic (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j : ι, 0 ≤ M i j) ∧
    (∃ r : ℝ, ∀ i : ι, ∑ j : ι, M i j = r) ∧ (∃ c : ℝ, ∀ j : ι, ∑ i : ι, M i j = c)

/-- Unfolding characterization of `PaperLib.Matrix.IsNonnegMagic`. -/
theorem isNonnegMagic_def {M : Matrix ι ι ℝ} :
    IsNonnegMagic M ↔
      (∀ i j : ι, 0 ≤ M i j) ∧
        (∃ r : ℝ, ∀ i : ι, ∑ j : ι, M i j = r) ∧ (∃ c : ℝ, ∀ j : ι, ∑ i : ι, M i j = c) :=
  Iff.rfl

/-- Every entry of a nonnegative real magic matrix is nonnegative. -/
theorem IsNonnegMagic.nonneg {M : Matrix ι ι ℝ} (hM : IsNonnegMagic M) (i j : ι) :
    0 ≤ M i j :=
  hM.left i j

/-- The zero matrix over `ℕ` is magic. -/
@[simp]
theorem isNatMagic_zero : IsNatMagic (0 : Matrix ι ι ℕ) :=
  ⟨⟨0, fun _ ↦ by simp only [Matrix.zero_apply, Finset.sum_const_zero]⟩,
    ⟨0, fun _ ↦ by simp only [Matrix.zero_apply, Finset.sum_const_zero]⟩⟩

/-- The zero matrix over `ℝ` is nonnegative magic. -/
@[simp]
theorem isNonnegMagic_zero : IsNonnegMagic (0 : Matrix ι ι ℝ) :=
  ⟨fun _ _ ↦ le_rfl,
    ⟨0, fun _ ↦ by simp only [Matrix.zero_apply, Finset.sum_const_zero]⟩,
    ⟨0, fun _ ↦ by simp only [Matrix.zero_apply, Finset.sum_const_zero]⟩⟩

/-- The sum of two `ℕ`-magic matrices is `ℕ`-magic. -/
theorem IsNatMagic.add {M N : Matrix ι ι ℕ} (hM : IsNatMagic M) (hN : IsNatMagic N) :
    IsNatMagic (M + N) := by
  rcases hM with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases hN with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  refine ⟨⟨r₁ + r₂, fun i ↦ ?_⟩, ⟨c₁ + c₂, fun j ↦ ?_⟩⟩
  · simp only [Matrix.add_apply, Finset.sum_add_distrib, hr₁ i, hr₂ i]
  · simp only [Matrix.add_apply, Finset.sum_add_distrib, hc₁ j, hc₂ j]

/-- The sum of two nonnegative real magic matrices is nonnegative magic. -/
theorem IsNonnegMagic.add {M N : Matrix ι ι ℝ} (hM : IsNonnegMagic M) (hN : IsNonnegMagic N) :
    IsNonnegMagic (M + N) := by
  rcases hM with ⟨hM0, ⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases hN with ⟨hN0, ⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  refine ⟨fun i j ↦ add_nonneg (hM0 i j) (hN0 i j), ⟨r₁ + r₂, fun i ↦ ?_⟩, ⟨c₁ + c₂, fun j ↦ ?_⟩⟩
  · simp only [Matrix.add_apply, Finset.sum_add_distrib, hr₁ i, hr₂ i]
  · simp only [Matrix.add_apply, Finset.sum_add_distrib, hc₁ j, hc₂ j]

/-- Scaling a nonnegative real magic matrix by a nonnegative scalar preserves the magic property. -/
theorem IsNonnegMagic.smul {M : Matrix ι ι ℝ} (hM : IsNonnegMagic M) {a : ℝ} (ha : 0 ≤ a) :
    IsNonnegMagic (a • M) := by
  rcases hM with ⟨hM0, ⟨r, hr⟩, ⟨c, hc⟩⟩
  refine ⟨fun i j ↦ mul_nonneg ha (hM0 i j), ⟨a * r, fun i ↦ ?_⟩, ⟨a * c, fun j ↦ ?_⟩⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hr i]
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc j]

/-- A matrix over `ℕ` is magic if and only if its transpose is magic. -/
@[simp]
theorem isNatMagic_transpose_iff {M : Matrix ι ι ℕ} : IsNatMagic Mᵀ ↔ IsNatMagic M := by
  simp only [isNatMagic_def, Matrix.transpose_apply]
  exact and_comm

/-- A matrix over `ℝ` is nonnegative magic if and only if its transpose is nonnegative magic. -/
@[simp]
theorem isNonnegMagic_transpose_iff {M : Matrix ι ι ℝ} :
    IsNonnegMagic Mᵀ ↔ IsNonnegMagic M := by
  simp only [isNonnegMagic_def, Matrix.transpose_apply]
  constructor
  · rintro ⟨h0, hc, hr⟩
    exact ⟨fun i j ↦ h0 j i, hr, hc⟩
  · rintro ⟨h0, hr, hc⟩
    exact ⟨fun i j ↦ h0 j i, hc, hr⟩

/-! ### Private permutation-matrix entry and line-sum helpers -/

omit [Fintype ι] in
private lemma permMatrix_apply_eq_ite [DecidableEq ι] {R : Type*} [Zero R] [One R]
    (σ : Equiv.Perm ι) (i j : ι) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Option.mem_def, Option.some.injEq]

private lemma sum_row_permMatrix [DecidableEq ι] {R : Type*} [AddCommMonoidWithOne R]
    (σ : Equiv.Perm ι) (i : ι) :
    ∑ j : ι, (σ.permMatrix R) i j = 1 := by
  simp only [permMatrix_apply_eq_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_col_permMatrix [DecidableEq ι] {R : Type*} [AddCommMonoidWithOne R]
    (σ : Equiv.Perm ι) (j : ι) :
    ∑ i : ι, (σ.permMatrix R) i j = 1 := by
  rw [← Equiv.sum_comp σ.symm (fun i ↦ (σ.permMatrix R) i j)]
  simp only [permMatrix_apply_eq_ite, Equiv.apply_symm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Every permutation matrix over `ℕ` is magic. -/
@[simp]
theorem isNatMagic_permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsNatMagic (σ.permMatrix ℕ) :=
  ⟨⟨1, sum_row_permMatrix σ⟩, ⟨1, sum_col_permMatrix σ⟩⟩

/-! ### Bridges to real magic matrices and doubly stochastic matrices -/

/-- Coercing a `ℕ`-magic matrix entrywise to `ℝ` yields a nonnegative real magic matrix. -/
theorem IsNatMagic.toNonnegMagic {M : Matrix ι ι ℕ} (hM : IsNatMagic M) :
    IsNonnegMagic (M.map (Nat.cast : ℕ → ℝ)) := by
  rcases hM with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  refine ⟨fun i j ↦ Nat.cast_nonneg (M i j), ⟨(r : ℝ), fun i ↦ ?_⟩, ⟨(c : ℝ), fun j ↦ ?_⟩⟩
  · simp only [Matrix.map_apply, ← Nat.cast_sum, hr i]
  · simp only [Matrix.map_apply, ← Nat.cast_sum, hc j]

/-- Every real doubly stochastic matrix is nonnegative magic. -/
theorem mem_doublyStochastic_toNonnegMagic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) : IsNonnegMagic M :=
  ⟨fun _ _ ↦ nonneg_of_mem_doublyStochastic hM,
    ⟨1, sum_row_of_mem_doublyStochastic hM⟩,
    ⟨1, sum_col_of_mem_doublyStochastic hM⟩⟩

/-- Every permutation matrix over `ℝ` is nonnegative magic. -/
@[simp]
theorem isNonnegMagic_permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsNonnegMagic (σ.permMatrix ℝ) :=
  mem_doublyStochastic_toNonnegMagic permMatrix_mem_doublyStochastic

/-! ### Common row and column sums -/

private lemma card_mul_row_sum_eq_card_mul_col_sum {R : Type*} [NonAssocSemiring R]
    {M : Matrix ι ι R} {r c : R}
    (hr : ∀ i : ι, ∑ j : ι, M i j = r) (hc : ∀ j : ι, ∑ i : ι, M i j = c) :
    (Fintype.card ι : R) * r = (Fintype.card ι : R) * c := by
  calc
    (Fintype.card ι : R) * r = ∑ _i : ι, r := by simp only [Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    _ = ∑ i : ι, ∑ j : ι, M i j := by simp_rw [hr]
    _ = ∑ j : ι, ∑ i : ι, M i j := Finset.sum_comm
    _ = ∑ _j : ι, c := by simp_rw [hc]
    _ = (Fintype.card ι : R) * c := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On a nonempty finite index type, if a matrix over `ℕ` has constant row sum `r` and constant
column sum `c`, then `r = c`. -/
theorem row_sum_eq_col_sum_of_nonempty_nat [Nonempty ι] {M : Matrix ι ι ℕ} {r c : ℕ}
    (hr : ∀ i : ι, ∑ j : ι, M i j = r) (hc : ∀ j : ι, ∑ i : ι, M i j = c) : r = c := by
  have hmul : (Fintype.card ι : ℕ) * r = (Fintype.card ι : ℕ) * c :=
    card_mul_row_sum_eq_card_mul_col_sum hr hc
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul

/-- For a `ℕ`-magic matrix, any row sum equals any column sum. -/
theorem IsNatMagic.row_sum_eq_col_sum {M : Matrix ι ι ℕ} (hM : IsNatMagic M) (i j : ι) :
    (∑ k : ι, M i k) = ∑ k : ι, M k j := by
  have : Nonempty ι := ⟨i⟩
  rcases hM with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  rw [hr i, hc j]
  exact row_sum_eq_col_sum_of_nonempty_nat hr hc

/-- Every `ℕ`-magic matrix has a single common value `s` for all row sums and all column sums. -/
theorem IsNatMagic.exists_common_sum {M : Matrix ι ι ℕ} (hM : IsNatMagic M) :
    ∃ s : ℕ, (∀ i : ι, ∑ j : ι, M i j = s) ∧ (∀ j : ι, ∑ i : ι, M i j = s) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, fun i ↦ isEmptyElim i, fun j ↦ isEmptyElim j⟩
  · rcases hM with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    have hrc : r = c := row_sum_eq_col_sum_of_nonempty_nat hr hc
    exact ⟨r, hr, fun j ↦ (hc j).trans hrc.symm⟩

/-- On a nonempty finite index type, if a matrix over `ℝ` has constant row sum `r` and constant
column sum `c`, then `r = c`. -/
theorem row_sum_eq_col_sum_of_nonempty_real [Nonempty ι] {M : Matrix ι ι ℝ} {r c : ℝ}
    (hr : ∀ i : ι, ∑ j : ι, M i j = r) (hc : ∀ j : ι, ∑ i : ι, M i j = c) : r = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard (card_mul_row_sum_eq_card_mul_col_sum hr hc)

/-- For a nonnegative real magic matrix, any row sum equals any column sum. -/
theorem IsNonnegMagic.row_sum_eq_col_sum {M : Matrix ι ι ℝ} (hM : IsNonnegMagic M) (i j : ι) :
    (∑ k : ι, M i k) = ∑ k : ι, M k j := by
  have : Nonempty ι := ⟨i⟩
  rcases hM with ⟨_, ⟨r, hr⟩, ⟨c, hc⟩⟩
  rw [hr i, hc j]
  exact row_sum_eq_col_sum_of_nonempty_real hr hc

/-- Every nonnegative real magic matrix has a single common value `s` for all row sums and all
column sums. -/
theorem IsNonnegMagic.exists_common_sum {M : Matrix ι ι ℝ} (hM : IsNonnegMagic M) :
    ∃ s : ℝ, (∀ i : ι, ∑ j : ι, M i j = s) ∧ (∀ j : ι, ∑ i : ι, M i j = s) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, fun i ↦ isEmptyElim i, fun j ↦ isEmptyElim j⟩
  · rcases hM with ⟨_, ⟨r, hr⟩, ⟨c, hc⟩⟩
    have hrc : r = c := row_sum_eq_col_sum_of_nonempty_real hr hc
    exact ⟨r, hr, fun j ↦ (hc j).trans hrc.symm⟩

/-! ### Positive-diagonal permutation existence via Hall's marriage theorem -/

omit [Fintype ι] in
private lemma exists_pos_entry_of_ne_zero {M : Matrix ι ι ℝ}
    (hNonneg : ∀ i j : ι, 0 ≤ M i j) (hne : M ≠ 0) :
    ∃ i₀ j₀ : ι, 0 < M i₀ j₀ := by
  have hEntryNe : ∃ i₀ j₀ : ι, M i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    exact hall i j
  rcases hEntryNe with ⟨i₀, j₀, hne₀⟩
  exact ⟨i₀, j₀, lt_of_le_of_ne (hNonneg i₀ j₀) (Ne.symm hne₀)⟩

/-- Every nonzero nonnegative real magic matrix admits a permutation `σ` such that every entry
`M i (σ i)` is strictly positive. -/
theorem IsNonnegMagic.exists_perm_pos {M : Matrix ι ι ℝ} (hM : IsNonnegMagic M) (hne : M ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i : ι, 0 < M i (σ i) := by
  classical
  -- Step 1: obtain the positive common row and column sum `s > 0`.
  obtain ⟨i₀, j₀, hpos₀⟩ := exists_pos_entry_of_ne_zero hM.nonneg hne
  rcases hM.exists_common_sum with ⟨s, hrow, hcol⟩
  have hs_pos : 0 < s := by
    have hle : M i₀ j₀ ≤ ∑ j : ι, M i₀ j :=
      Finset.single_le_sum (fun j _ ↦ hM.nonneg i₀ j) (Finset.mem_univ j₀)
    linarith [hrow i₀]
  -- Step 2: verify Hall's marriage condition on the positive-entry neighborhoods `t i`.
  let t : ι → Finset ι := fun i ↦ Finset.univ.filter (fun j ↦ 0 < M i j)
  have hHall : ∀ A : Finset ι, #A ≤ #(A.biUnion t) := by
    intro A
    set B : Finset ι := A.biUnion t
    have hrowB : ∀ i ∈ A, ∑ j ∈ B, M i j = s := by
      intro i hi
      rw [← hrow i]
      refine Finset.sum_subset (Finset.subset_univ B) fun j _ hjB ↦ ?_
      have hnotpos : ¬ (0 < M i j) := fun hpos ↦
        hjB (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
      exact le_antisymm (not_lt.mp hnotpos) (hM.nonneg i j)
    have hineq : (#A : ℝ) * s ≤ (#B : ℝ) * s := by
      calc
        (#A : ℝ) * s = ∑ _i ∈ A, s := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ A, ∑ j ∈ B, M i j := (Finset.sum_congr rfl hrowB).symm
        _ = ∑ j ∈ B, ∑ i ∈ A, M i j := Finset.sum_comm
        _ ≤ ∑ j ∈ B, ∑ i : ι, M i j :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hM.nonneg i j)
        _ = ∑ _j ∈ B, s := by simp_rw [hcol]
        _ = (#B : ℝ) * s := by simp only [Finset.sum_const, nsmul_eq_mul]
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hineq hs_pos)
  -- Step 3: upgrade Hall's injective system of distinct representatives to a permutation.
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  exact ⟨Equiv.ofBijective f hf_bij, fun i ↦ (Finset.mem_filter.mp (hf_mem i)).2⟩

/-- Every nonzero `ℕ`-magic matrix admits a permutation `σ` such that every entry `M i (σ i)` is
strictly positive. -/
theorem IsNatMagic.exists_perm_pos {M : Matrix ι ι ℕ} (hM : IsNatMagic M) (hne : M ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i : ι, 0 < M i (σ i) := by
  have hneR : M.map (Nat.cast : ℕ → ℝ) ≠ 0 := by
    intro h0
    apply hne
    ext i j
    exact Nat.cast_eq_zero.mp (congrFun (congrFun h0 i) j)
  obtain ⟨σ, hσ⟩ := hM.toNonnegMagic.exists_perm_pos hneR
  exact ⟨σ, fun i ↦ Nat.cast_pos.mp (hσ i)⟩

/-! ### Birkhoff–von Neumann decomposition theorems -/

private lemma peel_permMatrix_nat [DecidableEq ι] [Nonempty ι] {s : ℕ} {M : Matrix ι ι ℕ}
    (hrow : ∀ i : ι, ∑ j : ι, M i j = s + 1) (hcol : ∀ j : ι, ∑ i : ι, M i j = s + 1) :
    ∃ τ : Equiv.Perm ι,
      let M' := M - τ.permMatrix ℕ
      M' + τ.permMatrix ℕ = M ∧
        (∀ i : ι, ∑ j : ι, M' i j = s) ∧ (∀ j : ι, ∑ i : ι, M' i j = s) := by
  have hM : IsNatMagic M := ⟨⟨s + 1, hrow⟩, ⟨s + 1, hcol⟩⟩
  have hne : M ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hs0 : (0 : ℕ) = s + 1 := by
      simpa [h0] using hrow i₀
    exact Nat.succ_ne_zero s hs0.symm
  obtain ⟨τ, hτ⟩ := hM.exists_perm_pos hne
  refine ⟨τ, ?_⟩
  let P : Matrix ι ι ℕ := τ.permMatrix ℕ
  let M' : Matrix ι ι ℕ := M - P
  have hPle : ∀ i j : ι, P i j ≤ M i j := by
    intro i j
    simp only [P, permMatrix_apply_eq_ite]
    split_ifs with h
    · subst h
      exact Nat.succ_le_of_lt (hτ i)
    · exact Nat.zero_le _
  have hadd' : ∀ i j : ι, M' i j + P i j = M i j := fun i j ↦ Nat.sub_add_cancel (hPle i j)
  refine ⟨by ext i j; exact hadd' i j, ?_, ?_⟩
  · intro i
    have hsum : (∑ j : ι, M' i j) + ∑ j : ι, P i j = s + 1 := by
      rw [← Finset.sum_add_distrib]
      simpa [hadd'] using hrow i
    rw [show ∑ j : ι, P i j = 1 from sum_row_permMatrix τ i] at hsum
    exact Nat.add_right_cancel hsum
  · intro j
    have hsum : (∑ i : ι, M' i j) + ∑ i : ι, P i j = s + 1 := by
      rw [← Finset.sum_add_distrib]
      simpa [hadd'] using hcol j
    rw [show ∑ i : ι, P i j = 1 from sum_col_permMatrix τ j] at hsum
    exact Nat.add_right_cancel hsum

private lemma exists_eq_sum_permMatrix_of_common_sum [DecidableEq ι] :
    ∀ (s : ℕ) (M : Matrix ι ι ℕ),
      (∀ i : ι, ∑ j : ι, M i j = s) →
      (∀ j : ι, ∑ i : ι, M i j = s) →
      ∃ σ : Fin s → Equiv.Perm ι, M = ∑ r : Fin s, (σ r).permMatrix ℕ
  | 0, M, hrow, _ => by
    refine ⟨Fin.elim0, ?_⟩
    ext i j
    have hij : M i j = 0 := Finset.sum_eq_zero_iff.mp (hrow i) j (Finset.mem_univ j)
    simp only [hij, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  | s + 1, M, hrow, hcol => by
    rcases isEmpty_or_nonempty ι with _ | _
    · refine ⟨fun _ ↦ Equiv.refl ι, ?_⟩
      ext i
      exact isEmptyElim i
    · obtain ⟨τ, hadd, hrow', hcol'⟩ := peel_permMatrix_nat hrow hcol
      obtain ⟨σ, hσ⟩ := exists_eq_sum_permMatrix_of_common_sum s (M - τ.permMatrix ℕ) hrow' hcol'
      refine ⟨Fin.snoc σ τ, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hσ]
      exact hadd.symm

/-- **Integer Birkhoff–von Neumann theorem**: every `ℕ`-magic matrix is a finite sum of
permutation matrices. -/
theorem IsNatMagic.exists_eq_sum_permMatrix [DecidableEq ι] {M : Matrix ι ι ℕ}
    (hM : IsNatMagic M) :
    ∃ (k : ℕ) (σ : Fin k → Equiv.Perm ι), M = ∑ r : Fin k, (σ r).permMatrix ℕ := by
  obtain ⟨s, hrow, hcol⟩ := hM.exists_common_sum
  obtain ⟨σ, hσ⟩ := exists_eq_sum_permMatrix_of_common_sum s M hrow hcol
  exact ⟨s, σ, hσ⟩

/-- A matrix over `ℕ` is magic if and only if it is a finite sum of permutation matrices. -/
theorem isNatMagic_iff_exists_eq_sum_permMatrix [DecidableEq ι] {M : Matrix ι ι ℕ} :
    IsNatMagic M ↔
      ∃ (k : ℕ) (σ : Fin k → Equiv.Perm ι), M = ∑ r : Fin k, (σ r).permMatrix ℕ := by
  constructor
  · exact IsNatMagic.exists_eq_sum_permMatrix
  · rintro ⟨k, σ, rfl⟩
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, isNatMagic_zero]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact (ih (fun r ↦ σ r.castSucc)).add (isNatMagic_permMatrix (σ (Fin.last k)))

private noncomputable def posSupport (M : Matrix ι ι ℝ) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter (fun p : ι × ι ↦ 0 < M p.1 p.2)

private lemma mem_posSupport_iff {M : Matrix ι ι ℝ} {p : ι × ι} :
    p ∈ posSupport M ↔ 0 < M p.1 p.2 := by
  classical
  simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma eq_zero_of_posSupport_card_eq_zero {M : Matrix ι ι ℝ}
    (hNonneg : ∀ i j : ι, 0 ≤ M i j) (hcard : (posSupport M).card = 0) : M = 0 := by
  have hempty : posSupport M = ∅ := Finset.card_eq_zero.mp hcard
  ext i j
  have hnotpos : ¬ (0 < M i j) := fun hpos ↦ by
    have hmem : (i, j) ∈ posSupport M := mem_posSupport_iff.mpr hpos
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  exact le_antisymm (not_lt.mp hnotpos) (hNonneg i j)

private lemma peel_permMatrix_nonnegMagic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsNonnegMagic M) (hM0 : M ≠ 0) :
    ∃ (m : ℝ) (τ : Equiv.Perm ι),
      0 < m ∧ IsNonnegMagic (M - m • τ.permMatrix ℝ) ∧
        (posSupport (M - m • τ.permMatrix ℝ)).card < (posSupport M).card := by
  -- Step 1: pick a positive-diagonal permutation `τ` and minimum diagonal weight `m > 0`.
  obtain ⟨τ, hτ⟩ := hM.exists_perm_pos hM0
  have hNe : Nonempty ι := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    apply hM0
    ext i
    exact isEmptyElim i
  let S : Finset ℝ := Finset.univ.image (fun i : ι ↦ M i (τ i))
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  let m : ℝ := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hm_mem
  have hm_pos : 0 < m := hi₀ ▸ hτ i₀
  have hm_le : ∀ i : ι, m ≤ M i (τ i) := fun i ↦
    Finset.min'_le S (M i (τ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- Step 2: verify `M' = M - m • τ.permMatrix ℝ` remains nonnegative magic.
  let M' : Matrix ι ι ℝ := M - m • τ.permMatrix ℝ
  have hM'_nonneg : ∀ i j : ι, 0 ≤ M' i j := by
    intro i j
    simp only [M', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq_ite]
    split_ifs with h
    · subst h
      linarith [hm_le i]
    · linarith [hM.nonneg i j]
  have hM'_magic : IsNonnegMagic M' := by
    obtain ⟨s, hrow, hcol⟩ := hM.exists_common_sum
    refine ⟨hM'_nonneg, ⟨s - m, fun i ↦ ?_⟩, ⟨s - m, fun j ↦ ?_⟩⟩
    · simp only [M', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, sum_row_permMatrix τ i, mul_one]
    · simp only [M', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hcol j, sum_col_permMatrix τ j, mul_one]
  -- Step 3: show `posSupport M'` strictly shrinks since `(i₀, τ i₀)` becomes zero.
  have hssub : posSupport M' ⊂ posSupport M := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [mem_posSupport_iff] at hp ⊢
      have hpm : 0 ≤ m * (τ.permMatrix ℝ) p.1 p.2 :=
        mul_nonneg (le_of_lt hm_pos)
          (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
      have hle : M' p.1 p.2 ≤ M p.1 p.2 := by
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linarith
      exact lt_of_lt_of_le hp hle
    · intro heq
      have hmem : (i₀, τ i₀) ∈ posSupport M := mem_posSupport_iff.mpr (hτ i₀)
      rw [← heq, mem_posSupport_iff] at hmem
      have hzero : M' i₀ (τ i₀) = 0 := by
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq_ite,
          ↓reduceIte, mul_one, hi₀, sub_self]
      linarith
  exact ⟨m, τ, hm_pos, hM'_magic, Finset.card_lt_card hssub⟩

private lemma exists_eq_sum_smul_permMatrix_aux [DecidableEq ι] :
    ∀ (n : ℕ) (M : Matrix ι ι ℝ),
      IsNonnegMagic M →
      (posSupport M).card ≤ n →
      ∃ (k : ℕ) (c : Fin k → ℝ) (σ : Fin k → Equiv.Perm ι),
        (∀ r, 0 ≤ c r) ∧ M = ∑ r : Fin k, c r • (σ r).permMatrix ℝ
  | 0, M, hM, hcard => by
    have hM0 : M = 0 := eq_zero_of_posSupport_card_eq_zero hM.nonneg (Nat.eq_zero_of_le_zero hcard)
    refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, ?_⟩
    simp only [hM0, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, M, hM, hcard => by
    by_cases hM0 : M = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, ?_⟩
      simp only [hM0, Finset.univ_eq_empty, Finset.sum_empty]
    · obtain ⟨m, τ, hm_pos, hM'_magic, hlt⟩ := peel_permMatrix_nonnegMagic hM hM0
      have hcard' : (posSupport (M - m • τ.permMatrix ℝ)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le hlt hcard)
      obtain ⟨k, c, σ, hc, hM'eq⟩ :=
        exists_eq_sum_smul_permMatrix_aux n (M - m • τ.permMatrix ℝ) hM'_magic hcard'
      refine ⟨k + 1, Fin.snoc c m, Fin.snoc σ τ, ?_, ?_⟩
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa using le_of_lt hm_pos
        · intro r'
          simpa using hc r'
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hM'eq, sub_add_cancel]

/-- **Birkhoff–von Neumann cone theorem**: every nonnegative real magic matrix is a finite
nonnegative linear combination of permutation matrices. -/
theorem IsNonnegMagic.exists_eq_sum_smul_permMatrix [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsNonnegMagic M) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (σ : Fin k → Equiv.Perm ι),
      (∀ r, 0 ≤ c r) ∧ M = ∑ r : Fin k, c r • (σ r).permMatrix ℝ :=
  exists_eq_sum_smul_permMatrix_aux (posSupport M).card M hM le_rfl

/-- A matrix over `ℝ` is nonnegative magic if and only if it is a finite nonnegative linear
combination of permutation matrices. -/
theorem isNonnegMagic_iff_exists_eq_sum_smul_permMatrix [DecidableEq ι] {M : Matrix ι ι ℝ} :
    IsNonnegMagic M ↔
      ∃ (k : ℕ) (c : Fin k → ℝ) (σ : Fin k → Equiv.Perm ι),
        (∀ r, 0 ≤ c r) ∧ M = ∑ r : Fin k, c r • (σ r).permMatrix ℝ := by
  constructor
  · exact IsNonnegMagic.exists_eq_sum_smul_permMatrix
  · rintro ⟨k, c, σ, hc, rfl⟩
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, isNonnegMagic_zero]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact (ih (fun r ↦ c r.castSucc) (fun r ↦ σ r.castSucc) (fun r ↦ hc r.castSucc)).add
        ((isNonnegMagic_permMatrix (σ (Fin.last k))).smul (hc (Fin.last k)))

/-- **Birkhoff–von Neumann theorem for doubly stochastic matrices**: every doubly stochastic
real matrix on a nonempty finite index type is a convex combination of permutation matrices. -/
theorem exists_eq_convex_sum_permMatrix_of_mem_doublyStochastic [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (σ : Fin k → Equiv.Perm ι),
      (∀ r, 0 ≤ c r) ∧ (∑ r, c r = 1) ∧ M = ∑ r : Fin k, c r • (σ r).permMatrix ℝ := by
  obtain ⟨k, c, σ, hc, hMeq⟩ :=
    (mem_doublyStochastic_toNonnegMagic hM).exists_eq_sum_smul_permMatrix
  refine ⟨k, c, σ, hc, ?_, hMeq⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow : ∑ j : ι, M i₀ j = 1 := sum_row_of_mem_doublyStochastic hM i₀
  calc
    ∑ r : Fin k, c r = ∑ r : Fin k, c r * ∑ j : ι, (σ r).permMatrix ℝ i₀ j := by
      simp only [sum_row_permMatrix, mul_one]
    _ = ∑ r : Fin k, ∑ j : ι, c r * (σ r).permMatrix ℝ i₀ j := by
      simp only [Finset.mul_sum]
    _ = ∑ j : ι, ∑ r : Fin k, c r * (σ r).permMatrix ℝ i₀ j := Finset.sum_comm
    _ = ∑ j : ι, M i₀ j := by
      rw [hMeq]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = 1 := hrow

/-! ### Concrete positive and negative examples -/

/-- Non-vacuity example: there exists a nontrivial `3 × 3` `ℕ`-magic matrix with common line sum
`10`. -/
theorem exists_isNatMagic_ne_zero_finThree :
    ∃ M : Matrix (Fin 3) (Fin 3) ℕ, IsNatMagic M ∧ M ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![2, 7, 1], ![0, 1, 9], ![8, 2, 0]]
  refine ⟨M, ⟨⟨10, fun i ↦ ?_⟩, ⟨10, fun j ↦ ?_⟩⟩, ?_⟩
  · fin_cases i <;> decide
  · fin_cases j <;> decide
  · intro h0
    have h00 : M 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero] at h00
    exact Nat.succ_ne_zero 1 h00

/-- Sharpness counterexample for `PaperLib.Matrix.IsNatMagic`: constant row sums alone do not
imply column sums are equal. -/
theorem exists_not_isNatMagic_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ i : Fin 2, ∑ j : Fin 2, M i j = 3) ∧ ¬ IsNatMagic M := by
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 2], ![3, 0]]
  refine ⟨M, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> decide
  · rintro ⟨_, ⟨c, hc⟩⟩
    have hc0 : ∑ i : Fin 2, M i 0 = 4 := by decide
    have hc1 : ∑ i : Fin 2, M i 1 = 2 := by decide
    have h4 : (4 : ℕ) = c := hc0.symm.trans (hc 0)
    have h2 : (2 : ℕ) = c := hc1.symm.trans (hc 1)
    omega

/-- Sharpness counterexample for `PaperLib.Matrix.IsNonnegMagic`: equal row and column sums alone
do not imply entrywise nonnegativity. -/
theorem exists_not_isNonnegMagic_constantSums_finTwo :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i : Fin 2, ∑ j : Fin 2, M i j = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, M i j = 1) ∧
      ¬ IsNonnegMagic M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![2, -1]]
  refine ⟨M, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [M, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [M, Fin.sum_univ_two]
  · rintro ⟨hnonneg, _, _⟩
    have h00 : (0 : ℝ) ≤ M 0 0 := hnonneg 0 0
    norm_num [M] at h00

end PaperLib.Matrix
