/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Balanced Assignment Reductions, Zero-Line Covers, and Kuhn–Munkres Dual Shifts

Let `ι` be a finite index type and `α` a linearly ordered additive commutative group. An instance
of the **balanced assignment problem** is a square cost function `M : ι → ι → α`, and the objective
is to minimize `permAssignmentCost M σ = ∑ i, M i (σ i)` over all permutations `σ : Equiv.Perm ι`.
This module develops the algebraic and combinatorial foundations of the matrix-reduction
formulation of the Kuhn–Munkres (Hungarian) method under standard Lean axioms:

1. **Permutation cost and optimal assignments**: `permAssignmentCost`, `IsOptimalPermAssignment`,
   and `minPermAssignmentCost`, together with existence and characterization of optimal bijections.
2. **Row and column reductions**: subtracting row minima (`rowReduce`) and column minima
   (`colReduce`) produces a nonnegative reduced matrix `reduceMatrix M` containing at least one
   zero in every row and every column, while shifting every permutation's cost by the uniform
   constant `∑ i, rowMin M i + ∑ j, colMin (rowReduce M) j`.
3. **Zero-line covers and König–Munkres optimality criterion**: via Hall's marriage theorem, every
   zero-line cover `L : ZeroLineCover ι` of `M` has size `Fintype.card ι ≤ L.size` if and only if
   `M` admits a zero-entry permutation `σ` (`∀ i, M i (σ i) = 0`), which is optimal whenever `M`
   is entrywise nonnegative.
4. **Uncovered-minimum dual line adjustment**: whenever a zero-line cover `L` satisfies
   `L.size < Fintype.card ι`, the set of uncovered index pairs is nonempty, its minimum entry `δ`
   is strictly positive on entrywise nonnegative matrices, and subtracting `δ` from uncovered rows
   while adding `δ` to covered columns (`lineAdjust`) preserves entrywise nonnegativity, creates at
   least one uncovered zero, and shifts all permutation costs by a uniform constant.

## Main definitions

* `PaperLib.Assignment.permAssignmentCost`: total cost `∑ i, M i (σ i)` of a bijection `σ`.
* `PaperLib.Assignment.IsOptimalPermAssignment`: optimality of `σ` among all permutations of `ι`.
* `PaperLib.Assignment.minPermAssignmentCost`: minimum assignment cost over `Equiv.Perm ι`.
* `PaperLib.Assignment.rowMin`, `PaperLib.Assignment.rowReduce`, `PaperLib.Assignment.colMin`,
  `PaperLib.Assignment.colReduce`, `PaperLib.Assignment.reduceMatrix`: row and column reductions.
* `PaperLib.Assignment.ZeroLineCover`: pair of row and column `Finset`s covering zero entries.
* `PaperLib.Assignment.uncoveredPairs`, `PaperLib.Assignment.minUncovered`,
  `PaperLib.Assignment.lineAdjust`: uncovered index pairs, minimum uncovered entry, and Munkres
  dual line adjustment.

## Main results

* `PaperLib.Assignment.exists_isOptimalPermAssignment`,
  `PaperLib.Assignment.isOptimalPermAssignment_iff_eq_min`: existence and minimum-value
  characterization of optimal assignments.
* `PaperLib.Assignment.reduceMatrix_nonneg`,
  `PaperLib.Assignment.exists_reduceMatrix_row_eq_zero`,
  `PaperLib.Assignment.exists_reduceMatrix_col_eq_zero`,
  `PaperLib.Assignment.permAssignmentCost_reduceMatrix`,
  `PaperLib.Assignment.isOptimalPermAssignment_reduceMatrix_iff`: nonnegativity, row/column zero
  existence, and optimality invariance of `reduceMatrix`.
* `PaperLib.Assignment.forall_coversZeros_card_le_iff_exists_zero_perm`,
  `PaperLib.Assignment.isOptimalPermAssignment_of_nonneg_of_eq_zero`: König–Munkres line-cover
  characterization of zero-cost permutations and optimality on nonnegative matrices.
* `PaperLib.Assignment.minUncovered_pos`, `PaperLib.Assignment.lineAdjust_nonneg`,
  `PaperLib.Assignment.exists_uncovered_lineAdjust_eq_zero`,
  `PaperLib.Assignment.permAssignmentCost_lineAdjust`,
  `PaperLib.Assignment.isOptimalPermAssignment_lineAdjust_iff`: positivity, nonnegativity
  preservation, zero creation, and uniform cost shift of the uncovered-minimum line adjustment.

## References

* H. W. Kuhn (1955), *The Hungarian Method for the assignment problem*, Naval Research Logistics
  Quarterly 2(1–2), 83–97, doi:10.1002/nav.3800020109.
* J. Munkres (1957), *Algorithms for the Assignment and Transportation Problems*, Journal of the
  Society for Industrial and Applied Mathematics 5(1), 32–38, doi:10.1137/0105003.
* D. König (1931), *Gráfok és mátrixok*, Matematikai és Fizikai Lapok 38, 116–119.
* A. Schrijver (2003), *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Chapter 17,
  Springer-Verlag, Berlin, ISBN 978-3-540-44389-6.

## Tags

assignment problem, Hungarian algorithm, Kuhn-Munkres, König theorem, bipartite matching, duality
-/

public section

namespace PaperLib.Assignment

universe u v

section PermCost

variable {ι : Type u} {α : Type v}

/-- Total cost `∑ i, M i (σ i)` of assigning each row `i : ι` to column `σ i` under `M`. -/
@[expose] def permAssignmentCost [Fintype ι] [AddCommMonoid α]
    (M : ι → ι → α) (σ : Equiv.Perm ι) : α :=
  ∑ i, M i (σ i)

/-- On an empty index type, every permutation assignment has cost `0`. -/
@[simp]
theorem permAssignmentCost_of_isEmpty [Fintype ι] [IsEmpty ι] [AddCommMonoid α]
    (M : ι → ι → α) (σ : Equiv.Perm ι) : permAssignmentCost M σ = 0 := by
  simp [permAssignmentCost]

/-- Adding a row potential `u i` and a column potential `v j` shifts every permutation's assignment
cost by the constant `∑ i, u i + ∑ j, v j`, independent of the permutation `σ`. -/
theorem permAssignmentCost_add_potentials [Fintype ι] [AddCommMonoid α]
    (M : ι → ι → α) (u v : ι → α) (σ : Equiv.Perm ι) :
    permAssignmentCost (fun i j ↦ M i j + u i + v j) σ =
      permAssignmentCost M σ + ∑ i, u i + ∑ j, v j := by
  simp only [permAssignmentCost, Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ v]

/-- A permutation `σ : Equiv.Perm ι` is an optimal assignment for `M` if its cost is less than or
equal to the cost of every permutation `τ : Equiv.Perm ι`. -/
@[expose] def IsOptimalPermAssignment [Fintype ι] [AddCommMonoid α] [LE α]
    (M : ι → ι → α) (σ : Equiv.Perm ι) : Prop :=
  ∀ τ : Equiv.Perm ι, permAssignmentCost M σ ≤ permAssignmentCost M τ

/-- Characterization of `IsOptimalPermAssignment` by universal comparison over `Equiv.Perm ι`. -/
theorem isOptimalPermAssignment_iff [Fintype ι] [AddCommMonoid α] [LE α]
    {M : ι → ι → α} {σ : Equiv.Perm ι} :
    IsOptimalPermAssignment M σ ↔
      ∀ τ : Equiv.Perm ι, permAssignmentCost M σ ≤ permAssignmentCost M τ :=
  Iff.rfl

/-- Minimum assignment cost `min_{σ ∈ Perm ι} ∑ i, M i (σ i)` over all permutations of `ι`. -/
@[expose] def minPermAssignmentCost [Fintype ι] [DecidableEq ι] [AddCommMonoid α] [LinearOrder α]
    (M : ι → ι → α) : α :=
  Finset.univ.inf' ⟨1, Finset.mem_univ 1⟩ (permAssignmentCost M)

/-- The minimum assignment cost is bounded above by the cost of every permutation `σ`. -/
theorem minPermAssignmentCost_le [Fintype ι] [DecidableEq ι] [AddCommMonoid α] [LinearOrder α]
    (M : ι → ι → α) (σ : Equiv.Perm ι) :
    minPermAssignmentCost M ≤ permAssignmentCost M σ :=
  Finset.inf'_le (permAssignmentCost M) (Finset.mem_univ σ)

/-- Greatest-lower-bound property of `minPermAssignmentCost`. -/
theorem le_minPermAssignmentCost [Fintype ι] [DecidableEq ι] [AddCommMonoid α] [LinearOrder α]
    {M : ι → ι → α} {b : α} (hb : ∀ σ : Equiv.Perm ι, b ≤ permAssignmentCost M σ) :
    b ≤ minPermAssignmentCost M :=
  Finset.le_inf' _ _ fun σ _ ↦ hb σ

/-- Every square cost table over a finite type admits an optimal permutation attaining
`minPermAssignmentCost M`. -/
theorem exists_isOptimalPermAssignment [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    [LinearOrder α] (M : ι → ι → α) :
    ∃ σ : Equiv.Perm ι,
      IsOptimalPermAssignment M σ ∧ permAssignmentCost M σ = minPermAssignmentCost M := by
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_inf' (⟨1,
      Finset.mem_univ 1⟩ : (Finset.univ : Finset (Equiv.Perm ι)).Nonempty)
      (permAssignmentCost M)
  refine ⟨σ, fun τ ↦ ?_, hσ.symm⟩
  rw [← hσ]
  exact minPermAssignmentCost_le M τ

/-- A permutation is optimal if and only if its cost equals `minPermAssignmentCost M`. -/
theorem isOptimalPermAssignment_iff_eq_min [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    [LinearOrder α] (M : ι → ι → α) (σ : Equiv.Perm ι) :
    IsOptimalPermAssignment M σ ↔ permAssignmentCost M σ = minPermAssignmentCost M := by
  constructor
  · intro h
    exact le_antisymm (le_minPermAssignmentCost h) (minPermAssignmentCost_le M σ)
  · intro h τ
    rw [h]
    exact minPermAssignmentCost_le M τ

/-- On an entrywise nonnegative cost matrix, any permutation selecting exclusively zero-cost
entries is optimal and certifies `minPermAssignmentCost M = 0`. -/
theorem isOptimalPermAssignment_of_nonneg_of_eq_zero [Fintype ι] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedAddMonoid α] {M : ι → ι → α} {σ : Equiv.Perm ι}
    (hM : ∀ i j, 0 ≤ M i j) (hσ : ∀ i, M i (σ i) = 0) :
    IsOptimalPermAssignment M σ := by
  intro τ
  have hzero : permAssignmentCost M σ = 0 := by
    simp [permAssignmentCost, hσ]
  rw [hzero]
  exact Finset.sum_nonneg fun i _ ↦ hM i (τ i)

/-- On an entrywise nonnegative cost matrix, existence of a zero-cost permutation forces
`minPermAssignmentCost M = 0`. -/
theorem minPermAssignmentCost_eq_zero_of_exists_zero_perm [Fintype ι] [DecidableEq ι]
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α] {M : ι → ι → α}
    (hM : ∀ i j, 0 ≤ M i j) (hσ : ∃ σ : Equiv.Perm ι, ∀ i, M i (σ i) = 0) :
    minPermAssignmentCost M = 0 := by
  obtain ⟨σ, hσ0⟩ := hσ
  have hcost : permAssignmentCost M σ = 0 := by simp [permAssignmentCost, hσ0]
  rw [← hcost]
  exact ((isOptimalPermAssignment_iff_eq_min M σ).mp
    (isOptimalPermAssignment_of_nonneg_of_eq_zero hM hσ0)).symm

end PermCost

section MatrixReductionOrder

variable {ι : Type u} {α : Type v} [Fintype ι] [Nonempty ι] [LinearOrder α]

/-- Minimum entry `min_j M i j` in row `i`. -/
@[expose] def rowMin (M : ι → ι → α) (i : ι) : α :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ M i j)

/-- Minimum entry `min_i M i j` in column `j`. -/
@[expose] def colMin (M : ι → ι → α) (j : ι) : α :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ M i j)

/-- Every row minimum is bounded above by all entries in that row. -/
theorem rowMin_le (M : ι → ι → α) (i j : ι) : rowMin M i ≤ M i j :=
  Finset.inf'_le (fun k ↦ M i k) (Finset.mem_univ j)

/-- Every column minimum is bounded above by all entries in that column. -/
theorem colMin_le (M : ι → ι → α) (i j : ι) : colMin M j ≤ M i j :=
  Finset.inf'_le (fun k ↦ M k j) (Finset.mem_univ i)

/-- If `M` is entrywise nonnegative, every row minimum is nonnegative. -/
theorem rowMin_nonneg [Zero α] {M : ι → ι → α} (hM : ∀ i j, 0 ≤ M i j) (i : ι) :
    0 ≤ rowMin M i :=
  Finset.le_inf' _ _ fun j _ ↦ hM i j

/-- If `M` is entrywise nonnegative, every column minimum is nonnegative. -/
theorem colMin_nonneg [Zero α] {M : ι → ι → α} (hM : ∀ i j, 0 ≤ M i j) (j : ι) :
    0 ≤ colMin M j :=
  Finset.le_inf' _ _ fun i _ ↦ hM i j

end MatrixReductionOrder

section MatrixReductionGroup

variable {ι : Type u} {α : Type v} [Fintype ι] [Nonempty ι] [AddCommGroup α] [LinearOrder α]

/-- Row-reduced matrix `(M i j - rowMin M i)`. -/
@[expose] def rowReduce (M : ι → ι → α) (i j : ι) : α :=
  M i j - rowMin M i

/-- Column-reduced matrix `(M i j - colMin M j)`. -/
@[expose] def colReduce (M : ι → ι → α) (i j : ι) : α :=
  M i j - colMin M j

/-- Two-stage Kuhn–Munkres reduced matrix obtained by row reduction followed by column reduction. -/
@[expose] def reduceMatrix (M : ι → ι → α) : ι → ι → α :=
  colReduce (rowReduce M)

/-- Every row of `rowReduce M` contains at least one zero entry. -/
theorem exists_rowReduce_eq_zero (M : ι → ι → α) (i : ι) : ∃ j, rowReduce M i j = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ M i k)
  exact ⟨j, sub_eq_zero.mpr hj.symm⟩

/-- Every column of `colReduce M` contains at least one zero entry. -/
theorem exists_colReduce_eq_zero (M : ι → ι → α) (j : ι) : ∃ i, colReduce M i j = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ M k j)
  exact ⟨i, sub_eq_zero.mpr hi.symm⟩

/-- Every column of `reduceMatrix M` contains at least one zero entry. -/
theorem exists_reduceMatrix_col_eq_zero (M : ι → ι → α) (j : ι) :
    ∃ i, reduceMatrix M i j = 0 :=
  exists_colReduce_eq_zero (rowReduce M) j

/-- Row-and-column reduction shifts every permutation's cost by the exact sum of subtracted row
and column minima. -/
theorem permAssignmentCost_reduceMatrix (M : ι → ι → α) (σ : Equiv.Perm ι) :
    permAssignmentCost (reduceMatrix M) σ +
        (∑ i, rowMin M i + ∑ j, colMin (rowReduce M) j) =
      permAssignmentCost M σ := by
  simp only [permAssignmentCost, reduceMatrix, colReduce, rowReduce, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (colMin (rowReduce M))]
  abel

end MatrixReductionGroup

section MatrixReductionOrderedGroup

variable {ι : Type u} {α : Type v} [Fintype ι] [Nonempty ι]
  [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Row reduction produces an entrywise nonnegative matrix. -/
theorem rowReduce_nonneg (M : ι → ι → α) (i j : ι) : 0 ≤ rowReduce M i j :=
  sub_nonneg.mpr (rowMin_le M i j)

/-- Column reduction produces an entrywise nonnegative matrix. -/
theorem colReduce_nonneg (M : ι → ι → α) (i j : ι) : 0 ≤ colReduce M i j :=
  sub_nonneg.mpr (colMin_le M i j)

/-- The combined row-and-column reduced matrix `reduceMatrix M` is entrywise nonnegative. -/
theorem reduceMatrix_nonneg (M : ι → ι → α) (i j : ι) : 0 ≤ reduceMatrix M i j :=
  colReduce_nonneg (rowReduce M) i j

/-- Every row of `reduceMatrix M` retains at least one zero entry after column reduction. -/
theorem exists_reduceMatrix_row_eq_zero (M : ι → ι → α) (i : ι) :
    ∃ j, reduceMatrix M i j = 0 := by
  obtain ⟨j, hj⟩ := exists_rowReduce_eq_zero M i
  refine ⟨j, ?_⟩
  have hle : colMin (rowReduce M) j ≤ 0 := hj ▸ colMin_le (rowReduce M) i j
  have hge : 0 ≤ colMin (rowReduce M) j := colMin_nonneg (rowReduce_nonneg M) j
  have hcol : colMin (rowReduce M) j = 0 := le_antisymm hle hge
  simp [reduceMatrix, colReduce, hj, hcol]

/-- Optimal assignments of `reduceMatrix M` coincide with optimal assignments of `M`. -/
theorem isOptimalPermAssignment_reduceMatrix_iff (M : ι → ι → α) (σ : Equiv.Perm ι) :
    IsOptimalPermAssignment (reduceMatrix M) σ ↔ IsOptimalPermAssignment M σ := by
  constructor
  · intro h τ
    rw [← permAssignmentCost_reduceMatrix M σ, ← permAssignmentCost_reduceMatrix M τ]
    exact add_le_add_left (h τ) _
  · intro h τ
    have hle := h τ
    rw [← permAssignmentCost_reduceMatrix M σ, ← permAssignmentCost_reduceMatrix M τ] at hle
    exact le_of_add_le_add_right hle

/-- The minimum assignment cost of `M` splits into `minPermAssignmentCost (reduceMatrix M)` plus
the extracted row and column reduction potentials. -/
theorem minPermAssignmentCost_reduceMatrix [DecidableEq ι] (M : ι → ι → α) :
    minPermAssignmentCost (reduceMatrix M) +
        (∑ i, rowMin M i + ∑ j, colMin (rowReduce M) j) =
      minPermAssignmentCost M := by
  obtain ⟨σ, hopt, hmin⟩ := exists_isOptimalPermAssignment (reduceMatrix M)
  have hoptM : IsOptimalPermAssignment M σ :=
    (isOptimalPermAssignment_reduceMatrix_iff M σ).mp hopt
  rw [← hmin, ← (isOptimalPermAssignment_iff_eq_min M σ).mp hoptM]
  exact permAssignmentCost_reduceMatrix M σ

end MatrixReductionOrderedGroup

section ZeroLineCover

variable {ι : Type u} {α : Type v}

/-- A pair of horizontal (row) and vertical (column) line sets in an `ι × ι` matrix. -/
@[ext]
structure ZeroLineCover (ι : Type u) where
  /-- Covered row indices. -/
  rows : Finset ι
  /-- Covered column indices. -/
  cols : Finset ι
  deriving DecidableEq

/-- Total number of covering lines `rows.card + cols.card`. -/
@[expose] def ZeroLineCover.size (L : ZeroLineCover ι) : ℕ :=
  L.rows.card + L.cols.card

/-- Simplification rule for the size of an explicit `ZeroLineCover`. -/
@[simp]
theorem ZeroLineCover.size_mk (rows cols : Finset ι) :
    (ZeroLineCover.mk rows cols).size = rows.card + cols.card :=
  rfl

/-- The empty line cover `⟨∅, ∅⟩` provides a canonical `ZeroLineCover`. -/
instance instInhabitedZeroLineCover : Inhabited (ZeroLineCover ι) :=
  ⟨⟨∅, ∅⟩⟩

/-- `L` covers all zero entries of `M` if every `(i, j)` with `M i j = 0` has `i ∈ L.rows` or
`j ∈ L.cols`. -/
@[expose] def ZeroLineCover.CoversZeros [Zero α] (L : ZeroLineCover ι) (M : ι → ι → α) : Prop :=
  ∀ i j, M i j = 0 → i ∈ L.rows ∨ j ∈ L.cols

/-- Covering every row covers all zeros of any matrix `M` with `Fintype.card ι` lines. -/
theorem coversZeros_univ_rows [Fintype ι] [Zero α] (M : ι → ι → α) :
    (ZeroLineCover.mk Finset.univ ∅).CoversZeros M ∧
      (ZeroLineCover.mk (Finset.univ : Finset ι) ∅).size = Fintype.card ι :=
  ⟨fun i _ _ ↦ Or.inl (Finset.mem_univ i), by simp⟩

/-- **König–Munkres Zero-Line-Cover Theorem**: every zero-line cover of `M` uses at least
`Fintype.card ι` lines if and only if `M` admits a permutation `σ` selecting exclusively zero
entries (`∀ i, M i (σ i) = 0`). -/
theorem forall_coversZeros_card_le_iff_exists_zero_perm [Fintype ι] [Zero α] {M : ι → ι → α} :
    (∀ L : ZeroLineCover ι, L.CoversZeros M → Fintype.card ι ≤ L.size) ↔
      ∃ σ : Equiv.Perm ι, ∀ i, M i (σ i) = 0 := by
  classical
  constructor
  · intro hcover
    let t : ι → Finset ι := fun i ↦ Finset.univ.filter (fun j ↦ M i j = 0)
    have hHall : ∀ S : Finset ι, S.card ≤ (S.biUnion t).card := by
      intro S
      let L : ZeroLineCover ι := ⟨Finset.univ \ S, S.biUnion t⟩
      have hL : L.CoversZeros M := by
        intro i j hij
        by_cases hi : i ∈ S
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          hij⟩⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      have hsz := hcover L hL
      have hsdiff : (Finset.univ \ S).card = Fintype.card ι - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have hSle : S.card ≤ Fintype.card ι := S.card_le_univ
      dsimp only [ZeroLineCover.size, L] at hsz
      omega
    obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i ↦ ?_⟩
    simpa [t] using hft i
  · rintro ⟨σ, hσ⟩ L hL
    have huniv : (Finset.univ : Finset ι) ⊆ L.rows ∪ L.cols.image σ.symm := by
      intro i _
      rcases hL i (σ i) (hσ i) with hi | hj
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ i, hj, by simp⟩)
    calc
      Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ ≤ (L.rows ∪ L.cols.image σ.symm).card := Finset.card_le_card huniv
      _ ≤ L.rows.card + (L.cols.image σ.symm).card := Finset.card_union_le _ _
      _ ≤ L.rows.card + L.cols.card := Nat.add_le_add_left Finset.card_image_le _
      _ = L.size := rfl

/-- Set of index pairs `(i, j)` uncovered by `L` (`i ∉ L.rows` and `j ∉ L.cols`). -/
@[expose] def uncoveredPairs [Fintype ι] [DecidableEq ι] (L : ZeroLineCover ι) : Finset (ι × ι) :=
  (Finset.univ \ L.rows) ×ˢ (Finset.univ \ L.cols)

/-- Membership in `uncoveredPairs L` holds iff the row is outside `L.rows` and the column is
outside `L.cols`. -/
@[simp]
theorem mem_uncoveredPairs [Fintype ι] [DecidableEq ι] {L : ZeroLineCover ι} {p : ι × ι} :
    p ∈ uncoveredPairs L ↔ p.1 ∉ L.rows ∧ p.2 ∉ L.cols := by
  simp [uncoveredPairs]

/-- Whenever `L.size < Fintype.card ι`, at least one matrix position `(i, j)` is uncovered. -/
theorem uncoveredPairs_nonempty_of_size_lt [Fintype ι] [DecidableEq ι] {L : ZeroLineCover ι}
    (h : L.size < Fintype.card ι) : (uncoveredPairs L).Nonempty := by
  have hr : L.rows.card < Fintype.card ι := by
    dsimp only [ZeroLineCover.size] at h
    omega
  have hc : L.cols.card < Fintype.card ι := by
    dsimp only [ZeroLineCover.size] at h
    omega
  have hr_ne : (Finset.univ \ L.rows).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ L.rows),
      Finset.card_univ]
    omega
  have hc_ne : (Finset.univ \ L.cols).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ L.cols),
      Finset.card_univ]
    omega
  exact hr_ne.product hc_ne

/-- Minimum uncovered entry `min_{(i, j) ∉ L} M i j` when `L.size < Fintype.card ι`. -/
@[expose] def minUncovered [Fintype ι] [DecidableEq ι] [LinearOrder α] (M : ι → ι → α)
    {L : ZeroLineCover ι} (h : L.size < Fintype.card ι) : α :=
  (uncoveredPairs L).inf' (uncoveredPairs_nonempty_of_size_lt h) (fun p ↦ M p.1 p.2)

/-- `minUncovered M h` bounds every uncovered matrix entry from below. -/
theorem minUncovered_le [Fintype ι] [DecidableEq ι] [LinearOrder α] (M : ι → ι → α)
    {L : ZeroLineCover ι} (h : L.size < Fintype.card ι) {i j : ι}
    (hi : i ∉ L.rows) (hj : j ∉ L.cols) :
    minUncovered M h ≤ M i j := by
  unfold minUncovered
  exact Finset.inf'_le (fun p : ι × ι ↦ M p.1 p.2) (mem_uncoveredPairs (p := (i, j)).mpr ⟨hi, hj⟩)

/-- On an entrywise nonnegative matrix whose zeros are covered by `L`, the minimum uncovered entry
`minUncovered M h` is strictly positive. -/
theorem minUncovered_pos [Fintype ι] [DecidableEq ι] [Zero α] [LinearOrder α] {M : ι → ι → α}
    {L : ZeroLineCover ι} (hM : ∀ i j, 0 ≤ M i j) (hcov : L.CoversZeros M)
    (h : L.size < Fintype.card ι) :
    0 < minUncovered M h := by
  obtain ⟨⟨i, j⟩, hp, hmin⟩ :=
    Finset.exists_mem_eq_inf' (uncoveredPairs_nonempty_of_size_lt h) (fun p : ι × ι ↦ M p.1 p.2)
  obtain ⟨hi, hj⟩ := mem_uncoveredPairs.mp hp
  have hne : M i j ≠ 0 := fun hz ↦ (hcov i j hz).elim hi hj
  unfold minUncovered
  rw [hmin]
  exact lt_of_le_of_ne (hM i j) hne.symm

/-- Kuhn–Munkres Step-4 dual matrix adjustment: subtract `δ` from every uncovered row (`i ∉ L.rows`)
and add `δ` to every covered column (`j ∈ L.cols`). -/
@[expose] def lineAdjust [DecidableEq ι] [AddCommGroup α] (M : ι → ι → α) (L : ZeroLineCover ι)
    (δ : α) (i j : ι) : α :=
  M i j - (if i ∈ L.rows then 0 else δ) + (if j ∈ L.cols then δ else 0)

/-- `lineAdjust` preserves entrywise nonnegativity whenever `0 ≤ δ` and `δ` is at most every
uncovered entry of `M`. -/
theorem lineAdjust_nonneg [DecidableEq ι] [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {M : ι → ι → α} {L : ZeroLineCover ι} {δ : α}
    (hM : ∀ i j, 0 ≤ M i j) (hδ : 0 ≤ δ)
    (huncov : ∀ i ∉ L.rows, ∀ j ∉ L.cols, δ ≤ M i j) (i j : ι) :
    0 ≤ lineAdjust M L δ i j := by
  unfold lineAdjust
  by_cases hi : i ∈ L.rows <;> by_cases hj : j ∈ L.cols <;>
    simp only [hi, hj, ↓reduceIte, sub_zero, add_zero, sub_add_cancel, sub_nonneg]
  · exact add_nonneg (hM i j) hδ
  · exact hM i j
  · exact hM i j
  · exact huncov i hi j hj

/-- Adjusting `M` by `minUncovered M h` creates at least one zero among the previously uncovered
positions. -/
theorem exists_uncovered_lineAdjust_eq_zero [Fintype ι] [DecidableEq ι]
    [AddCommGroup α] [LinearOrder α]
    (M : ι → ι → α) {L : ZeroLineCover ι} (h : L.size < Fintype.card ι) :
    ∃ p ∈ uncoveredPairs L, lineAdjust M L (minUncovered M h) p.1 p.2 = 0 := by
  obtain ⟨⟨i, j⟩, hp, hmin⟩ :=
    Finset.exists_mem_eq_inf' (uncoveredPairs_nonempty_of_size_lt h) (fun p : ι × ι ↦ M p.1 p.2)
  obtain ⟨hi, hj⟩ := mem_uncoveredPairs.mp hp
  refine ⟨(i, j), hp, ?_⟩
  unfold minUncovered
  simp [lineAdjust, hi, hj, hmin]

/-- Under `lineAdjust M L δ`, every permutation's cost changes by the uniform shift
`- (Fintype.card ι - L.rows.card) • δ + L.cols.card • δ`. -/
theorem permAssignmentCost_lineAdjust [Fintype ι] [DecidableEq ι] [AddCommGroup α]
    (M : ι → ι → α) (L : ZeroLineCover ι) (δ : α) (σ : Equiv.Perm ι) :
    permAssignmentCost (lineAdjust M L δ) σ =
      permAssignmentCost M σ - (Fintype.card ι - L.rows.card) • δ + L.cols.card • δ := by
  simp only [permAssignmentCost, lineAdjust, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun j ↦ if j ∈ L.cols then δ else 0)]
  have hrows : (∑ i : ι, if i ∈ L.rows then (0 : α) else δ) =
      (Fintype.card ι - L.rows.card) • δ := by
    have heq : (∑ i : ι, if i ∈ L.rows then (0 : α) else δ) =
        ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ L.rows), δ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ L.rows <;> simp [hi]
    have hcard : (Finset.univ.filter (fun i : ι ↦ i ∉ L.rows)).card =
        Fintype.card ι - L.rows.card := by
      have hsdiff : Finset.univ.filter (fun i : ι ↦ i ∉ L.rows) = Finset.univ \ L.rows := by
        ext x; simp
      rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ L.rows), Finset.card_univ]
    rw [heq, Finset.sum_const, hcard]
  have hcols : (∑ j : ι, if j ∈ L.cols then δ else 0) = L.cols.card • δ := by
    have heq : (∑ j : ι, if j ∈ L.cols then δ else 0) =
        ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ j ∈ L.cols), δ := by
      rw [Finset.sum_filter]
    have hcard : Finset.univ.filter (fun j : ι ↦ j ∈ L.cols) = L.cols := by
      ext x; simp
    rw [heq, hcard, Finset.sum_const]
  rw [hrows, hcols]

/-- Optimal permutations are invariant under `lineAdjust M L δ`. -/
theorem isOptimalPermAssignment_lineAdjust_iff [Fintype ι] [DecidableEq ι] [AddCommGroup α]
    [PartialOrder α] [IsOrderedAddMonoid α] (M : ι → ι → α) (L : ZeroLineCover ι) (δ : α)
    (σ : Equiv.Perm ι) :
    IsOptimalPermAssignment (lineAdjust M L δ) σ ↔ IsOptimalPermAssignment M σ := by
  constructor
  · intro h τ
    have hle := h τ
    rw [permAssignmentCost_lineAdjust, permAssignmentCost_lineAdjust] at hle
    have hle' := le_of_add_le_add_right hle
    exact sub_le_sub_iff_right ((Fintype.card ι - L.rows.card) • δ) |>.mp hle'
  · intro h τ
    rw [permAssignmentCost_lineAdjust, permAssignmentCost_lineAdjust]
    exact add_le_add_left (sub_le_sub_right (h τ) _) _

private example :
    let M : Fin 2 → Fin 2 → ℤ := fun i j ↦ if i = 0 ∧ j = 0 then 0 else 2
    let L : ZeroLineCover (Fin 2) := ⟨{0}, ∅⟩
    L.CoversZeros M ∧ L.size < Fintype.card (Fin 2) ∧
      (∀ σ : Equiv.Perm (Fin 2), ¬ (∀ i, M i (σ i) = 0)) := by
  dsimp only
  refine ⟨fun i j hij ↦ ?_, by decide, fun σ hσ ↦ ?_⟩
  · dsimp only at hij
    by_cases h0 : i = 0 ∧ j = 0
    · exact Or.inl (Finset.mem_singleton.mpr h0.1)
    · simp only [h0, ↓reduceIte] at hij
      exact absurd hij (by decide)
  · have h1 := hσ 1
    have hne : ¬ ((1 : Fin 2) = 0 ∧ σ 1 = 0) := fun h ↦ absurd h.1 (by decide)
    simp only [hne, ↓reduceIte] at h1
    exact absurd h1 (by decide)

end ZeroLineCover

end PaperLib.Assignment
