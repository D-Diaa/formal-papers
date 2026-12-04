/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fishburn Matrices, Row-Fishburn Matrices, and Antitranspose Self-Duality

Foundational combinatorial theory of upper-triangular nonnegative integer matrices: Fishburn
matrices, row-Fishburn matrices, antitranspose self-duality, cell partitions (North-West,
antidiagonal, and South-East cells), reduced size, and finiteness at fixed size or reduced size.

## Main definitions

- `PaperLib.Matrix.IsRowFishburn`, `PaperLib.Matrix.IsFishburn`,
  `PaperLib.Matrix.IsAntiSelfDual`: predicates on `Matrix (Fin m) (Fin m) ℕ` for
  upper-triangular nonnegative integer matrices whose rows (and columns) are nonzero, and
  invariance under `Matrix.antitranspose`.
- `PaperLib.Matrix.totalSum`, `PaperLib.Matrix.rowSum`, `PaperLib.Matrix.colSum`,
  `PaperLib.Matrix.firstRowSum`, `PaperLib.Matrix.lastColSum`, `PaperLib.Matrix.nwSum`,
  `PaperLib.Matrix.antiDiagSum`, `PaperLib.Matrix.seSum`, `PaperLib.Matrix.reducedSize`: matrix
  entry sums and cell-region statistics.
- `PaperLib.Combinatorics.FishburnMatrix`, `PaperLib.Combinatorics.RowFishburnMatrix`,
  `PaperLib.Combinatorics.SelfDualFishburnMatrix`: bundled matrix types of fixed dimension `m`.
- `PaperLib.Combinatorics.FixedFishburnMatrix`, `PaperLib.Combinatorics.FixedRowFishburnMatrix`,
  `PaperLib.Combinatorics.FixedSelfDualFishburnMatrix`: structures of Fishburn, row-Fishburn,
  and self-dual Fishburn matrices of fixed total or reduced size `n`.

## Main results

- `PaperLib.Matrix.isFishburn_antitranspose_iff`,
  `PaperLib.Matrix.IsAntiSelfDual.isFishburn_of_isRowFishburn`: antitranspose symmetry of the
  Fishburn property.
- `PaperLib.Matrix.reducedSize_eq_nwSum_add_antiDiagSum`,
  `PaperLib.Matrix.totalSum_eq_reducedSize_add_seSum`,
  `PaperLib.Matrix.IsAntiSelfDual.totalSum_add_antiDiagSum`: cell-sum decompositions and
  antitranspose identities.
- `PaperLib.Combinatorics.RowFishburnMatrix.dim_le_totalSum`,
  `PaperLib.Combinatorics.FishburnMatrix.dim_le_totalSum`,
  `PaperLib.Combinatorics.SelfDualFishburnMatrix.dim_le_two_mul_reducedSize`: dimension bounds.
- `PaperLib.Combinatorics.fixedFishburnMatrixEmbed`,
  `PaperLib.Combinatorics.fixedRowFishburnMatrixEmbed`,
  `PaperLib.Combinatorics.fixedSelfDualFishburnMatrixEmbed`, with `Fintype` instances at fixed
  size or reduced size `n`.

## References

- M. Bousquet-Mélou, A. Claesson, M. Dukes, S. Kitaev,
  "(2+2)-free posets, ascent sequences and pattern avoiding permutations",
  *J. Combin. Theory Ser. A* 117 (2010), 884–909, doi:10.1016/j.jcta.2009.12.007.
- V. Jelínek, "Counting general and self-dual interval orders",
  *J. Combin. Theory Ser. A* 119 (2012), 599–614, doi:10.1016/j.jcta.2011.11.010.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
- W. T. Trotter, *Combinatorics and Partially Ordered Sets*, Johns Hopkins University Press,
  2001, doi:10.56021/9780801844256.
-/

public section

open Finset

namespace PaperLib

namespace Matrix

section Predicates

variable {m : ℕ}

/-- A square matrix of natural numbers is **row-Fishburn** if it is upper triangular and every row
contains at least one nonzero entry. -/
def IsRowFishburn (M : _root_.Matrix (Fin m) (Fin m) ℕ) : Prop :=
  M.IsUpperTriangular ∧ ∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0

/-- Definitional unfolding of `PaperLib.Matrix.IsRowFishburn`. -/
theorem isRowFishburn_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    IsRowFishburn M = (M.IsUpperTriangular ∧ ∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsRowFishburn`. -/
@[grind =]
theorem isRowFishburn_iff (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    IsRowFishburn M ↔ M.IsUpperTriangular ∧ ∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0 := by
  rfl

instance instDecidableIsRowFishburn (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    Decidable (IsRowFishburn M) :=
  @decidable_of_iff _ _ (isRowFishburn_iff M).symm
    (@instDecidableAnd _ _ (_root_.Matrix.decidableBlockTriangular (M := M) (b := id))
      (@Fintype.decidableForallFintype _ _ (fun _ ↦ Fintype.decidableExistsFintype) _))

/-- A square matrix of natural numbers is **Fishburn** if it is upper triangular and every row and
every column contains at least one nonzero entry. -/
def IsFishburn (M : _root_.Matrix (Fin m) (Fin m) ℕ) : Prop :=
  M.IsUpperTriangular ∧ (∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0) ∧
    (∀ j : Fin m, ∃ i : Fin m, M i j ≠ 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsFishburn`. -/
theorem isFishburn_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    IsFishburn M = (M.IsUpperTriangular ∧ (∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0) ∧
      (∀ j : Fin m, ∃ i : Fin m, M i j ≠ 0)) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsFishburn`. -/
@[grind =]
theorem isFishburn_iff (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    IsFishburn M ↔ M.IsUpperTriangular ∧ (∀ i : Fin m, ∃ j : Fin m, M i j ≠ 0) ∧
      (∀ j : Fin m, ∃ i : Fin m, M i j ≠ 0) := by
  rfl

instance instDecidableIsFishburn (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    Decidable (IsFishburn M) :=
  @decidable_of_iff _ _ (isFishburn_iff M).symm
    (@instDecidableAnd _ _ (_root_.Matrix.decidableBlockTriangular (M := M) (b := id))
      (@instDecidableAnd _ _
        (@Fintype.decidableForallFintype _ _ (fun _ ↦ Fintype.decidableExistsFintype) _)
        (@Fintype.decidableForallFintype _ _ (fun _ ↦ Fintype.decidableExistsFintype) _)))

/-- Every Fishburn matrix is row-Fishburn. -/
theorem IsFishburn.isRowFishburn {M : _root_.Matrix (Fin m) (Fin m) ℕ} (hM : IsFishburn M) :
    IsRowFishburn M :=
  ⟨hM.1, hM.2.1⟩

/-- A square matrix is **self-dual under antitranspose** (reflection across the antidiagonal) when
`M.antitranspose = M`. -/
def IsAntiSelfDual {α : Type*} (M : _root_.Matrix (Fin m) (Fin m) α) : Prop :=
  M.antitranspose = M

/-- Definitional unfolding of `PaperLib.Matrix.IsAntiSelfDual`. -/
theorem isAntiSelfDual_def {α : Type*} (M : _root_.Matrix (Fin m) (Fin m) α) :
    IsAntiSelfDual M = (M.antitranspose = M) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsAntiSelfDual`. -/
@[simp, grind =]
theorem isAntiSelfDual_iff {α : Type*} (M : _root_.Matrix (Fin m) (Fin m) α) :
    IsAntiSelfDual M ↔ M.antitranspose = M := by
  rfl

/-- Entrywise characterization of `PaperLib.Matrix.IsAntiSelfDual`. -/
theorem isAntiSelfDual_iff_forall {α : Type*} (M : _root_.Matrix (Fin m) (Fin m) α) :
    IsAntiSelfDual M ↔ ∀ i j : Fin m, M j.rev i.rev = M i j := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun ((isAntiSelfDual_iff M).mp h) i) j
    simpa [_root_.Matrix.antitranspose_apply] using hij
  · intro h
    rw [isAntiSelfDual_iff]
    ext i j
    simpa [_root_.Matrix.antitranspose_apply] using h i j

instance instDecidableIsAntiSelfDual {α : Type*} [DecidableEq α]
    (M : _root_.Matrix (Fin m) (Fin m) α) : Decidable (IsAntiSelfDual M) :=
  decidable_of_iff (M.antitranspose = M) (isAntiSelfDual_iff M).symm

/-- Antitranspose preserves upper triangularity. -/
@[simp, grind =]
theorem isUpperTriangular_antitranspose_iff {α : Type*} [Zero α]
    (M : _root_.Matrix (Fin m) (Fin m) α) :
    M.antitranspose.IsUpperTriangular ↔ M.IsUpperTriangular := by
  constructor
  · intro h i j hij
    have h' : M.antitranspose j.rev i.rev = 0 := h (Fin.rev_lt_rev.mpr hij)
    rw [_root_.Matrix.antitranspose_apply, Fin.rev_rev, Fin.rev_rev] at h'
    exact h'
  · intro h i j hij
    rw [_root_.Matrix.antitranspose_apply]
    exact h (Fin.rev_lt_rev.mpr hij)

/-- Antitranspose preserves the Fishburn property. -/
@[grind =]
theorem isFishburn_antitranspose_iff (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    IsFishburn M.antitranspose ↔ IsFishburn M := by
  simp only [isFishburn_iff, isUpperTriangular_antitranspose_iff, _root_.Matrix.antitranspose_apply]
  refine ⟨fun ⟨hut, hrow, hcol⟩ ↦ ⟨hut, ?_, ?_⟩, fun ⟨hut, hrow, hcol⟩ ↦ ⟨hut, ?_, ?_⟩⟩
  · intro i
    obtain ⟨j, hj⟩ := hcol i.rev
    exact ⟨j.rev, by simpa using hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hrow j.rev
    exact ⟨i.rev, by simpa using hi⟩
  · intro i
    obtain ⟨j, hj⟩ := hcol i.rev
    exact ⟨j.rev, by simpa using hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hrow j.rev
    exact ⟨i.rev, by simpa using hi⟩

/-- A row-Fishburn matrix that is self-dual under antitranspose is automatically Fishburn. -/
theorem IsAntiSelfDual.isFishburn_of_isRowFishburn {M : _root_.Matrix (Fin m) (Fin m) ℕ}
    (hsd : IsAntiSelfDual M) (hrf : IsRowFishburn M) : IsFishburn M := by
  refine ⟨hrf.1, hrf.2, fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := hrf.2 j.rev
  refine ⟨i.rev, ?_⟩
  have hsd_eq : M i.rev j = M j.rev i.rev.rev := ((isAntiSelfDual_iff_forall M).mp hsd i.rev j).symm
  rw [Fin.rev_rev] at hsd_eq
  rwa [hsd_eq]

end Predicates

section Sums

variable {m : ℕ}

/-- Total sum of all entries of an `m × m` natural-number matrix. -/
def totalSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, M i j

theorem totalSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    totalSum M = ∑ i : Fin m, ∑ j : Fin m, M i j := by
  rfl

/-- Sum of row `i` of a matrix. -/
def rowSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, M i j

theorem rowSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) (i : Fin m) :
    rowSum M i = ∑ j : Fin m, M i j := by
  rfl

/-- Sum of column `j` of a matrix. -/
def colSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) (j : Fin m) : ℕ :=
  ∑ i : Fin m, M i j

theorem colSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) (j : Fin m) :
    colSum M j = ∑ i : Fin m, M i j := by
  rfl

/-- Sum of the first row of a nonempty (`NeZero m`) square matrix. -/
def firstRowSum [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  rowSum M 0

theorem firstRowSum_def [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    firstRowSum M = rowSum M 0 := by
  rfl

/-- Sum of the last column of a nonempty (`NeZero m`) square matrix. -/
def lastColSum [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  colSum M (0 : Fin m).rev

theorem lastColSum_def [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    lastColSum M = colSum M (0 : Fin m).rev := by
  rfl

/-- Sum of all North-West (strictly above the antidiagonal) cells `i + j + 1 < m`. -/
def nwSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val + 1 < m then M i j else 0

theorem nwSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    nwSum M = ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val + 1 < m then M i j else 0 := by
  rfl

/-- Sum of all antidiagonal (North-East diagonal) cells `i + j + 1 = m`. -/
def antiDiagSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ∑ i : Fin m, M i i.rev

theorem antiDiagSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    antiDiagSum M = ∑ i : Fin m, M i i.rev := by
  rfl

/-- Sum of all South-East (strictly below the antidiagonal) cells `m < i + j + 1`. -/
def seSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if m < i.val + j.val + 1 then M i j else 0

theorem seSum_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    seSum M = ∑ i : Fin m, ∑ j : Fin m, if m < i.val + j.val + 1 then M i j else 0 := by
  rfl

/-- Reduced size of a square matrix: sum of all North-West and antidiagonal cells
`i + j + 1 ≤ m`. -/
def reducedSize (M : _root_.Matrix (Fin m) (Fin m) ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val + 1 ≤ m then M i j else 0

theorem reducedSize_def (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    reducedSize M = ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val + 1 ≤ m then M i j else 0 := by
  rfl

theorem rowSum_ne_zero_iff (M : _root_.Matrix (Fin m) (Fin m) ℕ) (i : Fin m) :
    rowSum M i ≠ 0 ↔ ∃ j : Fin m, M i j ≠ 0 := by
  simp [rowSum, Finset.sum_eq_zero_iff]

theorem colSum_ne_zero_iff (M : _root_.Matrix (Fin m) (Fin m) ℕ) (j : Fin m) :
    colSum M j ≠ 0 ↔ ∃ i : Fin m, M i j ≠ 0 := by
  simp [colSum, Finset.sum_eq_zero_iff]

theorem totalSum_eq_sum_rowSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    totalSum M = ∑ i : Fin m, rowSum M i := by
  rfl

theorem totalSum_eq_sum_colSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    totalSum M = ∑ j : Fin m, colSum M j := by
  simpa [totalSum, colSum] using Finset.sum_comm

private lemma fin_add_rev_eq_sub (i j : Fin m) : i.val + j.val + 1 = m ↔ j = i.rev := by
  rw [Fin.ext_iff, Fin.val_rev]
  omega

/-- Rewriting `antiDiagSum` as a double sum guarded by `i.val + j.val + 1 = m`. -/
theorem antiDiagSum_eq_sum_ite (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    antiDiagSum M = ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val + 1 = m then M i j else 0 := by
  rw [antiDiagSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [fin_add_rev_eq_sub]

/-- Reduced size decomposes as North-West sum plus antidiagonal sum. -/
theorem reducedSize_eq_nwSum_add_antiDiagSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    reducedSize M = nwSum M + antiDiagSum M := by
  rw [reducedSize_def, nwSum_def, antiDiagSum_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i.val + j.val + 1 < m
  · have hne : i.val + j.val + 1 ≠ m := Nat.ne_of_lt hlt
    have hle : i.val + j.val + 1 ≤ m := Nat.le_of_lt hlt
    simp [hlt, hne, hle]
  · by_cases heq : i.val + j.val + 1 = m
    · simp [heq]
    · have hnotle : ¬ (i.val + j.val + 1 ≤ m) := by omega
      simp [hlt, heq, hnotle]

/-- Total sum decomposes as reduced size plus South-East sum. -/
theorem totalSum_eq_reducedSize_add_seSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    totalSum M = reducedSize M + seSum M := by
  rw [totalSum_def, reducedSize_def, seSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : i.val + j.val + 1 ≤ m
  · have hnotlt : ¬ (m < i.val + j.val + 1) := by omega
    simp [hle, hnotlt]
  · have hlt : m < i.val + j.val + 1 := by omega
    simp [hle, hlt]

/-- Individual entries are bounded by `totalSum`. -/
theorem entry_le_totalSum (M : _root_.Matrix (Fin m) (Fin m) ℕ) (i j : Fin m) :
    M i j ≤ totalSum M := by
  have hj : M i j ≤ rowSum M i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hi : rowSum M i ≤ totalSum M :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hj.trans hi

/-- Antitranspose reverses row sums into column sums. -/
@[simp]
theorem rowSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) (i : Fin m) :
    rowSum M.antitranspose i = colSum M i.rev := by
  rw [rowSum_def, colSum_def]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp

/-- Antitranspose reverses column sums into row sums. -/
@[simp]
theorem colSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) (j : Fin m) :
    colSum M.antitranspose j = rowSum M j.rev := by
  rw [colSum_def, rowSum_def]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp

@[simp]
theorem firstRowSum_antitranspose [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    firstRowSum M.antitranspose = lastColSum M := by
  simp [firstRowSum_def, lastColSum_def]

@[simp]
theorem lastColSum_antitranspose [NeZero m] (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    lastColSum M.antitranspose = firstRowSum M := by
  simp [firstRowSum_def, lastColSum_def]

@[simp]
theorem totalSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    totalSum M.antitranspose = totalSum M := by
  rw [totalSum_eq_sum_rowSum]
  simp only [rowSum_antitranspose]
  rw [totalSum_eq_sum_colSum]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

@[simp]
theorem antiDiagSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    antiDiagSum M.antitranspose = antiDiagSum M := by
  simp only [antiDiagSum_def, _root_.Matrix.antitranspose_apply, Fin.rev_rev]

private lemma lt_iff_m_lt_rev (i j : Fin m) :
    i.val + j.val + 1 < m ↔ m < i.rev.val + j.rev.val + 1 := by
  rw [Fin.val_rev, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Antitranspose swaps North-West sum and South-East sum. -/
@[simp]
theorem nwSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    nwSum M.antitranspose = seSum M := by
  rw [nwSum_def, seSum_def]
  rw [Fintype.sum_equiv Fin.revPerm
    (fun i : Fin m ↦ ∑ j : Fin m, if i.val + j.val + 1 < m then M.antitranspose i j else 0)
    (fun j : Fin m ↦ ∑ i : Fin m, if m < i.val + j.val + 1 then M i j else 0)
    (fun i ↦ ?_), Finset.sum_comm]
  simp only [Fin.revPerm_apply]
  refine Fintype.sum_equiv Fin.revPerm
    (fun j : Fin m ↦ if i.val + j.val + 1 < m then M.antitranspose i j else 0)
    (fun x : Fin m ↦ if m < x.val + i.rev.val + 1 then M x i.rev else 0)
    fun j ↦ ?_
  simp only [Fin.revPerm_apply, _root_.Matrix.antitranspose_apply]
  rw [if_congr (lt_iff_m_lt_rev i j) rfl rfl, add_comm i.rev.val j.rev.val]

@[simp]
theorem seSum_antitranspose (M : _root_.Matrix (Fin m) (Fin m) ℕ) :
    seSum M.antitranspose = nwSum M := by
  simpa using (nwSum_antitranspose M.antitranspose).symm

/-- For an antitranspose-self-dual matrix, the South-East sum equals the North-West sum. -/
theorem IsAntiSelfDual.seSum_eq_nwSum {M : _root_.Matrix (Fin m) (Fin m) ℕ} (h : IsAntiSelfDual M) :
    seSum M = nwSum M := by
  calc seSum M = nwSum M.antitranspose := (nwSum_antitranspose M).symm
    _ = nwSum M := by rw [(isAntiSelfDual_iff M).mp h]

/-- For an antitranspose-self-dual matrix, `totalSum M + antiDiagSum M = 2 * reducedSize M`. -/
theorem IsAntiSelfDual.totalSum_add_antiDiagSum {M : _root_.Matrix (Fin m) (Fin m) ℕ}
    (h : IsAntiSelfDual M) :
    totalSum M + antiDiagSum M = 2 * reducedSize M := by
  rw [totalSum_eq_reducedSize_add_seSum, h.seSum_eq_nwSum, reducedSize_eq_nwSum_add_antiDiagSum]
  omega

/-- Every entry of an antitranspose-self-dual matrix is bounded by `2 * reducedSize M`. -/
theorem IsAntiSelfDual.entry_le_two_mul_reducedSize {M : _root_.Matrix (Fin m) (Fin m) ℕ}
    (h : IsAntiSelfDual M) (i j : Fin m) :
    M i j ≤ 2 * reducedSize M := by
  have h1 := entry_le_totalSum M i j
  have h2 := h.totalSum_add_antiDiagSum
  omega

end Sums

end Matrix

namespace Combinatorics

section BundledMatrices

/-- An `m × m` **Fishburn matrix**: an upper-triangular nonnegative integer matrix in which every
row and every column contains at least one nonzero entry. -/
@[ext]
structure FishburnMatrix (m : ℕ) where
  /-- The underlying `m × m` matrix of natural numbers. -/
  toMatrix : _root_.Matrix (Fin m) (Fin m) ℕ
  /-- Upper-triangularity and nonzero row/column condition. -/
  isFishburn : PaperLib.Matrix.IsFishburn toMatrix
  deriving DecidableEq

/-- An `m × m` **row-Fishburn matrix**: an upper-triangular nonnegative integer matrix in which
every row contains at least one nonzero entry. -/
@[ext]
structure RowFishburnMatrix (m : ℕ) where
  /-- The underlying `m × m` matrix of natural numbers. -/
  toMatrix : _root_.Matrix (Fin m) (Fin m) ℕ
  /-- Upper-triangularity and nonzero row condition. -/
  isRowFishburn : PaperLib.Matrix.IsRowFishburn toMatrix
  deriving DecidableEq

/-- An `m × m` **self-dual Fishburn matrix**: a Fishburn matrix invariant under antitranspose. -/
@[ext]
structure SelfDualFishburnMatrix (m : ℕ) where
  /-- The underlying `m × m` matrix of natural numbers. -/
  toMatrix : _root_.Matrix (Fin m) (Fin m) ℕ
  /-- Upper-triangularity and nonzero row/column condition. -/
  isFishburn : PaperLib.Matrix.IsFishburn toMatrix
  /-- Invariance under antitranspose (reflection along the antidiagonal). -/
  isAntiSelfDual : PaperLib.Matrix.IsAntiSelfDual toMatrix
  deriving DecidableEq

section InstancesAndAPI

variable {m : ℕ}

instance : CoeFun (FishburnMatrix m) (fun _ ↦ Fin m → Fin m → ℕ) :=
  ⟨fun M i j ↦ M.toMatrix i j⟩

instance : CoeFun (RowFishburnMatrix m) (fun _ ↦ Fin m → Fin m → ℕ) :=
  ⟨fun M i j ↦ M.toMatrix i j⟩

instance : CoeFun (SelfDualFishburnMatrix m) (fun _ ↦ Fin m → Fin m → ℕ) :=
  ⟨fun M i j ↦ M.toMatrix i j⟩

@[simp] theorem fishburnMatrix_apply (M : FishburnMatrix m) (i j : Fin m) :
    M i j = M.toMatrix i j := by rfl

@[simp] theorem rowFishburnMatrix_apply (M : RowFishburnMatrix m) (i j : Fin m) :
    M i j = M.toMatrix i j := by rfl

@[simp] theorem selfDualFishburnMatrix_apply (M : SelfDualFishburnMatrix m) (i j : Fin m) :
    M i j = M.toMatrix i j := by rfl

/-- Forget self-duality to view a `SelfDualFishburnMatrix` as a `FishburnMatrix`. -/
@[expose]
def SelfDualFishburnMatrix.toFishburnMatrix (M : SelfDualFishburnMatrix m) : FishburnMatrix m :=
  ⟨M.toMatrix, M.isFishburn⟩

/-- View a `FishburnMatrix` as a `RowFishburnMatrix`. -/
@[expose]
def FishburnMatrix.toRowFishburnMatrix (M : FishburnMatrix m) : RowFishburnMatrix m :=
  ⟨M.toMatrix, M.isFishburn.isRowFishburn⟩

/-- The antitranspose of a Fishburn matrix is a Fishburn matrix. -/
@[expose]
def FishburnMatrix.dual (M : FishburnMatrix m) : FishburnMatrix m :=
  ⟨M.toMatrix.antitranspose, (PaperLib.Matrix.isFishburn_antitranspose_iff _).mpr M.isFishburn⟩

@[simp]
theorem FishburnMatrix.dual_toMatrix (M : FishburnMatrix m) :
    M.dual.toMatrix = M.toMatrix.antitranspose := rfl

@[simp]
theorem FishburnMatrix.dual_dual (M : FishburnMatrix m) : M.dual.dual = M := by
  ext i j; simp

theorem FishburnMatrix.dual_eq_self_iff (M : FishburnMatrix m) :
    M.dual = M ↔ PaperLib.Matrix.IsAntiSelfDual M.toMatrix := by
  simp [FishburnMatrix.ext_iff, PaperLib.Matrix.isAntiSelfDual_iff]

/-- A row-Fishburn matrix of dimension `m` has total sum at least `m`. -/
theorem RowFishburnMatrix.dim_le_totalSum (M : RowFishburnMatrix m) :
    m ≤ PaperLib.Matrix.totalSum M.toMatrix := by
  rw [PaperLib.Matrix.totalSum_eq_sum_rowSum]
  calc m = ∑ _ : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin m, PaperLib.Matrix.rowSum M.toMatrix i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hne : PaperLib.Matrix.rowSum M.toMatrix i ≠ 0 :=
        (PaperLib.Matrix.rowSum_ne_zero_iff M.toMatrix i).mpr (M.isRowFishburn.2 i)
      omega

/-- A Fishburn matrix of dimension `m` has total sum at least `m`. -/
theorem FishburnMatrix.dim_le_totalSum (M : FishburnMatrix m) :
    m ≤ PaperLib.Matrix.totalSum M.toMatrix :=
  M.toRowFishburnMatrix.dim_le_totalSum

/-- Every self-dual Fishburn matrix of dimension `m` satisfies `m ≤ 2 * reducedSize`. -/
theorem SelfDualFishburnMatrix.dim_le_two_mul_reducedSize (M : SelfDualFishburnMatrix m) :
    m ≤ 2 * PaperLib.Matrix.reducedSize M.toMatrix := by
  rw [PaperLib.Matrix.reducedSize_def]
  have hcol : ∀ j : Fin m, j.val < (m + 1) / 2 →
      1 ≤ ∑ i : Fin m, if i.val + j.val + 1 ≤ m then M.toMatrix i j else 0 := by
    intro j hj
    obtain ⟨i, hi⟩ := M.isFishburn.2.2 j
    have hij : i ≤ j := by
      by_contra hlt
      exact hi (M.isFishburn.1 (not_le.mp hlt))
    have hle : i.val + j.val + 1 ≤ m := by
      have : i.val ≤ j.val := hij
      omega
    have hterm : 1 ≤ if i.val + j.val + 1 ≤ m then M.toMatrix i j else 0 := by
      simp [hle]; omega
    exact hterm.trans
      (Finset.single_le_sum
        (f := fun i' : Fin m ↦ if i'.val + j.val + 1 ≤ m then M.toMatrix i' j else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hsub : Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum1 : (Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2)).card ≤
      ∑ j : Fin m, ∑ i : Fin m, if i.val + j.val + 1 ≤ m then M.toMatrix i j else 0 := by
    calc (Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2)).card
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2), (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2),
            ∑ i : Fin m, if i.val + j.val + 1 ≤ m then M.toMatrix i j else 0 :=
          Finset.sum_le_sum fun j hj ↦ hcol j (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin m, ∑ i : Fin m, if i.val + j.val + 1 ≤ m then M.toMatrix i j else 0 :=
          Finset.sum_le_sum_of_subset hsub
  have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2)).card = (m + 1) / 2 := by
    have heq : (Finset.univ.filter (fun j : Fin m ↦ j.val < (m + 1) / 2)).image Fin.val =
        Finset.range ((m + 1) / 2) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, hj, hjk⟩ ↦ hjk ▸ hj, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  rw [Finset.sum_comm] at hsum1
  rw [hcard] at hsum1
  omega

end InstancesAndAPI

section FixedSize

/-- A Fishburn matrix of total size `n`. -/
structure FixedFishburnMatrix (n : ℕ) where
  /-- Dimension of the matrix. -/
  dim : ℕ
  /-- The `dim × dim` Fishburn matrix. -/
  matrix : FishburnMatrix dim
  /-- The total sum of all matrix entries equals `n`. -/
  totalSum_eq : PaperLib.Matrix.totalSum matrix.toMatrix = n

/-- A row-Fishburn matrix of total size `n`. -/
structure FixedRowFishburnMatrix (n : ℕ) where
  /-- Dimension of the matrix. -/
  dim : ℕ
  /-- The `dim × dim` row-Fishburn matrix. -/
  matrix : RowFishburnMatrix dim
  /-- The total sum of all matrix entries equals `n`. -/
  totalSum_eq : PaperLib.Matrix.totalSum matrix.toMatrix = n

/-- A self-dual Fishburn matrix of reduced size `n`. -/
structure FixedSelfDualFishburnMatrix (n : ℕ) where
  /-- Dimension of the matrix. -/
  dim : ℕ
  /-- The `dim × dim` self-dual Fishburn matrix. -/
  matrix : SelfDualFishburnMatrix dim
  /-- The reduced size of the matrix equals `n`. -/
  reducedSize_eq : PaperLib.Matrix.reducedSize matrix.toMatrix = n

/-- View a `FixedFishburnMatrix n` as a dependent pair `(dim, matrix)`. -/
@[expose]
def FixedFishburnMatrix.toSigma {n : ℕ} (A : FixedFishburnMatrix n) :
    Σ m : ℕ, FishburnMatrix m :=
  ⟨A.dim, A.matrix⟩

/-- View a `FixedRowFishburnMatrix n` as a dependent pair `(dim, matrix)`. -/
@[expose]
def FixedRowFishburnMatrix.toSigma {n : ℕ} (A : FixedRowFishburnMatrix n) :
    Σ m : ℕ, RowFishburnMatrix m :=
  ⟨A.dim, A.matrix⟩

/-- View a `FixedSelfDualFishburnMatrix n` as a dependent pair `(dim, matrix)`. -/
@[expose]
def FixedSelfDualFishburnMatrix.toSigma {n : ℕ} (A : FixedSelfDualFishburnMatrix n) :
    Σ m : ℕ, SelfDualFishburnMatrix m :=
  ⟨A.dim, A.matrix⟩

/-- `FixedFishburnMatrix.toSigma` is injective. -/
theorem FixedFishburnMatrix.toSigma_injective {n : ℕ} :
    Function.Injective (FixedFishburnMatrix.toSigma (n := n)) := by
  rintro ⟨d₁, M₁, h₁⟩ ⟨d₂, M₂, h₂⟩ h
  cases h
  rfl

/-- `FixedRowFishburnMatrix.toSigma` is injective. -/
theorem FixedRowFishburnMatrix.toSigma_injective {n : ℕ} :
    Function.Injective (FixedRowFishburnMatrix.toSigma (n := n)) := by
  rintro ⟨d₁, M₁, h₁⟩ ⟨d₂, M₂, h₂⟩ h
  cases h
  rfl

/-- `FixedSelfDualFishburnMatrix.toSigma` is injective. -/
theorem FixedSelfDualFishburnMatrix.toSigma_injective {n : ℕ} :
    Function.Injective (FixedSelfDualFishburnMatrix.toSigma (n := n)) := by
  rintro ⟨d₁, M₁, h₁⟩ ⟨d₂, M₂, h₂⟩ h
  cases h
  rfl

/-- Extensionality for `FixedFishburnMatrix n`. -/
@[ext]
theorem FixedFishburnMatrix.ext {n : ℕ} {A B : FixedFishburnMatrix n}
    (hdim : A.dim = B.dim) (hmat : HEq A.matrix B.matrix) : A = B := by
  cases A; cases B; cases hdim; cases hmat; rfl

/-- Extensionality for `FixedFishburnMatrix n` from equality of underlying sigma pairs. -/
theorem FixedFishburnMatrix.ext_of_sigma {n : ℕ} {A B : FixedFishburnMatrix n}
    (h : A.toSigma = B.toSigma) : A = B :=
  FixedFishburnMatrix.toSigma_injective h

/-- Extensionality for `FixedRowFishburnMatrix n`. -/
@[ext]
theorem FixedRowFishburnMatrix.ext {n : ℕ} {A B : FixedRowFishburnMatrix n}
    (hdim : A.dim = B.dim) (hmat : HEq A.matrix B.matrix) : A = B := by
  cases A; cases B; cases hdim; cases hmat; rfl

/-- Extensionality for `FixedRowFishburnMatrix n` from equality of underlying sigma pairs. -/
theorem FixedRowFishburnMatrix.ext_of_sigma {n : ℕ} {A B : FixedRowFishburnMatrix n}
    (h : A.toSigma = B.toSigma) : A = B :=
  FixedRowFishburnMatrix.toSigma_injective h

/-- Extensionality for `FixedSelfDualFishburnMatrix n`. -/
@[ext]
theorem FixedSelfDualFishburnMatrix.ext {n : ℕ} {A B : FixedSelfDualFishburnMatrix n}
    (hdim : A.dim = B.dim) (hmat : HEq A.matrix B.matrix) : A = B := by
  cases A; cases B; cases hdim; cases hmat; rfl

/-- Extensionality for `FixedSelfDualFishburnMatrix n` from equality of underlying sigma pairs. -/
theorem FixedSelfDualFishburnMatrix.ext_of_sigma {n : ℕ} {A B : FixedSelfDualFishburnMatrix n}
    (h : A.toSigma = B.toSigma) : A = B :=
  FixedSelfDualFishburnMatrix.toSigma_injective h

instance instDecidableEqFixedFishburnMatrix (n : ℕ) : DecidableEq (FixedFishburnMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toSigma = B.toSigma)
    ⟨FixedFishburnMatrix.ext_of_sigma, congrArg FixedFishburnMatrix.toSigma⟩

instance instDecidableEqFixedRowFishburnMatrix (n : ℕ) :
    DecidableEq (FixedRowFishburnMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toSigma = B.toSigma)
    ⟨FixedRowFishburnMatrix.ext_of_sigma, congrArg FixedRowFishburnMatrix.toSigma⟩

instance instDecidableEqFixedSelfDualFishburnMatrix (n : ℕ) :
    DecidableEq (FixedSelfDualFishburnMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toSigma = B.toSigma)
    ⟨FixedSelfDualFishburnMatrix.ext_of_sigma, congrArg FixedSelfDualFishburnMatrix.toSigma⟩

/-- Bounded-grid embedding for `FixedFishburnMatrix n`. -/
def fixedFishburnMatrixEmbed (n : ℕ) :
    FixedFishburnMatrix n ≃
      { p : Σ m : Fin (n + 1), (Fin m.1 × Fin m.1 → Fin (n + 1)) //
        let M : _root_.Matrix (Fin p.1.1) (Fin p.1.1) ℕ :=
          _root_.Matrix.of fun i j ↦ (p.2 (i, j)).1
        PaperLib.Matrix.IsFishburn M ∧ PaperLib.Matrix.totalSum M = n } where
  toFun A :=
    let hA : PaperLib.Matrix.totalSum A.matrix.toMatrix = n := A.totalSum_eq
    let hm : A.dim < n + 1 := Nat.lt_succ_of_le (A.matrix.dim_le_totalSum.trans_eq hA)
    ⟨⟨⟨A.dim, hm⟩, fun ij ↦
      ⟨A.matrix.toMatrix ij.1 ij.2,
        Nat.lt_succ_of_le
          ((PaperLib.Matrix.entry_le_totalSum A.matrix.toMatrix ij.1 ij.2).trans_eq hA)⟩⟩,
      A.matrix.isFishburn, A.totalSum_eq⟩
  invFun p :=
    ⟨p.1.1.1, ⟨_root_.Matrix.of fun i j ↦ (p.1.2 (i, j)).1, p.2.1⟩, p.2.2⟩
  left_inv A := by
    rcases A with ⟨m, ⟨M, hM⟩, hsum⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨m, hm⟩, f⟩, h1, h2⟩
    rfl

/-- Bounded-grid embedding for `FixedRowFishburnMatrix n`. -/
def fixedRowFishburnMatrixEmbed (n : ℕ) :
    FixedRowFishburnMatrix n ≃
      { p : Σ m : Fin (n + 1), (Fin m.1 × Fin m.1 → Fin (n + 1)) //
        let M : _root_.Matrix (Fin p.1.1) (Fin p.1.1) ℕ :=
          _root_.Matrix.of fun i j ↦ (p.2 (i, j)).1
        PaperLib.Matrix.IsRowFishburn M ∧ PaperLib.Matrix.totalSum M = n } where
  toFun A :=
    let hA : PaperLib.Matrix.totalSum A.matrix.toMatrix = n := A.totalSum_eq
    let hm : A.dim < n + 1 := Nat.lt_succ_of_le (A.matrix.dim_le_totalSum.trans_eq hA)
    ⟨⟨⟨A.dim, hm⟩, fun ij ↦
      ⟨A.matrix.toMatrix ij.1 ij.2,
        Nat.lt_succ_of_le
          ((PaperLib.Matrix.entry_le_totalSum A.matrix.toMatrix ij.1 ij.2).trans_eq hA)⟩⟩,
      A.matrix.isRowFishburn, A.totalSum_eq⟩
  invFun p :=
    ⟨p.1.1.1, ⟨_root_.Matrix.of fun i j ↦ (p.1.2 (i, j)).1, p.2.1⟩, p.2.2⟩
  left_inv A := by
    rcases A with ⟨m, ⟨M, hM⟩, hsum⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨m, hm⟩, f⟩, h1, h2⟩
    rfl

/-- Bounded-grid embedding for `FixedSelfDualFishburnMatrix n`. -/
def fixedSelfDualFishburnMatrixEmbed (n : ℕ) :
    FixedSelfDualFishburnMatrix n ≃
      { p : Σ m : Fin (2 * n + 1), (Fin m.1 × Fin m.1 → Fin (2 * n + 1)) //
        let M : _root_.Matrix (Fin p.1.1) (Fin p.1.1) ℕ :=
          _root_.Matrix.of fun i j ↦ (p.2 (i, j)).1
        PaperLib.Matrix.IsFishburn M ∧ PaperLib.Matrix.IsAntiSelfDual M ∧
          PaperLib.Matrix.reducedSize M = n } where
  toFun A :=
    let hA : PaperLib.Matrix.reducedSize A.matrix.toMatrix = n := A.reducedSize_eq
    let hm : A.dim < 2 * n + 1 :=
      Nat.lt_succ_of_le (A.matrix.dim_le_two_mul_reducedSize.trans
        (Nat.mul_le_mul_left 2 hA.le))
    ⟨⟨⟨A.dim, hm⟩, fun ij ↦
      ⟨A.matrix.toMatrix ij.1 ij.2,
        Nat.lt_succ_of_le
          ((A.matrix.isAntiSelfDual.entry_le_two_mul_reducedSize ij.1 ij.2).trans
            (Nat.mul_le_mul_left 2 hA.le))⟩⟩,
      A.matrix.isFishburn, A.matrix.isAntiSelfDual, A.reducedSize_eq⟩
  invFun p :=
    ⟨p.1.1.1, ⟨_root_.Matrix.of fun i j ↦ (p.1.2 (i, j)).1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
  left_inv A := by
    rcases A with ⟨m, ⟨M, hM1, hM2⟩, hred⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨m, hm⟩, f⟩, h1, h2, h3⟩
    rfl

noncomputable instance instFintypeFixedFishburnMatrix (n : ℕ) :
    Fintype (FixedFishburnMatrix n) :=
  Fintype.ofEquiv _ (fixedFishburnMatrixEmbed n).symm

noncomputable instance instFintypeFixedRowFishburnMatrix (n : ℕ) :
    Fintype (FixedRowFishburnMatrix n) :=
  Fintype.ofEquiv _ (fixedRowFishburnMatrixEmbed n).symm

noncomputable instance instFintypeFixedSelfDualFishburnMatrix (n : ℕ) :
    Fintype (FixedSelfDualFishburnMatrix n) :=
  Fintype.ofEquiv _ (fixedSelfDualFishburnMatrixEmbed n).symm

end FixedSize

section Witnesses

/-- Concrete `2 × 2` Fishburn matrix that is self-dual (`[1, 0; 0, 1]`). -/
@[expose]
def selfDualWitness2 : _root_.Matrix (Fin 2) (Fin 2) ℕ :=
  _root_.Matrix.of fun i j ↦ if i = j then 1 else 0

@[simp]
theorem selfDualWitness2_apply (i j : Fin 2) :
    selfDualWitness2 i j = if i = j then 1 else 0 := by
  rfl

/-- `selfDualWitness2` is a Fishburn matrix. -/
theorem selfDualWitness2_isFishburn : PaperLib.Matrix.IsFishburn selfDualWitness2 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨i, ?_⟩, fun j ↦ ⟨j, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [selfDualWitness2]
  · simp [selfDualWitness2]
  · simp [selfDualWitness2]

/-- `selfDualWitness2` is invariant under antitranspose. -/
theorem selfDualWitness2_isAntiSelfDual : PaperLib.Matrix.IsAntiSelfDual selfDualWitness2 := by
  rw [PaperLib.Matrix.isAntiSelfDual_iff_forall]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Concrete `2 × 2` row-Fishburn matrix (`[0, 1; 0, 1]`) that is not Fishburn because its first
column is zero. -/
@[expose]
def rowFishburnNotFishburnWitness2 : _root_.Matrix (Fin 2) (Fin 2) ℕ :=
  _root_.Matrix.of fun _ j ↦ if j = 1 then 1 else 0

/-- `rowFishburnNotFishburnWitness2` is a row-Fishburn matrix. -/
theorem rowFishburnNotFishburnWitness2_isRowFishburn :
    PaperLib.Matrix.IsRowFishburn rowFishburnNotFishburnWitness2 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨1, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [rowFishburnNotFishburnWitness2]
  · simp [rowFishburnNotFishburnWitness2]

/-- `rowFishburnNotFishburnWitness2` is not a Fishburn matrix because column `0` is zero. -/
theorem rowFishburnNotFishburnWitness2_not_isFishburn :
    ¬ PaperLib.Matrix.IsFishburn rowFishburnNotFishburnWitness2 := by
  rintro ⟨_, _, hcol⟩
  obtain ⟨i, hi⟩ := hcol 0
  simp [rowFishburnNotFishburnWitness2] at hi

/-- Concrete `2 × 2` Fishburn matrix (`[2, 0; 0, 1]`) that is not self-dual under antitranspose. -/
@[expose]
def fishburnNotSelfDualWitness2 : _root_.Matrix (Fin 2) (Fin 2) ℕ :=
  _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0

/-- `fishburnNotSelfDualWitness2` is a Fishburn matrix. -/
theorem fishburnNotSelfDualWitness2_isFishburn :
    PaperLib.Matrix.IsFishburn fishburnNotSelfDualWitness2 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [fishburnNotSelfDualWitness2]
  · fin_cases i <;> [exact ⟨0, by simp [fishburnNotSelfDualWitness2]⟩;
      exact ⟨1, by simp [fishburnNotSelfDualWitness2]⟩]
  · fin_cases j <;> [exact ⟨0, by simp [fishburnNotSelfDualWitness2]⟩;
      exact ⟨1, by simp [fishburnNotSelfDualWitness2]⟩]

/-- `fishburnNotSelfDualWitness2` is not invariant under antitranspose. -/
theorem fishburnNotSelfDualWitness2_not_isAntiSelfDual :
    ¬ PaperLib.Matrix.IsAntiSelfDual fishburnNotSelfDualWitness2 := by
  intro h
  have h00 := (PaperLib.Matrix.isAntiSelfDual_iff_forall _).mp h 0 0
  simp [fishburnNotSelfDualWitness2] at h00

end Witnesses

end BundledMatrices

end Combinatorics

end PaperLib
