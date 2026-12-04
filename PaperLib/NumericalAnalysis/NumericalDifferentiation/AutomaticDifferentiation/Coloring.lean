/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Curtis–Powell–Reid Graph Coloring and Compressed Derivative Recovery

This module develops the Curtis–Powell–Reid column conflict graph of a matrix sparsity pattern,
compressed tangent seed matrices, exact entrywise and full-matrix recovery theorems for sparse
Jacobians and symmetric Hessians, and concrete positive and sharpness witnesses on `Fin 2 × Fin 3`
inside `namespace PaperLib.Matrix`, proved under standard Lean axioms.

## Main declarations

- **Column conflict graph, symmetric patterns, and seed matrices**:
  `PaperLib.Matrix.colConflictGraph`, `PaperLib.Matrix.colConflictGraph_def`,
  `PaperLib.Matrix.colConflictGraph_adj`, `PaperLib.Matrix.colConflictGraph_mono`,
  `PaperLib.Matrix.colConflictGraph_empty`, `PaperLib.Matrix.colConflictGraph_diagSparsity`,
  `PaperLib.Matrix.colConflictGraph_adj_iff_not_disjoint_colSparsity`,
  `PaperLib.Matrix.IsSymmPattern`, `PaperLib.Matrix.isSymmPattern_def`,
  `PaperLib.Matrix.IsSymmPattern.mem_symm`, `PaperLib.Matrix.isSymmPattern_diagSparsity`,
  `PaperLib.Matrix.isSymmPattern_blockDiagSparsity`,
  `PaperLib.Matrix.isSymmPattern_supportPattern_of_isSymm`, `PaperLib.Matrix.seedMatrix`,
  `PaperLib.Matrix.seedMatrix_def`, `PaperLib.Matrix.seedMatrix_apply`,
  `PaperLib.Matrix.seedMatrix_id`, `PaperLib.Matrix.mul_seedMatrix_apply`,
  `PaperLib.Matrix.recoverColCompressed`, `PaperLib.Matrix.recoverColCompressed_def`,
  `PaperLib.Matrix.recoverColCompressed_apply`,
  `PaperLib.Matrix.recoverColCompressed_mem_sparsitySubmodule`.
- **Exact Curtis–Powell–Reid recovery**:
  `PaperLib.Matrix.eq_of_mem_colConflictGraph_coloring_eq`,
  `PaperLib.Matrix.entry_eq_zero_of_not_mem_of_supportPattern_subset`,
  `PaperLib.Matrix.mul_seedMatrix_apply_of_supportPattern_subset`,
  `PaperLib.Matrix.mul_seedMatrix_apply_of_mem_sparsitySubmodule`,
  `PaperLib.Matrix.symm_mul_seedMatrix_apply_of_supportPattern_subset`,
  `PaperLib.Matrix.symm_mul_seedMatrix_apply_swap_of_isSymmPattern`,
  `PaperLib.Matrix.recoverColCompressed_mul_seedMatrix_eq_self`,
  `PaperLib.Matrix.recoverColCompressed_mul_seedMatrix_eq_self_of_mem_sparsitySubmodule`.
- **Concrete `Fin 2 × Fin 3` positive and sharpness witnesses**:
  `PaperLib.Matrix.colConflictGraph_adj_zero_one_of_mem`,
  `PaperLib.Matrix.coloring_zero_ne_one_of_mem`,
  `PaperLib.Matrix.not_colorable_one_of_mem_zero_one`,
  `PaperLib.Matrix.cprWitnessPattern`, `PaperLib.Matrix.mem_cprWitnessPattern_iff`,
  `PaperLib.Matrix.instDecidableMemCprWitnessPattern`, `PaperLib.Matrix.cprWitnessColorFun`,
  `PaperLib.Matrix.cprWitnessColoring`, `PaperLib.Matrix.cprWitnessColoring_apply`,
  `PaperLib.Matrix.colConflictGraph_cprWitnessPattern_chromaticNumber`,
  `PaperLib.Matrix.cprWitnessMatrix`, `PaperLib.Matrix.cprWitnessMatrix_supportPattern_subset`,
  `PaperLib.Matrix.cprWitnessMatrix_mul_seedMatrix`,
  `PaperLib.Matrix.recoverColCompressed_cprWitness_eq_self`,
  `PaperLib.Matrix.recoverColCompressed_cprWitnessMatrix_eq_self`,
  `PaperLib.Matrix.cprBadColorFun`, `PaperLib.Matrix.cprCollisionMatrix`,
  `PaperLib.Matrix.cprCollisionMatrix_supportPattern_subset`,
  `PaperLib.Matrix.cprCollisionMatrix_mul_seedMatrix_ne`,
  `PaperLib.Matrix.recoverColCompressed_cprCollisionMatrix_ne`.

## References

- A. R. Curtis, M. J. D. Powell, and J. K. Reid, *On the Estimation of Sparse Jacobian Matrices*,
  J. Inst. Math. Appl. 13 (1974), 117–119, doi:10.1093/imamat/13.1.117.
- A. H. Gebremedhin, F. Manne, and A. Pothen, *What Color Is Your Jacobian? Graph Coloring for
  Computing Derivatives*, SIAM Rev. 47 (2005), 629–705, doi:10.1137/s0036144504444711.
- A. Griewank and A. Walther, *Evaluating Derivatives: Principles and Techniques of Algorithmic
  Differentiation*, 2nd ed., SIAM, Philadelphia, PA, 2008, doi:10.1137/1.9780898717761,
  ISBN 978-0-89871-659-7.
-/

public section

open Matrix

namespace PaperLib.Matrix

/-! ### 1. Column conflict graph, symmetric sparsity patterns, and seed matrices -/

section ConflictGraphAndSeed

/-- The Curtis–Powell–Reid column conflict graph on vertex type `n` induced by a sparsity pattern
`S ⊆ m × n`: distinct columns `j₁ ≠ j₂` are adjacent if and only if some row `i : m` satisfies
`(i, j₁) ∈ S` and `(i, j₂) ∈ S`. -/
@[expose] def colConflictGraph {m n : Type*} (S : Set (m × n)) : SimpleGraph n where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ∃ i : m, (i, j₁) ∈ S ∧ (i, j₂) ∈ S
  symm := ⟨fun _ _ ⟨hne, i, h₁, h₂⟩ ↦ ⟨hne.symm, i, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem colConflictGraph_def {m n : Type*} (S : Set (m × n)) :
    colConflictGraph S =
      { Adj := fun j₁ j₂ ↦ j₁ ≠ j₂ ∧ ∃ i : m, (i, j₁) ∈ S ∧ (i, j₂) ∈ S
        symm := ⟨fun _ _ ⟨hne, i, h₁, h₂⟩ ↦ ⟨hne.symm, i, h₂, h₁⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

@[simp, grind =] theorem colConflictGraph_adj {m n : Type*} {S : Set (m × n)} {j₁ j₂ : n} :
    (colConflictGraph S).Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ∃ i : m, (i, j₁) ∈ S ∧ (i, j₂) ∈ S :=
  Iff.rfl

/-- Enlarging a sparsity pattern `S ⊆ T` preserves or adds edges in `colConflictGraph`. -/
theorem colConflictGraph_mono {m n : Type*} {S T : Set (m × n)} (hST : S ⊆ T) :
    colConflictGraph S ≤ colConflictGraph T :=
  fun _ _ ⟨hne, i, h₁, h₂⟩ ↦ ⟨hne, i, hST h₁, hST h₂⟩

@[simp, grind =] theorem colConflictGraph_empty {m n : Type*} :
    colConflictGraph (∅ : Set (m × n)) = ⊥ := by
  ext j₁ j₂
  simp

@[simp, grind =] theorem colConflictGraph_diagSparsity {n : Type*} :
    colConflictGraph (diagSparsity n) = ⊥ := by
  ext j₁ j₂
  simp only [colConflictGraph_adj, mem_diagSparsity_iff, SimpleGraph.bot_adj, iff_false, not_and,
    not_exists]
  intro hne i h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- Two distinct columns are adjacent in `colConflictGraph S` if and only if their column sparsity
sets `colSparsity S j₁` and `colSparsity S j₂` are not disjoint. -/
theorem colConflictGraph_adj_iff_not_disjoint_colSparsity {m n : Type*} {S : Set (m × n)}
    {j₁ j₂ : n} :
    (colConflictGraph S).Adj j₁ j₂ ↔
      j₁ ≠ j₂ ∧ ¬ Disjoint (colSparsity S j₁) (colSparsity S j₂) := by
  rw [colConflictGraph_adj, Set.not_disjoint_iff]
  simp only [mem_colSparsity_iff]

/-- A square sparsity pattern `S ⊆ n × n` is symmetric if `(i, j) ∈ S` implies `(j, i) ∈ S`. -/
@[expose] def IsSymmPattern {n : Type*} (S : Set (n × n)) : Prop :=
  ∀ ⦃i j : n⦄, (i, j) ∈ S → (j, i) ∈ S

theorem isSymmPattern_def {n : Type*} (S : Set (n × n)) :
    IsSymmPattern S ↔ ∀ ⦃i j : n⦄, (i, j) ∈ S → (j, i) ∈ S :=
  Iff.rfl

/-- Symmetry of a sparsity pattern swaps coordinate membership. -/
theorem IsSymmPattern.mem_symm {n : Type*} {S : Set (n × n)} (hS : IsSymmPattern S)
    {i j : n} (hij : (i, j) ∈ S) : (j, i) ∈ S :=
  hS hij

/-- The diagonal sparsity pattern `diagSparsity n` is symmetric. -/
theorem isSymmPattern_diagSparsity {n : Type*} : IsSymmPattern (diagSparsity n) :=
  fun _ _ h ↦ h.symm

/-- Every block-diagonal sparsity pattern `blockDiagSparsity b` is symmetric. -/
theorem isSymmPattern_blockDiagSparsity {n β : Type*} (b : n → β) :
    IsSymmPattern (blockDiagSparsity b) :=
  fun _ _ h ↦ h.symm

/-- The support pattern `A.supportPattern` of any symmetric matrix `A : Matrix n n R` is a
symmetric sparsity pattern. -/
theorem isSymmPattern_supportPattern_of_isSymm {n R : Type*} [Zero R] {A : Matrix n n R}
    (hA : A.IsSymm) : IsSymmPattern A.supportPattern :=
  fun _ _ hij hzero ↦ hij (hA.apply _ _ ▸ hzero)

/-- Compressed seed matrix `seedMatrix c : Matrix n α R` associated with a column color assignment
`c : n → α`, having entry `1` at `(j, a)` when `c j = a` and `0` otherwise. -/
@[expose] def seedMatrix {n α R : Type*} [DecidableEq α] [Zero R] [One R] (c : n → α) :
    Matrix n α R :=
  Matrix.of fun j a ↦ if c j = a then 1 else 0

theorem seedMatrix_def {n α R : Type*} [DecidableEq α] [Zero R] [One R] (c : n → α) :
    (seedMatrix c : Matrix n α R) = Matrix.of fun j a ↦ if c j = a then 1 else 0 :=
  rfl

@[simp, grind =] theorem seedMatrix_apply {n α R : Type*} [DecidableEq α] [Zero R] [One R]
    (c : n → α) (j : n) (a : α) :
    (seedMatrix c : Matrix n α R) j a = if c j = a then 1 else 0 :=
  rfl

/-- Using the identity coloring `id : n → n` yields the identity seed matrix `1`. -/
theorem seedMatrix_id {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    (seedMatrix (id : n → n) : Matrix n n R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Entrywise formula for right-multiplying by `seedMatrix c`: `(A * seedMatrix c) i a` sums
`A i j` over all columns `j` assigned color `a`. -/
theorem mul_seedMatrix_apply {m n α R : Type*} [Fintype n] [DecidableEq α]
    [NonAssocSemiring R] (A : Matrix m n R) (c : n → α) (i : m) (a : α) :
    (A * seedMatrix (R := R) c) i a = ∑ j : n, if c j = a then A i j else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c j = a <;> simp [h]

/-- Uncompress a column-compressed matrix `B : Matrix m α R` back to `Matrix m n R` over a
sparsity pattern `S ⊆ m × n` along a column assignment `c : n → α`, reading `B i (c j)` on
`(i, j) ∈ S` and `0` outside `S`. -/
@[expose] def recoverColCompressed {m n α R : Type*} [Zero R] (S : Set (m × n)) (c : n → α)
    (B : Matrix m α R) [DecidablePred (· ∈ S)] : Matrix m n R :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then B i (c j) else 0

theorem recoverColCompressed_def {m n α R : Type*} [Zero R] (S : Set (m × n)) (c : n → α)
    (B : Matrix m α R) [DecidablePred (· ∈ S)] :
    recoverColCompressed S c B = Matrix.of fun i j ↦ if (i, j) ∈ S then B i (c j) else 0 :=
  rfl

@[simp, grind =] theorem recoverColCompressed_apply {m n α R : Type*} [Zero R]
    (S : Set (m × n)) (c : n → α) (B : Matrix m α R) [DecidablePred (· ∈ S)] (i : m) (j : n) :
    recoverColCompressed S c B i j = if (i, j) ∈ S then B i (c j) else 0 :=
  rfl

/-- Every uncompressed matrix `recoverColCompressed S c B` lies in `sparsitySubmodule R S`. -/
theorem recoverColCompressed_mem_sparsitySubmodule {m n α R : Type*} [Semiring R]
    (S : Set (m × n)) (c : n → α) (B : Matrix m α R) [DecidablePred (· ∈ S)] :
    recoverColCompressed S c B ∈ sparsitySubmodule R S :=
  fun _ _ hij ↦ by simp [hij]

end ConflictGraphAndSeed

/-! ### 2. Exact Curtis–Powell–Reid Jacobian and symmetric Hessian recovery -/

section ExactRecovery

/-- Under a proper coloring `C` of `colConflictGraph S`, two entries `(i, j)` and `(i, j')` in `S`
sharing a row and assigned the same color must come from the same column (`j = j'`). -/
theorem eq_of_mem_colConflictGraph_coloring_eq {m n α : Type*} {S : Set (m × n)}
    (C : (colConflictGraph S).Coloring α) {i : m} {j j' : n}
    (hj : (i, j) ∈ S) (hj' : (i, j') ∈ S) (hc : C j = C j') : j = j' := by
  by_contra hne
  exact C.valid ⟨hne, i, hj, hj'⟩ hc

/-- Any entry `(i, j)` outside a superset `S` of `A.supportPattern` vanishes. -/
theorem entry_eq_zero_of_not_mem_of_supportPattern_subset {m n R : Type*} [Zero R]
    {S : Set (m × n)} {A : Matrix m n R} (hA : A.supportPattern ⊆ S) {i : m} {j : n}
    (hij : (i, j) ∉ S) : A i j = 0 := by
  by_contra hne
  exact hij (hA hne)

/-- Exact Curtis–Powell–Reid compressed Jacobian recovery: if `A.supportPattern ⊆ S` and `C` is a
proper coloring of `colConflictGraph S`, then every `(i, j) ∈ S` satisfies
`(A * seedMatrix C) i (C j) = A i j`. -/
theorem mul_seedMatrix_apply_of_supportPattern_subset {m n α R : Type*} [Fintype n]
    [DecidableEq α] [NonAssocSemiring R] {S : Set (m × n)} {A : Matrix m n R}
    (hA : A.supportPattern ⊆ S) (C : (colConflictGraph S).Coloring α) {i : m} {j : n}
    (hij : (i, j) ∈ S) : (A * seedMatrix (R := R) C) i (C j) = A i j := by
  rw [mul_seedMatrix_apply]
  refine Finset.sum_eq_single j ?_ (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp)
  intro j' _ hj'ne
  by_cases hcj : C j' = C j
  · have hj'not : (i, j') ∉ S := fun hj'S ↦
      hj'ne (eq_of_mem_colConflictGraph_coloring_eq C hj'S hij hcj)
    simp [hcj, entry_eq_zero_of_not_mem_of_supportPattern_subset hA hj'not]
  · simp [hcj]

/-- Submodule form of exact Curtis–Powell–Reid Jacobian recovery for `A ∈ sparsitySubmodule R S`. -/
theorem mul_seedMatrix_apply_of_mem_sparsitySubmodule {m n α R : Type*} [Fintype n]
    [DecidableEq α] [Semiring R] {S : Set (m × n)} {A : Matrix m n R}
    (hA : A ∈ sparsitySubmodule R S) (C : (colConflictGraph S).Coloring α) {i : m} {j : n}
    (hij : (i, j) ∈ S) : (A * seedMatrix (R := R) C) i (C j) = A i j :=
  mul_seedMatrix_apply_of_supportPattern_subset
    (mem_sparsitySubmodule_iff_supportPattern_subset.mp hA) C hij

/-- Exact Curtis–Powell–Reid symmetric Hessian recovery: if `A : Matrix n n R` is symmetric with
`A.supportPattern ⊆ S` and `C` is a proper coloring of `colConflictGraph S`, then every
`(i, j) ∈ S` satisfies `A j i = (A * seedMatrix C) i (C j)`. -/
theorem symm_mul_seedMatrix_apply_of_supportPattern_subset {n α R : Type*} [Fintype n]
    [DecidableEq α] [NonAssocSemiring R] {S : Set (n × n)} {A : Matrix n n R}
    (hAsymm : A.IsSymm) (hA : A.supportPattern ⊆ S) (C : (colConflictGraph S).Coloring α)
    {i j : n} (hij : (i, j) ∈ S) : A j i = (A * seedMatrix (R := R) C) i (C j) := by
  rw [hAsymm.apply i j, mul_seedMatrix_apply_of_supportPattern_subset hA C hij]

/-- Symmetric-pattern swap form of Curtis–Powell–Reid Hessian recovery: when `S` satisfies
`IsSymmPattern S` and `A : Matrix n n R` is symmetric with `A.supportPattern ⊆ S`, any
`(i, j) ∈ S` satisfies `A i j = (A * seedMatrix C) j (C i)`. -/
theorem symm_mul_seedMatrix_apply_swap_of_isSymmPattern {n α R : Type*} [Fintype n]
    [DecidableEq α] [NonAssocSemiring R] {S : Set (n × n)} {A : Matrix n n R}
    (hAsymm : A.IsSymm) (hA : A.supportPattern ⊆ S) (hS : IsSymmPattern S)
    (C : (colConflictGraph S).Coloring α) {i j : n} (hij : (i, j) ∈ S) :
    A i j = (A * seedMatrix (R := R) C) j (C i) :=
  symm_mul_seedMatrix_apply_of_supportPattern_subset hAsymm hA C (hS hij)

/-- Full-matrix Curtis–Powell–Reid reconstruction: if `A.supportPattern ⊆ S` and `C` is a proper
coloring of `colConflictGraph S`, then `recoverColCompressed S C (A * seedMatrix C) = A`. -/
theorem recoverColCompressed_mul_seedMatrix_eq_self {m n α R : Type*} [Fintype n]
    [DecidableEq α] [NonAssocSemiring R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (C : (colConflictGraph S).Coloring α) {A : Matrix m n R} (hA : A.supportPattern ⊆ S) :
    recoverColCompressed S C (A * seedMatrix C) = A := by
  ext i j
  by_cases hij : (i, j) ∈ S
  · simp [hij, mul_seedMatrix_apply_of_supportPattern_subset hA C hij]
  · simp [hij, entry_eq_zero_of_not_mem_of_supportPattern_subset hA hij]

/-- Submodule form of full-matrix Curtis–Powell–Reid reconstruction for
`A ∈ sparsitySubmodule R S`. -/
theorem recoverColCompressed_mul_seedMatrix_eq_self_of_mem_sparsitySubmodule {m n α R : Type*}
    [Fintype n] [DecidableEq α] [Semiring R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (C : (colConflictGraph S).Coloring α) {A : Matrix m n R} (hA : A ∈ sparsitySubmodule R S) :
    recoverColCompressed S C (A * seedMatrix C) = A :=
  recoverColCompressed_mul_seedMatrix_eq_self S C
    (mem_sparsitySubmodule_iff_supportPattern_subset.mp hA)

end ExactRecovery

/-! ### 3. Concrete `Fin 2 × Fin 3` positive and sharpness witnesses -/

section FinTwoThreeWitnesses

/-- Sharpness witness (adjacency): if `(0, 0) ∈ S` and `(0, 1) ∈ S` for `S : Set (Fin 2 × Fin 3)`,
then columns `0` and `1` are adjacent in `colConflictGraph S`. -/
theorem colConflictGraph_adj_zero_one_of_mem {S : Set (Fin 2 × Fin 3)}
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) : (colConflictGraph S).Adj 0 1 :=
  ⟨by decide, 0, h00, h01⟩

/-- Sharpness witness (impossibility of merging): if `(0, 0) ∈ S` and `(0, 1) ∈ S`, then no
proper coloring of `colConflictGraph S` can assign the same color to columns `0` and `1`. -/
theorem coloring_zero_ne_one_of_mem {α : Type*} {S : Set (Fin 2 × Fin 3)}
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (C : (colConflictGraph S).Coloring α) :
    C 0 ≠ C 1 :=
  C.valid (colConflictGraph_adj_zero_one_of_mem h00 h01)

/-- Any `2 × 3` pattern in which columns `0` and `1` share row `0` is not `1`-colorable. -/
theorem not_colorable_one_of_mem_zero_one {S : Set (Fin 2 × Fin 3)}
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) : ¬ (colConflictGraph S).Colorable 1 := by
  rintro ⟨C⟩
  exact coloring_zero_ne_one_of_mem h00 h01 C (Subsingleton.elim (C 0) (C 1))

/-- Concrete `2 × 3` bidiagonal-like sparsity pattern `{(0, 0), (0, 1), (1, 2)}`. -/
@[expose] def cprWitnessPattern : Set (Fin 2 × Fin 3) :=
  {(0, 0), (0, 1), (1, 2)}

theorem mem_cprWitnessPattern_iff {p : Fin 2 × Fin 3} :
    p ∈ cprWitnessPattern ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 2) := by
  simp [cprWitnessPattern]

/-- Computable decidability of membership in `cprWitnessPattern`. -/
instance instDecidableMemCprWitnessPattern (p : Fin 2 × Fin 3) :
    Decidable (p ∈ cprWitnessPattern) :=
  decidable_of_iff (p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 2)) mem_cprWitnessPattern_iff.symm

/-- Explicit `2`-coloring map `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` on `Fin 3`. -/
@[expose] def cprWitnessColorFun : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- Proper `2`-coloring of `colConflictGraph cprWitnessPattern`. -/
@[expose] def cprWitnessColoring : (colConflictGraph cprWitnessPattern).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk cprWitnessColorFun <| by
    intro j₁ j₂ ⟨hne, i, h₁, h₂⟩
    rw [mem_cprWitnessPattern_iff] at h₁ h₂
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i <;> simp_all [cprWitnessColorFun]

@[simp, grind =] theorem cprWitnessColoring_apply (j : Fin 3) :
    cprWitnessColoring j = cprWitnessColorFun j :=
  rfl

/-- The column conflict graph of `cprWitnessPattern` has chromatic number `2`. -/
theorem colConflictGraph_cprWitnessPattern_chromaticNumber :
    (colConflictGraph cprWitnessPattern).chromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using cprWitnessColoring.colorable.chromaticNumber_le
  · exact SimpleGraph.two_le_chromaticNumber_of_adj
      (colConflictGraph_adj_zero_one_of_mem (by simp [cprWitnessPattern])
        (by simp [cprWitnessPattern]))

/-- Arbitrary-matrix positive witness: `cprWitnessColoring` recovers every `2 × 3` integer matrix
supported on `cprWitnessPattern`. -/
theorem recoverColCompressed_cprWitness_eq_self [DecidablePred (· ∈ cprWitnessPattern)]
    {A : Matrix (Fin 2) (Fin 3) ℤ} (hA : A.supportPattern ⊆ cprWitnessPattern) :
    recoverColCompressed cprWitnessPattern cprWitnessColoring
      (A * seedMatrix cprWitnessColoring) = A :=
  recoverColCompressed_mul_seedMatrix_eq_self cprWitnessPattern cprWitnessColoring hA

/-- Explicit `2 × 3` integer matrix with nonzero entries at `(0, 0)`, `(0, 1)`, and `(1, 2)`. -/
@[expose] def cprWitnessMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => -5
    | 1, 2 => 7
    | _, _ => 0

/-- The support of `cprWitnessMatrix` is contained in `cprWitnessPattern`. -/
theorem cprWitnessMatrix_supportPattern_subset :
    cprWitnessMatrix.supportPattern ⊆ cprWitnessPattern := by
  rintro ⟨i, j⟩ hij
  fin_cases i <;> fin_cases j <;> simp_all [cprWitnessMatrix, cprWitnessPattern]

/-- Explicit evaluation of `cprWitnessMatrix * seedMatrix cprWitnessColoring` as a `2 × 2`
compressed matrix. -/
theorem cprWitnessMatrix_mul_seedMatrix :
    cprWitnessMatrix * seedMatrix cprWitnessColoring =
      Matrix.of fun (i a : Fin 2) ↦
        match i, a with
        | 0, 0 => 3
        | 0, 1 => -5
        | 1, 0 => 7
        | 1, 1 => 0 := by
  ext i a
  rw [mul_seedMatrix_apply]
  fin_cases i <;> fin_cases a <;>
    simp [Fin.sum_univ_three, cprWitnessMatrix, cprWitnessColorFun]

/-- Concrete matrix recovery witness on `cprWitnessMatrix`. -/
theorem recoverColCompressed_cprWitnessMatrix_eq_self [DecidablePred (· ∈ cprWitnessPattern)] :
    recoverColCompressed cprWitnessPattern cprWitnessColoring
      (cprWitnessMatrix * seedMatrix cprWitnessColoring) = cprWitnessMatrix :=
  recoverColCompressed_cprWitness_eq_self cprWitnessMatrix_supportPattern_subset

/-- Invalid `2`-color assignment `0 ↦ 0, 1 ↦ 0, 2 ↦ 1` that merges conflicting columns `0` and
`1`. -/
@[expose] def cprBadColorFun : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Explicit `2 × 3` integer matrix with entries `1` at `(0, 0)` and `(0, 1)`. -/
@[expose] def cprCollisionMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | _, _ => 0

/-- Whenever `(0, 0) ∈ S` and `(0, 1) ∈ S`, `cprCollisionMatrix` has support contained in `S`. -/
theorem cprCollisionMatrix_supportPattern_subset {S : Set (Fin 2 × Fin 3)}
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) :
    cprCollisionMatrix.supportPattern ⊆ S := by
  rintro ⟨i, j⟩ hij
  fin_cases i <;> fin_cases j <;> simp_all [cprCollisionMatrix]

/-- Merging conflicting columns `0` and `1` via `cprBadColorFun` produces a strict collision at
`(0, 0)` in `cprCollisionMatrix * seedMatrix cprBadColorFun`. -/
theorem cprCollisionMatrix_mul_seedMatrix_ne :
    (cprCollisionMatrix * seedMatrix (R := ℤ) cprBadColorFun) 0 0 ≠ cprCollisionMatrix 0 0 := by
  rw [mul_seedMatrix_apply]
  simp [Fin.sum_univ_three, cprCollisionMatrix, cprBadColorFun]

/-- Uncompressing the colliding product `cprCollisionMatrix * seedMatrix cprBadColorFun` fails to
recover `cprCollisionMatrix` whenever `(0, 0) ∈ S`. -/
theorem recoverColCompressed_cprCollisionMatrix_ne {S : Set (Fin 2 × Fin 3)}
    [DecidablePred (· ∈ S)] (h00 : (0, 0) ∈ S) :
    recoverColCompressed S cprBadColorFun (cprCollisionMatrix * seedMatrix cprBadColorFun) ≠
      cprCollisionMatrix := by
  intro heq
  have h00eq :
      recoverColCompressed S cprBadColorFun
        (cprCollisionMatrix * seedMatrix cprBadColorFun) 0 0 = cprCollisionMatrix 0 0 :=
    congrFun (congrFun heq 0) 0
  rw [recoverColCompressed_apply, ite_eq_left h00] at h00eq
  exact cprCollisionMatrix_mul_seedMatrix_ne h00eq

end FinTwoThreeWitnesses

end PaperLib.Matrix
