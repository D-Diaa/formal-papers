module

public import PaperLib.Combinatorics.AlternatingSignMatrix.Basic
public import PaperLib.Geometry.Convex.RegularPolytope
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Partial Alternating Sign Matrices, Polytopes, and Grid Sum-Labelings

This module develops the combinatorial and polyhedral foundations of **partial alternating sign
matrices** (PASMs), the **partial alternating sign matrix polytope** $\mathrm{PASM}(m, n)$ and
**alternating sign matrix polytope** $\mathrm{ASM}(n)$ in $\mathbb{R}^{mn}$ (modeled as
`Fin m × Fin n → ℝ`), and the **grid graph** $\Gamma_{(m, n)}$ with **sum-labelings** of
Heuer and Striker (2022).

An `m × n` integer matrix `A` is a partial alternating sign matrix
(`Matrix.IsPartialAlternatingSign A`) if:
1. Every entry `A i j` belongs to `{-1, 0, 1}`;
2. All partial column sums `∑_{i' ≤ i} A i' j` belong to `{0, 1}`;
3. All partial row sums `∑_{j' ≤ j} A i j'` belong to `{0, 1}`.

Unlike alternating sign matrices, full row and column sums are not required to equal `1` (they lie
in `{0, 1}`), and the matrix need not be square.

## Main declarations

* `Matrix.IsPartialAlternatingSign`: predicate on `Matrix (Fin m) (Fin n) ℤ`, with
  `Matrix.isPartialAlternatingSign_def`, `Matrix.isPartialAlternatingSign_iff`,
  `Matrix.instDecidableIsPartialAlternatingSign`,
  `Matrix.IsAlternatingSign.isPartialAlternatingSign`, and
  `Matrix.isAlternatingSign_iff_isPartialAlternatingSign_and_sums`.
* `PartialAlternatingSignMatrix`: bundled `m × n` partial alternating sign matrices with `@[ext]`,
  coercions, `DecidableEq`, `Fintype`, `Inhabited`, `zero`, `transpose`, `ofAlternatingSignMatrix`.
* `Matrix.toRealVec`, `Matrix.toIntVec`, `Matrix.pasmPolytope`, `Matrix.asmPolytope`: real vector
  realization, PASM/ASM polytopes (`Matrix.isPolytope_pasmPolytope`,
  `Matrix.isPolytope_asmPolytope`, `Matrix.asmPolytope_subset_pasmPolytope`), partial-sum bounds,
  and unit full-sum identities.
* `GridEdge`, `Matrix.gridPartialSumLabel`, `Matrix.gridPartialSumLabelLinear`,
  `Matrix.basicSumLabeling`, `Matrix.sumLabelingOfFinset`: edges of $\Gamma_{(m, n)}$, injective
  partial-sum edge labelings, and finite sum-labelings.
* `Matrix.extremePoints_pasmPolytope`, `Matrix.extremePoints_asmPolytope`: exact vertex
  characterizations of `pasmPolytope m n` and `asmPolytope n`.
* `Matrix.convexHull_of_sumLabeling_eq`, `Matrix.isFace_pasmPolytope_of_sumLabeling`: slice
  characterization and face theorem (`Convex.IsFace`) for `{0, 1}`-valued sum-labelings.
* Concrete witnesses: `PartialAlternatingSignMatrix.nonAsmNegOne3`,
  `Matrix.exists_isPartialAlternatingSign_with_neg_one_not_asm_fin_three`, and
  `Matrix.exists_not_isPartialAlternatingSign_fin_two`.
-/

@[expose] public section

open Set Finset

/-! ### 1. Partial Alternating Sign Matrices -/

namespace Matrix

/-- An `m × n` integer matrix `A` is a **partial alternating sign matrix**
(`IsPartialAlternatingSign A`) if:
1. Every entry `A i j` belongs to `{-1, 0, 1}`;
2. All partial column sums `∑_{i' ≤ i} A i' j` belong to `{0, 1}`;
3. All partial row sums `∑_{j' ≤ j} A i j'` belong to `{0, 1}`. -/
def IsPartialAlternatingSign {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i j, (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨
    (∑ i' : Fin m with i' ≤ i, A i' j) = 1) ∧
  (∀ i j, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
    (∑ j' : Fin n with j' ≤ j, A i j') = 1)

/-- Definitional unfolding of `Matrix.IsPartialAlternatingSign`. -/
theorem isPartialAlternatingSign_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsPartialAlternatingSign A ↔
      (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨
        (∑ i' : Fin m with i' ≤ i, A i' j) = 1) ∧
      (∀ i j, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, A i j') = 1) := Iff.rfl

/-- Characterization of `Matrix.IsPartialAlternatingSign`. -/
@[simp, grind =]
theorem isPartialAlternatingSign_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsPartialAlternatingSign A ↔
      (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨
        (∑ i' : Fin m with i' ≤ i, A i' j) = 1) ∧
      (∀ i j, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
        (∑ j' : Fin n with j' ≤ j, A i j') = 1) := Iff.rfl

/-- Decidability of `Matrix.IsPartialAlternatingSign`. -/
instance instDecidableIsPartialAlternatingSign {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsPartialAlternatingSign A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) :=
    fun _ ↦ inferInstance
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨
      (∑ i' : Fin m with i' ≤ i, A i' j) = 1) := fun _ ↦ inferInstance
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨
      (∑ j' : Fin n with j' ≤ j, A i j') = 1) := fun _ ↦ inferInstance
  decidable_of_iff _ (isPartialAlternatingSign_iff A).symm

/-- Every alternating sign matrix is a partial alternating sign matrix. -/
theorem IsAlternatingSign.isPartialAlternatingSign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsAlternatingSign A) : IsPartialAlternatingSign A :=
  ⟨h.1, h.2.2.1, h.2.1⟩

/-- An `n × n` integer matrix is an alternating sign matrix if and only if it is a partial
alternating sign matrix whose full row and column sums all equal `1`. -/
theorem isAlternatingSign_iff_isPartialAlternatingSign_and_sums {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAlternatingSign A ↔
      IsPartialAlternatingSign A ∧
      (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, A i j = 1) :=
  ⟨fun h ↦ ⟨h.isPartialAlternatingSign, h.rowSum_eq_one, h.colSum_eq_one⟩,
   fun ⟨⟨hent, hcolp, hrowp⟩, hrow, hcol⟩ ↦ ⟨hent, hrowp, hcolp, hrow, hcol⟩⟩

/-- The zero `m × n` integer matrix is a partial alternating sign matrix. -/
theorem isPartialAlternatingSign_zero (m n : ℕ) :
    IsPartialAlternatingSign (0 : Matrix (Fin m) (Fin n) ℤ) :=
  ⟨fun _ _ ↦ Or.inr (Or.inl rfl), fun _ _ ↦ Or.inl (by simp), fun _ _ ↦ Or.inl (by simp)⟩

namespace IsPartialAlternatingSign
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

/-- Every entry of a partial alternating sign matrix lies in `{-1, 0, 1}`. -/
theorem entry_mem (h : IsPartialAlternatingSign A) (i : Fin m) (j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := h.1 i j

/-- Every entry of a partial alternating sign matrix is at least `-1`. -/
theorem entry_ge_neg_one (h : IsPartialAlternatingSign A) (i : Fin m) (j : Fin n) :
    -1 ≤ A i j := by rcases h.entry_mem i j with h' | h' | h' <;> omega

/-- Every entry of a partial alternating sign matrix is at most `1`. -/
theorem entry_le_one (h : IsPartialAlternatingSign A) (i : Fin m) (j : Fin n) :
    A i j ≤ 1 := by rcases h.entry_mem i j with h' | h' | h' <;> omega

/-- Every partial column sum of a partial alternating sign matrix lies in `{0, 1}`. -/
theorem partialColSum_eq_zero_or_one (h : IsPartialAlternatingSign A) (i : Fin m) (j : Fin n) :
    (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨ (∑ i' : Fin m with i' ≤ i, A i' j) = 1 :=
  h.2.1 i j

/-- Every partial row sum of a partial alternating sign matrix lies in `{0, 1}`. -/
theorem partialRowSum_eq_zero_or_one (h : IsPartialAlternatingSign A) (i : Fin m) (j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨ (∑ j' : Fin n with j' ≤ j, A i j') = 1 :=
  h.2.2 i j

/-- Transposing a partial alternating sign matrix yields a partial alternating sign matrix. -/
theorem transpose (h : IsPartialAlternatingSign A) : IsPartialAlternatingSign Aᵀ :=
  ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2.2 j i, fun i j ↦ h.2.1 j i⟩
end IsPartialAlternatingSign

/-- Transposition preserves `Matrix.IsPartialAlternatingSign`. -/
theorem isPartialAlternatingSign_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsPartialAlternatingSign Aᵀ ↔ IsPartialAlternatingSign A :=
  ⟨IsPartialAlternatingSign.transpose, IsPartialAlternatingSign.transpose⟩
end Matrix

/-! ### 2. Bundled Partial Alternating Sign Matrices -/

/-- A **partial alternating sign matrix** of shape `m × n` is an `m × n` integer matrix satisfying
`Matrix.IsPartialAlternatingSign`. -/
@[ext]
structure PartialAlternatingSignMatrix (m n : ℕ) where
  /-- The underlying `m × n` integer matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies the partial alternating sign conditions. -/
  isPartialAlternatingSign : Matrix.IsPartialAlternatingSign toMatrix

namespace PartialAlternatingSignMatrix
section BasicAPI
variable {m n : ℕ}

/-- Coercion from `PartialAlternatingSignMatrix m n` to `Matrix (Fin m) (Fin n) ℤ`. -/
instance instCoeOutMatrix :
    CoeOut (PartialAlternatingSignMatrix m n) (Matrix (Fin m) (Fin n) ℤ) where
  coe := toMatrix

/-- Function-like entry evaluation `(A : PartialAlternatingSignMatrix m n) i j`. -/
instance instCoeFun :
    CoeFun (PartialAlternatingSignMatrix m n) (fun _ ↦ Fin m → Fin n → ℤ) where
  coe A := A.toMatrix

/-- Entrywise extensionality for `PartialAlternatingSignMatrix`. -/
theorem ext_apply {A B : PartialAlternatingSignMatrix m n}
    (h : ∀ i : Fin m, ∀ j : Fin n, A i j = B i j) : A = B :=
  PartialAlternatingSignMatrix.ext (Matrix.ext h)

/-- Decidable equality on `PartialAlternatingSignMatrix m n`. -/
instance instDecidableEq : DecidableEq (PartialAlternatingSignMatrix m n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) PartialAlternatingSignMatrix.ext_iff.symm

/-- Canonical equivalence from `PartialAlternatingSignMatrix m n` onto the subtype of
`{-1, 0, 1}`-valued grids satisfying `Matrix.IsPartialAlternatingSign`. -/
def equivBoundedGrid (m n : ℕ) :
    PartialAlternatingSignMatrix m n ≃
      {f : Fin m × Fin n → Finset.Icc (-1 : ℤ) 1 //
        Matrix.IsPartialAlternatingSign (Matrix.of fun i j ↦ (f (i, j) : ℤ))} where
  toFun A :=
    ⟨fun p ↦ ⟨A p.1 p.2, Finset.mem_Icc.mpr
      ⟨A.isPartialAlternatingSign.entry_ge_neg_one p.1 p.2,
        A.isPartialAlternatingSign.entry_le_one p.1 p.2⟩⟩, A.isPartialAlternatingSign⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℤ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

/-- Finite enumeration of `PartialAlternatingSignMatrix m n`. -/
instance instFintype (m n : ℕ) : Fintype (PartialAlternatingSignMatrix m n) :=
  have : DecidablePred (fun f : Fin m × Fin n → Finset.Icc (-1 : ℤ) 1 ↦
      Matrix.IsPartialAlternatingSign (Matrix.of fun i j ↦ (f (i, j) : ℤ))) :=
    fun _ ↦ Matrix.instDecidableIsPartialAlternatingSign _
  Fintype.ofEquiv _ (equivBoundedGrid m n).symm

/-- The zero `m × n` partial alternating sign matrix. -/
def zero (m n : ℕ) : PartialAlternatingSignMatrix m n :=
  ⟨0, Matrix.isPartialAlternatingSign_zero m n⟩

theorem zero_def (m n : ℕ) : zero m n = ⟨0, Matrix.isPartialAlternatingSign_zero m n⟩ := rfl

@[simp, grind =] theorem zero_toMatrix (m n : ℕ) : (zero m n).toMatrix = 0 := rfl

@[simp, grind =] theorem zero_apply (i : Fin m) (j : Fin n) : zero m n i j = 0 := rfl

/-- Default inhabitant of `PartialAlternatingSignMatrix m n` (the zero matrix). -/
instance instInhabited (m n : ℕ) : Inhabited (PartialAlternatingSignMatrix m n) := ⟨zero m n⟩

/-- Transpose of a partial alternating sign matrix. -/
def transpose (A : PartialAlternatingSignMatrix m n) : PartialAlternatingSignMatrix n m :=
  ⟨A.toMatrix.transpose, A.isPartialAlternatingSign.transpose⟩

theorem transpose_def (A : PartialAlternatingSignMatrix m n) :
    A.transpose = ⟨A.toMatrix.transpose, A.isPartialAlternatingSign.transpose⟩ := rfl

@[simp, grind =]
theorem transpose_apply (A : PartialAlternatingSignMatrix m n) (i : Fin n) (j : Fin m) :
    A.transpose i j = A j i := rfl

@[simp]
theorem transpose_toMatrix (A : PartialAlternatingSignMatrix m n) :
    A.transpose.toMatrix = A.toMatrix.transpose := rfl

/-- Canonical embedding of an `n × n` alternating sign matrix as a partial alternating sign matrix.
-/
def ofAlternatingSignMatrix (A : AlternatingSignMatrix n) : PartialAlternatingSignMatrix n n :=
  ⟨A.toMatrix, A.isAlternatingSign.isPartialAlternatingSign⟩

theorem ofAlternatingSignMatrix_def (A : AlternatingSignMatrix n) :
    ofAlternatingSignMatrix A = ⟨A.toMatrix, A.isAlternatingSign.isPartialAlternatingSign⟩ := rfl

@[simp, grind =]
theorem ofAlternatingSignMatrix_toMatrix (A : AlternatingSignMatrix n) :
    (ofAlternatingSignMatrix A).toMatrix = A.toMatrix := rfl

@[simp, grind =]
theorem ofAlternatingSignMatrix_apply (A : AlternatingSignMatrix n) (i j : Fin n) :
    ofAlternatingSignMatrix A i j = A i j := rfl

/-- The embedding `ofAlternatingSignMatrix` is injective. -/
theorem ofAlternatingSignMatrix_injective :
    Function.Injective (ofAlternatingSignMatrix (n := n)) :=
  fun _ _ h ↦ AlternatingSignMatrix.ext (congrArg toMatrix h)

/-- Every entry of a partial alternating sign matrix belongs to `{-1, 0, 1}`. -/
theorem entry_mem (A : PartialAlternatingSignMatrix m n) (i : Fin m) (j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := A.isPartialAlternatingSign.entry_mem i j

/-- Partial column sums of a partial alternating sign matrix lie in `{0, 1}`. -/
theorem partialColSum_eq_zero_or_one (A : PartialAlternatingSignMatrix m n)
    (i : Fin m) (j : Fin n) :
    (∑ i' : Fin m with i' ≤ i, A i' j) = 0 ∨ (∑ i' : Fin m with i' ≤ i, A i' j) = 1 :=
  A.isPartialAlternatingSign.partialColSum_eq_zero_or_one i j

/-- Partial row sums of a partial alternating sign matrix lie in `{0, 1}`. -/
theorem partialRowSum_eq_zero_or_one (A : PartialAlternatingSignMatrix m n)
    (i : Fin m) (j : Fin n) :
    (∑ j' : Fin n with j' ≤ j, A i j') = 0 ∨ (∑ j' : Fin n with j' ≤ j, A i j') = 1 :=
  A.isPartialAlternatingSign.partialRowSum_eq_zero_or_one i j
end BasicAPI
end PartialAlternatingSignMatrix

/-! ### 3. Real Vector Realization and the PASM / ASM Polytopes -/

namespace Matrix

/-- Real vector realization of an `m × n` integer matrix in `Fin m × Fin n → ℝ`. -/
def toRealVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Fin m × Fin n → ℝ :=
  fun p ↦ (A p.1 p.2 : ℝ)

/-- Definitional unfolding of `Matrix.toRealVec`. -/
theorem toRealVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.toRealVec = fun p ↦ (A p.1 p.2 : ℝ) := rfl

@[simp, grind =]
theorem toRealVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : Fin m × Fin n) :
    A.toRealVec p = (A p.1 p.2 : ℝ) := rfl

/-- Real vector realization of the zero matrix is zero. -/
@[simp]
theorem toRealVec_zero (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℤ).toRealVec = 0 := by ext p; simp

/-- `Matrix.toRealVec` is injective. -/
theorem toRealVec_injective {m n : ℕ} : Function.Injective (toRealVec (m := m) (n := n)) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ Int.cast_injective (congrFun h (i, j))

/-- Integer vector realization of an `m × n` integer matrix in `Fin m × Fin n → ℤ`. -/
def toIntVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Fin m × Fin n → ℤ := fun p ↦ A p.1 p.2

/-- Definitional unfolding of `Matrix.toIntVec`. -/
theorem toIntVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.toIntVec = fun p ↦ A p.1 p.2 := rfl

@[simp, grind =]
theorem toIntVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : Fin m × Fin n) :
    A.toIntVec p = A p.1 p.2 := rfl

/-- `Matrix.toIntVec` is injective. -/
theorem toIntVec_injective {m n : ℕ} : Function.Injective (toIntVec (m := m) (n := n)) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun h (i, j)

/-- The **partial alternating sign matrix polytope** $\mathrm{PASM}(m, n)$ in $\mathbb{R}^{mn}$:
the convex hull of the real vector realizations of all `m × n` partial alternating sign matrices. -/
def pasmPolytope (m n : ℕ) : Set (Fin m × Fin n → ℝ) :=
  convexHull ℝ
    {X | ∃ A : Matrix (Fin m) (Fin n) ℤ, Matrix.IsPartialAlternatingSign A ∧ X = A.toRealVec}

/-- Definitional unfolding of `Matrix.pasmPolytope`. -/
theorem pasmPolytope_def (m n : ℕ) :
    pasmPolytope m n = convexHull ℝ
      {X | ∃ A : Matrix (Fin m) (Fin n) ℤ, Matrix.IsPartialAlternatingSign A ∧ X = A.toRealVec} :=
  rfl

/-- The **alternating sign matrix polytope** $\mathrm{ASM}(n) \subseteq \mathbb{R}^{n^2}$:
the convex hull of the real vector realizations of all `n × n` alternating sign matrices. -/
def asmPolytope (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  convexHull ℝ
    {X | ∃ A : Matrix (Fin n) (Fin n) ℤ, Matrix.IsAlternatingSign A ∧ X = A.toRealVec}

/-- Definitional unfolding of `Matrix.asmPolytope`. -/
theorem asmPolytope_def (n : ℕ) :
    asmPolytope n = convexHull ℝ
      {X | ∃ A : Matrix (Fin n) (Fin n) ℤ, Matrix.IsAlternatingSign A ∧ X = A.toRealVec} :=
  rfl

/-- The generating set of `pasmPolytope m n` equals the range of `toRealVec` on
`PartialAlternatingSignMatrix m n`. -/
theorem pasmPolytope_eq_convexHull_range (m n : ℕ) :
    pasmPolytope m n =
      convexHull ℝ (Set.range fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec) := by
  rw [pasmPolytope_def]; congr 1; ext X; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨A, hA, hX⟩ ↦ ⟨⟨A, hA⟩, hX.symm⟩, fun ⟨M, hM⟩ ↦ ⟨M.toMatrix, M.2, hM.symm⟩⟩

/-- The generating set of `asmPolytope n` equals the range of `toRealVec` on
`AlternatingSignMatrix n`. -/
theorem asmPolytope_eq_convexHull_range (n : ℕ) :
    asmPolytope n =
      convexHull ℝ (Set.range fun M : AlternatingSignMatrix n ↦ M.toMatrix.toRealVec) := by
  rw [asmPolytope_def]; congr 1; ext X; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨A, hA, hX⟩ ↦ ⟨⟨A, hA⟩, hX.symm⟩, fun ⟨M, hM⟩ ↦ ⟨M.toMatrix, M.2, hM.symm⟩⟩

/-- Every partial alternating sign matrix lies in `pasmPolytope m n`. -/
theorem toRealVec_mem_pasmPolytope {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsPartialAlternatingSign A) : A.toRealVec ∈ pasmPolytope m n :=
  subset_convexHull ℝ _ ⟨A, hA, rfl⟩

/-- Every alternating sign matrix lies in `asmPolytope n`. -/
theorem toRealVec_mem_asmPolytope {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAlternatingSign A) : A.toRealVec ∈ asmPolytope n :=
  subset_convexHull ℝ _ ⟨A, hA, rfl⟩

/-- `pasmPolytope m n` is a convex polytope. -/
theorem isPolytope_pasmPolytope (m n : ℕ) : Convex.IsPolytope (pasmPolytope m n) := by
  classical
  refine ⟨Finset.univ.image (fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, pasmPolytope_eq_convexHull_range]

/-- `pasmPolytope m n` is convex. -/
theorem convex_pasmPolytope (m n : ℕ) : Convex ℝ (pasmPolytope m n) := convex_convexHull ℝ _

/-- `0` belongs to `pasmPolytope m n`. -/
theorem zero_mem_pasmPolytope (m n : ℕ) : (0 : Fin m × Fin n → ℝ) ∈ pasmPolytope m n := by
  rw [← toRealVec_zero m n]; exact toRealVec_mem_pasmPolytope (isPartialAlternatingSign_zero m n)

/-- `pasmPolytope m n` is nonempty. -/
theorem pasmPolytope_nonempty (m n : ℕ) : (pasmPolytope m n).Nonempty :=
  ⟨0, zero_mem_pasmPolytope m n⟩

/-- `asmPolytope n` is a convex polytope. -/
theorem isPolytope_asmPolytope (n : ℕ) : Convex.IsPolytope (asmPolytope n) := by
  classical
  refine ⟨Finset.univ.image (fun M : AlternatingSignMatrix n ↦ M.toMatrix.toRealVec), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, asmPolytope_eq_convexHull_range]

/-- `asmPolytope n` is convex. -/
theorem convex_asmPolytope (n : ℕ) : Convex ℝ (asmPolytope n) := convex_convexHull ℝ _

/-- `asmPolytope n` is nonempty (containing the identity matrix). -/
theorem asmPolytope_nonempty (n : ℕ) : (asmPolytope n).Nonempty :=
  ⟨(1 : Matrix (Fin n) (Fin n) ℤ).toRealVec, toRealVec_mem_asmPolytope (isAlternatingSign_one n)⟩

/-- `asmPolytope n` is a subset of `pasmPolytope n n`. -/
theorem asmPolytope_subset_pasmPolytope (n : ℕ) : asmPolytope n ⊆ pasmPolytope n n :=
  convexHull_mono fun _ ⟨A, hA, hX⟩ ↦ ⟨A, hA.isPartialAlternatingSign, hX⟩

private theorem convex_setOf_linear_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (a b : ℝ) : Convex ℝ {x : E | a ≤ f x ∧ f x ≤ b} :=
  (convex_Icc a b).linear_preimage f

/-- Every point `X ∈ pasmPolytope m n` has partial column sums in `[0, 1]`. -/
theorem mem_pasmPolytope_partialColSum_bounds {m n : ℕ} {X : Fin m × Fin n → ℝ}
    (hX : X ∈ pasmPolytope m n) (i : Fin m) (j : Fin n) :
    0 ≤ (∑ i' : Fin m with i' ≤ i, X (i', j)) ∧ (∑ i' : Fin m with i' ≤ i, X (i', j)) ≤ 1 := by
  let f : (Fin m × Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ ∑ i' : Fin m with i' ≤ i, Y (i', j)
      map_add' := fun Y₁ Y₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by simp [Finset.mul_sum] }
  refine convexHull_min ?_ (convex_setOf_linear_bounds f 0 1) hX
  rintro Y ⟨A, hA, rfl⟩
  change 0 ≤ (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) ∧
    (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) ≤ 1
  rw [show (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) =
    ((∑ i' : Fin m with i' ≤ i, A i' j : ℤ) : ℝ) by push_cast; rfl]
  rcases hA.partialColSum_eq_zero_or_one i j with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- Every point `X ∈ pasmPolytope m n` has partial row sums in `[0, 1]`. -/
theorem mem_pasmPolytope_partialRowSum_bounds {m n : ℕ} {X : Fin m × Fin n → ℝ}
    (hX : X ∈ pasmPolytope m n) (i : Fin m) (j : Fin n) :
    0 ≤ (∑ j' : Fin n with j' ≤ j, X (i, j')) ∧ (∑ j' : Fin n with j' ≤ j, X (i, j')) ≤ 1 := by
  let f : (Fin m × Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ ∑ j' : Fin n with j' ≤ j, Y (i, j')
      map_add' := fun Y₁ Y₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by simp [Finset.mul_sum] }
  refine convexHull_min ?_ (convex_setOf_linear_bounds f 0 1) hX
  rintro Y ⟨A, hA, rfl⟩
  change 0 ≤ (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) ∧
    (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) ≤ 1
  rw [show (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) =
    ((∑ j' : Fin n with j' ≤ j, A i j' : ℤ) : ℝ) by push_cast; rfl]
  rcases hA.partialRowSum_eq_zero_or_one i j with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- Every point `X ∈ asmPolytope n` has partial column sums in `[0, 1]`. -/
theorem mem_asmPolytope_partialColSum_bounds {n : ℕ} {X : Fin n × Fin n → ℝ}
    (hX : X ∈ asmPolytope n) (i j : Fin n) :
    0 ≤ (∑ i' : Fin n with i' ≤ i, X (i', j)) ∧ (∑ i' : Fin n with i' ≤ i, X (i', j)) ≤ 1 :=
  mem_pasmPolytope_partialColSum_bounds (asmPolytope_subset_pasmPolytope n hX) i j

/-- Every point `X ∈ asmPolytope n` has partial row sums in `[0, 1]`. -/
theorem mem_asmPolytope_partialRowSum_bounds {n : ℕ} {X : Fin n × Fin n → ℝ}
    (hX : X ∈ asmPolytope n) (i j : Fin n) :
    0 ≤ (∑ j' : Fin n with j' ≤ j, X (i, j')) ∧ (∑ j' : Fin n with j' ≤ j, X (i, j')) ≤ 1 :=
  mem_pasmPolytope_partialRowSum_bounds (asmPolytope_subset_pasmPolytope n hX) i j

/-- Every point `X ∈ asmPolytope n` has every full row sum equal to `1`. -/
theorem mem_asmPolytope_rowSum_eq_one {n : ℕ} {X : Fin n × Fin n → ℝ}
    (hX : X ∈ asmPolytope n) (i : Fin n) : (∑ j : Fin n, X (i, j)) = 1 := by
  let f : (Fin n × Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ ∑ j : Fin n, Y (i, j)
      map_add' := fun Y₁ Y₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by simp [Finset.mul_sum] }
  refine convexHull_min ?_ ((convex_singleton (1 : ℝ)).linear_preimage f) hX
  rintro Y ⟨A, hA, rfl⟩
  change (∑ j : Fin n, (A i j : ℝ)) = 1
  rw [show (∑ j : Fin n, (A i j : ℝ)) = ((∑ j : Fin n, A i j : ℤ) : ℝ) by push_cast; rfl,
    hA.rowSum_eq_one i, Int.cast_one]

/-- Every point `X ∈ asmPolytope n` has every full column sum equal to `1`. -/
theorem mem_asmPolytope_colSum_eq_one {n : ℕ} {X : Fin n × Fin n → ℝ}
    (hX : X ∈ asmPolytope n) (j : Fin n) : (∑ i : Fin n, X (i, j)) = 1 := by
  let f : (Fin n × Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ ∑ i : Fin n, Y (i, j)
      map_add' := fun Y₁ Y₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by simp [Finset.mul_sum] }
  refine convexHull_min ?_ ((convex_singleton (1 : ℝ)).linear_preimage f) hX
  rintro Y ⟨A, hA, rfl⟩
  change (∑ i : Fin n, (A i j : ℝ)) = 1
  rw [show (∑ i : Fin n, (A i j : ℝ)) = ((∑ i : Fin n, A i j : ℤ) : ℝ) by push_cast; rfl,
    hA.colSum_eq_one j, Int.cast_one]
end Matrix

/-! ### 4. Grid Graph $\Gamma_{(m, n)}$ and Sum-Labelings -/

/-- Edges of the `(m, n)`-grid graph $\Gamma_{(m, n)}$ associated to `m × n` partial alternating
sign matrices:
- `horiz i j` connects `(i, j)` to `(i, j + 1)` and carries the partial row sum
  `∑_{j' ≤ j} X_{i, j'}`;
- `vert i j` connects `(i, j)` to `(i + 1, j)` and carries the partial column sum
  `∑_{i' ≤ i} X_{i', j}`. -/
inductive GridEdge (m n : ℕ) where
  /-- Horizontal edge from `(i, j)` to `(i, j + 1)`. -/
  | horiz (i : Fin m) (j : Fin n)
  /-- Vertical edge from `(i, j)` to `(i + 1, j)`. -/
  | vert (i : Fin m) (j : Fin n)
  deriving DecidableEq

namespace GridEdge
variable {m n : ℕ}

/-- Canonical equivalence `GridEdge m n ≃ (Fin m × Fin n) ⊕ (Fin m × Fin n)`. -/
def equivSum (m n : ℕ) : GridEdge m n ≃ (Fin m × Fin n) ⊕ (Fin m × Fin n) where
  toFun | .horiz i j => Sum.inl (i, j) | .vert i j => Sum.inr (i, j)
  invFun | Sum.inl (i, j) => .horiz i j | Sum.inr (i, j) => .vert i j
  left_inv | .horiz _ _ => rfl | .vert _ _ => rfl
  right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl

/-- Finite enumeration of `GridEdge m n`. -/
instance instFintype (m n : ℕ) : Fintype (GridEdge m n) :=
  Fintype.ofEquiv _ (equivSum m n).symm

/-- Source vertex `(i, j)` in `Fin (m + 1) × Fin (n + 1)` of an edge in `GridEdge m n`. -/
def src : GridEdge m n → Fin (m + 1) × Fin (n + 1)
  | .horiz i j => (i.castSucc, j.castSucc)
  | .vert i j => (i.castSucc, j.castSucc)

/-- Target vertex in `Fin (m + 1) × Fin (n + 1)` of an edge in `GridEdge m n`:
`(i, j + 1)` for `horiz i j` and `(i + 1, j)` for `vert i j`. -/
def dst : GridEdge m n → Fin (m + 1) × Fin (n + 1)
  | .horiz i j => (i.castSucc, j.succ)
  | .vert i j => (i.succ, j.castSucc)

@[simp, grind =]
theorem src_horiz (i : Fin m) (j : Fin n) : (horiz i j).src = (i.castSucc, j.castSucc) := rfl

@[simp, grind =]
theorem src_vert (i : Fin m) (j : Fin n) : (vert i j).src = (i.castSucc, j.castSucc) := rfl

@[simp, grind =]
theorem dst_horiz (i : Fin m) (j : Fin n) : (horiz i j).dst = (i.castSucc, j.succ) := rfl

@[simp, grind =]
theorem dst_vert (i : Fin m) (j : Fin n) : (vert i j).dst = (i.succ, j.castSucc) := rfl
end GridEdge

namespace Matrix

/-- Real-valued edge labeling of the grid graph $\Gamma_{(m, n)}$ for `X : Fin m × Fin n → ℝ`:
horizontal edge `(i, j)` is labeled by the partial row sum `∑_{j' ≤ j} X (i, j')`, and vertical
edge `(i, j)` is labeled by the partial column sum `∑_{i' ≤ i} X (i', j)`. -/
def gridPartialSumLabel {m n : ℕ} (X : Fin m × Fin n → ℝ) : GridEdge m n → ℝ
  | .horiz i j => ∑ j' : Fin n with j' ≤ j, X (i, j')
  | .vert i j => ∑ i' : Fin m with i' ≤ i, X (i', j)

/-- Definitional unfolding of `Matrix.gridPartialSumLabel` on horizontal edges. -/
@[simp, grind =]
theorem gridPartialSumLabel_horiz {m n : ℕ} (X : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    gridPartialSumLabel X (.horiz i j) = ∑ j' : Fin n with j' ≤ j, X (i, j') := rfl

/-- Definitional unfolding of `Matrix.gridPartialSumLabel` on vertical edges. -/
@[simp, grind =]
theorem gridPartialSumLabel_vert {m n : ℕ} (X : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) :
    gridPartialSumLabel X (.vert i j) = ∑ i' : Fin m with i' ≤ i, X (i', j) := rfl

/-- Bundled `ℝ`-linear map `(Fin m × Fin n → ℝ) →ₗ[ℝ] (GridEdge m n → ℝ)` induced by
`gridPartialSumLabel`. -/
def gridPartialSumLabelLinear (m n : ℕ) : (Fin m × Fin n → ℝ) →ₗ[ℝ] (GridEdge m n → ℝ) where
  toFun := gridPartialSumLabel
  map_add' X Y := by
    ext e
    cases e with
    | horiz i j => simp [Finset.sum_add_distrib]
    | vert i j => simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext e
    cases e with
    | horiz i j => simp [Finset.mul_sum]
    | vert i j => simp [Finset.mul_sum]

theorem gridPartialSumLabelLinear_def (m n : ℕ) (X : Fin m × Fin n → ℝ) :
    gridPartialSumLabelLinear m n X = gridPartialSumLabel X := rfl

@[simp, grind =]
theorem gridPartialSumLabelLinear_apply (m n : ℕ) (X : Fin m × Fin n → ℝ) (e : GridEdge m n) :
    gridPartialSumLabelLinear m n X e = gridPartialSumLabel X e := rfl

private theorem prefix_sum_diff_eq {k : ℕ} {R : Type*} [AddCommGroup R]
    (v : Fin k → R) (j : Fin k) :
    (∑ j' : Fin k with j' ≤ j, v j') -
      (if h : 0 < j.1 then ∑ j' : Fin k with j' ≤ ⟨j.1 - 1, by omega⟩, v j' else 0) = v j := by
  split_ifs with h
  · let j₀ : Fin k := ⟨j.1 - 1, by omega⟩
    have hsplit : Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j) =
        insert j (Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j₀)) := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, j₀]; omega
    have hnot : j ∉ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j₀]; omega
    rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right]
  · have hj0 : j.1 = 0 := by omega
    have hsing : Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j) = {j} := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    rw [hsing, Finset.sum_singleton, sub_zero]

/-- `Matrix.gridPartialSumLabel` is injective: the partial row sums alone uniquely recover `X`. -/
theorem gridPartialSumLabel_injective {m n : ℕ} :
    Function.Injective (gridPartialSumLabel (m := m) (n := n)) := by
  intro X Y h; ext ⟨i, j⟩
  have h1 := prefix_sum_diff_eq (fun j' ↦ X (i, j')) j
  have h2 := prefix_sum_diff_eq (fun j' ↦ Y (i, j')) j
  have hcur : (∑ j' : Fin n with j' ≤ j, X (i, j')) =
      (∑ j' : Fin n with j' ≤ j, Y (i, j')) := congrFun h (.horiz i j)
  rw [← h1, ← h2, hcur]; split_ifs with hj
  · have hprev : (∑ j' : Fin n with j' ≤ ⟨j.1 - 1, by omega⟩, X (i, j')) =
        ∑ j' : Fin n with j' ≤ ⟨j.1 - 1, by omega⟩, Y (i, j') :=
      congrFun h (.horiz i ⟨j.1 - 1, by omega⟩)
    rw [hprev]
  · rfl

/-- For every `X ∈ pasmPolytope m n` and every grid edge `e`, `gridPartialSumLabel X e ∈ [0, 1]`.
-/
theorem mem_pasmPolytope_gridPartialSumLabel_bounds {m n : ℕ} {X : Fin m × Fin n → ℝ}
    (hX : X ∈ pasmPolytope m n) (e : GridEdge m n) :
    0 ≤ gridPartialSumLabel X e ∧ gridPartialSumLabel X e ≤ 1 := by
  cases e with
  | horiz i j => exact mem_pasmPolytope_partialRowSum_bounds hX i j
  | vert i j => exact mem_pasmPolytope_partialColSum_bounds hX i j

/-- The **basic sum-labeling** of an `m × n` integer matrix `A` assigns to each edge of
$\Gamma_{(m, n)}$ the singleton `Finset ℤ` containing the corresponding partial row or column sum.
-/
def basicSumLabeling {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : GridEdge m n → Finset ℤ
  | .horiz i j => {∑ j' : Fin n with j' ≤ j, A i j'}
  | .vert i j => {∑ i' : Fin m with i' ≤ i, A i' j}

@[simp, grind =]
theorem basicSumLabeling_horiz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    basicSumLabeling A (.horiz i j) = {∑ j' : Fin n with j' ≤ j, A i j'} := rfl

@[simp, grind =]
theorem basicSumLabeling_vert {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    basicSumLabeling A (.vert i j) = {∑ i' : Fin m with i' ≤ i, A i' j} := rfl

/-- `Matrix.basicSumLabeling` is injective on `Matrix (Fin m) (Fin n) ℤ`. -/
theorem basicSumLabeling_injective {m n : ℕ} :
    Function.Injective (basicSumLabeling (m := m) (n := n)) := by
  intro A B h; ext i j
  have h1 := prefix_sum_diff_eq (fun j' ↦ A i j') j
  have h2 := prefix_sum_diff_eq (fun j' ↦ B i j') j
  have hcur : (∑ j' : Fin n with j' ≤ j, A i j') = (∑ j' : Fin n with j' ≤ j, B i j') :=
    Finset.singleton_injective (congrFun h (.horiz i j))
  rw [← h1, ← h2, hcur]; split_ifs with hj
  · have hprev : (∑ j' : Fin n with j' ≤ ⟨j.1 - 1, by omega⟩, A i j') =
        ∑ j' : Fin n with j' ≤ ⟨j.1 - 1, by omega⟩, B i j' :=
      Finset.singleton_injective (congrFun h (.horiz i ⟨j.1 - 1, by omega⟩))
    rw [hprev]
  · rfl

/-- For a partial alternating sign matrix `A`, every edge label in `basicSumLabeling A` is `{0}`
or `{1}`, and in particular a subset of `{0, 1}`. -/
theorem basicSumLabeling_subset_zero_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsPartialAlternatingSign A) (e : GridEdge m n) :
    basicSumLabeling A e ⊆ ({0, 1} : Finset ℤ) := by
  cases e with
  | horiz i j =>
    rcases hA.partialRowSum_eq_zero_or_one i j with hz | ho <;>
      [simp [basicSumLabeling_horiz, hz]; simp [basicSumLabeling_horiz, ho]]
  | vert i j =>
    rcases hA.partialColSum_eq_zero_or_one i j with hz | ho <;>
      [simp [basicSumLabeling_vert, hz]; simp [basicSumLabeling_vert, ho]]

/-- For an integer matrix `A` and edge `e`, the integer entry in `basicSumLabeling A e` casts to
`gridPartialSumLabel A.toRealVec e`. -/
theorem gridPartialSumLabel_toRealVec_eq_zero_or_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsPartialAlternatingSign A) (e : GridEdge m n) :
    gridPartialSumLabel A.toRealVec e = 0 ∨ gridPartialSumLabel A.toRealVec e = 1 := by
  cases e with
  | horiz i j =>
    simp only [gridPartialSumLabel_horiz, toRealVec_apply]
    have hcast : (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) =
        ((∑ j' : Fin n with j' ≤ j, A i j' : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast]; rcases hA.partialRowSum_eq_zero_or_one i j with hz | ho
    · left; rw [hz, Int.cast_zero]
    · right; rw [ho, Int.cast_one]
  | vert i j =>
    simp only [gridPartialSumLabel_vert, toRealVec_apply]
    have hcast : (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) =
        ((∑ i' : Fin m with i' ≤ i, A i' j : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast]; rcases hA.partialColSum_eq_zero_or_one i j with hz | ho
    · left; rw [hz, Int.cast_zero]
    · right; rw [ho, Int.cast_one]

/-- The **sum-labeling** of a finite set `S` of partial alternating sign matrices is the edgewise
union of their basic sum-labelings. -/
def sumLabelingOfFinset {m n : ℕ} (S : Finset (PartialAlternatingSignMatrix m n))
    (e : GridEdge m n) : Finset ℤ := S.biUnion fun M ↦ basicSumLabeling M.toMatrix e

theorem sumLabelingOfFinset_def {m n : ℕ} (S : Finset (PartialAlternatingSignMatrix m n))
    (e : GridEdge m n) :
    sumLabelingOfFinset S e = S.biUnion fun M ↦ basicSumLabeling M.toMatrix e := rfl

@[simp, grind =]
theorem mem_sumLabelingOfFinset_iff {m n : ℕ} {S : Finset (PartialAlternatingSignMatrix m n)}
    {e : GridEdge m n} {z : ℤ} :
    z ∈ sumLabelingOfFinset S e ↔ ∃ M ∈ S, z ∈ basicSumLabeling M.toMatrix e := by
  simp [sumLabelingOfFinset]

/-- Every sum-labeling of a finite set of PASMs takes values in subsets of `{0, 1}`. -/
theorem sumLabelingOfFinset_subset_zero_one {m n : ℕ}
    (S : Finset (PartialAlternatingSignMatrix m n)) (e : GridEdge m n) :
    sumLabelingOfFinset S e ⊆ ({0, 1} : Finset ℤ) := fun _ hz ↦
  let ⟨M, _, hM⟩ := mem_sumLabelingOfFinset_iff.mp hz
  basicSumLabeling_subset_zero_one M.isPartialAlternatingSign e hM

/-! ### 5. Extreme Points of `pasmPolytope` and `asmPolytope` -/

private theorem toRealVec_mem_extremePoints_of_subset_pasm {m n : ℕ}
    {P : Set (Fin m × Fin n → ℝ)} (hP : P ⊆ pasmPolytope m n)
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : IsPartialAlternatingSign A)
    (hAmem : A.toRealVec ∈ P) : A.toRealVec ∈ P.extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hAmem, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hxy : x = y := gridPartialSumLabel_injective <| funext fun e ↦ by
    have hx_bd := mem_pasmPolytope_gridPartialSumLabel_bounds (hP hx) e
    have hy_bd := mem_pasmPolytope_gridPartialSumLabel_bounds (hP hy) e
    have hlin : a * gridPartialSumLabel x e + b * gridPartialSumLabel y e =
        gridPartialSumLabel A.toRealVec e := by
      have hcongr := congrFun (congrArg (gridPartialSumLabelLinear m n) hcomb) e
      change gridPartialSumLabel (a • x + b • y) e = gridPartialSumLabel A.toRealVec e at hcongr
      rw [← gridPartialSumLabelLinear_apply, map_add, Pi.add_apply, map_smul, map_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        gridPartialSumLabelLinear_apply, gridPartialSumLabelLinear_apply] at hcongr
      exact hcongr
    rcases gridPartialSumLabel_toRealVec_eq_zero_or_one hA e with h0 | h1
    · exact (by nlinarith : gridPartialSumLabel x e = 0).trans
        (by nlinarith : gridPartialSumLabel y e = 0).symm
    · exact (by nlinarith : gridPartialSumLabel x e = 1).trans
        (by nlinarith : gridPartialSumLabel y e = 1).symm
  subst hxy; have hEq : x = A.toRealVec := by rw [← add_smul, hab, one_smul] at hcomb; exact hcomb
  exact ⟨hEq, hEq⟩

/-- Every `m × n` partial alternating sign matrix is an extreme point of `pasmPolytope m n`. -/
theorem toRealVec_mem_extremePoints_pasmPolytope {m n : ℕ}
    (M : PartialAlternatingSignMatrix m n) :
    M.toMatrix.toRealVec ∈ (pasmPolytope m n).extremePoints ℝ :=
  toRealVec_mem_extremePoints_of_subset_pasm Subset.rfl M.isPartialAlternatingSign
    (toRealVec_mem_pasmPolytope M.isPartialAlternatingSign)

/-- The extreme points of `pasmPolytope m n` are precisely the real vector realizations of the
`m × n` partial alternating sign matrices. -/
theorem extremePoints_pasmPolytope (m n : ℕ) :
    (pasmPolytope m n).extremePoints ℝ =
      Set.range (fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec) := by
  refine Subset.antisymm (pasmPolytope_eq_convexHull_range m n ▸ extremePoints_convexHull_subset)
    ?_
  rintro _ ⟨M, rfl⟩; exact toRealVec_mem_extremePoints_pasmPolytope M

/-- Every `n × n` alternating sign matrix is an extreme point of `asmPolytope n`. -/
theorem toRealVec_mem_extremePoints_asmPolytope {n : ℕ} (M : AlternatingSignMatrix n) :
    M.toMatrix.toRealVec ∈ (asmPolytope n).extremePoints ℝ :=
  toRealVec_mem_extremePoints_of_subset_pasm (asmPolytope_subset_pasmPolytope n)
    M.isAlternatingSign.isPartialAlternatingSign (toRealVec_mem_asmPolytope M.isAlternatingSign)

/-- The extreme points of `asmPolytope n` are precisely the real vector realizations of the `n × n`
alternating sign matrices. -/
theorem extremePoints_asmPolytope (n : ℕ) :
    (asmPolytope n).extremePoints ℝ =
      Set.range (fun M : AlternatingSignMatrix n ↦ M.toMatrix.toRealVec) := by
  refine Subset.antisymm (asmPolytope_eq_convexHull_range n ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨M, rfl⟩; exact toRealVec_mem_extremePoints_asmPolytope M

/-! ### 6. Sum-Labeling Face Theorem for `pasmPolytope` -/

private theorem gridPartialSumLabel_toRealVec_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (e : GridEdge m n) :
    gridPartialSumLabel A.toRealVec e = 0 ↔ basicSumLabeling A e = {0} := by
  cases e with
  | horiz i j =>
    simp only [gridPartialSumLabel_horiz, toRealVec_apply, basicSumLabeling_horiz,
      Finset.singleton_inj]
    rw [show (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) =
      ((∑ j' : Fin n with j' ≤ j, A i j' : ℤ) : ℝ) by push_cast; rfl, Int.cast_eq_zero]
  | vert i j =>
    simp only [gridPartialSumLabel_vert, toRealVec_apply, basicSumLabeling_vert,
      Finset.singleton_inj]
    rw [show (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) =
      ((∑ i' : Fin m with i' ≤ i, A i' j : ℤ) : ℝ) by push_cast; rfl, Int.cast_eq_zero]

private theorem gridPartialSumLabel_toRealVec_eq_one_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (e : GridEdge m n) :
    gridPartialSumLabel A.toRealVec e = 1 ↔ basicSumLabeling A e = {1} := by
  cases e with
  | horiz i j =>
    simp only [gridPartialSumLabel_horiz, toRealVec_apply, basicSumLabeling_horiz,
      Finset.singleton_inj]
    rw [show (∑ j' : Fin n with j' ≤ j, (A i j' : ℝ)) =
      ((∑ j' : Fin n with j' ≤ j, A i j' : ℤ) : ℝ) by push_cast; rfl, Int.cast_eq_one]
  | vert i j =>
    simp only [gridPartialSumLabel_vert, toRealVec_apply, basicSumLabeling_vert,
      Finset.singleton_inj]
    rw [show (∑ i' : Fin m with i' ≤ i, (A i' j : ℝ)) =
      ((∑ i' : Fin m with i' ≤ i, A i' j : ℤ) : ℝ) by push_cast; rfl, Int.cast_eq_one]

private theorem subset_zero_one_cases {s : Finset ℤ} (hs : s ⊆ ({0, 1} : Finset ℤ)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  by_cases h0 : (0 : ℤ) ∈ s <;> by_cases h1 : (1 : ℤ) ∈ s
  · refine Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hs fun z hz ↦ ?_)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · refine Or.inr (Or.inl (Finset.ext fun z ↦ ?_)); simp only [Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ h0⟩
    have hz01 := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz01
    exact hz01.resolve_right fun h ↦ h1 (h ▸ hz)
  · refine Or.inr (Or.inr (Or.inl (Finset.ext fun z ↦ ?_))); simp only [Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ h1⟩
    have hz01 := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz01
    exact hz01.resolve_left fun h ↦ h0 (h ▸ hz)
  · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_)
    have hz01 := hs hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz01
    rcases hz01 with rfl | rfl <;> contradiction

private noncomputable def sumLabelingFunctional {m n : ℕ} (L : GridEdge m n → Finset ℤ) :
    StrongDual ℝ (Fin m × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦
        (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) -
        (∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e)
      map_add' := fun X Y ↦ by
        simp only [← gridPartialSumLabelLinear_apply, map_add, Pi.add_apply,
          Finset.sum_add_distrib]; ring
      map_smul' := fun c X ↦ by
        simp only [← gridPartialSumLabelLinear_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, RingHom.id_apply]; ring }

private theorem sumLabelingFunctional_le {m n : ℕ} (L : GridEdge m n → Finset ℤ)
    {X : Fin m × Fin n → ℝ} (hX : X ∈ pasmPolytope m n) :
    sumLabelingFunctional L X ≤
      ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ) := by
  change (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) -
    (∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e) ≤ _
  have h1 : (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) ≤
      ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ) := by
    calc (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e)
        ≤ ∑ _e : GridEdge m n with L _e = {1}, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ (mem_pasmPolytope_gridPartialSumLabel_bounds hX e).2
      _ = ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ) := by simp
  have h0 : 0 ≤ ∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e :=
    Finset.sum_nonneg fun e _ ↦ (mem_pasmPolytope_gridPartialSumLabel_bounds hX e).1
  linarith

private theorem sumLabelingFunctional_eq_iff {m n : ℕ} (L : GridEdge m n → Finset ℤ)
    {X : Fin m × Fin n → ℝ} (hX : X ∈ pasmPolytope m n) :
    sumLabelingFunctional L X =
        ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ) ↔
      (∀ e, L e = {0} → gridPartialSumLabel X e = 0) ∧
      (∀ e, L e = {1} → gridPartialSumLabel X e = 1) := by
  change (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) -
    (∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e) = _ ↔ _
  have h1_le : (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) ≤
      ∑ _e : GridEdge m n with L _e = {1}, (1 : ℝ) :=
    Finset.sum_le_sum fun e _ ↦ (mem_pasmPolytope_gridPartialSumLabel_bounds hX e).2
  have h0_nn : 0 ≤ ∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e :=
    Finset.sum_nonneg fun e _ ↦ (mem_pasmPolytope_gridPartialSumLabel_bounds hX e).1
  have hcard : ∑ _e : GridEdge m n with L _e = {1}, (1 : ℝ) =
      ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ) := by simp
  constructor
  · intro heq
    have h1_eq : (∑ e : GridEdge m n with L e = {1}, gridPartialSumLabel X e) =
        ∑ _e : GridEdge m n with L _e = {1}, (1 : ℝ) := by linarith
    have h0_eq : (∑ e : GridEdge m n with L e = {0}, gridPartialSumLabel X e) = 0 := by linarith
    refine ⟨fun e he ↦ (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        (mem_pasmPolytope_gridPartialSumLabel_bounds hX e').1).mp h0_eq e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩),
      fun e he ↦ (Finset.sum_eq_sum_iff_of_le fun e' _ ↦
        (mem_pasmPolytope_gridPartialSumLabel_bounds hX e').2).mp h1_eq e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)⟩
  · rintro ⟨h0, h1⟩
    rw [Finset.sum_congr rfl fun e he ↦ h1 e (Finset.mem_filter.mp he).2,
      Finset.sum_eq_zero fun e he ↦ h0 e (Finset.mem_filter.mp he).2, sub_zero, hcard]

/-- Given a labeling `L : GridEdge m n → Finset ℤ` with `∀ e, L e ⊆ {0, 1}` and no empty edge
label (`∀ e, (L e).Nonempty`), the convex hull of all partial alternating sign matrices whose basic
sum-labeling is contained in `L` equals the slice of `pasmPolytope m n` where every edge labeled
`{0}` has partial sum `0` and every edge labeled `{1}` has partial sum `1`. -/
theorem convexHull_of_sumLabeling_eq {m n : ℕ} (L : GridEdge m n → Finset ℤ)
    (hL : ∀ e, L e ⊆ ({0, 1} : Finset ℤ)) (hLne : ∀ e, (L e).Nonempty) :
    convexHull ℝ ((fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec) ''
      {M : PartialAlternatingSignMatrix m n | ∀ e, basicSumLabeling M.toMatrix e ⊆ L e}) =
    {X ∈ pasmPolytope m n |
      (∀ e, L e = {0} → gridPartialSumLabel X e = 0) ∧
      (∀ e, L e = {1} → gridPartialSumLabel X e = 1)} := by
  classical
  set S : Set (PartialAlternatingSignMatrix m n) :=
    {M | ∀ e, basicSumLabeling M.toMatrix e ⊆ L e}
  set F : Set (Fin m × Fin n → ℝ) :=
    {X ∈ pasmPolytope m n |
      (∀ e, L e = {0} → gridPartialSumLabel X e = 0) ∧
      (∀ e, L e = {1} → gridPartialSumLabel X e = 1)}
  have hmem_iff (M : PartialAlternatingSignMatrix m n) : M ∈ S ↔ M.toMatrix.toRealVec ∈ F := by
    refine ⟨fun hM ↦ ⟨toRealVec_mem_pasmPolytope M.isPartialAlternatingSign, ?_, ?_⟩, ?_⟩
    · intro e he
      have hne : (basicSumLabeling M.toMatrix e).Nonempty := by cases e <;> simp [basicSumLabeling]
      exact (gridPartialSumLabel_toRealVec_eq_zero_iff M.toMatrix e).mpr
        ((Finset.subset_singleton_iff.mp (he ▸ hM e)).resolve_left hne.ne_empty)
    · intro e he
      have hne : (basicSumLabeling M.toMatrix e).Nonempty := by cases e <;> simp [basicSumLabeling]
      exact (gridPartialSumLabel_toRealVec_eq_one_iff M.toMatrix e).mpr
        ((Finset.subset_singleton_iff.mp (he ▸ hM e)).resolve_left hne.ne_empty)
    · rintro ⟨-, h0, h1⟩ e
      rcases subset_zero_one_cases (hL e) with hempty | hL0 | hL1 | hL01
      · exact False.elim ((hLne e).ne_empty hempty)
      · rw [hL0, (gridPartialSumLabel_toRealVec_eq_zero_iff M.toMatrix e).mp (h0 e hL0)]
      · rw [hL1, (gridPartialSumLabel_toRealVec_eq_one_iff M.toMatrix e).mp (h1 e hL1)]
      · rw [hL01]; exact basicSumLabeling_subset_zero_one M.isPartialAlternatingSign e
  have hF_conv : Convex ℝ F := by
    rintro X ⟨hXP, hX0, hX1⟩ Y ⟨hYP, hY0, hY1⟩ a b ha hb hab
    have hlin (e : GridEdge m n) : gridPartialSumLabel (a • X + b • Y) e =
        a * gridPartialSumLabel X e + b * gridPartialSumLabel Y e := by
      rw [← gridPartialSumLabelLinear_apply, map_add, Pi.add_apply, map_smul, map_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        gridPartialSumLabelLinear_apply, gridPartialSumLabelLinear_apply]
    refine ⟨convex_pasmPolytope m n hXP hYP ha hb hab, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [hlin e, hX0 e he, hY0 e he, mul_zero, mul_zero, add_zero]
    · rw [hlin e, hX1 e he, hY1 e he, mul_one, mul_one, hab]
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ hF_conv; rintro _ ⟨M, hM, rfl⟩; exact (hmem_iff M).mp hM
  · intro X hXF
    have hXP : X ∈ pasmPolytope m n := hXF.1
    rw [pasmPolytope_eq_convexHull_range] at hXP
    let T : Finset (Fin m × Fin n → ℝ) :=
      Finset.univ.image fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec
    have hXT : X ∈ convexHull ℝ (T : Set (Fin m × Fin n → ℝ)) := by
      simpa [T, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hXP
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hXT
    set c : ℝ := ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ)
    have hφ_comb : ∑ Y ∈ T, w Y * sumLabelingFunctional L Y = ∑ Y ∈ T, w Y * c := by
      calc ∑ Y ∈ T, w Y * sumLabelingFunctional L Y
          = sumLabelingFunctional L (∑ Y ∈ T, w Y • Y) := by simp [map_sum, map_smul, smul_eq_mul]
        _ = sumLabelingFunctional L X := by rw [hw_eq]
        _ = c := (sumLabelingFunctional_eq_iff L hXF.1).mpr hXF.2
        _ = (∑ Y ∈ T, w Y) * c := by rw [hw_sum, one_mul]
        _ = ∑ Y ∈ T, w Y * c := by rw [Finset.sum_mul]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun Y hYT ↦ by
      obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp hYT
      exact mul_le_mul_of_nonneg_left
        (sumLabelingFunctional_le L (toRealVec_mem_pasmPolytope M.isPartialAlternatingSign))
        (hw_nn _ hYT)).mp hφ_comb
    let T₀ : Finset (Fin m × Fin n → ℝ) := T.filter fun Y ↦ w Y ≠ 0
    have hw_sum₀ : ∑ Y ∈ T₀, w Y = 1 := by
      rw [← hw_sum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun Y hYT hY ↦ by
        simp only [T₀, Finset.mem_filter, not_and, not_not] at hY; exact hY hYT
    have hw_eq₀ : ∑ Y ∈ T₀, w Y • Y = X := by
      rw [← hw_eq]; exact Finset.sum_subset (Finset.filter_subset _ _) fun Y hYT hY ↦ by
        simp only [T₀, Finset.mem_filter, not_and, not_not] at hY; rw [hY hYT, zero_smul]
    rw [← hw_eq₀]
    refine (convex_convexHull ℝ _).sum_mem
      (fun Y hY ↦ hw_nn Y (Finset.mem_filter.mp hY).1) hw_sum₀ fun Y hY ↦ ?_
    obtain ⟨hYT, hwYne⟩ := Finset.mem_filter.mp hY
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp hYT
    have hMF : M.toMatrix.toRealVec ∈ F :=
      ⟨toRealVec_mem_pasmPolytope M.isPartialAlternatingSign,
        (sumLabelingFunctional_eq_iff L
          (toRealVec_mem_pasmPolytope M.isPartialAlternatingSign)).mp
          (mul_left_cancel₀ hwYne (hterm_eq _ hYT))⟩
    exact subset_convexHull ℝ _ ⟨M, (hmem_iff M).mpr hMF, rfl⟩

/-- **Sum-labeling face theorem.** For any labeling `L : GridEdge m n → Finset ℤ` such that
`∀ e, L e ⊆ {0, 1}`, let `S` be the set of partial alternating sign matrices `M` satisfying
`∀ e, basicSumLabeling M.toMatrix e ⊆ L e`. Then
`convexHull ℝ ((fun M ↦ M.toMatrix.toRealVec) '' S)` is a face of `pasmPolytope m n`. -/
theorem isFace_pasmPolytope_of_sumLabeling {m n : ℕ} (L : GridEdge m n → Finset ℤ)
    (hL : ∀ e, L e ⊆ ({0, 1} : Finset ℤ)) :
    Convex.IsFace (pasmPolytope m n)
      (convexHull ℝ ((fun M : PartialAlternatingSignMatrix m n ↦ M.toMatrix.toRealVec) ''
        {M : PartialAlternatingSignMatrix m n | ∀ e, basicSumLabeling M.toMatrix e ⊆ L e})) := by
  by_cases hLne : ∀ e, (L e).Nonempty
  · rw [convexHull_of_sumLabeling_eq L hL hLne, Convex.isFace_iff]
    rintro ⟨X₀, hX₀P, hX₀eq⟩; refine ⟨sumLabelingFunctional L, ?_⟩
    set c : ℝ := ((Finset.univ.filter fun e : GridEdge m n ↦ L e = {1}).card : ℝ)
    have hφX₀ : sumLabelingFunctional L X₀ = c := (sumLabelingFunctional_eq_iff L hX₀P).mpr hX₀eq
    ext X; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun hXP ↦ ?_
    rw [← sumLabelingFunctional_eq_iff L hXP]
    refine ⟨fun heq Y hYP ↦ heq.symm ▸ sumLabelingFunctional_le L hYP, fun hmax ↦ ?_⟩
    exact le_antisymm (sumLabelingFunctional_le L hXP)
      (by have hm := hmax X₀ hX₀P; rwa [hφX₀] at hm)
  · push Not at hLne; obtain ⟨e₀, he₀⟩ := hLne
    have hempty : {M : PartialAlternatingSignMatrix m n |
        ∀ e, basicSumLabeling M.toMatrix e ⊆ L e} = ∅ := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hM
      have hne : (basicSumLabeling M.toMatrix e₀).Nonempty := by
        cases e₀ <;> simp [basicSumLabeling]
      have hsub := hM e₀; rw [he₀] at hsub; exact hne.ne_empty (Finset.subset_empty.mp hsub)
    rw [hempty, Set.image_empty, convexHull_empty]; exact Convex.isFace_empty (pasmPolytope m n)

end Matrix

/-! ### 7. Concrete Nontrivial Witnesses -/

namespace PartialAlternatingSignMatrix

/-- A concrete `3 × 3` partial alternating sign matrix containing a `-1` entry that is **not**
an alternating sign matrix: rows `(0, 1, 0)`, `(1, -1, 0)`, `(0, 0, 0)` (its third row and third
column sum to `0`). -/
def nonAsmNegOneMatrix3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 1 ∧ j = 1 then -1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- `nonAsmNegOneMatrix3` satisfies `Matrix.IsPartialAlternatingSign`. -/
theorem isPartialAlternatingSign_nonAsmNegOneMatrix3 :
    nonAsmNegOneMatrix3.IsPartialAlternatingSign := by decide

/-- `nonAsmNegOneMatrix3` is not an alternating sign matrix. -/
theorem not_isAlternatingSign_nonAsmNegOneMatrix3 :
    ¬ nonAsmNegOneMatrix3.IsAlternatingSign := by decide

/-- Bundled `3 × 3` partial alternating sign matrix with a `-1` entry that is not an ASM. -/
def nonAsmNegOne3 : PartialAlternatingSignMatrix 3 3 :=
  ⟨nonAsmNegOneMatrix3, isPartialAlternatingSign_nonAsmNegOneMatrix3⟩

theorem nonAsmNegOne3_def :
    nonAsmNegOne3 = ⟨nonAsmNegOneMatrix3, isPartialAlternatingSign_nonAsmNegOneMatrix3⟩ := rfl

@[simp] theorem nonAsmNegOne3_center : nonAsmNegOne3 1 1 = -1 := rfl
end PartialAlternatingSignMatrix

namespace Matrix
/-- Positive witness on `Fin 3`: there exists a `3 × 3` partial alternating sign matrix containing
a `-1` entry that is not an alternating sign matrix. -/
theorem exists_isPartialAlternatingSign_with_neg_one_not_asm_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsPartialAlternatingSign ∧ ¬ A.IsAlternatingSign ∧ ∃ i j : Fin 3, A i j = -1 :=
  ⟨PartialAlternatingSignMatrix.nonAsmNegOneMatrix3,
    PartialAlternatingSignMatrix.isPartialAlternatingSign_nonAsmNegOneMatrix3,
    PartialAlternatingSignMatrix.not_isAlternatingSign_nonAsmNegOneMatrix3, 1, 1, rfl⟩

/-- Negative witness on `Fin 2`: the `{-1, 0, 1}`-valued matrix `((1, -1), (0, -1))` fails
`Matrix.IsPartialAlternatingSign` because its second partial column sum in column `1` is `-2`. -/
theorem exists_not_isPartialAlternatingSign_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j : Fin 2, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      ¬ A.IsPartialAlternatingSign :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if j = 1 then -1 else if i = 0 then 1 else 0,
    by intro i j; fin_cases i <;> fin_cases j <;> decide, by decide⟩
end Matrix
