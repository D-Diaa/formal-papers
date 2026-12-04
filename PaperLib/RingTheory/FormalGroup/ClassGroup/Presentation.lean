/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.RingTheory.ClassGroup.Presentation
public import TauCeti.RingTheory.ClassGroup.RelNorm

import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Relation Matrices, Determinant Bounds, and Relation-Lattice Functoriality

This module extends `TauCeti.RingTheory.ClassGroup.Presentation` with functoriality of
presentations and relation lattices under ideal extension and relative norm, integer relation
matrices and their column lattices, determinant divisibility and exactness theorems for
square relation matrices, unimodular principality criteria, and explicit nontrivial witnesses
over $\mathbb{Z}$ and $\mathbb{Z}[\sqrt{-5}]$, proved unconditionally under standard Lean axioms:

1. **Functoriality of Presentations and Relation Lattices**:
   Along any torsion-free extension of Dedekind domains $R \to S$, `ClassGroup.extendedHom R S`
   intertwines `ClassGroup.presentation I` with `ClassGroup.presentation (extendedIdeal R S ∘ I)`
   and maps `ClassGroup.relationLattice I` into `ClassGroup.relationLattice (extendedIdeal R S ∘ I)`
   (`PaperLib.ClassGroup.toMul_presentation_extendedIdeal`,
   `PaperLib.ClassGroup.presentation_extendedIdeal_apply`,
   `PaperLib.ClassGroup.relationLattice_le_extendedIdeal`,
   `PaperLib.ClassGroup.mem_relationLattice_extendedIdeal_of_mem`). Likewise, along any
   module-finite torsion-free extension $S / R$ of Dedekind domains, `ClassGroup.relNorm R`
   intertwines `ClassGroup.presentation J` with `ClassGroup.presentation (Ideal.relNorm0 R ∘ J)`
   and carries `ClassGroup.relationLattice J` into
   `ClassGroup.relationLattice (Ideal.relNorm0 R ∘ J)`
   (`PaperLib.ClassGroup.toMul_presentation_relNorm0`,
   `PaperLib.ClassGroup.presentation_relNorm0_apply`,
   `PaperLib.ClassGroup.relationLattice_le_relNorm0`,
   `PaperLib.ClassGroup.mem_relationLattice_relNorm0_of_mem`).
2. **Column Lattices and Relation Matrices**:
   For an integer matrix $A \in M_{\iota \times \kappa}(\mathbb{Z})$ over a finite column index
   type $\kappa$, `PaperLib.ClassGroup.relationMatrixSpan A` is the $\mathbb{Z}$-submodule image
   of `Matrix.mulVecLin A`, equal to the $\mathbb{Z}$-span of the columns of $A$
   (`PaperLib.ClassGroup.relationMatrixSpan_eq_span_range_col`,
   `PaperLib.ClassGroup.col_mem_relationMatrixSpan`,
   `PaperLib.ClassGroup.relationMatrixSpan_le_iff`). The predicate
   `PaperLib.ClassGroup.IsRelationMatrix I A` expresses that every column of $A$ is a
   multiplicative relation $\prod_i [I_i]^{A_{i, j}} = 1$ in $\mathrm{Cl}(R)$
   (`PaperLib.ClassGroup.isRelationMatrix_iff`), closed under matrix linear combinations, right
   multiplication (`PaperLib.ClassGroup.IsRelationMatrix.mul_right`), ideal extension
   (`PaperLib.ClassGroup.IsRelationMatrix.extendedIdeal`), and relative norm
   (`PaperLib.ClassGroup.IsRelationMatrix.relNorm0`).
3. **Determinant Divisibility, Finiteness, and Exactness**:
   For any square integer matrix $A \in M_{\iota \times \iota}(\mathbb{Z})$, its column lattice
   has additive subgroup index $\lvert \det A \rvert$
   (`PaperLib.ClassGroup.index_relationMatrixSpan`); when $A$ is a relation matrix for a
   generating family $I$, the relative index identity
   $[\Lambda(I) : L_{\mathrm{col}}(A)] \cdot \lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}} =
   \lvert \det A \rvert$ (`PaperLib.ClassGroup.relIndex_mul_natCard_of_isRelationMatrix`) and
   divisibility $\lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}} \mid \lvert \det A \rvert$
   (`PaperLib.ClassGroup.natCard_dvd_natAbs_det_of_isRelationMatrix`) hold unconditionally. When
   in addition $\det A \ne 0$, left multiplication `Matrix.mulVecLin A` is injective
   (`PaperLib.ClassGroup.mulVecLin_injective_of_det_ne_zero`), the column-lattice index is
   at least $1$ (`PaperLib.ClassGroup.one_le_index_relationMatrixSpan_of_det_ne_zero`),
   $\mathrm{Cl}(R)$ is finite (`PaperLib.ClassGroup.finite_of_isRelationMatrix_of_det_ne_zero`),
   $1 \le \lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}} \le \lvert \det A \rvert$
   (`PaperLib.ClassGroup.one_le_natCard_of_isRelationMatrix`,
   `PaperLib.ClassGroup.natCard_le_natAbs_det_of_isRelationMatrix`), and equality
   $\lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}} = \lvert \det A \rvert$ holds if and only if
   $L_{\mathrm{col}}(A) = \Lambda(I)$
   (`PaperLib.ClassGroup.natCard_eq_natAbs_det_iff_relationMatrixSpan_eq`).
4. **Unimodular Relation Matrices and Explicit Witnesses**:
   A square integer matrix $A$ spans $\mathbb{Z}^\iota$ if and only if $\det A \in
   \mathbb{Z}^\times$ (`PaperLib.ClassGroup.relationMatrixSpan_eq_top_iff`), so any unimodular
   relation matrix forces $\Lambda(I) = \top$, principality of every $I_i$, and—under
   generation—triviality of $\mathrm{Cl}(R)$ and `IsPrincipalIdealRing R`
   (`PaperLib.ClassGroup.isPrincipal_of_isRelationMatrix_of_isUnit_det`,
   `PaperLib.ClassGroup.isPrincipalIdealRing_of_isRelationMatrix_of_isUnit_det`). Explicit
   singleton families over $\mathbb{Z}$ (`PaperLib.ClassGroup.intTwoIdealFamily`) and
   $\mathbb{Z}[\sqrt{-5}]$ (`PaperLib.ClassGroup.sqrtNegFivePrimeTwoFamily`) provide active
   `[Nontrivial]` positive and negative witnesses for both unimodular and non-unimodular exact
   relation matrices.

## Main definitions

* `PaperLib.ClassGroup.relationMatrixSpan`: the column lattice $L_{\mathrm{col}}(A)$ of an
  integer matrix $A \in M_{\iota \times \kappa}(\mathbb{Z})$ as a $\mathbb{Z}$-submodule of
  $\mathbb{Z}^\iota$.
* `PaperLib.ClassGroup.IsRelationMatrix`: predicate stating that the column lattice of $A$ is
  contained in `ClassGroup.relationLattice I`.
* `PaperLib.ClassGroup.intTwoIdealFamily`: the singleton nonzero-ideal family $I_0 = 2\mathbb{Z}$
  over $\mathbb{Z}$.
* `PaperLib.ClassGroup.sqrtNegFivePrimeTwoFamily`: the singleton nonzero-ideal family
  $I_0 = (2, \sqrt{-5} - 1)$ over $\mathbb{Z}[\sqrt{-5}]$.

## Main results

* `PaperLib.ClassGroup.toMul_presentation_extendedIdeal`,
  `PaperLib.ClassGroup.relationLattice_le_extendedIdeal`,
  `PaperLib.ClassGroup.toMul_presentation_relNorm0`,
  `PaperLib.ClassGroup.relationLattice_le_relNorm0`: functoriality of presentations and relation
  lattices under ideal extension and relative norm.
* `PaperLib.ClassGroup.isRelationMatrix_iff`, `PaperLib.ClassGroup.IsRelationMatrix.mul_right`,
  `PaperLib.ClassGroup.IsRelationMatrix.extendedIdeal`,
  `PaperLib.ClassGroup.IsRelationMatrix.relNorm0`: characterization and functoriality of integer
  relation matrices.
* `PaperLib.ClassGroup.mulVecLin_injective_of_det_ne_zero`,
  `PaperLib.ClassGroup.index_relationMatrixSpan`,
  `PaperLib.ClassGroup.relIndex_mul_natCard_of_isRelationMatrix`,
  `PaperLib.ClassGroup.finite_of_isRelationMatrix_of_det_ne_zero`,
  `PaperLib.ClassGroup.natCard_dvd_natAbs_det_of_isRelationMatrix`,
  `PaperLib.ClassGroup.natCard_eq_natAbs_det_iff_relationMatrixSpan_eq`: determinant index
  formula, finiteness, divisibility, and exactness criterion.
* `PaperLib.ClassGroup.relationMatrixSpan_eq_top_iff`,
  `PaperLib.ClassGroup.isPrincipal_of_isRelationMatrix_of_isUnit_det`,
  `PaperLib.ClassGroup.subsingleton_of_isRelationMatrix_of_isUnit_det`,
  `PaperLib.ClassGroup.isPrincipalIdealRing_of_isRelationMatrix_of_isUnit_det`: unimodular
  relation-matrix criteria.
* `PaperLib.ClassGroup.isRelationMatrix_sqrtNegFivePrimeTwoFamily_two`,
  `PaperLib.ClassGroup.not_isRelationMatrix_sqrtNegFivePrimeTwoFamily_one`,
  `PaperLib.ClassGroup.relationMatrixSpan_eq_relationLattice_sqrtNegFivePrimeTwoFamily`:
  explicit nontrivial witnesses over $\mathbb{Z}$ and $\mathbb{Z}[\sqrt{-5}]$.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [G. J. Janusz, *Algebraic Number Fields*][janusz-1995] (1995), Graduate Studies in Mathematics
  7, American Mathematical Society, doi:10.1090/gsm/007.
* [N. Bourbaki, *Commutative Algebra, Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, ISBN 3-540-19371-5.

## Tags

ideal class group, relation lattice, relation matrix, determinant bound, Dedekind domain
-/

public section

open scoped QuadraticAlgebra nonZeroDivisors

namespace PaperLib

namespace ClassGroup

open _root_.ClassGroup

/-! ### Functoriality of presentations and relation lattices -/

section Functoriality

section ExtendedIdeal

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.IsTorsionFree R S] {ι : Type*} [Fintype ι]

/-- Extending a finite family `I : ι → (Ideal R)⁰` of nonzero ideals along a torsion-free extension
of Dedekind domains `R → S` commutes with `ClassGroup.presentation` via
`ClassGroup.extendedHom R S`. -/
theorem toMul_presentation_extendedIdeal (I : ι → (Ideal R)⁰) (e : ι → ℤ) :
    (presentation (ClassGroup.extendedIdeal R S ∘ I) e).toMul =
      ClassGroup.extendedHom R S (presentation I e).toMul := by
  rw [toMul_presentation_apply, toMul_presentation_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, map_zpow, ClassGroup.extendedHom_mk0]

/-- Additive evaluation form of `PaperLib.ClassGroup.toMul_presentation_extendedIdeal`. -/
theorem presentation_extendedIdeal_apply (I : ι → (Ideal R)⁰) (e : ι → ℤ) :
    presentation (ClassGroup.extendedIdeal R S ∘ I) e =
      Additive.ofMul (ClassGroup.extendedHom R S (presentation I e).toMul) := by
  rw [← toMul_presentation_extendedIdeal, ofMul_toMul]

/-- Every relation among the ideal classes of `I` in `ClassGroup R` remains a relation among the
extended ideals `ClassGroup.extendedIdeal R S ∘ I` in `ClassGroup S`. -/
theorem relationLattice_le_extendedIdeal (I : ι → (Ideal R)⁰) :
    relationLattice I ≤ relationLattice (ClassGroup.extendedIdeal R S ∘ I) := by
  intro e he
  rw [mem_relationLattice_iff, ← toMul_presentation_apply, toMul_presentation_extendedIdeal,
    toMul_presentation_apply, mem_relationLattice_iff.mp he, map_one]

/-- Pointwise membership form of `PaperLib.ClassGroup.relationLattice_le_extendedIdeal`. -/
theorem mem_relationLattice_extendedIdeal_of_mem {I : ι → (Ideal R)⁰} {e : ι → ℤ}
    (he : e ∈ relationLattice I) :
    e ∈ relationLattice (ClassGroup.extendedIdeal R S ∘ I) :=
  relationLattice_le_extendedIdeal I he

end ExtendedIdeal

section RelNorm

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] {ι : Type*} [Fintype ι]

/-- Taking relative norms of a finite family `J : ι → (Ideal S)⁰` of nonzero ideals along a
module-finite torsion-free extension `S / R` of Dedekind domains commutes with
`ClassGroup.presentation` via `ClassGroup.relNorm R`. -/
theorem toMul_presentation_relNorm0 (J : ι → (Ideal S)⁰) (e : ι → ℤ) :
    (presentation (Ideal.relNorm0 R ∘ J) e).toMul =
      ClassGroup.relNorm R (presentation J e).toMul := by
  rw [toMul_presentation_apply, toMul_presentation_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, map_zpow, ClassGroup.relNorm_mk0]

/-- Additive evaluation form of `PaperLib.ClassGroup.toMul_presentation_relNorm0`. -/
theorem presentation_relNorm0_apply (J : ι → (Ideal S)⁰) (e : ι → ℤ) :
    presentation (Ideal.relNorm0 R ∘ J) e =
      Additive.ofMul (ClassGroup.relNorm R (presentation J e).toMul) := by
  rw [← toMul_presentation_relNorm0, ofMul_toMul]

/-- Every relation among the ideal classes of `J` in `ClassGroup S` induces a relation among the
normed ideals `Ideal.relNorm0 R ∘ J` in `ClassGroup R`. -/
theorem relationLattice_le_relNorm0 (J : ι → (Ideal S)⁰) :
    relationLattice J ≤ relationLattice (Ideal.relNorm0 R ∘ J) := by
  intro e he
  rw [mem_relationLattice_iff, ← toMul_presentation_apply, toMul_presentation_relNorm0,
    toMul_presentation_apply, mem_relationLattice_iff.mp he, map_one]

/-- Pointwise membership form of `PaperLib.ClassGroup.relationLattice_le_relNorm0`. -/
theorem mem_relationLattice_relNorm0_of_mem {J : ι → (Ideal S)⁰} {e : ι → ℤ}
    (he : e ∈ relationLattice J) :
    e ∈ relationLattice (Ideal.relNorm0 R ∘ J) :=
  relationLattice_le_relNorm0 J he

end RelNorm

end Functoriality

/-! ### Column lattices and the relation-matrix predicate -/

section RelationMatrix

section ColumnSpan

variable {ι κ : Type*} [Fintype κ]

/-- The column lattice `L_col(A) ⊆ (ι → ℤ)` of an integer matrix `A : Matrix ι κ ℤ`, defined as the
`ℤ`-submodule image of `Matrix.mulVecLin A`. -/
def relationMatrixSpan (A : Matrix ι κ ℤ) : Submodule ℤ (ι → ℤ) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- `PaperLib.ClassGroup.relationMatrixSpan A` is the range of `Matrix.mulVecLin A`. -/
theorem relationMatrixSpan_def (A : Matrix ι κ ℤ) :
    relationMatrixSpan A = LinearMap.range (Matrix.mulVecLin A) := by
  rw [relationMatrixSpan]

/-- An exponent vector `e : ι → ℤ` belongs to `relationMatrixSpan A` if and only if `A.mulVec v = e`
for some `v : κ → ℤ`. -/
theorem mem_relationMatrixSpan_iff {A : Matrix ι κ ℤ} {e : ι → ℤ} :
    e ∈ relationMatrixSpan A ↔ ∃ v : κ → ℤ, A.mulVec v = e := by
  rw [relationMatrixSpan_def, LinearMap.mem_range]
  rfl

/-- `PaperLib.ClassGroup.relationMatrixSpan A` equals the `ℤ`-submodule spanned by the columns of
`A`. -/
theorem relationMatrixSpan_eq_span_range_col (A : Matrix ι κ ℤ) :
    relationMatrixSpan A = Submodule.span ℤ (Set.range A.col) := by
  rw [relationMatrixSpan_def, Matrix.range_mulVecLin]

/-- Every matrix-vector product `A.mulVec v` belongs to
`PaperLib.ClassGroup.relationMatrixSpan A`. -/
@[simp]
theorem mulVec_mem_relationMatrixSpan (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    A.mulVec v ∈ relationMatrixSpan A :=
  mem_relationMatrixSpan_iff.mpr ⟨v, rfl⟩

/-- Every column `A.col j` belongs to `PaperLib.ClassGroup.relationMatrixSpan A`. -/
@[simp]
theorem col_mem_relationMatrixSpan (A : Matrix ι κ ℤ) (j : κ) :
    A.col j ∈ relationMatrixSpan A := by
  classical
  exact mem_relationMatrixSpan_iff.mpr ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩

/-- `PaperLib.ClassGroup.relationMatrixSpan A` is contained in a `ℤ`-submodule `L` if and only if
every column of `A` belongs to `L`. -/
@[grind =]
theorem relationMatrixSpan_le_iff {A : Matrix ι κ ℤ} {L : Submodule ℤ (ι → ℤ)} :
    relationMatrixSpan A ≤ L ↔ ∀ j, A.col j ∈ L := by
  rw [relationMatrixSpan_eq_span_range_col, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- The column lattice of the zero matrix is `⊥`. -/
@[simp]
theorem relationMatrixSpan_zero :
    relationMatrixSpan (0 : Matrix ι κ ℤ) = ⊥ := by
  rw [relationMatrixSpan_def, Matrix.mulVecLin_zero, LinearMap.range_zero]

/-- Right-multiplying `A` by any integer matrix `B` shrinks or preserves its column lattice. -/
theorem relationMatrixSpan_mul_le {μ : Type*} [Fintype μ] (A : Matrix ι κ ℤ)
    (B : Matrix κ μ ℤ) :
    relationMatrixSpan (A * B) ≤ relationMatrixSpan A := by
  rw [relationMatrixSpan_def, relationMatrixSpan_def, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

end ColumnSpan

section Predicate

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An integer matrix `A : Matrix ι κ ℤ` is a relation matrix for `I : ι → (Ideal R)⁰` if its
column lattice `relationMatrixSpan A` is contained in `relationLattice I`. -/
def IsRelationMatrix (I : ι → (Ideal R)⁰) (A : Matrix ι κ ℤ) : Prop :=
  relationMatrixSpan A ≤ relationLattice I

/-- Defining inclusion for `PaperLib.ClassGroup.IsRelationMatrix`. -/
theorem isRelationMatrix_def (I : ι → (Ideal R)⁰) (A : Matrix ι κ ℤ) :
    IsRelationMatrix I A ↔ relationMatrixSpan A ≤ relationLattice I := by
  rw [IsRelationMatrix]

/-- `A` is a relation matrix for `I` if and only if every column of `A` lies in
`relationLattice I`. -/
theorem isRelationMatrix_iff_col_mem_relationLattice {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ} :
    IsRelationMatrix I A ↔ ∀ j, A.col j ∈ relationLattice I := by
  rw [isRelationMatrix_def, relationMatrixSpan_le_iff]

/-- `A` is a relation matrix for `I` if and only if each column `j` satisfies the multiplicative
class relation `∏ i, ClassGroup.mk0 (I i) ^ A i j = 1`. -/
@[grind =]
theorem isRelationMatrix_iff {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ} :
    IsRelationMatrix I A ↔ ∀ j, ∏ i, ClassGroup.mk0 (I i) ^ A i j = 1 := by
  rw [isRelationMatrix_iff_col_mem_relationLattice]
  refine forall_congr' fun j ↦ ?_
  rw [mem_relationLattice_iff]
  rfl

/-- Every column of a relation matrix for `I` belongs to `relationLattice I`. -/
theorem IsRelationMatrix.col_mem_relationLattice {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) (j : κ) :
    A.col j ∈ relationLattice I :=
  isRelationMatrix_iff_col_mem_relationLattice.mp hA j

/-- Every integer linear combination `A.mulVec v` of columns of a relation matrix lies in
`relationLattice I`. -/
theorem IsRelationMatrix.mulVec_mem_relationLattice {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) (v : κ → ℤ) :
    A.mulVec v ∈ relationLattice I :=
  (isRelationMatrix_def I A).mp hA (mulVec_mem_relationMatrixSpan A v)

/-- The zero matrix is a relation matrix for every family of nonzero ideals. -/
theorem IsRelationMatrix.zero (I : ι → (Ideal R)⁰) :
    IsRelationMatrix I (0 : Matrix ι κ ℤ) := by
  rw [isRelationMatrix_def, relationMatrixSpan_zero]
  exact bot_le

/-- Negating a relation matrix preserves `PaperLib.ClassGroup.IsRelationMatrix`. -/
theorem IsRelationMatrix.neg {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) :
    IsRelationMatrix I (-A) := by
  rw [isRelationMatrix_iff_col_mem_relationLattice]
  intro j
  have hcol : (-A).col j = -A.col j := rfl
  rw [hcol]
  exact Submodule.neg_mem _ (hA.col_mem_relationLattice j)

/-- Adding two relation matrices for the same family `I` yields a relation matrix for `I`. -/
theorem IsRelationMatrix.add {I : ι → (Ideal R)⁰} {A B : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) (hB : IsRelationMatrix I B) :
    IsRelationMatrix I (A + B) := by
  rw [isRelationMatrix_iff_col_mem_relationLattice]
  intro j
  have hcol : (A + B).col j = A.col j + B.col j := rfl
  rw [hcol]
  exact Submodule.add_mem _ (hA.col_mem_relationLattice j) (hB.col_mem_relationLattice j)

/-- Right-multiplying a relation matrix `A` by any integer matrix `B` preserves
`PaperLib.ClassGroup.IsRelationMatrix`. -/
theorem IsRelationMatrix.mul_right {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) {μ : Type*} [Fintype μ] (B : Matrix κ μ ℤ) :
    IsRelationMatrix I (A * B) := by
  rw [isRelationMatrix_def]
  exact (relationMatrixSpan_mul_le A B).trans ((isRelationMatrix_def I A).mp hA)

/-- Extending a family `I` along a torsion-free extension of Dedekind domains `R → S` preserves any
relation matrix `A`. -/
theorem IsRelationMatrix.extendedIdeal {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] {I : ι → (Ideal R)⁰} {A : Matrix ι κ ℤ}
    (hA : IsRelationMatrix I A) :
    IsRelationMatrix (ClassGroup.extendedIdeal R S ∘ I) A := by
  rw [isRelationMatrix_def]
  exact ((isRelationMatrix_def I A).mp hA).trans (relationLattice_le_extendedIdeal I)

/-- Taking relative norms of a family `J` along a module-finite torsion-free extension `S / R` of
Dedekind domains preserves any relation matrix `A`. -/
theorem IsRelationMatrix.relNorm0 {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    {J : ι → (Ideal S)⁰} {A : Matrix ι κ ℤ} (hA : IsRelationMatrix J A) :
    IsRelationMatrix (Ideal.relNorm0 R ∘ J) A := by
  rw [isRelationMatrix_def]
  exact ((isRelationMatrix_def J A).mp hA).trans (relationLattice_le_relNorm0 J)

end Predicate

end RelationMatrix

/-! ### Determinant divisibility, finiteness, and exactness for square relation matrices -/

section DeterminantBounds

section LatticeIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a square integer matrix `A : Matrix ι ι ℤ` with `A.det ≠ 0`, the `ℤ`-linear endomorphism
`Matrix.mulVecLin A` is injective. -/
theorem mulVecLin_injective_of_det_ne_zero {A : Matrix ι ι ℤ} (hdet : A.det ≠ 0) :
    Function.Injective (Matrix.mulVecLin A) := by
  intro v w hvw
  have hv : A.mulVec (v - w) = 0 := by
    rw [← Matrix.mulVecLin_apply, map_sub, hvw, sub_self]
  have hadj : (A.det • (1 : Matrix ι ι ℤ)).mulVec (v - w) = 0 := by
    rw [← Matrix.adjugate_mul A, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  ext i
  have hi := congr_fun hadj i
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Pi.sub_apply, mul_eq_zero, sub_eq_zero] at hi
  exact hi.resolve_left hdet

/-- For any square integer matrix `A : Matrix ι ι ℤ`, the additive subgroup index of
`PaperLib.ClassGroup.relationMatrixSpan A` inside `ι → ℤ` equals `A.det.natAbs`. -/
theorem index_relationMatrixSpan (A : Matrix ι ι ℤ) :
    (relationMatrixSpan A).toAddSubgroup.index = A.det.natAbs := by
  rw [relationMatrixSpan_def,
    LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) A.mulVecLin,
    LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

/-- When `A.det ≠ 0`, the subgroup index of `relationMatrixSpan A` in `ι → ℤ` is at least `1`. -/
theorem one_le_index_relationMatrixSpan_of_det_ne_zero {A : Matrix ι ι ℤ} (hdet : A.det ≠ 0) :
    1 ≤ (relationMatrixSpan A).toAddSubgroup.index := by
  rw [index_relationMatrixSpan]
  exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)

end LatticeIndex

section ClassGroupBounds

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I : ι → (Ideal R)⁰} {A : Matrix ι ι ℤ}

/-- When `ClassGroup.presentation I` is surjective and `A` is a square relation matrix for `I`, the
product of the relative index `[Λ(I) : L_col(A)]` and `Nat.card (ClassGroup R)` equals
`A.det.natAbs`. -/
theorem relIndex_mul_natCard_of_isRelationMatrix
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A) :
    (relationMatrixSpan A).toAddSubgroup.relIndex (relationLattice I).toAddSubgroup *
        Nat.card (ClassGroup R) =
      A.det.natAbs := by
  have hle : (relationMatrixSpan A).toAddSubgroup ≤ (relationLattice I).toAddSubgroup :=
    fun x hx ↦ (isRelationMatrix_def I A).mp hrel hx
  rw [← index_relationLattice hsurj, AddSubgroup.relIndex_mul_index hle, index_relationMatrixSpan]

/-- If the classes of `I` generate `ClassGroup R` and `I` admits a square relation matrix `A` with
`A.det ≠ 0`, then `ClassGroup R` is finite. -/
theorem finite_of_isRelationMatrix_of_det_ne_zero
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hdet : A.det ≠ 0) :
    Finite (ClassGroup R) := by
  refine Nat.finite_of_card_ne_zero fun hzero ↦ ?_
  have hprod := relIndex_mul_natCard_of_isRelationMatrix hsurj hrel
  rw [hzero, mul_zero] at hprod
  exact Int.natAbs_ne_zero.mpr hdet hprod.symm

/-- Under a surjective presentation `presentation I` and a square relation matrix `A`,
`Nat.card (ClassGroup R)` divides `A.det.natAbs`. -/
theorem natCard_dvd_natAbs_det_of_isRelationMatrix
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A) :
    Nat.card (ClassGroup R) ∣ A.det.natAbs :=
  ⟨(relationMatrixSpan A).toAddSubgroup.relIndex (relationLattice I).toAddSubgroup, by
    rw [mul_comm, relIndex_mul_natCard_of_isRelationMatrix hsurj hrel]⟩

/-- Under a surjective presentation `presentation I` and nonsingular square relation matrix `A`,
`1 ≤ Nat.card (ClassGroup R)`. -/
theorem one_le_natCard_of_isRelationMatrix
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hdet : A.det ≠ 0) :
    1 ≤ Nat.card (ClassGroup R) := by
  have : Finite (ClassGroup R) := finite_of_isRelationMatrix_of_det_ne_zero hsurj hrel hdet
  exact Nat.card_pos

/-- Under a surjective presentation `presentation I` and nonsingular square relation matrix `A`,
`Nat.card (ClassGroup R) ≤ A.det.natAbs`. -/
theorem natCard_le_natAbs_det_of_isRelationMatrix
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hdet : A.det ≠ 0) :
    Nat.card (ClassGroup R) ≤ A.det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hdet)
    (natCard_dvd_natAbs_det_of_isRelationMatrix hsurj hrel)

/-- Under a surjective presentation `presentation I` and nonsingular square relation matrix `A`,
`Nat.card (ClassGroup R) = A.det.natAbs` holds if and only if the columns of `A` span the full
relation lattice `relationLattice I`. -/
theorem natCard_eq_natAbs_det_iff_relationMatrixSpan_eq
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hdet : A.det ≠ 0) :
    Nat.card (ClassGroup R) = A.det.natAbs ↔ relationMatrixSpan A = relationLattice I := by
  have hprod := relIndex_mul_natCard_of_isRelationMatrix hsurj hrel
  have hpos : 0 < Nat.card (ClassGroup R) := one_le_natCard_of_isRelationMatrix hsurj hrel hdet
  have hle : relationMatrixSpan A ≤ relationLattice I := (isRelationMatrix_def I A).mp hrel
  constructor
  · intro heq
    have hrel_one :
        (relationMatrixSpan A).toAddSubgroup.relIndex (relationLattice I).toAddSubgroup = 1 := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hprod, one_mul, heq]
    have hge : relationLattice I ≤ relationMatrixSpan A :=
      fun x hx ↦ AddSubgroup.relIndex_eq_one.mp hrel_one hx
    exact le_antisymm hle hge
  · intro hspan
    have hrel_one :
        (relationMatrixSpan A).toAddSubgroup.relIndex (relationLattice I).toAddSubgroup = 1 :=
      AddSubgroup.relIndex_eq_one.mpr fun x hx ↦ hspan.ge hx
    rw [hrel_one, one_mul] at hprod
    exact hprod

end ClassGroupBounds

end DeterminantBounds

/-! ### Unimodular relation matrices and principal ideal criteria -/

section Unimodular

section SpanTop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square integer matrix `A : Matrix ι ι ℤ` has `relationMatrixSpan A = ⊤` if and only if
`IsUnit A.det`. -/
@[simp]
theorem relationMatrixSpan_eq_top_iff {A : Matrix ι ι ℤ} :
    relationMatrixSpan A = ⊤ ↔ IsUnit A.det := by
  constructor
  · intro htop
    have hex : ∀ j : ι, ∃ v : ι → ℤ, A.mulVec v = Pi.single j 1 := fun j ↦
      mem_relationMatrixSpan_iff.mp (htop ▸ Submodule.mem_top)
    choose Bcol hBcol using hex
    let B : Matrix ι ι ℤ := Matrix.of fun i j ↦ Bcol j i
    have hAB : A * B = 1 := by
      ext i j
      have hmul : (A * B) i j = (A.mulVec (Bcol j)) i := rfl
      rw [hmul, hBcol j, Pi.single_apply, Matrix.one_apply, eq_comm]
    refine isUnit_iff_exists_inv.mpr ⟨B.det, ?_⟩
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  · rintro ⟨u, hu⟩
    refine eq_top_iff.mpr fun e _ ↦ mem_relationMatrixSpan_iff.mpr ?_
    refine ⟨(↑u⁻¹ : ℤ) • A.adjugate.mulVec e, ?_⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]

/-- If `IsUnit A.det`, the columns of `A` span all of `ι → ℤ`. -/
theorem relationMatrixSpan_eq_top_of_isUnit_det {A : Matrix ι ι ℤ} (hu : IsUnit A.det) :
    relationMatrixSpan A = ⊤ :=
  relationMatrixSpan_eq_top_iff.mpr hu

/-- If `A.det.natAbs = 1`, the columns of `A` span all of `ι → ℤ`. -/
theorem relationMatrixSpan_eq_top_of_natAbs_det_eq_one {A : Matrix ι ι ℤ}
    (hu : A.det.natAbs = 1) :
    relationMatrixSpan A = ⊤ :=
  relationMatrixSpan_eq_top_of_isUnit_det (Int.isUnit_iff_natAbs_eq.mpr hu)

end SpanTop

section DedekindCriteria

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I : ι → (Ideal R)⁰} {A : Matrix ι ι ℤ}

/-- If `A` is a square relation matrix for `I` with `IsUnit A.det`, then `relationLattice I = ⊤`. -/
theorem relationLattice_eq_top_of_isRelationMatrix_of_isUnit_det
    (hrel : IsRelationMatrix I A) (hu : IsUnit A.det) :
    relationLattice I = ⊤ := by
  refine top_unique ?_
  rw [← relationMatrixSpan_eq_top_of_isUnit_det hu]
  exact (isRelationMatrix_def I A).mp hrel

/-- If `A` is a square relation matrix for `I` with `A.det.natAbs = 1`, then
`relationLattice I = ⊤`. -/
theorem relationLattice_eq_top_of_isRelationMatrix_of_natAbs_det_eq_one
    (hrel : IsRelationMatrix I A) (hu : A.det.natAbs = 1) :
    relationLattice I = ⊤ :=
  relationLattice_eq_top_of_isRelationMatrix_of_isUnit_det hrel (Int.isUnit_iff_natAbs_eq.mpr hu)

/-- If `A` is a square relation matrix for `I` with `IsUnit A.det`, then every ideal `I i` in the
family is principal in `R`. -/
theorem isPrincipal_of_isRelationMatrix_of_isUnit_det
    (hrel : IsRelationMatrix I A) (hu : IsUnit A.det) (i : ι) :
    (I i : Ideal R).IsPrincipal :=
  relationLattice_eq_top_iff.mp (relationLattice_eq_top_of_isRelationMatrix_of_isUnit_det hrel hu) i

/-- If `A` is a square relation matrix for `I` with `A.det.natAbs = 1`, then every ideal `I i` in
the family is principal in `R`. -/
theorem isPrincipal_of_isRelationMatrix_of_natAbs_det_eq_one
    (hrel : IsRelationMatrix I A) (hu : A.det.natAbs = 1) (i : ι) :
    (I i : Ideal R).IsPrincipal :=
  isPrincipal_of_isRelationMatrix_of_isUnit_det hrel (Int.isUnit_iff_natAbs_eq.mpr hu) i

/-- If `ClassGroup.presentation I` is surjective and `I` admits a unimodular square relation matrix
`A` (`IsUnit A.det`), then `ClassGroup R` is trivial. -/
theorem subsingleton_of_isRelationMatrix_of_isUnit_det
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hu : IsUnit A.det) :
    Subsingleton (ClassGroup R) := by
  have htop := relationLattice_eq_top_of_isRelationMatrix_of_isUnit_det hrel hu
  refine subsingleton_of_forall_eq 1 fun c ↦ ?_
  obtain ⟨e, he⟩ := hsurj (Additive.ofMul c)
  have hmem : e ∈ relationLattice I := htop ▸ Submodule.mem_top
  rw [relationLattice_def, LinearMap.mem_ker, he, ofMul_eq_zero] at hmem
  exact hmem

/-- Version of `PaperLib.ClassGroup.subsingleton_of_isRelationMatrix_of_isUnit_det` phrased via
`A.det.natAbs = 1`. -/
theorem subsingleton_of_isRelationMatrix_of_natAbs_det_eq_one
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hu : A.det.natAbs = 1) :
    Subsingleton (ClassGroup R) :=
  subsingleton_of_isRelationMatrix_of_isUnit_det hsurj hrel (Int.isUnit_iff_natAbs_eq.mpr hu)

/-- If `ClassGroup.presentation I` is surjective and `I` admits a unimodular square relation matrix
`A` (`IsUnit A.det`), then `R` is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_isRelationMatrix_of_isUnit_det
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hu : IsUnit A.det) :
    IsPrincipalIdealRing R :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mpr
    (subsingleton_of_isRelationMatrix_of_isUnit_det hsurj hrel hu)

/-- Version of `PaperLib.ClassGroup.isPrincipalIdealRing_of_isRelationMatrix_of_isUnit_det` phrased
via `A.det.natAbs = 1`. -/
theorem isPrincipalIdealRing_of_isRelationMatrix_of_natAbs_det_eq_one
    (hsurj : Function.Surjective (presentation I)) (hrel : IsRelationMatrix I A)
    (hu : A.det.natAbs = 1) :
    IsPrincipalIdealRing R :=
  isPrincipalIdealRing_of_isRelationMatrix_of_isUnit_det hsurj hrel
    (Int.isUnit_iff_natAbs_eq.mpr hu)

end DedekindCriteria

end Unimodular

/-! ### Explicit `[Nontrivial]` witnesses over `ℤ` and `ℤ[√-5]` -/

section Witnesses

section IntWitness

/-- The singleton family `Fin 1 → (Ideal ℤ)⁰` consisting of the nonzero principal ideal `2ℤ`. -/
def intTwoIdealFamily : Fin 1 → (Ideal ℤ)⁰ :=
  fun _ ↦ ⟨Ideal.span {(2 : ℤ)}, mem_nonZeroDivisors_of_ne_zero (by simp)⟩

/-- Explicit definition of `PaperLib.ClassGroup.intTwoIdealFamily`. -/
theorem intTwoIdealFamily_def :
    intTwoIdealFamily =
      fun _ : Fin 1 ↦ ⟨Ideal.span {(2 : ℤ)}, mem_nonZeroDivisors_of_ne_zero (by simp)⟩ := by
  ext i : 2
  simp [intTwoIdealFamily]

/-- Coercing any entry of `PaperLib.ClassGroup.intTwoIdealFamily` to `Ideal ℤ` yields
`Ideal.span {2}`. -/
@[simp, grind =]
theorem coe_intTwoIdealFamily_apply (i : Fin 1) :
    (intTwoIdealFamily i : Ideal ℤ) = Ideal.span {(2 : ℤ)} := by
  simp [intTwoIdealFamily]

/-- `ClassGroup.presentation intTwoIdealFamily` is surjective onto `Additive (ClassGroup ℤ)`. -/
theorem presentation_intTwoIdealFamily_surjective :
    Function.Surjective (presentation intTwoIdealFamily) := by
  have : Subsingleton (ClassGroup ℤ) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  intro c
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The `1 × 1` unimodular matrix `(1)` is a relation matrix for `intTwoIdealFamily` over `ℤ`. -/
theorem isRelationMatrix_intTwoIdealFamily_one :
    IsRelationMatrix intTwoIdealFamily (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) := by
  have : Subsingleton (ClassGroup ℤ) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  rw [isRelationMatrix_iff]
  intro _
  exact Subsingleton.elim _ _

/-- The `1 × 1` matrix `(1)` has unit determinant in `ℤ`. -/
theorem isUnit_det_finOne_one :
    IsUnit (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)).det := by
  simp

/-- The column lattice of the `1 × 1` matrix `(1)` is `⊤`. -/
theorem relationMatrixSpan_finOne_one_eq_top :
    relationMatrixSpan (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) = ⊤ :=
  relationMatrixSpan_eq_top_of_isUnit_det isUnit_det_finOne_one

/-- The relation lattice of `intTwoIdealFamily` over `ℤ` is `⊤`. -/
theorem relationLattice_intTwoIdealFamily_eq_top :
    relationLattice intTwoIdealFamily = ⊤ :=
  relationLattice_eq_top_of_isRelationMatrix_of_isUnit_det
    isRelationMatrix_intTwoIdealFamily_one isUnit_det_finOne_one

/-- Over `ℤ`, the column lattice of `(1)` coincides with `relationLattice intTwoIdealFamily`. -/
theorem relationMatrixSpan_eq_relationLattice_intTwoIdealFamily :
    relationMatrixSpan (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) =
      relationLattice intTwoIdealFamily := by
  rw [relationMatrixSpan_finOne_one_eq_top, relationLattice_intTwoIdealFamily_eq_top]

/-- Over `ℤ`, `Nat.card (ClassGroup ℤ)` equals both `|(1).det|` and `1`. -/
theorem natCard_classGroup_int_eq_natAbs_det :
    Nat.card (ClassGroup ℤ) = (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)).det.natAbs ∧
      Nat.card (ClassGroup ℤ) = 1 := by
  have hsub : Subsingleton (ClassGroup ℤ) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  have hcard : Nat.card (ClassGroup ℤ) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  rw [hcard]
  exact ⟨by simp, rfl⟩

end IntWitness

section SqrtNegFiveWitness

/-- Dedekind-domain structure on `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0`, transported from `𝓞 ℚ(√-5)`
along `QuadraticAlgebra.ringOfIntegersEquiv`. -/
local instance instIsDedekindDomainSqrtNegFivePres :
    IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0) := by
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  let e := (QuadraticAlgebra.ringOfIntegersEquiv hsf (by decide)).toRingEquiv
  have : IsNoetherianRing (QuadraticAlgebra ℤ (-5) 0) :=
    isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  have : Ring.DimensionLEOne (QuadraticAlgebra ℤ (-5) 0) :=
    Ring.DimensionLEOne.of_ringEquiv e.symm
  have : IsIntegrallyClosed (QuadraticAlgebra ℤ (-5) 0) :=
    IsIntegrallyClosed.of_equiv e
  exact {}

/-- In `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0`, the square of the prime ideal `(2, ω - 1)` above `2`
equals the principal ideal `(2)`. -/
theorem span_two_omega_sub_one_sq :
    (Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1}) ^ 2 =
      Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0)} := by
  let 𝔭 : Ideal (QuadraticAlgebra ℤ (-5) 0) :=
    Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1}
  have hsq_elt :
      (ω - 1 : QuadraticAlgebra ℤ (-5) 0) * (ω - 1) =
        (2 : QuadraticAlgebra ℤ (-5) 0) * (-2 - ω) := by
    ext <;> simp
  have hbez_elt :
      (2 : QuadraticAlgebra ℤ (-5) 0) =
        2 * ((2 : QuadraticAlgebra ℤ (-5) 0) * 2) +
          (2 : QuadraticAlgebra ℤ (-5) 0) * (ω - 1) + (ω - 1) * (ω - 1) := by
    ext <;> simp
  rw [sq]
  apply le_antisymm
  · refine (Ideal.span_pair_mul_span_pair _ _ _ _).le.trans ?_
    have h2 : (2 : QuadraticAlgebra ℤ (-5) 0) ∈
        Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0)} :=
      Ideal.mem_span_singleton_self _
    simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨Ideal.mul_mem_right _ _ h2, Ideal.mul_mem_right _ _ h2,
      Ideal.mul_mem_left _ _ h2, ?_⟩
    rw [hsq_elt]
    exact Ideal.mul_mem_right _ _ h2
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2_mem : (2 : QuadraticAlgebra ℤ (-5) 0) ∈ 𝔭 := Ideal.subset_span (by simp)
    have hω_mem : (ω - 1 : QuadraticAlgebra ℤ (-5) 0) ∈ 𝔭 := Ideal.subset_span (by simp)
    have h22 : (2 : QuadraticAlgebra ℤ (-5) 0) * 2 ∈ 𝔭 * 𝔭 :=
      Ideal.mul_mem_mul h2_mem h2_mem
    have h2ω : (2 : QuadraticAlgebra ℤ (-5) 0) * (ω - 1) ∈ 𝔭 * 𝔭 :=
      Ideal.mul_mem_mul h2_mem hω_mem
    have hωω : (ω - 1 : QuadraticAlgebra ℤ (-5) 0) * (ω - 1) ∈ 𝔭 * 𝔭 :=
      Ideal.mul_mem_mul hω_mem hω_mem
    rw [hbez_elt]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ h22) h2ω) hωω

/-- The prime ideal `(2, ω - 1)` in `ℤ[√-5]` is nonzero. -/
theorem span_two_omega_sub_one_ne_bot :
    Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1} ≠ ⊥ := by
  intro h
  have hsq := span_two_omega_sub_one_sq
  rw [h, sq, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hsq
  have hre := congr_arg QuadraticAlgebra.re hsq
  simp at hre

/-- The singleton family `Fin 1 → (Ideal ℤ[√-5])⁰` consisting of the non-principal ramified prime
ideal `𝔭₂ = (2, √-5 - 1)` above `2` in `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0`. -/
noncomputable def sqrtNegFivePrimeTwoFamily :
    Fin 1 → (Ideal (QuadraticAlgebra ℤ (-5) 0))⁰ :=
  fun _ ↦ ⟨Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1},
    mem_nonZeroDivisors_of_ne_zero span_two_omega_sub_one_ne_bot⟩

/-- Explicit definition of `PaperLib.ClassGroup.sqrtNegFivePrimeTwoFamily`. -/
theorem sqrtNegFivePrimeTwoFamily_def :
    sqrtNegFivePrimeTwoFamily =
      fun _ : Fin 1 ↦ ⟨Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1},
        mem_nonZeroDivisors_of_ne_zero span_two_omega_sub_one_ne_bot⟩ := by
  ext i : 2
  simp [sqrtNegFivePrimeTwoFamily]

/-- Coercing any entry of `PaperLib.ClassGroup.sqrtNegFivePrimeTwoFamily` to `Ideal ℤ[√-5]` yields
`Ideal.span {2, ω - 1}`. -/
@[simp, grind =]
theorem coe_sqrtNegFivePrimeTwoFamily_apply (i : Fin 1) :
    (sqrtNegFivePrimeTwoFamily i : Ideal (QuadraticAlgebra ℤ (-5) 0)) =
      Ideal.span {(2 : QuadraticAlgebra ℤ (-5) 0), ω - 1} := by
  simp [sqrtNegFivePrimeTwoFamily]

/-- `ClassGroup.presentation sqrtNegFivePrimeTwoFamily` is surjective onto
`Additive (ClassGroup ℤ[√-5])`. -/
theorem presentation_sqrtNegFivePrimeTwoFamily_surjective :
    Function.Surjective (presentation sqrtNegFivePrimeTwoFamily) := by
  set c₀ := ClassGroup.mk0 (sqrtNegFivePrimeTwoFamily 0)
  have hc₀_ne : c₀ ≠ 1 := by
    intro h
    have hprin := (ClassGroup.mk0_eq_one_iff (sqrtNegFivePrimeTwoFamily 0).2).mp h
    rw [coe_sqrtNegFivePrimeTwoFamily_apply] at hprin
    exact TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_omega_sub_one hprin
  obtain ⟨_, -, huniq⟩ :=
    (Nat.card_eq_two_iff' (1 : ClassGroup (QuadraticAlgebra ℤ (-5) 0))).mp
      TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two
  rw [presentation_surjective_iff, Subgroup.eq_top_iff']
  intro c
  rcases eq_or_ne c 1 with rfl | hc
  · exact Subgroup.one_mem _
  · have hcc₀ : c = c₀ := (huniq c hc).trans (huniq c₀ hc₀_ne).symm
    rw [hcc₀]
    exact Subgroup.subset_closure ⟨0, rfl⟩

/-- The `1 × 1` matrix `(2)` is a relation matrix for `sqrtNegFivePrimeTwoFamily` over `ℤ[√-5]`. -/
theorem isRelationMatrix_sqrtNegFivePrimeTwoFamily_two :
    IsRelationMatrix sqrtNegFivePrimeTwoFamily (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ)) := by
  rw [isRelationMatrix_iff]
  intro _
  rw [Fin.prod_univ_one]
  dsimp only [Matrix.of_apply]
  change ClassGroup.mk0 (sqrtNegFivePrimeTwoFamily 0) ^ (2 : ℕ) = 1
  rw [← map_pow, ClassGroup.mk0_eq_one_iff, SubmonoidClass.coe_pow,
    coe_sqrtNegFivePrimeTwoFamily_apply, span_two_omega_sub_one_sq]
  exact ⟨2, rfl⟩

/-- Negative witness: the `1 × 1` unimodular matrix `(1)` is *not* a relation matrix for
`sqrtNegFivePrimeTwoFamily` because `𝔭₂ = (2, √-5 - 1)` is non-principal in `ℤ[√-5]`. -/
theorem not_isRelationMatrix_sqrtNegFivePrimeTwoFamily_one :
    ¬ IsRelationMatrix sqrtNegFivePrimeTwoFamily (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℤ)) := by
  intro hrel
  have hprin := isPrincipal_of_isRelationMatrix_of_isUnit_det hrel isUnit_det_finOne_one 0
  rw [coe_sqrtNegFivePrimeTwoFamily_apply] at hprin
  exact TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_omega_sub_one hprin

/-- The `1 × 1` integer matrix `(2)` has determinant `2`. -/
theorem det_finOne_two :
    (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ)).det = 2 := by
  simp

/-- The `1 × 1` integer matrix `(2)` is non-unimodular (`¬ IsUnit det`), though nonsingular. -/
theorem not_isUnit_det_finOne_two :
    ¬ IsUnit (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ)).det := by
  rw [det_finOne_two, Int.isUnit_iff]
  omega

/-- Over `ℤ[√-5]`, the column lattice of `(2)` equals the full relation lattice of
`sqrtNegFivePrimeTwoFamily`. -/
theorem relationMatrixSpan_eq_relationLattice_sqrtNegFivePrimeTwoFamily :
    relationMatrixSpan (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ)) =
      relationLattice sqrtNegFivePrimeTwoFamily := by
  refine (natCard_eq_natAbs_det_iff_relationMatrixSpan_eq
    presentation_sqrtNegFivePrimeTwoFamily_surjective
    isRelationMatrix_sqrtNegFivePrimeTwoFamily_two ?_).mp ?_
  · rw [det_finOne_two]
    decide
  · rw [TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two, det_finOne_two]
    rfl

/-- Over `ℤ[√-5]`, `Nat.card (ClassGroup ℤ[√-5])` equals both `|(2).det|` and `2`. -/
theorem natCard_classGroup_sqrtNegFive_eq_natAbs_det :
    Nat.card (ClassGroup (QuadraticAlgebra ℤ (-5) 0)) =
        (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ)).det.natAbs ∧
      Nat.card (ClassGroup (QuadraticAlgebra ℤ (-5) 0)) = 2 := by
  rw [TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two, det_finOne_two]
  exact ⟨rfl, rfl⟩

end SqrtNegFiveWitness

end Witnesses

end ClassGroup

end PaperLib

end
