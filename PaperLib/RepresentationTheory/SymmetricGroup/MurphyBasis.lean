module

public import PaperLib.Combinatorics.Young.BitableauOrder
public import PaperLib.LinearAlgebra.BilinearForm.GramBasis
public import PaperLib.RepresentationTheory.SymmetricGroup.MurphyElements
public import PaperLib.RepresentationTheory.SymmetricGroup.SpechtLeftIdeal

import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Row and Column Murphy Bases of the Symmetric Group Algebra

This module establishes Murphy's row and column bases of the symmetric group algebra
`MonoidAlgebra R (Equiv.Perm (Fin n))` over an arbitrary commutative ring `R`, together with
the triangular Gram-matrix pairing and general orthogonal-complement extraction theorems.

## Main declarations

All declarations live in `namespace RepresentationTheory.SymmetricGroup`:

- `murphyRowElem`, `murphyColElem`: bitableau-indexed Murphy row-to-row sums and signed
  column-to-column sums in `MonoidAlgebra R (Equiv.Perm (Fin n))`.
- `coeff_one_columnAntisymmetrizer_mul_rowSymmetrizer`, `coeff_one_youngSymmetrizerE`,
  `coeff_one_murphyColSymm_mul_murphyRowSymm`, `coeff_one_partitionYoungSymmetrizerE`: identity
  coefficients of Young symmetrizers and transported symmetrizer products.
- `groupDotBilin_murphyColElem_murphyRowElem_self`,
  `exists_sign_groupDotBilin_murphyColElem_murphyRowElem_self`,
  `isUnit_groupDotBilin_murphyColElem_murphyRowElem_self`: diagonal sign and unit evaluations of
  the group-algebra dot product.
- `groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_leftStd_lt`,
  `groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_rightStd_lt`,
  `groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_left_or_right_lt`,
  `groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt`: triangular orthogonality of the
  Murphy families.
- `isUnit_pairGramMatrix_murphyColElem_murphyRowElem`, `murphyColBasis`, `murphyRowBasis`: unit
  pair Gram matrix and the resulting column and row Murphy bases over any commutative ring `R`.
- `groupDotOrth_span_murphyCol_le_span_murphyRow`,
  `groupDotOrth_span_murphyRow_le_span_murphyCol`,
  `groupDotOrth_span_murphyCol_eq_span_murphyRow`,
  `groupDotOrth_span_murphyRow_eq_span_murphyCol`: triangular orthogonal-complement extraction
  for predicates on `StdBitableau n`.
-/

public section

namespace RepresentationTheory.SymmetricGroup

open Equiv TauCeti TauCeti.YoungTableau

/-! ### Part 1: Bitableau Murphy Elements and Identity Coefficients -/

section BitableauElements

/-- Bitableau-indexed row-to-row Murphy element `∇_{B.right, B.left}` in
`MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
noncomputable def murphyRowElem (R : Type*) [CommRing R] {n : ℕ} (B : Bitableau n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  murphyRow R B.right B.left

/-- Definitional unfolding of `murphyRowElem`. -/
theorem murphyRowElem_def (R : Type*) [CommRing R] {n : ℕ} (B : Bitableau n) :
    murphyRowElem R B = murphyRow R B.right B.left := by
  rw [murphyRowElem]

/-- Bitableau-indexed signed column-to-column Murphy element `∇⁻_{B.right, B.left}` in
`MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
noncomputable def murphyColElem (R : Type*) [CommRing R] {n : ℕ} (B : Bitableau n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  murphyCol R B.right B.left

/-- Definitional unfolding of `murphyColElem`. -/
theorem murphyColElem_def (R : Type*) [CommRing R] {n : ℕ} (B : Bitableau n) :
    murphyColElem R B = murphyCol R B.right B.left := by
  rw [murphyColElem]

end BitableauElements

section IdentityCoeff

variable {R : Type*} [CommRing R]

/-- The identity coefficient of `columnAntisymmetrizer t * rowSymmetrizer t` is `1` over any
commutative ring `R`. -/
theorem coeff_one_columnAntisymmetrizer_mul_rowSymmetrizer {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    (TauCeti.YoungTableau.columnAntisymmetrizer (R := R) t *
      TauCeti.YoungTableau.rowSymmetrizer (R := R) t).coeff 1 = 1 := by
  rw [MonoidAlgebra.coeff_one_mul_comm, ← TauCeti.YoungTableau.youngSymmetrizer_def,
    TauCeti.YoungTableau.youngSymmetrizer_coeff_one]

/-- The identity coefficient of `youngSymmetrizerE R t` is `1`. -/
theorem coeff_one_youngSymmetrizerE {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    (youngSymmetrizerE R t).coeff 1 = 1 := by
  rw [youngSymmetrizerE_def, coeff_one_columnAntisymmetrizer_mul_rowSymmetrizer]

/-- The identity coefficient of the transported symmetrizer product
`murphyColSymm R t * murphyRowSymm R t` is `1`. -/
theorem coeff_one_murphyColSymm_mul_murphyRowSymm {n : ℕ} {lam : n.Partition}
    (t : TauCeti.YoungTableau (YoungDiagram.ofPartition lam)) :
    (murphyColSymm R t * murphyRowSymm R t).coeff 1 = 1 := by
  rw [murphyColSymm_def, murphyRowSymm_def, ← map_mul, coeff_permAlgCongr,
    show (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongr
      (1 : Equiv.Perm (Fin n)) = 1 from map_one (finCongr _).permCongrHom,
    coeff_one_columnAntisymmetrizer_mul_rowSymmetrizer]

/-- The identity coefficient of `partitionYoungSymmetrizerE R t` is `1`. -/
theorem coeff_one_partitionYoungSymmetrizerE {n : ℕ} {lam : n.Partition}
    (t : TauCeti.YoungTableau (YoungDiagram.ofPartition lam)) :
    (partitionYoungSymmetrizerE R t).coeff 1 = 1 := by
  rw [partitionYoungSymmetrizerE_def, ← permAlgCongr_def, coeff_permAlgCongr,
    show (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongr
      (1 : Equiv.Perm (Fin n)) = 1 from map_one (finCongr _).permCongrHom,
    coeff_one_youngSymmetrizerE]

end IdentityCoeff

/-! ### Part 2: Murphy Diagonal and Orthogonality Lemmas -/

section DiagonalAndOrthogonality

variable {R : Type*} [CommRing R]

/-- **Murphy diagonal lemma**: the group-algebra dot product of `murphyColElem R B` and
`murphyRowElem R B` equals the sign of `relabelPerm B.right B.left` in `R`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_self {n : ℕ} (B : Bitableau n) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R B) (murphyRowElem R B) =
      ((Equiv.Perm.sign (TauCeti.YoungTableau.relabelPerm B.right B.left) : ℤ) : R) := by
  rw [murphyColElem_def, murphyRowElem_def, MonoidAlgebra.groupDotBilin_eq_coeff_one_inv_mul,
    invLinearEquiv_murphyCol, murphyCol_mul_murphyRow, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_one_murphyColSymm_mul_murphyRowSymm, smul_eq_mul, mul_one]

/-- The diagonal dot product of `murphyColElem R B` and `murphyRowElem R B` is a sign `±1`
in `R`. -/
theorem exists_sign_groupDotBilin_murphyColElem_murphyRowElem_self {n : ℕ} (B : Bitableau n) :
    ∃ s : ℤˣ,
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R B) (murphyRowElem R B) = ((s : ℤ) : R) :=
  ⟨Equiv.Perm.sign (TauCeti.YoungTableau.relabelPerm B.right B.left),
    groupDotBilin_murphyColElem_murphyRowElem_self B⟩

/-- The diagonal dot product of `murphyColElem R B` and `murphyRowElem R B` is a unit in `R`. -/
theorem isUnit_groupDotBilin_murphyColElem_murphyRowElem_self {n : ℕ} (B : Bitableau n) :
    IsUnit (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R B) (murphyRowElem R B)) := by
  rw [groupDotBilin_murphyColElem_murphyRowElem_self]
  exact (Equiv.Perm.sign (TauCeti.YoungTableau.relabelPerm B.right B.left)).isUnit.map
    (Int.castRingHom R)

/-- **Murphy orthogonality (left tableau)**: if `X.leftStd < Y.leftStd` for half-standard
bitableaux `X, Y`, then `murphyColElem R X.toBitableau` is orthogonal to
`murphyRowElem R Y.toBitableau`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_leftStd_lt {n : ℕ}
    {X Y : HalfStdBitableau n} (h : X.leftStd < Y.leftStd) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0 := by
  rw [murphyColElem_def, murphyRowElem_def, HalfStdBitableau.toBitableau_def,
    HalfStdBitableau.toBitableau_def, MonoidAlgebra.groupDotBilin_eq_coeff_one_mul_inv,
    invLinearEquiv_murphyCol]
  have hY : Y.right = relabel (relabelPerm Y.left.toTableau Y.right) Y.left.toTableau :=
    (relabel_relabelPerm Y.left.toTableau Y.right).symm
  have hX : X.left.toTableau = relabel (relabelPerm X.right X.left.toTableau) X.right :=
    (relabel_relabelPerm X.right X.left.toTableau).symm
  rw [murphyRow_eq_mul_symm R hY, murphyCol_eq_symm_mul R hX, mul_smul_comm, mul_assoc,
    ← mul_assoc (murphyRowSymm R Y.left.toTableau)]
  have hL : (⟨X.shape, X.left⟩ : StdTableau n) < ⟨Y.shape, Y.left⟩ := by
    rwa [← HalfStdBitableau.leftStd_def, ← HalfStdBitableau.leftStd_def]
  have hzero : murphyRowSymm R Y.left.toTableau * murphyColSymm R X.left.toTableau = 0 :=
    murphyRowSymm_mul_murphyColSymm_eq_zero_of_lt R hL
  rw [hzero, zero_mul, mul_zero, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- **Murphy orthogonality (right tableau)**: if `X.rightStd < Y.rightStd` for standard
bitableaux `X, Y`, then `murphyColElem R X.toBitableau` is orthogonal to
`murphyRowElem R Y.toBitableau`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_rightStd_lt {n : ℕ}
    {X Y : StdBitableau n} (h : X.rightStd < Y.rightStd) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0 := by
  rw [murphyColElem_def, murphyRowElem_def, StdBitableau.toBitableau_def,
    StdBitableau.toBitableau_def, MonoidAlgebra.groupDotBilin_eq_coeff_one_inv_mul,
    invLinearEquiv_murphyCol]
  have hX : X.left.toTableau = relabel (relabelPerm X.right.toTableau X.left.toTableau)
      X.right.toTableau :=
    (relabel_relabelPerm X.right.toTableau X.left.toTableau).symm
  have hY : Y.right.toTableau = relabel (relabelPerm Y.left.toTableau Y.right.toTableau)
      Y.left.toTableau :=
    (relabel_relabelPerm Y.left.toTableau Y.right.toTableau).symm
  rw [murphyCol_eq_mul_symm R hX, murphyRow_eq_symm_mul R hY, smul_mul_assoc, mul_assoc,
    ← mul_assoc (murphyColSymm R X.right.toTableau)]
  have hR : (⟨X.shape, X.right⟩ : StdTableau n) < ⟨Y.shape, Y.right⟩ := by
    rwa [← StdBitableau.rightStd_def, ← StdBitableau.rightStd_def]
  have hzero : murphyColSymm R X.right.toTableau * murphyRowSymm R Y.right.toTableau = 0 :=
    murphyColSymm_mul_murphyRowSymm_eq_zero_of_lt R hR
  rw [hzero, zero_mul, mul_zero, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- **Combined Murphy orthogonality**: if either `X.leftStd < Y.leftStd` or
`X.rightStd < Y.rightStd`, then `murphyColElem R X.toBitableau` and
`murphyRowElem R Y.toBitableau` are orthogonal under `groupDotBilin`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_left_or_right_lt {n : ℕ}
    {X Y : StdBitableau n} (h : X.leftStd < Y.leftStd ∨ X.rightStd < Y.rightStd) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0 := by
  rcases h with hL | hR
  · have hX : X.toHalfStd.toBitableau = X.toBitableau := by
      rw [StdBitableau.toHalfStd_def, HalfStdBitableau.toBitableau_def,
        StdBitableau.toBitableau_def]
    have hY : Y.toHalfStd.toBitableau = Y.toBitableau := by
      rw [StdBitableau.toHalfStd_def, HalfStdBitableau.toBitableau_def,
        StdBitableau.toBitableau_def]
    have hL' : X.toHalfStd.leftStd < Y.toHalfStd.leftStd := by
      simpa only [StdBitableau.toHalfStd_def, HalfStdBitableau.leftStd_def,
        StdBitableau.leftStd_def] using hL
    rw [← hX, ← hY]
    exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_leftStd_lt hL'
  · exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_rightStd_lt hR

/-- **Strict-order Murphy orthogonality**: if `X < Y` in `StdBitableau n`, then
`murphyColElem R X.toBitableau` is orthogonal to `murphyRowElem R Y.toBitableau`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt {n : ℕ}
    {X Y : StdBitableau n} (h : X < Y) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0 :=
  groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_left_or_right_lt
    (stdBitableau_leftStd_lt_or_rightStd_lt_of_lt h)

end DiagonalAndOrthogonality

/-! ### Part 3: Row and Column Murphy Bases -/

section MurphyBases

/-- The cardinality of `StdBitableau n` equals the cardinality of `Equiv.Perm (Fin n)`. -/
theorem card_stdBitableau_eq_card_perm (n : ℕ) :
    Fintype.card (StdBitableau n) = Fintype.card (Equiv.Perm (Fin n)) := by
  rw [card_stdBitableau, Fintype.card_perm, Fintype.card_fin]

/-- The pair Gram matrix of `groupDotBilin` on the column and row Murphy families is
lower-triangular with unit diagonal entries, hence a unit in the matrix ring over any
commutative ring `R`. -/
theorem isUnit_pairGramMatrix_murphyColElem_murphyRowElem (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (LinearMap.BilinForm.pairGramMatrix
      (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n)))
      (fun B : StdBitableau n => murphyColElem R B.toBitableau)
      (fun B : StdBitableau n => murphyRowElem R B.toBitableau)) := by
  refine Matrix.isUnit_of_lowerTriangular _ ?_ ?_
  · intro B
    rw [LinearMap.BilinForm.pairGramMatrix_apply]
    exact isUnit_groupDotBilin_murphyColElem_murphyRowElem_self B.toBitableau
  · intro X Y hXY
    rw [LinearMap.BilinForm.pairGramMatrix_apply]
    exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt hXY

/-- The column Murphy basis `{murphyColElem R B.toBitableau}` of
`MonoidAlgebra R (Equiv.Perm (Fin n))` indexed by `StdBitableau n`. -/
noncomputable def murphyColBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (StdBitableau n) R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  LinearMap.BilinForm.basisLeftOfIsUnitPairGramMatrixOfCardEq
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) R)
    (card_stdBitableau_eq_card_perm n)
    (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n)))
    (fun B : StdBitableau n => murphyColElem R B.toBitableau)
    (fun B : StdBitableau n => murphyRowElem R B.toBitableau)
    (isUnit_pairGramMatrix_murphyColElem_murphyRowElem R n)

/-- Definitional unfolding of `murphyColBasis`. -/
theorem murphyColBasis_def (R : Type*) [CommRing R] (n : ℕ) :
    murphyColBasis R n =
      LinearMap.BilinForm.basisLeftOfIsUnitPairGramMatrixOfCardEq
        (MonoidAlgebra.basis (Equiv.Perm (Fin n)) R)
        (card_stdBitableau_eq_card_perm n)
        (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n)))
        (fun B : StdBitableau n => murphyColElem R B.toBitableau)
        (fun B : StdBitableau n => murphyRowElem R B.toBitableau)
        (isUnit_pairGramMatrix_murphyColElem_murphyRowElem R n) := by
  rw [murphyColBasis]

/-- Evaluating `murphyColBasis R n` at a standard bitableau `B` yields
`murphyColElem R B.toBitableau`. -/
@[simp]
theorem murphyColBasis_apply (R : Type*) [CommRing R] (n : ℕ) (B : StdBitableau n) :
    murphyColBasis R n B = murphyColElem R B.toBitableau := by
  rw [murphyColBasis_def,
    LinearMap.BilinForm.basisLeftOfIsUnitPairGramMatrixOfCardEq_apply]

/-- The row Murphy basis `{murphyRowElem R B.toBitableau}` of
`MonoidAlgebra R (Equiv.Perm (Fin n))` indexed by `StdBitableau n`. -/
noncomputable def murphyRowBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (StdBitableau n) R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  LinearMap.BilinForm.basisRightOfIsUnitPairGramMatrixOfCardEq
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) R)
    (card_stdBitableau_eq_card_perm n)
    (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n)))
    (fun B : StdBitableau n => murphyColElem R B.toBitableau)
    (fun B : StdBitableau n => murphyRowElem R B.toBitableau)
    (isUnit_pairGramMatrix_murphyColElem_murphyRowElem R n)

/-- Definitional unfolding of `murphyRowBasis`. -/
theorem murphyRowBasis_def (R : Type*) [CommRing R] (n : ℕ) :
    murphyRowBasis R n =
      LinearMap.BilinForm.basisRightOfIsUnitPairGramMatrixOfCardEq
        (MonoidAlgebra.basis (Equiv.Perm (Fin n)) R)
        (card_stdBitableau_eq_card_perm n)
        (MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n)))
        (fun B : StdBitableau n => murphyColElem R B.toBitableau)
        (fun B : StdBitableau n => murphyRowElem R B.toBitableau)
        (isUnit_pairGramMatrix_murphyColElem_murphyRowElem R n) := by
  rw [murphyRowBasis]

/-- Evaluating `murphyRowBasis R n` at a standard bitableau `B` yields
`murphyRowElem R B.toBitableau`. -/
@[simp]
theorem murphyRowBasis_apply (R : Type*) [CommRing R] (n : ℕ) (B : StdBitableau n) :
    murphyRowBasis R n B = murphyRowElem R B.toBitableau := by
  rw [murphyRowBasis_def,
    LinearMap.BilinForm.basisRightOfIsUnitPairGramMatrixOfCardEq_apply]

/-- The column Murphy family is `R`-linearly independent. -/
theorem linearIndependent_murphyColElem (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun B : StdBitableau n => murphyColElem R B.toBitableau) := by
  have hcoe : (murphyColBasis R n : StdBitableau n → _) =
      fun B : StdBitableau n => murphyColElem R B.toBitableau :=
    funext (murphyColBasis_apply R n)
  rw [← hcoe]
  exact (murphyColBasis R n).linearIndependent

/-- The column Murphy family spans `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
theorem span_murphyColElem_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range fun B : StdBitableau n => murphyColElem R B.toBitableau) = ⊤ := by
  have hcoe : (murphyColBasis R n : StdBitableau n → _) =
      fun B : StdBitableau n => murphyColElem R B.toBitableau :=
    funext (murphyColBasis_apply R n)
  rw [← hcoe]
  exact (murphyColBasis R n).span_eq

/-- The row Murphy family is `R`-linearly independent. -/
theorem linearIndependent_murphyRowElem (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun B : StdBitableau n => murphyRowElem R B.toBitableau) := by
  have hcoe : (murphyRowBasis R n : StdBitableau n → _) =
      fun B : StdBitableau n => murphyRowElem R B.toBitableau :=
    funext (murphyRowBasis_apply R n)
  rw [← hcoe]
  exact (murphyRowBasis R n).linearIndependent

/-- The row Murphy family spans `MonoidAlgebra R (Equiv.Perm (Fin n))`. -/
theorem span_murphyRowElem_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range fun B : StdBitableau n => murphyRowElem R B.toBitableau) = ⊤ := by
  have hcoe : (murphyRowBasis R n : StdBitableau n → _) =
      fun B : StdBitableau n => murphyRowElem R B.toBitableau :=
    funext (murphyRowBasis_apply R n)
  rw [← hcoe]
  exact (murphyRowBasis R n).span_eq

end MurphyBases

/-! ### Part 4: Triangular Orthogonality-Extraction Lemmas -/

section OrthExtraction

variable {R : Type*} [CommRing R]

private theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_cross {n : ℕ}
    {P : StdBitableau n → Prop}
    (hcross : ∀ X Y : StdBitableau n, P X → ¬ P Y → Y < X →
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0)
    {X Y : StdBitableau n} (hPX : P X) (hnPY : ¬ P Y) :
    MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
      (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0 := by
  rcases lt_trichotomy X Y with hXY | rfl | hYX
  · exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt hXY
  · exact absurd hPX hnPY
  · exact hcross X Y hPX hnPY hYX

/-- **Triangular orthogonality extraction (column to row)**: if every `X, Y : StdBitableau n`
with `P X`, `¬ P Y`, and `Y < X` satisfies `⟨∇⁻_X, ∇_Y⟩ = 0`, then the orthogonal complement of
the `R`-span of `{∇⁻_B | P B}` is contained in the `R`-span of `{∇_B | ¬ P B}`. -/
theorem groupDotOrth_span_murphyCol_le_span_murphyRow {n : ℕ}
    (P : StdBitableau n → Prop)
    (hcross : ∀ X Y : StdBitableau n, P X → ¬ P Y → Y < X →
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0) :
    MonoidAlgebra.groupDotOrth R
      (Submodule.span R {x | ∃ B : StdBitableau n, P B ∧ x = murphyColElem R B.toBitableau} :
        Set (MonoidAlgebra R (Equiv.Perm (Fin n)))) ≤
      Submodule.span R {x | ∃ B : StdBitableau n, ¬ P B ∧ x = murphyRowElem R B.toBitableau} := by
  classical
  intro a ha
  rw [MonoidAlgebra.groupDotOrth_span, MonoidAlgebra.mem_groupDotOrth_iff] at ha
  set c := (murphyRowBasis R n).repr a
  have ha_eq : a = ∑ Y : StdBitableau n, c Y • murphyRowElem R Y.toBitableau := by
    have hsum := ((murphyRowBasis R n).sum_repr a).symm
    simpa only [c, murphyRowBasis_apply] using hsum
  have hc_zero : ∀ X : StdBitableau n, P X → c X = 0 := by
    intro X
    induction X using WellFoundedLT.induction with
    | ind X ih =>
      intro hPX
      have horth : MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
          (murphyColElem R X.toBitableau) a = 0 := by
        rw [MonoidAlgebra.groupDotBilin_symm]
        exact ha _ ⟨X, hPX, rfl⟩
      rw [ha_eq] at horth
      simp only [map_sum, map_smul, smul_eq_mul] at horth
      have hsingle :
          ∑ Y : StdBitableau n, c Y * MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
            (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) =
          c X * MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
            (murphyColElem R X.toBitableau) (murphyRowElem R X.toBitableau) := by
        refine Finset.sum_eq_single X (fun Y _ hYX => ?_) (fun hX => absurd (Finset.mem_univ X) hX)
        rcases lt_or_gt_of_ne hYX with hlt | hgt
        · by_cases hPY : P Y
          · rw [ih Y hlt hPY, zero_mul]
          · rw [hcross X Y hPX hPY hlt, mul_zero]
        · rw [groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt hgt, mul_zero]
      rw [hsingle] at horth
      have hu := isUnit_groupDotBilin_murphyColElem_murphyRowElem_self (R := R) X.toBitableau
      exact hu.mul_left_eq_zero.mp horth
  rw [ha_eq]
  refine Submodule.sum_mem _ fun Y _ => ?_
  by_cases hPY : P Y
  · rw [hc_zero Y hPY, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (c Y) (Submodule.subset_span ⟨Y, hPY, rfl⟩)

/-- **Triangular orthogonality extraction (row to column)**: if every `X, Y : StdBitableau n`
with `P X`, `¬ P Y`, and `Y < X` satisfies `⟨∇⁻_X, ∇_Y⟩ = 0`, then the orthogonal complement of
the `R`-span of `{∇_B | ¬ P B}` is contained in the `R`-span of `{∇⁻_B | P B}`. -/
theorem groupDotOrth_span_murphyRow_le_span_murphyCol {n : ℕ}
    (P : StdBitableau n → Prop)
    (hcross : ∀ X Y : StdBitableau n, P X → ¬ P Y → Y < X →
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0) :
    MonoidAlgebra.groupDotOrth R
      (Submodule.span R {x | ∃ B : StdBitableau n, ¬ P B ∧ x = murphyRowElem R B.toBitableau} :
        Set (MonoidAlgebra R (Equiv.Perm (Fin n)))) ≤
      Submodule.span R {x | ∃ B : StdBitableau n, P B ∧ x = murphyColElem R B.toBitableau} := by
  classical
  intro a ha
  rw [MonoidAlgebra.groupDotOrth_span, MonoidAlgebra.mem_groupDotOrth_iff] at ha
  set c := (murphyColBasis R n).repr a
  have ha_eq : a = ∑ X : StdBitableau n, c X • murphyColElem R X.toBitableau := by
    have hsum := ((murphyColBasis R n).sum_repr a).symm
    simpa only [c, murphyColBasis_apply] using hsum
  have hc_zero : ∀ Y : StdBitableau n, ¬ P Y → c Y = 0 := by
    intro Y
    induction Y using WellFoundedGT.induction with
    | ind Y ih =>
      intro hnPY
      have horth : MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
          a (murphyRowElem R Y.toBitableau) = 0 :=
        ha _ ⟨Y, hnPY, rfl⟩
      rw [ha_eq] at horth
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at horth
      have hsingle :
          ∑ X : StdBitableau n, c X * MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
            (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) =
          c Y * MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
            (murphyColElem R Y.toBitableau) (murphyRowElem R Y.toBitableau) := by
        refine Finset.sum_eq_single Y (fun X _ hXY => ?_) (fun hY => absurd (Finset.mem_univ Y) hY)
        rcases lt_or_gt_of_ne hXY with hlt | hgt
        · rw [groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_lt hlt, mul_zero]
        · by_cases hPX : P X
          · rw [hcross X Y hPX hnPY hgt, mul_zero]
          · rw [ih X hgt hPX, zero_mul]
      rw [hsingle] at horth
      have hu := isUnit_groupDotBilin_murphyColElem_murphyRowElem_self (R := R) Y.toBitableau
      exact hu.mul_left_eq_zero.mp horth
  rw [ha_eq]
  refine Submodule.sum_mem _ fun X _ => ?_
  by_cases hPX : P X
  · exact Submodule.smul_mem _ (c X) (Submodule.subset_span ⟨X, hPX, rfl⟩)
  · rw [hc_zero X hPX, zero_smul]
    exact Submodule.zero_mem _

/-- **Triangular orthogonal complement equality (column to row)**: under the cross-vanishing
hypothesis `hcross`, the orthogonal complement of the `R`-span of `{∇⁻_B | P B}` equals the
`R`-span of `{∇_B | ¬ P B}`. -/
theorem groupDotOrth_span_murphyCol_eq_span_murphyRow {n : ℕ}
    (P : StdBitableau n → Prop)
    (hcross : ∀ X Y : StdBitableau n, P X → ¬ P Y → Y < X →
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0) :
    MonoidAlgebra.groupDotOrth R
      (Submodule.span R {x | ∃ B : StdBitableau n, P B ∧ x = murphyColElem R B.toBitableau} :
        Set (MonoidAlgebra R (Equiv.Perm (Fin n)))) =
      Submodule.span R {x | ∃ B : StdBitableau n, ¬ P B ∧ x = murphyRowElem R B.toBitableau} := by
  refine le_antisymm (groupDotOrth_span_murphyCol_le_span_murphyRow P hcross) ?_
  rw [Submodule.span_le]
  rintro _ ⟨Y, hnPY, rfl⟩
  rw [SetLike.mem_coe, MonoidAlgebra.groupDotOrth_span, MonoidAlgebra.mem_groupDotOrth_iff]
  rintro _ ⟨X, hPX, rfl⟩
  rw [MonoidAlgebra.groupDotBilin_symm]
  exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_cross hcross hPX hnPY

/-- **Triangular orthogonal complement equality (row to column)**: under the cross-vanishing
hypothesis `hcross`, the orthogonal complement of the `R`-span of `{∇_B | ¬ P B}` equals the
`R`-span of `{∇⁻_B | P B}`. -/
theorem groupDotOrth_span_murphyRow_eq_span_murphyCol {n : ℕ}
    (P : StdBitableau n → Prop)
    (hcross : ∀ X Y : StdBitableau n, P X → ¬ P Y → Y < X →
      MonoidAlgebra.groupDotBilin R (Equiv.Perm (Fin n))
        (murphyColElem R X.toBitableau) (murphyRowElem R Y.toBitableau) = 0) :
    MonoidAlgebra.groupDotOrth R
      (Submodule.span R {x | ∃ B : StdBitableau n, ¬ P B ∧ x = murphyRowElem R B.toBitableau} :
        Set (MonoidAlgebra R (Equiv.Perm (Fin n)))) =
      Submodule.span R {x | ∃ B : StdBitableau n, P B ∧ x = murphyColElem R B.toBitableau} := by
  refine le_antisymm (groupDotOrth_span_murphyRow_le_span_murphyCol P hcross) ?_
  rw [Submodule.span_le]
  rintro _ ⟨X, hPX, rfl⟩
  rw [SetLike.mem_coe, MonoidAlgebra.groupDotOrth_span, MonoidAlgebra.mem_groupDotOrth_iff]
  rintro _ ⟨Y, hnPY, rfl⟩
  exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_cross hcross hPX hnPY

end OrthExtraction

end RepresentationTheory.SymmetricGroup
