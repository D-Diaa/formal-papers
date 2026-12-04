/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.InformationTheory.Coding.CSSCode
public import PaperLib.InformationTheory.QuantumCode.CSSCode
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Hypergraph-Product and Generalized-Bicycle CSS Code Constructions

This module develops algebraic product constructions for Calderbank–Shor–Steane (CSS) codes and
concrete small-block CSS code witnesses on top of
`PaperLib.InformationTheory.QuantumCode.CSSCode`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hypergraph-product matrices** (Tillich–Zémor): defines
   `PaperLib.InformationTheory.hypergraphProdLeft`,
   `PaperLib.InformationTheory.hypergraphProdRight`, and
   `PaperLib.InformationTheory.hypergraphProdRightSigned`, proves
   $H_X H_{Z,\mathrm{signed}}^\top = 0$ over arbitrary commutative rings, $H_X H_Z^\top = 0$ in
   characteristic `2`, and CSS pair validity over `ZMod 2`.
2. **Generalized bicycle matrices** (Kovalev–Pryadko; Panteleev–Kalachev): for commuting square
   matrices $A B = B A$ over an arbitrary ring, proves $H_X H_{Z,\mathrm{signed}}^\top = 0$ for
   $H_X = [A \mid B]$ and $H_{Z,\mathrm{signed}} = [-B^\top \mid A^\top]$, $H_X H_Z^\top = 0$ for
   $H_Z = [B^\top \mid A^\top]$ in characteristic `2`, CSS pair validity over `ZMod 2`,
   transpose-conjugation Hamming distance symmetry, the classical minimum-distance lower bound on
   `cssWeightMinDist`, specialization to abelian-group circulant matrices, and a concrete
   commuting circulant witness showing strictness over the rectangular $A B^\top = B A^\top$
   block-swap condition.
3. **Rectangular transpose-commuting block-swap matrices**: for rectangular matrices satisfying
   $A B^\top = B A^\top$ over an arbitrary ring, proves orthogonality of $[A \mid B]$ against
   $[-B \mid A]$ (and $[B \mid A]$ in characteristic `2`), CSS pair validity over `ZMod 2`,
   block-swap Hamming distance symmetry, and the classical minimum-distance lower bound.
4. **Concrete CSS code witnesses**: certifies the $[[4, 2, 2]]$ CSS code and the $[[7, 1, 3]]$
   Steane code (reusing `InformationTheory.fourTwoTwoParityCheck` and
   `InformationTheory.steaneParityCheck` from `PaperLib.InformationTheory.Coding.CSSCode`),
   establishing both `cssWeightMinDist` and pairwise logical-coset `cssMinDist`.

## Main definitions

* `PaperLib.InformationTheory.hypergraphProdLeft`: left Tillich–Zémor hypergraph-product
  parity-check matrix `[H₁ ⊗ I_{n₂} | I_{m₁} ⊗ H₂ᵀ]`.
* `PaperLib.InformationTheory.hypergraphProdRight`: unsigned right hypergraph-product parity-check
  matrix `[I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{m₂}]`.
* `PaperLib.InformationTheory.hypergraphProdRightSigned`: signed right hypergraph-product
  parity-check matrix `[I_{n₁} ⊗ H₂ | -(H₁ᵀ ⊗ I_{m₂})]` over general rings.
* `PaperLib.InformationTheory.cssFourTwoTwoCode`: the `[4, 3, 2]` binary single-parity-check code
  underlying the self-orthogonal $[[4, 2, 2]]$ CSS code.
* `PaperLib.InformationTheory.steaneCode`: the `[7, 4, 3]` binary Hamming code underlying the
  $[[7, 1, 3]]$ Steane CSS code.

## Main results

* `PaperLib.InformationTheory.hypergraphProdLeft_mul_transpose_hypergraphProdRightSigned`,
  `PaperLib.InformationTheory.hypergraphProdLeft_mul_transpose_hypergraphProdRight`,
  `PaperLib.InformationTheory.isCSSPair_checkedBy_hypergraphProd`: orthogonality and CSS-pair
  validity of hypergraph-product parity-check matrices.
* `PaperLib.InformationTheory.generalizedBicycleSigned_mul_transpose_eq_zero`,
  `PaperLib.InformationTheory.generalizedBicycle_mul_transpose_eq_zero`,
  `PaperLib.InformationTheory.isCSSPair_checkedBy_generalizedBicycle`,
  `PaperLib.InformationTheory.hammingMinDist_fromCols_transpose_swap`,
  `PaperLib.InformationTheory.hammingMinDist_le_cssWeightMinDist_generalizedBicycle`,
  `PaperLib.InformationTheory.isCSSPair_checkedBy_generalizedBicycle_circulant`,
  `PaperLib.InformationTheory.hammingMinDist_le_cssWeightMinDist_generalizedBicycle_circulant`,
  `PaperLib.InformationTheory.exists_commuting_circulant_mul_transpose_ne`: orthogonality,
  CSS-pair validity, transpose-conjugation distance symmetry, circulant specialization, and
  separation witness for generalized bicycle codes.
* `PaperLib.InformationTheory.blockSwapSigned_mul_transpose_eq_zero`,
  `PaperLib.InformationTheory.blockSwap_mul_transpose_eq_zero`,
  `PaperLib.InformationTheory.isCSSPair_checkedBy_blockSwap`,
  `PaperLib.InformationTheory.hammingMinDist_fromCols_swap`,
  `PaperLib.InformationTheory.hammingMinDist_le_cssWeightMinDist_blockSwap`: orthogonality,
  CSS-pair validity, block-swap distance symmetry, and classical minimum-distance lower bound for
  rectangular transpose-commuting pairs `A * Bᵀ = B * Aᵀ`.
* `PaperLib.InformationTheory.isCSSPair_cssFourTwoTwoCode`,
  `PaperLib.InformationTheory.cssLogicalDim_cssFourTwoTwoCode`,
  `PaperLib.InformationTheory.cssWeightMinDist_cssFourTwoTwoCode`,
  `PaperLib.InformationTheory.cssMinDist_cssFourTwoTwoCode`,
  `PaperLib.InformationTheory.isCSSPair_steaneCode`,
  `PaperLib.InformationTheory.cssLogicalDim_steaneCode`,
  `PaperLib.InformationTheory.cssWeightMinDist_steaneCode`,
  `PaperLib.InformationTheory.cssMinDist_steaneCode`: exact parameters and distances of the
  $[[4, 2, 2]]$ and Steane $[[7, 1, 3]]$ CSS codes.

## References

* J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*, IEEE Trans. Inform. Theory **60** (2014),
  1193–1202, doi:10.1109/TIT.2013.2292061.
* A. A. Kovalev and L. P. Pryadko, *Quantum Kronecker sum-product low-density parity-check codes
  with finite rate*, Phys. Rev. A **88** (2013), 012311, doi:10.1103/PhysRevA.88.012311.
* P. Panteleev and G. Kalachev, *Degenerate quantum LDPC codes with good finite length
  performance*, Quantum **5** (2021), 585, doi:10.22331/q-2021-11-22-585.
* A. Steane, *Multiple-particle interference and quantum error correction*, Proc. R. Soc. Lond. A
  **452** (1996), 2551–2577, doi:10.1098/rspa.1996.0136.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.

## Tags

CSS code, hypergraph product, generalized bicycle code, Steane code, quantum LDPC
-/

public section

namespace PaperLib.InformationTheory

open Matrix
open _root_.InformationTheory
open TauCeti (LinearCode)
open PaperLib.QuantumCode.LinearCSS
open scoped Kronecker

private lemma toAddSubgroup_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S ≠ ⊥) : S.toAddSubgroup ≠ ⊥ :=
  fun h ↦ hS (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)

/-! ### 1. Hypergraph-Product Matrices -/

section HypergraphProduct

/-- Left hypergraph-product parity-check matrix
`H_X = [H₁ ⊗ I_{n₂} | I_{m₁} ⊗ H₂ᵀ]` of Tillich–Zémor. -/
@[expose] def hypergraphProdLeft {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) R :=
  Matrix.fromCols (H₁ ⊗ₖ (1 : Matrix n₂ n₂ R)) ((1 : Matrix m₁ m₁ R) ⊗ₖ H₂ᵀ)

/-- Definitional expansion of `PaperLib.InformationTheory.hypergraphProdLeft`. -/
theorem hypergraphProdLeft_def {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdLeft H₁ H₂ =
      Matrix.fromCols (H₁ ⊗ₖ (1 : Matrix n₂ n₂ R)) ((1 : Matrix m₁ m₁ R) ⊗ₖ H₂ᵀ) :=
  rfl

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdLeft` on the left column block
`Sum.inl`. -/
@[simp, grind =]
theorem hypergraphProdLeft_apply_inl {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (i₁ : m₁) (j₂ : n₂) (j₁ : n₁) (j₂' : n₂) :
    hypergraphProdLeft H₁ H₂ (i₁, j₂) (Sum.inl (j₁, j₂')) =
      if j₂ = j₂' then H₁ i₁ j₁ else 0 := by
  rw [hypergraphProdLeft_def, Matrix.fromCols_apply_inl, Matrix.kronecker_apply,
    Matrix.one_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdLeft` on the right column block
`Sum.inr`. -/
@[simp, grind =]
theorem hypergraphProdLeft_apply_inr {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq m₁] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (i₁ : m₁) (j₂ : n₂) (i₁' : m₁) (i₂ : m₂) :
    hypergraphProdLeft H₁ H₂ (i₁, j₂) (Sum.inr (i₁', i₂)) =
      if i₁ = i₁' then H₂ i₂ j₂ else 0 := by
  rw [hypergraphProdLeft_def, Matrix.fromCols_apply_inr, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.transpose_apply]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]

/-- Unsigned right hypergraph-product parity-check matrix
`H_Z = [I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{m₂}]` (used in characteristic `2`). -/
@[expose] def hypergraphProdRight {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) R :=
  Matrix.fromCols ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂) (H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ R))

/-- Definitional expansion of `PaperLib.InformationTheory.hypergraphProdRight`. -/
theorem hypergraphProdRight_def {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdRight H₁ H₂ =
      Matrix.fromCols ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂) (H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ R)) :=
  rfl

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdRight` on the left column block
`Sum.inl`. -/
@[simp, grind =]
theorem hypergraphProdRight_apply_inl {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (j₁ : n₁) (i₂ : m₂) (j₁' : n₁) (j₂ : n₂) :
    hypergraphProdRight H₁ H₂ (j₁, i₂) (Sum.inl (j₁', j₂)) =
      if j₁ = j₁' then H₂ i₂ j₂ else 0 := by
  rw [hypergraphProdRight_def, Matrix.fromCols_apply_inl, Matrix.kronecker_apply,
    Matrix.one_apply]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdRight` on the right column block
`Sum.inr`. -/
@[simp, grind =]
theorem hypergraphProdRight_apply_inr {R m₁ n₁ m₂ n₂ : Type*} [MulZeroOneClass R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (j₁ : n₁) (i₂ : m₂) (i₁ : m₁) (i₂' : m₂) :
    hypergraphProdRight H₁ H₂ (j₁, i₂) (Sum.inr (i₁, i₂')) =
      if i₂ = i₂' then H₁ i₁ j₁ else 0 := by
  rw [hypergraphProdRight_def, Matrix.fromCols_apply_inr, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.transpose_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

/-- Signed right hypergraph-product parity-check matrix
`H_{Z,signed} = [I_{n₁} ⊗ H₂ | -(H₁ᵀ ⊗ I_{m₂})]` over general rings. -/
@[expose] def hypergraphProdRightSigned {R m₁ n₁ m₂ n₂ : Type*} [NonAssocRing R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) R :=
  Matrix.fromCols ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂) (-(H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ R)))

/-- Definitional expansion of `PaperLib.InformationTheory.hypergraphProdRightSigned`. -/
theorem hypergraphProdRightSigned_def {R m₁ n₁ m₂ n₂ : Type*} [NonAssocRing R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdRightSigned H₁ H₂ =
      Matrix.fromCols ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂) (-(H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ R))) :=
  rfl

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdRightSigned` on the left column
block `Sum.inl`. -/
@[simp, grind =]
theorem hypergraphProdRightSigned_apply_inl {R m₁ n₁ m₂ n₂ : Type*} [NonAssocRing R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (j₁ : n₁) (i₂ : m₂) (j₁' : n₁) (j₂ : n₂) :
    hypergraphProdRightSigned H₁ H₂ (j₁, i₂) (Sum.inl (j₁', j₂)) =
      if j₁ = j₁' then H₂ i₂ j₂ else 0 := by
  rw [hypergraphProdRightSigned_def, Matrix.fromCols_apply_inl, Matrix.kronecker_apply,
    Matrix.one_apply]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]

/-- Entry evaluation of `PaperLib.InformationTheory.hypergraphProdRightSigned` on the right column
block `Sum.inr`. -/
@[simp, grind =]
theorem hypergraphProdRightSigned_apply_inr {R m₁ n₁ m₂ n₂ : Type*} [NonAssocRing R]
    [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R)
    (j₁ : n₁) (i₂ : m₂) (i₁ : m₁) (i₂' : m₂) :
    hypergraphProdRightSigned H₁ H₂ (j₁, i₂) (Sum.inr (i₁, i₂')) =
      if i₂ = i₂' then -(H₁ i₁ j₁) else 0 := by
  rw [hypergraphProdRightSigned_def, Matrix.fromCols_apply_inr, Matrix.neg_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.transpose_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero, neg_zero]

/-- Over a ring of characteristic `2`, `hypergraphProdRightSigned` coincides with
`hypergraphProdRight`. -/
theorem hypergraphProdRightSigned_eq_hypergraphProdRight {R m₁ n₁ m₂ n₂ : Type*}
    [NonAssocRing R] [CharP R 2] [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdRightSigned H₁ H₂ = hypergraphProdRight H₁ H₂ := by
  ext ⟨j₁, i₂⟩ (⟨j₁', j₂⟩ | ⟨i₁, i₂'⟩)
  · simp
  · simp [CharTwo.neg_eq]

/-- **Signed hypergraph-product orthogonality**: over any commutative ring `R`,
`hypergraphProdLeft H₁ H₂ * (hypergraphProdRightSigned H₁ H₂)ᵀ = 0`. -/
theorem hypergraphProdLeft_mul_transpose_hypergraphProdRightSigned
    {R m₁ n₁ m₂ n₂ : Type*} [CommRing R] [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdLeft H₁ H₂ * (hypergraphProdRightSigned H₁ H₂)ᵀ = 0 := by
  rw [hypergraphProdLeft_def, hypergraphProdRightSigned_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_neg]
  have ht₁ : ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂)ᵀ = (1 : Matrix n₁ n₁ R) ⊗ₖ H₂ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have ht₂ : (H₁ᵀ ⊗ₖ (1 : Matrix m₂ m₂ R))ᵀ = H₁ ⊗ₖ (1 : Matrix m₂ m₂ R) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one]
  rw [ht₁, ht₂, Matrix.mul_neg]
  have hp₁ : (H₁ ⊗ₖ (1 : Matrix n₂ n₂ R)) * ((1 : Matrix n₁ n₁ R) ⊗ₖ H₂ᵀ) = H₁ ⊗ₖ H₂ᵀ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hp₂ : ((1 : Matrix m₁ m₁ R) ⊗ₖ H₂ᵀ) * (H₁ ⊗ₖ (1 : Matrix m₂ m₂ R)) = H₁ ⊗ₖ H₂ᵀ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hp₁, hp₂, add_neg_cancel]

/-- **Binary/characteristic-2 hypergraph-product orthogonality**: over a commutative ring `R` of
characteristic `2`, `hypergraphProdLeft H₁ H₂ * (hypergraphProdRight H₁ H₂)ᵀ = 0`. -/
theorem hypergraphProdLeft_mul_transpose_hypergraphProdRight
    {R m₁ n₁ m₂ n₂ : Type*} [CommRing R] [CharP R 2]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ R) (H₂ : Matrix m₂ n₂ R) :
    hypergraphProdLeft H₁ H₂ * (hypergraphProdRight H₁ H₂)ᵀ = 0 := by
  rw [← hypergraphProdRightSigned_eq_hypergraphProdRight]
  exact hypergraphProdLeft_mul_transpose_hypergraphProdRightSigned H₁ H₂

/-- Over `ZMod 2`, any two matrices `H₁` and `H₂` produce a valid CSS pair via their hypergraph
product parity-check matrices. -/
theorem isCSSPair_checkedBy_hypergraphProd {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    IsCSSPair (hypergraphProdLeft H₁ H₂).checkedBy (hypergraphProdRight H₁ H₂).checkedBy := by
  rw [isCSSPair_checkedBy_iff]
  exact hypergraphProdLeft_mul_transpose_hypergraphProdRight H₁ H₂

end HypergraphProduct

/-! ### 2. Generalized Bicycle Matrices (Kovalev–Pryadko; Panteleev–Kalachev) -/

section GeneralizedBicycle

/-- **Signed generalized bicycle orthogonality**: over any (not necessarily commutative) ring `R`,
if square matrices `A` and `B` commute (`A * B = B * A`), then
`Matrix.fromCols A B * (Matrix.fromCols (-Bᵀ) Aᵀ)ᵀ = 0`. -/
theorem generalizedBicycleSigned_mul_transpose_eq_zero {R n : Type*} [Ring R] [Fintype n]
    (A B : Matrix n n R) (h : A * B = B * A) :
    Matrix.fromCols A B * (Matrix.fromCols (-Bᵀ) Aᵀ)ᵀ = 0 := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_neg, h, neg_add_cancel]

/-- **Generalized bicycle orthogonality**: over any ring `R` of characteristic `2`, if square
matrices `A` and `B` commute (`A * B = B * A`), then
`Matrix.fromCols A B * (Matrix.fromCols Bᵀ Aᵀ)ᵀ = 0`. -/
theorem generalizedBicycle_mul_transpose_eq_zero {R n : Type*} [Ring R] [CharP R 2] [Fintype n]
    (A B : Matrix n n R) (h : A * B = B * A) :
    Matrix.fromCols A B * (Matrix.fromCols Bᵀ Aᵀ)ᵀ = 0 := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_transpose,
    Matrix.transpose_transpose, h]
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- Over `ZMod 2`, any commuting square matrices `A` and `B` (`A * B = B * A`) define a canonical
generalized bicycle CSS pair
`((Matrix.fromCols A B).checkedBy, (Matrix.fromCols Bᵀ Aᵀ).checkedBy)`. -/
theorem isCSSPair_checkedBy_generalizedBicycle {n : Type*} [Fintype n]
    (A B : Matrix n n (ZMod 2)) (h : A * B = B * A) :
    IsCSSPair (Matrix.fromCols A B).checkedBy (Matrix.fromCols Bᵀ Aᵀ).checkedBy := by
  rw [isCSSPair_checkedBy_iff]
  exact generalizedBicycle_mul_transpose_eq_zero A B h

private lemma mem_checkedBy_fromCols_transpose_swap {n : Type*} [Fintype n]
    (A B : Matrix n n (ZMod 2)) (σ : n ≃ n)
    (hA : Aᵀ = A.submatrix σ σ) (hB : Bᵀ = B.submatrix σ σ) (x : n ⊕ n → ZMod 2) :
    x ∘ ((Equiv.sumCongr σ σ).trans (Equiv.sumComm n n)) ∈ (Matrix.fromCols Bᵀ Aᵀ).checkedBy ↔
      x ∈ (Matrix.fromCols A B).checkedBy := by
  simp only [Matrix.mem_checkedBy_iff]
  have hmul : ∀ i : n,
      ((Matrix.fromCols Bᵀ Aᵀ) *ᵥ (x ∘ ((Equiv.sumCongr σ σ).trans (Equiv.sumComm n n)))) i =
        ((Matrix.fromCols A B) *ᵥ x) (σ i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, hA, hB,
      Matrix.submatrix_apply]
    rw [Equiv.sum_comp σ (fun j ↦ B (σ i) j * x (Sum.inr j)),
      Equiv.sum_comp σ (fun j ↦ A (σ i) j * x (Sum.inl j)), add_comm]
  constructor
  · intro h
    ext k
    have hk := congrFun h (σ.symm k)
    rw [hmul, σ.apply_symm_apply] at hk
    exact hk
  · intro h
    ext i
    rw [hmul, h]
    rfl

/-- Whenever an index permutation `σ : n ≃ n` conjugates both `A` and `B` to their transposes
(`Aᵀ = A.submatrix σ σ` and `Bᵀ = B.submatrix σ σ`, as for symmetric matrices or abelian-group
circulants), `(Matrix.fromCols Bᵀ Aᵀ).checkedBy` and `(Matrix.fromCols A B).checkedBy` have the
same classical minimum distance. -/
theorem hammingMinDist_fromCols_transpose_swap {n : Type*} [Fintype n]
    (A B : Matrix n n (ZMod 2)) (σ : n ≃ n)
    (hA : Aᵀ = A.submatrix σ σ) (hB : Bᵀ = B.submatrix σ σ) :
    Set.hammingMinDist ((Matrix.fromCols Bᵀ Aᵀ).checkedBy : Set (n ⊕ n → ZMod 2)) =
      Set.hammingMinDist ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) := by
  let e : n ⊕ n ≃ n ⊕ n := (Equiv.sumCongr σ σ).trans (Equiv.sumComm n n)
  let f : (n ⊕ n → ZMod 2) → (n ⊕ n → ZMod 2) := fun x ↦ x ∘ e.symm
  have himg : f '' ((Matrix.fromCols Bᵀ Aᵀ).checkedBy : Set (n ⊕ n → ZMod 2)) =
      ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, fun hx ↦ ⟨x ∘ e, ?_, by ext i; simp [f]⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← mem_checkedBy_fromCols_transpose_swap A B σ hA hB]
      convert hy using 1
      ext i
      simp [f, e]
    · exact (mem_checkedBy_fromCols_transpose_swap A B σ hA hB x).mpr hx
  rw [← himg]
  symm
  refine Set.hammingMinDist_image f fun x _ y _ _ ↦ ?_
  simp only [hammingDist, f, Function.comp_apply]
  exact Finset.card_nbij' e.symm e
    (fun i hi ↦ by simpa using hi) (fun i hi ↦ by simpa using hi)
    (fun i _ ↦ by simp) (fun i _ ↦ by simp)

/-- For a generalized bicycle CSS code with parity-check matrices `[A | B]` and `[Bᵀ | Aᵀ]` whose
blocks are transpose-conjugated by a common permutation `σ : n ≃ n`, the weight-based CSS minimum
distance is bounded below by `Set.hammingMinDist (Matrix.fromCols A B).checkedBy`. -/
theorem hammingMinDist_le_cssWeightMinDist_generalizedBicycle {n : Type*} [Fintype n]
    (A B : Matrix n n (ZMod 2)) (σ : n ≃ n)
    (hA : Aᵀ = A.submatrix σ σ) (hB : Bᵀ = B.submatrix σ σ)
    (hne : (cssLogicalWords (Matrix.fromCols A B).checkedBy
      (Matrix.fromCols Bᵀ Aᵀ).checkedBy).Nonempty) :
    Set.hammingMinDist ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) ≤
      cssWeightMinDist (Matrix.fromCols A B).checkedBy (Matrix.fromCols Bᵀ Aᵀ).checkedBy := by
  have hmin := min_hammingMinDist_le_cssWeightMinDist hne
  rwa [hammingMinDist_fromCols_transpose_swap A B σ hA hB, min_self] at hmin

private lemma circulant_transpose_eq_submatrix_neg {n R : Type*} [AddCommGroup n] (v : n → R) :
    (Matrix.circulant v)ᵀ = (Matrix.circulant v).submatrix (Equiv.neg n) (Equiv.neg n) := by
  ext i j
  simp [Matrix.circulant_apply, sub_eq_add_neg, add_comm]

/-- Any two circulant matrices `Matrix.circulant a` and `Matrix.circulant b` over a finite abelian
group `n` define a generalized bicycle CSS pair over `ZMod 2`. -/
theorem isCSSPair_checkedBy_generalizedBicycle_circulant {n : Type*} [AddCommGroup n] [Fintype n]
    (a b : n → ZMod 2) :
    IsCSSPair (Matrix.fromCols (Matrix.circulant a) (Matrix.circulant b)).checkedBy
      (Matrix.fromCols (Matrix.circulant b)ᵀ (Matrix.circulant a)ᵀ).checkedBy :=
  isCSSPair_checkedBy_generalizedBicycle (Matrix.circulant a) (Matrix.circulant b)
    (Matrix.circulant_mul_comm a b)

/-- For any circulant generalized bicycle CSS code over a finite abelian group `n` with nonempty
logical word space, `cssWeightMinDist` is bounded below by the classical minimum distance of
`(Matrix.fromCols (Matrix.circulant a) (Matrix.circulant b)).checkedBy`. -/
theorem hammingMinDist_le_cssWeightMinDist_generalizedBicycle_circulant {n : Type*}
    [AddCommGroup n] [Fintype n] (a b : n → ZMod 2)
    (hne : (cssLogicalWords
      (Matrix.fromCols (Matrix.circulant a) (Matrix.circulant b)).checkedBy
      (Matrix.fromCols (Matrix.circulant b)ᵀ (Matrix.circulant a)ᵀ).checkedBy).Nonempty) :
    Set.hammingMinDist
      ((Matrix.fromCols (Matrix.circulant a) (Matrix.circulant b)).checkedBy :
        Set (n ⊕ n → ZMod 2)) ≤
      cssWeightMinDist
        (Matrix.fromCols (Matrix.circulant a) (Matrix.circulant b)).checkedBy
        (Matrix.fromCols (Matrix.circulant b)ᵀ (Matrix.circulant a)ᵀ).checkedBy :=
  hammingMinDist_le_cssWeightMinDist_generalizedBicycle (Matrix.circulant a) (Matrix.circulant b)
    (Equiv.neg n) (circulant_transpose_eq_submatrix_neg a)
    (circulant_transpose_eq_submatrix_neg b) hne

/-- Concrete separation witness over `ZMod 3`: the identity matrix and cyclic shift of order `3`
are commuting circulant matrices (`A * B = B * A`) for which the rectangular transpose-commutation
condition `A * Bᵀ = B * Aᵀ` fails. -/
theorem exists_commuting_circulant_mul_transpose_ne :
    ∃ a b : ZMod 3 → ZMod 2,
      Matrix.circulant a * Matrix.circulant b = Matrix.circulant b * Matrix.circulant a ∧
      Matrix.circulant a * (Matrix.circulant b)ᵀ ≠ Matrix.circulant b * (Matrix.circulant a)ᵀ := by
  let a : ZMod 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let b : ZMod 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  refine ⟨a, b, Matrix.circulant_mul_comm a b, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  revert h02
  decide

end GeneralizedBicycle

/-! ### 3. Rectangular Transpose-Commuting Block-Swap Matrices -/

section BlockSwap

/-- **Signed rectangular block-swap orthogonality**: over any (not necessarily commutative) ring
`R`, if `A * Bᵀ = B * Aᵀ`, then `Matrix.fromCols A B * (Matrix.fromCols (-B) A)ᵀ = 0`.
When `A` and `B` are symmetric square matrices, this coincides with the signed generalized bicycle
construction. -/
theorem blockSwapSigned_mul_transpose_eq_zero {R m n : Type*} [Ring R] [Fintype n]
    (A B : Matrix m n R) (h : A * Bᵀ = B * Aᵀ) :
    Matrix.fromCols A B * (Matrix.fromCols (-B) A)ᵀ = 0 := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_neg,
    Matrix.mul_neg, h, neg_add_cancel]

/-- **Rectangular block-swap orthogonality**: over any ring `R` of characteristic `2`, if
`A * Bᵀ = B * Aᵀ`, then `Matrix.fromCols A B * (Matrix.fromCols B A)ᵀ = 0`.
Unlike the canonical generalized bicycle construction (`H_Z = [Bᵀ | Aᵀ]` under `A * B = B * A`),
this applies to arbitrary rectangular matrices satisfying `A * Bᵀ = B * Aᵀ`. -/
theorem blockSwap_mul_transpose_eq_zero {R m n : Type*} [Ring R] [CharP R 2] [Fintype n]
    (A B : Matrix m n R) (h : A * Bᵀ = B * Aᵀ) :
    Matrix.fromCols A B * (Matrix.fromCols B A)ᵀ = 0 := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, h]
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- Over `ZMod 2`, any rectangular matrices `A` and `B` with `A * Bᵀ = B * Aᵀ` define a CSS pair
`((Matrix.fromCols A B).checkedBy, (Matrix.fromCols B A).checkedBy)`. -/
theorem isCSSPair_checkedBy_blockSwap {m n : Type*} [Fintype n]
    (A B : Matrix m n (ZMod 2)) (h : A * Bᵀ = B * Aᵀ) :
    IsCSSPair (Matrix.fromCols A B).checkedBy (Matrix.fromCols B A).checkedBy := by
  rw [isCSSPair_def]
  intro x hx
  rw [Matrix.mem_checkedBy_iff]
  ext i
  have hrow : (Matrix.fromCols B A).row i ∈ (Matrix.fromCols A B).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext j
    have hmul := congrFun (congrFun (blockSwap_mul_transpose_eq_zero A B h) j) i
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.row_apply] using hmul
  exact (Submodule.mem_euclideanDual.mp hx) _ hrow

private lemma mem_checkedBy_fromCols_swap {m n : Type*} [Fintype n]
    (A B : Matrix m n (ZMod 2)) (x : n ⊕ n → ZMod 2) :
    x ∘ Equiv.sumComm n n ∈ (Matrix.fromCols B A).checkedBy ↔
      x ∈ (Matrix.fromCols A B).checkedBy := by
  simp only [Matrix.mem_checkedBy_iff]
  have hmul : (Matrix.fromCols B A) *ᵥ (x ∘ Equiv.sumComm n n) =
      (Matrix.fromCols A B) *ᵥ x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
      Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, add_comm]
  rw [hmul]

/-- Swapping the two `n`-coordinate blocks equates the classical minimum distances of
`(Matrix.fromCols B A).checkedBy` and `(Matrix.fromCols A B).checkedBy`. -/
theorem hammingMinDist_fromCols_swap {m n : Type*} [Fintype n]
    (A B : Matrix m n (ZMod 2)) :
    Set.hammingMinDist ((Matrix.fromCols B A).checkedBy : Set (n ⊕ n → ZMod 2)) =
      Set.hammingMinDist ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) := by
  let f : (n ⊕ n → ZMod 2) → (n ⊕ n → ZMod 2) := fun x ↦ x ∘ Equiv.sumComm n n
  have himg : f '' ((Matrix.fromCols B A).checkedBy : Set (n ⊕ n → ZMod 2)) =
      ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, fun hx ↦ ⟨f x, ?_, by ext i; simp [f]⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [← mem_checkedBy_fromCols_swap A B]
      convert hy using 1
      ext i
      simp [f]
    · exact (mem_checkedBy_fromCols_swap A B x).mpr hx
  rw [← himg]
  symm
  refine Set.hammingMinDist_image f fun x _ y _ _ ↦ ?_
  simp only [hammingDist, f, Function.comp_apply]
  exact Finset.card_nbij' (Equiv.sumComm n n) (Equiv.sumComm n n).symm
    (fun i hi ↦ by simpa using hi) (fun i hi ↦ by simpa using hi)
    (fun i _ ↦ by simp) (fun i _ ↦ by simp)

/-- For any rectangular block-swap CSS code with parity-check matrices `[A | B]` and `[B | A]` and
nonempty logical word space, the weight-based CSS minimum distance is bounded below by the
classical minimum distance `Set.hammingMinDist (Matrix.fromCols A B).checkedBy`. -/
theorem hammingMinDist_le_cssWeightMinDist_blockSwap {m n : Type*} [Fintype n]
    (A B : Matrix m n (ZMod 2))
    (hne : (cssLogicalWords (Matrix.fromCols A B).checkedBy
      (Matrix.fromCols B A).checkedBy).Nonempty) :
    Set.hammingMinDist ((Matrix.fromCols A B).checkedBy : Set (n ⊕ n → ZMod 2)) ≤
      cssWeightMinDist (Matrix.fromCols A B).checkedBy (Matrix.fromCols B A).checkedBy := by
  have hmin := min_hammingMinDist_le_cssWeightMinDist hne
  rwa [hammingMinDist_fromCols_swap, min_self] at hmin

end BlockSwap

/-! ### 4. Concrete CSS Code Witnesses -/

section Witnesses

private lemma cssLogicalDim_eq_cssCode_logicalDim {mX mZ ι : Type*}
    [Fintype mX] [Fintype mZ] [Fintype ι] (Q : CSSCode (ZMod 2) mX mZ ι) :
    cssLogicalDim Q.xCode Q.zCode = Q.logicalDim := by
  rw [Q.xCode_def, Q.zCode_def, cssLogicalDim_checkedBy, Q.logicalDim_eq_card_sub_rank]

private lemma cssWeightMinDist_eq_cssCode_minDistance {mX mZ ι : Type*}
    [Fintype mX] [Fintype mZ] [Fintype ι] (Q : CSSCode (ZMod 2) mX mZ ι) :
    cssWeightMinDist Q.xCode Q.zCode = Q.minDistance := by
  have hset : cssLogicalWords Q.xCode Q.zCode = Q.nontrivialLogicalSet := by
    rw [cssLogicalWords_def, Q.nontrivialLogicalSet_def, Q.nontrivialXLogicalSet_def,
      Q.nontrivialZLogicalSet_def, Q.euclideanDual_xCode, Q.euclideanDual_zCode]
  rw [cssWeightMinDist_def, Q.minDistance_def, hset, Set.image]

private lemma euclideanDual_checkedBy {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) :
    H.checkedBy.euclideanDual = H.generatedBy := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

private lemma le_hammingMinDist_submodule {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) {d : ℕ}
    (hwt : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    d ≤ Set.hammingMinDist (C : Set (ι → ZMod 2)) := by
  change d ≤ Set.hammingMinDist (C.toAddSubgroup : Set (ι → ZMod 2))
  rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hC)]
  intro x hx hx0
  exact hwt x hx hx0

/-- The `[4, 3, 2]` binary single-parity-check code used for the self-orthogonal `[[4, 2, 2]]`
CSS code. -/
@[expose] def cssFourTwoTwoCode : LinearCode (ZMod 2) (Fin 4) :=
  fourTwoTwoParityCheck.checkedBy

/-- `(cssFourTwoTwoCode, cssFourTwoTwoCode)` is a CSS pair. -/
theorem isCSSPair_cssFourTwoTwoCode : IsCSSPair cssFourTwoTwoCode cssFourTwoTwoCode :=
  (isCSSPair_checkedBy_iff fourTwoTwoParityCheck fourTwoTwoParityCheck).mpr
    fourTwoTwoCSSCode.comm

/-- The `[[4, 2, 2]]` CSS code encodes `2` logical qubits. -/
theorem cssLogicalDim_cssFourTwoTwoCode :
    cssLogicalDim cssFourTwoTwoCode cssFourTwoTwoCode = 2 :=
  (cssLogicalDim_eq_cssCode_logicalDim fourTwoTwoCSSCode).trans logicalDim_fourTwoTwoCSSCode

/-- The `[[4, 2, 2]]` CSS code has weight-based logical minimum distance `2`. -/
theorem cssWeightMinDist_cssFourTwoTwoCode :
    cssWeightMinDist cssFourTwoTwoCode cssFourTwoTwoCode = 2 :=
  (cssWeightMinDist_eq_cssCode_minDistance fourTwoTwoCSSCode).trans minDistance_fourTwoTwoCSSCode

/-- The `[[4, 2, 2]]` CSS code has pairwise logical-coset minimum distance `2`. -/
theorem cssMinDist_cssFourTwoTwoCode :
    cssMinDist cssFourTwoTwoCode cssFourTwoTwoCode = 2 := by
  have hdual_eq : cssFourTwoTwoCode.euclideanDual = fourTwoTwoParityCheck.generatedBy :=
    euclideanDual_checkedBy fourTwoTwoParityCheck
  let w₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  let w₂ : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  have hw₁_code : w₁ ∈ cssFourTwoTwoCode :=
    (Matrix.mem_checkedBy_iff (H := fourTwoTwoParityCheck) (x := w₁)).mpr (by decide)
  have hw₁_mem : w₁ ∈ cssLogicalWords cssFourTwoTwoCode cssFourTwoTwoCode := by
    refine (mem_cssLogicalWords_iff cssFourTwoTwoCode cssFourTwoTwoCode w₁).mpr
      (Or.inl ⟨hw₁_code, ?_⟩)
    rw [hdual_eq, Matrix.mem_generatedBy_iff]
    decide
  have hw₂_mem : w₂ ∈ cssLogicalWords cssFourTwoTwoCode cssFourTwoTwoCode := by
    refine (mem_cssLogicalWords_iff cssFourTwoTwoCode cssFourTwoTwoCode w₂).mpr (Or.inl ⟨?_, ?_⟩)
    · exact (Matrix.mem_checkedBy_iff (H := fourTwoTwoParityCheck) (x := w₂)).mpr (by decide)
    · rw [hdual_eq, Matrix.mem_generatedBy_iff]
      decide
  have hdual_ne : cssFourTwoTwoCode.euclideanDual ≠ ⊥ := by
    intro hbot
    have hmem : fourTwoTwoParityCheck.row 0 ∈ cssFourTwoTwoCode.euclideanDual := by
      rw [hdual_eq]
      exact fourTwoTwoParityCheck.row_mem_generatedBy 0
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : fourTwoTwoParityCheck.row 0 ≠ 0) hmem
  have hC_ne : cssFourTwoTwoCode ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hw₁_code
    exact (by decide : w₁ ≠ 0) hw₁_code
  have hle : cssMinDist cssFourTwoTwoCode cssFourTwoTwoCode ≤ 2 := by
    rw [cssMinDist_def]
    exact (Set.hammingMinDist_le hw₁_mem hw₂_mem (by decide)).trans_eq (by decide)
  have hwt : ∀ x : Fin 4 → ZMod 2, fourTwoTwoParityCheck *ᵥ x = 0 → x ≠ 0 →
      2 ≤ hammingNorm x := by
    decide
  have hge : 2 ≤ cssMinDist cssFourTwoTwoCode cssFourTwoTwoCode := by
    refine le_trans ?_
      (min_hammingMinDist_le_cssMinDist_self isCSSPair_cssFourTwoTwoCode ⟨w₁, hw₁_mem⟩ hdual_ne)
    refine le_hammingMinDist_submodule hC_ne fun x hx hx0 ↦ ?_
    exact hwt x ((Matrix.mem_checkedBy_iff (H := fourTwoTwoParityCheck) (x := x)).mp hx) hx0
  omega

/-- The `[7, 4, 3]` binary Hamming code used for the `[[7, 1, 3]]` Steane CSS code. -/
@[expose] def steaneCode : LinearCode (ZMod 2) (Fin 7) :=
  steaneParityCheck.checkedBy

/-- `(steaneCode, steaneCode)` is a CSS pair. -/
theorem isCSSPair_steaneCode : IsCSSPair steaneCode steaneCode :=
  (isCSSPair_checkedBy_iff steaneParityCheck steaneParityCheck).mpr steaneCSSCode.comm

/-- The `[[7, 1, 3]]` Steane CSS code encodes `1` logical qubit. -/
theorem cssLogicalDim_steaneCode :
    cssLogicalDim steaneCode steaneCode = 1 :=
  (cssLogicalDim_eq_cssCode_logicalDim steaneCSSCode).trans logicalDim_steaneCSSCode

/-- The `[[7, 1, 3]]` Steane CSS code has weight-based logical minimum distance `3`. -/
theorem cssWeightMinDist_steaneCode :
    cssWeightMinDist steaneCode steaneCode = 3 :=
  (cssWeightMinDist_eq_cssCode_minDistance steaneCSSCode).trans minDistance_steaneCSSCode

/-- The `[[7, 1, 3]]` Steane CSS code has pairwise logical-coset minimum distance `4`. -/
theorem cssMinDist_steaneCode :
    cssMinDist steaneCode steaneCode = 4 := by
  have hdual_eq : steaneCode.euclideanDual = steaneParityCheck.generatedBy :=
    euclideanDual_checkedBy steaneParityCheck
  have hrow0 : steaneParityCheck.row 0 ∈ steaneCode.euclideanDual := by
    rw [hdual_eq]
    exact steaneParityCheck.row_mem_generatedBy 0
  have hdual_ne : steaneCode.euclideanDual ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hrow0
    exact (by decide : steaneParityCheck.row 0 ≠ 0) hrow0
  rw [cssMinDist_eq_hammingMinDist_euclideanDual_of_dim_one
    isCSSPair_steaneCode cssLogicalDim_steaneCode hdual_ne]
  have hle : Set.hammingMinDist (steaneCode.euclideanDual : Set (Fin 7 → ZMod 2)) ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm steaneCode.euclideanDual.zero_mem hrow0
      (by decide)).trans_eq (by decide)
  have hwt : ∀ b : Fin 3 → ZMod 2, b ᵥ* steaneParityCheck ≠ 0 →
      4 ≤ hammingNorm (b ᵥ* steaneParityCheck) := by
    decide
  have hge : 4 ≤ Set.hammingMinDist (steaneCode.euclideanDual : Set (Fin 7 → ZMod 2)) := by
    refine le_hammingMinDist_submodule hdual_ne fun x hx hx0 ↦ ?_
    rw [hdual_eq, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨b, rfl⟩ := hx
    exact hwt b hx0
  omega

end Witnesses

end PaperLib.InformationTheory
