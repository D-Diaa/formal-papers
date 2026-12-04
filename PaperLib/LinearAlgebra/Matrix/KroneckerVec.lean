/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.KroneckerPinv
import Mathlib.Analysis.Matrix.Order

/-!
# Kronecker Vectorization, Pseudoinverses, and Nullspace Structure

This module develops column unvectorization, block-column and outer-product vectorization rules,
algebraic and positive-definite Kronecker inversion formulas, Moore–Penrose pseudoinverse
identities, and Kronecker nullspace decompositions inside `PaperLib.Matrix`, extending
`Mathlib.LinearAlgebra.Matrix.Vec`, `PaperLib.LinearAlgebra.Matrix.Kronecker`,
`PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker`, and
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.unvec`: column-unstacking inverse `(n × m → R) → Matrix m n R` to
  `Matrix.vec`.
* `PaperLib.Matrix.unvecLinearEquiv`: `R`-linear equivalence `(n × m → R) ≃ₗ[R] Matrix m n R`
  over any semiring `R`.
* `PaperLib.Matrix.kerKroneckerMulVecLinEquiv`: `R`-linear isomorphism identifying
  `LinearMap.ker (A ⊗ₖ B).mulVecLin` with `p → LinearMap.ker A.mulVecLin` when `B` is invertible.
* `PaperLib.Matrix.kerKroneckerMulVecLinEquivLeft`: symmetric `R`-linear isomorphism
  `LinearMap.ker (A ⊗ₖ B).mulVecLin ≃ₗ[R] (m → LinearMap.ker B.mulVecLin)` when `A` is
  invertible.

## Main results

* `PaperLib.Matrix.vec_unvec`, `PaperLib.Matrix.unvec_vec`,
  `PaperLib.Matrix.unvec_eq_vecLinearEquiv_symm`: inverse and linear-equivalence identities for
  `PaperLib.Matrix.unvec`.
* `PaperLib.Matrix.kroneckerVec_eq_vec_vecMulVec`, `PaperLib.Matrix.unvec_kroneckerVec`,
  `PaperLib.Matrix.kroneckerVec_dotProduct_kroneckerVec`, `PaperLib.Matrix.vec_fromCols_inl`,
  `PaperLib.Matrix.vec_fromCols_inr`, `PaperLib.Matrix.vec_fromCols_inl_fun`,
  `PaperLib.Matrix.vec_fromCols_inr_fun`, `PaperLib.Matrix.vec_mul_right_eq_kronecker`,
  `PaperLib.Matrix.kronecker_mulVec_eq_vec_mul_unvec`, `PaperLib.Matrix.unvec_kronecker_mulVec`:
  rank-one Kronecker vector, block-column, and matrix-vector Kronecker lifting identities.
* `PaperLib.Matrix.trace_kronecker_mul`, `PaperLib.Matrix.isUnit_kronecker_iff`,
  `PaperLib.Matrix.posDef_inv_kronecker`, `PaperLib.Matrix.posDef_kronecker_inv_kronecker`,
  `PaperLib.Matrix.pinv_kronecker_of_isUnit_right`,
  `PaperLib.Matrix.pinv_kronecker_of_isUnit_left`, `PaperLib.Matrix.pinv_kronecker_mulVec`:
  trace multiplicativity, invertibility, positive definiteness, and Moore–Penrose pseudoinverse
  identities for Kronecker products.
* `PaperLib.Matrix.kronecker_mulVec_eq_zero_iff_unvec_mul_transpose`,
  `PaperLib.Matrix.kronecker_mulVec_eq_zero_iff_of_mulVec_injective`,
  `PaperLib.Matrix.kronecker_mulVec_eq_zero_iff_of_isUnit`,
  `PaperLib.Matrix.kronecker_mulVec_eq_zero_iff_of_isUnit_left`,
  `PaperLib.Matrix.finrank_ker_kronecker_mulVecLin`,
  `PaperLib.Matrix.finrank_ker_kronecker_mulVecLin_left`: Kronecker nullspace characterizations
  and nullity formulas.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis* (1991), Cambridge University Press,
  Chapter 4 (§4.2–4.3), ISBN 978-0-521-46713-1.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications* (2003),
  Springer, Chapters 1 and 2, ISBN 978-0-387-00293-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Chapters 0, 1,
  and 7, ISBN 978-0-521-54823-6.

## Tags

matrix vectorization, unvectorization, Kronecker product, Moore-Penrose pseudoinverse, nullspace
-/

public section

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Matrix unvectorization and linear equivalence -/

section Unvec

variable {m n R : Type*}

/-- Column-unstacking inverse `PaperLib.Matrix.unvec v` of `Matrix.vec`, reshaping a
column-stacked vector `v : n × m → R` into the `m × n` matrix `(i, j) ↦ v (j, i)`. -/
def unvec (v : n × m → R) : Matrix m n R :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional expansion of `PaperLib.Matrix.unvec`. -/
theorem unvec_def (v : n × m → R) : unvec v = Matrix.of fun i j ↦ v (j, i) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.unvec v` at `(i, j)`. -/
@[simp, grind =]
theorem unvec_apply (v : n × m → R) (i : m) (j : n) : unvec v i j = v (j, i) := by
  rfl

/-- Column-vectorizing `PaperLib.Matrix.unvec v` recovers `v`. -/
@[simp, grind =]
theorem vec_unvec (v : n × m → R) : (unvec v).vec = v := by
  ext ⟨j, i⟩
  rfl

/-- Unvectorizing `A.vec` recovers `A`. -/
@[simp, grind =]
theorem unvec_vec (A : Matrix m n R) : unvec A.vec = A := by
  ext i j
  rfl

/-- `PaperLib.Matrix.unvec` is injective. -/
theorem unvec_inj {u v : n × m → R} : unvec u = unvec v ↔ u = v :=
  ⟨fun h ↦ by rw [← vec_unvec u, h, vec_unvec], congrArg unvec⟩

/-- `PaperLib.Matrix.unvec` is bijective. -/
theorem unvec_bijective : Function.Bijective (unvec : (n × m → R) → Matrix m n R) :=
  ⟨fun _ _ h ↦ unvec_inj.mp h, fun A ↦ ⟨A.vec, unvec_vec A⟩⟩

/-- Unvectorizing the zero function yields the zero matrix. -/
@[simp, grind =]
theorem unvec_zero [Zero R] : unvec (0 : n × m → R) = 0 := by
  rfl

/-- `PaperLib.Matrix.unvec v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem unvec_eq_zero_iff [Zero R] {v : n × m → R} : unvec v = 0 ↔ v = 0 :=
  unvec_inj (v := 0)

/-- `PaperLib.Matrix.unvec` commutes with addition. -/
@[simp, grind =]
theorem unvec_add [Add R] (u v : n × m → R) : unvec (u + v) = unvec u + unvec v := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with negation. -/
@[simp, grind =]
theorem unvec_neg [Neg R] (v : n × m → R) : unvec (-v) = -unvec v := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with subtraction. -/
@[simp, grind =]
theorem unvec_sub [Sub R] (u v : n × m → R) : unvec (u - v) = unvec u - unvec v := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with scalar multiplication. -/
@[simp, grind =]
theorem unvec_smul {α : Type*} [SMul α R] (c : α) (v : n × m → R) :
    unvec (c • v) = c • unvec v := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with entrywise mapping. -/
theorem unvec_map {S : Type*} (v : n × m → R) (f : R → S) :
    (unvec v).map f = unvec (f ∘ v) := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with Hadamard products. -/
theorem unvec_hadamard [Mul R] (u v : n × m → R) :
    unvec (u * v) = unvec u ⊙ unvec v := by
  rfl

/-- Transposing `PaperLib.Matrix.unvec v` swaps the pair arguments of `v`. -/
theorem unvec_transpose (v : n × m → R) : (unvec v)ᵀ = unvec (v ∘ Prod.swap) := by
  rfl

/-- `PaperLib.Matrix.unvec` commutes with finite sums. -/
theorem unvec_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (v : ι → n × m → R) :
    unvec (∑ i ∈ s, v i) = ∑ i ∈ s, unvec (v i) := by
  apply vec_inj.mp
  rw [vec_unvec, vec_sum]
  simp only [vec_unvec]

/-- `PaperLib.Matrix.unvec` agrees with `(Matrix.vecLinearEquiv R m n).symm` over any semiring
`R`. -/
theorem unvec_eq_vecLinearEquiv_symm [Semiring R] (v : n × m → R) :
    unvec v = (vecLinearEquiv R m n).symm v := by
  ext i j
  simp only [unvec_apply, vecLinearEquiv_symm_apply]

/-- Unvectorization bundled as an `R`-linear equivalence `(n × m → R) ≃ₗ[R] Matrix m n R`
over any semiring `R`. -/
def unvecLinearEquiv (m n R : Type*) [Semiring R] : (n × m → R) ≃ₗ[R] Matrix m n R where
  toFun := unvec
  invFun := vec
  map_add' := unvec_add
  map_smul' := unvec_smul
  left_inv := vec_unvec
  right_inv := unvec_vec

/-- Definitional expansion of `PaperLib.Matrix.unvecLinearEquiv`. -/
theorem unvecLinearEquiv_def [Semiring R] :
    unvecLinearEquiv m n R =
      { toFun := unvec, invFun := vec, map_add' := unvec_add, map_smul' := unvec_smul,
        left_inv := vec_unvec, right_inv := unvec_vec } := by
  rfl

/-- The underlying function of `PaperLib.Matrix.unvecLinearEquiv m n R` is
`PaperLib.Matrix.unvec`. -/
theorem coe_unvecLinearEquiv [Semiring R] : ⇑(unvecLinearEquiv m n R) = unvec := by
  rfl

/-- Applying `PaperLib.Matrix.unvecLinearEquiv m n R` to `v` yields
`PaperLib.Matrix.unvec v`. -/
@[simp, grind =]
theorem unvecLinearEquiv_apply [Semiring R] (v : n × m → R) :
    unvecLinearEquiv m n R v = unvec v := by
  rfl

/-- Applying `(PaperLib.Matrix.unvecLinearEquiv m n R).symm` to `A` yields `A.vec`. -/
@[simp, grind =]
theorem unvecLinearEquiv_symm_apply [Semiring R] (A : Matrix m n R) :
    (unvecLinearEquiv m n R).symm A = A.vec := by
  rfl

end Unvec

/-! ### 2. Rank-one vector Kronecker products and block-column vectorization -/

section KroneckerVecAndBlocks

variable {l m n p R : Type*}

/-- The rank-one Kronecker vector `kroneckerVec u w : n × m → R` equals the column-stacked
vectorization `(vecMulVec w u).vec` of the outer-product matrix `vecMulVec w u`. -/
theorem kroneckerVec_eq_vec_vecMulVec [CommMagma R] (u : n → R) (w : m → R) :
    kroneckerVec u w = (vecMulVec w u).vec := by
  ext ⟨j, i⟩
  simp only [kroneckerVec_apply, vec, vecMulVec_apply, mul_comm]

/-- Unvectorizing `kroneckerVec u w` recovers the outer-product matrix `vecMulVec w u`. -/
@[simp, grind =]
theorem unvec_kroneckerVec [CommMagma R] (u : n → R) (w : m → R) :
    unvec (kroneckerVec u w) = vecMulVec w u := by
  rw [kroneckerVec_eq_vec_vecMulVec, unvec_vec]

/-- Entrywise conjugation of a rank-one Kronecker vector over a commutative star-mul magma
distributes across both factors. -/
theorem star_kroneckerVec [CommMagma R] [StarMul R] (u : n → R) (w : m → R) :
    star (kroneckerVec u w) = kroneckerVec (star u) (star w) := by
  ext ⟨j, i⟩
  simp only [Pi.star_apply, kroneckerVec_apply, star_mul, mul_comm]

/-- The dot product of two rank-one Kronecker vectors factors as the product of factor dot
products over any commutative semiring. -/
theorem kroneckerVec_dotProduct_kroneckerVec [CommSemiring R] [Fintype n] [Fintype m]
    (u₁ u₂ : n → R) (w₁ w₂ : m → R) :
    kroneckerVec u₁ w₁ ⬝ᵥ kroneckerVec u₂ w₂ = (u₁ ⬝ᵥ u₂) * (w₁ ⬝ᵥ w₂) := by
  simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    mul_mul_mul_comm (u₁ j) (w₁ i) (u₂ j) (w₂ i)

/-- Left block-column restriction of `(fromCols A B).vec` at `(Sum.inl j, i)` equals
`A.vec (j, i)`. -/
theorem vec_fromCols_inl (A : Matrix m n R) (B : Matrix m p R) (j : n) (i : m) :
    (fromCols A B).vec (Sum.inl j, i) = A.vec (j, i) := by
  rfl

/-- Right block-column restriction of `(fromCols A B).vec` at `(Sum.inr j, i)` equals
`B.vec (j, i)`. -/
theorem vec_fromCols_inr (A : Matrix m n R) (B : Matrix m p R) (j : p) (i : m) :
    (fromCols A B).vec (Sum.inr j, i) = B.vec (j, i) := by
  rfl

/-- Curried left block-column slice of `(fromCols A B).vec` equals `A.vec`. -/
theorem vec_fromCols_inl_fun (A : Matrix m n R) (B : Matrix m p R) :
    (fun ji : n × m ↦ (fromCols A B).vec (Sum.inl ji.1, ji.2)) = A.vec := by
  rfl

/-- Curried right block-column slice of `(fromCols A B).vec` equals `B.vec`. -/
theorem vec_fromCols_inr_fun (A : Matrix m n R) (B : Matrix m p R) :
    (fun ji : p × m ↦ (fromCols A B).vec (Sum.inr ji.1, ji.2)) = B.vec := by
  rfl

/-- First block-column extraction of `unvec v` on `(n ⊕ p) × m → R`. -/
@[simp, grind =]
theorem toCols₁_unvec (v : (n ⊕ p) × m → R) :
    toCols₁ (unvec v) = unvec fun ji : n × m ↦ v (Sum.inl ji.1, ji.2) := by
  rfl

/-- Second block-column extraction of `unvec v` on `(n ⊕ p) × m → R`. -/
@[simp, grind =]
theorem toCols₂_unvec (v : (n ⊕ p) × m → R) :
    toCols₂ (unvec v) = unvec fun ji : p × m ↦ v (Sum.inr ji.1, ji.2) := by
  rfl

/-- Right matrix multiplication expressed via Kronecker vectorization over any commutative
semiring: `(Kᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ Δ.vec = (Δ * K).vec`. -/
theorem vec_mul_right_eq_kronecker [CommSemiring R] [Fintype m] [DecidableEq m] [Fintype n]
    (Δ : Matrix m n R) (K : Matrix n p R) :
    (Kᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ Δ.vec = (Δ * K).vec := by
  rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]

/-- Action of `B ⊗ₖ A` on an arbitrary vector `v : n × p → R`, expressed in matrix form via
`PaperLib.Matrix.unvec`: `(B ⊗ₖ A) *ᵥ v = (A * unvec v * Bᵀ).vec`. -/
theorem kronecker_mulVec_eq_vec_mul_unvec [CommSemiring R] [Fintype n] [Fintype p]
    (A : Matrix m p R) (B : Matrix l n R) (v : n × p → R) :
    (B ⊗ₖ A) *ᵥ v = (A * unvec v * Bᵀ).vec := by
  conv_lhs => rw [← vec_unvec v]
  exact kronecker_mulVec_vec A (unvec v) B

/-- Unvectorized action of `B ⊗ₖ A` on `v : n × p → R`:
`unvec ((B ⊗ₖ A) *ᵥ v) = A * unvec v * Bᵀ`. -/
theorem unvec_kronecker_mulVec [CommSemiring R] [Fintype n] [Fintype p]
    (A : Matrix m p R) (B : Matrix l n R) (v : n × p → R) :
    unvec ((B ⊗ₖ A) *ᵥ v) = A * unvec v * Bᵀ := by
  rw [kronecker_mulVec_eq_vec_mul_unvec, unvec_vec]

end KroneckerVecAndBlocks

/-! ### 3. Trace, invertibility, positivity, and Moore–Penrose pseudoinverse identities -/

section KroneckerAlgebraAndPinv

variable {l m n p R : Type*}

/-- Trace of a product of two Kronecker products factors into the product of traces:
`((A ⊗ₖ B) * (C ⊗ₖ D)).trace = (A * C).trace * (B * D).trace` over any commutative semiring. -/
theorem trace_kronecker_mul [CommSemiring R] [Fintype m] [Fintype n] [Fintype p] [Fintype l]
    (A : Matrix l m R) (B : Matrix n p R) (C : Matrix m l R) (D : Matrix p n R) :
    ((A ⊗ₖ B) * (C ⊗ₖ D)).trace = (A * C).trace * (B * D).trace := by
  rw [← mul_kronecker_mul, trace_kronecker]

/-- Over a commutative ring `R` with nonempty finite index types `m` and `n`, `A ⊗ₖ B` is
invertible if and only if both `A` and `B` are invertible. -/
theorem isUnit_kronecker_iff [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m] [Nonempty n]
    (A : Matrix m m R) (B : Matrix n n R) :
    IsUnit (A ⊗ₖ B) ↔ IsUnit A ∧ IsUnit B := by
  rw [isUnit_iff_isUnit_det, det_kronecker, IsUnit.mul_iff,
    isUnit_pow_iff Fintype.card_ne_zero, isUnit_pow_iff Fintype.card_ne_zero,
    ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det]

/-- Over any `RCLike` scalar field (such as `ℝ` or `ℂ`), the inverse `(A ⊗ₖ B)⁻¹`
of the Kronecker product of positive-definite matrices `A` and `B` is positive definite. -/
theorem posDef_inv_kronecker {𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) : (A ⊗ₖ B)⁻¹.PosDef :=
  (hA.kronecker hB).inv

/-- Over any `RCLike` scalar field (such as `ℝ` or `ℂ`), `A⁻¹ ⊗ₖ B⁻¹` is positive
definite whenever `A` and `B` are positive definite. -/
theorem posDef_kronecker_inv_kronecker {𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) : (A⁻¹ ⊗ₖ B⁻¹).PosDef :=
  hA.inv.kronecker hB.inv

/-- When `B : Matrix p p R` is invertible over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of `A ⊗ₖ B` equals `A.pinv ⊗ₖ B⁻¹`. -/
theorem pinv_kronecker_of_isUnit_right [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n R) {B : Matrix p p R} (hB : IsUnit B) :
    (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B⁻¹ := by
  rw [pinv_kronecker, Matrix.IsUnit.pinv_eq_inv hB]

/-- When `A : Matrix m m R` is invertible over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of `A ⊗ₖ B` equals `A⁻¹ ⊗ₖ B.pinv`. -/
theorem pinv_kronecker_of_isUnit_left [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [DecidableEq m] [Fintype n] [Fintype p]
    {A : Matrix m m R} (hA : IsUnit A) (B : Matrix n p R) :
    (A ⊗ₖ B).pinv = A⁻¹ ⊗ₖ B.pinv := by
  rw [pinv_kronecker, Matrix.IsUnit.pinv_eq_inv hA]

/-- Pseudoinverse action on a column-stacked matrix over a star-ordered field `R`:
`(B ⊗ₖ A).pinv *ᵥ V.vec = (A.pinv * V * (B.pinv)ᵀ).vec`. -/
theorem pinv_kronecker_mulVec [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p R) (B : Matrix l n R) (V : Matrix m l R) :
    (B ⊗ₖ A).pinv *ᵥ V.vec = (A.pinv * V * (B.pinv)ᵀ).vec := by
  rw [pinv_kronecker, kronecker_mulVec_vec]

end KroneckerAlgebraAndPinv

/-! ### 4. Kronecker nullspace characterization and kernel dimension -/

section KroneckerKernel

variable {l m n p R 𝕜 : Type*}

private lemma mul_col_eq_mulVec' [CommSemiring R] [Fintype p]
    (B : Matrix l p R) (M : Matrix p m R) (k : m) :
    (fun r ↦ (B * M) r k) = B *ᵥ fun i ↦ M i k := by
  ext r
  simp only [Matrix.mul_apply, mulVec, dotProduct]

private lemma mul_transpose_row_eq_mulVec' [CommSemiring R] [Fintype n]
    (M : Matrix p n R) (A : Matrix m n R) (j : p) :
    (fun i ↦ (M * Aᵀ) j i) = A *ᵥ fun i ↦ M j i := by
  ext i
  simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, mul_comm]

/-- Over any commutative ring `R`, when `B : Matrix l p R` has injective `mulVec`,
`(A ⊗ₖ B) *ᵥ v = 0` holds if and only if `unvec v * Aᵀ = 0`. -/
theorem kronecker_mulVec_eq_zero_iff_unvec_mul_transpose [CommRing R] [Fintype n] [Fintype p]
    {A : Matrix m n R} {B : Matrix l p R} (hB : Function.Injective B.mulVec) (v : n × p → R) :
    (A ⊗ₖ B) *ᵥ v = 0 ↔ unvec v * Aᵀ = 0 := by
  have hv : v = (unvec v).vec := (vec_unvec v).symm
  conv_lhs => rw [hv, kronecker_mulVec_vec B (unvec v) A, vec_eq_zero_iff, Matrix.mul_assoc]
  constructor
  · intro hBM
    ext j k
    have hk : B *ᵥ (fun i ↦ (unvec v * Aᵀ) i k) = 0 := by
      rw [← mul_col_eq_mulVec' B (unvec v * Aᵀ) k, hBM]
      rfl
    exact congrFun (hB (hk.trans (mulVec_zero B).symm)) j
  · intro hM
    rw [hM, Matrix.mul_zero]

/-- Over any commutative ring `R`, when `B : Matrix l p R` has injective `mulVec` (in particular
when `B` is invertible), `(A ⊗ₖ B) *ᵥ v = 0` holds if and only if `A` annihilates every slice
`fun i ↦ v (i, j)` indexed by `j : p`. -/
theorem kronecker_mulVec_eq_zero_iff_of_mulVec_injective [CommRing R] [Fintype n] [Fintype p]
    {A : Matrix m n R} {B : Matrix l p R} (hB : Function.Injective B.mulVec) (v : n × p → R) :
    (A ⊗ₖ B) *ᵥ v = 0 ↔ ∀ j : p, A *ᵥ (fun i ↦ v (i, j)) = 0 := by
  rw [kronecker_mulVec_eq_zero_iff_unvec_mul_transpose hB v]
  constructor
  · intro hM j
    have hj : (fun i ↦ (unvec v * Aᵀ) j i) = A *ᵥ fun i ↦ v (i, j) := by
      simpa only [unvec_apply] using mul_transpose_row_eq_mulVec' (unvec v) A j
    rw [← hj, hM]
    rfl
  · intro hA
    ext j i
    have hj : (fun i ↦ (unvec v * Aᵀ) j i) = A *ᵥ fun i ↦ v (i, j) := by
      simpa only [unvec_apply] using mul_transpose_row_eq_mulVec' (unvec v) A j
    exact congrFun (hj.trans (hA j)) i

/-- Over any commutative ring `R`, when `B : Matrix p p R` is invertible (`IsUnit B`),
`(A ⊗ₖ B) *ᵥ v = 0` holds if and only if `A` annihilates every slice `fun i ↦ v (i, j)` for
`j : p`. -/
theorem kronecker_mulVec_eq_zero_iff_of_isUnit [CommRing R] [Fintype n] [Fintype p] [DecidableEq p]
    {A : Matrix m n R} {B : Matrix p p R} (hB : IsUnit B) (v : n × p → R) :
    (A ⊗ₖ B) *ᵥ v = 0 ↔ ∀ j : p, A *ᵥ (fun i ↦ v (i, j)) = 0 :=
  kronecker_mulVec_eq_zero_iff_of_mulVec_injective (mulVec_injective_of_isUnit hB) v

/-- Over any commutative ring `R`, when `A : Matrix m m R` is invertible (`IsUnit A`),
`(A ⊗ₖ B) *ᵥ v = 0` holds if and only if `B` annihilates every column `fun j ↦ v (i, j)` for
`i : m`. -/
theorem kronecker_mulVec_eq_zero_iff_of_isUnit_left [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype p] {A : Matrix m m R} (hA : IsUnit A) {B : Matrix l p R} (v : m × p → R) :
    (A ⊗ₖ B) *ᵥ v = 0 ↔ ∀ i : m, B *ᵥ (fun j ↦ v (i, j)) = 0 := by
  have hAinj : Function.Injective A.mulVec := mulVec_injective_of_isUnit hA
  have hv : v = (unvec v).vec := (vec_unvec v).symm
  conv_lhs => rw [hv, kronecker_mulVec_vec B (unvec v) A, vec_eq_zero_iff]
  constructor
  · intro hAB i
    ext k
    have hzero : (fun j ↦ (B * unvec v) k j) = 0 := by
      apply hAinj
      rw [mulVec_zero]
      ext r
      have hk := congrFun (congrFun hAB k) r
      simpa only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, mul_comm,
        Matrix.zero_apply, Pi.zero_apply] using hk
    have hcol : (B *ᵥ fun j ↦ v (i, j)) k = (B * unvec v) k i := by
      simpa only [unvec_apply] using (congrFun (mul_col_eq_mulVec' B (unvec v) i) k).symm
    rw [hcol, congrFun hzero i]
    rfl
  · intro hB
    have hBU : B * unvec v = 0 := by
      ext k i
      have hcol : (B * unvec v) k i = (B *ᵥ fun j ↦ v (i, j)) k := by
        simpa only [unvec_apply] using congrFun (mul_col_eq_mulVec' B (unvec v) i) k
      rw [hcol, congrFun (hB i) k]
      rfl
    rw [hBU, Matrix.zero_mul]

/-- Linear equivalence identifying `LinearMap.ker (A ⊗ₖ B).mulVecLin` with
`p → LinearMap.ker A.mulVecLin` over a commutative ring `R` whenever `B : Matrix p p R` is
invertible (`IsUnit B`). -/
def kerKroneckerMulVecLinEquiv [CommRing R] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n R) {B : Matrix p p R} (hB : IsUnit B) :
    LinearMap.ker (A ⊗ₖ B).mulVecLin ≃ₗ[R] (p → LinearMap.ker A.mulVecLin) where
  toFun v j :=
    ⟨fun i ↦ v.1 (i, j), (kronecker_mulVec_eq_zero_iff_of_isUnit hB v.1).mp v.2 j⟩
  invFun w :=
    ⟨fun ij ↦ (w ij.2).1 ij.1,
      (kronecker_mulVec_eq_zero_iff_of_isUnit hB _).mpr fun j ↦ (w j).2⟩
  left_inv v := by
    ext ⟨i, j⟩
    rfl
  right_inv w := by
    ext j i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `PaperLib.Matrix.kerKroneckerMulVecLinEquiv`. -/
theorem kerKroneckerMulVecLinEquiv_def [CommRing R] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n R) {B : Matrix p p R} (hB : IsUnit B) :
    kerKroneckerMulVecLinEquiv A hB =
      { toFun := fun v j ↦
          ⟨fun i ↦ v.1 (i, j), (kronecker_mulVec_eq_zero_iff_of_isUnit hB v.1).mp v.2 j⟩,
        invFun := fun w ↦
          ⟨fun ij ↦ (w ij.2).1 ij.1,
            (kronecker_mulVec_eq_zero_iff_of_isUnit hB _).mpr fun j ↦ (w j).2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl

/-- Forward evaluation of `PaperLib.Matrix.kerKroneckerMulVecLinEquiv`. -/
@[simp, grind =]
theorem kerKroneckerMulVecLinEquiv_apply [CommRing R] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n R) {B : Matrix p p R} (hB : IsUnit B)
    (v : LinearMap.ker (A ⊗ₖ B).mulVecLin) (j : p) (i : n) :
    (kerKroneckerMulVecLinEquiv A hB v j).1 i = v.1 (i, j) := by
  rfl

/-- Inverse evaluation of `PaperLib.Matrix.kerKroneckerMulVecLinEquiv`. -/
@[simp, grind =]
theorem kerKroneckerMulVecLinEquiv_symm_apply [CommRing R] [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix m n R) {B : Matrix p p R} (hB : IsUnit B)
    (w : p → LinearMap.ker A.mulVecLin) (ij : n × p) :
    ((kerKroneckerMulVecLinEquiv A hB).symm w).1 ij = (w ij.2).1 ij.1 := by
  rfl

/-- Linear equivalence identifying `LinearMap.ker (A ⊗ₖ B).mulVecLin` with
`m → LinearMap.ker B.mulVecLin` over a commutative ring `R` whenever `A : Matrix m m R` is
invertible (`IsUnit A`). -/
def kerKroneckerMulVecLinEquivLeft [CommRing R] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix m m R} (hA : IsUnit A) (B : Matrix l p R) :
    LinearMap.ker (A ⊗ₖ B).mulVecLin ≃ₗ[R] (m → LinearMap.ker B.mulVecLin) where
  toFun v i :=
    ⟨fun j ↦ v.1 (i, j), (kronecker_mulVec_eq_zero_iff_of_isUnit_left hA v.1).mp v.2 i⟩
  invFun w :=
    ⟨fun ij ↦ (w ij.1).1 ij.2,
      (kronecker_mulVec_eq_zero_iff_of_isUnit_left hA _).mpr fun i ↦ (w i).2⟩
  left_inv v := by
    ext ⟨i, j⟩
    rfl
  right_inv w := by
    ext i j
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `PaperLib.Matrix.kerKroneckerMulVecLinEquivLeft`. -/
theorem kerKroneckerMulVecLinEquivLeft_def [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype p] {A : Matrix m m R} (hA : IsUnit A) (B : Matrix l p R) :
    kerKroneckerMulVecLinEquivLeft hA B =
      { toFun := fun v i ↦
          ⟨fun j ↦ v.1 (i, j), (kronecker_mulVec_eq_zero_iff_of_isUnit_left hA v.1).mp v.2 i⟩,
        invFun := fun w ↦
          ⟨fun ij ↦ (w ij.1).1 ij.2,
            (kronecker_mulVec_eq_zero_iff_of_isUnit_left hA _).mpr fun i ↦ (w i).2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl

/-- Forward evaluation of `PaperLib.Matrix.kerKroneckerMulVecLinEquivLeft`. -/
@[simp, grind =]
theorem kerKroneckerMulVecLinEquivLeft_apply [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype p] {A : Matrix m m R} (hA : IsUnit A) (B : Matrix l p R)
    (v : LinearMap.ker (A ⊗ₖ B).mulVecLin) (i : m) (j : p) :
    (kerKroneckerMulVecLinEquivLeft hA B v i).1 j = v.1 (i, j) := by
  rfl

/-- Inverse evaluation of `PaperLib.Matrix.kerKroneckerMulVecLinEquivLeft`. -/
@[simp, grind =]
theorem kerKroneckerMulVecLinEquivLeft_symm_apply [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype p] {A : Matrix m m R} (hA : IsUnit A) (B : Matrix l p R)
    (w : m → LinearMap.ker B.mulVecLin) (ij : m × p) :
    ((kerKroneckerMulVecLinEquivLeft hA B).symm w).1 ij = (w ij.1).1 ij.2 := by
  rfl

/-- Over any field `𝕜`, when `B : Matrix p p 𝕜` is invertible (`IsUnit B`), the nullity of
`A ⊗ₖ B` equals `Fintype.card p * Module.finrank 𝕜 (LinearMap.ker A.mulVecLin)`. -/
theorem finrank_ker_kronecker_mulVecLin [Field 𝕜] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n 𝕜) {B : Matrix p p 𝕜} (hB : IsUnit B) :
    Module.finrank 𝕜 (LinearMap.ker (A ⊗ₖ B).mulVecLin) =
      Fintype.card p * Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) := by
  rw [(kerKroneckerMulVecLinEquiv A hB).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Over any field `𝕜`, when `A : Matrix m m 𝕜` is invertible (`IsUnit A`), the nullity of
`A ⊗ₖ B` equals `Fintype.card m * Module.finrank 𝕜 (LinearMap.ker B.mulVecLin)`. -/
theorem finrank_ker_kronecker_mulVecLin_left [Field 𝕜] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix m m 𝕜} (hA : IsUnit A) (B : Matrix l p 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (A ⊗ₖ B).mulVecLin) =
      Fintype.card m * Module.finrank 𝕜 (LinearMap.ker B.mulVecLin) := by
  rw [(kerKroneckerMulVecLinEquivLeft hA B).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

end KroneckerKernel

/-! ### 5. Non-diagonal `Fin 2` examples -/

section Examples

private def witnessUpperShear : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![0, 1]]

private def witnessRankOneUpper : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![0, 0]]

private def witnessSymmPosDef : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ), 1], ![1, 2]]

private def witnessSymmPosDefAlt : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ), 1], ![1, 2]]

private lemma witnessUpperShear_isUnit : IsUnit witnessUpperShear := by
  rw [isUnit_iff_isUnit_det]
  have hdet : witnessUpperShear.det = 1 := by
    simp [witnessUpperShear, Matrix.det_fin_two]
  rw [hdet]
  exact isUnit_one

private lemma witnessRankOneUpper_pinv_eq :
    witnessRankOneUpper.pinv = Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  have hAA : witnessRankOneUpper *
      (Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0]]) =
      Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRankOneUpper, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hGA : (Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 2, 0]]) *
      witnessRankOneUpper =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRankOneUpper, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRankOneUpper, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hGA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  · rw [hAA]
    refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
  · rw [hGA]
    refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp

private lemma finTwo_sumSq_pos {k : ℝ} (hk : 0 < k) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < (x 0 + x 1) ^ 2 + k * (x 0) ^ 2 + (x 1) ^ 2 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hsq : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1
  · have hpos : 0 < k * (x 0) ^ 2 := mul_pos hk (sq_pos_of_ne_zero h0)
    have hnn : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    linarith
  · have hpos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
    have hnn : 0 ≤ k * (x 0) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
    linarith

private lemma witnessSymmPosDef_posDef : witnessSymmPosDef.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessSymmPosDef]
  · have hsum : star x ⬝ᵥ (witnessSymmPosDef *ᵥ x) =
        (x 0 + x 1) ^ 2 + 1 * (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
        witnessSymmPosDef, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsum]
    exact finTwo_sumSq_pos one_pos hx

private lemma witnessSymmPosDefAlt_posDef : witnessSymmPosDefAlt.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessSymmPosDefAlt]
  · have hsum : star x ⬝ᵥ (witnessSymmPosDefAlt *ᵥ x) =
        (x 0 + x 1) ^ 2 + 2 * (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
        witnessSymmPosDefAlt, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsum]
    exact finTwo_sumSq_pos two_pos hx

private lemma finrank_ker_witnessRankOneUpper :
    Module.finrank ℝ (LinearMap.ker witnessRankOneUpper.mulVecLin) = 1 := by
  let e : LinearMap.ker witnessRankOneUpper.mulVecLin ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1 0
      invFun := fun c ↦ ⟨![c, -c], by
        ext i
        fin_cases i <;> simp [witnessRankOneUpper, mulVec, dotProduct, Fin.sum_univ_two]⟩
      left_inv := fun v ↦ by
        have hv0 : (witnessRankOneUpper *ᵥ v.1) 0 = 0 := congrFun v.2 0
        simp only [witnessRankOneUpper, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hv0
        ext i
        fin_cases i
        · rfl
        · change -v.1 0 = v.1 1
          linarith
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

-- Positive non-diagonal example on `Fin 2` over `ℝ`: for the non-commuting upper-triangular
-- matrices `A = !![1, 1; 0, 0]` and `B = !![1, 1; 0, 1]` and the symmetric positive-definite
-- matrices `S₁ = !![2, 1; 1, 2]` and `S₂ = !![3, 1; 1, 2]`, we have `A * B ≠ B * A`,
-- `(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B⁻¹`, `(A ⊗ₖ B).pinv (0, 0) (0, 0) = 1 / 2`, and
-- `(S₁ ⊗ₖ S₂)⁻¹.PosDef`.
example :
    ∃ (A B S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ),
      A * B ≠ B * A ∧ IsUnit B ∧ S₁.PosDef ∧ S₂.PosDef ∧
        (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B⁻¹ ∧
        (A ⊗ₖ B).pinv (0, 0) (0, 0) = 1 / 2 ∧
        (S₁ ⊗ₖ S₂)⁻¹.PosDef := by
  refine ⟨witnessRankOneUpper, witnessUpperShear, witnessSymmPosDef, witnessSymmPosDefAlt, ?_,
    witnessUpperShear_isUnit, witnessSymmPosDef_posDef, witnessSymmPosDefAlt_posDef,
    pinv_kronecker_of_isUnit_right witnessRankOneUpper witnessUpperShear_isUnit, ?_,
    posDef_inv_kronecker witnessSymmPosDef_posDef witnessSymmPosDefAlt_posDef⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [witnessRankOneUpper, witnessUpperShear, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [pinv_kronecker_of_isUnit_right witnessRankOneUpper witnessUpperShear_isUnit,
      kronecker_apply, witnessRankOneUpper_pinv_eq]
    have hBinv : witnessUpperShear⁻¹ = Matrix.of ![![(1 : ℝ), -1], ![0, 1]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessUpperShear, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hBinv]
    simp

private def witnessKerNullVec (c : Fin 3 → ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => -(c 0 + c 1 + c 2)
  | (0, 1) => c 0
  | (1, 0) => c 1
  | (1, 1) => c 2

private lemma witnessRankOneUpper_kronecker_mulVec (c : Fin 3 → ℝ) :
    (witnessRankOneUpper ⊗ₖ witnessRankOneUpper) *ᵥ witnessKerNullVec c = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [mulVec, dotProduct, witnessRankOneUpper, witnessKerNullVec,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

-- Positive and negative kernel-dimension examples on `Fin 2` over `ℝ`:
-- 1. When `A = !![1, 1; 0, 0]` (nullity `1`) and `B = !![1, 1; 0, 1]` (invertible,
--    `A * B ≠ B * A`), `Module.finrank ℝ (LinearMap.ker (A ⊗ₖ B).mulVecLin) = 2 * 1 = 2`.
-- 2. When `B` is singular (`B = A`), `¬ IsUnit B` and the nullity formula
--    `Fintype.card (Fin 2) * Module.finrank ℝ (LinearMap.ker A.mulVecLin)` fails because
--    `Module.finrank ℝ (LinearMap.ker (A ⊗ₖ A).mulVecLin) = 3 ≠ 2`.
example :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A * B ≠ B * A ∧ IsUnit B ∧
        Module.finrank ℝ (LinearMap.ker (A ⊗ₖ B).mulVecLin) = 2) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsUnit B ∧
        Module.finrank ℝ (LinearMap.ker (A ⊗ₖ B).mulVecLin) ≠
          Fintype.card (Fin 2) * Module.finrank ℝ (LinearMap.ker A.mulVecLin)) := by
  refine ⟨⟨witnessRankOneUpper, witnessUpperShear, ?_, witnessUpperShear_isUnit, ?_⟩,
    ⟨witnessRankOneUpper, witnessRankOneUpper, ?_, ?_⟩⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [witnessRankOneUpper, witnessUpperShear, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [finrank_ker_kronecker_mulVecLin witnessRankOneUpper witnessUpperShear_isUnit,
      finrank_ker_witnessRankOneUpper, Fintype.card_fin]
  · intro hunit
    have hdet : IsUnit witnessRankOneUpper.det := (isUnit_iff_isUnit_det _).mp hunit
    have hzero : witnessRankOneUpper.det = 0 := by
      simp [witnessRankOneUpper, Matrix.det_fin_two]
    rw [hzero] at hdet
    exact not_isUnit_zero hdet
  · rw [finrank_ker_witnessRankOneUpper, Fintype.card_fin]
    have hker : Module.finrank ℝ
        (LinearMap.ker (witnessRankOneUpper ⊗ₖ witnessRankOneUpper).mulVecLin) = 3 := by
      let e : LinearMap.ker (witnessRankOneUpper ⊗ₖ witnessRankOneUpper).mulVecLin ≃ₗ[ℝ]
          (Fin 3 → ℝ) :=
        { toFun := fun v ↦ ![v.1 (0, 1), v.1 (1, 0), v.1 (1, 1)]
          invFun := fun c ↦ ⟨witnessKerNullVec c, witnessRankOneUpper_kronecker_mulVec c⟩
          left_inv := fun v ↦ by
            have hv00 : ((witnessRankOneUpper ⊗ₖ witnessRankOneUpper) *ᵥ v.1) (0, 0) = 0 :=
              congrFun v.2 (0, 0)
            simp only [mulVec, dotProduct, kronecker_apply, witnessRankOneUpper, of_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              one_mul] at hv00
            ext ⟨i, j⟩
            fin_cases i <;> fin_cases j
            · change -(v.1 (0, 1) + v.1 (1, 0) + v.1 (1, 1)) = v.1 (0, 0)
              linarith
            · rfl
            · rfl
            · rfl
          right_inv := fun c ↦ by
            ext k
            fin_cases k <;> rfl
          map_add' := fun _ _ ↦ by
            ext k
            fin_cases k <;> rfl
          map_smul' := fun _ _ ↦ by
            ext k
            fin_cases k <;> rfl }
      rw [e.finrank_eq, Module.finrank_fin_fun]
    omega

end Examples

end PaperLib.Matrix
