/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Split-Complex Matrix Representation `[A, B]` and Star-Algebra Structure

This module constructs the canonical `[A, B]` representation of rectangular and square matrices
over the split-complex numbers `SplitComplex R = QuadraticAlgebra R 1 0` for any commutative ring
`R` in which `2` is invertible (`[Invertible (2 : R)]`):

1. **Rectangular split-complex pair representation**:
   `SplitComplex.matrixPair A B` defines `[A, B] = A • ePlus + Bᵀ • eMinus`, i.e., entrywise
   `A i j • ePlus + B j i • eMinus`, with component extraction `firstComponent M` and
   `secondComponent M` bundled into `SplitComplex.matrixPairEquiv`.
2. **Square star-algebra isomorphism**:
   On square matrices `Matrix n n (SplitComplex R)`, `[A, B]` satisfies:
   - `[A, B] + [C, D] = [A + C, B + D]`,
   - `[A, B] * [C, D] = [A * C, D * B]`,
   - `[A, B]ᴴ = [B, A]`.
   Hence `SplitComplex.matrixSquareAlgEquiv` is an `R`-algebra isomorphism
   `Matrix n n (SplitComplex R) ≃ₐ[R] Matrix n n R × (Matrix n n R)ᵐᵒᵖ`, and `[A, B]` is
   Hermitian iff `A = B`, unitary iff `A * B = 1 ∧ B * A = 1` (equivalently `IsUnit A ∧ B = A⁻¹`),
   invertible iff both `A` and `B` are invertible, real/base iff `B = Aᵀ`, lower/upper triangular
   iff `(A.IsLowerTriangular ∧ B.IsUpperTriangular)` and
   `(A.IsUpperTriangular ∧ B.IsLowerTriangular)`, and diagonal iff both `A` and `B` are diagonal.

## Main declarations

* `SplitComplex.matrixPair`, `SplitComplex.matrixPair_def`, `SplitComplex.matrixPair_apply`,
  `SplitComplex.firstComponent`, `SplitComplex.secondComponent`,
  `SplitComplex.matrixPair_first_second`, `SplitComplex.firstComponent_matrixPair`,
  `SplitComplex.secondComponent_matrixPair`, `SplitComplex.matrixPairEquiv`: rectangular pair
  representation `[A, B]` and component extraction.
* `SplitComplex.matrixPair_zero`, `SplitComplex.matrixPair_one`, `SplitComplex.matrixPair_add`,
  `SplitComplex.matrixPair_neg`, `SplitComplex.matrixPair_sub`, `SplitComplex.matrixPair_smul`,
  `SplitComplex.matrixPair_mul`, `SplitComplex.matrixPair_conjTranspose`,
  `SplitComplex.matrixPair_transpose`: arithmetic and involution identities for `[A, B]`.
* `SplitComplex.matrixSquareAlgEquiv`, `SplitComplex.isHermitian_matrixPair_iff`,
  `SplitComplex.mem_unitaryGroup_matrixPair_iff`, `SplitComplex.isUnit_matrixPair_iff`,
  `SplitComplex.im_matrixPair_eq_zero_iff`, `SplitComplex.isLowerTriangular_matrixPair_iff`,
  `SplitComplex.isUpperTriangular_matrixPair_iff`, `SplitComplex.isDiag_matrixPair_iff`:
  star-algebra isomorphism onto `Matrix n n R × (Matrix n n R)ᵐᵒᵖ` and matrix-class
  characterizations.
-/

@[expose] public section

namespace SplitComplex

open scoped Matrix QuadraticAlgebra

section Components

variable {m n R : Type*} [CommRing R]

/-- First component extracted from a split-complex matrix `M`: `(M i j).re + (M i j).im`. -/
def firstComponent (M : Matrix m n (SplitComplex R)) : Matrix m n R :=
  M.map fun z ↦ z.re + z.im

/-- Second component extracted from a split-complex matrix `M`: `((Mᵀ i j).re - (Mᵀ i j).im)`. -/
def secondComponent (M : Matrix m n (SplitComplex R)) : Matrix n m R :=
  Mᵀ.map fun z ↦ z.re - z.im

/-- Definitional expansion of `SplitComplex.firstComponent`. -/
theorem firstComponent_def (M : Matrix m n (SplitComplex R)) :
    firstComponent M = M.map fun z ↦ z.re + z.im :=
  rfl

/-- Definitional expansion of `SplitComplex.secondComponent`. -/
theorem secondComponent_def (M : Matrix m n (SplitComplex R)) :
    secondComponent M = Mᵀ.map fun z ↦ z.re - z.im :=
  rfl

/-- Entrywise formula for `SplitComplex.firstComponent`. -/
@[simp, grind =]
theorem firstComponent_apply (M : Matrix m n (SplitComplex R)) (i : m) (j : n) :
    firstComponent M i j = (M i j).re + (M i j).im :=
  rfl

/-- Entrywise formula for `SplitComplex.secondComponent`. -/
@[simp, grind =]
theorem secondComponent_apply (M : Matrix m n (SplitComplex R)) (j : n) (i : m) :
    secondComponent M j i = (M i j).re - (M i j).im :=
  rfl

end Components

section Rect

variable {m n R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The `[A, B]` split-complex matrix representation of a pair `A : Matrix m n R` and
`B : Matrix n m R`, defined entrywise by
`[A, B] i j = A i j • ePlus + B j i • eMinus`. -/
def matrixPair (A : Matrix m n R) (B : Matrix n m R) : Matrix m n (SplitComplex R) :=
  Matrix.of fun i j ↦ A i j • (ePlus : SplitComplex R) + B j i • (eMinus : SplitComplex R)

/-- Definitional expansion of `SplitComplex.matrixPair`. -/
theorem matrixPair_def (A : Matrix m n R) (B : Matrix n m R) :
    matrixPair A B =
      Matrix.of fun i j ↦ A i j • (ePlus : SplitComplex R) + B j i • (eMinus : SplitComplex R) :=
  rfl

/-- Entrywise evaluation of `SplitComplex.matrixPair A B`. -/
@[simp, grind =]
theorem matrixPair_apply (A : Matrix m n R) (B : Matrix n m R) (i : m) (j : n) :
    matrixPair A B i j = A i j • (ePlus : SplitComplex R) + B j i • (eMinus : SplitComplex R) :=
  rfl

/-- Null-coordinate image of `matrixPair A B i j` is `(B j i, A i j)`. -/
theorem toNullCoordsAlgEquiv_matrixPair_apply (A : Matrix m n R) (B : Matrix n m R) (i : m)
    (j : n) :
    toNullCoordsAlgEquiv (matrixPair A B i j) = (B j i, A i j) := by
  rw [matrixPair_apply, add_comm]
  exact toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus (B j i) (A i j)

/-- Real coordinate of `matrixPair A B i j`. -/
theorem re_matrixPair_apply (A : Matrix m n R) (B : Matrix n m R) (i : m) (j : n) :
    (matrixPair A B i j).re = ⅟(2 : R) * (A i j + B j i) := by
  have h := congrArg (toNullCoordsAlgEquiv (R := R)).symm
    (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
  rw [AlgEquiv.symm_apply_apply, toNullCoordsAlgEquiv_symm_apply] at h
  simpa using congrArg QuadraticAlgebra.re h

/-- Split-imaginary coordinate of `matrixPair A B i j`. -/
theorem im_matrixPair_apply (A : Matrix m n R) (B : Matrix n m R) (i : m) (j : n) :
    (matrixPair A B i j).im = ⅟(2 : R) * (A i j - B j i) := by
  have h := congrArg (toNullCoordsAlgEquiv (R := R)).symm
    (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
  rw [AlgEquiv.symm_apply_apply, toNullCoordsAlgEquiv_symm_apply] at h
  simpa using congrArg QuadraticAlgebra.im h

/-- Extracting the first component of `matrixPair A B` recovers `A`. -/
@[simp]
theorem firstComponent_matrixPair (A : Matrix m n R) (B : Matrix n m R) :
    firstComponent (matrixPair A B) = A := by
  ext i j
  have h := congrArg Prod.snd (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
  simpa [toNullCoordsAlgEquiv_apply, firstComponent_apply] using h

/-- Extracting the second component of `matrixPair A B` recovers `B`. -/
@[simp]
theorem secondComponent_matrixPair (A : Matrix m n R) (B : Matrix n m R) :
    secondComponent (matrixPair A B) = B := by
  ext j i
  have h := congrArg Prod.fst (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
  simpa [toNullCoordsAlgEquiv_apply, secondComponent_apply] using h

/-- Every split-complex matrix `M` decomposes uniquely as
`[firstComponent M, secondComponent M]`. -/
@[simp]
theorem matrixPair_first_second (M : Matrix m n (SplitComplex R)) :
    matrixPair (firstComponent M) (secondComponent M) = M := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  rw [toNullCoordsAlgEquiv_matrixPair_apply]
  ext <;> simp [toNullCoordsAlgEquiv_apply]

/-- Injectivity characterization of `SplitComplex.matrixPair`: `[A, B] = [C, D]` iff `A = C` and
`B = D`. -/
theorem matrixPair_inj {A C : Matrix m n R} {B D : Matrix n m R} :
    matrixPair A B = matrixPair C D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrArg firstComponent h
    · simpa using congrArg secondComponent h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equivalence between `Matrix m n (SplitComplex R)` and `Matrix m n R × Matrix n m R`. -/
@[simps]
def matrixPairEquiv : Matrix m n (SplitComplex R) ≃ Matrix m n R × Matrix n m R where
  toFun M := (firstComponent M, secondComponent M)
  invFun p := matrixPair p.1 p.2
  left_inv M := matrixPair_first_second M
  right_inv p := Prod.ext (firstComponent_matrixPair p.1 p.2) (secondComponent_matrixPair p.1 p.2)

/-- Zero matrix in `[A, B]` coordinates is `[0, 0]`. -/
@[simp]
theorem matrixPair_zero : matrixPair (0 : Matrix m n R) (0 : Matrix n m R) = 0 := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp

/-- Addition in `[A, B]` coordinates adds components: `[A, B] + [C, D] = [A + C, B + D]`. -/
@[simp]
theorem matrixPair_add (A C : Matrix m n R) (B D : Matrix n m R) :
    matrixPair A B + matrixPair C D = matrixPair (A + C) (B + D) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp
  constructor <;> ring

/-- Negation in `[A, B]` coordinates negates components: `-[A, B] = [-A, -B]`. -/
@[simp]
theorem matrixPair_neg (A : Matrix m n R) (B : Matrix n m R) :
    -matrixPair A B = matrixPair (-A) (-B) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp
  ring

/-- Subtraction in `[A, B]` coordinates subtracts components: `[A, B] - [C, D] = [A - C, B - D]`. -/
@[simp]
theorem matrixPair_sub (A C : Matrix m n R) (B D : Matrix n m R) :
    matrixPair A B - matrixPair C D = matrixPair (A - C) (B - D) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp
  constructor <;> ring

/-- Scalar multiplication by `r : R` on `[A, B]` acts on both components:
`r • [A, B] = [r • A, r • B]`. -/
@[simp]
theorem matrixPair_smul (r : R) (A : Matrix m n R) (B : Matrix n m R) :
    r • matrixPair A B = matrixPair (r • A) (r • B) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp only [Matrix.smul_apply, toNullCoordsAlgEquiv_matrixPair_apply, smul_eq_mul, map_smul,
    Prod.smul_mk]

/-- Conjugate transpose of `[A, B]` swaps the two components: `[A, B]ᴴ = [B, A]`. -/
@[simp]
theorem matrixPair_conjTranspose (A : Matrix m n R) (B : Matrix n m R) :
    (matrixPair A B)ᴴ = matrixPair B A := by
  refine Matrix.ext fun j i ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  rw [Matrix.conjTranspose_apply, toNullCoordsAlgEquiv_matrixPair_apply, toNullCoordsAlgEquiv_star,
    toNullCoordsAlgEquiv_matrixPair_apply, Prod.swap_prod_mk]

/-- Transpose of `[A, B]` transposes both components: `[A, B]ᵀ = [Aᵀ, Bᵀ]`. -/
@[simp]
theorem matrixPair_transpose (A : Matrix m n R) (B : Matrix n m R) :
    (matrixPair A B)ᵀ = matrixPair Aᵀ Bᵀ := by
  refine Matrix.ext fun j i ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  simp

/-- Componentwise characterization of real/base matrices `M = M.map (algebraMap R _)`: a matrix
`[A, B]` has all split-imaginary coordinates zero if and only if `B = Aᵀ`. -/
theorem im_matrixPair_eq_zero_iff (A : Matrix m n R) (B : Matrix n m R) :
    (∀ i j, (matrixPair A B i j).im = 0) ↔ B = Aᵀ := by
  constructor
  · intro him
    ext j i
    have h0 := him i j
    rw [im_matrixPair_apply] at h0
    have h2 : A i j - B j i = 0 := by
      have hmul := congrArg (2 * ·) h0
      rw [mul_zero, ← mul_assoc, mul_invOf_self, one_mul] at hmul
      exact hmul
    exact (sub_eq_zero.mp h2).symm
  · rintro rfl i j
    rw [im_matrixPair_apply, Matrix.transpose_apply, sub_self, mul_zero]

/-- A matrix `[A, B]` equals `Matrix.map A (algebraMap R _)` iff `B = Aᵀ`. -/
theorem matrixPair_eq_map_iff (A : Matrix m n R) (B : Matrix n m R) :
    matrixPair A B = A.map (algebraMap R (SplitComplex R)) ↔ B = Aᵀ := by
  rw [← im_matrixPair_eq_zero_iff A B]
  constructor
  · intro h i j
    have hij := congrArg QuadraticAlgebra.im (congrFun (congrFun h i) j)
    simpa [Matrix.map_apply] using hij
  · intro him
    ext i j
    · have hsub := him i j
      rw [im_matrixPair_apply] at hsub
      have h2 : A i j - B j i = 0 := by
        have hmul := congrArg (2 * ·) hsub
        rw [mul_zero, ← mul_assoc, mul_invOf_self, one_mul] at hmul
        exact hmul
      have hB : B j i = A i j := (sub_eq_zero.mp h2).symm
      rw [Matrix.map_apply, re_matrixPair_apply, hB, ← two_mul, ← mul_assoc, invOf_mul_self,
        one_mul]
      rfl
    · rw [Matrix.map_apply, him i j]
      rfl

end Rect

section Mul

variable {m k n R : Type*} [CommRing R] [Invertible (2 : R)] [Fintype k]

/-- Matrix multiplication in `[A, B]` coordinates reverses the second component:
`[A, B] * [C, D] = [A * C, D * B]`. -/
@[simp]
theorem matrixPair_mul (A : Matrix m k R) (B : Matrix k m R)
    (C : Matrix k n R) (D : Matrix n k R) :
    matrixPair A B * matrixPair C D = matrixPair (A * C) (D * B) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  rw [toNullCoordsAlgEquiv_matrixPair_apply, Matrix.mul_apply, map_sum]
  simp only [map_mul, toNullCoordsAlgEquiv_matrixPair_apply, Prod.mk_mul_mk]
  ext
  · simp only [Prod.fst_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  · simp only [Prod.snd_sum, Matrix.mul_apply]

end Mul

section Square

variable {n R : Type*} [DecidableEq n] [CommRing R] [Invertible (2 : R)]

/-- Identity matrix in `[A, B]` coordinates is `[1, 1]`. -/
@[simp]
theorem matrixPair_one : matrixPair (1 : Matrix n n R) (1 : Matrix n n R) = 1 := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

variable [Fintype n]

/-- Unital `R`-algebra isomorphism
`Matrix n n (SplitComplex R) ≃ₐ[R] Matrix n n R × (Matrix n n R)ᵐᵒᵖ`
sending `[A, B]` to `(A, MulOpposite.op B)`. -/
def matrixSquareAlgEquiv :
    Matrix n n (SplitComplex R) ≃ₐ[R] Matrix n n R × (Matrix n n R)ᵐᵒᵖ where
  toFun M := (firstComponent M, MulOpposite.op (secondComponent M))
  invFun p := matrixPair p.1 p.2.unop
  left_inv M := matrixPair_first_second M
  right_inv p := Prod.ext (firstComponent_matrixPair p.1 p.2.unop)
    (congrArg MulOpposite.op (secondComponent_matrixPair p.1 p.2.unop))
  map_mul' M₁ M₂ := by
    have hM := matrixPair_mul (firstComponent M₁) (secondComponent M₁)
      (firstComponent M₂) (secondComponent M₂)
    rw [matrixPair_first_second M₁, matrixPair_first_second M₂] at hM
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (MulOpposite.unop_injective (Matrix.ext fun i j ↦ ?_))
    · change firstComponent (M₁ * M₂) i j = (firstComponent M₁ * firstComponent M₂) i j
      rw [hM, firstComponent_matrixPair]
    · change secondComponent (M₁ * M₂) i j = (secondComponent M₂ * secondComponent M₁) i j
      rw [hM, secondComponent_matrixPair]
  map_add' M₁ M₂ := by
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (MulOpposite.unop_injective (Matrix.ext fun i j ↦ ?_))
    · simp [firstComponent_apply]; ring
    · change secondComponent (M₁ + M₂) i j = secondComponent M₁ i j + secondComponent M₂ i j
      simp [secondComponent_apply]; ring
  commutes' r := by
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (MulOpposite.unop_injective (Matrix.ext fun i j ↦ ?_))
    · change firstComponent (algebraMap R (Matrix n n (SplitComplex R)) r) i j =
        (algebraMap R (Matrix n n R) r) i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, hij]
    · change secondComponent (algebraMap R (Matrix n n (SplitComplex R)) r) i j =
        (algebraMap R (Matrix n n R) r) i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, hij, Ne.symm hij]

/-- Definitional formula for `SplitComplex.matrixSquareAlgEquiv`. -/
theorem matrixSquareAlgEquiv_def (M : Matrix n n (SplitComplex R)) :
    matrixSquareAlgEquiv M = (firstComponent M, MulOpposite.op (secondComponent M)) :=
  rfl

/-- Applying `SplitComplex.matrixSquareAlgEquiv` to `matrixPair A B` gives
`(A, MulOpposite.op B)`. -/
@[simp]
theorem matrixSquareAlgEquiv_matrixPair (A B : Matrix n n R) :
    matrixSquareAlgEquiv (matrixPair A B) = (A, MulOpposite.op B) := by
  simp [matrixSquareAlgEquiv_def]

/-- Inverse of `SplitComplex.matrixSquareAlgEquiv` applies `matrixPair` to `(p.1, p.2.unop)`. -/
@[simp]
theorem matrixSquareAlgEquiv_symm_apply (p : Matrix n n R × (Matrix n n R)ᵐᵒᵖ) :
    matrixSquareAlgEquiv.symm p = matrixPair p.1 p.2.unop :=
  rfl

/-- `[A, B]` is a unit in `Matrix n n (SplitComplex R)` iff both `A` and `B` are units in
`Matrix n n R`. -/
theorem isUnit_matrixPair_iff (A B : Matrix n n R) :
    IsUnit (matrixPair A B) ↔ IsUnit A ∧ IsUnit B := by
  have h := MulEquiv.isUnit_map (f := (matrixSquareAlgEquiv (n := n) (R := R)).toMulEquiv)
    (x := matrixPair A B)
  rw [← h]
  change IsUnit (matrixSquareAlgEquiv (matrixPair A B)) ↔ IsUnit A ∧ IsUnit B
  rw [matrixSquareAlgEquiv_matrixPair, Prod.isUnit_iff]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hA, hB.unop⟩, fun ⟨hA, hB⟩ ↦ ⟨hA, hB.op⟩⟩

/-- `[A, B]` is unitary (`M ∈ Matrix.unitaryGroup n (SplitComplex R)`) iff
`A * B = 1 ∧ B * A = 1`. -/
theorem mem_unitaryGroup_matrixPair_iff (A B : Matrix n n R) :
    matrixPair A B ∈ Matrix.unitaryGroup n (SplitComplex R) ↔ A * B = 1 ∧ B * A = 1 := by
  constructor
  · intro h
    have h1 : matrixPair A B * star (matrixPair A B) = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp h
    have h2 : star (matrixPair A B) * matrixPair A B = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp h
    rw [Matrix.star_eq_conjTranspose, matrixPair_conjTranspose, matrixPair_mul,
      ← matrixPair_one, matrixPair_inj] at h1 h2
    exact ⟨h1.1, h2.1⟩
  · rintro ⟨hAB, _⟩
    rw [Matrix.mem_unitaryGroup_iff]
    change matrixPair A B * star (matrixPair A B) = 1
    rw [Matrix.star_eq_conjTranspose, matrixPair_conjTranspose, matrixPair_mul,
      ← matrixPair_one, matrixPair_inj]
    exact ⟨hAB, hAB⟩

/-- If `A` is invertible (`IsUnit A`), `[A, A⁻¹]` is unitary. -/
theorem matrixPair_inv_mem_unitaryGroup {A : Matrix n n R} (hA : IsUnit A) :
    matrixPair A A⁻¹ ∈ Matrix.unitaryGroup n (SplitComplex R) := by
  rw [mem_unitaryGroup_matrixPair_iff]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨Matrix.mul_nonsing_inv A hdet, Matrix.nonsing_inv_mul A hdet⟩

/-- `[A, B]` is unitary iff `IsUnit A` and `B = A⁻¹`. -/
theorem mem_unitaryGroup_matrixPair_iff_inv (A B : Matrix n n R) :
    matrixPair A B ∈ Matrix.unitaryGroup n (SplitComplex R) ↔ IsUnit A ∧ B = A⁻¹ := by
  rw [mem_unitaryGroup_matrixPair_iff]
  constructor
  · rintro ⟨hAB, hBA⟩
    let u : (Matrix n n R)ˣ := ⟨A, B, hAB, hBA⟩
    have hA : IsUnit A := ⟨u, rfl⟩
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine ⟨hA, ?_⟩
    calc
      B = B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
      _ = (B * A) * A⁻¹ := (Matrix.mul_assoc B A A⁻¹).symm
      _ = A⁻¹ := by rw [hBA, Matrix.one_mul]
  · rintro ⟨hA, rfl⟩
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    exact ⟨Matrix.mul_nonsing_inv A hdet, Matrix.nonsing_inv_mul A hdet⟩

end Square

section Hermitian

variable {n R : Type*} [CommRing R] [Invertible (2 : R)]

/-- `[A, B]` is Hermitian (`Mᴴ = M`) iff `A = B`. -/
theorem isHermitian_matrixPair_iff (A B : Matrix n n R) :
    (matrixPair A B).IsHermitian ↔ A = B := by
  rw [Matrix.IsHermitian, matrixPair_conjTranspose, matrixPair_inj, eq_comm, and_self]

end Hermitian

section LinearOrder

variable {n R : Type*} [LinearOrder n] [CommRing R] [Invertible (2 : R)]

/-- Over a commutative ring with `2` invertible, `[A, B]` is lower triangular iff `A` is lower
triangular and `B` is upper triangular. -/
theorem isLowerTriangular_matrixPair_iff (A B : Matrix n n R) :
    (matrixPair A B).IsLowerTriangular ↔ A.IsLowerTriangular ∧ B.IsUpperTriangular := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun j i hji ↦ ?_⟩
    · have h0 : matrixPair A B i j = 0 := h hij
      have h1 := congrArg (fun z : SplitComplex R ↦ z.re + z.im) h0
      have hz := congrArg Prod.snd (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at hz
      rw [← hz, h1]
      simp
    · have h0 : matrixPair A B i j = 0 := h hji
      have h1 := congrArg (fun z : SplitComplex R ↦ z.re - z.im) h0
      have hz := congrArg Prod.fst (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at hz
      rw [← hz, h1]
      simp
  · rintro ⟨hA, hB⟩ i j hij
    have hAij : A i j = 0 := hA hij
    have hBji : B j i = 0 := hB hij
    simp [matrixPair_apply, hAij, hBji]

/-- Over a commutative ring with `2` invertible, `[A, B]` is upper triangular iff `A` is upper
triangular and `B` is lower triangular. -/
theorem isUpperTriangular_matrixPair_iff (A B : Matrix n n R) :
    (matrixPair A B).IsUpperTriangular ↔ A.IsUpperTriangular ∧ B.IsLowerTriangular := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun j i hji ↦ ?_⟩
    · have h0 : matrixPair A B i j = 0 := h hij
      have h1 := congrArg (fun z : SplitComplex R ↦ z.re + z.im) h0
      have hz := congrArg Prod.snd (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at hz
      rw [← hz, h1]
      simp
    · have h0 : matrixPair A B i j = 0 := h hji
      have h1 := congrArg (fun z : SplitComplex R ↦ z.re - z.im) h0
      have hz := congrArg Prod.fst (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at hz
      rw [← hz, h1]
      simp
  · rintro ⟨hA, hB⟩ i j hij
    have hAij : A i j = 0 := hA hij
    have hBji : B j i = 0 := hB hij
    simp [matrixPair_apply, hAij, hBji]

end LinearOrder

section Diagonal

variable {n R : Type*} [CommRing R] [Invertible (2 : R)]

/-- `[A, B]` is diagonal (`∀ i j, i ≠ j → M i j = 0`) iff both `A` and `B` are diagonal. -/
theorem isDiag_matrixPair_iff (A B : Matrix n n R) :
    (∀ i j, i ≠ j → matrixPair A B i j = 0) ↔
      (∀ i j, i ≠ j → A i j = 0) ∧ (∀ i j, i ≠ j → B i j = 0) := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun j i hji ↦ ?_⟩
    · have hz := congrArg (fun z : SplitComplex R ↦ z.re + z.im) (h i j hij)
      have h' := congrArg Prod.snd (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at h'
      rw [← h', hz]
      simp
    · have hz := congrArg (fun z : SplitComplex R ↦ z.re - z.im) (h i j hji.symm)
      have h' := congrArg Prod.fst (toNullCoordsAlgEquiv_matrixPair_apply A B i j)
      simp only [toNullCoordsAlgEquiv_apply] at h'
      rw [← h', hz]
      simp
  · rintro ⟨hA, hB⟩ i j hij
    simp [matrixPair_apply, hA i j hij, hB j i hij.symm]

/-- Diagonal matrices `[diagonal d, diagonal e]` agree entrywise with
`diagonal (fun i ↦ d i • ePlus + e i • eMinus)`. -/
theorem matrixPair_diagonal [DecidableEq n] (d e : n → R) :
    matrixPair (Matrix.diagonal d) (Matrix.diagonal e) =
      Matrix.diagonal
        (fun i ↦ d i • (ePlus : SplitComplex R) + e i • (eMinus : SplitComplex R)) := by
  refine Matrix.ext fun i j ↦ (toNullCoordsAlgEquiv (R := R)).injective ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

end Diagonal

end SplitComplex
