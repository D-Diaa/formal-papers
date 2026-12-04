/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Ring.GeomSum

/-!
# Semi-Infinite Triangular Matrices and Finitely Supported Matrix Products

General algebraic theory for semi-infinite (`Matrix ℕ ℕ R`) matrices over semirings and rings:
lower-unitriangular and upper-invertible predicates built on `Matrix.IsLowerTriangular`,
`Matrix.IsUpperTriangular`, `Matrix.IsRowFinite`, and `Matrix.IsColFinite`, leading principal
submatrices, finitely supported semi-infinite matrix multiplication and vector actions, three
finiteness-based associativity laws, and explicit recursive two-sided inverses for lower
unitriangular and diagonal-unit upper-triangular semi-infinite matrices.

## Main definitions

* `PaperLib.Matrix.SemiInfinite.IsLowerUnitriangular`,
  `PaperLib.Matrix.SemiInfinite.IsUpperInvertible`: lower-unitriangular and upper-invertible
  predicates on `Matrix ℕ ℕ R`.
* `PaperLib.Matrix.SemiInfinite.leadingSubmatrix`: leading `n × n` principal submatrix.
* `PaperLib.Matrix.SemiInfinite.mulFin`, `PaperLib.Matrix.SemiInfinite.mulVecFin`,
  `PaperLib.Matrix.SemiInfinite.vecMulFin`: finitely supported semi-infinite matrix and vector
  products via `finsum`.
* `PaperLib.Matrix.SemiInfinite.lowerUnitriangInv`, `PaperLib.Matrix.SemiInfinite.upperInv`:
  recursive two-sided inverses for lower-unitriangular and upper-invertible matrices.

## Main results

* `PaperLib.Matrix.SemiInfinite.isRowFinite_of_isLowerTriangular`,
  `PaperLib.Matrix.SemiInfinite.isColFinite_of_isUpperTriangular`,
  `PaperLib.Matrix.SemiInfinite.eq_one_of_isLowerUnitriangular_of_isUpperTriangular`.
* `PaperLib.Matrix.SemiInfinite.mulFin_eq_sum_of_support_subset`,
  `PaperLib.Matrix.SemiInfinite.leadingSubmatrix_mulFin_of_isLowerTriangular`,
  `PaperLib.Matrix.SemiInfinite.leadingSubmatrix_mulFin_of_isUpperTriangular`,
  `PaperLib.Matrix.SemiInfinite.mulFin_assoc_of_isRowFinite`,
  `PaperLib.Matrix.SemiInfinite.mulFin_assoc_of_isColFinite`,
  `PaperLib.Matrix.SemiInfinite.mulFin_assoc_of_isRowFinite_of_isColFinite`,
  `PaperLib.Matrix.SemiInfinite.mulVecFin_mulFin`,
  `PaperLib.Matrix.SemiInfinite.vecMulFin_mulFin`.
* `PaperLib.Matrix.SemiInfinite.mulFin_lowerUnitriangInv_right`,
  `PaperLib.Matrix.SemiInfinite.mulFin_lowerUnitriangInv_left`,
  `PaperLib.Matrix.SemiInfinite.lowerUnitriangInv_unique`.
* `PaperLib.Matrix.SemiInfinite.mulFin_upperInv_right`,
  `PaperLib.Matrix.SemiInfinite.mulFin_upperInv_left`,
  `PaperLib.Matrix.SemiInfinite.upperInv_unique`.

## References

* I. C. Gohberg and I. A. Feldman, *Convolution Equations and Projection Methods for Their
  Solution*, Translations of Mathematical Monographs, vol. 41, AMS, 1974
  (DOI `10.1090/mmono/041`).
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990
  (DOI `10.1007/978-3-662-02652-6`).
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (DOI `10.56021/9781421407944`).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

namespace SemiInfinite

/-! ### 1. Triangular predicates, support finiteness, and leading submatrices -/

section Predicates

variable {R : Type*}

section Zero

variable [Zero R]

/-- Every lower-triangular semi-infinite matrix is row-finite. -/
theorem isRowFinite_of_isLowerTriangular {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) :
    M.IsRowFinite := fun i ↦ (Finset.range (i + 1)).finite_toSet.subset fun j hj ↦ by
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hlt; exact hj (hM (show i < j by omega))

/-- Every upper-triangular semi-infinite matrix is column-finite. -/
theorem isColFinite_of_isUpperTriangular {M : Matrix ℕ ℕ R} (hM : M.IsUpperTriangular) :
    M.IsColFinite := fun j ↦ (Finset.range (j + 1)).finite_toSet.subset fun i hi ↦ by
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hlt; exact hi (hM (show j < i by omega))

/-- The transpose of a semi-infinite matrix is lower triangular if and only if the matrix is upper
triangular. -/
theorem isLowerTriangular_transpose_iff {M : Matrix ℕ ℕ R} :
    Mᵀ.IsLowerTriangular ↔ M.IsUpperTriangular :=
  ⟨fun h i j hij ↦ @h j i hij, fun h i j hij ↦ @h j i hij⟩

/-- The transpose of a semi-infinite matrix is upper triangular if and only if the matrix is lower
triangular. -/
theorem isUpperTriangular_transpose_iff {M : Matrix ℕ ℕ R} :
    Mᵀ.IsUpperTriangular ↔ M.IsLowerTriangular :=
  ⟨fun h i j hij ↦ @h j i hij, fun h i j hij ↦ @h j i hij⟩

/-- The transpose of a semi-infinite matrix is row-finite if and only if the matrix is
column-finite. -/
theorem isRowFinite_transpose_iff {M : Matrix ℕ ℕ R} : Mᵀ.IsRowFinite ↔ M.IsColFinite := Iff.rfl

/-- The transpose of a semi-infinite matrix is column-finite if and only if the matrix is
row-finite. -/
theorem isColFinite_transpose_iff {M : Matrix ℕ ℕ R} : Mᵀ.IsColFinite ↔ M.IsRowFinite := Iff.rfl

end Zero

section ZeroOne

variable [Zero R] [One R]

/-- A semi-infinite matrix is lower unitriangular if it is lower triangular with `1`s on the
diagonal. -/
@[expose] def IsLowerUnitriangular (M : Matrix ℕ ℕ R) : Prop :=
  M.IsLowerTriangular ∧ ∀ i, M i i = 1

theorem isLowerUnitriangular_def (M : Matrix ℕ ℕ R) :
    IsLowerUnitriangular M = (M.IsLowerTriangular ∧ ∀ i, M i i = 1) := rfl

@[grind =] theorem isLowerUnitriangular_iff {M : Matrix ℕ ℕ R} :
    IsLowerUnitriangular M ↔ M.IsLowerTriangular ∧ ∀ i, M i i = 1 := Iff.rfl

/-- A lower-unitriangular semi-infinite matrix is lower triangular. -/
theorem IsLowerUnitriangular.isLowerTriangular {M : Matrix ℕ ℕ R} (hM : IsLowerUnitriangular M) :
    M.IsLowerTriangular := hM.1

/-- Diagonal entries of a lower-unitriangular semi-infinite matrix equal `1`. -/
theorem IsLowerUnitriangular.diag {M : Matrix ℕ ℕ R} (hM : IsLowerUnitriangular M) (i : ℕ) :
    M i i = 1 := hM.2 i

/-- The semi-infinite identity matrix is lower unitriangular. -/
theorem isLowerUnitriangular_one : IsLowerUnitriangular (1 : Matrix ℕ ℕ R) :=
  ⟨Matrix.blockTriangular_one, fun i ↦ Matrix.one_apply_eq i⟩

/-- The semi-infinite identity matrix is row-finite. -/
theorem isRowFinite_one : (1 : Matrix ℕ ℕ R).IsRowFinite :=
  isRowFinite_of_isLowerTriangular Matrix.blockTriangular_one

/-- The semi-infinite identity matrix is column-finite. -/
theorem isColFinite_one : (1 : Matrix ℕ ℕ R).IsColFinite :=
  isColFinite_of_isUpperTriangular Matrix.blockTriangular_one

end ZeroOne

section UpperInvertible

variable [Zero R] [Monoid R]

/-- A semi-infinite matrix is upper invertible if it is upper triangular and every diagonal entry
is a unit. -/
@[expose] def IsUpperInvertible (M : Matrix ℕ ℕ R) : Prop :=
  M.IsUpperTriangular ∧ ∀ i, IsUnit (M i i)

theorem isUpperInvertible_def (M : Matrix ℕ ℕ R) :
    IsUpperInvertible M = (M.IsUpperTriangular ∧ ∀ i, IsUnit (M i i)) := rfl

@[grind =] theorem isUpperInvertible_iff {M : Matrix ℕ ℕ R} :
    IsUpperInvertible M ↔ M.IsUpperTriangular ∧ ∀ i, IsUnit (M i i) := Iff.rfl

/-- An upper-invertible semi-infinite matrix is upper triangular. -/
theorem IsUpperInvertible.isUpperTriangular {M : Matrix ℕ ℕ R} (hM : IsUpperInvertible M) :
    M.IsUpperTriangular := hM.1

/-- Every diagonal entry of an upper-invertible semi-infinite matrix is a unit. -/
theorem IsUpperInvertible.isUnit_diag {M : Matrix ℕ ℕ R} (hM : IsUpperInvertible M) (i : ℕ) :
    IsUnit (M i i) := hM.2 i

/-- The semi-infinite identity matrix is upper invertible. -/
theorem isUpperInvertible_one : IsUpperInvertible (1 : Matrix ℕ ℕ R) :=
  ⟨Matrix.blockTriangular_one, fun i ↦ by rw [Matrix.one_apply_eq i]; exact isUnit_one⟩

end UpperInvertible

/-- A semi-infinite matrix that is both lower unitriangular and upper triangular is the identity
matrix. -/
theorem eq_one_of_isLowerUnitriangular_of_isUpperTriangular [Zero R] [One R]
    {M : Matrix ℕ ℕ R} (hL : IsLowerUnitriangular M) (hU : M.IsUpperTriangular) : M = 1 := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hL.1 hij, Matrix.one_apply_ne hij.ne]
  · rw [hL.2 i, Matrix.one_apply_eq]
  · rw [hU hij, Matrix.one_apply_ne hij.ne']

end Predicates

section LeadingSubmatrix

variable {R : Type*}

/-- The leading `n × n` principal submatrix of a semi-infinite matrix `M : Matrix ℕ ℕ R`. -/
@[expose] def leadingSubmatrix (M : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.val Fin.val

theorem leadingSubmatrix_def (M : Matrix ℕ ℕ R) (n : ℕ) :
    leadingSubmatrix M n = M.submatrix Fin.val Fin.val := rfl

@[simp, grind =] theorem leadingSubmatrix_apply (M : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin n) :
    leadingSubmatrix M n i j = M i.1 j.1 := rfl

@[simp] theorem leadingSubmatrix_zero [Zero R] (n : ℕ) :
    leadingSubmatrix (0 : Matrix ℕ ℕ R) n = 0 := rfl

@[simp] theorem leadingSubmatrix_one [Zero R] [One R] (n : ℕ) :
    leadingSubmatrix (1 : Matrix ℕ ℕ R) n = 1 := by ext i j; simp [Matrix.one_apply, Fin.ext_iff]

@[simp] theorem leadingSubmatrix_add [Add R] (A B : Matrix ℕ ℕ R) (n : ℕ) :
    leadingSubmatrix (A + B) n = leadingSubmatrix A n + leadingSubmatrix B n := rfl

@[simp] theorem leadingSubmatrix_transpose (A : Matrix ℕ ℕ R) (n : ℕ) :
    leadingSubmatrix Aᵀ n = (leadingSubmatrix A n)ᵀ := rfl

/-- Restricting the leading `n × n` principal submatrix along `Fin.castLE hmn` recovers the
leading `m × m` principal submatrix. -/
theorem leadingSubmatrix_submatrix_castLE (M : Matrix ℕ ℕ R) {m n : ℕ} (hmn : m ≤ n) :
    (leadingSubmatrix M n).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      leadingSubmatrix M m := rfl

/-- Any leading principal submatrix of a lower-triangular semi-infinite matrix is lower
triangular. -/
theorem isLowerTriangular_leadingSubmatrix [Zero R] {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (n : ℕ) : (leadingSubmatrix M n).IsLowerTriangular :=
  fun _ _ hij ↦ hM hij

/-- Any leading principal submatrix of an upper-triangular semi-infinite matrix is upper
triangular. -/
theorem isUpperTriangular_leadingSubmatrix [Zero R] {M : Matrix ℕ ℕ R}
    (hM : M.IsUpperTriangular) (n : ℕ) : (leadingSubmatrix M n).IsUpperTriangular :=
  fun _ _ hij ↦ hM hij

end LeadingSubmatrix

/-! ### 2. Semi-infinite matrix multiplication and vector actions -/

section MulOps

variable {R : Type*}

section Defs

variable [AddCommMonoid R] [Mul R]

/-- Semi-infinite matrix product `(A * B) i j = ∑ᶠ k : ℕ, A i k * B k j` using `finsum`. -/
noncomputable def mulFin (A B : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j

theorem mulFin_def (A B : Matrix ℕ ℕ R) :
    mulFin A B = Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j := by rfl

@[simp, grind =] theorem mulFin_apply (A B : Matrix ℕ ℕ R) (i j : ℕ) :
    mulFin A B i j = ∑ᶠ k : ℕ, A i k * B k j := by rfl

/-- Semi-infinite matrix-vector product `(A *ᵥ v) i = ∑ᶠ k : ℕ, A i k * v k`. -/
noncomputable def mulVecFin (A : Matrix ℕ ℕ R) (v : ℕ → R) : ℕ → R :=
  fun i ↦ ∑ᶠ k : ℕ, A i k * v k

theorem mulVecFin_def (A : Matrix ℕ ℕ R) (v : ℕ → R) :
    mulVecFin A v = fun i ↦ ∑ᶠ k : ℕ, A i k * v k := by rfl

@[simp, grind =] theorem mulVecFin_apply (A : Matrix ℕ ℕ R) (v : ℕ → R) (i : ℕ) :
    mulVecFin A v i = ∑ᶠ k : ℕ, A i k * v k := by rfl

/-- Semi-infinite vector-matrix product `(v ᵥ* A) j = ∑ᶠ k : ℕ, v k * A k j`. -/
noncomputable def vecMulFin (v : ℕ → R) (A : Matrix ℕ ℕ R) : ℕ → R :=
  fun j ↦ ∑ᶠ k : ℕ, v k * A k j

theorem vecMulFin_def (v : ℕ → R) (A : Matrix ℕ ℕ R) :
    vecMulFin v A = fun j ↦ ∑ᶠ k : ℕ, v k * A k j := by rfl

@[simp, grind =] theorem vecMulFin_apply (v : ℕ → R) (A : Matrix ℕ ℕ R) (j : ℕ) :
    vecMulFin v A j = ∑ᶠ k : ℕ, v k * A k j := by rfl

/-- Evaluate `mulFin A B i j` as a finite sum over any finset covering nonzero summands. -/
theorem mulFin_eq_sum_of_support_subset (A B : Matrix ℕ ℕ R) (i j : ℕ) {s : Finset ℕ}
    (hs : ∀ k, A i k * B k j ≠ 0 → k ∈ s) : mulFin A B i j = ∑ k ∈ s, A i k * B k j := by
  exact finsum_eq_sum_of_support_subset _ fun k hk ↦ hs k hk

/-- Evaluate `mulVecFin A v i` as a finite sum over any finset covering nonzero summands. -/
theorem mulVecFin_eq_sum_of_support_subset (A : Matrix ℕ ℕ R) (v : ℕ → R) (i : ℕ) {s : Finset ℕ}
    (hs : ∀ k, A i k * v k ≠ 0 → k ∈ s) : mulVecFin A v i = ∑ k ∈ s, A i k * v k := by
  exact finsum_eq_sum_of_support_subset _ fun k hk ↦ hs k hk

/-- Evaluate `vecMulFin v A j` as a finite sum over any finset covering nonzero summands. -/
theorem vecMulFin_eq_sum_of_support_subset (v : ℕ → R) (A : Matrix ℕ ℕ R) (j : ℕ) {s : Finset ℕ}
    (hs : ∀ k, v k * A k j ≠ 0 → k ∈ s) : vecMulFin v A j = ∑ k ∈ s, v k * A k j := by
  exact finsum_eq_sum_of_support_subset _ fun k hk ↦ hs k hk

end Defs

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

private theorem mulFin_eq_zero_of_not_mem_biUnion_row {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) {i m : ℕ}
    (hm : m ∉ (hA i).toFinset.biUnion fun k ↦ (hB k).toFinset) : ∑ᶠ k, A i k * B k m = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun k ↦ by
    by_cases hk : A i k = 0
    · rw [hk, zero_mul]
    · have hBk : B k m = 0 := by
        by_contra h0
        exact hm (Finset.mem_biUnion.mpr
          ⟨k, (hA i).mem_toFinset.mpr hk, (hB k).mem_toFinset.mpr h0⟩)
      rw [hBk, mul_zero]

private theorem mulFin_eq_zero_of_not_mem_biUnion_col {B C : Matrix ℕ ℕ R}
    (hB : B.IsColFinite) (hC : C.IsColFinite) {k j : ℕ}
    (hk : k ∉ (hC j).toFinset.biUnion fun m ↦ (hB m).toFinset) : ∑ᶠ m, B k m * C m j = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun m ↦ by
    by_cases hm : C m j = 0
    · rw [hm, mul_zero]
    · have hBm : B k m = 0 := by
        by_contra h0
        exact hk (Finset.mem_biUnion.mpr
          ⟨m, (hC j).mem_toFinset.mpr hm, (hB m).mem_toFinset.mpr h0⟩)
      rw [hBm, zero_mul]

/-- When `A` is lower triangular, `mulFin A B i j` truncates to `k < i + 1`. -/
theorem mulFin_eq_sum_of_isLowerTriangular {A : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular)
    (B : Matrix ℕ ℕ R) (i j : ℕ) :
    mulFin A B i j = ∑ k ∈ Finset.range (i + 1), A i k * B k j :=
  mulFin_eq_sum_of_support_subset A B i j fun k hk ↦ by
    rw [Finset.mem_range]; by_contra hlt; exact hk (by rw [hA (show i < k by omega), zero_mul])

/-- When `B` is upper triangular, `mulFin A B i j` truncates to `k < j + 1`. -/
theorem mulFin_eq_sum_of_isUpperTriangular (A : Matrix ℕ ℕ R) {B : Matrix ℕ ℕ R}
    (hB : B.IsUpperTriangular) (i j : ℕ) :
    mulFin A B i j = ∑ k ∈ Finset.range (j + 1), A i k * B k j :=
  mulFin_eq_sum_of_support_subset A B i j fun k hk ↦ by
    rw [Finset.mem_range]; by_contra hlt; exact hk (by rw [hB (show j < k by omega), mul_zero])

@[simp] theorem mulFin_zero_left (B : Matrix ℕ ℕ R) : mulFin 0 B = 0 := by ext i j; simp

@[simp] theorem mulFin_zero_right (A : Matrix ℕ ℕ R) : mulFin A 0 = 0 := by ext i j; simp

@[simp] theorem mulVecFin_zero_left (v : ℕ → R) :
    mulVecFin (0 : Matrix ℕ ℕ R) v = 0 := by ext; simp

@[simp] theorem mulVecFin_zero_right (A : Matrix ℕ ℕ R) : mulVecFin A 0 = 0 := by ext i; simp

@[simp] theorem vecMulFin_zero_left (A : Matrix ℕ ℕ R) : vecMulFin 0 A = 0 := by ext j; simp

@[simp] theorem vecMulFin_zero_right (v : ℕ → R) :
    vecMulFin v (0 : Matrix ℕ ℕ R) = 0 := by ext; simp

/-- Diagonal entries of `mulFin A B` equal `A i i * B i i` when `A` and `B` are lower
triangular. -/
theorem mulFin_apply_diag_of_isLowerTriangular {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : ℕ) :
    mulFin A B i i = A i i * B i i := by
  rw [mulFin_eq_sum_of_isLowerTriangular hA B i i, Finset.sum_eq_single i]
  · intro k hk _; rw [Finset.mem_range] at hk; rw [hB (show k < i by omega), mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))

/-- Diagonal entries of `mulFin A B` equal `A i i * B i i` when `A` and `B` are upper
triangular. -/
theorem mulFin_apply_diag_of_isUpperTriangular {A B : Matrix ℕ ℕ R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : ℕ) :
    mulFin A B i i = A i i * B i i := by
  rw [mulFin_eq_sum_of_isUpperTriangular A hB i i, Finset.sum_eq_single i]
  · intro k hk _; rw [Finset.mem_range] at hk; rw [hA (show k < i by omega), zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_range.mpr (Nat.lt_succ_self i)))

/-- Semi-infinite product preserves lower triangularity. -/
theorem isLowerTriangular_mulFin {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (mulFin A B).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  rw [mulFin_eq_sum_of_isLowerTriangular hA B i j]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [hB (show k < j by omega), mul_zero]

/-- Semi-infinite product preserves upper triangularity. -/
theorem isUpperTriangular_mulFin {A B : Matrix ℕ ℕ R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (mulFin A B).IsUpperTriangular := fun i j (hij : j < i) ↦ by
  rw [mulFin_eq_sum_of_isUpperTriangular A hB i j]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [hA (show k < i by omega), zero_mul]

/-- Semi-infinite product preserves row-finiteness. -/
theorem isRowFinite_mulFin {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (mulFin A B).IsRowFinite := by
  classical
  intro i
  refine ((hA i).toFinset.biUnion fun k ↦ (hB k).toFinset).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]
  by_contra hju
  exact hj (mulFin_eq_zero_of_not_mem_biUnion_row hA hB hju)

/-- Semi-infinite product preserves column-finiteness. -/
theorem isColFinite_mulFin {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) :
    (mulFin A B).IsColFinite := by
  classical
  intro j
  refine ((hB j).toFinset.biUnion fun k ↦ (hA k).toFinset).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe]
  by_contra hiu
  exact hi (mulFin_eq_zero_of_not_mem_biUnion_col hA hB hiu)

/-- Leading principal submatrices commute with `mulFin` when the left factor is lower triangular. -/
theorem leadingSubmatrix_mulFin_of_isLowerTriangular {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (B : Matrix ℕ ℕ R) (n : ℕ) :
    leadingSubmatrix (mulFin A B) n = leadingSubmatrix A n * leadingSubmatrix B n := by
  ext i j
  rw [leadingSubmatrix_apply, mulFin_eq_sum_of_isLowerTriangular hA B i.1 j.1, Matrix.mul_apply]
  simp only [leadingSubmatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : i.1 + 1 ≤ n)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; rw [hA (show i.1 < k by omega), zero_mul]

/-- Leading principal submatrices commute with `mulFin` when the right factor is upper
triangular. -/
theorem leadingSubmatrix_mulFin_of_isUpperTriangular (A : Matrix ℕ ℕ R) {B : Matrix ℕ ℕ R}
    (hB : B.IsUpperTriangular) (n : ℕ) :
    leadingSubmatrix (mulFin A B) n = leadingSubmatrix A n * leadingSubmatrix B n := by
  ext i j
  rw [leadingSubmatrix_apply, mulFin_eq_sum_of_isUpperTriangular A hB i.1 j.1, Matrix.mul_apply]
  simp only [leadingSubmatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ n)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; rw [hB (show j.1 < k by omega), mul_zero]

end NonUnitalNonAssocSemiring

section NonAssocSemiring

variable [NonAssocSemiring R]

@[simp] theorem mulFin_one_left (A : Matrix ℕ ℕ R) : mulFin (1 : Matrix ℕ ℕ R) A = A := by
  ext i j; rw [mulFin_apply, finsum_eq_single _ i]
  · simp
  · intro k hk; rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul]

@[simp] theorem mulFin_one_right (A : Matrix ℕ ℕ R) : mulFin A (1 : Matrix ℕ ℕ R) = A := by
  ext i j; rw [mulFin_apply, finsum_eq_single _ j]
  · simp
  · intro k hk; rw [Matrix.one_apply_ne hk, mul_zero]

@[simp] theorem mulVecFin_one (v : ℕ → R) : mulVecFin (1 : Matrix ℕ ℕ R) v = v := by
  ext i; rw [mulVecFin_apply, finsum_eq_single _ i]
  · simp
  · intro k hk; rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul]

@[simp] theorem vecMulFin_one (v : ℕ → R) : vecMulFin v (1 : Matrix ℕ ℕ R) = v := by
  ext j; rw [vecMulFin_apply, finsum_eq_single _ j]
  · simp
  · intro k hk; rw [Matrix.one_apply_ne hk, mul_zero]

/-- Semi-infinite product preserves lower unitriangularity. -/
theorem IsLowerUnitriangular.mulFin {A B : Matrix ℕ ℕ R}
    (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) :
    IsLowerUnitriangular (mulFin A B) :=
  ⟨isLowerTriangular_mulFin hA.1 hB.1, fun i ↦ by
    rw [mulFin_apply_diag_of_isLowerTriangular hA.1 hB.1 i, hA.2 i, hB.2 i, one_mul]⟩

end NonAssocSemiring

section Semiring

variable [Semiring R]

/-- Semi-infinite product preserves upper invertibility. -/
theorem IsUpperInvertible.mulFin {A B : Matrix ℕ ℕ R}
    (hA : IsUpperInvertible A) (hB : IsUpperInvertible B) :
    IsUpperInvertible (mulFin A B) :=
  ⟨isUpperTriangular_mulFin hA.1 hB.1, fun i ↦ by
    rw [mulFin_apply_diag_of_isUpperTriangular hA.1 hB.1 i]; exact (hA.2 i).mul (hB.2 i)⟩

private theorem finsum_mul_finsum_comm (a : ℕ → R) (b : ℕ → ℕ → R) (c : ℕ → R)
    {s₁ s₂ : Finset ℕ}
    (h1 : ∀ m, (∑ᶠ k, a k * b k m) * c m ≠ 0 → m ∈ s₂)
    (h2 : ∀ m ∈ s₂, ∀ k, a k * b k m ≠ 0 → k ∈ s₁)
    (h3 : ∀ k, a k * (∑ᶠ m, b k m * c m) ≠ 0 → k ∈ s₁)
    (h4 : ∀ k ∈ s₁, ∀ m, b k m * c m ≠ 0 → m ∈ s₂) :
    ∑ᶠ m, (∑ᶠ k, a k * b k m) * c m = ∑ᶠ k, a k * ∑ᶠ m, b k m * c m := by
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h3]
  have hl : ∑ m ∈ s₂, (∑ᶠ k, a k * b k m) * c m = ∑ m ∈ s₂, ∑ k ∈ s₁, a k * (b k m * c m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [finsum_eq_sum_of_support_subset _ (h2 m hm), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  have hr : ∑ k ∈ s₁, a k * (∑ᶠ m, b k m * c m) = ∑ k ∈ s₁, ∑ m ∈ s₂, a k * (b k m * c m) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [finsum_eq_sum_of_support_subset _ (h4 k hk), Finset.mul_sum]
  rw [hl, hr, Finset.sum_comm]

private theorem finsum_mul_finsum_of_isRowFinite {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) (i : ℕ) (v : ℕ → R) :
    ∑ᶠ m, (∑ᶠ k, A i k * B k m) * v m = ∑ᶠ k, A i k * ∑ᶠ m, B k m * v m := by
  classical
  refine finsum_mul_finsum_comm (A i) B v
    (s₁ := (hA i).toFinset) (s₂ := (hA i).toFinset.biUnion fun k ↦ (hB k).toFinset)
    (fun m hm ↦ by
      by_contra hms; apply hm
      rw [mulFin_eq_zero_of_not_mem_biUnion_row hA hB hms, zero_mul])
    (fun _ _ k hk ↦ (hA i).mem_toFinset.mpr fun h0 ↦ hk (by rw [h0, zero_mul]))
    (fun k hk ↦ (hA i).mem_toFinset.mpr fun h0 ↦ hk (by rw [h0, zero_mul]))
    (fun k hk m hm ↦ Finset.mem_biUnion.mpr ⟨k, hk, (hB k).mem_toFinset.mpr fun h0 ↦
      hm (by rw [h0, zero_mul])⟩)

private theorem finsum_mul_finsum_of_isColFinite (u : ℕ → R) {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) (j : ℕ) :
    ∑ᶠ m, (∑ᶠ k, u k * A k m) * B m j = ∑ᶠ k, u k * ∑ᶠ m, A k m * B m j := by
  classical
  refine finsum_mul_finsum_comm u A (fun m ↦ B m j)
    (s₁ := (hB j).toFinset.biUnion fun m ↦ (hA m).toFinset) (s₂ := (hB j).toFinset)
    (fun m hm ↦ (hB j).mem_toFinset.mpr fun h0 ↦ hm (by rw [h0, mul_zero]))
    (fun m hm k hk ↦ Finset.mem_biUnion.mpr ⟨m, hm, (hA m).mem_toFinset.mpr fun h0 ↦
      hk (by rw [h0, mul_zero])⟩)
    (fun k hk ↦ by
      by_contra hks; apply hk
      rw [mulFin_eq_zero_of_not_mem_biUnion_col hA hB hks, mul_zero])
    (fun _ _ m hm ↦ (hB j).mem_toFinset.mpr fun h0 ↦ hm (by rw [h0, mul_zero]))

/-- Associativity of `mulFin` when the left two factors are row-finite. -/
theorem mulFin_assoc_of_isRowFinite {A B : Matrix ℕ ℕ R} (C : Matrix ℕ ℕ R)
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    mulFin (mulFin A B) C = mulFin A (mulFin B C) := by
  ext i j; exact finsum_mul_finsum_of_isRowFinite hA hB i fun m ↦ C m j

/-- Associativity of `mulFin` when the right two factors are column-finite. -/
theorem mulFin_assoc_of_isColFinite (A : Matrix ℕ ℕ R) {B C : Matrix ℕ ℕ R}
    (hB : B.IsColFinite) (hC : C.IsColFinite) :
    mulFin (mulFin A B) C = mulFin A (mulFin B C) := by
  ext i j; exact finsum_mul_finsum_of_isColFinite (A i) hB hC j

/-- Associativity of `mulFin` when the outer left factor is row-finite and the outer right factor
is column-finite, with no finiteness hypothesis on the middle factor. -/
theorem mulFin_assoc_of_isRowFinite_of_isColFinite {A : Matrix ℕ ℕ R} (B : Matrix ℕ ℕ R)
    {C : Matrix ℕ ℕ R} (hA : A.IsRowFinite) (hC : C.IsColFinite) :
    mulFin (mulFin A B) C = mulFin A (mulFin B C) := by
  classical
  ext i j
  exact finsum_mul_finsum_comm (A i) B (fun m ↦ C m j)
    (s₁ := (hA i).toFinset) (s₂ := (hC j).toFinset)
    (fun m hm ↦ (hC j).mem_toFinset.mpr fun h0 ↦ hm (by rw [h0, mul_zero]))
    (fun _ _ k hk ↦ (hA i).mem_toFinset.mpr fun h0 ↦ hk (by rw [h0, zero_mul]))
    (fun k hk ↦ (hA i).mem_toFinset.mpr fun h0 ↦ hk (by rw [h0, zero_mul]))
    (fun _ _ m hm ↦ (hC j).mem_toFinset.mpr fun h0 ↦ hm (by rw [h0, mul_zero]))

/-- Compatibility of `mulVecFin` with `mulFin` when both matrices are row-finite. -/
theorem mulVecFin_mulFin {A B : Matrix ℕ ℕ R} (hA : A.IsRowFinite) (hB : B.IsRowFinite)
    (v : ℕ → R) : mulVecFin (mulFin A B) v = mulVecFin A (mulVecFin B v) := by
  ext i; exact finsum_mul_finsum_of_isRowFinite hA hB i v

/-- Compatibility of `vecMulFin` with `mulFin` when both matrices are column-finite. -/
theorem vecMulFin_mulFin (v : ℕ → R) {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) :
    vecMulFin v (mulFin A B) = vecMulFin (vecMulFin v A) B := by
  ext j; exact (finsum_mul_finsum_of_isColFinite v hA hB j).symm

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- Transposition reverses `mulFin` over a commutative semiring. -/
theorem mulFin_transpose (A B : Matrix ℕ ℕ R) : (mulFin A B)ᵀ = mulFin Bᵀ Aᵀ := by
  ext i j; simp only [Matrix.transpose_apply, mulFin_apply]; exact finsum_congr fun k ↦ mul_comm _ _

end CommSemiring

end MulOps

/-! ### 3. Two-sided inverses of semi-infinite triangular matrices -/

section TriangularInverses

variable {R : Type*} [Ring R]

private theorem pow_eq_zero_of_strictLower {n : ℕ} {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ a b : Fin n, a ≤ b → N a b = 0) (k : ℕ) (a b : Fin n) (hab : a.1 < b.1 + k) :
    (N ^ k) a b = 0 := by
  induction k generalizing a b with
  | zero => rw [pow_zero, Matrix.one_apply_ne (Fin.ne_of_lt hab)]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcb : c ≤ b
    · rw [hN c b hcb, mul_zero]
    · rw [ih a c (by have := Fin.lt_def.mp (lt_of_not_ge hcb); omega), zero_mul]

private theorem pow_eq_zero_of_strictUpper {n : ℕ} {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ a b : Fin n, b ≤ a → N a b = 0) (k : ℕ) (a b : Fin n) (hab : b.1 < a.1 + k) :
    (N ^ k) a b = 0 := by
  induction k generalizing a b with
  | zero => rw [pow_zero, Matrix.one_apply_ne (Fin.ne_of_gt hab)]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : c ≤ a
    · rw [hN a c hca, zero_mul]
    · rw [ih c b (by have := Fin.lt_def.mp (lt_of_not_ge hca); omega), mul_zero]

private theorem finite_lowerUnitriang_exists_left_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 1) :
    ∃ Y : Matrix (Fin n) (Fin n) R, Y * M = 1 := by
  let N : Matrix (Fin n) (Fin n) R := 1 - M
  have hN : ∀ a b : Fin n, a ≤ b → N a b = 0 := fun a b hab ↦ by
    change (1 - M) a b = 0; rw [Matrix.sub_apply]
    rcases hab.lt_or_eq with hlt | rfl
    · rw [Matrix.one_apply_ne hlt.ne, hM hlt, sub_zero]
    · rw [Matrix.one_apply_eq, hdiag, sub_self]
  have hNpow : N ^ n = 0 := by ext a b; exact pow_eq_zero_of_strictLower hN n a b (by omega)
  refine ⟨∑ k ∈ Finset.range n, N ^ k, ?_⟩
  have h1N : (1 - N : Matrix (Fin n) (Fin n) R) = M := by simp [N]
  rw [← h1N, geom_sum_mul_neg, hNpow, sub_zero]

private theorem finite_upperUnitriang_exists_right_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsUpperTriangular) (hdiag : ∀ i, M i i = 1) :
    ∃ Y : Matrix (Fin n) (Fin n) R, M * Y = 1 := by
  let N : Matrix (Fin n) (Fin n) R := 1 - M
  have hN : ∀ a b : Fin n, b ≤ a → N a b = 0 := fun a b hba ↦ by
    change (1 - M) a b = 0; rw [Matrix.sub_apply]
    rcases hba.lt_or_eq with hlt | rfl
    · rw [Matrix.one_apply_ne hlt.ne', hM hlt, sub_zero]
    · rw [Matrix.one_apply_eq, hdiag, sub_self]
  have hNpow : N ^ n = 0 := by ext a b; exact pow_eq_zero_of_strictUpper hN n a b (by omega)
  refine ⟨∑ k ∈ Finset.range n, N ^ k, ?_⟩
  have h1N : (1 - N : Matrix (Fin n) (Fin n) R) = M := by simp [N]
  rw [← h1N, mul_neg_geom_sum, hNpow, sub_zero]

private theorem sum_range_eq_Ico_of_lt {m n : ℕ} (f : ℕ → R) (hf : ∀ k < m, f k = 0) :
    ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.Ico m n, f k :=
  (Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2)
    fun k hk hnot ↦ by
      rw [Finset.mem_range] at hk; rw [Finset.mem_Ico, not_and] at hnot
      exact hf k (by omega)).symm

private def lowerUnitriangInvAux (L : Matrix ℕ ℕ R) (i j : ℕ) : R :=
  if i < j then 0
  else if i = j then 1
  else -∑ k : Fin i, if j ≤ k.1 then L i k.1 * lowerUnitriangInvAux L k.1 j else 0
termination_by i

/-- Recursive inverse of a lower-unitriangular semi-infinite matrix `L : Matrix ℕ ℕ R`. -/
def lowerUnitriangInv (L : Matrix ℕ ℕ R) : Matrix ℕ ℕ R := Matrix.of (lowerUnitriangInvAux L)

/-- Entries of `lowerUnitriangInv L` strictly above the diagonal vanish. -/
theorem lowerUnitriangInv_apply_of_lt (L : Matrix ℕ ℕ R) {i j : ℕ} (hij : i < j) :
    lowerUnitriangInv L i j = 0 := by
  change lowerUnitriangInvAux L i j = 0
  rw [lowerUnitriangInvAux, ite_eq_left_iff.mpr fun h ↦ absurd hij h]

@[simp] theorem lowerUnitriangInv_diag (L : Matrix ℕ ℕ R) (i : ℕ) :
    lowerUnitriangInv L i i = 1 := by
  change lowerUnitriangInvAux L i i = 1
  rw [lowerUnitriangInvAux, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Strictly subdiagonal entries of `lowerUnitriangInv L` satisfy the forward-substitution
recurrence over `Finset.Ico j i`. -/
theorem lowerUnitriangInv_apply_of_gt (L : Matrix ℕ ℕ R) {i j : ℕ} (hji : j < i) :
    lowerUnitriangInv L i j = -∑ k ∈ Finset.Ico j i, L i k * lowerUnitriangInv L k j := by
  change lowerUnitriangInvAux L i j = -∑ k ∈ Finset.Ico j i, L i k * lowerUnitriangInvAux L k j
  rw [lowerUnitriangInvAux, ite_eq_right_iff.mpr fun h ↦ absurd h hji.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne']
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if j ≤ k then L i k * lowerUnitriangInvAux L k j else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- `lowerUnitriangInv L` is lower unitriangular for any `L : Matrix ℕ ℕ R`. -/
theorem isLowerUnitriangular_lowerUnitriangInv (L : Matrix ℕ ℕ R) :
    IsLowerUnitriangular (lowerUnitriangInv L) :=
  ⟨fun _ _ hij ↦ lowerUnitriangInv_apply_of_lt L hij, lowerUnitriangInv_diag L⟩

/-- Right inverse identity: `mulFin L (lowerUnitriangInv L) = 1` for lower-unitriangular `L`. -/
theorem mulFin_lowerUnitriangInv_right {L : Matrix ℕ ℕ R} (hL : IsLowerUnitriangular L) :
    mulFin L (lowerUnitriangInv L) = 1 := by
  ext i j
  have hX := isLowerUnitriangular_lowerUnitriangInv L
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [isLowerTriangular_mulFin hL.1 hX.1 hij, Matrix.one_apply_ne hij.ne]
  · rw [mulFin_apply_diag_of_isLowerTriangular hL.1 hX.1 i, hL.2 i, hX.2 i, one_mul,
      Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hji.ne', mulFin_eq_sum_of_isLowerTriangular hL.1 _ i j,
      Finset.sum_range_succ, sum_range_eq_Ico_of_lt _ fun k hk ↦ by
        rw [lowerUnitriangInv_apply_of_lt L hk, mul_zero],
      lowerUnitriangInv_apply_of_gt L hji, hL.2 i, one_mul, add_neg_cancel]

/-- Left inverse identity: `mulFin (lowerUnitriangInv L) L = 1` for lower-unitriangular `L`. -/
theorem mulFin_lowerUnitriangInv_left {L : Matrix ℕ ℕ R} (hL : IsLowerUnitriangular L) :
    mulFin (lowerUnitriangInv L) L = 1 := by
  ext i j
  let n : ℕ := max i j + 1
  let Lₙ : Matrix (Fin n) (Fin n) R := leadingSubmatrix L n
  let Xₙ : Matrix (Fin n) (Fin n) R := leadingSubmatrix (lowerUnitriangInv L) n
  have hLX : Lₙ * Xₙ = 1 := by
    rw [← leadingSubmatrix_mulFin_of_isLowerTriangular hL.1 (lowerUnitriangInv L) n,
      mulFin_lowerUnitriangInv_right hL, leadingSubmatrix_one]
  obtain ⟨Yₙ, hYL⟩ := finite_lowerUnitriang_exists_left_inv
    (isLowerTriangular_leadingSubmatrix hL.1 n) (fun k ↦ hL.2 k.1)
  have hXY : Xₙ = Yₙ := by
    calc Xₙ = (Yₙ * Lₙ) * Xₙ := by rw [hYL, Matrix.one_mul]
      _ = Yₙ := by rw [Matrix.mul_assoc, hLX, Matrix.mul_one]
  have hsub := congrFun (congrFun (hXY ▸ hYL) ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [← leadingSubmatrix_mulFin_of_isLowerTriangular
    (isLowerUnitriangular_lowerUnitriangInv L).1 L n, leadingSubmatrix_apply] at hsub
  simpa [Matrix.one_apply, Fin.ext_iff] using hsub

/-- Uniqueness of the right inverse of a lower-unitriangular matrix. -/
theorem eq_lowerUnitriangInv_of_mulFin_eq_one {L : Matrix ℕ ℕ R} (M : Matrix ℕ ℕ R)
    (hL : IsLowerUnitriangular L) (hLM : mulFin L M = 1) : M = lowerUnitriangInv L := by
  have hX := isLowerUnitriangular_lowerUnitriangInv L
  calc M = mulFin (mulFin (lowerUnitriangInv L) L) M := by
          rw [mulFin_lowerUnitriangInv_left hL, mulFin_one_left]
    _ = mulFin (lowerUnitriangInv L) (mulFin L M) :=
        mulFin_assoc_of_isRowFinite M
          (isRowFinite_of_isLowerTriangular hX.1) (isRowFinite_of_isLowerTriangular hL.1)
    _ = lowerUnitriangInv L := by rw [hLM, mulFin_one_right]

/-- Uniqueness of the left or right inverse of a lower-unitriangular matrix among lower-triangular
matrices. -/
theorem lowerUnitriangInv_unique {L M : Matrix ℕ ℕ R}
    (hL : IsLowerUnitriangular L) (hM : M.IsLowerTriangular)
    (hinv : mulFin L M = 1 ∨ mulFin M L = 1) : M = lowerUnitriangInv L := by
  rcases hinv with hLM | hML
  · exact eq_lowerUnitriangInv_of_mulFin_eq_one M hL hLM
  · calc M = mulFin M (mulFin L (lowerUnitriangInv L)) := by
            rw [mulFin_lowerUnitriangInv_right hL, mulFin_one_right]
      _ = mulFin (mulFin M L) (lowerUnitriangInv L) :=
          (mulFin_assoc_of_isRowFinite (lowerUnitriangInv L)
            (isRowFinite_of_isLowerTriangular hM) (isRowFinite_of_isLowerTriangular hL.1)).symm
      _ = lowerUnitriangInv L := by rw [hML, mulFin_one_left]

@[simp] theorem lowerUnitriangInv_one : lowerUnitriangInv (1 : Matrix ℕ ℕ R) = 1 :=
  (eq_lowerUnitriangInv_of_mulFin_eq_one 1 isLowerUnitriangular_one (mulFin_one_left 1)).symm

private noncomputable def upperInvAux (U : Matrix ℕ ℕ R) (i j : ℕ) : R :=
  if j < i then 0
  else if i = j then Ring.inverse (U i i)
  else -(∑ k : Fin j, if i ≤ k.1 then upperInvAux U i k.1 * U k.1 j else 0) *
    Ring.inverse (U j j)
termination_by j

/-- Recursive inverse of an upper-invertible semi-infinite matrix `U : Matrix ℕ ℕ R`. -/
noncomputable def upperInv (U : Matrix ℕ ℕ R) : Matrix ℕ ℕ R := Matrix.of (upperInvAux U)

/-- Entries of `upperInv U` strictly below the diagonal vanish. -/
theorem upperInv_apply_of_lt (U : Matrix ℕ ℕ R) {i j : ℕ} (hji : j < i) :
    upperInv U i j = 0 := by
  change upperInvAux U i j = 0
  rw [upperInvAux, ite_eq_left_iff.mpr fun h ↦ absurd hji h]

@[simp] theorem upperInv_diag (U : Matrix ℕ ℕ R) (i : ℕ) :
    upperInv U i i = Ring.inverse (U i i) := by
  change upperInvAux U i i = Ring.inverse (U i i)
  rw [upperInvAux, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Strictly superdiagonal entries of `upperInv U` satisfy the back-substitution recurrence over
`Finset.Ico i j`. -/
theorem upperInv_apply_of_gt (U : Matrix ℕ ℕ R) {i j : ℕ} (hij : i < j) :
    upperInv U i j = -(∑ k ∈ Finset.Ico i j, upperInv U i k * U k j) * Ring.inverse (U j j) := by
  change upperInvAux U i j =
    -(∑ k ∈ Finset.Ico i j, upperInvAux U i k * U k j) * Ring.inverse (U j j)
  rw [upperInvAux, ite_eq_right_iff.mpr fun h ↦ absurd h hij.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if i ≤ k then upperInvAux U i k * U k j else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- `upperInv U` is upper invertible whenever `U` is upper invertible. -/
theorem isUpperInvertible_upperInv {U : Matrix ℕ ℕ R} (hU : IsUpperInvertible U) :
    IsUpperInvertible (upperInv U) :=
  ⟨fun _ _ hji ↦ upperInv_apply_of_lt U hji,
    fun i ↦ by rw [upperInv_diag]; exact (hU.2 i).ringInverse⟩

/-- Left inverse identity: `mulFin (upperInv U) U = 1` for upper-invertible `U`. -/
theorem mulFin_upperInv_left {U : Matrix ℕ ℕ R} (hU : IsUpperInvertible U) :
    mulFin (upperInv U) U = 1 := by
  ext i j
  have hV := isUpperInvertible_upperInv hU
  rcases lt_trichotomy j i with hji | rfl | hij
  · rw [isUpperTriangular_mulFin hV.1 hU.1 hji, Matrix.one_apply_ne hji.ne']
  · rw [mulFin_apply_diag_of_isUpperTriangular hV.1 hU.1 j, upperInv_diag,
      Ring.inverse_mul_cancel _ (hU.2 j), Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij.ne, mulFin_eq_sum_of_isUpperTriangular _ hU.1 i j,
      Finset.sum_range_succ, sum_range_eq_Ico_of_lt _ fun k hk ↦ by
        rw [upperInv_apply_of_lt U hk, zero_mul],
      upperInv_apply_of_gt U hij, neg_mul, neg_mul, mul_assoc,
      Ring.inverse_mul_cancel _ (hU.2 j), mul_one, add_neg_cancel]

/-- Right inverse identity: `mulFin U (upperInv U) = 1` for upper-invertible `U`. -/
theorem mulFin_upperInv_right {U : Matrix ℕ ℕ R} (hU : IsUpperInvertible U) :
    mulFin U (upperInv U) = 1 := by
  ext i j
  let n : ℕ := max i j + 1
  let Uₙ : Matrix (Fin n) (Fin n) R := leadingSubmatrix U n
  let Vₙ : Matrix (Fin n) (Fin n) R := leadingSubmatrix (upperInv U) n
  let Dinv : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun k : Fin n ↦ Ring.inverse (U k.1 k.1)
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun k : Fin n ↦ U k.1 k.1
  have hDDinv : D * Dinv = 1 := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [D, Dinv, Ring.mul_inverse_cancel _ (hU.2 a.1)]
    · simp [D, Dinv, hab]
  have hDUtri : (Dinv * Uₙ).IsUpperTriangular := fun a b (hba : b < a) ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [Dinv, Uₙ, hU.1 (show b.1 < a.1 from hba)]
    · intro k _ hka; simp [Dinv, hka.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hDUdiag : ∀ k : Fin n, (Dinv * Uₙ) k k = 1 := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Dinv, Uₙ, Ring.inverse_mul_cancel _ (hU.2 k.1)]
    · intro m _ hmk; simp [Dinv, hmk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  obtain ⟨Yₙ, hDUY⟩ := finite_upperUnitriang_exists_right_inv hDUtri hDUdiag
  have hUY : Uₙ * (Yₙ * Dinv) = 1 := by
    calc Uₙ * (Yₙ * Dinv) = (D * Dinv) * (Uₙ * (Yₙ * Dinv)) := by rw [hDDinv, Matrix.one_mul]
      _ = D * ((Dinv * Uₙ) * Yₙ) * Dinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDUY, Matrix.mul_one, hDDinv]
  have hVU : Vₙ * Uₙ = 1 := by
    rw [← leadingSubmatrix_mulFin_of_isUpperTriangular (upperInv U) hU.1 n,
      mulFin_upperInv_left hU, leadingSubmatrix_one]
  have hVY : Vₙ = Yₙ * Dinv := by
    calc Vₙ = Vₙ * (Uₙ * (Yₙ * Dinv)) := by rw [hUY, Matrix.mul_one]
      _ = (Vₙ * Uₙ) * (Yₙ * Dinv) := (Matrix.mul_assoc _ _ _).symm
      _ = Yₙ * Dinv := by rw [hVU, Matrix.one_mul]
  have hsub := congrFun (congrFun (hVY ▸ hUY) ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [← leadingSubmatrix_mulFin_of_isUpperTriangular U (isUpperInvertible_upperInv hU).1 n,
    leadingSubmatrix_apply] at hsub
  simpa [Matrix.one_apply, Fin.ext_iff] using hsub

/-- Uniqueness of the left inverse of an upper-invertible matrix. -/
theorem eq_upperInv_of_mulFin_eq_one_left {U : Matrix ℕ ℕ R} (M : Matrix ℕ ℕ R)
    (hU : IsUpperInvertible U) (hMU : mulFin M U = 1) : M = upperInv U := by
  have hV := isUpperInvertible_upperInv hU
  calc M = mulFin M (mulFin U (upperInv U)) := by rw [mulFin_upperInv_right hU, mulFin_one_right]
    _ = mulFin (mulFin M U) (upperInv U) :=
        (mulFin_assoc_of_isColFinite M
          (isColFinite_of_isUpperTriangular hU.1) (isColFinite_of_isUpperTriangular hV.1)).symm
    _ = upperInv U := by rw [hMU, mulFin_one_left]

/-- Uniqueness of the left or right inverse of an upper-invertible matrix among upper-triangular
matrices. -/
theorem upperInv_unique {U M : Matrix ℕ ℕ R}
    (hU : IsUpperInvertible U) (hM : M.IsUpperTriangular)
    (hinv : mulFin U M = 1 ∨ mulFin M U = 1) : M = upperInv U := by
  rcases hinv with hUM | hMU
  · calc M = mulFin (mulFin (upperInv U) U) M := by rw [mulFin_upperInv_left hU, mulFin_one_left]
      _ = mulFin (upperInv U) (mulFin U M) :=
          mulFin_assoc_of_isColFinite (upperInv U)
            (isColFinite_of_isUpperTriangular hU.1) (isColFinite_of_isUpperTriangular hM)
      _ = upperInv U := by rw [hUM, mulFin_one_right]
  · exact eq_upperInv_of_mulFin_eq_one_left M hU hMU

@[simp] theorem upperInv_one : upperInv (1 : Matrix ℕ ℕ R) = 1 :=
  (eq_upperInv_of_mulFin_eq_one_left 1 isUpperInvertible_one (mulFin_one_left 1)).symm

end TriangularInverses

end SemiInfinite

/-- Any leading principal submatrix of a lower-triangular semi-infinite matrix is lower
triangular. -/
theorem IsLowerTriangular.leadingSubmatrix {R : Type*} [Zero R] {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (n : ℕ) : (SemiInfinite.leadingSubmatrix M n).IsLowerTriangular :=
  SemiInfinite.isLowerTriangular_leadingSubmatrix hM n

/-- Any leading principal submatrix of an upper-triangular semi-infinite matrix is upper
triangular. -/
theorem IsUpperTriangular.leadingSubmatrix {R : Type*} [Zero R] {M : Matrix ℕ ℕ R}
    (hM : M.IsUpperTriangular) (n : ℕ) : (SemiInfinite.leadingSubmatrix M n).IsUpperTriangular :=
  SemiInfinite.isUpperTriangular_leadingSubmatrix hM n

/-- Semi-infinite product preserves lower triangularity. -/
theorem IsLowerTriangular.mulFin {R : Type*} [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (SemiInfinite.mulFin A B).IsLowerTriangular :=
  SemiInfinite.isLowerTriangular_mulFin hA hB

/-- Semi-infinite product preserves upper triangularity. -/
theorem IsUpperTriangular.mulFin {R : Type*} [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (SemiInfinite.mulFin A B).IsUpperTriangular :=
  SemiInfinite.isUpperTriangular_mulFin hA hB

/-- Semi-infinite product preserves row-finiteness. -/
theorem IsRowFinite.mulFin {R : Type*} [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (SemiInfinite.mulFin A B).IsRowFinite :=
  SemiInfinite.isRowFinite_mulFin hA hB

/-- Semi-infinite product preserves column-finiteness. -/
theorem IsColFinite.mulFin {R : Type*} [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) :
    (SemiInfinite.mulFin A B).IsColFinite :=
  SemiInfinite.isColFinite_mulFin hA hB

end PaperLib.Matrix
