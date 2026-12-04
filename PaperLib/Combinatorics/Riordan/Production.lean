module

public import PaperLib.Combinatorics.Riordan.Sequence
public import PaperLib.LinearAlgebra.ColFiniteMatrix.LowerToeplitz

/-!
# Infinite Finitely-Supported Matrix Products and Riordan Production Matrices

This module develops general infinite matrix multiplication `Matrix.finsumMul` via finitely
supported sums, mixed row/column-finite triple-product associativity, compatibility with `n × n`
leading principal submatrices and first-row deletion on `ℕ × ℕ` matrices, symmetry of powers in the
canonical row-finite matrix ring `Matrix.RowFinite I R` (imported from
`PaperLib.LinearAlgebra.ColFiniteMatrix.LowerToeplitz`), and the production (Stieltjes) matrix
`Combinatorics.RiordanArray.productionMatrix` of a proper Riordan array over a commutative ring `R`.

## Main declarations

- **Infinite matrix multiplication and submatrix compatibility (`Matrix`)**: `Matrix.finsumMul`,
  `Matrix.finsumMul_def`, `Matrix.finsumMul_apply`, `Matrix.finsumMul_apply_eq_sum_finset_left`,
  `Matrix.finsumMul_apply_eq_sum_finset_right`, `Matrix.one_finsumMul`, `Matrix.finsumMul_one`,
  `Matrix.transpose_finsumMul`, `Matrix.finsumMul_assoc_of_isRowFinite_isColFinite`,
  `Matrix.IsRowFinite.finsumMul`, `Matrix.IsLowerTriangular.isRowFinite`,
  `Matrix.IsLowerTriangular.transpose_isColFinite`,
  `Matrix.IsLowerTriangular.finsumMul_eq_ltMul`, `Matrix.leadPrincipalSubmatrix`,
  `Matrix.leadPrincipalSubmatrix_def`, `Matrix.leadPrincipalSubmatrix_apply`,
  `Matrix.leadPrincipalSubmatrix_one`, `Matrix.leadPrincipalSubmatrix_transpose`,
  `Matrix.leadPrincipalSubmatrix_succ_eq_leadPrincipal`,
  `Matrix.IsLowerTriangular.leadPrincipalSubmatrix_finsumMul`,
  `Matrix.IsLowerTriangular.finsumMul_transpose_leadPrincipalSubmatrix`,
  `Matrix.IsLowerTriangular.leadPrincipalSubmatrix_finsumMul_transpose`,
  `Matrix.IsLowerTriangular.det_leadPrincipalSubmatrix`, `Matrix.deleteFirstRow`,
  `Matrix.deleteFirstRow_def`, `Matrix.deleteFirstRow_apply`,
  `Matrix.IsRowFinite.deleteFirstRow`, `Matrix.deleteFirstRow_finsumMul`.
- **Row-finite matrix product and symmetry bridge (`Matrix.RowFinite`)**:
  `Matrix.RowFinite.val_one`, `Matrix.RowFinite.val_mul`,
  `Matrix.RowFinite.val_pow_transpose_eq_self`.
- **Riordan row-finite embedding and production matrices (`Combinatorics.RiordanArray`)**:
  `Combinatorics.RiordanArray.toRowFinite`, `Combinatorics.RiordanArray.toRowFinite_def`,
  `Combinatorics.RiordanArray.toRowFinite_val`, `Combinatorics.RiordanArray.toRowFinite_val_apply`,
  `Combinatorics.RiordanArray.toRowFinite_one`, `Combinatorics.RiordanArray.toRowFinite_mul`,
  `Combinatorics.RiordanArray.toRowFinite_mul_inv`,
  `Combinatorics.RiordanArray.toRowFinite_inv_mul`,
  `Combinatorics.RiordanArray.productionMatrix`,
  `Combinatorics.RiordanArray.productionMatrix_def`,
  `Combinatorics.RiordanArray.toRowFinite_mul_productionMatrix`,
  `Combinatorics.RiordanArray.toMatrix_finsumMul_productionMatrix`,
  `Combinatorics.RiordanArray.toMatrix_ltMul_productionMatrix`,
  `Combinatorics.RiordanArray.eq_productionMatrix_of_toMatrix_finsumMul_eq`,
  `Combinatorics.RiordanArray.productionMatrix_val_apply_zero`,
  `Combinatorics.RiordanArray.productionMatrix_val_apply_succ`,
  `Combinatorics.RiordanArray.toRowFinite_mul_productionMatrix_pow_val_apply`,
  `Combinatorics.RiordanArray.entry_eq_constantCoeff_mul_productionMatrix_pow`,
  `Combinatorics.RiordanArray.entry_eq_productionMatrix_pow`,
  `Combinatorics.RiordanArray.productionMatrix_mul`,
  `Combinatorics.RiordanArray.productionMatrix_mul_pow`,
  `Combinatorics.RiordanArray.productionMatrix_pascal_val_apply`,
  `Combinatorics.RiordanArray.productionMatrix_catalan_val_apply`,
  `Combinatorics.RiordanArray.productionMatrix_catalan_int_two_zero_ne_zero_two`.
-/

@[expose] public section

universe u v

/-! ### 1. Infinite Matrix Multiplication, Principal Submatrices, and Row Deletion -/

namespace Matrix

section FinsumMul

variable {I : Type u} {R : Type v}

/-- Infinite matrix product `A.finsumMul B` of `(I × I)`-matrices over `R`, with `(i, j)`-entry
given by the finitely supported sum `∑ᶠ k : I, A i k * B k j`. -/
noncomputable def finsumMul [NonUnitalNonAssocSemiring R] (A B : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j

/-- Unfolding formula for `Matrix.finsumMul`. -/
theorem finsumMul_def [NonUnitalNonAssocSemiring R] (A B : Matrix I I R) :
    A.finsumMul B = Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j := rfl

/-- Entry evaluation for `Matrix.finsumMul`. -/
@[simp, grind =]
theorem finsumMul_apply [NonUnitalNonAssocSemiring R] (A B : Matrix I I R) (i j : I) :
    (A.finsumMul B) i j = ∑ᶠ k : I, A i k * B k j := rfl

/-- Finite-sum evaluation of `(A.finsumMul B) i j` when the `i`-th row support of `A` is contained
in `s`. -/
theorem finsumMul_apply_eq_sum_finset_left [NonUnitalNonAssocSemiring R] (A B : Matrix I I R)
    (i j : I) {s : Finset I} (hs : ∀ k : I, A i k ≠ 0 → k ∈ s) :
    (A.finsumMul B) i j = ∑ k ∈ s, A i k * B k j := by
  rw [finsumMul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

/-- Finite-sum evaluation of `(A.finsumMul B) i j` when the `j`-th column support of `B` is
contained in `s`. -/
theorem finsumMul_apply_eq_sum_finset_right [NonUnitalNonAssocSemiring R] (A B : Matrix I I R)
    (i j : I) {s : Finset I} (hs : ∀ k : I, B k j ≠ 0 → k ∈ s) :
    (A.finsumMul B) i j = ∑ k ∈ s, A i k * B k j := by
  rw [finsumMul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

/-- The identity matrix `1` is a left identity for `Matrix.finsumMul`. -/
@[simp]
theorem one_finsumMul [DecidableEq I] [NonAssocSemiring R] (A : Matrix I I R) :
    (1 : Matrix I I R).finsumMul A = A := by
  ext i j
  rw [finsumMul_apply_eq_sum_finset_left (1 : Matrix I I R) A i j (s := {i})]
  · simp
  · intro k hk; rw [Finset.mem_singleton]; by_contra hki
    exact hk (Matrix.one_apply_ne (Ne.symm hki))

/-- The identity matrix `1` is a right identity for `Matrix.finsumMul`. -/
@[simp]
theorem finsumMul_one [DecidableEq I] [NonAssocSemiring R] (A : Matrix I I R) :
    A.finsumMul (1 : Matrix I I R) = A := by
  ext i j
  rw [finsumMul_apply_eq_sum_finset_right A (1 : Matrix I I R) i j (s := {j})]
  · simp
  · intro k hk; rw [Finset.mem_singleton]; by_contra hkj
    exact hk (Matrix.one_apply_ne hkj)

/-- Over a commutative semiring, transposition reverses the order of `Matrix.finsumMul`. -/
theorem transpose_finsumMul [CommSemiring R] (A B : Matrix I I R) :
    (A.finsumMul B)ᵀ = Bᵀ.finsumMul Aᵀ := by
  ext i j; simp only [transpose_apply, finsumMul_apply, mul_comm]

/-- Mixed row/column-finite triple-product associativity: if `A` is row-finite and `C` is
column-finite, then `(A.finsumMul B).finsumMul C = A.finsumMul (B.finsumMul C)` for any
unrestricted `B`. -/
theorem finsumMul_assoc_of_isRowFinite_isColFinite [Semiring R] {A B C : Matrix I I R}
    (hA : A.IsRowFinite) (hC : C.IsColFinite) :
    (A.finsumMul B).finsumMul C = A.finsumMul (B.finsumMul C) := by
  classical
  ext i l
  let S : Finset I := (hA i).toFinset
  let T : Finset I := (hC l).toFinset
  have hS : ∀ j : I, A i j ≠ 0 → j ∈ S := fun j hj ↦ (hA i).mem_toFinset.mpr hj
  have hT : ∀ k : I, C k l ≠ 0 → k ∈ T := fun k hk ↦ (hC l).mem_toFinset.mpr hk
  rw [finsumMul_apply_eq_sum_finset_right (A.finsumMul B) C i l hT,
    finsumMul_apply_eq_sum_finset_left A (B.finsumMul C) i l hS]
  have hL :
      ∑ k ∈ T, (A.finsumMul B) i k * C k l =
        ∑ k ∈ T, ∑ j ∈ S, A i j * B j k * C k l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [finsumMul_apply_eq_sum_finset_left A B i k hS, Finset.sum_mul]
  have hR :
      ∑ j ∈ S, A i j * (B.finsumMul C) j l =
        ∑ j ∈ S, ∑ k ∈ T, A i j * B j k * C k l := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finsumMul_apply_eq_sum_finset_right B C j l hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  rw [hL, hR, Finset.sum_comm]

/-- The infinite product `A.finsumMul B` of two row-finite matrices over a semiring is
row-finite. -/
theorem IsRowFinite.finsumMul [Semiring R] {A B : Matrix I I R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) : (A.finsumMul B).IsRowFinite := by
  classical
  intro i
  let S : Finset I := (hA i).toFinset
  let U : Finset I := S.biUnion fun k ↦ (hB k).toFinset
  refine U.finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]
  by_contra hjU
  apply hj
  rw [finsumMul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hbkj : B k j = 0 := by
      by_contra hne
      exact hjU (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
    simp [hbkj]
  · have haik : A i k = 0 := by
      by_contra hne
      exact hkS ((hA i).mem_toFinset.mpr hne)
    simp [haik]

end FinsumMul

section NatMatrices

variable {R : Type u}

/-- Every lower-triangular `ℕ × ℕ` matrix is row-finite. -/
theorem IsLowerTriangular.isRowFinite' [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) : A.IsRowFinite := by
  intro i
  refine (Finset.range (i + 1)).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hki
  have hik : OrderDual.toDual k < OrderDual.toDual i :=
    OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_le (Nat.not_lt.mp hki))
  exact hk (hA hik)

/-- The transpose of a lower-triangular `ℕ × ℕ` matrix is column-finite. -/
theorem IsLowerTriangular.transpose_isColFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) : Aᵀ.IsColFinite := fun j ↦ hA.isRowFinite' j

/-- When `A : Matrix ℕ ℕ R` is lower triangular, `A.finsumMul B` coincides with the truncated
lower-triangular product `A.ltMul B`. -/
theorem IsLowerTriangular.finsumMul_eq_ltMul [NonUnitalNonAssocSemiring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (B : Matrix ℕ ℕ R) :
    A.finsumMul B = A.ltMul B := by
  ext i j
  rw [ltMul_apply]
  refine finsumMul_apply_eq_sum_finset_left A B i j fun k hk ↦ ?_
  rw [Finset.mem_range]
  by_contra hki
  have hik : OrderDual.toDual k < OrderDual.toDual i :=
    OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_le (Nat.not_lt.mp hki))
  exact hk (hA hik)

/-- The `n × n` leading principal submatrix of `A : Matrix ℕ ℕ R` (so `n = 0` gives the `0 × 0`
matrix). -/
def leadPrincipalSubmatrix (A : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.val Fin.val

/-- Unfolding formula for `Matrix.leadPrincipalSubmatrix`. -/
theorem leadPrincipalSubmatrix_def (A : Matrix ℕ ℕ R) (n : ℕ) :
    A.leadPrincipalSubmatrix n = A.submatrix Fin.val Fin.val := rfl

/-- Entry evaluation for `Matrix.leadPrincipalSubmatrix`. -/
@[simp, grind =]
theorem leadPrincipalSubmatrix_apply (A : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin n) :
    A.leadPrincipalSubmatrix n i j = A i.val j.val := rfl

/-- The `n × n` leading principal submatrix of `1 : Matrix ℕ ℕ R` is `1`. -/
@[simp]
theorem leadPrincipalSubmatrix_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix ℕ ℕ R).leadPrincipalSubmatrix n = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- Passing to `n × n` leading principal submatrices commutes with matrix transposition. -/
@[simp]
theorem leadPrincipalSubmatrix_transpose (A : Matrix ℕ ℕ R) (n : ℕ) :
    Aᵀ.leadPrincipalSubmatrix n = (A.leadPrincipalSubmatrix n)ᵀ := rfl

/-- At `n + 1`, `Matrix.leadPrincipalSubmatrix` agrees with `Matrix.leadPrincipal`. -/
theorem leadPrincipalSubmatrix_succ_eq_leadPrincipal (A : Matrix ℕ ℕ R) (n : ℕ) :
    A.leadPrincipalSubmatrix (n + 1) = A.leadPrincipal n := rfl

/-- When `A` is lower triangular, passing to `n × n` leading principal submatrices is
multiplicative for `Matrix.finsumMul` on the left:
`(A.finsumMul B).leadPrincipalSubmatrix n =
A.leadPrincipalSubmatrix n * B.leadPrincipalSubmatrix n`. -/
theorem IsLowerTriangular.leadPrincipalSubmatrix_finsumMul [NonUnitalNonAssocSemiring R]
    {A : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) (B : Matrix ℕ ℕ R) (n : ℕ) :
    (A.finsumMul B).leadPrincipalSubmatrix n =
      A.leadPrincipalSubmatrix n * B.leadPrincipalSubmatrix n := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => rw [hA.finsumMul_eq_ltMul]; exact hA.leadPrincipal_ltMul m

/-- Right-associated `n × n` principal submatrix compatibility for congruence by a lower-triangular
`ℕ × ℕ` matrix `L`:
`(L.finsumMul (M.finsumMul Lᵀ)).leadPrincipalSubmatrix n = L.leadPrincipalSubmatrix n *
M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ`. -/
theorem IsLowerTriangular.leadPrincipalSubmatrix_finsumMul_transpose [CommSemiring R]
    {L : Matrix ℕ ℕ R} (hL : L.IsLowerTriangular) (M : Matrix ℕ ℕ R) (n : ℕ) :
    (L.finsumMul (M.finsumMul Lᵀ)).leadPrincipalSubmatrix n =
      L.leadPrincipalSubmatrix n * M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ := by
  have hML : (M.finsumMul Lᵀ).leadPrincipalSubmatrix n =
      M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ := by
    have hT := hL.leadPrincipalSubmatrix_finsumMul Mᵀ n
    have hML_T : (M.finsumMul Lᵀ)ᵀ = L.finsumMul Mᵀ := by
      rw [transpose_finsumMul, transpose_transpose]
    calc
      (M.finsumMul Lᵀ).leadPrincipalSubmatrix n =
          (((M.finsumMul Lᵀ)ᵀ).leadPrincipalSubmatrix n)ᵀ := by
        rw [← leadPrincipalSubmatrix_transpose, transpose_transpose]
      _ = (L.leadPrincipalSubmatrix n * Mᵀ.leadPrincipalSubmatrix n)ᵀ := by rw [hML_T, hT]
      _ = M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ := by
        rw [transpose_mul, leadPrincipalSubmatrix_transpose, transpose_transpose]
  rw [hL.leadPrincipalSubmatrix_finsumMul (M.finsumMul Lᵀ) n, hML, Matrix.mul_assoc]

/-- Left-associated `n × n` principal submatrix compatibility for congruence by a lower-triangular
`ℕ × ℕ` matrix `L`:
`((L.finsumMul M).finsumMul Lᵀ).leadPrincipalSubmatrix n = L.leadPrincipalSubmatrix n *
M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ`. -/
theorem IsLowerTriangular.finsumMul_transpose_leadPrincipalSubmatrix [CommSemiring R]
    {L : Matrix ℕ ℕ R} (hL : L.IsLowerTriangular) (M : Matrix ℕ ℕ R) (n : ℕ) :
    ((L.finsumMul M).finsumMul Lᵀ).leadPrincipalSubmatrix n =
      L.leadPrincipalSubmatrix n * M.leadPrincipalSubmatrix n * (L.leadPrincipalSubmatrix n)ᵀ := by
  rw [finsumMul_assoc_of_isRowFinite_isColFinite hL.isRowFinite' hL.transpose_isColFinite]
  exact hL.leadPrincipalSubmatrix_finsumMul_transpose M n

/-- The determinant of the `n × n` leading principal submatrix of a lower-triangular `ℕ × ℕ`
matrix `L` over a commutative ring is the product of its first `n` diagonal entries. -/
theorem IsLowerTriangular.det_leadPrincipalSubmatrix [CommRing R] {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (n : ℕ) :
    (L.leadPrincipalSubmatrix n).det = ∏ i : Fin n, L i.val i.val :=
  det_of_isLowerTriangular (L.leadPrincipalSubmatrix n) fun _ _ hij ↦ hL hij

/-- First-row deletion operator on `ℕ × ℕ` matrices, sending row `n` to row `n + 1`:
`A.deleteFirstRow n k = A (n + 1) k`. -/
def deleteFirstRow (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R := Matrix.of fun n k ↦ A (n + 1) k

/-- Unfolding formula for `Matrix.deleteFirstRow`. -/
theorem deleteFirstRow_def (A : Matrix ℕ ℕ R) :
    A.deleteFirstRow = Matrix.of fun n k ↦ A (n + 1) k := rfl

/-- Entry evaluation for `Matrix.deleteFirstRow`. -/
@[simp, grind =]
theorem deleteFirstRow_apply (A : Matrix ℕ ℕ R) (n k : ℕ) :
    A.deleteFirstRow n k = A (n + 1) k := rfl

/-- Deleting the first row preserves row-finiteness. -/
theorem IsRowFinite.deleteFirstRow [Zero R] {A : Matrix ℕ ℕ R} (hA : A.IsRowFinite) :
    A.deleteFirstRow.IsRowFinite := fun n ↦ hA (n + 1)

/-- Deleting the first row commutes with `Matrix.finsumMul` on the left:
`(A.finsumMul B).deleteFirstRow = A.deleteFirstRow.finsumMul B`. -/
theorem deleteFirstRow_finsumMul [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) :
    (A.finsumMul B).deleteFirstRow = A.deleteFirstRow.finsumMul B := by
  ext n k; simp only [deleteFirstRow_apply, finsumMul_apply]

end NatMatrices

/-! ### 2. Row-Finite Matrix Product and Symmetry Bridge -/

namespace RowFinite

section Ring

variable {I : Type u} {R : Type v} [Ring R]

/-- Under `[DecidableEq I]`, the underlying matrix of `1 : RowFinite I R` is `1 : Matrix I I R`. -/
theorem val_one [DecidableEq I] : (1 : RowFinite I R).val = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_val_apply_ne hij, Matrix.one_apply_ne hij]

/-- Multiplication in `RowFinite I R` corresponds to `Matrix.finsumMul` on underlying matrices. -/
theorem val_mul (A B : RowFinite I R) : (A * B).val = A.val.finsumMul B.val := rfl

end Ring

section CommRing

variable {I : Type u} {R : Type v} [CommRing R]

/-- Over a commutative ring, all powers of a symmetric row-finite matrix `P` (`P.valᵀ = P.val`)
are symmetric. -/
theorem val_pow_transpose_eq_self {P : RowFinite I R}
    (hP : P.valᵀ = P.val) (n : ℕ) : (P ^ n).valᵀ = (P ^ n).val := by
  classical
  induction n with
  | zero => rw [pow_zero, val_one, transpose_one]
  | succ m ih =>
    have hL : (P ^ (m + 1)).valᵀ = (P.val.finsumMul (P ^ m).val)ᵀ := by
      rw [pow_succ', val_mul]
    have hR : (P ^ (m + 1)).val = (P ^ m).val.finsumMul P.val := by
      rw [pow_succ, val_mul]
    rw [hL, hR, transpose_finsumMul, ih, hP]

end CommRing

end RowFinite

end Matrix

/-! ### 3. Riordan Row-Finite Embedding and Production Matrices -/

namespace Combinatorics

open scoped PowerSeries

namespace RiordanArray

section Production

variable {R : Type*} [CommRing R]

/-- Embedding of a proper Riordan array `D : RiordanArray R` into the ring `Matrix.RowFinite ℕ R`
of row-finite `ℕ × ℕ` matrices. -/
noncomputable def toRowFinite (D : RiordanArray R) : Matrix.RowFinite ℕ R :=
  ⟨D.toMatrix, D.isLowerTriangular_toMatrix.isRowFinite'⟩

/-- Unfolding formula for `Combinatorics.RiordanArray.toRowFinite`. -/
theorem toRowFinite_def (D : RiordanArray R) :
    D.toRowFinite = ⟨D.toMatrix, D.isLowerTriangular_toMatrix.isRowFinite'⟩ := rfl

/-- Underlying `Matrix ℕ ℕ R` of `D.toRowFinite`. -/
@[simp]
theorem toRowFinite_val (D : RiordanArray R) :
    D.toRowFinite.val = D.toMatrix := rfl

/-- Entry evaluation for `Combinatorics.RiordanArray.toRowFinite`. -/
@[simp, grind =]
theorem toRowFinite_val_apply (D : RiordanArray R) (n k : ℕ) :
    D.toRowFinite.val n k = D.entry n k := rfl

/-- `Combinatorics.RiordanArray.toRowFinite` maps `1` to `1`. -/
@[simp]
theorem toRowFinite_one : (1 : RiordanArray R).toRowFinite = 1 := by
  apply Matrix.RowFinite.val_injective
  rw [toRowFinite_val, toMatrix_one, Matrix.RowFinite.val_one]

/-- `Combinatorics.RiordanArray.toRowFinite` preserves multiplication:
`(D₁ * D₂).toRowFinite = D₁.toRowFinite * D₂.toRowFinite`. -/
@[simp]
theorem toRowFinite_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).toRowFinite = D₁.toRowFinite * D₂.toRowFinite := by
  apply Matrix.RowFinite.val_injective
  rw [Matrix.RowFinite.val_mul, toRowFinite_val, toRowFinite_val, toRowFinite_val, toMatrix_mul,
    D₁.isLowerTriangular_toMatrix.finsumMul_eq_ltMul]

/-- Right inverse identity in `Matrix.RowFinite ℕ R`: `D.toRowFinite * D⁻¹.toRowFinite = 1`. -/
@[simp]
theorem toRowFinite_mul_inv (D : RiordanArray R) :
    D.toRowFinite * D⁻¹.toRowFinite = 1 := by
  rw [← toRowFinite_mul, mul_inv_cancel, toRowFinite_one]

/-- Left inverse identity in `Matrix.RowFinite ℕ R`: `D⁻¹.toRowFinite * D.toRowFinite = 1`. -/
@[simp]
theorem toRowFinite_inv_mul (D : RiordanArray R) :
    D⁻¹.toRowFinite * D.toRowFinite = 1 := by
  rw [← toRowFinite_mul, inv_mul_cancel, toRowFinite_one]

/-- The production (Stieltjes) matrix `P_D = M(D⁻¹) · \overline{M(D)}` of a proper Riordan array
`D`, realized inside the unital ring `Matrix.RowFinite ℕ R` of row-finite matrices. -/
noncomputable def productionMatrix (D : RiordanArray R) : Matrix.RowFinite ℕ R :=
  D⁻¹.toRowFinite *
    ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩

/-- Unfolding formula for `Combinatorics.RiordanArray.productionMatrix`. -/
theorem productionMatrix_def (D : RiordanArray R) :
    D.productionMatrix = D⁻¹.toRowFinite *
      ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩ :=
  rfl

/-- Defining row-finite matrix equation `M(D) · P_D = \overline{M(D)}`. -/
theorem toRowFinite_mul_productionMatrix (D : RiordanArray R) :
    D.toRowFinite * D.productionMatrix =
      ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩ := by
  let delD : Matrix.RowFinite ℕ R :=
    ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩
  change D.toRowFinite * (D⁻¹.toRowFinite * delD) = delD
  rw [← mul_assoc, toRowFinite_mul_inv, one_mul]

/-- Infinite matrix product form of `M(D) ·_{\infty} P_D = \overline{M(D)}`. -/
theorem toMatrix_finsumMul_productionMatrix (D : RiordanArray R) :
    D.toMatrix.finsumMul D.productionMatrix.val = D.toMatrix.deleteFirstRow := by
  have h := congrArg Matrix.RowFinite.val D.toRowFinite_mul_productionMatrix
  rw [Matrix.RowFinite.val_mul, toRowFinite_val] at h
  exact h

/-- Lower-triangular product form `M(D) ·_{\mathrm{LT}} P_D = \overline{M(D)}`. -/
theorem toMatrix_ltMul_productionMatrix (D : RiordanArray R) :
    D.toMatrix.ltMul D.productionMatrix.val = D.toMatrix.deleteFirstRow := by
  rw [← D.isLowerTriangular_toMatrix.finsumMul_eq_ltMul, D.toMatrix_finsumMul_productionMatrix]

/-- Uniqueness of the production matrix: any row-finite matrix `P` satisfying
`D.toMatrix.finsumMul P.val = D.toMatrix.deleteFirstRow` equals `D.productionMatrix`. -/
theorem eq_productionMatrix_of_toMatrix_finsumMul_eq (D : RiordanArray R)
    {P : Matrix.RowFinite ℕ R}
    (hP : D.toMatrix.finsumMul P.val = D.toMatrix.deleteFirstRow) :
    P = D.productionMatrix := by
  let delD : Matrix.RowFinite ℕ R :=
    ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩
  have hrf : D.toRowFinite * P = delD := by
    apply Matrix.RowFinite.val_injective
    rw [Matrix.RowFinite.val_mul, toRowFinite_val]
    exact hP
  calc
    P = 1 * P := (one_mul P).symm
    _ = (D⁻¹.toRowFinite * D.toRowFinite) * P := by rw [toRowFinite_inv_mul]
    _ = D⁻¹.toRowFinite * (D.toRowFinite * P) := mul_assoc _ _ _
    _ = D⁻¹.toRowFinite * delD := by rw [hrf]
    _ = D.productionMatrix := rfl

private theorem sum_range_shift_mul_aSeq (D : RiordanArray R) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), D.entry n m * (if k ≤ m then D.aSeq (m - k) else 0) =
      ∑ j ∈ Finset.range (n - k + 1), D.aSeq j * D.entry n (k + j) := by
  by_cases hkn : k ≤ n
  · have hsplit : n + 1 = k + (n - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero :
        ∑ m ∈ Finset.range k, D.entry n m * (if k ≤ m then D.aSeq (m - k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : ¬k ≤ m := by simp only [Finset.mem_range] at hm; omega
      simp [hlt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hsub, zero_add, Finset.sum_range_one, add_zero, D.entry_eq_zero_of_lt hlt, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : ¬k ≤ m := by simp only [Finset.mem_range] at hm; omega
    simp [hmk]

private noncomputable def candidateProductionMatrix (D : RiordanArray R) (c₀ : ℕ → R) :
    Matrix.RowFinite ℕ R :=
  ⟨Matrix.of fun j col ↦
      match col with
      | 0 => c₀ j
      | k + 1 => if k ≤ j then D.aSeq (j - k) else 0,
    fun j ↦ by
      refine (Finset.range (j + 2)).finite_toSet.subset fun col hcol ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      cases col with
      | zero => omega
      | succ k =>
        by_contra hkj
        have hnot : ¬k ≤ j := by omega
        exact hcol (by simp [Matrix.of_apply, hnot])⟩

private theorem candidateProductionMatrix_val_apply_zero (D : RiordanArray R) (c₀ : ℕ → R)
    (j : ℕ) : (candidateProductionMatrix D c₀).val j 0 = c₀ j := rfl

private theorem candidateProductionMatrix_val_apply_succ (D : RiordanArray R) (c₀ : ℕ → R)
    (j k : ℕ) :
    (candidateProductionMatrix D c₀).val j (k + 1) = if k ≤ j then D.aSeq (j - k) else 0 := rfl

/-- **Deutsch–Ferrari–Rinaldi $(Z, A)$-formula (columns `k + 1 ≥ 1`).** For every proper Riordan
array `D`, `D.productionMatrix.val j (k + 1) = if k ≤ j then D.aSeq (j - k) else 0`. -/
theorem productionMatrix_val_apply_succ (D : RiordanArray R) (j k : ℕ) :
    D.productionMatrix.val j (k + 1) = if k ≤ j then D.aSeq (j - k) else 0 := by
  let Q : Matrix.RowFinite ℕ R := candidateProductionMatrix D (fun m ↦ D.productionMatrix.val m 0)
  have hQ : Q = D.productionMatrix := by
    refine D.eq_productionMatrix_of_toMatrix_finsumMul_eq ?_
    rw [D.isLowerTriangular_toMatrix.finsumMul_eq_ltMul]; ext n col; cases col with
    | zero =>
      have hP := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) D.toMatrix_ltMul_productionMatrix
      simpa only [Matrix.ltMul_apply, Q, candidateProductionMatrix_val_apply_zero] using hP
    | succ k =>
      simp only [Matrix.ltMul_apply, toMatrix_apply, Matrix.deleteFirstRow_apply, Q,
        candidateProductionMatrix_val_apply_succ]
      rw [D.sum_range_shift_mul_aSeq n k, ← D.entry_succ_succ_eq_sum_aSeq n k]
  rw [← hQ]; rfl

/-- **Deutsch–Ferrari–Rinaldi $(Z, A)$-formula (column `0`).** For every normalized proper Riordan
array `D`, column `0` of `D.productionMatrix` is the $Z$-sequence `D.zSeq hD`. -/
theorem productionMatrix_val_apply_zero (D : RiordanArray R) (hD : D.IsNormalized) (j : ℕ) :
    D.productionMatrix.val j 0 = D.zSeq hD j := by
  let Q : Matrix.RowFinite ℕ R := candidateProductionMatrix D (D.zSeq hD)
  have hQ : Q = D.productionMatrix := by
    refine D.eq_productionMatrix_of_toMatrix_finsumMul_eq ?_
    rw [D.isLowerTriangular_toMatrix.finsumMul_eq_ltMul]; ext n col; cases col with
    | zero =>
      simp only [Matrix.ltMul_apply, toMatrix_apply, Matrix.deleteFirstRow_apply, Q,
        candidateProductionMatrix_val_apply_zero]
      rw [D.entry_succ_zero_eq_sum_zSeq hD n]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    | succ k =>
      simp only [Matrix.ltMul_apply, toMatrix_apply, Matrix.deleteFirstRow_apply, Q,
        candidateProductionMatrix_val_apply_succ]
      rw [D.sum_range_shift_mul_aSeq n k, ← D.entry_succ_succ_eq_sum_aSeq n k]
  rw [← hQ]; rfl

/-- **Row-power shift identity.** Multiplying `D.toRowFinite` on the right by the `m`-th power of
`D.productionMatrix` shifts row indices by `m`:
`(D.toRowFinite * (D.productionMatrix ^ m)).val n k = D.entry (n + m) k`. -/
theorem toRowFinite_mul_productionMatrix_pow_val_apply (D : RiordanArray R) (m n k : ℕ) :
    (D.toRowFinite * (D.productionMatrix ^ m)).val n k = D.entry (n + m) k := by
  let delD : Matrix.RowFinite ℕ R :=
    ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩
  have hprod : D.toRowFinite * D.productionMatrix = delD := D.toRowFinite_mul_productionMatrix
  induction m generalizing n with
  | zero =>
    rw [pow_zero, mul_one, Nat.add_zero, toRowFinite_val_apply]
  | succ m ih =>
    have hstep :
        D.toRowFinite * (D.productionMatrix ^ (m + 1)) = delD * (D.productionMatrix ^ m) := by
      rw [pow_succ', ← mul_assoc, hprod]
    have heval :
        (delD * (D.productionMatrix ^ m)).val n k =
          (D.toRowFinite * (D.productionMatrix ^ m)).val (n + 1) k := by
      have hdel_mat : delD.val = D.toMatrix.deleteFirstRow := rfl
      rw [Matrix.RowFinite.val_mul, hdel_mat, ← Matrix.deleteFirstRow_finsumMul,
        Matrix.deleteFirstRow_apply, ← toRowFinite_val, ← Matrix.RowFinite.val_mul]
    have hadd : n + 1 + m = n + (m + 1) := by omega
    rw [hstep, heval, ih (n + 1), hadd]

/-- **Row-power generation of Riordan entries.** Every entry of a proper Riordan array `D = (g, f)`
is recovered from row `0` of the `n`-th power of its production matrix via
`D.entry n k = g(0) * (D.productionMatrix ^ n).val 0 k`. -/
theorem entry_eq_constantCoeff_mul_productionMatrix_pow (D : RiordanArray R) (n k : ℕ) :
    D.entry n k = PowerSeries.constantCoeff D.g * (D.productionMatrix ^ n).val 0 k := by
  have h := D.toRowFinite_mul_productionMatrix_pow_val_apply n 0 k
  rw [zero_add] at h
  rw [← h, Matrix.RowFinite.mul_val_apply_eq_sum D.toRowFinite (D.productionMatrix ^ n) 0 k
    (s := {0})]
  · rw [Finset.sum_singleton, toRowFinite_val_apply, D.entry_diag 0, pow_zero, mul_one]
  · intro j hj; rw [Finset.mem_singleton]; by_contra hj0
    exact hj (D.entry_eq_zero_of_lt (Nat.pos_of_ne_zero hj0))

/-- **Normalized row-power generation.** When `D` is normalized (`g(0) = 1`),
`D.entry n k = (D.productionMatrix ^ n).val 0 k`. -/
theorem entry_eq_productionMatrix_pow {D : RiordanArray R} (hD : D.IsNormalized) (n k : ℕ) :
    D.entry n k = (D.productionMatrix ^ n).val 0 k := by
  rw [D.entry_eq_constantCoeff_mul_productionMatrix_pow n k, D.isNormalized_iff.mp hD, one_mul]

/-- **Production matrix of a Riordan group product.** For all `D, E : RiordanArray R`,
`(D * E).productionMatrix = E⁻¹.toRowFinite * D.productionMatrix * E.toRowFinite`. -/
theorem productionMatrix_mul (D E : RiordanArray R) :
    (D * E).productionMatrix = E⁻¹.toRowFinite * D.productionMatrix * E.toRowFinite := by
  let delDE : Matrix.RowFinite ℕ R :=
    ⟨(D * E).toMatrix.deleteFirstRow,
      (D * E).isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩
  let delD : Matrix.RowFinite ℕ R :=
    ⟨D.toMatrix.deleteFirstRow, D.isLowerTriangular_toMatrix.isRowFinite'.deleteFirstRow⟩
  have hdel : delDE = delD * E.toRowFinite := by
    apply Matrix.RowFinite.val_injective
    change (D * E).toMatrix.deleteFirstRow = D.toMatrix.deleteFirstRow.finsumMul E.toMatrix
    rw [toMatrix_mul, ← D.isLowerTriangular_toMatrix.finsumMul_eq_ltMul,
      Matrix.deleteFirstRow_finsumMul]
  change (D * E)⁻¹.toRowFinite * delDE = E⁻¹.toRowFinite * (D⁻¹.toRowFinite * delD) * E.toRowFinite
  rw [mul_inv_rev, toRowFinite_mul, hdel]; simp only [mul_assoc]

/-- **Powers of the production matrix of a Riordan product.** For all `D, E : RiordanArray R` and
every `m : ℕ`,
`(D * E).productionMatrix ^ m = E⁻¹.toRowFinite * (D.productionMatrix ^ m) * E.toRowFinite`. -/
theorem productionMatrix_mul_pow (D E : RiordanArray R) (m : ℕ) :
    (D * E).productionMatrix ^ m =
      E⁻¹.toRowFinite * (D.productionMatrix ^ m) * E.toRowFinite := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, toRowFinite_inv_mul]
  | succ m ih =>
    calc
      (D * E).productionMatrix ^ (m + 1)
        = (E⁻¹.toRowFinite * (D.productionMatrix ^ m) * E.toRowFinite) *
            (E⁻¹.toRowFinite * D.productionMatrix * E.toRowFinite) := by
          rw [pow_succ, ih, productionMatrix_mul]
      _ = E⁻¹.toRowFinite * (D.productionMatrix ^ m) *
            (E.toRowFinite * E⁻¹.toRowFinite) * D.productionMatrix * E.toRowFinite := by
          simp only [mul_assoc]
      _ = E⁻¹.toRowFinite * (D.productionMatrix ^ (m + 1)) * E.toRowFinite := by
          rw [toRowFinite_mul_inv, mul_one, mul_assoc E⁻¹.toRowFinite, ← pow_succ]

end Production

/-! ### 4. Canonical Production Matrices and Non-Symmetry Witness -/

section Examples

/-- Exact entry formula for the bidiagonal production matrix of Pascal's Riordan array `pascal R`:
`(pascal R).productionMatrix.val j k = 1` if `j = k ∨ k = j + 1`, and `0` otherwise. -/
theorem productionMatrix_pascal_val_apply (R : Type*) [CommRing R] (j k : ℕ) :
    (pascal R).productionMatrix.val j k = if j = k ∨ k = j + 1 then 1 else 0 := by
  cases k with
  | zero =>
    rw [productionMatrix_val_apply_zero (pascal R) (isNormalized_pascal R) j, zSeq_pascal]
    rcases j with _ | j <;> simp
  | succ k =>
    rw [productionMatrix_val_apply_succ, aSeq_pascal]
    by_cases hkj : k ≤ j
    · rw [ite_eq_left hkj]
      by_cases h01 : j - k = 0 ∨ j - k = 1
      · have hor : j = k + 1 ∨ k + 1 = j + 1 := by omega
        rw [ite_eq_left h01, ite_eq_left hor]
      · have hnor : ¬(j = k + 1 ∨ k + 1 = j + 1) := by omega
        rw [ite_eq_right h01, ite_eq_right hnor]
    · have hnor : ¬(j = k + 1 ∨ k + 1 = j + 1) := by omega
      rw [ite_eq_right hkj, ite_eq_right hnor]

/-- Exact entry formula for the lower-Hessenberg all-ones production matrix of the Catalan Riordan
array `catalan R`: `(catalan R).productionMatrix.val j k = 1` if `k ≤ j + 1`, and `0` otherwise. -/
theorem productionMatrix_catalan_val_apply (R : Type*) [CommRing R] (j k : ℕ) :
    (catalan R).productionMatrix.val j k = if k ≤ j + 1 then 1 else 0 := by
  cases k with
  | zero =>
    rw [productionMatrix_val_apply_zero (catalan R) (isNormalized_catalan R) j, zSeq_catalan]; simp
  | succ k =>
    rw [productionMatrix_val_apply_succ, aSeq_catalan]
    by_cases hkj : k ≤ j
    · rw [ite_eq_left hkj, ite_eq_left (Nat.succ_le_succ hkj)]
    · rw [ite_eq_right hkj, ite_eq_right (fun h ↦ hkj (Nat.le_of_succ_le_succ h))]

/-- Non-symmetry witness over `ℤ`: the production matrix of `catalan ℤ` satisfies
`(catalan ℤ).productionMatrix.val 2 0 ≠ (catalan ℤ).productionMatrix.val 0 2`. -/
theorem productionMatrix_catalan_int_two_zero_ne_zero_two :
    (catalan ℤ).productionMatrix.val 2 0 ≠ (catalan ℤ).productionMatrix.val 0 2 := by
  rw [productionMatrix_catalan_val_apply, productionMatrix_catalan_val_apply]; decide

end Examples

end RiordanArray

end Combinatorics
