/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Fiedler–Markham Combined Matrices and Matrix Reversal

This module develops the Fiedler–Markham combined matrix `PaperLib.Matrix.combined A := A ⊙ A⁻¹ᵀ`
over commutative rings and fields, together with matrix reversal `PaperLib.Matrix.reverse` (bridged
to `PaperLib.Matrix.reversal` from `PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic`) and concrete
low-dimensional sharpness results.

## Main declarations

* `PaperLib.Matrix.combined`, `PaperLib.Matrix.combined_def`, `PaperLib.Matrix.combined_apply`: the
  combined matrix `A ⊙ A⁻¹ᵀ` and its basic entrywise characterization.
* `PaperLib.Matrix.combined_one`, `PaperLib.Matrix.combined_diagonal`,
  `PaperLib.Matrix.combined_diagonal_of_isUnit`, `PaperLib.Matrix.combined_transpose`,
  `PaperLib.Matrix.combined_neg`, `PaperLib.Matrix.combined_smul_of_isUnit`,
  `PaperLib.Matrix.combined_map`, `PaperLib.Matrix.combined_submatrix_equiv_self`: functorial and
  invariance laws.
* `PaperLib.Matrix.combined_apply_mul_det`,
  `PaperLib.Matrix.det_smul_combined_eq_hadamard_cofactor`,
  `PaperLib.Matrix.combined_apply_eq_mul_cofactor_div_det`,
  `PaperLib.Matrix.combined_fin_succ_apply_mul_det`, `PaperLib.Matrix.combined_fin_succ_apply`,
  `PaperLib.Matrix.trace_combined_mul_det`, `PaperLib.Matrix.trace_combined`,
  `PaperLib.Matrix.trace_combined_fin_succ_mul_det`, `PaperLib.Matrix.trace_combined_fin_succ`:
  cofactor, minor, and trace formulas via `Matrix.cofactor`.
* `PaperLib.Matrix.sum_combined_row`, `PaperLib.Matrix.sum_combined_col`,
  `PaperLib.Matrix.combined_mulVec_one`, `PaperLib.Matrix.vecMul_one_combined`: unit row-sum and
  column-sum identities over any commutative ring when `IsUnit A.det`.
* `PaperLib.Matrix.reverse`, `PaperLib.Matrix.reverse_def`, `PaperLib.Matrix.reverse_apply`,
  `PaperLib.Matrix.reverse_eq_reversal_mul_mul_reversal`,
  `PaperLib.Matrix.reverse_transpose_eq_antitranspose`, `PaperLib.Matrix.reverseRingEquiv`,
  `PaperLib.Matrix.reverseGLAut`, `PaperLib.Matrix.combined_reverse`: anti-diagonal matrix
  reversal, its conjugation bridge to `PaperLib.Matrix.reversal`, induced ring and `GL`
  automorphisms, and commutation with `PaperLib.Matrix.combined`.
* `PaperLib.Matrix.hadamard_of_isUpperTriangular_of_isLowerTriangular`,
  `PaperLib.Matrix.combined_eq_one_of_isUpperTriangular`,
  `PaperLib.Matrix.combined_eq_one_of_isLowerTriangular`,
  `PaperLib.Matrix.combined_mul_of_isUpperTriangular`,
  `PaperLib.Matrix.combined_mul_of_isLowerTriangular`: Hadamard and combined-matrix identities for
  upper- and lower-triangular matrices.
* `PaperLib.Matrix.combined_eq_hadamard_self_of_mem_orthogonalGroup`,
  `PaperLib.Matrix.mem_orthogonalGroup_iff_combined_eq_hadamard_self_of_ne_zero`,
  `PaperLib.Matrix.mem_orthogonalGroup_iff_combined_eq_hadamard_self_fin_one`,
  `PaperLib.Matrix.mem_orthogonalGroup_iff_combined_eq_hadamard_self_fin_two`: Fiedler–Markham
  orthogonality characterizations.
* `PaperLib.Matrix.combined_fin_two`, `PaperLib.Matrix.trace_combined_fin_two`,
  `PaperLib.Matrix.det_combined_fin_two`, `PaperLib.Matrix.combined_fin_three_apply`: explicit
  `2 × 2` and `3 × 3` entry, trace, and determinant formulas.
* `PaperLib.Matrix.combined_eq_hadamard_self_not_mem_orthogonalGroup_fin_five`,
  `PaperLib.Matrix.exists_combined_mul_ne_of_isUpperTriangular_mul_isLowerTriangular`,
  `PaperLib.Matrix.exists_not_isUnit_hadamard_gl_fin_two`,
  `PaperLib.Matrix.zero_combined_eq_hadamard_zero_not_mem_orthogonalGroup`: rational
  non-orthogonality, mixed-triangular, Hadamard non-closure, and singular-matrix sharpness results.

## References

* C. R. Johnson and H. Shapiro, *Mathematical Aspects of the Relative Gain Array
  $(A \circ A^{-T})$*, SIAM J. Algebraic Discrete Methods, 1986, DOI: `10.1137/0607069`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI: `10.1017/cbo9780511840371`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Matrix

/-! ### 1. Definition and basic algebraic API of `PaperLib.Matrix.combined` -/

section CombinedBasic

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The Fiedler–Markham combined matrix `A ⊙ A⁻¹ᵀ` of a square matrix `A` over a commutative
ring. -/
@[expose]
noncomputable def combined (A : Matrix n n R) : Matrix n n R :=
  A ⊙ A⁻¹ᵀ

/-- Definitional expansion of `PaperLib.Matrix.combined`. -/
theorem combined_def (A : Matrix n n R) : combined A = A ⊙ A⁻¹ᵀ :=
  rfl

/-- Entrywise formula for `PaperLib.Matrix.combined`: `combined A i j = A i j * A⁻¹ j i`. -/
@[simp, grind =]
theorem combined_apply (A : Matrix n n R) (i j : n) : combined A i j = A i j * A⁻¹ j i :=
  rfl

/-- The combined matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem combined_one : combined (1 : Matrix n n R) = 1 := by
  simp [combined_def, hadamard_one]

/-- The combined matrix of a diagonal matrix `diagonal d` is `diagonal (d * Ring.inverse d)`. -/
theorem combined_diagonal (d : n → R) :
    combined (diagonal d) = diagonal (d * Ring.inverse d) := by
  rw [combined_def, inv_diagonal, diagonal_transpose, diagonal_hadamard_diagonal]

/-- The combined matrix of a diagonal matrix with unit diagonal entries is the identity matrix. -/
theorem combined_diagonal_of_isUnit {d : n → R} (hd : ∀ i, IsUnit (d i)) :
    combined (diagonal d) = 1 := by
  rw [combined_diagonal, diagonal_eq_one]
  exact Ring.mul_inverse_cancel d (Pi.isUnit_iff.mpr hd)

/-- Taking the combined matrix commutes with transposition. -/
@[simp]
theorem combined_transpose (A : Matrix n n R) : combined Aᵀ = (combined A)ᵀ := by
  rw [combined_def, combined_def, transpose_hadamard, ← transpose_nonsing_inv]

/-- Negating a matrix preserves its combined matrix. -/
@[simp]
theorem combined_neg (A : Matrix n n R) : combined (-A) = combined A := by
  have hinv : (-A)⁻¹ = -A⁻¹ := by
    by_cases hA : IsUnit A.det
    · refine inv_eq_right_inv ?_
      rw [neg_mul_neg, mul_nonsing_inv A hA]
    · have hneg : ¬ IsUnit (-A).det := by
        rw [det_neg, IsUnit.mul_iff, not_and]
        intro _
        exact hA
      rw [nonsing_inv_apply_not_isUnit _ hneg, nonsing_inv_apply_not_isUnit _ hA, neg_zero]
  ext i j
  simp [combined_apply, hinv]

/-- Scaling a matrix by a unit scalar leaves its combined matrix unchanged. -/
theorem combined_smul_of_isUnit {c : R} (hc : IsUnit c) (A : Matrix n n R) :
    combined (c • A) = combined A := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · exact Subsingleton.elim _ _
  have hdet : IsUnit (c • A).det ↔ IsUnit A.det := by
    rw [det_smul, IsUnit.mul_iff, and_iff_right (hc.pow _)]
  ext i j
  rw [combined_apply, combined_apply]
  by_cases hA : IsUnit A.det
  · have hinv : (c • A)⁻¹ = (↑hc.unit⁻¹ : R) • A⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc.mul_val_inv, one_smul,
        mul_nonsing_inv A hA]
    rw [hinv]
    change (c * A i j) * ((↑hc.unit⁻¹ : R) * A⁻¹ j i) = A i j * A⁻¹ j i
    calc
      c * A i j * (↑hc.unit⁻¹ * A⁻¹ j i) = (c * ↑hc.unit⁻¹) * (A i j * A⁻¹ j i) := by ring
      _ = A i j * A⁻¹ j i := by rw [hc.mul_val_inv, one_mul]
  · have hcA : ¬ IsUnit (c • A).det := hdet.not.mpr hA
    rw [nonsing_inv_apply_not_isUnit _ hcA, nonsing_inv_apply_not_isUnit _ hA]
    simp

/-- Applying a ring homomorphism entrywise commutes with `PaperLib.Matrix.combined` when
`IsUnit A.det`. -/
theorem combined_map {S : Type*} [CommRing S] (f : R →+* S) {A : Matrix n n R}
    (hA : IsUnit A.det) : combined (A.map f) = (combined A).map f := by
  have hmap_inv : (A.map f)⁻¹ = A⁻¹.map f := by
    refine inv_eq_right_inv ?_
    calc
      A.map f * A⁻¹.map f = (A * A⁻¹).map f := by
        simp only [← RingHom.mapMatrix_apply, map_mul]
      _ = (1 : Matrix n n R).map f := by rw [mul_nonsing_inv A hA]
      _ = 1 := by simp only [← RingHom.mapMatrix_apply, map_one]
  ext i j
  simp [combined_apply, hmap_inv]

/-- Symmetric reindexing by an equivalence commutes with `PaperLib.Matrix.combined`. -/
@[simp]
theorem combined_submatrix_equiv_self {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (A : Matrix n n R) :
    combined (A.submatrix e e) = (combined A).submatrix e e := by
  rw [combined_def, inv_submatrix_equiv, transpose_submatrix, ← submatrix_hadamard, ← combined_def]

end CombinedBasic

/-! ### 2. Cofactor, minor, and trace formulas -/

section CofactorFormulas

variable {n R K : Type*} [Fintype n] [DecidableEq n]

private lemma inv_apply_mul_det_eq_cofactor [CommRing R] {A : Matrix n n R} (hA : IsUnit A.det)
    (i j : n) : A⁻¹ j i * A.det = A.cofactor i j := by
  rw [nonsing_inv_apply A hA]
  change (↑hA.unit⁻¹ * A.adjugate j i) * A.det = A.cofactor i j
  rw [mul_right_comm, hA.val_inv_mul, one_mul, cofactor_apply]

/-- Multiplying `combined A i j` by `A.det` yields `A i j * A.cofactor i j` when
`IsUnit A.det`. -/
theorem combined_apply_mul_det [CommRing R] {A : Matrix n n R} (hA : IsUnit A.det) (i j : n) :
    combined A i j * A.det = A i j * A.cofactor i j := by
  rw [combined_apply, mul_assoc, inv_apply_mul_det_eq_cofactor hA]

/-- Scaling `combined A` by `A.det` yields `A ⊙ A.cofactor` when `IsUnit A.det`. -/
theorem det_smul_combined_eq_hadamard_cofactor [CommRing R] {A : Matrix n n R}
    (hA : IsUnit A.det) : A.det • combined A = A ⊙ A.cofactor := by
  ext i j
  change A.det * combined A i j = A i j * A.cofactor i j
  rw [mul_comm, combined_apply_mul_det hA]

/-- Over a field, `combined A i j = A i j * A.cofactor i j / A.det` whenever `A.det ≠ 0`. -/
theorem combined_apply_eq_mul_cofactor_div_det [Field K] {A : Matrix n n K} (hA : A.det ≠ 0)
    (i j : n) : combined A i j = A i j * A.cofactor i j / A.det := by
  rw [eq_div_iff hA, combined_apply_mul_det hA.isUnit]

/-- On `Fin (m + 1)` over a commutative ring,
`combined A i j * A.det = (-1) ^ (i + j) * A i j * det (A.submatrix i.succAbove j.succAbove)`
whenever `IsUnit A.det`. -/
theorem combined_fin_succ_apply_mul_det {m : ℕ} [CommRing R]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA : IsUnit A.det) (i j : Fin (m + 1)) :
    combined A i j * A.det =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A i j * (A.submatrix i.succAbove j.succAbove).det := by
  rw [combined_apply_mul_det hA, cofactor_eq_sign_mul_minor_det]
  ring

/-- On `Fin (m + 1)` over a field,
`combined A i j = (-1) ^ (i + j) * A i j * det (A.submatrix i.succAbove j.succAbove) / A.det`
whenever `A.det ≠ 0`. -/
theorem combined_fin_succ_apply {m : ℕ} [Field K]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A.det ≠ 0) (i j : Fin (m + 1)) :
    combined A i j =
      (-1 : K) ^ ((i : ℕ) + (j : ℕ)) * A i j * (A.submatrix i.succAbove j.succAbove).det /
        A.det := by
  rw [eq_div_iff hA, combined_fin_succ_apply_mul_det hA.isUnit]

/-- Over a commutative ring, `(combined A).trace * A.det = ∑ i, A i i * A.cofactor i i` when
`IsUnit A.det`. -/
theorem trace_combined_mul_det [CommRing R] {A : Matrix n n R} (hA : IsUnit A.det) :
    (combined A).trace * A.det = ∑ i, A i i * A.cofactor i i := by
  simp only [trace, diag_apply, Finset.sum_mul, combined_apply_mul_det hA]

/-- Over a field, `(combined A).trace = (∑ i, A i i * A.cofactor i i) / A.det` when
`A.det ≠ 0`. -/
theorem trace_combined [Field K] {A : Matrix n n K} (hA : A.det ≠ 0) :
    (combined A).trace = (∑ i, A i i * A.cofactor i i) / A.det := by
  rw [eq_div_iff hA, trace_combined_mul_det hA.isUnit]

/-- On `Fin (m + 1)` over a commutative ring,
`(combined A).trace * A.det = ∑ i, A i i * det (A.submatrix i.succAbove i.succAbove)` when
`IsUnit A.det`. -/
theorem trace_combined_fin_succ_mul_det {m : ℕ} [CommRing R]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA : IsUnit A.det) :
    (combined A).trace * A.det =
      ∑ i : Fin (m + 1), A i i * (A.submatrix i.succAbove i.succAbove).det := by
  rw [trace_combined_mul_det hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsign : (-1 : R) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [cofactor_eq_sign_mul_minor_det, hsign, one_mul]

/-- On `Fin (m + 1)` over a field,
`(combined A).trace = (∑ i, A i i * det (A.submatrix i.succAbove i.succAbove)) / A.det` when
`A.det ≠ 0`. -/
theorem trace_combined_fin_succ {m : ℕ} [Field K]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A.det ≠ 0) :
    (combined A).trace =
      (∑ i : Fin (m + 1), A i i * (A.submatrix i.succAbove i.succAbove).det) / A.det := by
  rw [eq_div_iff hA, trace_combined_fin_succ_mul_det hA.isUnit]

end CofactorFormulas

/-! ### 3. Row sums and column sums equal to `1` -/

section RowColSums

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Every row of `combined A` sums to `1` over any commutative ring when `IsUnit A.det`. -/
theorem sum_combined_row {A : Matrix n n R} (hA : IsUnit A.det) (i : n) :
    ∑ j, combined A i j = 1 := by
  calc
    ∑ j, combined A i j = ∑ j, A i j * A⁻¹ j i := by simp only [combined_apply]
    _ = (A * A⁻¹) i i := (_root_.Matrix.mul_apply (M := A) (N := A⁻¹)).symm
    _ = 1 := by rw [mul_nonsing_inv A hA, one_apply_eq]

/-- Every column of `combined A` sums to `1` over any commutative ring when `IsUnit A.det`. -/
theorem sum_combined_col {A : Matrix n n R} (hA : IsUnit A.det) (j : n) :
    ∑ i, combined A i j = 1 := by
  calc
    ∑ i, combined A i j = ∑ i, A⁻¹ j i * A i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [combined_apply, mul_comm]
    _ = (A⁻¹ * A) j j := (_root_.Matrix.mul_apply (M := A⁻¹) (N := A)).symm
    _ = 1 := by rw [nonsing_inv_mul A hA, one_apply_eq]

/-- The all-ones column vector is fixed by `combined A` when `IsUnit A.det`. -/
theorem combined_mulVec_one {A : Matrix n n R} (hA : IsUnit A.det) :
    combined A *ᵥ (1 : n → R) = 1 := by
  ext i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, sum_combined_row hA]

/-- The all-ones row vector is fixed on the right by `combined A` when `IsUnit A.det`. -/
theorem vecMul_one_combined {A : Matrix n n R} (hA : IsUnit A.det) :
    (1 : n → R) ᵥ* combined A = 1 := by
  ext j
  simp only [vecMul, dotProduct, Pi.one_apply, one_mul, sum_combined_col hA]

end RowColSums

/-! ### 4. Matrix reversal and reversal automorphisms -/

section Reversal

/-- Anti-diagonal matrix reversal on `Fin n`, reversing both rows and columns via `Fin.rev`. -/
@[expose]
def reverse {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.rev Fin.rev

/-- Definitional expansion of `PaperLib.Matrix.reverse`. -/
theorem reverse_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    reverse A = A.submatrix Fin.rev Fin.rev :=
  rfl

/-- Entrywise formula for `PaperLib.Matrix.reverse`. -/
@[simp, grind =]
theorem reverse_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    reverse A i j = A i.rev j.rev :=
  rfl

/-- `PaperLib.Matrix.reverse` coincides with conjugation by `PaperLib.Matrix.reversal n R` from
`PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic`. -/
theorem reverse_eq_reversal_mul_mul_reversal {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    reverse A = reversal n R * A * reversal n R := by
  rw [reverse_def, reversal_mul_mul_reversal]

/-- The transpose of `reverse A` equals `TauCeti`'s `Matrix.antitranspose`. -/
theorem reverse_transpose_eq_antitranspose {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    (reverse A)ᵀ = A.antitranspose := by
  ext i j
  simp

/-- Matrix reversal is an involution. -/
@[simp]
theorem reverse_reverse {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    reverse (reverse A) = A := by
  ext i j
  simp [reverse_apply]

/-- Reversal fixes the identity matrix. -/
@[simp]
theorem reverse_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    reverse (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp [reverse_apply, _root_.Matrix.one_apply]

/-- Reversal fixes the zero matrix. -/
@[simp]
theorem reverse_zero {n : ℕ} {R : Type*} [Zero R] :
    reverse (0 : Matrix (Fin n) (Fin n) R) = 0 :=
  rfl

/-- Reversal distributes over matrix addition. -/
@[simp]
theorem reverse_add {n : ℕ} {R : Type*} [Add R] (A B : Matrix (Fin n) (Fin n) R) :
    reverse (A + B) = reverse A + reverse B :=
  rfl

/-- Reversal commutes with matrix negation. -/
@[simp]
theorem reverse_neg {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) :
    reverse (-A) = -reverse A :=
  rfl

/-- Reversal distributes over matrix subtraction. -/
@[simp]
theorem reverse_sub {n : ℕ} {R : Type*} [Sub R] (A B : Matrix (Fin n) (Fin n) R) :
    reverse (A - B) = reverse A - reverse B :=
  rfl

/-- Reversal commutes with scalar multiplication. -/
@[simp]
theorem reverse_smul {n : ℕ} {S R : Type*} [SMul S R] (c : S) (A : Matrix (Fin n) (Fin n) R) :
    reverse (c • A) = c • reverse A :=
  rfl

/-- Reversal preserves matrix multiplication over any non-unital non-associative semiring. -/
@[simp]
theorem reverse_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    reverse (A * B) = reverse A * reverse B := by
  rw [reverse_def, reverse_def, reverse_def]
  exact (submatrix_mul_equiv A B Fin.revPerm Fin.revPerm Fin.revPerm).symm

/-- Reversal preserves Hadamard products. -/
@[simp]
theorem reverse_hadamard {n : ℕ} {R : Type*} [Mul R] (A B : Matrix (Fin n) (Fin n) R) :
    reverse (A ⊙ B) = reverse A ⊙ reverse B :=
  rfl

/-- Reversal commutes with matrix transposition. -/
@[simp]
theorem reverse_transpose {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    reverse Aᵀ = (reverse A)ᵀ :=
  rfl

/-- Reversal preserves determinants over any commutative ring. -/
@[simp]
theorem det_reverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (reverse A).det = A.det :=
  det_submatrix_equiv_self Fin.revPerm A

/-- Reversal commutes with matrix inversion over any commutative ring. -/
@[simp]
theorem reverse_inv {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    reverse A⁻¹ = (reverse A)⁻¹ := by
  rw [reverse_def, reverse_def]
  exact (inv_submatrix_equiv A Fin.revPerm Fin.revPerm).symm

/-- Matrix reversal as an involutive ring automorphism of `Matrix (Fin n) (Fin n) R`. -/
@[expose]
def reverseRingEquiv (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  map_mul' := reverse_mul
  map_add' := reverse_add

@[simp]
theorem reverseRingEquiv_apply {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) : reverseRingEquiv n R A = reverse A :=
  rfl

@[simp]
theorem reverseRingEquiv_symm (n : ℕ) (R : Type*) [NonAssocSemiring R] :
    (reverseRingEquiv n R).symm = reverseRingEquiv n R :=
  rfl

/-- Matrix reversal as an involutive group automorphism of `GL (Fin n) R`. -/
@[expose]
def reverseGLAut (n : ℕ) (R : Type*) [Semiring R] : MulAut (GL (Fin n) R) :=
  Units.mapEquiv (reverseRingEquiv n R).toMulEquiv

/-- Underlying matrix of `reverseGLAut n R g` is `reverse (g : Matrix _ _ R)`. -/
theorem coe_reverseGLAut {n : ℕ} {R : Type*} [Semiring R] (g : GL (Fin n) R) :
    (reverseGLAut n R g : Matrix (Fin n) (Fin n) R) = reverse (g : Matrix (Fin n) (Fin n) R) :=
  rfl

@[simp]
theorem reverseGLAut_apply_apply {n : ℕ} {R : Type*} [Semiring R] (g : GL (Fin n) R)
    (i j : Fin n) : reverseGLAut n R g i j = g i.rev j.rev :=
  rfl

@[simp]
theorem reverseGLAut_symm (n : ℕ) (R : Type*) [Semiring R] :
    (reverseGLAut n R).symm = reverseGLAut n R :=
  rfl

/-- Taking the combined matrix commutes with `PaperLib.Matrix.reverse`. -/
@[simp]
theorem combined_reverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    combined (reverse A) = reverse (combined A) := by
  rw [reverse_def, reverse_def]
  exact combined_submatrix_equiv_self Fin.revPerm A

end Reversal

/-! ### 5. Triangular matrices -/

section Triangular

variable {n R : Type*} [Fintype n] [LinearOrder n]

/-- The Hadamard product of an upper-triangular matrix and a lower-triangular matrix is diagonal,
equal to `diagonal A.diag * diagonal B.diag`. -/
theorem hadamard_of_isUpperTriangular_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix n n R} (hA : A.IsUpperTriangular) (hB : B.IsLowerTriangular) :
    A ⊙ B = diagonal A.diag * diagonal B.diag := by
  rw [diagonal_mul_diagonal]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hB hij, hij.ne]
  · simp
  · simp [hA hij, hij.ne']

/-- The combined matrix of an invertible upper-triangular matrix over a commutative ring is the
identity matrix. -/
theorem combined_eq_one_of_isUpperTriangular [CommRing R] {A : Matrix n n R}
    (hA : A.IsUpperTriangular) (hdet : IsUnit A.det) : combined A = 1 := by
  have hinvUnit := invertibleOfIsUnitDet A hdet
  have hinvTri : A⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hA
  have hinvT : A⁻¹ᵀ.IsLowerTriangular := hinvTri.transpose
  rw [combined_def, hadamard_of_isUpperTriangular_of_isLowerTriangular hA hinvT,
    diagonal_mul_diagonal]
  refine diagonal_eq_one.mpr (funext fun i ↦ ?_)
  have hdiag : A⁻¹ i i * A i i = 1 := inv_apply_diag_mul_of_isUpperTriangular hA i
  simpa [mul_comm] using hdiag

/-- The combined matrix of an invertible lower-triangular matrix over a commutative ring is the
identity matrix. -/
theorem combined_eq_one_of_isLowerTriangular [CommRing R] {A : Matrix n n R}
    (hA : A.IsLowerTriangular) (hdet : IsUnit A.det) : combined A = 1 := by
  have hT : Aᵀ.IsUpperTriangular := hA.transpose
  have hdetT : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hcombT : (combined A)ᵀ = 1 := by
    rw [← combined_transpose]
    exact combined_eq_one_of_isUpperTriangular hT hdetT
  simpa using congrArg _root_.Matrix.transpose hcombT

/-- Multiplicativity of `PaperLib.Matrix.combined` on invertible upper-triangular matrices. -/
theorem combined_mul_of_isUpperTriangular [CommRing R] {A B : Matrix n n R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (hAdet : IsUnit A.det) (hBdet : IsUnit B.det) :
    combined (A * B) = combined A * combined B := by
  have hAB : (A * B).IsUpperTriangular := hA.mul hB
  have hABdet : IsUnit (A * B).det := by rw [det_mul]; exact hAdet.mul hBdet
  rw [combined_eq_one_of_isUpperTriangular hAB hABdet,
    combined_eq_one_of_isUpperTriangular hA hAdet,
    combined_eq_one_of_isUpperTriangular hB hBdet, mul_one]

/-- Multiplicativity of `PaperLib.Matrix.combined` on invertible lower-triangular matrices. -/
theorem combined_mul_of_isLowerTriangular [CommRing R] {A B : Matrix n n R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular)
    (hAdet : IsUnit A.det) (hBdet : IsUnit B.det) :
    combined (A * B) = combined A * combined B := by
  have hAB : (A * B).IsLowerTriangular := hA.mul hB
  have hABdet : IsUnit (A * B).det := by rw [det_mul]; exact hAdet.mul hBdet
  rw [combined_eq_one_of_isLowerTriangular hAB hABdet,
    combined_eq_one_of_isLowerTriangular hA hAdet,
    combined_eq_one_of_isLowerTriangular hB hBdet, mul_one]

end Triangular

/-! ### 6. Orthogonal matrices (Fiedler–Markham characterization) -/

section Orthogonal

variable {n R K : Type*} [Fintype n] [DecidableEq n]

/-- Every orthogonal matrix satisfies `combined A = A ⊙ A`. -/
theorem combined_eq_hadamard_self_of_mem_orthogonalGroup [CommRing R] {A : Matrix n n R}
    (hA : A ∈ orthogonalGroup n R) : combined A = A ⊙ A := by
  have hmul : A * Aᵀ = 1 := (mem_orthogonalGroup_iff n R).mp hA
  rw [combined_def, inv_eq_right_inv hmul, transpose_transpose]

/-- Over a field, a matrix with no zero entries is orthogonal if and only if
`combined A = A ⊙ A`. -/
theorem mem_orthogonalGroup_iff_combined_eq_hadamard_self_of_ne_zero [Field K]
    {A : Matrix n n K} (hA : ∀ i j, A i j ≠ 0) :
    A ∈ orthogonalGroup n K ↔ combined A = A ⊙ A := by
  refine ⟨combined_eq_hadamard_self_of_mem_orthogonalGroup, fun hcomb ↦ ?_⟩
  have hdet : IsUnit A.det := by
    rcases isEmpty_or_nonempty n with hempty | ⟨⟨i₀⟩⟩
    · simp [det_isEmpty]
    · by_contra hnot
      have h0 : A⁻¹ = 0 := nonsing_inv_apply_not_isUnit A hnot
      have hii := congrFun (congrFun hcomb i₀) i₀
      rw [combined_apply, h0, _root_.Matrix.zero_apply, mul_zero, hadamard_apply,
        zero_eq_mul] at hii
      exact hii.elim (hA i₀ i₀) (hA i₀ i₀)
  rw [mem_orthogonalGroup_iff]
  suffices hinv : A⁻¹ = Aᵀ by
    rw [← hinv, mul_nonsing_inv A hdet]
  ext j i
  have hij := congrFun (congrFun hcomb i) j
  rw [combined_apply, hadamard_apply] at hij
  exact mul_left_cancel₀ (hA i j) hij

/-- Over any field, an invertible `1 × 1` matrix is orthogonal if and only if
`combined A = A ⊙ A`. -/
theorem mem_orthogonalGroup_iff_combined_eq_hadamard_self_fin_one [Field K]
    {A : Matrix (Fin 1) (Fin 1) K} (hdet : A.det ≠ 0) :
    A ∈ orthogonalGroup (Fin 1) K ↔ combined A = A ⊙ A := by
  refine mem_orthogonalGroup_iff_combined_eq_hadamard_self_of_ne_zero fun i j ↦ ?_
  fin_cases i; fin_cases j
  simpa [det_fin_one] using hdet

/-- Over any field (of arbitrary characteristic), an invertible `2 × 2` matrix is orthogonal if
and only if `combined A = A ⊙ A`, without any nonzero-entry restriction. -/
theorem mem_orthogonalGroup_iff_combined_eq_hadamard_self_fin_two [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det ≠ 0) :
    A ∈ orthogonalGroup (Fin 2) K ↔ combined A = A ⊙ A := by
  refine ⟨combined_eq_hadamard_self_of_mem_orthogonalGroup, fun hcomb ↦ ?_⟩
  have hunit : IsUnit A.det := hdet.isUnit
  have hinv : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [nonsing_inv_apply A hunit]
    simp [Units.val_inv_eq_inv_val]
  have h00 := congrFun (congrFun hcomb 0) 0
  have h01 := congrFun (congrFun hcomb 0) 1
  have h10 := congrFun (congrFun hcomb 1) 0
  have h11 := congrFun (congrFun hcomb 1) 1
  simp only [combined_apply, hinv, adjugate_fin_two, hadamard_apply] at h00 h01 h10 h11
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  set Δ := A.det
  have hΔ : Δ = a * d - b * c := det_fin_two A
  have h00' : a * (Δ⁻¹ * d) = a * a := by simpa using h00
  have h01' : b * (Δ⁻¹ * -c) = b * b := by simpa using h01
  have h10' : c * (Δ⁻¹ * -b) = c * c := by simpa using h10
  have h11' : d * (Δ⁻¹ * a) = d * d := by simpa using h11
  have horth : a * a + b * b = 1 ∧ a * c + b * d = 0 ∧ c * c + d * d = 1 := by
    by_cases ha : a = 0
    · have hΔbc : Δ = -(b * c) := by rw [hΔ, ha, zero_mul, zero_sub]
      have hbc0 : b * c ≠ 0 := by
        intro h0
        apply hdet
        rw [hΔbc, h0, neg_zero]
      have hb0 : b ≠ 0 := left_ne_zero_of_mul hbc0
      have hc0 : c ≠ 0 := right_ne_zero_of_mul hbc0
      have hd : d = 0 := mul_self_eq_zero.mp (by simpa [ha] using h11'.symm)
      have hb_sq : b * b = 1 := by
        have h2 : Δ⁻¹ * -c = b := mul_left_cancel₀ hb0 h01'
        have h3 : Δ * b = -c := by rw [← h2, mul_inv_cancel_left₀ hdet]
        rw [hΔbc] at h3
        have h4 : b * b * c = c := by
          have := congrArg Neg.neg h3
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h5 : (b * b - 1) * c = 0 := by
          calc
            (b * b - 1) * c = b * b * c - c := by ring
            _ = 0 := sub_eq_zero.mpr h4
        exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right hc0)
      have hc_sq : c * c = 1 := by
        have h2 : Δ⁻¹ * -b = c := mul_left_cancel₀ hc0 h10'
        have h3 : Δ * c = -b := by rw [← h2, mul_inv_cancel_left₀ hdet]
        rw [hΔbc] at h3
        have h4 : c * c * b = b := by
          have := congrArg Neg.neg h3
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h5 : (c * c - 1) * b = 0 := by
          calc
            (c * c - 1) * b = c * c * b - b := by ring
            _ = 0 := sub_eq_zero.mpr h4
        exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right hb0)
      refine ⟨by simp [ha, hb_sq], by simp [ha, hd], by simp [hd, hc_sq]⟩
    · have hd0 : d ≠ 0 := by
        intro hd
        exact ha (mul_self_eq_zero.mp (by simpa [hd] using h00'.symm))
      have hd_eq : d = a * Δ := by
        have h1 : Δ⁻¹ * d = a := mul_left_cancel₀ ha h00'
        calc
          d = Δ * (Δ⁻¹ * d) := (mul_inv_cancel_left₀ hdet d).symm
          _ = a * Δ := by rw [h1, mul_comm]
      have ha_eq : a = d * Δ := by
        have h1 : Δ⁻¹ * a = d := mul_left_cancel₀ hd0 h11'
        calc
          a = Δ * (Δ⁻¹ * a) := (mul_inv_cancel_left₀ hdet a).symm
          _ = d * Δ := by rw [h1, mul_comm]
      have hΔsq : Δ ^ 2 = 1 := by
        have h1 : a * Δ ^ 2 = a := by
          calc
            a * Δ ^ 2 = (a * Δ) * Δ := by ring
            _ = d * Δ := by rw [hd_eq]
            _ = a := ha_eq.symm
        have h2 : a * (Δ ^ 2 - 1) = 0 := by
          calc
            a * (Δ ^ 2 - 1) = a * Δ ^ 2 - a := by ring
            _ = 0 := sub_eq_zero.mpr h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha)
      by_cases hb : b = 0
      · have hc : c = 0 := mul_self_eq_zero.mp (by simpa [hb] using h10'.symm)
        have hΔad : Δ = a * d := by rw [hΔ, hb, hc, zero_mul, sub_zero]
        have ha_sq : a * a = 1 := by
          have h1 : a * a * d = d := by
            calc
              a * a * d = a * (a * d) := by ring
              _ = a * Δ := by rw [← hΔad]
              _ = d := hd_eq.symm
          have h2 : (a * a - 1) * d = 0 := by
            calc
              (a * a - 1) * d = a * a * d - d := by ring
              _ = 0 := sub_eq_zero.mpr h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd0)
        have hd_sq : d * d = 1 := by
          have h1 : d * d * a = a := by
            calc
              d * d * a = d * (a * d) := by ring
              _ = d * Δ := by rw [← hΔad]
              _ = a := ha_eq.symm
          have h2 : (d * d - 1) * a = 0 := by
            calc
              (d * d - 1) * a = d * d * a - a := by ring
              _ = 0 := sub_eq_zero.mpr h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right ha)
        refine ⟨by simp [hb, ha_sq], by simp [hb, hc], by simp [hc, hd_sq]⟩
      · have hc_eq : c = -b * Δ := by
          have h1 : Δ⁻¹ * -c = b := mul_left_cancel₀ hb h01'
          have h2 : -c = Δ * b := by
            calc
              -c = Δ * (Δ⁻¹ * -c) := (mul_inv_cancel_left₀ hdet (-c)).symm
              _ = Δ * b := by rw [h1]
          calc
            c = -(-c) := (neg_neg c).symm
            _ = -(Δ * b) := by rw [h2]
            _ = -b * Δ := by ring
        have hsum_ab : a * a + b * b = 1 := by
          have h1 : (a * a + b * b) * Δ = Δ := by
            calc
              (a * a + b * b) * Δ = a * (a * Δ) - b * (-b * Δ) := by ring
              _ = a * d - b * c := by rw [← hd_eq, ← hc_eq]
              _ = Δ := hΔ.symm
          have h2 : (a * a + b * b - 1) * Δ = 0 := by
            calc
              (a * a + b * b - 1) * Δ = (a * a + b * b) * Δ - Δ := by ring
              _ = 0 := sub_eq_zero.mpr h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hdet)
        have hacbd : a * c + b * d = 0 := by
          rw [hc_eq, hd_eq]
          ring
        have hsum_cd : c * c + d * d = 1 := by
          calc
            c * c + d * d = (-b * Δ) * (-b * Δ) + (a * Δ) * (a * Δ) := by rw [hc_eq, hd_eq]
            _ = (a * a + b * b) * Δ ^ 2 := by ring
            _ = 1 * 1 := by rw [hsum_ab, hΔsq]
            _ = 1 := one_mul 1
        exact ⟨hsum_ab, hacbd, hsum_cd⟩
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using horth.1
  · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using horth.2.1
  · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using horth.2.1
  · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using horth.2.2

end Orthogonal

/-! ### 7. Explicit `Fin 2` and `Fin 3` entry formulas -/

section LowDim

variable {R K : Type*}

/-- Over any commutative ring with `IsUnit A.det`, `A.det • combined A` for
`A : Matrix (Fin 2) (Fin 2) R` is the bisymmetric matrix
`[[A 0 0 * A 1 1, -(A 0 1 * A 1 0)], [-(A 0 1 * A 1 0), A 0 0 * A 1 1]]`. -/
theorem det_smul_combined_fin_two [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}
    (hA : IsUnit A.det) :
    A.det • combined A =
      Matrix.of ![![A 0 0 * A 1 1, -(A 0 1 * A 1 0)], ![-(A 0 1 * A 1 0), A 0 0 * A 1 1]] := by
  rw [det_smul_combined_eq_hadamard_cofactor hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cofactor_apply, adjugate_fin_two] <;> ring

/-- Explicit `2 × 2` combined matrix formula over a field when `A.det ≠ 0`. -/
theorem combined_fin_two [Field K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    combined A =
      Matrix.of
        ![![A 0 0 * A 1 1 / A.det, -(A 0 1 * A 1 0) / A.det],
          ![-(A 0 1 * A 1 0) / A.det, A 0 0 * A 1 1 / A.det]] := by
  have hsmul := det_smul_combined_fin_two hA.isUnit
  ext i j
  have hij := congrFun (congrFun hsmul i) j
  change A.det * combined A i j = _ at hij
  fin_cases i <;> fin_cases j
  · exact (eq_div_iff hA).mpr (by simpa [mul_comm] using hij)
  · exact (eq_div_iff hA).mpr (by simpa [mul_comm] using hij)
  · exact (eq_div_iff hA).mpr (by simpa [mul_comm] using hij)
  · exact (eq_div_iff hA).mpr (by simpa [mul_comm] using hij)

/-- Explicit trace formula for a `2 × 2` combined matrix over a field when `A.det ≠ 0`. -/
theorem trace_combined_fin_two [Field K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    (combined A).trace = 2 * (A 0 0 * A 1 1) / A.det := by
  rw [combined_fin_two hA, trace_fin_two]
  simp [two_mul, add_div]

/-- Explicit determinant formula for a `2 × 2` combined matrix over a field when `A.det ≠ 0`. -/
theorem det_combined_fin_two [Field K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    (combined A).det = (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det := by
  rw [combined_fin_two hA, det_fin_two]
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
  simp only [of_apply, cons_val_zero, cons_val_one]
  field_simp
  rw [hdet]
  ring

/-- Explicit `3 × 3` entrywise combined matrix formula in terms of complementary `2 × 2` minors
over a field when `A.det ≠ 0`. -/
theorem combined_fin_three_apply [Field K] {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    (i j : Fin 3) :
    combined A i j =
      (-1 : K) ^ ((i : ℕ) + (j : ℕ)) * A i j *
        (A (i.succAbove 0) (j.succAbove 0) * A (i.succAbove 1) (j.succAbove 1) -
          A (i.succAbove 0) (j.succAbove 1) * A (i.succAbove 1) (j.succAbove 0)) / A.det := by
  rw [combined_fin_succ_apply hA i j, det_fin_two]
  rfl

end LowDim

/-! ### 8. Concrete rational sharpness counterexamples -/

section Sharpness

/-- Concrete `Fin 5` non-orthogonal matrix `(1 / 2) • (J₅ - I₅)` over `ℚ` satisfying
`combined A = A ⊙ A`, showing the necessity of nonzero entries (or `n ≤ 2`) in the
Fiedler–Markham orthogonal characterization. -/
theorem combined_eq_hadamard_self_not_mem_orthogonalGroup_fin_five :
    let A : Matrix (Fin 5) (Fin 5) ℚ := (1 / 2 : ℚ) • (Matrix.of (fun _ _ ↦ 1) - 1)
    A.det ≠ 0 ∧ A ∉ orthogonalGroup (Fin 5) ℚ ∧ combined A = A ⊙ A := by
  intro A
  let J : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 5) (Fin 5) ℚ := (1 / 2 : ℚ) • (J - (4 : ℚ) • 1)
  have hJJ : J * J = (5 : ℚ) • J := by
    ext i j
    simp [J, _root_.Matrix.mul_apply]
  have hAB : A * B = 1 := by
    have hAdef : A = (1 / 2 : ℚ) • (J - 1) := rfl
    rw [hAdef, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, one_mul,
      mul_smul_comm, mul_one, hJJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J] <;> norm_num
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hmul := congrArg _root_.Matrix.det hAB
    rw [det_mul, h0, zero_mul, det_one] at hmul
    exact zero_ne_one hmul
  have hAinv : A⁻¹ = B := inv_eq_right_inv hAB
  have hnotOrth : A ∉ orthogonalGroup (Fin 5) ℚ := by
    rw [mem_orthogonalGroup_iff]
    intro horth
    have h01 := congrFun (congrFun horth 0) 1
    simp only [A, _root_.Matrix.mul_apply, transpose_apply, Fin.sum_univ_five] at h01
    norm_num at h01
  have hcomb : combined A = A ⊙ A := by
    ext i j
    rw [combined_apply, hAinv, hadamard_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B, J]
  exact ⟨hAdet, hnotOrth, hcomb⟩

/-- Mixed upper-triangular × lower-triangular `2 × 2` counterexample over `ℚ` showing that
`PaperLib.Matrix.combined` is not multiplicative in general. -/
theorem exists_combined_mul_ne_of_isUpperTriangular_mul_isLowerTriangular :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
      A.IsUpperTriangular ∧ B.IsLowerTriangular ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
        combined (A * B) ≠ combined A * combined B := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]
  have hA : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [A]
  have hB : B.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [B]
  have hAdet : A.det ≠ 0 := by rw [det_fin_two]; norm_num [A]
  have hBdet : B.det ≠ 0 := by rw [det_fin_two]; norm_num [B]
  have hABdet : (A * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hAdet hBdet
  refine ⟨A, B, hA, hB, hAdet, hBdet, ?_⟩
  rw [combined_eq_one_of_isUpperTriangular hA hAdet.isUnit,
    combined_eq_one_of_isLowerTriangular hB hBdet.isUnit, mul_one]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [combined_fin_two hABdet] at h00
  simp only [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, one_apply_eq] at h00
  norm_num [det_fin_two] at h00

/-- Non-closure of `GL (Fin 2) ℚ` under Hadamard multiplication, demonstrated by invertible
matrices with all entries nonzero whose Hadamard product is singular. -/
theorem exists_not_isUnit_hadamard_gl_fin_two :
    ∃ A B : GL (Fin 2) ℚ,
      (∀ i j, (A : Matrix (Fin 2) (Fin 2) ℚ) i j ≠ 0) ∧
        (∀ i j, (B : Matrix (Fin 2) (Fin 2) ℚ) i j ≠ 0) ∧
        ¬ IsUnit ((A : Matrix (Fin 2) (Fin 2) ℚ) ⊙ (B : Matrix (Fin 2) (Fin 2) ℚ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![1, -1]]
  have hMdet : M.det ≠ 0 := by rw [det_fin_two]; norm_num [M]
  let A : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero M hMdet
  let N : Matrix (Fin 2) (Fin 2) ℚ := M⁻¹ᵀ
  have hNdet : N.det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv]
    simp [Ring.inverse_eq_inv', hMdet]
  let B : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero N hNdet
  have hB_eq : (B : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]] := by
    have hMinv : M * Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, _root_.Matrix.mul_apply] <;> norm_num
    change M⁻¹ᵀ = _
    rw [inv_eq_right_inv hMinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A, M]
  · intro i j; rw [hB_eq]; fin_cases i <;> fin_cases j <;> norm_num
  · intro hunit
    have hdet : ((A : Matrix (Fin 2) (Fin 2) ℚ) ⊙ (B : Matrix (Fin 2) (Fin 2) ℚ)).det ≠ 0 :=
      ((isUnit_iff_isUnit_det _).mp hunit).ne_zero
    have heq : (A : Matrix (Fin 2) (Fin 2) ℚ) ⊙ (B : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
      rw [hB_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, M]; norm_num
    rw [heq, det_fin_two] at hdet
    norm_num at hdet

/-- Sharpness counterexample for the nonsingularity hypothesis in the `2 × 2` orthogonal
characterization: `0 : Matrix (Fin 2) (Fin 2) ℚ` satisfies `combined 0 = 0 ⊙ 0` yet is not
orthogonal. -/
theorem zero_combined_eq_hadamard_zero_not_mem_orthogonalGroup :
    combined (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0 ⊙ 0 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℚ) ∉ orthogonalGroup (Fin 2) ℚ := by
  refine ⟨?_, ?_⟩
  · simp [combined_def]
  · rw [mem_orthogonalGroup_iff]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00

end Sharpness

end PaperLib.Matrix
