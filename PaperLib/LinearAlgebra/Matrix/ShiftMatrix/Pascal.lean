/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Upper Pascal Matrices, Falling-Factorial Similarity, Rotations, and Kronecker Blocks

Extends `PaperLib.LinearAlgebra.Matrix.ShiftMatrix` with upper Pascal matrices
`PaperLib.Matrix.upperShiftPascal` and their power formula, falling-factorial transition matrices
`PaperLib.Matrix.fallingFactorialMatrix` and scaled Jordan conjugators
`PaperLib.Matrix.pascalJordanConj`, `2 × 2` rotation-dilation and real rotation matrices
`PaperLib.Matrix.rotMatrix2` / `PaperLib.Matrix.realRotMatrix`, and Kronecker block-shift
conjugation via `PaperLib.Matrix.blockDiagPow`.

## Main definitions

* `PaperLib.Matrix.upperShiftPascal`: the `n × n` upper triangular Pascal matrix.
* `PaperLib.Matrix.fallingBasisPoly`, `PaperLib.Matrix.fallingFactorialMatrix`,
  `PaperLib.Matrix.pascalJordanConj`: normalized falling-factorial basis polynomials, their
  transition matrix, and scaled Jordan conjugators.
* `PaperLib.Matrix.rotMatrix2`, `PaperLib.Matrix.realRotMatrix`: `2 × 2` rotation-dilation and
  real counterclockwise rotation matrices.
* `PaperLib.Matrix.kroneckerReindexGL`, `PaperLib.Matrix.blockDiagPow`: `GL`-lifted reindexed
  Kronecker products and block-diagonal power conjugators.

## Main results

* `PaperLib.Matrix.isUpperUnitriangular_upperShiftPascal`, `PaperLib.Matrix.det_upperShiftPascal`,
  `PaperLib.Matrix.isUnit_upperShiftPascal`, `PaperLib.Matrix.upperShiftPascal_pow_apply`:
  unitriangularity, invertibility, and power formula for upper Pascal matrices.
* `PaperLib.Matrix.fallingFactorialMatrix_conj_upperShiftPascal`,
  `PaperLib.Matrix.smul_upperShiftPascal_conj`,
  `PaperLib.Matrix.exists_gl_conj_smul_upperShiftPascal`: Jordan similarity of upper Pascal
  matrices over characteristic-zero fields.
* `PaperLib.Matrix.rotMatrix2_pow`, `PaperLib.Matrix.realRotMatrix_pow`,
  `PaperLib.Matrix.realRotMatrix_charpoly`: power formulas and Cayley–Hamilton identity for
  planar rotations.
* `PaperLib.Matrix.blockDiagPow_mul_kroneckerReindex_mul_inv`,
  `PaperLib.Matrix.exists_gl_conj_kroneckerReindex_upperShiftPascal`,
  `PaperLib.Matrix.exists_gl_conj_kroneckerReindex_upperShiftPascal_smul`: Kronecker block-shift
  and Pascal–Kronecker similarity in `GL`.

## References

* R. Brawer and M. Pirovino, *The linear algebra of the Pascal matrix*, Linear Algebra Appl.
  **174** (1992), 13–23, DOI: `10.1016/0024-3795(92)90038-c`.
* G. S. Call and D. J. Velleman, *Pascal's Matrices*, Amer. Math. Monthly **100** (1993),
  372–376, DOI: `10.1080/00029890.1993.11990415`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Kronecker
open Polynomial TauCeti

/-! ### 1. Upper Pascal matrices -/

section UpperPascal

/-- The `n × n` upper Pascal matrix over `R`, with `(i, j)` entry `((j : ℕ).choose i : R)`. -/
def upperShiftPascal {R : Type*} [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ ((j : ℕ).choose i : R)

/-- Definitional expansion of `PaperLib.Matrix.upperShiftPascal`. -/
theorem upperShiftPascal_def {R : Type*} [Semiring R] (n : ℕ) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun (i j : Fin n) ↦ ((j : ℕ).choose i : R) := by rfl

/-- Entrywise formula for `PaperLib.Matrix.upperShiftPascal`. -/
@[simp, grind =] theorem upperShiftPascal_apply {R : Type*} [Semiring R] (n : ℕ) (i j : Fin n) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) R) i j = ((j : ℕ).choose i : R) := by rfl

/-- Entries strictly below the main diagonal of `PaperLib.Matrix.upperShiftPascal n` vanish. -/
theorem upperShiftPascal_eq_zero_of_lt {R : Type*} [Semiring R] {n : ℕ} {i j : Fin n}
    (hij : j < i) : (upperShiftPascal n : Matrix (Fin n) (Fin n) R) i j = 0 := by
  rw [upperShiftPascal_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]

/-- Diagonal entries of `PaperLib.Matrix.upperShiftPascal n` equal `1`. -/
theorem upperShiftPascal_diag {R : Type*} [Semiring R] (n : ℕ) (i : Fin n) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) R) i i = 1 := by
  rw [upperShiftPascal_apply, Nat.choose_self, Nat.cast_one]

/-- `PaperLib.Matrix.upperShiftPascal n` is upper unitriangular over any semiring. -/
theorem isUpperUnitriangular_upperShiftPascal {R : Type*} [Semiring R] (n : ℕ) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular :=
  (isUpperUnitriangular_def _).2
    ⟨fun _ _ hij ↦ upperShiftPascal_eq_zero_of_lt hij, fun i ↦ upperShiftPascal_diag n i⟩

/-- Over any commutative ring, `PaperLib.Matrix.upperShiftPascal n` has determinant `1`. -/
@[simp] theorem det_upperShiftPascal {R : Type*} [CommRing R] (n : ℕ) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) R).det = 1 :=
  (isUpperUnitriangular_upperShiftPascal n).det_eq_one

/-- `PaperLib.Matrix.upperShiftPascal n` is a unit over any ring. -/
theorem isUnit_upperShiftPascal {R : Type*} [Ring R] (n : ℕ) :
    IsUnit (upperShiftPascal n : Matrix (Fin n) (Fin n) R) := by
  have hnil := (isUpperUnitriangular_upperShiftPascal (R := R) n).isNilpotent_sub_one
  rw [← sub_add_cancel (upperShiftPascal n : Matrix (Fin n) (Fin n) R) 1]; exact hnil.isUnit_add_one

/-- Left multiplication by `PaperLib.Matrix.upperShiftPascal n` evaluates
`∑ j ≥ i, (j.choose i : R) * v j`. -/
theorem upperShiftPascal_mulVec_apply {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    ((upperShiftPascal n : Matrix (Fin n) (Fin n) R) *ᵥ v) i =
      ∑ j ∈ Finset.Ici i, ((j : ℕ).choose i : R) * v j := by
  rw [mulVec, dotProduct]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Finset.mem_Ici, not_le] at hj
  rw [← upperShiftPascal_apply (R := R) n i j, upperShiftPascal_eq_zero_of_lt hj, zero_mul]

private lemma coeff_comp_X_add_one_eq_upperShiftPascal_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (p : R[X]) (hp : p.natDegree < n) (i : Fin n) :
    (p.comp (X + 1)).coeff i =
      ∑ l : Fin n, (upperShiftPascal n : Matrix (Fin n) (Fin n) R) i l * p.coeff l := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p hp]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_one_pow]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [upperShiftPascal_apply, mul_comm]

/-- Exact entrywise power formula for `PaperLib.Matrix.upperShiftPascal n`:
`((upperShiftPascal n) ^ k) i j = (k : R) ^ ((j : ℕ) - i) * ((j : ℕ).choose i : R)` over any
commutative semiring `R` and for all `k : ℕ`, `i, j : Fin n`. -/
theorem upperShiftPascal_pow_apply {R : Type*} [CommSemiring R] (n k : ℕ) (i j : Fin n) :
    ((upperShiftPascal n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      (k : R) ^ ((j : ℕ) - i) * ((j : ℕ).choose i : R) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simpa [Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm] using
      (Polynomial.coeff_X_add_C_pow (0 : R) j i).symm
  | succ k ih =>
    have hdeg : ((X + C (k : R)) ^ (j : ℕ)).natDegree < n := by
      have h1 : (X + C (k : R)).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
        (by simpa [Polynomial.natDegree_C] using Polynomial.natDegree_X_le (R := R))
      exact lt_of_le_of_lt
        ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)) (by simp)
    rw [pow_succ', Matrix.mul_apply]; simp_rw [ih, ← Polynomial.coeff_X_add_C_pow (k : R) j]
    rw [← coeff_comp_X_add_one_eq_upperShiftPascal_mul _ hdeg i, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← C_1, ← map_add,
      show (1 : R) + (k : R) = ((k + 1 : ℕ) : R) by push_cast; ring, Polynomial.coeff_X_add_C_pow]

end UpperPascal

/-! ### 2. Falling-factorial transition matrix and Jordan similarity -/

section FallingBasisPoly

/-- The `k`-th normalized falling-factorial basis polynomial `(k!)⁻¹ • descPochhammer K k`. -/
noncomputable def fallingBasisPoly (K : Type*) [Field K] (k : ℕ) : K[X] :=
  ((k.factorial : K))⁻¹ • descPochhammer K k

/-- Definitional expansion of `PaperLib.Matrix.fallingBasisPoly`. -/
theorem fallingBasisPoly_def (K : Type*) [Field K] (k : ℕ) :
    fallingBasisPoly K k = ((k.factorial : K))⁻¹ • descPochhammer K k := by rfl

/-- The `0`-th falling-factorial basis polynomial is `1`. -/
@[simp] theorem fallingBasisPoly_zero (K : Type*) [Field K] :
    fallingBasisPoly K 0 = 1 := by simp [fallingBasisPoly]

/-- The `k`-th falling-factorial basis polynomial has degree `k` in characteristic zero. -/
@[simp] theorem natDegree_fallingBasisPoly (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (fallingBasisPoly K k).natDegree = k := by
  have hk : ((k.factorial : K))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [fallingBasisPoly_def, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hk,
    TauCeti.descPochhammer_natDegree]

/-- The leading coefficient of `PaperLib.Matrix.fallingBasisPoly K k` is `(k! : K)⁻¹`. -/
@[simp] theorem fallingBasisPoly_coeff_self (K : Type*) [Field K] (k : ℕ) :
    (fallingBasisPoly K k).coeff k = ((k.factorial : K))⁻¹ := by
  rw [fallingBasisPoly_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  conv_lhs => rhs; arg 2; rw [← TauCeti.descPochhammer_natDegree (R := K) k]
  rw [Polynomial.coeff_natDegree, (TauCeti.monic_descPochhammer k).leadingCoeff, mul_one]

/-- Higher coefficients (`k < i`) of `PaperLib.Matrix.fallingBasisPoly K k` vanish. -/
theorem fallingBasisPoly_coeff_eq_zero_of_lt (K : Type*) [Field K] [CharZero K] {k i : ℕ}
    (hki : k < i) : (fallingBasisPoly K k).coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_fallingBasisPoly] using hki)

/-- Pascal's identity: `(fallingBasisPoly K (k + 1)).comp (X + 1) =
fallingBasisPoly K (k + 1) + fallingBasisPoly K k`. -/
theorem fallingBasisPoly_succ_comp (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (fallingBasisPoly K (k + 1)).comp (X + 1) =
      fallingBasisPoly K (k + 1) + fallingBasisPoly K k := by
  have h1 : (descPochhammer K (k + 1)).comp (X + 1) = (X + 1) * descPochhammer K k := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
      add_sub_cancel_right, comp_X]
  have h2 : (X + 1 : K[X]) * descPochhammer K k =
      descPochhammer K (k + 1) + ((k + 1 : ℕ) : K) • descPochhammer K k := by
    rw [descPochhammer_succ_right, Polynomial.smul_eq_C_mul, ← C_eq_natCast, Nat.cast_add_one,
      map_add, map_natCast, map_one]; ring
  have hk1 : (((k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [fallingBasisPoly_def, smul_comp, h1, h2, smul_add, smul_smul, Nat.factorial_succ,
    Nat.cast_mul, mul_inv, mul_assoc, mul_left_comm _ (k.factorial : K)⁻¹, inv_mul_cancel₀ hk1,
    mul_one]; rfl
end FallingBasisPoly

section FallingFactorial
variable {K : Type*} [Field K]

/-- The `n × n` upper-triangular transition matrix collecting
`PaperLib.Matrix.fallingBasisPoly K j`. -/
noncomputable def fallingFactorialMatrix (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun (i j : Fin n) ↦ (fallingBasisPoly K j).coeff i

/-- Definitional expansion of `PaperLib.Matrix.fallingFactorialMatrix`. -/
theorem fallingFactorialMatrix_def (n : ℕ) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K) =
      Matrix.of fun (i j : Fin n) ↦ (fallingBasisPoly K j).coeff i := by rfl

/-- Entrywise formula for `PaperLib.Matrix.fallingFactorialMatrix`. -/
@[simp, grind =] theorem fallingFactorialMatrix_apply (n : ℕ) (i j : Fin n) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K) i j =
      (fallingBasisPoly K j).coeff i := by rfl

/-- The scaled falling-factorial conjugator `fallingFactorialMatrix n * diag(1, μ⁻¹, μ⁻², ...)`. -/
noncomputable def pascalJordanConj (n : ℕ) (μ : K) : Matrix (Fin n) (Fin n) K :=
  fallingFactorialMatrix n * Matrix.diagonal fun k : Fin n ↦ μ⁻¹ ^ (k : ℕ)

/-- Definitional expansion of `PaperLib.Matrix.pascalJordanConj`. -/
theorem pascalJordanConj_def (n : ℕ) (μ : K) :
    pascalJordanConj n μ =
      fallingFactorialMatrix n * Matrix.diagonal fun k : Fin n ↦ μ⁻¹ ^ (k : ℕ) := by rfl

/-- Entrywise formula for `PaperLib.Matrix.pascalJordanConj`. -/
@[simp, grind =] theorem pascalJordanConj_apply (n : ℕ) (μ : K) (i j : Fin n) :
    pascalJordanConj n μ i j = (fallingBasisPoly K j).coeff i * μ⁻¹ ^ (j : ℕ) := by
  rw [pascalJordanConj_def, Matrix.mul_diagonal, fallingFactorialMatrix_apply]

/-- Diagonal entries of `PaperLib.Matrix.fallingFactorialMatrix n` equal `(j! : K)⁻¹`. -/
theorem fallingFactorialMatrix_diag (n : ℕ) (j : Fin n) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K) j j = (((j : ℕ).factorial : K))⁻¹ :=
  fallingBasisPoly_coeff_self K j

section FallingFactorialCharZero
variable [CharZero K]

/-- `PaperLib.Matrix.fallingFactorialMatrix n` is upper triangular over any
characteristic-zero field. -/
theorem isUpperTriangular_fallingFactorialMatrix (n : ℕ) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  Matrix.matrixOfPolynomials_isUpperTriangular (fun j : Fin n ↦ fallingBasisPoly K j)
    fun j ↦ (natDegree_fallingBasisPoly K j).le

/-- The determinant of `PaperLib.Matrix.fallingFactorialMatrix n` is `∏ j : Fin n, (j! : K)⁻¹`. -/
theorem det_fallingFactorialMatrix (n : ℕ) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K).det =
      ∏ j : Fin n, (((j : ℕ).factorial : K))⁻¹ := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_fallingFactorialMatrix n)]; simp

/-- The determinant of `PaperLib.Matrix.fallingFactorialMatrix n` is nonzero. -/
theorem det_fallingFactorialMatrix_ne_zero (n : ℕ) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
  rw [det_fallingFactorialMatrix]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j : ℕ)))

/-- `PaperLib.Matrix.fallingFactorialMatrix n` is a unit over any characteristic-zero field. -/
theorem isUnit_fallingFactorialMatrix (n : ℕ) :
    IsUnit (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_fallingFactorialMatrix_ne_zero n))

/-- Intertwining identity between `PaperLib.Matrix.upperShiftPascal n` and
`1 + TauCeti.superdiagonalShift n` via `PaperLib.Matrix.fallingFactorialMatrix n`. -/
theorem upperShiftPascal_mul_fallingFactorialMatrix (n : ℕ) :
    (upperShiftPascal n : Matrix (Fin n) (Fin n) K) * fallingFactorialMatrix n =
      fallingFactorialMatrix n * (1 + TauCeti.superdiagonalShift n) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j; rw [Matrix.mul_apply]; simp_rw [fallingFactorialMatrix_apply]
    rw [← coeff_comp_X_add_one_eq_upperShiftPascal_mul (fallingBasisPoly K j)
      (by simp only [natDegree_fallingBasisPoly]; exact j.isLt) i,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, fallingFactorialMatrix_apply]
    cases j using Fin.cases with
    | zero =>
      have hmul : ((fallingFactorialMatrix (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
          (TauCeti.superdiagonalShift (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) i 0 = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [TauCeti.superdiagonalShift_apply]
      simp [hmul]
    | succ k =>
      have hmul : ((fallingFactorialMatrix (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
          (TauCeti.superdiagonalShift (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) i k.succ =
          (fallingFactorialMatrix (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i k.castSucc := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k.castSucc]
        · simp [TauCeti.superdiagonalShift_apply, Fin.val_castSucc]
        · intro l _ hl; simp [TauCeti.superdiagonalShift_apply, show (k : ℕ) ≠ l from
            fun heq ↦ hl (Fin.ext (by rw [Fin.val_castSucc]; exact heq.symm))]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      rw [hmul, fallingFactorialMatrix_apply, Fin.val_succ, Fin.val_castSucc,
        fallingBasisPoly_succ_comp, Polynomial.coeff_add]

/-- Conjugating `PaperLib.Matrix.upperShiftPascal n` by
`PaperLib.Matrix.fallingFactorialMatrix n` yields `1 + TauCeti.superdiagonalShift n`. -/
theorem fallingFactorialMatrix_conj_upperShiftPascal (n : ℕ) :
    (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K)⁻¹ * upperShiftPascal n *
        fallingFactorialMatrix n = 1 + TauCeti.superdiagonalShift n := by
  have hdet : IsUnit (fallingFactorialMatrix n : Matrix (Fin n) (Fin n) K).det :=
    isUnit_iff_ne_zero.mpr (det_fallingFactorialMatrix_ne_zero n)
  rw [Matrix.mul_assoc, upperShiftPascal_mul_fallingFactorialMatrix, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- When `μ ≠ 0`, `PaperLib.Matrix.pascalJordanConj n μ` has nonzero determinant. -/
theorem det_pascalJordanConj_ne_zero (n : ℕ) {μ : K} (hμ : μ ≠ 0) :
    (pascalJordanConj n μ).det ≠ 0 := by
  rw [pascalJordanConj_def, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (det_fallingFactorialMatrix_ne_zero n)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (inv_ne_zero hμ))

/-- When `μ ≠ 0`, `PaperLib.Matrix.pascalJordanConj n μ` is a unit in `Matrix (Fin n) (Fin n) K`. -/
theorem isUnit_pascalJordanConj (n : ℕ) {μ : K} (hμ : μ ≠ 0) : IsUnit (pascalJordanConj n μ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_pascalJordanConj_ne_zero n hμ))

private lemma smul_upperShiftPascal_mul_pascalJordanConj (n : ℕ) {μ : K} (hμ : μ ≠ 0) :
    (μ • (upperShiftPascal n : Matrix (Fin n) (Fin n) K)) * pascalJordanConj n μ =
      pascalJordanConj n μ * (μ • 1 + TauCeti.superdiagonalShift n) := by
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun k : Fin n ↦ μ⁻¹ ^ (k : ℕ)
  have hmid : (μ • (1 + (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K))) * D =
      D * (μ • 1 + TauCeti.superdiagonalShift n) := by
    ext i j; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, TauCeti.superdiagonalShift_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · by_cases hsucc : (j : ℕ) = (i : ℕ) + 1
      · simp [hij, hsucc, pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ]
      · simp [hij, hsucc]
  rw [pascalJordanConj_def, Matrix.smul_mul, ← Matrix.mul_assoc,
    upperShiftPascal_mul_fallingFactorialMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_smul, ← Matrix.smul_mul, hmid, ← Matrix.mul_assoc]

/-- For `μ ≠ 0`, conjugating `μ • upperShiftPascal n` by `P = pascalJordanConj n μ` yields
`μ • 1 + TauCeti.superdiagonalShift n`. -/
theorem smul_upperShiftPascal_conj (n : ℕ) {μ : K} (hμ : μ ≠ 0) :
    (pascalJordanConj n μ)⁻¹ * (μ • upperShiftPascal n) * pascalJordanConj n μ =
      μ • 1 + TauCeti.superdiagonalShift n := by
  have hdet : IsUnit (pascalJordanConj n μ).det :=
    isUnit_iff_ne_zero.mpr (det_pascalJordanConj_ne_zero n hμ)
  rw [Matrix.mul_assoc, smul_upperShiftPascal_mul_pascalJordanConj n hμ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Existence of `P : GL (Fin n) K` conjugating `μ • upperShiftPascal n` to
`μ • 1 + TauCeti.superdiagonalShift n` whenever `μ ≠ 0`. -/
theorem exists_gl_conj_smul_upperShiftPascal (n : ℕ) {μ : K} (hμ : μ ≠ 0) :
    ∃ P : GL (Fin n) K,
      P⁻¹.1 * (μ • upperShiftPascal n) * P.1 = μ • 1 + TauCeti.superdiagonalShift n := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (pascalJordanConj n μ)
    (det_pascalJordanConj_ne_zero n hμ), ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_inv]; exact smul_upperShiftPascal_conj n hμ

end FallingFactorialCharZero

end FallingFactorial

/-! ### 3. Two-by-two rotation-dilation and real rotation matrices -/

section RotationMatrix

/-- The `2 × 2` rotation-dilation matrix `[[c, -s], [s, c]]` over a ring `R`. -/
def rotMatrix2 {R : Type*} [Ring R] (c s : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 => c | 0, 1 => -s | 1, 0 => s | _, _ => c

/-- Definitional expansion of `PaperLib.Matrix.rotMatrix2`. -/
theorem rotMatrix2_def {R : Type*} [Ring R] (c s : R) :
    rotMatrix2 c s = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => c | 0, 1 => -s | 1, 0 => s | _, _ => c := by rfl

/-- Top-left entry of `PaperLib.Matrix.rotMatrix2 c s`. -/
@[simp, grind =] theorem rotMatrix2_apply_zero_zero {R : Type*} [Ring R] (c s : R) :
    rotMatrix2 c s 0 0 = c := by rfl

/-- Top-right entry of `PaperLib.Matrix.rotMatrix2 c s`. -/
@[simp, grind =] theorem rotMatrix2_apply_zero_one {R : Type*} [Ring R] (c s : R) :
    rotMatrix2 c s 0 1 = -s := by rfl

/-- Bottom-left entry of `PaperLib.Matrix.rotMatrix2 c s`. -/
@[simp, grind =] theorem rotMatrix2_apply_one_zero {R : Type*} [Ring R] (c s : R) :
    rotMatrix2 c s 1 0 = s := by rfl

/-- Bottom-right entry of `PaperLib.Matrix.rotMatrix2 c s`. -/
@[simp, grind =] theorem rotMatrix2_apply_one_one {R : Type*} [Ring R] (c s : R) :
    rotMatrix2 c s 1 1 = c := by rfl

/-- `PaperLib.Matrix.rotMatrix2 1 0` is the identity matrix. -/
@[simp] theorem rotMatrix2_one_zero {R : Type*} [Ring R] : rotMatrix2 (1 : R) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Over any commutative ring, `(rotMatrix2 c s).det = c ^ 2 + s ^ 2`. -/
theorem det_rotMatrix2 {R : Type*} [CommRing R] (c s : R) :
    (rotMatrix2 c s).det = c ^ 2 + s ^ 2 := by rw [Matrix.det_fin_two]; simp; ring

/-- Over any commutative ring, `rotMatrix2 c s` is a unit whenever `c ^ 2 + s ^ 2` is a unit. -/
theorem isUnit_rotMatrix2_of_isUnit_sq_add_sq {R : Type*} [CommRing R] {c s : R}
    (h : IsUnit (c ^ 2 + s ^ 2)) : IsUnit (rotMatrix2 c s) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotMatrix2]; exact h

/-- Multiplication of `PaperLib.Matrix.rotMatrix2` matrices follows complex-style angle addition. -/
theorem rotMatrix2_mul {R : Type*} [CommRing R] (c₁ s₁ c₂ s₂ : R) :
    rotMatrix2 c₁ s₁ * rotMatrix2 c₂ s₂ = rotMatrix2 (c₁ * c₂ - s₁ * s₂) (c₁ * s₂ + s₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sum_range_trunc {R : Type*} [AddCommMonoid R] {a b : ℕ} (hab : a ≤ b) (f : ℕ → R)
    (hf : ∀ j, a ≤ j → f j = 0) : ∑ j ∈ Finset.range a, f j = ∑ j ∈ Finset.range b, f j :=
  Finset.sum_subset (Finset.range_mono hab) fun j _ hj ↦
    hf j (not_lt.mp (Finset.mem_range.not.mp hj))

private lemma rotMatrix2_pow_sum_even_step {R : Type*} [CommRing R] (c s : R) (k : ℕ) :
    (∑ j ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ j * (k.choose (2 * j) : R) * c ^ (k - 2 * j) * s ^ (2 * j)) * c -
      (∑ j ∈ Finset.range ((k + 1) / 2),
        (-1 : R) ^ j * (k.choose (2 * j + 1) : R) * c ^ (k - (2 * j + 1)) * s ^ (2 * j + 1)) * s =
      ∑ j ∈ Finset.range ((k + 1) / 2 + 1),
        (-1 : R) ^ j * ((k + 1).choose (2 * j) : R) * c ^ (k + 1 - 2 * j) * s ^ (2 * j) := by
  rw [sum_range_trunc (by omega : k / 2 + 1 ≤ k + 2) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]),
    sum_range_trunc (by omega : (k + 1) / 2 ≤ k + 1) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1)]),
    sum_range_trunc (by omega : (k + 1) / 2 + 1 ≤ k + 2) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * j)]),
    Finset.sum_mul, Finset.sum_mul, Finset.sum_range_succ' _ (k + 1),
    Finset.sum_range_succ' _ (k + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, Nat.sub_zero]
  rw [show c ^ k * 1 * c = c ^ (k + 1) * 1 by ring, add_comm _ (c ^ (k + 1) * 1), add_sub_assoc]
  conv_rhs => rw [add_comm _ (c ^ (k + 1) * 1)]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : 2 * (j + 1) ≤ k + 1
  · have h2j : 2 * (j + 1) = (2 * j + 1).succ := by omega
    rw [h2j, Nat.choose_succ_succ k (2 * j + 1), Nat.cast_add, ← h2j,
      show c ^ (k - (2 * j + 1)) = c ^ (k + 1 - 2 * (j + 1)) by congr 1; omega,
      show s ^ (2 * (j + 1)) = s ^ (2 * j + 1) * s by rw [h2j, pow_succ], pow_succ (-1 : R) j]
    by_cases hle' : 2 * (j + 1) ≤ k
    · rw [← show c ^ (k - 2 * (j + 1)) * c = c ^ (k + 1 - 2 * (j + 1)) by
        rw [← pow_succ]; congr 1; omega]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * (j + 1)), Nat.cast_zero, add_zero]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * (j + 1)),
      Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1),
      Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * (j + 1))]

private lemma rotMatrix2_pow_sum_odd_step {R : Type*} [CommRing R] (c s : R) (k : ℕ) :
    (∑ j ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ j * (k.choose (2 * j) : R) * c ^ (k - 2 * j) * s ^ (2 * j)) * s +
      (∑ j ∈ Finset.range ((k + 1) / 2),
        (-1 : R) ^ j * (k.choose (2 * j + 1) : R) * c ^ (k - (2 * j + 1)) * s ^ (2 * j + 1)) * c =
      ∑ j ∈ Finset.range ((k + 1 + 1) / 2),
        (-1 : R) ^ j * ((k + 1).choose (2 * j + 1) : R) * c ^ (k + 1 - (2 * j + 1)) *
          s ^ (2 * j + 1) := by
  rw [sum_range_trunc (by omega : k / 2 + 1 ≤ k + 1) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]),
    sum_range_trunc (by omega : (k + 1) / 2 ≤ k + 1) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1)]),
    sum_range_trunc (by omega : (k + 1 + 1) / 2 ≤ k + 1) _ (fun j hj ↦ by
      simp [Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * j + 1)]),
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : 2 * j + 1 ≤ k + 1
  · have h1 : k + 1 - (2 * j + 1) = k - 2 * j := by omega
    rw [Nat.choose_succ_succ k (2 * j), Nat.cast_add]
    by_cases hle' : 2 * j + 1 ≤ k
    · rw [h1, show k - 2 * j = k - (2 * j + 1) + 1 by omega, pow_succ c, pow_succ s]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1), Nat.cast_zero, h1, pow_succ s]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j),
      Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1),
      Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * j + 1)]

/-- Binomial power formula for `PaperLib.Matrix.rotMatrix2 c s` over any commutative ring `R`. -/
theorem rotMatrix2_pow {R : Type*} [CommRing R] (c s : R) (k : ℕ) :
    (rotMatrix2 c s) ^ k =
      rotMatrix2
        (∑ j ∈ Finset.range (k / 2 + 1),
          (-1 : R) ^ j * (k.choose (2 * j) : R) * c ^ (k - 2 * j) * s ^ (2 * j))
        (∑ j ∈ Finset.range ((k + 1) / 2),
          (-1 : R) ^ j * (k.choose (2 * j + 1) : R) * c ^ (k - (2 * j + 1)) * s ^ (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, rotMatrix2_mul, rotMatrix2_pow_sum_even_step, rotMatrix2_pow_sum_odd_step]

/-- The real `2 × 2` counterclockwise rotation matrix by angle `φ : ℝ`. -/
noncomputable def realRotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMatrix2 (Real.cos φ) (Real.sin φ)

/-- Definitional expansion of `PaperLib.Matrix.realRotMatrix`. -/
theorem realRotMatrix_def (φ : ℝ) : realRotMatrix φ = rotMatrix2 (Real.cos φ) (Real.sin φ) := by rfl

/-- Top-left entry of `PaperLib.Matrix.realRotMatrix φ`. -/
@[simp, grind =] theorem realRotMatrix_apply_zero_zero (φ : ℝ) :
    realRotMatrix φ 0 0 = Real.cos φ := by rfl

/-- Top-right entry of `PaperLib.Matrix.realRotMatrix φ`. -/
@[simp, grind =] theorem realRotMatrix_apply_zero_one (φ : ℝ) :
    realRotMatrix φ 0 1 = -Real.sin φ := by rfl

/-- Bottom-left entry of `PaperLib.Matrix.realRotMatrix φ`. -/
@[simp, grind =] theorem realRotMatrix_apply_one_zero (φ : ℝ) :
    realRotMatrix φ 1 0 = Real.sin φ := by rfl

/-- Bottom-right entry of `PaperLib.Matrix.realRotMatrix φ`. -/
@[simp, grind =] theorem realRotMatrix_apply_one_one (φ : ℝ) :
    realRotMatrix φ 1 1 = Real.cos φ := by rfl

/-- Rotation by angle `0` is the identity matrix. -/
@[simp] theorem realRotMatrix_zero : realRotMatrix 0 = 1 := by simp [realRotMatrix_def]

/-- Every `PaperLib.Matrix.realRotMatrix φ` has determinant `1`. -/
@[simp] theorem det_realRotMatrix (φ : ℝ) : (realRotMatrix φ).det = 1 := by
  rw [realRotMatrix_def, det_rotMatrix2, Real.cos_sq_add_sin_sq]

/-- Every `PaperLib.Matrix.realRotMatrix φ` is a unit in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_realRotMatrix (φ : ℝ) : IsUnit (realRotMatrix φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_realRotMatrix]; exact isUnit_one

/-- Angle addition law: `realRotMatrix (φ + ψ) = realRotMatrix φ * realRotMatrix ψ`. -/
theorem realRotMatrix_add (φ ψ : ℝ) :
    realRotMatrix (φ + ψ) = realRotMatrix φ * realRotMatrix ψ := by
  rw [realRotMatrix_def, realRotMatrix_def, realRotMatrix_def, rotMatrix2_mul, Real.cos_add,
    Real.sin_add]; congr 1; ring

/-- Powers of `PaperLib.Matrix.realRotMatrix φ` scale the rotation angle by `k`. -/
theorem realRotMatrix_pow (φ : ℝ) (k : ℕ) : realRotMatrix φ ^ k = realRotMatrix (k * φ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← realRotMatrix_add, Nat.cast_add_one, add_mul, one_mul]

/-- Cayley--Hamilton quadratic equation for `PaperLib.Matrix.realRotMatrix φ`:
`(realRotMatrix φ) ^ 2 - (2 * Real.cos φ) • realRotMatrix φ + 1 = 0`. -/
theorem realRotMatrix_charpoly (φ : ℝ) :
    (realRotMatrix φ) ^ 2 - (2 * Real.cos φ) • realRotMatrix φ + 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, _root_.pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      realRotMatrix_apply_zero_zero, realRotMatrix_apply_zero_one, realRotMatrix_apply_one_zero,
      realRotMatrix_apply_one_one, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.zero_apply]
  · rw [← Real.cos_sq_add_sin_sq φ]; ring
  · ring
  · ring
  · rw [← Real.cos_sq_add_sin_sq φ]; ring

end RotationMatrix

/-! ### 4. Kronecker block-shift conjugation -/

section KroneckerPascal

/-- Lift of `(A, B) ∈ GL (Fin m) R × GL (Fin d) R` to `GL (Fin (m * d)) R`. -/
def kroneckerReindexGL {m d : ℕ} {R : Type*} [CommRing R] (A : GL (Fin m) R)
    (B : GL (Fin d) R) : GL (Fin (m * d)) R where
  val := kroneckerReindex A.1 B.1
  inv := kroneckerReindex A⁻¹.1 B⁻¹.1
  val_inv := by
    rw [← kroneckerReindex_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, kroneckerReindex_one_one]
  inv_val := by
    rw [← kroneckerReindex_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, kroneckerReindex_one_one]

/-- Definitional expansion of `PaperLib.Matrix.kroneckerReindexGL`. -/
theorem kroneckerReindexGL_def {m d : ℕ} {R : Type*} [CommRing R] (A : GL (Fin m) R)
    (B : GL (Fin d) R) : (kroneckerReindexGL A B).1 = kroneckerReindex A.1 B.1 := by rfl

/-- Matrix coercion of `PaperLib.Matrix.kroneckerReindexGL`. -/
@[simp, grind =] theorem coe_kroneckerReindexGL {m d : ℕ} {R : Type*} [CommRing R]
    (A : GL (Fin m) R) (B : GL (Fin d) R) :
    (kroneckerReindexGL A B : Matrix (Fin (m * d)) (Fin (m * d)) R) =
      kroneckerReindex A.1 B.1 := by rfl

/-- Inverse of `PaperLib.Matrix.kroneckerReindexGL`. -/
@[simp] theorem kroneckerReindexGL_inv {m d : ℕ} {R : Type*} [CommRing R] (A : GL (Fin m) R)
    (B : GL (Fin d) R) : (kroneckerReindexGL A B)⁻¹ = kroneckerReindexGL A⁻¹ B⁻¹ := by rfl

/-- The block-diagonal unit in `GL (Fin (m * d)) R` whose `i`-th diagonal block is `X ^ (i : ℕ)`,
built from `Matrix.blockDiagonal` reindexed along `finProdFinEquiv`. -/
def blockDiagPow {d : ℕ} {R : Type*} [Semiring R] (m : ℕ) (X : GL (Fin d) R) :
    GL (Fin (m * d)) R where
  val := Matrix.reindex ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
    (Matrix.blockDiagonal fun i : Fin m ↦ X.1 ^ (i : ℕ))
  inv := Matrix.reindex ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
    (Matrix.blockDiagonal fun i : Fin m ↦ X⁻¹.1 ^ (i : ℕ))
  val_inv := by
    change (Matrix.reindexRingEquiv R _ _) * (Matrix.reindexRingEquiv R _ _) = 1
    rw [← map_mul, ← Matrix.blockDiagonal_mul, show (fun i : Fin m ↦ X.1 ^ (i : ℕ) *
        X⁻¹.1 ^ (i : ℕ)) = 1 from funext fun i ↦ by rw [← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]; rfl,
      Matrix.blockDiagonal_one, map_one]
  inv_val := by
    change (Matrix.reindexRingEquiv R _ _) * (Matrix.reindexRingEquiv R _ _) = 1
    rw [← map_mul, ← Matrix.blockDiagonal_mul, show (fun i : Fin m ↦ X⁻¹.1 ^ (i : ℕ) *
        X.1 ^ (i : ℕ)) = 1 from funext fun i ↦ by rw [← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]; rfl,
      Matrix.blockDiagonal_one, map_one]

/-- Definitional expansion of `PaperLib.Matrix.blockDiagPow`. -/
theorem blockDiagPow_def {d : ℕ} {R : Type*} [Semiring R] (m : ℕ) (X : GL (Fin d) R) :
    (blockDiagPow m X).1 = Matrix.reindex ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
      ((Equiv.prodComm (Fin d) (Fin m)).trans finProdFinEquiv)
      (Matrix.blockDiagonal fun i : Fin m ↦ X.1 ^ (i : ℕ)) := by rfl

/-- Entrywise formula for `PaperLib.Matrix.blockDiagPow`. -/
@[simp, grind =] theorem blockDiagPow_apply {d : ℕ} {R : Type*} [Semiring R] (m : ℕ)
    (X : GL (Fin d) R) (i j : Fin (m * d)) :
    (blockDiagPow m X).1 i j =
      if i.divNat = j.divNat then (X.1 ^ (i.divNat : ℕ)) i.modNat j.modNat else 0 := by rfl

/-- Inverse of `PaperLib.Matrix.blockDiagPow`. -/
@[simp] theorem blockDiagPow_inv {d : ℕ} {R : Type*} [Semiring R] (m : ℕ) (X : GL (Fin d) R) :
    (blockDiagPow m X)⁻¹ = blockDiagPow m X⁻¹ := by ext i j; rfl

private lemma divNat_finProdFinEquiv {m d : ℕ} (x : Fin m) (y : Fin d) :
    (finProdFinEquiv (x, y)).divNat = x :=
  congrArg Prod.fst (finProdFinEquiv_symm_apply _ ▸ finProdFinEquiv.symm_apply_apply (x, y))

private lemma modNat_finProdFinEquiv {m d : ℕ} (x : Fin m) (y : Fin d) :
    (finProdFinEquiv (x, y)).modNat = y :=
  congrArg Prod.snd (finProdFinEquiv_symm_apply _ ▸ finProdFinEquiv.symm_apply_apply (x, y))

private lemma blockDiagPow_mul_kroneckerReindex_mul_blockDiagPow {d : ℕ} {R : Type*}
    [CommRing R] (m : ℕ) (X Y : GL (Fin d) R) (A : Matrix (Fin m) (Fin m) R)
    (C : Matrix (Fin d) (Fin d) R) (i j : Fin (m * d)) :
    ((blockDiagPow m X).1 * kroneckerReindex A C * (blockDiagPow m Y).1) i j =
      A i.divNat j.divNat *
        ((X.1 ^ (i.divNat : ℕ)) * C * (Y.1 ^ (j.divNat : ℕ))) i.modNat j.modNat := by
  have hL : ∀ a b : Fin (m * d), ((blockDiagPow m X).1 * kroneckerReindex A C) a b =
      A a.divNat b.divNat * ((X.1 ^ (a.divNat : ℕ)) * C) a.modNat b.modNat := by
    intro a b; rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, blockDiagPow_apply, kroneckerReindex_apply,
      divNat_finProdFinEquiv, modNat_finProdFinEquiv]
    rw [Finset.sum_eq_single a.divNat]
    · simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    · intro b' _ hb'; exact Finset.sum_eq_zero fun c _ ↦ by
        rw [ite_eq_right_iff.2 fun h ↦ absurd h.symm hb', zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, hL, blockDiagPow_apply, divNat_finProdFinEquiv,
    modNat_finProdFinEquiv]
  rw [Finset.sum_eq_single j.divNat]
  · simp only [↓reduceIte, Matrix.mul_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]
  · intro b _ hb; exact Finset.sum_eq_zero fun c _ ↦ by
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hb, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Over any commutative ring `R`, conjugating `kroneckerReindex (1 + T_m) X.1` by
`blockDiagPow m X` clears the superdiagonal block factor `X.1` to `1`. -/
theorem blockDiagPow_mul_kroneckerReindex_mul_inv {d : ℕ} {R : Type*} [CommRing R] (m : ℕ)
    (X : GL (Fin d) R) :
    (blockDiagPow m X).1 * kroneckerReindex (1 + TauCeti.superdiagonalShift m) X.1 *
        (blockDiagPow m X)⁻¹.1 =
      kroneckerReindex 1 X.1 + kroneckerReindex (TauCeti.superdiagonalShift m) 1 := by
  ext i j; rw [blockDiagPow_inv, blockDiagPow_mul_kroneckerReindex_mul_blockDiagPow]
  simp only [Matrix.add_apply, kroneckerReindex_apply, Matrix.one_apply,
    TauCeti.superdiagonalShift_apply]
  by_cases heq : i.divNat = j.divNat
  · have hpow : (X.1 ^ (i.divNat : ℕ)) * X.1 * (X⁻¹.1 ^ (i.divNat : ℕ)) = X.1 := by
      rw [← (Commute.pow_right (Commute.refl X.1) (i.divNat : ℕ)).eq, Matrix.mul_assoc,
        ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← heq]; simp only [↓reduceIte, Nat.ne_of_lt (Nat.lt_succ_self _), add_zero, one_mul,
      hpow, zero_mul]
  · by_cases hsucc : (j.divNat : ℕ) = (i.divNat : ℕ) + 1
    · have hpow : (X.1 ^ (i.divNat : ℕ)) * X.1 * (X⁻¹.1 ^ (j.divNat : ℕ)) = 1 := by
        rw [hsucc, ← pow_succ, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h heq), ite_eq_left_iff.2 (fun h ↦ absurd hsucc h),
        zero_add, one_mul, hpow, zero_mul, zero_add, one_mul, Matrix.one_apply]
    · simp only [heq, ↓reduceIte, hsucc, add_zero, zero_mul]

/-- Equivalent `P⁻¹ * A * P` formulation using `blockDiagPow m X⁻¹`. -/
theorem blockDiagPow_inv_conj {d : ℕ} {R : Type*} [CommRing R] (m : ℕ) (X : GL (Fin d) R) :
    (blockDiagPow m X⁻¹)⁻¹.1 * kroneckerReindex (1 + TauCeti.superdiagonalShift m) X.1 *
        (blockDiagPow m X⁻¹).1 =
      kroneckerReindex 1 X.1 + kroneckerReindex (TauCeti.superdiagonalShift m) 1 := by
  simpa using blockDiagPow_mul_kroneckerReindex_mul_inv m X

/-- Over a characteristic-zero field `K`, `kroneckerReindex (upperShiftPascal m) X.1` is
conjugate in `GL (Fin (m * d)) K` to
`kroneckerReindex 1 X.1 + kroneckerReindex (TauCeti.superdiagonalShift m) 1`. -/
theorem exists_gl_conj_kroneckerReindex_upperShiftPascal {d : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (X : GL (Fin d) K) :
    ∃ P : GL (Fin (m * d)) K,
      P⁻¹.1 * kroneckerReindex (upperShiftPascal m) X.1 * P.1 =
        kroneckerReindex 1 X.1 + kroneckerReindex (TauCeti.superdiagonalShift m) 1 := by
  let F : GL (Fin m) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (fallingFactorialMatrix m)
    (det_fallingFactorialMatrix_ne_zero m)
  let Fk : GL (Fin (m * d)) K := kroneckerReindexGL F 1
  refine ⟨Fk * blockDiagPow m X⁻¹, ?_⟩
  have h1 : Fk⁻¹.1 * kroneckerReindex (upperShiftPascal m) X.1 * Fk.1 =
      kroneckerReindex (1 + TauCeti.superdiagonalShift m) X.1 := by
    simp only [Fk, kroneckerReindexGL_inv, inv_one, kroneckerReindexGL_def, Units.val_one]
    rw [← kroneckerReindex_mul, ← kroneckerReindex_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.GeneralLinearGroup.coe_inv]
    exact congrArg (kroneckerReindex · X.1) (fallingFactorialMatrix_conj_upperShiftPascal m)
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ Fk.1, ← Matrix.mul_assoc Fk⁻¹.1 (_ * Fk.1), ← Matrix.mul_assoc Fk⁻¹.1,
    h1, ← Matrix.mul_assoc, blockDiagPow_inv_conj]

/-- Scaled Pascal--Kronecker conjugation: for `X : GL (Fin d) K` and `r ≠ 0`,
`kroneckerReindex (upperShiftPascal m) (r • X.1)` is conjugate in `GL (Fin (m * d)) K` to
`kroneckerReindex 1 (r • X.1) + kroneckerReindex (TauCeti.superdiagonalShift m) 1`. -/
theorem exists_gl_conj_kroneckerReindex_upperShiftPascal_smul {d : ℕ} {K : Type*} [Field K]
    [CharZero K] (m : ℕ) (X : GL (Fin d) K) {r : K} (hr : r ≠ 0) :
    ∃ P : GL (Fin (m * d)) K,
      P⁻¹.1 * kroneckerReindex (upperShiftPascal m) (r • X.1) * P.1 =
        kroneckerReindex 1 (r • X.1) + kroneckerReindex (TauCeti.superdiagonalShift m) 1 := by
  let Y : GL (Fin d) K := Matrix.GeneralLinearGroup.scalar (Fin d) (Units.mk0 r hr) * X
  have hY : Y.1 = r • X.1 := by ext i j; simp [Y, Matrix.GeneralLinearGroup.coe_scalar]
  simpa only [hY] using exists_gl_conj_kroneckerReindex_upperShiftPascal m Y

end KroneckerPascal

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness over `ℚ` for `PaperLib.Matrix.upperShiftPascal` and
`PaperLib.Matrix.pascalJordanConj`. -/
private theorem upperShiftPascal_fin_three_rat_witness :
    (((upperShiftPascal 3 : Matrix (Fin 3) (Fin 3) ℚ) ^ 2) 0 2 = 4) ∧
      (upperShiftPascal 3 : Matrix (Fin 3) (Fin 3) ℚ).det = 1 ∧
      (pascalJordanConj 3 (2 : ℚ))⁻¹ * ((2 : ℚ) • upperShiftPascal 3) * pascalJordanConj 3 2 =
        (2 : ℚ) • 1 + TauCeti.superdiagonalShift 3 ∧
      ((2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) + TauCeti.superdiagonalShift 3) ≠ (2 : ℚ) • 1 := by
  refine ⟨by rw [upperShiftPascal_pow_apply]; norm_num, det_upperShiftPascal 3,
    smul_upperShiftPascal_conj 3 (by norm_num), fun h ↦ by
      have h01 := congrFun (congrFun h 0) 1; simp [TauCeti.superdiagonalShift_apply] at h01⟩

/-- Sharpness of `μ ≠ 0` in `exists_gl_conj_smul_upperShiftPascal`. -/
theorem not_exists_gl_conj_zero_smul_upperShiftPascal_fin_two {R : Type*} [Ring R] [Nontrivial R] :
    ¬ ∃ P : GL (Fin 2) R,
      P⁻¹.1 * ((0 : R) • upperShiftPascal 2) * P.1 =
        (0 : R) • 1 + TauCeti.superdiagonalShift 2 := by
  rintro ⟨P, hP⟩
  have h01 := congrFun (congrFun hP 0) 1; simp [TauCeti.superdiagonalShift_apply] at h01

/-- Sharpness of `μ ≠ 0` in `isUnit_pascalJordanConj`. -/
theorem not_isUnit_pascalJordanConj_zero_fin_two : ¬ IsUnit (pascalJordanConj 2 (0 : ℚ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, pascalJordanConj_def, Matrix.det_mul, Matrix.det_diagonal]; simp

/-- Concrete witness for `PaperLib.Matrix.realRotMatrix (Real.pi / 4)` over `ℝ`. -/
private theorem realRotMatrix_pi_div_four_witness :
    (realRotMatrix (Real.pi / 4)).det = 1 ∧ realRotMatrix (Real.pi / 4) 0 0 = √2 / 2 ∧
      (realRotMatrix (Real.pi / 4)) ^ 2 = realRotMatrix (Real.pi / 2) ∧
      (realRotMatrix (Real.pi / 4)) ^ 2 -
        (2 * Real.cos (Real.pi / 4)) • realRotMatrix (Real.pi / 4) + 1 = 0 :=
  ⟨det_realRotMatrix _, by rw [realRotMatrix_apply_zero_zero, Real.cos_pi_div_four],
    by rw [realRotMatrix_pow]; congr 1; ring, realRotMatrix_charpoly _⟩

/-- Sharpness witness over `ℤ` for `isUnit_rotMatrix2_of_isUnit_sq_add_sq`. -/
private theorem not_isUnit_rotMatrix2_int_witness : ¬ IsUnit (rotMatrix2 (1 : ℤ) 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotMatrix2, Int.isUnit_iff]; norm_num

/-- Concrete `Fin (2 * 2)` Kronecker--Pascal conjugation witness over `ℚ`. -/
private theorem exists_gl_conj_kroneckerReindex_upperShiftPascal_fin_four_witness :
    let X : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero (rotMatrix2 (1 : ℚ) 1)
      (by rw [det_rotMatrix2]; norm_num)
    ∃ P : GL (Fin (2 * 2)) ℚ,
      P⁻¹.1 * kroneckerReindex (upperShiftPascal 2) X.1 * P.1 =
        kroneckerReindex 1 X.1 + kroneckerReindex (TauCeti.superdiagonalShift 2) 1 ∧
      (kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℚ) X.1 +
        kroneckerReindex (TauCeti.superdiagonalShift 2)
          (1 : Matrix (Fin 2) (Fin 2) ℚ)) 0 2 = 1 := by
  intro X; obtain ⟨P, hP⟩ := exists_gl_conj_kroneckerReindex_upperShiftPascal 2 X
  refine ⟨P, hP, ?_⟩
  simp only [Matrix.add_apply, kroneckerReindex_apply]
  rw [show (0 : Fin (2 * 2)).divNat = 0 from rfl, show (2 : Fin (2 * 2)).divNat = 1 from rfl,
    show (0 : Fin (2 * 2)).modNat = 0 from rfl, show (2 : Fin (2 * 2)).modNat = 0 from rfl,
    Matrix.one_apply_ne (by decide), Matrix.one_apply_eq, TauCeti.superdiagonalShift_apply]; simp

/-- Real `2 × 2` rotation Kronecker--Pascal conjugation witness over `ℝ`. -/
private theorem realRotMatrix_kronecker_fin_four_witness :
    let X : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (realRotMatrix (Real.pi / 4))
      (by rw [det_realRotMatrix]; exact one_ne_zero)
    ∃ P : GL (Fin (2 * 2)) ℝ,
      P⁻¹.1 * kroneckerReindex (upperShiftPascal 2) ((2 : ℝ) • X.1) * P.1 =
        kroneckerReindex 1 ((2 : ℝ) • X.1) + kroneckerReindex (TauCeti.superdiagonalShift 2) 1 :=
  exists_gl_conj_kroneckerReindex_upperShiftPascal_smul 2 _ (by norm_num)

end Witnesses

end PaperLib.Matrix
