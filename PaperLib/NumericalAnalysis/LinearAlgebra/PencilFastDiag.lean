/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.NormNum

/-!
# Generalized Eigendecomposition of SPD Matrix Pencils and Fast Diagonalization

Reusable spectral and Kronecker-product infrastructure for symmetric positive definite (SPD)
generalized eigenvalue problems and Fast Diagonalization direct solvers on tensor-product grids,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized eigendecomposition of matrix pencils**:
   `NumericalAnalysis.IsGeneralizedEigenDecomp` expressing simultaneous congruence
   `Uᵀ * K * U = Matrix.diagonal d` and `Uᵀ * M * U = 1`, together with invertibility of `U`
   and `Uᵀ`, the generalized eigenvector equation `K * U = M * U * Matrix.diagonal d`, and the
   inverse factorization `M⁻¹ = U * Uᵀ`.
2. **Existence for Hermitian–SPD pencils**: `NumericalAnalysis.exists_spd_generalizedEigenDecomp`
   constructing an `M`-orthonormal eigenbasis `U` and real eigenvalues `d` via the inverse
   symmetric square root `M⁻¹ᐟ² = Q_M * diagonal (λ_M⁻¹ᐟ²) * Q_Mᵀ` and the spectral theorem on
   `M⁻¹ᐟ² * K * M⁻¹ᐟ²`, with positivity `0 < d i` whenever `K` is positive definite.
3. **Condition number identity**: `NumericalAnalysis.opNorm_mul_inv_eq_sqrt_of_transpose_mul_self`
   proving `‖U‖ * ‖U⁻¹‖ = Real.sqrt (‖M‖ * ‖M⁻¹‖)` in the `L²` matrix operator norm whenever
   `Uᵀ * M * U = 1`.
4. **Multi-dimensional Kronecker pencil diagonalization**: `NumericalAnalysis.fdKronProd`,
   `NumericalAnalysis.fdKronSum`, and `NumericalAnalysis.fdKronProd_generalizedEigenDecomp`
   showing that tensor products of 1D `M`-orthonormal eigenbases simultaneously diagonalize
   the Kronecker mass matrix `M_s`, Kronecker stiffness sum `K_s`, and squared operator
   `K_s * M_s⁻¹ * K_s`.
5. **Block-diagonal Fast Diagonalization factorization and solver**:
   `NumericalAnalysis.fastDiagOperator`, `NumericalAnalysis.fastDiagBlock`,
   `NumericalAnalysis.fastDiagBlockDiag`, `NumericalAnalysis.fastDiagonalization_factorization`,
   `NumericalAnalysis.fastDiagSolve`, and `NumericalAnalysis.fastDiagOperator_mulVec_fastDiagSolve`
   factoring fourth-order tensor-product operators into decoupled block-diagonal systems and
   solving them exactly.

## Main definitions

* `NumericalAnalysis.IsGeneralizedEigenDecomp`: simultaneous congruence diagonalization
  `Uᵀ * K * U = Matrix.diagonal d` and `Uᵀ * M * U = 1` of a matrix pencil `(K, M)`.
* `NumericalAnalysis.fdKronProd`, `NumericalAnalysis.fdKronSum`: `d`-fold Kronecker product and
  Kronecker sum of finite families of square matrices.
* `NumericalAnalysis.fastDiagOperator`: fourth-order tensor-product operator
  `((U_sᵀ)⁻¹ * U_s⁻¹) ⊗ₖ A₀ + ((U_sᵀ)⁻¹ * diagonal lam * U_s⁻¹) ⊗ₖ A₁ +`
  `((U_sᵀ)⁻¹ * diagonal (lam^2) * U_s⁻¹) ⊗ₖ A₂`.
* `NumericalAnalysis.fastDiagBlock`, `NumericalAnalysis.fastDiagBlockDiag`: decoupled `i`-th mode
  block `A₀ + lam_i • A₁ + (lam_i ^ 2) • A₂` and its reindexed block-diagonal matrix.
* `NumericalAnalysis.fastDiagSolve`: exact Fast Diagonalization linear solver.

## Main results

* `NumericalAnalysis.IsGeneralizedEigenDecomp.isUnit_left`,
  `NumericalAnalysis.IsGeneralizedEigenDecomp.isUnit_transpose`,
  `NumericalAnalysis.IsGeneralizedEigenDecomp.mul_eq_mul_diagonal`,
  `NumericalAnalysis.IsGeneralizedEigenDecomp.inv_eq_mul_transpose`,
  `NumericalAnalysis.IsGeneralizedEigenDecomp.self_eq_transpose_inv_mul_inv`,
  `NumericalAnalysis.IsGeneralizedEigenDecomp.eigenvalues_pos_of_posDef`: algebraic properties
  and eigenvalue positivity for generalized eigendecompositions.
* `NumericalAnalysis.exists_spd_generalizedEigenDecomp`: existence of an `M`-orthonormal
  generalized eigendecomposition for real Hermitian–SPD pencils `(K, M)`.
* `NumericalAnalysis.opNorm_mul_inv_eq_sqrt_of_transpose_mul_self`: `L²` operator-norm condition
  number identity `‖U‖ * ‖U⁻¹‖ = Real.sqrt (‖M‖ * ‖M⁻¹‖)`.
* `NumericalAnalysis.fdKronProd_generalizedEigenDecomp`: multi-dimensional Kronecker pencil
  diagonalization.
* `NumericalAnalysis.fastDiagonalization_factorization`,
  `NumericalAnalysis.fastDiagOperator_mulVec_fastDiagSolve`: block-diagonal factorization and
  exactness of the Fast Diagonalization solver.
* `NumericalAnalysis.exists_spd_generalizedEigenDecomp_witness`: concrete `2 × 2` SPD pencil
  witness.

## References

* R. E. Lynch, J. R. Rice, and D. H. Thomas, *Direct solution of partial difference equations by
  tensor product methods*, Numerische Mathematik 6 (1964), 185–199.
* M. O. Deville, P. F. Fischer, and E. H. Mund, *High-Order Methods for Incompressible Fluid Flow*,
  Cambridge University Press, 2002, §4.2.2.

## Tags

generalized eigendecomposition, matrix pencil, fast diagonalization, Kronecker product,
condition number
-/

public section

open scoped Matrix Kronecker ComplexOrder

namespace NumericalAnalysis

/-! ### 1. Generalized eigendecomposition of matrix pencils -/

section GeneralizedEigenDecomp

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Simultaneous congruence diagonalization `Uᵀ * K * U = Matrix.diagonal d` and
`Uᵀ * M * U = 1` of a matrix pencil `(K, M)`. -/
@[expose] def IsGeneralizedEigenDecomp (K M U : Matrix n n R) (d : n → R) : Prop :=
  Uᵀ * K * U = Matrix.diagonal d ∧ Uᵀ * M * U = 1

/-- Definitional equality for `NumericalAnalysis.IsGeneralizedEigenDecomp`. -/
theorem isGeneralizedEigenDecomp_def (K M U : Matrix n n R) (d : n → R) :
    IsGeneralizedEigenDecomp K M U d =
      (Uᵀ * K * U = Matrix.diagonal d ∧ Uᵀ * M * U = 1) := rfl

/-- Characterization of `NumericalAnalysis.IsGeneralizedEigenDecomp`. -/
@[simp, grind =]
theorem isGeneralizedEigenDecomp_iff (K M U : Matrix n n R) (d : n → R) :
    IsGeneralizedEigenDecomp K M U d ↔
      Uᵀ * K * U = Matrix.diagonal d ∧ Uᵀ * M * U = 1 := Iff.rfl

private theorem isUnit_of_transpose_mul_self_eq_one {M U : Matrix n n R}
    (hUM : Uᵀ * M * U = 1) : IsUnit U := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : U.det * (U.det * M.det) = 1 := by
    have h0 : (Uᵀ * M * U).det = (1 : Matrix n n R).det := congrArg Matrix.det hUM
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h0
    rw [mul_assoc, mul_comm M.det U.det] at h0
    exact h0
  exact ⟨⟨U.det, U.det * M.det, hdet, mul_comm U.det (U.det * M.det) ▸ hdet⟩, rfl⟩

private theorem inv_eq_mul_transpose_of_transpose_mul_self {M U : Matrix n n R}
    (hUM : Uᵀ * M * U = 1) : M⁻¹ = U * Uᵀ := by
  have hUT : IsUnit Uᵀ := (Matrix.isUnit_transpose U).mpr (isUnit_of_transpose_mul_self_eq_one hUM)
  have hUT_det : IsUnit Uᵀ.det := (Matrix.isUnit_iff_isUnit_det Uᵀ).mp hUT
  have hstep : Uᵀ⁻¹ * (Uᵀ * M * U) * Uᵀ = Uᵀ⁻¹ * 1 * Uᵀ := by rw [hUM]
  have h2 : M * (U * Uᵀ) = 1 := by
    calc M * (U * Uᵀ) = (Uᵀ⁻¹ * Uᵀ) * (M * U) * Uᵀ := by
          rw [Matrix.nonsing_inv_mul Uᵀ hUT_det, Matrix.one_mul, Matrix.mul_assoc]
      _ = Uᵀ⁻¹ * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = Uᵀ⁻¹ * 1 * Uᵀ := hstep
      _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul Uᵀ hUT_det]
  exact Matrix.inv_eq_right_inv h2

private theorem self_eq_transpose_inv_mul_inv_of_transpose_mul_self {M U : Matrix n n R}
    (hUM : Uᵀ * M * U = 1) : M = (U⁻¹)ᵀ * U⁻¹ := by
  have hU : IsUnit U := isUnit_of_transpose_mul_self_eq_one hUM
  have hUT : IsUnit Uᵀ := (Matrix.isUnit_transpose U).mpr hU
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUT_det : IsUnit Uᵀ.det := (Matrix.isUnit_iff_isUnit_det Uᵀ).mp hUT
  have hstep : Uᵀ⁻¹ * (Uᵀ * M * U) * U⁻¹ = Uᵀ⁻¹ * 1 * U⁻¹ := by rw [hUM]
  have hlhs : Uᵀ⁻¹ * (Uᵀ * M * U) * U⁻¹ = M := by
    calc Uᵀ⁻¹ * (Uᵀ * M * U) * U⁻¹
        = (Uᵀ⁻¹ * Uᵀ) * M * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by
        rw [Matrix.nonsing_inv_mul Uᵀ hUT_det, Matrix.mul_nonsing_inv U hU_det]
      _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, Matrix.mul_one, ← Matrix.transpose_nonsing_inv] at hstep
  exact hstep

/-- Any `M`-orthonormal matrix `U` (`Uᵀ * M * U = 1`) over a commutative ring is a unit. -/
theorem IsGeneralizedEigenDecomp.isUnit_left {K M U : Matrix n n R} {d : n → R}
    (h : IsGeneralizedEigenDecomp K M U d) : IsUnit U :=
  isUnit_of_transpose_mul_self_eq_one h.2

/-- The transpose `Uᵀ` of an `M`-orthonormal matrix `U` is a unit. -/
theorem IsGeneralizedEigenDecomp.isUnit_transpose {K M U : Matrix n n R} {d : n → R}
    (h : IsGeneralizedEigenDecomp K M U d) : IsUnit Uᵀ :=
  (Matrix.isUnit_transpose U).mpr h.isUnit_left

/-- Generalized eigenvector matrix identity `K * U = M * U * Matrix.diagonal d`. -/
theorem IsGeneralizedEigenDecomp.mul_eq_mul_diagonal {K M U : Matrix n n R} {d : n → R}
    (h : IsGeneralizedEigenDecomp K M U d) : K * U = M * U * Matrix.diagonal d := by
  have hUT_det : IsUnit Uᵀ.det := (Matrix.isUnit_iff_isUnit_det Uᵀ).mp h.isUnit_transpose
  have hconj : Uᵀ * (K * U) = Uᵀ * (M * U * Matrix.diagonal d) := by
    calc Uᵀ * (K * U) = Uᵀ * K * U := (Matrix.mul_assoc Uᵀ K U).symm
      _ = Matrix.diagonal d := h.1
      _ = 1 * Matrix.diagonal d := (Matrix.one_mul _).symm
      _ = (Uᵀ * M * U) * Matrix.diagonal d := by rw [h.2]
      _ = Uᵀ * (M * U * Matrix.diagonal d) := by simp only [Matrix.mul_assoc]
  calc K * U = (Uᵀ⁻¹ * Uᵀ) * (K * U) := by
        rw [Matrix.nonsing_inv_mul Uᵀ hUT_det, Matrix.one_mul]
    _ = Uᵀ⁻¹ * (Uᵀ * (K * U)) := Matrix.mul_assoc _ _ _
    _ = Uᵀ⁻¹ * (Uᵀ * (M * U * Matrix.diagonal d)) := by rw [hconj]
    _ = (Uᵀ⁻¹ * Uᵀ) * (M * U * Matrix.diagonal d) := (Matrix.mul_assoc _ _ _).symm
    _ = M * U * Matrix.diagonal d := by
        rw [Matrix.nonsing_inv_mul Uᵀ hUT_det, Matrix.one_mul]

/-- Factorization `M⁻¹ = U * Uᵀ` induced by `Uᵀ * M * U = 1`. -/
theorem IsGeneralizedEigenDecomp.inv_eq_mul_transpose {K M U : Matrix n n R} {d : n → R}
    (h : IsGeneralizedEigenDecomp K M U d) : M⁻¹ = U * Uᵀ :=
  inv_eq_mul_transpose_of_transpose_mul_self h.2

/-- Congruence factorization `M = (U⁻¹)ᵀ * U⁻¹` induced by `Uᵀ * M * U = 1`. -/
theorem IsGeneralizedEigenDecomp.self_eq_transpose_inv_mul_inv {K M U : Matrix n n R} {d : n → R}
    (h : IsGeneralizedEigenDecomp K M U d) : M = (U⁻¹)ᵀ * U⁻¹ :=
  self_eq_transpose_inv_mul_inv_of_transpose_mul_self h.2

end GeneralizedEigenDecomp

/-- If `K` is real positive definite and `IsGeneralizedEigenDecomp K M U d`, then all generalized
eigenvalues `d i` are strictly positive. -/
theorem IsGeneralizedEigenDecomp.eigenvalues_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {K M U : Matrix n n ℝ} {d : n → ℝ} (h : IsGeneralizedEigenDecomp K M U d)
    (hK : K.PosDef) (i : n) : 0 < d i := by
  let u : n → ℝ := fun j ↦ U j i
  have hu : u ≠ 0 := by
    intro hu0
    have hmul : U *ᵥ (Pi.single i (1 : ℝ)) = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      exact congr_fun hu0 j
    have hsingle : (Pi.single i (1 : ℝ) : n → ℝ) = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr h.isUnit_left)
        (hmul.trans (Matrix.mulVec_zero U).symm)
    exact one_ne_zero (α := ℝ) (by simpa using congr_fun hsingle i)
  have hdiag : d i = u ⬝ᵥ (K *ᵥ u) := by
    have hentry := congr_fun₂ h.1 i i
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply] at hentry
    rw [← hentry]
    simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hdiag]
  simpa using hK.dotProduct_mulVec_pos hu

/-! ### 2. Existence of generalized eigendecomposition for Hermitian–SPD pencils -/

private theorem transpose_eigenvectorUnitary_mul_self_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

private theorem eigenvectorUnitary_mul_transpose_self_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

private theorem spectral_eq_mul_diagonal_mul_transpose_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using
    hA.spectral_theorem

private theorem conj_eigenvectorUnitary_eq_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * A * (hA.eigenvectorUnitary : Matrix n n ℝ) =
      Matrix.diagonal hA.eigenvalues := by
  simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using
    hA.conjStarAlgAut_star_eigenvectorUnitary

/-- **Existence of generalized eigendecomposition for Hermitian–SPD pencils**: for any finite
real Hermitian matrix `K` and positive definite matrix `M`, there exist an `M`-orthonormal matrix
`U` and real eigenvalues `d` with `Uᵀ * K * U = Matrix.diagonal d` and `Uᵀ * M * U = 1` (and
`0 < d i` for all `i` whenever `K` is positive definite). -/
theorem exists_spd_generalizedEigenDecomp {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} (hK : K.IsHermitian) (hM : M.PosDef) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ),
      IsGeneralizedEigenDecomp K M U d ∧ (K.PosDef → ∀ i, 0 < d i) := by
  -- Step 1: Build the symmetric inverse square root M⁻¹ᐟ² from the spectral theorem for M.
  let Q_M : Matrix n n ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let lam_M : n → ℝ := hM.isHermitian.eigenvalues
  let invSqrt : n → ℝ := fun i ↦ (Real.sqrt (lam_M i))⁻¹
  let M_inv_sqrt : Matrix n n ℝ := Q_M * Matrix.diagonal invSqrt * Q_Mᵀ
  have hM_symm : M_inv_sqrtᵀ = M_inv_sqrt := by
    simp [M_inv_sqrt, Matrix.mul_assoc]
  have hQ_M_orth₁ : Q_Mᵀ * Q_M = 1 :=
    transpose_eigenvectorUnitary_mul_self_real hM.isHermitian
  have hQ_M_orth₂ : Q_M * Q_Mᵀ = 1 :=
    eigenvectorUnitary_mul_transpose_self_real hM.isHermitian
  have hM_spec : M = Q_M * Matrix.diagonal lam_M * Q_Mᵀ :=
    spectral_eq_mul_diagonal_mul_transpose_real hM.isHermitian
  have hdiag_id :
      Matrix.diagonal invSqrt * Matrix.diagonal lam_M * Matrix.diagonal invSqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, invSqrt]
      have hpos : 0 < lam_M i := hM.eigenvalues_pos i
      have hsq : Real.sqrt (lam_M i) * Real.sqrt (lam_M i) = lam_M i :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (lam_M i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc (Real.sqrt (lam_M i))⁻¹ * lam_M i * (Real.sqrt (lam_M i))⁻¹
          = (Real.sqrt (lam_M i))⁻¹ * (Real.sqrt (lam_M i) * Real.sqrt (lam_M i)) *
              (Real.sqrt (lam_M i))⁻¹ := by rw [hsq]
        _ = ((Real.sqrt (lam_M i))⁻¹ * Real.sqrt (lam_M i)) *
              (Real.sqrt (lam_M i) * (Real.sqrt (lam_M i))⁻¹) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]
    · simp [hij]
  have hM_inv_sqrt_whiten : M_inv_sqrt * M * M_inv_sqrt = 1 := by
    calc M_inv_sqrt * M * M_inv_sqrt
        = (Q_M * Matrix.diagonal invSqrt * Q_Mᵀ) * (Q_M * Matrix.diagonal lam_M * Q_Mᵀ) *
            (Q_M * Matrix.diagonal invSqrt * Q_Mᵀ) := by rw [hM_spec]
      _ = Q_M * Matrix.diagonal invSqrt * (Q_Mᵀ * Q_M) * Matrix.diagonal lam_M *
            (Q_Mᵀ * Q_M) * Matrix.diagonal invSqrt * Q_Mᵀ := by simp only [Matrix.mul_assoc]
      _ = Q_M * (Matrix.diagonal invSqrt * Matrix.diagonal lam_M * Matrix.diagonal invSqrt) *
            Q_Mᵀ := by
        rw [hQ_M_orth₁]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q_M * 1 * Q_Mᵀ := by rw [hdiag_id]
      _ = 1 := by rw [Matrix.mul_one, hQ_M_orth₂]
  -- Step 2: Congruence-transform K by M⁻¹ᐟ² and diagonalize the resulting Hermitian matrix S.
  let S : Matrix n n ℝ := M_inv_sqrt * K * M_inv_sqrt
  have hS : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hK_symm : Kᵀ = K := Matrix.isHermitian_iff_isSymm.mp hK
    calc Sᵀ = M_inv_sqrtᵀ * Kᵀ * M_inv_sqrtᵀ := by
          simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S := by rw [hM_symm, hK_symm]
  let Q_S : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.eigenvalues
  let U : Matrix n n ℝ := M_inv_sqrt * Q_S
  -- Step 3: Verify simultaneous congruence diagonalization and positivity under K.PosDef.
  have hdecomp : IsGeneralizedEigenDecomp K M U d := by
    refine ⟨?_, ?_⟩
    · calc Uᵀ * K * U
          = (Q_Sᵀ * M_inv_sqrtᵀ) * K * (M_inv_sqrt * Q_S) := by
            simp only [U, Matrix.transpose_mul]
        _ = Q_Sᵀ * (M_inv_sqrt * K * M_inv_sqrt) * Q_S := by
            rw [hM_symm]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := conj_eigenvectorUnitary_eq_diagonal_real hS
    · calc Uᵀ * M * U
          = (Q_Sᵀ * M_inv_sqrtᵀ) * M * (M_inv_sqrt * Q_S) := by
            simp only [U, Matrix.transpose_mul]
        _ = Q_Sᵀ * (M_inv_sqrt * M * M_inv_sqrt) * Q_S := by
            rw [hM_symm]
            simp only [Matrix.mul_assoc]
        _ = Q_Sᵀ * 1 * Q_S := by rw [hM_inv_sqrt_whiten]
        _ = 1 := by rw [Matrix.mul_one, transpose_eigenvectorUnitary_mul_self_real hS]
  exact ⟨U, d, hdecomp, fun hK_pos i ↦ hdecomp.eigenvalues_pos_of_posDef hK_pos i⟩

/-! ### 3. Condition number identity for `M`-orthonormal eigenvector matrices -/

section ConditionNumber

open scoped Matrix.Norms.L2Operator

private theorem l2_opNorm_transpose_mul_self_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

private theorem l2_opNorm_mul_transpose_self_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ‖A * Aᵀ‖ = ‖A‖ * ‖A‖ := by
  have htr : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  calc ‖A * Aᵀ‖ = ‖(Aᵀ)ᵀ * Aᵀ‖ := by rw [Matrix.transpose_transpose]
    _ = ‖Aᵀ‖ * ‖Aᵀ‖ := l2_opNorm_transpose_mul_self_real Aᵀ
    _ = ‖A‖ * ‖A‖ := by rw [htr]

/-- **Condition number identity for `M`-orthonormal bases**: if `Uᵀ * M * U = 1` over `ℝ`, then in
the `L²` matrix operator norm `‖U‖ * ‖U⁻¹‖ = Real.sqrt (‖M‖ * ‖M⁻¹‖)`. -/
theorem opNorm_mul_inv_eq_sqrt_of_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℝ} (hUM : Uᵀ * M * U = 1) :
    ‖U‖ * ‖U⁻¹‖ = Real.sqrt (‖M‖ * ‖M⁻¹‖) := by
  have hMinv : M⁻¹ = U * Uᵀ := inv_eq_mul_transpose_of_transpose_mul_self hUM
  have hM : M = (U⁻¹)ᵀ * U⁻¹ := self_eq_transpose_inv_mul_inv_of_transpose_mul_self hUM
  have hnorm_Minv : ‖M⁻¹‖ = ‖U‖ * ‖U‖ := by
    rw [hMinv, l2_opNorm_mul_transpose_self_real]
  have hnorm_M : ‖M‖ = ‖U⁻¹‖ * ‖U⁻¹‖ := by
    rw [hM, l2_opNorm_transpose_mul_self_real]
  have hprod : ‖M‖ * ‖M⁻¹‖ = (‖U‖ * ‖U⁻¹‖) * (‖U‖ * ‖U⁻¹‖) := by
    rw [hnorm_M, hnorm_Minv]
    ring
  rw [hprod, Real.sqrt_mul_self (mul_nonneg (norm_nonneg U) (norm_nonneg U⁻¹))]

end ConditionNumber

/-! ### 4. Multi-dimensional Kronecker pencil diagonalization -/

section MultiDimKronecker

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- `d`-fold Kronecker product of matrices `A l : Matrix (Fin (n l)) (Fin (n l)) R`, indexed by
multi-indices `(l : Fin d) → Fin (n l)`. -/
@[expose] def fdKronProd [CommSemiring R] (A : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    Matrix (∀ l : Fin d, Fin (n l)) (∀ l : Fin d, Fin (n l)) R :=
  Matrix.of fun i j ↦ ∏ l : Fin d, A l (i l) (j l)

/-- Definitional equality for `NumericalAnalysis.fdKronProd`. -/
theorem fdKronProd_def [CommSemiring R] (A : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    fdKronProd A = Matrix.of fun i j ↦ ∏ l : Fin d, A l (i l) (j l) := rfl

/-- Entrywise formula for `NumericalAnalysis.fdKronProd`. -/
@[simp, grind =]
theorem fdKronProd_apply [CommSemiring R] (A : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R)
    (i j : ∀ l : Fin d, Fin (n l)) :
    fdKronProd A i j = ∏ l : Fin d, A l (i l) (j l) := rfl

/-- `d`-fold Kronecker sum of stiffness matrices `K l` relative to mass matrices `M l`:
`∑ l : Fin d, fdKronProd (fun m ↦ if m = l then K m else M m)`. -/
@[expose] def fdKronSum [CommRing R] (K M : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    Matrix (∀ l : Fin d, Fin (n l)) (∀ l : Fin d, Fin (n l)) R :=
  ∑ l : Fin d, fdKronProd fun m ↦ if m = l then K m else M m

/-- Definitional equality for `NumericalAnalysis.fdKronSum`. -/
theorem fdKronSum_def [CommRing R] (K M : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    fdKronSum K M = ∑ l : Fin d, fdKronProd fun m ↦ if m = l then K m else M m := rfl

/-- Entrywise formula for `NumericalAnalysis.fdKronSum`. -/
@[simp, grind =]
theorem fdKronSum_apply [CommRing R] (K M : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R)
    (i j : ∀ l : Fin d, Fin (n l)) :
    fdKronSum K M i j =
      ∑ l : Fin d, ∏ m : Fin d, (if m = l then K m else M m) (i m) (j m) := by
  simp [fdKronSum_def, Matrix.sum_apply]

private theorem fdKronProd_transpose [CommSemiring R]
    (A : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    (fdKronProd A)ᵀ = fdKronProd fun l ↦ (A l)ᵀ := by
  ext i j
  simp

private theorem fdKronProd_mul_fdKronProd [CommSemiring R]
    (A B : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R) :
    fdKronProd A * fdKronProd B = fdKronProd fun l ↦ A l * B l := by
  ext i j
  simp only [Matrix.mul_apply, fdKronProd_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun l (x : Fin (n l)) ↦ A l (i l) x * B l x (j l)).symm

private theorem fdKronProd_diagonal [CommSemiring R]
    (v : (l : Fin d) → Fin (n l) → R) :
    fdKronProd (fun l ↦ Matrix.diagonal (v l)) =
      Matrix.diagonal fun i ↦ ∏ l : Fin d, v l (i l) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hij
    simp only [fdKronProd_apply, Matrix.diagonal_apply_ne _ hij]
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (Matrix.diagonal_apply_ne (v l₀) hl₀)

private theorem fdKronProd_one [CommSemiring R] :
    fdKronProd (fun l : Fin d ↦ (1 : Matrix (Fin (n l)) (Fin (n l)) R)) = 1 := by
  have hone : (fun l : Fin d ↦ (1 : Matrix (Fin (n l)) (Fin (n l)) R)) =
      fun l : Fin d ↦ Matrix.diagonal fun _ : Fin (n l) ↦ (1 : R) := by
    funext l
    exact Matrix.diagonal_one.symm
  rw [hone, fdKronProd_diagonal]
  simp [Matrix.diagonal_one]

/-- **Multi-dimensional Kronecker pencil diagonalization**: if `(K l, M l)` is simultaneously
diagonalized by `U l` with eigenvalues `eig l` for every coordinate `l : Fin d`, then
`U_s = fdKronProd U`, `M_s = fdKronProd M`, `K_s = fdKronSum K M`, and
`λ_s i = ∑ l, eig l (i l)` satisfy `U_sᵀ * M_s * U_s = 1`, `M_s⁻¹ = U_s * U_sᵀ`,
`U_sᵀ * K_s * U_s = Matrix.diagonal λ_s`, and
`U_sᵀ * (K_s * M_s⁻¹ * K_s) * U_s = Matrix.diagonal (fun i ↦ λ_s i ^ 2)`. -/
theorem fdKronProd_generalizedEigenDecomp [CommRing R]
    (K M U : (l : Fin d) → Matrix (Fin (n l)) (Fin (n l)) R)
    (eig : (l : Fin d) → Fin (n l) → R)
    (h : ∀ l : Fin d, IsGeneralizedEigenDecomp (K l) (M l) (U l) (eig l)) :
    let U_s := fdKronProd U
    let M_s := fdKronProd M
    let K_s := fdKronSum K M
    let lam_s : (∀ l : Fin d, Fin (n l)) → R := fun i ↦ ∑ l : Fin d, eig l (i l)
    U_sᵀ * M_s * U_s = 1 ∧
      M_s⁻¹ = U_s * U_sᵀ ∧
      U_sᵀ * K_s * U_s = Matrix.diagonal lam_s ∧
      U_sᵀ * (K_s * M_s⁻¹ * K_s) * U_s = Matrix.diagonal (fun i ↦ lam_s i ^ 2) := by
  intro U_s M_s K_s lam_s
  have hM_orth : U_sᵀ * M_s * U_s = 1 := by
    calc U_sᵀ * M_s * U_s
        = fdKronProd (fun l ↦ (U l)ᵀ) * fdKronProd M * fdKronProd U := by
          simp only [U_s, M_s, fdKronProd_transpose]
      _ = fdKronProd fun l ↦ (U l)ᵀ * M l * U l := by
          rw [fdKronProd_mul_fdKronProd, fdKronProd_mul_fdKronProd]
      _ = fdKronProd fun _ ↦ (1 : Matrix (Fin (n _)) (Fin (n _)) R) := by
          congr 1
          funext l
          exact (h l).2
      _ = 1 := fdKronProd_one
  have hK_diag : U_sᵀ * K_s * U_s = Matrix.diagonal lam_s := by
    have hterm (l : Fin d) :
        U_sᵀ * fdKronProd (fun m ↦ if m = l then K m else M m) * U_s =
          Matrix.diagonal fun i ↦ eig l (i l) := by
      have hfactor :
          (fun m : Fin d ↦ (U m)ᵀ * (if m = l then K m else M m) * U m) =
            fun m : Fin d ↦ Matrix.diagonal fun x : Fin (n m) ↦ if m = l then eig m x else 1 := by
        funext m
        by_cases hml : m = l
        · subst hml
          simp [(h m).1]
        · simp [hml, (h m).2, Matrix.diagonal_one]
      calc U_sᵀ * fdKronProd (fun m ↦ if m = l then K m else M m) * U_s
          = fdKronProd fun m ↦ (U m)ᵀ * (if m = l then K m else M m) * U m := by
            simp only [U_s, fdKronProd_transpose, fdKronProd_mul_fdKronProd]
        _ = fdKronProd fun m ↦ Matrix.diagonal fun x : Fin (n m) ↦
              if m = l then eig m x else 1 := by rw [hfactor]
        _ = Matrix.diagonal fun i ↦ ∏ m : Fin d, (if m = l then eig m (i m) else 1) :=
            fdKronProd_diagonal _
        _ = Matrix.diagonal fun i ↦ eig l (i l) := by
            congr 1
            funext i
            simp
    calc U_sᵀ * K_s * U_s
        = ∑ l : Fin d, U_sᵀ * fdKronProd (fun m ↦ if m = l then K m else M m) * U_s := by
          simp only [K_s, fdKronSum_def, Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ l : Fin d, Matrix.diagonal fun i ↦ eig l (i l) := by
          refine Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = Matrix.diagonal lam_s := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [lam_s, Matrix.sum_apply]
          · simp [hij, Matrix.sum_apply]
  have hdecomp : IsGeneralizedEigenDecomp K_s M_s U_s lam_s := ⟨hK_diag, hM_orth⟩
  have hMinv : M_s⁻¹ = U_s * U_sᵀ := hdecomp.inv_eq_mul_transpose
  have hK2 : U_sᵀ * (K_s * M_s⁻¹ * K_s) * U_s = Matrix.diagonal (fun i ↦ lam_s i ^ 2) := by
    calc U_sᵀ * (K_s * M_s⁻¹ * K_s) * U_s
        = U_sᵀ * (K_s * (U_s * U_sᵀ) * K_s) * U_s := by rw [hMinv]
      _ = (U_sᵀ * K_s * U_s) * (U_sᵀ * K_s * U_s) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam_s * Matrix.diagonal lam_s := by rw [hK_diag]
      _ = Matrix.diagonal (fun i ↦ lam_s i ^ 2) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        exact (sq (lam_s i)).symm
  exact ⟨hM_orth, hMinv, hK_diag, hK2⟩

end MultiDimKronecker

/-! ### 5. Block-diagonal Fast Diagonalization factorization and exact linear solver -/

section FastDiagonalization

variable {s t R : Type*}

/-- Fourth-order tensor-product operator
`((U_sᵀ)⁻¹ * U_s⁻¹) ⊗ₖ A₀ + ((U_sᵀ)⁻¹ * diagonal lam * U_s⁻¹) ⊗ₖ A₁ +`
`((U_sᵀ)⁻¹ * diagonal (lam^2) * U_s⁻¹) ⊗ₖ A₂`. -/
@[expose] noncomputable def fastDiagOperator [Fintype s] [DecidableEq s] [CommRing R]
    (U_s : Matrix s s R) (lam : s → R) (A₀ A₁ A₂ : Matrix t t R) :
    Matrix (s × t) (s × t) R :=
  ((U_sᵀ)⁻¹ * U_s⁻¹) ⊗ₖ A₀ +
    ((U_sᵀ)⁻¹ * Matrix.diagonal lam * U_s⁻¹) ⊗ₖ A₁ +
    ((U_sᵀ)⁻¹ * Matrix.diagonal (fun i ↦ lam i ^ 2) * U_s⁻¹) ⊗ₖ A₂

/-- Definitional equality for `NumericalAnalysis.fastDiagOperator`. -/
theorem fastDiagOperator_def [Fintype s] [DecidableEq s] [CommRing R]
    (U_s : Matrix s s R) (lam : s → R) (A₀ A₁ A₂ : Matrix t t R) :
    fastDiagOperator U_s lam A₀ A₁ A₂ =
      ((U_sᵀ)⁻¹ * U_s⁻¹) ⊗ₖ A₀ +
        ((U_sᵀ)⁻¹ * Matrix.diagonal lam * U_s⁻¹) ⊗ₖ A₁ +
        ((U_sᵀ)⁻¹ * Matrix.diagonal (fun i ↦ lam i ^ 2) * U_s⁻¹) ⊗ₖ A₂ := rfl

/-- Decoupled `i`-th mode block `H i = A₀ + lam_i • A₁ + (lam_i ^ 2) • A₂`. -/
@[expose] def fastDiagBlock [CommRing R] (lam_i : R) (A₀ A₁ A₂ : Matrix t t R) : Matrix t t R :=
  A₀ + lam_i • A₁ + (lam_i ^ 2) • A₂

/-- Definitional equality for `NumericalAnalysis.fastDiagBlock`. -/
theorem fastDiagBlock_def [CommRing R] (lam_i : R) (A₀ A₁ A₂ : Matrix t t R) :
    fastDiagBlock lam_i A₀ A₁ A₂ = A₀ + lam_i • A₁ + (lam_i ^ 2) • A₂ := rfl

/-- Entrywise formula for `NumericalAnalysis.fastDiagBlock`. -/
@[simp, grind =]
theorem fastDiagBlock_apply [CommRing R] (lam_i : R) (A₀ A₁ A₂ : Matrix t t R) (j j' : t) :
    fastDiagBlock lam_i A₀ A₁ A₂ j j' = A₀ j j' + lam_i * A₁ j j' + lam_i ^ 2 * A₂ j j' := rfl

/-- Block-diagonal matrix on `s × t` with diagonal blocks `H i : Matrix t t R`, obtained by
reindexing `Matrix.blockDiagonal H` along `Equiv.prodComm t s`. -/
@[expose] def fastDiagBlockDiag [DecidableEq s] [Zero R]
    (H : s → Matrix t t R) : Matrix (s × t) (s × t) R :=
  Matrix.reindex (Equiv.prodComm t s) (Equiv.prodComm t s) (Matrix.blockDiagonal H)

/-- Definitional equality for `NumericalAnalysis.fastDiagBlockDiag`. -/
theorem fastDiagBlockDiag_def [DecidableEq s] [Zero R]
    (H : s → Matrix t t R) :
    fastDiagBlockDiag H =
      Matrix.reindex (Equiv.prodComm t s) (Equiv.prodComm t s) (Matrix.blockDiagonal H) := rfl

/-- Entrywise formula for `NumericalAnalysis.fastDiagBlockDiag`. -/
@[simp, grind =]
theorem fastDiagBlockDiag_apply [DecidableEq s] [Zero R]
    (H : s → Matrix t t R) (ij₁ ij₂ : s × t) :
    fastDiagBlockDiag H ij₁ ij₂ = if ij₁.1 = ij₂.1 then H ij₁.1 ij₁.2 ij₂.2 else 0 := rfl

private theorem fastDiagBlockDiag_add [DecidableEq s] [AddZeroClass R]
    (H₁ H₂ : s → Matrix t t R) :
    fastDiagBlockDiag (fun i ↦ H₁ i + H₂ i) = fastDiagBlockDiag H₁ + fastDiagBlockDiag H₂ := by
  ext ij₁ ij₂
  simp only [fastDiagBlockDiag_apply, Matrix.add_apply]
  split_ifs <;> simp

private theorem isUnit_kronecker_one [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    [CommRing R] {U : Matrix s s R} (hU : IsUnit U) :
    IsUnit (U ⊗ₖ (1 : Matrix t t R)) ∧
      (U ⊗ₖ (1 : Matrix t t R))⁻¹ = U⁻¹ ⊗ₖ (1 : Matrix t t R) := by
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hmul₁ : (U ⊗ₖ (1 : Matrix t t R)) * (U⁻¹ ⊗ₖ (1 : Matrix t t R)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv U hU_det, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hmul₂ : (U⁻¹ ⊗ₖ (1 : Matrix t t R)) * (U ⊗ₖ (1 : Matrix t t R)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul U hU_det, Matrix.one_mul,
      Matrix.one_kronecker_one]
  exact ⟨⟨⟨_, _, hmul₁, hmul₂⟩, rfl⟩, Matrix.inv_eq_right_inv hmul₁⟩

/-- **Block-diagonal Fast Diagonalization factorization**: for any unit `U_s : Matrix s s R`,
`fastDiagOperator U_s lam A₀ A₁ A₂ =`
`(U_sᵀ ⊗ₖ 1)⁻¹ * fastDiagBlockDiag (fun i ↦ fastDiagBlock (lam i) A₀ A₁ A₂) * (U_s ⊗ₖ 1)⁻¹`. -/
theorem fastDiagonalization_factorization [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    [CommRing R] {U_s : Matrix s s R} (hU : IsUnit U_s) (lam : s → R)
    (A₀ A₁ A₂ : Matrix t t R) :
    fastDiagOperator U_s lam A₀ A₁ A₂ =
      (U_sᵀ ⊗ₖ (1 : Matrix t t R))⁻¹ *
        fastDiagBlockDiag (fun i ↦ fastDiagBlock (lam i) A₀ A₁ A₂) *
        (U_s ⊗ₖ (1 : Matrix t t R))⁻¹ := by
  have hU_inv : (U_s ⊗ₖ (1 : Matrix t t R))⁻¹ = U_s⁻¹ ⊗ₖ (1 : Matrix t t R) :=
    (isUnit_kronecker_one hU).2
  have hUT_inv : (U_sᵀ ⊗ₖ (1 : Matrix t t R))⁻¹ = (U_sᵀ)⁻¹ ⊗ₖ (1 : Matrix t t R) :=
    (isUnit_kronecker_one ((Matrix.isUnit_transpose U_s).mpr hU)).2
  have hblock :
      fastDiagBlockDiag (fun i ↦ fastDiagBlock (lam i) A₀ A₁ A₂) =
        (1 : Matrix s s R) ⊗ₖ A₀ + Matrix.diagonal lam ⊗ₖ A₁ +
          Matrix.diagonal (fun i ↦ lam i ^ 2) ⊗ₖ A₂ := by
    have h0 : (1 : Matrix s s R) ⊗ₖ A₀ = fastDiagBlockDiag (fun _ : s ↦ A₀) := by
      rw [← Matrix.diagonal_one]
      simpa only [one_smul, fastDiagBlockDiag_def] using
        Matrix.diagonal_kronecker (fun _ : s ↦ (1 : R)) A₀
    have h1 : Matrix.diagonal lam ⊗ₖ A₁ = fastDiagBlockDiag (fun i ↦ lam i • A₁) :=
      Matrix.diagonal_kronecker lam A₁
    have h2 : Matrix.diagonal (fun i ↦ lam i ^ 2) ⊗ₖ A₂ =
        fastDiagBlockDiag (fun i ↦ (lam i ^ 2) • A₂) :=
      Matrix.diagonal_kronecker (fun i ↦ lam i ^ 2) A₂
    rw [h0, h1, h2, ← fastDiagBlockDiag_add, ← fastDiagBlockDiag_add]
    rfl
  rw [hU_inv, hUT_inv, hblock, fastDiagOperator_def]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Exact Fast Diagonalization linear solver for `fastDiagOperator U_s lam A₀ A₁ A₂ *ᵥ x = r`:
transforms `r` by `U_sᵀ ⊗ₖ 1`, solves each `t × t` block `(H i)⁻¹` independently, and maps back
via `U_s ⊗ₖ 1`. -/
@[expose] noncomputable def fastDiagSolve [Fintype s] [Fintype t] [DecidableEq t]
    [CommRing R] (U_s : Matrix s s R) (H : s → Matrix t t R) (r : s × t → R) : s × t → R :=
  (U_s ⊗ₖ (1 : Matrix t t R)) *ᵥ
    fun ij ↦ ((H ij.1)⁻¹ *ᵥ fun j' ↦ ((U_sᵀ ⊗ₖ (1 : Matrix t t R)) *ᵥ r) (ij.1, j')) ij.2

/-- Definitional equality for `NumericalAnalysis.fastDiagSolve`. -/
theorem fastDiagSolve_def [Fintype s] [Fintype t] [DecidableEq t] [CommRing R]
    (U_s : Matrix s s R) (H : s → Matrix t t R) (r : s × t → R) :
    fastDiagSolve U_s H r =
      (U_s ⊗ₖ (1 : Matrix t t R)) *ᵥ
        fun ij ↦ ((H ij.1)⁻¹ *ᵥ fun j' ↦ ((U_sᵀ ⊗ₖ (1 : Matrix t t R)) *ᵥ r) (ij.1, j')) ij.2 := rfl

private theorem fastDiagBlockDiag_mulVec [Fintype s] [Fintype t] [DecidableEq s]
    [CommRing R] (H : s → Matrix t t R) (w : s × t → R) (ij : s × t) :
    (fastDiagBlockDiag H *ᵥ w) ij = (H ij.1 *ᵥ fun j' ↦ w (ij.1, j')) ij.2 := by
  simp only [Matrix.mulVec, dotProduct, fastDiagBlockDiag_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ij.1]
  · simp
  · intro i' _ hi'
    have hne : ij.1 ≠ i' := hi'.symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ij.1))

/-- **Exact solver correctness**: if `U_s` is a unit and every mode block
`H i = fastDiagBlock (lam i) A₀ A₁ A₂` is a unit, then `fastDiagSolve U_s H r` satisfies
`fastDiagOperator U_s lam A₀ A₁ A₂ *ᵥ fastDiagSolve U_s H r = r`. -/
theorem fastDiagOperator_mulVec_fastDiagSolve [Fintype s] [Fintype t] [DecidableEq s]
    [DecidableEq t] [CommRing R] {U_s : Matrix s s R} (hU : IsUnit U_s) (lam : s → R)
    (A₀ A₁ A₂ : Matrix t t R)
    (hH : ∀ i : s, IsUnit (fastDiagBlock (lam i) A₀ A₁ A₂)) (r : s × t → R) :
    fastDiagOperator U_s lam A₀ A₁ A₂ *ᵥ
      fastDiagSolve U_s (fun i ↦ fastDiagBlock (lam i) A₀ A₁ A₂) r = r := by
  let H : s → Matrix t t R := fun i ↦ fastDiagBlock (lam i) A₀ A₁ A₂
  let L : Matrix (s × t) (s × t) R := U_sᵀ ⊗ₖ (1 : Matrix t t R)
  let M_R : Matrix (s × t) (s × t) R := U_s ⊗ₖ (1 : Matrix t t R)
  let w : s × t → R := fun ij ↦ ((H ij.1)⁻¹ *ᵥ fun j' ↦ (L *ᵥ r) (ij.1, j')) ij.2
  have hM_R : IsUnit M_R := (isUnit_kronecker_one hU).1
  have hL : IsUnit L := (isUnit_kronecker_one ((Matrix.isUnit_transpose U_s).mpr hU)).1
  have hM_R_det : IsUnit M_R.det := (Matrix.isUnit_iff_isUnit_det M_R).mp hM_R
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hw_step : M_R⁻¹ *ᵥ (M_R *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_R hM_R_det, Matrix.one_mulVec]
  have hblock_w : fastDiagBlockDiag H *ᵥ w = L *ᵥ r := by
    ext ⟨i, j⟩
    rw [fastDiagBlockDiag_mulVec]
    have hHi_det : IsUnit (H i).det := (Matrix.isUnit_iff_isUnit_det (H i)).mp (hH i)
    have hinv : H i *ᵥ ((H i)⁻¹ *ᵥ fun j' ↦ (L *ᵥ r) (i, j')) = fun j' ↦ (L *ᵥ r) (i, j') := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (H i) hHi_det, Matrix.one_mulVec]
    exact congr_fun hinv j
  rw [fastDiagonalization_factorization hU lam A₀ A₁ A₂, fastDiagSolve_def]
  change (L⁻¹ * fastDiagBlockDiag H * M_R⁻¹) *ᵥ (M_R *ᵥ w) = r
  calc (L⁻¹ * fastDiagBlockDiag H * M_R⁻¹) *ᵥ (M_R *ᵥ w)
      = (L⁻¹ * fastDiagBlockDiag H) *ᵥ (M_R⁻¹ *ᵥ (M_R *ᵥ w)) :=
        (Matrix.mulVec_mulVec (M_R *ᵥ w) (L⁻¹ * fastDiagBlockDiag H) M_R⁻¹).symm
    _ = (L⁻¹ * fastDiagBlockDiag H) *ᵥ w := by rw [hw_step]
    _ = L⁻¹ *ᵥ (fastDiagBlockDiag H *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    _ = L⁻¹ *ᵥ (L *ᵥ r) := by rw [hblock_w]
    _ = r := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL_det, Matrix.one_mulVec]

end FastDiagonalization

/-! ### 6. Concrete `2 × 2` SPD pencil witness -/

section Witness

/-- Concrete `2 × 2` real SPD pencil witness: `M = diag(4, 9)` and `K = diag(8, 27)` are
simultaneously diagonalized by `U = diag(1/2, 1/3)` with strictly positive generalized
eigenvalues `d = (2, 3)`. -/
theorem exists_spd_generalizedEigenDecomp_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ (K M U : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        K.IsHermitian ∧ K.PosDef ∧ M.PosDef ∧
          IsGeneralizedEigenDecomp K M U d ∧ ∀ i, 0 < d i := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  let dK : Fin 2 → ℝ := ![8, 27]
  let dM : Fin 2 → ℝ := ![4, 9]
  let dU : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let d : Fin 2 → ℝ := ![2, 3]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dK
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dM
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal dU
  have hK_pos : K.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [dK]
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [dM]
  have hdecomp : IsGeneralizedEigenDecomp K M U d := by
    refine ⟨?_, ?_⟩
    · simp only [K, U, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> norm_num [dU, dK, d]
    · simp only [M, U, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> norm_num [dU, dM]
  refine ⟨hnt, K, M, U, d, hK_pos.isHermitian, hK_pos, hM_pos, hdecomp, ?_⟩
  intro i
  fin_cases i <;> norm_num [d]

end Witness

end NumericalAnalysis
