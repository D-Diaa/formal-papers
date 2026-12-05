/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Algebra.Order.Chebyshev

/-!
# Symmetrized Smoothers, Gauss–Seidel Spectral Equivalence, and Spectral Two-Grid Convergence

Algebraic, Loewner-order, generalized-eigenbasis, and domain-aggregation convergence theory for
two-grid Algebraic Multigrid (AMG) with general non-symmetric smoothers and symmetric Gauss–Seidel:

1. **Symmetrized smoothers and Falgout–Vassilevski (2005) two-grid convergence**:
   `Matrix.symmSmoother` ($\bar{M} = M (M + M^{\mathsf{T}} - A)^{-1} M^{\mathsf{T}}$),
   `Matrix.adjointSymmSmoother` ($\tilde{M} = M^{\mathsf{T}} (M + M^{\mathsf{T}} - A)^{-1} M$), and
   `Matrix.twoGridPrecondInv`, together with exact inverse factorizations, symmetry and positive
   definiteness, Loewner dominance $A \le \bar{M}, \tilde{M}$, error-transfer identity
   $E_{\mathrm{TG}} = I - B_{\mathrm{TG}}^{-1} A$, smoother $A$-contraction, and the sharp
   Falgout–Vassilevski contraction bound $(1 - 1/K)$ for both one-step and $\nu$-step ($\nu \ge 1$)
   smoothed two-grid propagators.
2. **Contrast-independent symmetric Gauss–Seidel equivalence**: for any symmetric positive-definite
   matrix $A = D - L - U$ with at most $s$ nonzero entries per row and Gauss–Seidel smoother
   $M = D - L$, we establish $M + M^{\mathsf{T}} - A = D$, $\bar{M}^{-1} = M_{\mathrm{SGS}}^{-1}$,
   SPD entrywise Cauchy–Schwarz $A_{ij}^2 \le A_{ii} A_{jj}$, and the contrast-independent
   Loewner bounds $\tilde{M} \le s^2 D$ and $\bar{M} \le s^2 D$.
3. **Generalized eigenbasis local projection error estimate**: `Matrix.localSpectralProj`,
   complete $B$-orthonormal expansion, orthogonality, exact Parseval energy formulas, and spectral
   cutoff bounds $\|v - \Pi_S v\|_B^2 \le \lambda^{-1} \|v\|_A^2$ (with adaptive threshold and
   monotone prefix specializations).
4. **Partition-of-unity global aggregation, end-to-end two-grid contraction, and witnesses**:
   finite-overlap Cauchy–Schwarz $D$-norm aggregation, explicit aggregated prolongation
   `Matrix.spectralAggProlongation`, the combined two-grid contraction bound with
   $K_{\mathrm{TG}} = s^2 C_{\mathrm{ov}} C_A / \lambda_{\min}$, and concrete nontrivial witnesses
   on `Fin 2` and `Fin 3`.

## Main declarations

- `Matrix.symmSmoother`, `Matrix.adjointSymmSmoother`, `Matrix.twoGridPrecondInv`,
  `Matrix.inv_symmSmoother`, `Matrix.inv_adjointSymmSmoother`, `Matrix.posDef_symmSmoother`,
  `Matrix.posDef_adjointSymmSmoother`, `Matrix.le_symmSmoother`, `Matrix.le_adjointSymmSmoother`,
  `Matrix.twoGridErrorMatrix_one_eq_one_sub_twoGridPrecondInv_mul`,
  `Matrix.energyQuad_twoGridErrorMatrix_one_le_of_weakApprox`,
  `Matrix.energyQuad_twoGridErrorMatrix_le_of_weakApprox`.
- `Matrix.PosDef.adjointSymmSmoother_gaussSeidel_le`, `Matrix.PosDef.symmSmoother_gaussSeidel_le`,
  `Matrix.inv_symmSmoother_gaussSeidel`, `Matrix.PosSemidef.sq_apply_le_diag_mul_diag`.
- `Matrix.localSpectralProj`, `Matrix.IsPencilEigenbasis.localSpectralProj_univ`,
  `Matrix.IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj`,
  `Matrix.IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le`,
  `Matrix.IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_filter_lt`,
  `Matrix.IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_prefix`.
- `Matrix.energyQuad_diagonal_sum_pou_le`, `Matrix.energyQuad_diagonal_sub_agg_le_of_local`,
  `Matrix.spectralAggProlongation`, `Matrix.energyQuad_twoGridErrorMatrix_gaussSeidel_spectral_le`.
- `Matrix.exists_symmGaussSeidel_twoGrid_highContrast_fin_three`,
  `Matrix.exists_localSpectralProj_eigenbasis_fin_two`,
  `Matrix.exists_overlapping_pou_spectralTwoGrid_fin_three`.
-/

@[expose] public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis isPencilEigenbasis_iff pencilProjector
  pencilProjector_def)

/-! ### 1. Symmetrized Smoothers, Two-Grid Preconditioner, and Falgout–Vassilevski Contraction -/

section SymmSmootherDefs

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]

/-- The symmetrized smoother `M̄ = M * (M + Mᵀ - A)⁻¹ * Mᵀ` associated with fine-grid matrix `A`
and smoother `M`. -/
noncomputable def symmSmoother (A M : Matrix I I R) : Matrix I I R :=
  M * (M + Mᵀ - A)⁻¹ * Mᵀ

/-- Definitional expansion of `Matrix.symmSmoother`. -/
theorem symmSmoother_def (A M : Matrix I I R) :
    symmSmoother A M = M * (M + Mᵀ - A)⁻¹ * Mᵀ := rfl

@[simp, grind =]
theorem symmSmoother_zero_right (A : Matrix I I R) :
    symmSmoother A (0 : Matrix I I R) = 0 := by simp [symmSmoother_def]

/-- The adjoint symmetrized smoother `M̃ = Mᵀ * (M + Mᵀ - A)⁻¹ * M` associated with `A` and `M`. -/
noncomputable def adjointSymmSmoother (A M : Matrix I I R) : Matrix I I R :=
  Mᵀ * (M + Mᵀ - A)⁻¹ * M

/-- Definitional expansion of `Matrix.adjointSymmSmoother`. -/
theorem adjointSymmSmoother_def (A M : Matrix I I R) :
    adjointSymmSmoother A M = Mᵀ * (M + Mᵀ - A)⁻¹ * M := rfl

@[simp, grind =]
theorem adjointSymmSmoother_zero_right (A : Matrix I I R) :
    adjointSymmSmoother A (0 : Matrix I I R) = 0 := by simp [adjointSymmSmoother_def]

/-- `adjointSymmSmoother A M` equals `symmSmoother A Mᵀ`. -/
theorem adjointSymmSmoother_eq_symmSmoother_transpose (A M : Matrix I I R) :
    adjointSymmSmoother A M = symmSmoother A Mᵀ := by
  rw [adjointSymmSmoother_def, symmSmoother_def, transpose_transpose, add_comm Mᵀ M]

/-- The inverse of the symmetrized two-grid AMG preconditioner
`B_TG⁻¹ = M̄⁻¹ + (1 - (Mᵀ)⁻¹ * A) * P * (Pᵀ * A * P)⁻¹ * Pᵀ * (1 - A * M⁻¹)`. -/
noncomputable def twoGridPrecondInv (A : Matrix I I R) (P : Matrix I J R) (M : Matrix I I R) :
    Matrix I I R :=
  (symmSmoother A M)⁻¹ +
    (1 - (Mᵀ)⁻¹ * A) * P * (amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * (1 - A * M⁻¹)

/-- Definitional expansion of `Matrix.twoGridPrecondInv`. -/
theorem twoGridPrecondInv_def (A : Matrix I I R) (P : Matrix I J R) (M : Matrix I I R) :
    twoGridPrecondInv A P M =
      (symmSmoother A M)⁻¹ +
        (1 - (Mᵀ)⁻¹ * A) * P * (amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ * (1 - A * M⁻¹) := rfl

@[simp, grind =]
theorem twoGridPrecondInv_zero_prolongation (A : Matrix I I R) (M : Matrix I I R) :
    twoGridPrecondInv A (0 : Matrix I J R) M = (symmSmoother A M)⁻¹ := by
  simp [twoGridPrecondInv_def]

@[simp, grind =]
theorem twoGridPrecondInv_zero_left (P : Matrix I J R) (M : Matrix I I R) :
    twoGridPrecondInv (0 : Matrix I I R) P M = (symmSmoother (0 : Matrix I I R) M)⁻¹ := by
  simp [twoGridPrecondInv_def]

end SymmSmootherDefs

section SymmSmootherAlgebra

/-- Symmetry of `M + Mᵀ - A` implies symmetry of `A`. -/
theorem isSymm_of_isSymm_add_transpose_sub {I R : Type*} [Ring R] {A M : Matrix I I R}
    (hS : (M + Mᵀ - A).IsSymm) : A.IsSymm := by
  have htr : Mᵀ + M - Aᵀ = M + Mᵀ - A := by
    simpa only [IsSymm, transpose_sub, transpose_add, transpose_transpose] using hS.eq
  rw [add_comm Mᵀ M] at htr; exact sub_right_inj.mp htr

variable {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n R}
    (hX : IsUnit X) : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n R}
    (hX : IsUnit X) : IsUnit Xᵀ :=
  Xᵀ.isUnit_iff_isUnit_det.mpr (by simpa only [det_transpose] using isUnit_det_of_isUnit hX)

/-- Symmetry of `Matrix.symmSmoother` whenever `A` is symmetric. -/
theorem isSymm_symmSmoother {A : Matrix I I R} (hA : A.IsSymm) (M : Matrix I I R) :
    (symmSmoother A M).IsSymm := by
  have hS : (M + Mᵀ - A)ᵀ = M + Mᵀ - A := by
    rw [transpose_sub, transpose_add, transpose_transpose, hA.eq, add_comm]
  rw [IsSymm, symmSmoother_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hS, Matrix.mul_assoc]

/-- Symmetry of `Matrix.adjointSymmSmoother` whenever `A` is symmetric. -/
theorem isSymm_adjointSymmSmoother {A : Matrix I I R} (hA : A.IsSymm) (M : Matrix I I R) :
    (adjointSymmSmoother A M).IsSymm := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]; exact isSymm_symmSmoother hA Mᵀ

/-- Symmetry of `Matrix.twoGridPrecondInv` whenever `A` is symmetric. -/
theorem isSymm_twoGridPrecondInv [Fintype J] [DecidableEq J] {A : Matrix I I R} (hA : A.IsSymm)
    (P : Matrix I J R) (M : Matrix I I R) : (twoGridPrecondInv A P M).IsSymm := by
  have hAc : (amgCoarseMatrix Pᵀ A P)ᵀ = amgCoarseMatrix Pᵀ A P := by
    rw [amgCoarseMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  rw [IsSymm, twoGridPrecondInv_def, transpose_add, transpose_nonsing_inv,
    (isSymm_symmSmoother hA M).eq]
  congr 1; simp only [transpose_mul, transpose_sub, transpose_one, transpose_transpose,
    transpose_nonsing_inv, hA.eq, hAc, Matrix.mul_assoc]

/-- Exact inverse formula `(symmSmoother A M)⁻¹ = (Mᵀ)⁻¹ * (M + Mᵀ - A) * M⁻¹` when `M` and
`M + Mᵀ - A` are invertible. -/
theorem inv_symmSmoother {A M : Matrix I I R} (hM : IsUnit M) (hS : IsUnit (M + Mᵀ - A)) :
    (symmSmoother A M)⁻¹ = (Mᵀ)⁻¹ * (M + Mᵀ - A) * M⁻¹ := by
  have hMd := isUnit_det_of_isUnit hM
  have hMtd := isUnit_det_of_isUnit (isUnit_transpose_of_isUnit hM)
  have hSd := isUnit_det_of_isUnit hS
  refine Matrix.inv_eq_right_inv ?_
  have h1 : Mᵀ * ((Mᵀ)⁻¹ * (M + Mᵀ - A) * M⁻¹) = (M + Mᵀ - A) * M⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv Mᵀ hMtd, Matrix.one_mul]
  rw [symmSmoother_def, Matrix.mul_assoc (M * (M + Mᵀ - A)⁻¹), h1, ← Matrix.mul_assoc,
    Matrix.mul_assoc M, nonsing_inv_mul _ hSd, Matrix.mul_one, mul_nonsing_inv M hMd]

/-- Exact inverse formula `(adjointSymmSmoother A M)⁻¹ = M⁻¹ * (M + Mᵀ - A) * (Mᵀ)⁻¹` when `M`
and `M + Mᵀ - A` are invertible. -/
theorem inv_adjointSymmSmoother {A M : Matrix I I R} (hM : IsUnit M) (hS : IsUnit (M + Mᵀ - A)) :
    (adjointSymmSmoother A M)⁻¹ = M⁻¹ * (M + Mᵀ - A) * (Mᵀ)⁻¹ := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  simpa only [transpose_transpose, add_comm Mᵀ M] using inv_symmSmoother (A := A)
    (isUnit_transpose_of_isUnit hM) (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS)

/-- Exact difference identity `symmSmoother A M - A = (M - A)ᵀ * (M + Mᵀ - A)⁻¹ * (M - A)`. -/
theorem symmSmoother_sub_eq {A M : Matrix I I R} (hA : A.IsSymm) (hS : IsUnit (M + Mᵀ - A)) :
    symmSmoother A M - A = (M - A)ᵀ * (M + Mᵀ - A)⁻¹ * (M - A) := by
  set S := M + Mᵀ - A; have hSd := isUnit_det_of_isUnit hS
  have hM_eq : M = S - (M - A)ᵀ := by rw [transpose_sub, hA.eq]; dsimp only [S]; abel
  have hMt_eq : Mᵀ = S - (M - A) := by dsimp only [S]; abel
  rw [symmSmoother_def]
  calc M * S⁻¹ * Mᵀ - A
    _ = (S - (M - A)ᵀ) * S⁻¹ * (S - (M - A)) - A := by rw [← hM_eq, ← hMt_eq]
    _ = (1 - (M - A)ᵀ * S⁻¹) * (S - (M - A)) - A := by rw [Matrix.sub_mul, mul_nonsing_inv S hSd]
    _ = S - (M - A) - (M - A)ᵀ * S⁻¹ * S + (M - A)ᵀ * S⁻¹ * (M - A) - A := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    _ = S - (M - A) - (M - A)ᵀ + (M - A)ᵀ * S⁻¹ * (M - A) - A := by
          rw [Matrix.mul_assoc ((M - A)ᵀ) S⁻¹ S, nonsing_inv_mul S hSd, Matrix.mul_one]
    _ = (M - A)ᵀ * S⁻¹ * (M - A) := by rw [transpose_sub, hA.eq]; dsimp only [S]; abel

/-- Exact difference identity `adjointSymmSmoother A M - A = (M - A) * (M + Mᵀ - A)⁻¹ * (M - A)ᵀ`.
-/
theorem adjointSymmSmoother_sub_eq {A M : Matrix I I R} (hA : A.IsSymm)
    (hS : IsUnit (M + Mᵀ - A)) :
    adjointSymmSmoother A M - A = (M - A) * (M + Mᵀ - A)⁻¹ * (M - A)ᵀ := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  simpa only [transpose_sub, transpose_transpose, hA.eq, add_comm Mᵀ M] using symmSmoother_sub_eq
    (A := A) (M := Mᵀ) hA (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS)

private lemma inv_transpose_mul_add_transpose_sub_mul_inv {A M : Matrix I I R} (hM : IsUnit M) :
    (Mᵀ)⁻¹ * (M + Mᵀ - A) * M⁻¹ = M⁻¹ + (Mᵀ)⁻¹ - (Mᵀ)⁻¹ * A * M⁻¹ := by
  have hMd := isUnit_det_of_isUnit hM
  have hMtd := isUnit_det_of_isUnit (isUnit_transpose_of_isUnit hM)
  calc (Mᵀ)⁻¹ * (M + Mᵀ - A) * M⁻¹
    _ = (Mᵀ)⁻¹ * (M * M⁻¹) + ((Mᵀ)⁻¹ * Mᵀ) * M⁻¹ - (Mᵀ)⁻¹ * A * M⁻¹ := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
            Matrix.mul_assoc]
    _ = M⁻¹ + (Mᵀ)⁻¹ - (Mᵀ)⁻¹ * A * M⁻¹ := by
          rw [mul_nonsing_inv M hMd, nonsing_inv_mul Mᵀ hMtd, Matrix.mul_one, Matrix.one_mul,
            add_comm (Mᵀ)⁻¹ M⁻¹]

/-- Exact error-transfer identity for one pre- and one post-smoothing step:
`twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 = 1 - twoGridPrecondInv A P M * A`. -/
theorem twoGridErrorMatrix_one_eq_one_sub_twoGridPrecondInv_mul [Fintype J] [DecidableEq J]
    {A M : Matrix I I R} (P : Matrix I J R) (hM : IsUnit M) (hS : IsUnit (M + Mᵀ - A)) :
    twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 =
      1 - twoGridPrecondInv A P M * A := by
  have hsmooth : (1 - (Mᵀ)⁻¹ * A) * (1 - M⁻¹ * A) = 1 - (symmSmoother A M)⁻¹ * A := by
    rw [inv_symmSmoother hM hS, inv_transpose_mul_add_transpose_sub_mul_inv hM]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]; abel
  have hcomm : A * (1 - M⁻¹ * A) = (1 - A * M⁻¹) * A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  set S_pre := 1 - M⁻¹ * A; set S_post := 1 - (Mᵀ)⁻¹ * A
  set C := P * (amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ
  calc twoGridErrorMatrix A P S_pre S_post 1
    _ = S_post * (1 - C * A) * S_pre := by
          rw [twoGridErrorMatrix_one, amgErrorPropagation_def, amgCoarseCorrection_def]
    _ = S_post * S_pre - S_post * (C * (A * S_pre)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (1 - (symmSmoother A M)⁻¹ * A) - (S_post * C * (1 - A * M⁻¹)) * A := by
          rw [hsmooth, hcomm]; simp only [Matrix.mul_assoc]
    _ = 1 - twoGridPrecondInv A P M * A := by
          rw [twoGridPrecondInv_def, Matrix.add_mul]; dsimp only [S_post, C]
          simp only [Matrix.mul_assoc]; abel

/-- Exact energy drop for one pre-smoothing step `1 - M⁻¹ * A`:
`energyQuad A v - energyQuad A ((1 - M⁻¹ * A) *ᵥ v) = energyQuad (symmSmoother A M)⁻¹ (A *ᵥ v)`. -/
theorem energyQuad_sub_energyQuad_one_sub_inv_mul {A M : Matrix I I R} (hA : A.IsSymm)
    (hM : IsUnit M) (hS : IsUnit (M + Mᵀ - A)) (v : I → R) :
    energyQuad A v - energyQuad A ((1 - M⁻¹ * A) *ᵥ v) =
      energyQuad (symmSmoother A M)⁻¹ (A *ᵥ v) := by
  have hmat : A - (1 - M⁻¹ * A)ᵀ * A * (1 - M⁻¹ * A) = A * (symmSmoother A M)⁻¹ * A := by
    rw [inv_symmSmoother hM hS, transpose_sub, transpose_one, transpose_mul,
      transpose_nonsing_inv, hA.eq, inv_transpose_mul_add_transpose_sub_mul_inv hM]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]; abel
  have hq : energyQuad A ((1 - M⁻¹ * A) *ᵥ v) =
      v ⬝ᵥ (((1 - M⁻¹ * A)ᵀ * A * (1 - M⁻¹ * A)) *ᵥ v) := by
    rw [energyQuad_apply]; nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  calc energyQuad A v - energyQuad A ((1 - M⁻¹ * A) *ᵥ v)
    _ = v ⬝ᵥ ((A - (1 - M⁻¹ * A)ᵀ * A * (1 - M⁻¹ * A)) *ᵥ v) := by
          rw [energyQuad_apply, hq, sub_mulVec, dotProduct_sub]
    _ = energyQuad (symmSmoother A M)⁻¹ (A *ᵥ v) := by
          rw [hmat, energyQuad_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            ← mulVec_transpose, hA.eq]

/-- Exact energy drop for one post-smoothing step `1 - (Mᵀ)⁻¹ * A`:
`energyQuad A v - energyQuad A ((1 - (Mᵀ)⁻¹ * A) *ᵥ v) =
  energyQuad (adjointSymmSmoother A M)⁻¹ (A *ᵥ v)`. -/
theorem energyQuad_sub_energyQuad_one_sub_transpose_inv_mul {A M : Matrix I I R} (hA : A.IsSymm)
    (hM : IsUnit M) (hS : IsUnit (M + Mᵀ - A)) (v : I → R) :
    energyQuad A v - energyQuad A ((1 - (Mᵀ)⁻¹ * A) *ᵥ v) =
      energyQuad (adjointSymmSmoother A M)⁻¹ (A *ᵥ v) := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  simpa only [transpose_transpose] using energyQuad_sub_energyQuad_one_sub_inv_mul hA
    (isUnit_transpose_of_isUnit hM) (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS) v

end SymmSmootherAlgebra

section SymmSmootherReal

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Positive definiteness of `Matrix.symmSmoother A M` when `M` is invertible and `M + Mᵀ - A`
is positive definite. -/
theorem posDef_symmSmoother {A M : Matrix I I ℝ} (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef) :
    (symmSmoother A M).PosDef := by
  rw [symmSmoother_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hM)

/-- Positive definiteness of `Matrix.adjointSymmSmoother A M` when `M` is invertible and
`M + Mᵀ - A` is positive definite. -/
theorem posDef_adjointSymmSmoother {A M : Matrix I I ℝ} (hM : IsUnit M)
    (hS : (M + Mᵀ - A).PosDef) : (adjointSymmSmoother A M).PosDef := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  exact posDef_symmSmoother (isUnit_transpose_of_isUnit hM)
    (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS)

/-- Loewner lower bound `A ≤ symmSmoother A M` whenever `(M + Mᵀ - A).PosDef`. -/
theorem le_symmSmoother {A M : Matrix I I ℝ} (hS : (M + Mᵀ - A).PosDef) :
    A ≤ symmSmoother A M := by
  have hA := isSymm_of_isSymm_add_transpose_sub (isHermitian_iff_isSymm.mp hS.isHermitian)
  rw [Matrix.le_iff, symmSmoother_sub_eq hA hS.isUnit, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.inv.posSemidef.conjTranspose_mul_mul_same (M - A)

/-- Loewner lower bound `A ≤ adjointSymmSmoother A M` whenever `(M + Mᵀ - A).PosDef`. -/
theorem le_adjointSymmSmoother {A M : Matrix I I ℝ} (hS : (M + Mᵀ - A).PosDef) :
    A ≤ adjointSymmSmoother A M := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  exact le_symmSmoother (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS)

/-- Quadratic energy dominance `energyQuad A v ≤ energyQuad (symmSmoother A M) v` whenever
`(M + Mᵀ - A).PosDef`. -/
theorem energyQuad_le_symmSmoother {A M : Matrix I I ℝ} (hS : (M + Mᵀ - A).PosDef) (v : I → ℝ) :
    energyQuad A v ≤ energyQuad (symmSmoother A M) v := by
  have hnn : 0 ≤ v ⬝ᵥ ((symmSmoother A M - A) *ᵥ v) := by
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (le_symmSmoother hS)).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub] at hnn; simp only [energyQuad_apply]; linarith

/-- Quadratic energy dominance `energyQuad A v ≤ energyQuad (adjointSymmSmoother A M) v` whenever
`(M + Mᵀ - A).PosDef`. -/
theorem energyQuad_le_adjointSymmSmoother {A M : Matrix I I ℝ} (hS : (M + Mᵀ - A).PosDef)
    (v : I → ℝ) : energyQuad A v ≤ energyQuad (adjointSymmSmoother A M) v := by
  rw [adjointSymmSmoother_eq_symmSmoother_transpose]
  exact energyQuad_le_symmSmoother (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS) v

/-- Pre-smoother `A`-energy contraction `energyQuad A ((1 - M⁻¹ * A) *ᵥ v) ≤ energyQuad A v`
under `(M + Mᵀ - A).PosDef` and `IsUnit M`. -/
theorem energyQuad_one_sub_inv_mul_le {A M : Matrix I I ℝ} (hM : IsUnit M)
    (hS : (M + Mᵀ - A).PosDef) (v : I → ℝ) :
    energyQuad A ((1 - M⁻¹ * A) *ᵥ v) ≤ energyQuad A v := by
  have hA := isSymm_of_isSymm_add_transpose_sub (isHermitian_iff_isSymm.mp hS.isHermitian)
  have hdrop := energyQuad_sub_energyQuad_one_sub_inv_mul hA hM hS.isUnit v
  have hnn := (posDef_symmSmoother hM hS).inv.energyQuad_nonneg (A *ᵥ v)
  linarith

/-- Post-smoother `A`-energy contraction `energyQuad A ((1 - (Mᵀ)⁻¹ * A) *ᵥ v) ≤ energyQuad A v`
under `(M + Mᵀ - A).PosDef` and `IsUnit M`. -/
theorem energyQuad_one_sub_transpose_inv_mul_le {A M : Matrix I I ℝ} (hM : IsUnit M)
    (hS : (M + Mᵀ - A).PosDef) (v : I → ℝ) :
    energyQuad A ((1 - (Mᵀ)⁻¹ * A) *ᵥ v) ≤ energyQuad A v := by
  rw [← transpose_transpose M]
  exact energyQuad_one_sub_inv_mul_le (isUnit_transpose_of_isUnit hM)
    (by simpa only [transpose_transpose, add_comm Mᵀ M] using hS) v

/-- Nonnegativity of `energyQuad A` on the two-grid error propagator whenever `A.PosSemidef`. -/
theorem energyQuad_twoGridErrorMatrix_nonneg [Fintype J] [DecidableEq J] {A : Matrix I I ℝ}
    (hA : A.PosSemidef) (P : Matrix I J ℝ) (M : Matrix I I ℝ) (ν : ℕ) (v : I → ℝ) :
    0 ≤ energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) ν *ᵥ v) := by
  simpa only [energyQuad_apply, star_trivial] using hA.dotProduct_mulVec_nonneg _

end SymmSmootherReal

section FalgoutVassilevski

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma exists_nonzero_orth_prolongation {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP_ns : ¬ Function.Surjective P.mulVec) :
    ∃ v : I → ℝ, v ≠ 0 ∧ Pᵀ *ᵥ (A *ᵥ v) = 0 := by
  classical
  let R : Submodule ℝ (EuclideanSpace ℝ I) := LinearMap.range P.toEuclideanLin
  have hR_ne_top : R ≠ ⊤ := fun htop ↦ hP_ns fun y ↦ by
    obtain ⟨u, hu⟩ := htop.symm ▸ (Submodule.mem_top : WithLp.toLp 2 y ∈ ⊤)
    exact ⟨u.ofLp, by simpa [toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hu⟩
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hR_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot))
  have hPTw : Pᵀ *ᵥ w.ofLp = 0 := by
    ext j
    have hj := (Submodule.mem_orthogonal R w).mp hw_mem _ ⟨WithLp.toLp 2 (Pi.single j 1), rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hj
    have hej : (P.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp =
        P *ᵥ Pi.single j (1 : ℝ) := rfl
    rw [hej, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm] at hj
    simpa [dotProduct, Pi.single_apply] using hj
  have hAdet := isUnit_det_of_isUnit hA.isUnit
  refine ⟨A⁻¹ *ᵥ w.ofLp, fun hv ↦ hw_ne (WithLp.ofLp_injective 2 ?_), ?_⟩
  · have h := congrArg (A *ᵥ ·) hv
    rwa [mulVec_mulVec, mul_nonsing_inv A hAdet, one_mulVec, mulVec_zero] at h
  · have hAw : A *ᵥ (A⁻¹ *ᵥ w.ofLp) = w.ofLp := by
      rw [mulVec_mulVec, mul_nonsing_inv A hAdet, one_mulVec]
    rw [hAw, hPTw]

/-- **Lower bound `1 ≤ K` on the weak approximation constant** whenever `P.mulVec` is not
surjective (in particular whenever `Fintype.card J < Fintype.card I`). -/
theorem one_le_of_weakApprox_of_not_surjective [DecidableEq I] {A M : Matrix I I ℝ}
    (hA : A.PosDef) (hS : (M + Mᵀ - A).PosDef) {P : Matrix I J ℝ}
    (hP_ns : ¬ Function.Surjective P.mulVec) {K : ℝ}
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v) : 1 ≤ K := by
  obtain ⟨v, hv_ne, hv_orth⟩ := exists_nonzero_orth_prolongation hA hP_ns
  obtain ⟨w, hw⟩ := hK v
  have horth : energyQuad A (v - P *ᵥ w) = energyQuad A v + energyQuad A (P *ᵥ w) := by
    have hcross2 : (P *ᵥ w) ⬝ᵥ (A *ᵥ v) = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hv_orth, zero_dotProduct]
    have hcross : v ⬝ᵥ (A *ᵥ (P *ᵥ w)) = 0 := by
      rw [hA.isHermitian.isSymm.dotProduct_mulVec_comm, hcross2]
    simp only [energyQuad_apply, mulVec_sub, dotProduct_sub, sub_dotProduct, hcross, hcross2,
      sub_zero, zero_sub]; ring
  have hle_Mtilde := energyQuad_le_adjointSymmSmoother hS (v - P *ᵥ w)
  have hPw_nn := hA.energyQuad_nonneg (P *ᵥ w)
  exact (le_mul_iff_one_le_left (hA.energyQuad_pos hv_ne)).mp (by linarith)

/-- A prolongation matrix `P : Matrix I J ℝ` cannot be surjective when
`Fintype.card J < Fintype.card I`. -/
theorem not_surjective_mulVec_of_card_lt {P : Matrix I J ℝ}
    (hcard : Fintype.card J < Fintype.card I) : ¬ Function.Surjective P.mulVec := by
  intro hsurj
  have := LinearMap.finrank_le_finrank_of_surjective
    (show Function.Surjective P.mulVecLin from hsurj)
  simp only [Module.finrank_pi] at this; omega

/-- **Falgout–Vassilevski (2005) single-step energy contraction** (sharp operator-norm squared
form): if `A.PosDef`, `IsUnit M`, `(M + Mᵀ - A).PosDef`, `Function.Injective P.mulVec`, and weak
approximation holds with `0 < K`, then
`energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
  (1 - 1 / K) ^ 2 * energyQuad A v` for every `v`. -/
theorem energyQuad_twoGridErrorMatrix_one_sq_le_of_weakApprox [DecidableEq I] [DecidableEq J]
    {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {K : ℝ} (hK_pos : 0 < K)
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v) (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
      (1 - 1 / K) ^ 2 * energyQuad A v := by
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hMtilde : (adjointSymmSmoother A M).PosDef := posDef_adjointSymmSmoother hM hS
  have hAc : IsUnit (amgCoarseMatrix Pᵀ A P) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (posDef_amgCoarseMatrix hA hP).isUnit
  set S_pre := 1 - M⁻¹ * A; set S_post := 1 - (Mᵀ)⁻¹ * A
  set E_c := amgErrorPropagation Pᵀ A P; set E_TG := twoGridErrorMatrix A P S_pre S_post 1
  set y := E_c *ᵥ (S_pre *ᵥ v)
  have hETG_y : E_TG *ᵥ v = S_post *ᵥ y := by
    dsimp only [E_TG, E_c, y]; rw [twoGridErrorMatrix_one, mulVec_mulVec, mulVec_mulVec]
  have hy_energy : energyQuad A y = v ⬝ᵥ (A *ᵥ (E_TG *ᵥ v)) := by
    have hS_adj : A * S_post = S_preᵀ * A := mul_one_sub_inv_transpose_mul hA_symm M
    have hEc_sym : E_cᵀ * A * E_c = A * E_c := by
      rw [(mul_amgErrorPropagation_eq_transpose_mul hA_symm P).symm, Matrix.mul_assoc,
        amgErrorPropagation_mul_self hAc]
    calc energyQuad A y
      _ = (S_pre *ᵥ v) ⬝ᵥ ((E_cᵀ * A * E_c) *ᵥ (S_pre *ᵥ v)) := by
            simp only [y, energyQuad_apply, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
              vecMul_transpose]
      _ = v ⬝ᵥ ((S_preᵀ * A * E_c * S_pre) *ᵥ v) := by
            rw [hEc_sym]
            simp only [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      _ = v ⬝ᵥ (A *ᵥ (E_TG *ᵥ v)) := by
            rw [← hS_adj, Matrix.mul_assoc A S_post E_c]
            dsimp only [E_TG, E_c]; rw [twoGridErrorMatrix_one]
            simp only [Matrix.mul_assoc, ← mulVec_mulVec]
  by_cases hy0 : energyQuad A y = 0
  · have hETG_le_y : energyQuad A (E_TG *ᵥ v) ≤ energyQuad A y := by
      rw [hETG_y]; exact energyQuad_one_sub_transpose_inv_mul_le hM hS y
    rw [hy0] at hETG_le_y; exact hETG_le_y.trans (mul_nonneg (sq_nonneg _) (hA.energyQuad_nonneg v))
  · obtain ⟨w, hw⟩ := hK y
    have hPTAy : Pᵀ *ᵥ (A *ᵥ y) = 0 := by
      dsimp only [y]
      rw [mulVec_mulVec, mulVec_mulVec, restriction_mul_mul_amgErrorPropagation hAc, zero_mulVec]
    have hAy_eq : energyQuad A y = (A *ᵥ y) ⬝ᵥ (y - P *ᵥ w) := by
      have horth : (A *ᵥ y) ⬝ᵥ (P *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hPTAy, zero_dotProduct]
      rw [energyQuad_apply, dotProduct_sub, dotProduct_comm _ y, horth, sub_zero]
    have hCS : (energyQuad A y) ^ 2 ≤
        energyQuad (adjointSymmSmoother A M)⁻¹ (A *ᵥ y) *
          energyQuad (adjointSymmSmoother A M) (y - P *ᵥ w) := by
      rw [hAy_eq]
      have hcs := hMtilde.inv.star_dotProduct_mulVec_mul_le
        (adjointSymmSmoother A M *ᵥ (y - P *ᵥ w)) (A *ᵥ y)
      have hMt_det := isUnit_det_of_isUnit hMtilde.isUnit
      have hMt_inv_symm : (adjointSymmSmoother A M)⁻¹ᵀ = (adjointSymmSmoother A M)⁻¹ := by
        rw [transpose_nonsing_inv, (isSymm_adjointSymmSmoother hA_symm M).eq]
      have hleft : star (adjointSymmSmoother A M *ᵥ (y - P *ᵥ w)) ⬝ᵥ
          ((adjointSymmSmoother A M)⁻¹ *ᵥ (A *ᵥ y)) = (A *ᵥ y) ⬝ᵥ (y - P *ᵥ w) := by
        rw [star_trivial, dotProduct_mulVec, ← mulVec_transpose, hMt_inv_symm, mulVec_mulVec,
          nonsing_inv_mul (adjointSymmSmoother A M) hMt_det, one_mulVec, dotProduct_comm]
      have hnorm : star (adjointSymmSmoother A M *ᵥ (y - P *ᵥ w)) ⬝ᵥ
          ((adjointSymmSmoother A M)⁻¹ *ᵥ (adjointSymmSmoother A M *ᵥ (y - P *ᵥ w))) =
          energyQuad (adjointSymmSmoother A M) (y - P *ᵥ w) := by
        rw [star_trivial, mulVec_mulVec, nonsing_inv_mul (adjointSymmSmoother A M) hMt_det,
          one_mulVec, dotProduct_comm, energyQuad_apply]
      have hr : star (A *ᵥ y) ⬝ᵥ ((adjointSymmSmoother A M)⁻¹ *ᵥ (A *ᵥ y)) =
          energyQuad (adjointSymmSmoother A M)⁻¹ (A *ᵥ y) := by rw [star_trivial, energyQuad_apply]
      rw [hleft, hnorm, hr, star_trivial, ← sq] at hcs; linarith [hcs]
    have hdrop : energyQuad (adjointSymmSmoother A M)⁻¹ (A *ᵥ y) =
        energyQuad A y - energyQuad A (E_TG *ᵥ v) := by
      rw [hETG_y]
      exact (energyQuad_sub_energyQuad_one_sub_transpose_inv_mul hA_symm hM hS.isUnit y).symm
    have hy_pos : 0 < energyQuad A y := lt_of_le_of_ne (hA.energyQuad_nonneg y) (Ne.symm hy0)
    have hCS2 : (energyQuad A y) ^ 2 ≤
        (energyQuad A y - energyQuad A (E_TG *ᵥ v)) * (K * energyQuad A y) := by
      refine hCS.trans ?_; rw [hdrop]
      exact mul_le_mul_of_nonneg_left hw (by rw [← hdrop]; exact hMtilde.inv.energyQuad_nonneg _)
    have hdiv : energyQuad A y ≤ (energyQuad A y - energyQuad A (E_TG *ᵥ v)) * K := by nlinarith
    have hETG_le_y : energyQuad A (E_TG *ᵥ v) ≤ (1 - 1 / K) * energyQuad A y := by
      have h2 : energyQuad A (E_TG *ᵥ v) ≤ ((K - 1) / K) * energyQuad A y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; linarith
      rwa [show (K - 1) / K = 1 - 1 / K by field_simp [hK_pos.ne']] at h2
    have hy_le_v : energyQuad A y ≤ (1 - 1 / K) * energyQuad A v := by
      have hcsA := hA.star_dotProduct_mulVec_mul_le v (E_TG *ᵥ v)
      simp only [star_trivial] at hcsA; rw [← hy_energy] at hcsA
      have hmul : (energyQuad A y) ^ 2 ≤ energyQuad A v * ((1 - 1 / K) * energyQuad A y) :=
        le_trans (by simpa only [sq, energyQuad_apply] using hcsA)
          (mul_le_mul_of_nonneg_left hETG_le_y (hA.energyQuad_nonneg v))
      nlinarith
    have h1K_nn : 0 ≤ 1 - 1 / K :=
      nonneg_of_mul_nonneg_left ((hA.energyQuad_nonneg (E_TG *ᵥ v)).trans hETG_le_y) hy_pos
    exact hETG_le_y.trans ((mul_le_mul_of_nonneg_left hy_le_v h1K_nn).trans_eq (by ring))

/-- **Falgout–Vassilevski (2005) single-step energy contraction**: when `1 ≤ K`,
`energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
  (1 - 1 / K) * energyQuad A v` for every `v`. -/
theorem energyQuad_twoGridErrorMatrix_one_le_of_weakApprox [DecidableEq I] [DecidableEq J]
    {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v)
    (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
      (1 - 1 / K) * energyQuad A v := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hsq := energyQuad_twoGridErrorMatrix_one_sq_le_of_weakApprox hA hM hS hP hK_pos hK v
  have h1K_nn : 0 ≤ 1 - 1 / K := sub_nonneg.mpr ((div_le_one hK_pos).mpr hK1)
  have h1K_le : 1 - 1 / K ≤ 1 := sub_le_self 1 (by positivity)
  exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hA.energyQuad_nonneg v))

/-- **Falgout–Vassilevski (2005) single-step energy contraction (non-surjective `P` form)**:
without assuming `1 ≤ K` separately, `0 < K` and `¬ Function.Surjective P.mulVec` already
force `1 ≤ K` and yield contraction factor `1 - 1 / K`. -/
theorem energyQuad_twoGridErrorMatrix_one_le_of_weakApprox_of_not_surjective [DecidableEq I]
    [DecidableEq J] {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M)
    (hS : (M + Mᵀ - A).PosDef) {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (hP_ns : ¬ Function.Surjective P.mulVec) {K : ℝ}
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v) (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
      (1 - 1 / K) * energyQuad A v :=
  energyQuad_twoGridErrorMatrix_one_le_of_weakApprox hA hM hS hP
    (one_le_of_weakApprox_of_not_surjective hA hS hP_ns hK) hK v

/-- **Linear-projector specialization** of Falgout–Vassilevski single-step energy contraction:
if `Q : Matrix J I ℝ` satisfies `energyQuad (adjointSymmSmoother A M) ((1 - P * Q) *ᵥ v) ≤
K * energyQuad A v`, then `energyQuad A (E_TG *ᵥ v) ≤ (1 - 1 / K) * energyQuad A v`. -/
theorem energyQuad_twoGridErrorMatrix_one_le_of_proj [DecidableEq I] [DecidableEq J]
    {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (Q : Matrix J I ℝ) {K : ℝ} (hK1 : 1 ≤ K)
    (hQ : ∀ v : I → ℝ, energyQuad (adjointSymmSmoother A M) ((1 - P * Q) *ᵥ v) ≤ K * energyQuad A v)
    (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
      (1 - 1 / K) * energyQuad A v :=
  energyQuad_twoGridErrorMatrix_one_le_of_weakApprox hA hM hS hP hK1
    (fun v ↦ ⟨Q *ᵥ v, by simpa only [sub_mulVec, one_mulVec, mulVec_mulVec] using hQ v⟩) v

/-- **Falgout–Vassilevski `ν`-step smoothed two-grid convergence (`ν ≥ 1`)**:
for any `ν ≥ 1`, `energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) ν *ᵥ v) ≤
(1 - 1 / K) * energyQuad A v` (and even `≤ (1 - 1 / K) ^ 2 * energyQuad A v`). -/
theorem energyQuad_twoGridErrorMatrix_sq_le_of_weakApprox [DecidableEq I] [DecidableEq J]
    {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {K : ℝ} (hK_pos : 0 < K)
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v)
    {ν : ℕ} (hν : 1 ≤ ν) (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) ν *ᵥ v) ≤
      (1 - 1 / K) ^ 2 * energyQuad A v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hν
  set S_pre := 1 - M⁻¹ * A; set S_post := 1 - (Mᵀ)⁻¹ * A
  have hfac : twoGridErrorMatrix A P S_pre S_post (k + 1) =
      S_post ^ k * twoGridErrorMatrix A P S_pre S_post 1 * S_pre ^ k := by
    rw [twoGridErrorMatrix_def, twoGridErrorMatrix_one, pow_succ S_post k, pow_succ' S_pre k]
    simp only [Matrix.mul_assoc]
  rw [hfac, ← mulVec_mulVec, ← mulVec_mulVec]
  calc energyQuad A (S_post ^ k *ᵥ (twoGridErrorMatrix A P S_pre S_post 1 *ᵥ (S_pre ^ k *ᵥ v)))
    _ ≤ (1 : ℝ) ^ k * energyQuad A (twoGridErrorMatrix A P S_pre S_post 1 *ᵥ (S_pre ^ k *ᵥ v)) :=
          energyQuad_pow_mulVec_le zero_le_one
            (fun x ↦ by simpa only [one_mul] using energyQuad_one_sub_transpose_inv_mul_le hM hS x)
            k _
    _ ≤ (1 - 1 / K) ^ 2 * energyQuad A (S_pre ^ k *ᵥ v) := by
          rw [one_pow, one_mul]
          exact energyQuad_twoGridErrorMatrix_one_sq_le_of_weakApprox hA hM hS hP hK_pos hK _
    _ ≤ (1 - 1 / K) ^ 2 * ((1 : ℝ) ^ k * energyQuad A v) :=
          mul_le_mul_of_nonneg_left (energyQuad_pow_mulVec_le zero_le_one
            (fun x ↦ by simpa only [one_mul] using energyQuad_one_sub_inv_mul_le hM hS x) k v)
            (sq_nonneg _)
    _ = (1 - 1 / K) ^ 2 * energyQuad A v := by simp

/-- **Falgout–Vassilevski `ν`-step smoothed two-grid convergence (`1 - 1 / K` form, `ν ≥ 1`)**. -/
theorem energyQuad_twoGridErrorMatrix_le_of_weakApprox [DecidableEq I] [DecidableEq J]
    {A M : Matrix I I ℝ} (hA : A.PosDef) (hM : IsUnit M) (hS : (M + Mᵀ - A).PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ v : I → ℝ, ∃ w : J → ℝ,
      energyQuad (adjointSymmSmoother A M) (v - P *ᵥ w) ≤ K * energyQuad A v)
    {ν : ℕ} (hν : 1 ≤ ν) (v : I → ℝ) :
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) ν *ᵥ v) ≤
      (1 - 1 / K) * energyQuad A v := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hsq := energyQuad_twoGridErrorMatrix_sq_le_of_weakApprox hA hM hS hP hK_pos hK hν v
  have h1K_nn : 0 ≤ 1 - 1 / K := sub_nonneg.mpr ((div_le_one hK_pos).mpr hK1)
  have h1K_le : 1 - 1 / K ≤ 1 := sub_le_self 1 (by positivity)
  exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hA.energyQuad_nonneg v))

end FalgoutVassilevski

/-! ### 2. Contrast-Independent Symmetric Gauss–Seidel Spectral Equivalence -/

section GaussSeidelEquivalence

section CommRingGS

variable {I R : Type*} [LinearOrder I] [CommRing R]

private lemma diagPart_transpose_eq (A : Matrix I I R) : A.diagPartᵀ = A.diagPart := by
  rw [diagPart_def, diagonal_transpose]

private lemma strictLowerNegPart_transpose_eq (A : Matrix I I R) :
    A.strictLowerNegPartᵀ = Aᵀ.strictUpperNegPart := by
  ext i j; simp [strictLowerNegPart_def]

/-- For symmetric `A` and forward Gauss–Seidel factor `M = A.diagPart - A.strictLowerNegPart`,
`M + Mᵀ - A = A.diagPart`. -/
theorem add_transpose_sub_gaussSeidel {A : Matrix I I R} (hA : A.IsSymm) :
    let M := A.diagPart - A.strictLowerNegPart
    M + Mᵀ - A = A.diagPart := by
  dsimp only; rw [transpose_sub, diagPart_transpose_eq, strictLowerNegPart_transpose_eq, hA.eq]
  calc A.diagPart - A.strictLowerNegPart + (A.diagPart - A.strictUpperNegPart) - A
    _ = A.diagPart - A.strictLowerNegPart + (A.diagPart - A.strictUpperNegPart) -
          (A.diagPart - A.strictLowerNegPart - A.strictUpperNegPart) := by
          rw [← eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
    _ = A.diagPart := by abel

/-- For symmetric `A`, `(A.diagPart - A.strictLowerNegPart)ᵀ = A.diagPart - A.strictUpperNegPart`.
-/
theorem transpose_diagPart_sub_strictLowerNegPart {A : Matrix I I R} (hA : A.IsSymm) :
    (A.diagPart - A.strictLowerNegPart)ᵀ = A.diagPart - A.strictUpperNegPart := by
  rw [transpose_sub, diagPart_transpose_eq, strictLowerNegPart_transpose_eq, hA.eq]

variable [Fintype I]

/-- For symmetric `A`, `symmSmoother A (A.diagPart - A.strictLowerNegPart)` equals
`(A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ * (A.diagPart - A.strictUpperNegPart)`. -/
theorem symmSmoother_gaussSeidel {A : Matrix I I R} (hA : A.IsSymm) :
    symmSmoother A (A.diagPart - A.strictLowerNegPart) =
      (A.diagPart - A.strictLowerNegPart) * A.diagPart⁻¹ *
        (A.diagPart - A.strictUpperNegPart) := by
  rw [symmSmoother_def, add_transpose_sub_gaussSeidel hA,
    transpose_diagPart_sub_strictLowerNegPart hA]

/-- For symmetric `A`, `adjointSymmSmoother A (A.diagPart - A.strictLowerNegPart)` equals
`(A.diagPart - A.strictUpperNegPart) * A.diagPart⁻¹ * (A.diagPart - A.strictLowerNegPart)`. -/
theorem adjointSymmSmoother_gaussSeidel {A : Matrix I I R} (hA : A.IsSymm) :
    adjointSymmSmoother A (A.diagPart - A.strictLowerNegPart) =
      (A.diagPart - A.strictUpperNegPart) * A.diagPart⁻¹ *
        (A.diagPart - A.strictLowerNegPart) := by
  rw [adjointSymmSmoother_def, add_transpose_sub_gaussSeidel hA,
    transpose_diagPart_sub_strictLowerNegPart hA]

/-- Exact inverse formula: for symmetric `A` with invertible `D - L` and `D`,
`(symmSmoother A (A.diagPart - A.strictLowerNegPart))⁻¹ = A.symmGaussSeidelPrecond`. -/
theorem inv_symmSmoother_gaussSeidel {A : Matrix I I R} (hA : A.IsSymm)
    (hL : IsUnit (A.diagPart - A.strictLowerNegPart)) (hD : IsUnit A.diagPart) :
    (symmSmoother A (A.diagPart - A.strictLowerNegPart))⁻¹ = A.symmGaussSeidelPrecond := by
  have hS : IsUnit (A.diagPart - A.strictLowerNegPart +
      (A.diagPart - A.strictLowerNegPart)ᵀ - A) := by
    simpa only [add_transpose_sub_gaussSeidel hA] using hD
  rw [inv_symmSmoother hL hS, add_transpose_sub_gaussSeidel hA,
    transpose_diagPart_sub_strictLowerNegPart hA, symmGaussSeidelPrecond_def]

end CommRingGS

section RealGS

section NoFintypeGS

variable {I : Type*} [LinearOrder I]

omit [LinearOrder I] in
/-- **SPD / PSD entrywise Cauchy–Schwarz**: for any positive semidefinite real matrix `A`,
`(A i j) ^ 2 ≤ A i i * A j j`. -/
theorem PosSemidef.sq_apply_le_diag_mul_diag {A : Matrix I I ℝ} (hA : A.PosSemidef) (i j : I) :
    A i j ^ 2 ≤ A i i * A j j := by
  have hdet : 0 ≤ (A.submatrix ![i, j] ![i, j]).det := (hA.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hsym : A j i = A i j := by
    simpa only [transpose_apply] using congr_fun₂ hA.isHermitian.isSymm.eq i j
  rw [hsym] at hdet; linarith [hdet]

/-- `A.diagPart` is positive definite whenever `A.PosDef`. -/
theorem PosDef.posDef_diagPart {A : Matrix I I ℝ} (hA : A.PosDef) : A.diagPart.PosDef := by
  rw [diagPart_def]; exact PosDef.diagonal fun _ ↦ hA.diag_pos

end NoFintypeGS

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- For `A.PosDef`, `A.diagPart - A.strictLowerNegPart` is invertible. -/
theorem PosDef.isUnit_diagPart_sub_strictLowerNegPart {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (A.diagPart - A.strictLowerNegPart) :=
  (isMatrixSplitting_gaussSeidel (fun _ ↦ hA.diag_pos.ne')).isUnit

/-- For `A.PosDef`, `(A.diagPart - A.strictUpperNegPart)` is invertible. -/
theorem PosDef.isUnit_diagPart_sub_strictUpperNegPart {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (A.diagPart - A.strictUpperNegPart) := by
  rw [← transpose_diagPart_sub_strictLowerNegPart hA.isHermitian.isSymm]
  exact isUnit_transpose_of_isUnit hA.isUnit_diagPart_sub_strictLowerNegPart

private lemma energyQuad_pred_mul_diagPart_inv_mul_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (p : I → I → Prop) [DecidableRel p]
    {s : ℕ} (hs_row : ∀ i : I, ({j : I | A i j ≠ 0 ∧ p i j}.toFinset).card ≤ s)
    (hs_col : ∀ j : I, ({i : I | A i j ≠ 0 ∧ p i j}.toFinset).card ≤ s) (x : I → ℝ) :
    energyQuad
        ((Matrix.of fun i j ↦ if p i j then A i j else 0)ᵀ * A.diagPart⁻¹ *
          (Matrix.of fun i j ↦ if p i j then A i j else 0)) x ≤
      (s : ℝ) ^ 2 * energyQuad A.diagPart x := by
  let B : Matrix I I ℝ := Matrix.of fun i j ↦ if p i j then A i j else 0
  have hDinv : A.diagPart⁻¹ = diagonal (fun i ↦ (A i i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagPart_def, diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ hA.diag_pos.ne']
    · simp [hij]
  have hB_quad : energyQuad (Bᵀ * A.diagPart⁻¹ * B) x = ∑ i : I, (A i i)⁻¹ * ((B *ᵥ x) i) ^ 2 := by
    rw [energyQuad_apply, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose, hDinv]
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i : I, (A i i)⁻¹ * ((B *ᵥ x) i) ^ 2 ≤
      (s : ℝ) * ∑ j ∈ {j : I | A i j ≠ 0 ∧ p i j}.toFinset, A j j * x j ^ 2 := fun i ↦ by
    let S_i : Finset I := {j : I | A i j ≠ 0 ∧ p i j}.toFinset
    have hBx_eq : (B *ᵥ x) i = ∑ j ∈ S_i, A i j * x j := by
      rw [mulVec, dotProduct]; symm
      trans ∑ j ∈ S_i, B i j * x j
      · exact Finset.sum_congr rfl fun j hj ↦ by
          simp [B, (by simpa [S_i] using hj : A i j ≠ 0 ∧ p i j).2]
      · refine Finset.sum_subset (Finset.subset_univ S_i) fun j _ hnot ↦ ?_
        have h0 : A i j = 0 ∨ ¬ p i j := by
          by_contra hcon; push Not at hcon; exact hnot (by simpa [S_i] using hcon)
        rcases h0 with hA0 | hp0
        · by_cases hp : p i j <;> simp [B, hp, hA0]
        · simp [B, hp0]
    have hcs := sq_sum_le_card_mul_sum_sq (s := S_i) (f := fun j ↦ A i j * x j)
    have hcard : (S_i.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_row i
    have hsum_sq : ∑ j ∈ S_i, (A i j * x j) ^ 2 ≤ A i i * ∑ j ∈ S_i, A j j * x j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (hA.posSemidef.sq_apply_le_diag_mul_diag i j)
        (sq_nonneg _)).trans_eq (by ring)
    have hDi_pos : 0 < A i i := hA.diag_pos
    calc (A i i)⁻¹ * ((B *ᵥ x) i) ^ 2
      _ = (A i i)⁻¹ * (∑ j ∈ S_i, A i j * x j) ^ 2 := by rw [hBx_eq]
      _ ≤ (A i i)⁻¹ * ((S_i.card : ℝ) * ∑ j ∈ S_i, (A i j * x j) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hDi_pos.le)
      _ ≤ (A i i)⁻¹ * ((s : ℝ) * (A i i * ∑ j ∈ S_i, A j j * x j ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcard hsum_sq
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg s))
              (inv_nonneg.mpr hDi_pos.le)
      _ = (s : ℝ) * ∑ j ∈ S_i, A j j * x j ^ 2 := by
            rw [← mul_assoc, mul_comm (A i i)⁻¹ (s : ℝ), mul_assoc, ← mul_assoc (A i i)⁻¹,
              inv_mul_cancel₀ hDi_pos.ne', one_mul]
  have hsum_bound : ∑ i : I, ∑ j ∈ {j : I | A i j ≠ 0 ∧ p i j}.toFinset, A j j * x j ^ 2 ≤
      (s : ℝ) * ∑ j : I, A j j * x j ^ 2 := by
    have hrew : ∀ i : I, (∑ j ∈ {j : I | A i j ≠ 0 ∧ p i j}.toFinset, A j j * x j ^ 2) =
        ∑ j : I, if A i j ≠ 0 ∧ p i j then A j j * x j ^ 2 else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    simp_rw [hrew]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol : ∑ i : I, (if A i j ≠ 0 ∧ p i j then A j j * x j ^ 2 else 0) =
        (({i : I | A i j ≠ 0 ∧ p i j}.toFinset).card : ℝ) * (A j j * x j ^ 2) := by
      rw [← Finset.sum_filter (p := fun i ↦ A i j ≠ 0 ∧ p i j), Finset.sum_const, nsmul_eq_mul]
      congr 1; exact_mod_cast congrArg Finset.card (by ext i; simp)
    rw [hcol]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs_col j)
      (mul_nonneg hA.diag_pos.le (sq_nonneg _))
  have hD_quad : energyQuad A.diagPart x = ∑ j : I, A j j * x j ^ 2 := by
    simp only [energyQuad_apply, diagPart_def, dotProduct, mulVec_diagonal, diag_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc energyQuad (Bᵀ * A.diagPart⁻¹ * B) x
    _ = ∑ i : I, (A i i)⁻¹ * ((B *ᵥ x) i) ^ 2 := hB_quad
    _ ≤ (s : ℝ) * ∑ i : I, ∑ j ∈ {j : I | A i j ≠ 0 ∧ p i j}.toFinset, A j j * x j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ (s : ℝ) * ((s : ℝ) * ∑ j : I, A j j * x j ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg s)
    _ = (s : ℝ) ^ 2 * energyQuad A.diagPart x := by rw [hD_quad]; ring

omit [LinearOrder I] in
private lemma card_filter_le_row_sparsity {A : Matrix I I ℝ} (hA_symm : A.IsSymm)
    {s : ℕ} (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s) (p : I → I → Prop)
    [DecidableRel p] : (∀ i : I, ({j : I | A i j ≠ 0 ∧ p i j}.toFinset).card ≤ s) ∧
      (∀ j : I, ({i : I | A i j ≠ 0 ∧ p i j}.toFinset).card ≤ s) := by
  refine ⟨fun i ↦ (Finset.card_le_card fun j hj ↦ ?_).trans (hs i),
    fun j ↦ (Finset.card_le_card fun i hi ↦ ?_).trans (hs j)⟩
  · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hj ⊢; exact hj.1
  · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    have hsym : A j i = A i j := by simpa only [transpose_apply] using congr_fun₂ hA_symm.eq i j
    rw [hsym]; exact hi.1

/-- **Contrast-independent symmetric Gauss–Seidel energy bound** for `adjointSymmSmoother`:
if `A.PosDef` has at most `s` nonzero entries per row, then for
`M = A.diagPart - A.strictLowerNegPart`,
`energyQuad (adjointSymmSmoother A M) x ≤ s ^ 2 * energyQuad A.diagPart x`. -/
theorem PosDef.energyQuad_adjointSymmSmoother_gaussSeidel_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {s : ℕ} (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s) (x : I → ℝ) :
    energyQuad (adjointSymmSmoother A (A.diagPart - A.strictLowerNegPart)) x ≤
      (s : ℝ) ^ 2 * energyQuad A.diagPart x := by
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hM_eq : A.diagPart - A.strictLowerNegPart =
      Matrix.of fun i j ↦ if j ≤ i then A i j else 0 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · simp [diagPart_apply_ne _ hij.ne, not_le_of_gt hij, not_lt_of_gt hij]
    · simp
    · simp [diagPart_apply_ne _ hij.ne', hij.le, hij]
  rw [adjointSymmSmoother_gaussSeidel hA_symm, ← transpose_diagPart_sub_strictLowerNegPart hA_symm,
    hM_eq]
  have hsp := card_filter_le_row_sparsity hA_symm hs (fun i j ↦ j ≤ i)
  exact energyQuad_pred_mul_diagPart_inv_mul_le hA _ hsp.1 hsp.2 x

/-- **Contrast-independent symmetric Gauss–Seidel Loewner bound** for `adjointSymmSmoother`:
`adjointSymmSmoother A (A.diagPart - A.strictLowerNegPart) ≤ (s ^ 2 : ℝ) • A.diagPart`. -/
theorem PosDef.adjointSymmSmoother_gaussSeidel_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {s : ℕ} (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s) :
    adjointSymmSmoother A (A.diagPart - A.strictLowerNegPart) ≤ (s : ℝ) ^ 2 • A.diagPart := by
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_iff_isSymm.mpr (hA.posDef_diagPart.isHermitian.isSymm.smul _)).sub
    (isHermitian_iff_isSymm.mpr (isSymm_adjointSymmSmoother hA_symm _)), fun x ↦ ?_⟩
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hq := hA.energyQuad_adjointSymmSmoother_gaussSeidel_le hs x
  simp only [energyQuad_apply] at hq; linarith

/-- **Contrast-independent symmetric Gauss–Seidel energy bound** for `symmSmoother`:
`energyQuad (symmSmoother A (A.diagPart - A.strictLowerNegPart)) x ≤
  s ^ 2 * energyQuad A.diagPart x`. -/
theorem PosDef.energyQuad_symmSmoother_gaussSeidel_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {s : ℕ} (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s) (x : I → ℝ) :
    energyQuad (symmSmoother A (A.diagPart - A.strictLowerNegPart)) x ≤
      (s : ℝ) ^ 2 * energyQuad A.diagPart x := by
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hM_eq : A.diagPart - A.strictUpperNegPart =
      Matrix.of fun i j ↦ if i ≤ j then A i j else 0 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · simp [diagPart_apply_ne _ hij.ne, hij.le, hij]
    · simp
    · simp [diagPart_apply_ne _ hij.ne', not_le_of_gt hij, not_lt_of_gt hij]
  have hL_eq : A.diagPart - A.strictLowerNegPart = (A.diagPart - A.strictUpperNegPart)ᵀ := by
    rw [← transpose_diagPart_sub_strictLowerNegPart hA_symm, transpose_transpose]
  rw [symmSmoother_gaussSeidel hA_symm, hL_eq, hM_eq]
  have hsp := card_filter_le_row_sparsity hA_symm hs (fun i j ↦ i ≤ j)
  exact energyQuad_pred_mul_diagPart_inv_mul_le hA _ hsp.1 hsp.2 x

/-- **Contrast-independent symmetric Gauss–Seidel Loewner bound** for `symmSmoother`:
`symmSmoother A (A.diagPart - A.strictLowerNegPart) ≤ (s ^ 2 : ℝ) • A.diagPart`. -/
theorem PosDef.symmSmoother_gaussSeidel_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {s : ℕ} (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s) :
    symmSmoother A (A.diagPart - A.strictLowerNegPart) ≤ (s : ℝ) ^ 2 • A.diagPart := by
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_iff_isSymm.mpr (hA.posDef_diagPart.isHermitian.isSymm.smul _)).sub
    (isHermitian_iff_isSymm.mpr (isSymm_symmSmoother hA_symm _)), fun x ↦ ?_⟩
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hq := hA.energyQuad_symmSmoother_gaussSeidel_le hs x
  simp only [energyQuad_apply] at hq; linarith

end RealGS

end GaussSeidelEquivalence

/-! ### 3. Generalized Eigenbasis Local Spectral Projection Error Estimate -/

section LocalSpectralProj

section Defs

variable {m R : Type*} [Fintype m] [CommSemiring R]

/-- Local `B`-orthogonal spectral projection `Π_S v = ∑ k ∈ S, ((V.col k) ⬝ᵥ (B *ᵥ v)) • (V.col k)`
onto the generalized eigenmodes indexed by `S : Finset m`. -/
def localSpectralProj (B V : Matrix m m R) (S : Finset m) (v : m → R) : m → R :=
  ∑ k ∈ S, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) • (fun j ↦ V j k)

/-- Definitional expansion of `Matrix.localSpectralProj`. -/
theorem localSpectralProj_def (B V : Matrix m m R) (S : Finset m) (v : m → R) :
    localSpectralProj B V S v =
      ∑ k ∈ S, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) • (fun j ↦ V j k) := rfl

@[simp, grind =] theorem localSpectralProj_empty (B V : Matrix m m R) (v : m → R) :
    localSpectralProj B V ∅ v = 0 := by simp [localSpectralProj_def]

@[simp, grind =] theorem localSpectralProj_zero_vec (B V : Matrix m m R) (S : Finset m) :
    localSpectralProj B V S (0 : m → R) = 0 := by simp [localSpectralProj_def]

@[simp, grind =] theorem localSpectralProj_zero_left (V : Matrix m m R) (S : Finset m) (v : m → R) :
    localSpectralProj (0 : Matrix m m R) V S v = 0 := by simp [localSpectralProj_def]

@[simp, grind =] theorem localSpectralProj_zero_mid (B : Matrix m m R) (S : Finset m) (v : m → R) :
    localSpectralProj B (0 : Matrix m m R) S v = 0 := by simp [localSpectralProj_def]

end Defs

section EigenbasisTheory

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Matrix form of `localSpectralProj`: `localSpectralProj B V S v = (V * diag(1_S) * Vᵀ * B) *ᵥ v`.
-/
theorem localSpectralProj_eq_mulVec (B V : Matrix m m ℝ) (S : Finset m) (v : m → ℝ) :
    localSpectralProj B V S v =
      (V * diagonal (fun k ↦ if k ∈ S then (1 : ℝ) else 0) * Vᵀ * B) *ᵥ v := by
  ext j; rw [localSpectralProj_def, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.mul_apply,
    diagonal_apply, transpose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  symm; calc ∑ y : m, ∑ i : m, ∑ k : m, (if k ∈ S then V j k * V i k * B i y * v y else 0)
    _ = ∑ y : m, ∑ i : m, ∑ k ∈ S, V j k * V i k * B i y * v y := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ y : m, ∑ k ∈ S, ∑ i : m, V j k * V i k * B i y * v y :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ S, ∑ y : m, ∑ i : m, V j k * V i k * B i y * v y := Finset.sum_comm
    _ = ∑ k ∈ S, ∑ i : m, ∑ y : m, V i k * (B i y * v y) * V j k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Bridge to `PaperLib.Matrix.pencilProjector`: for `S = Finset.univ`,
`localSpectralProj B V Finset.univ v` coincides with `pencilProjector B V *ᵥ v`. -/
theorem IsPencilEigenbasis.localSpectralProj_univ_eq_pencilProjector {A B V : Matrix m m ℝ}
    {d : m → ℝ} (_ : IsPencilEigenbasis A B V d) (v : m → ℝ) :
    localSpectralProj B V Finset.univ v = pencilProjector B V *ᵥ v := by
  rw [localSpectralProj_eq_mulVec, pencilProjector_def]
  have hdiag : diagonal (fun k : m ↦ if k ∈ (Finset.univ : Finset m) then (1 : ℝ) else 0) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hdiag, Matrix.mul_one]

/-- Complete `B`-orthonormal expansion: for any generalized eigenbasis `(V, d)` of `(A, B)`,
`localSpectralProj B V Finset.univ v = v`. -/
theorem IsPencilEigenbasis.localSpectralProj_univ {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (v : m → ℝ) :
    localSpectralProj B V Finset.univ v = v := by
  rw [IsPencilEigenbasis.localSpectralProj_univ_eq_pencilProjector hEig, pencilProjector_def]
  have hVB : V * Vᵀ * B = 1 := by
    rw [← hEig.inv_right_eq, nonsing_inv_mul B (isUnit_det_of_isUnit hEig.isUnit_right)]
  rw [hVB, one_mulVec]

/-- Residual expansion `v - localSpectralProj B V S v = ∑ k ∈ Sᶜ, c_k • V.col k`. -/
theorem IsPencilEigenbasis.sub_localSpectralProj_eq_sum {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (S : Finset m) (v : m → ℝ) :
    v - localSpectralProj B V S v =
      ∑ k ∈ Sᶜ, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) • (fun j ↦ V j k) := by
  have huniv := IsPencilEigenbasis.localSpectralProj_univ hEig v
  rw [localSpectralProj_def, ← Finset.sum_sdiff (Finset.subset_univ S),
    ← Finset.compl_eq_univ_sdiff] at huniv
  have hsub : v - ∑ k ∈ S, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) • (fun j ↦ V j k) =
      ∑ k ∈ Sᶜ, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) • (fun j ↦ V j k) := by
    nth_rw 1 [← huniv]; abel
  simpa only [localSpectralProj_def] using hsub

private lemma IsPencilEigenbasis.energyQuad_right_sum {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (T : Finset m) (c : m → ℝ) :
    energyQuad B (∑ k ∈ T, c k • (fun j ↦ V j k)) = ∑ k ∈ T, (c k) ^ 2 := by
  simp only [energyQuad_apply, sum_dotProduct, mulVec_sum, dotProduct_sum, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hEig.col_dotProduct_mulVec_col]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hk, ↓reduceIte, sq]

private lemma IsPencilEigenbasis.energyQuad_left_sum {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (T : Finset m) (c : m → ℝ) :
    energyQuad A (∑ k ∈ T, c k • (fun j ↦ V j k)) = ∑ k ∈ T, d k * (c k) ^ 2 := by
  have horth : ∀ k l : m, (fun j ↦ V j k) ⬝ᵥ (A *ᵥ (fun j ↦ V j l)) =
      if k = l then d k else 0 := fun k l ↦ by
    have h := congr_fun₂ (isPencilEigenbasis_iff.mp hEig).2 k l
    rw [Matrix.mul_assoc, diagonal_apply] at h
    simpa only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using h
  simp only [energyQuad_apply, sum_dotProduct, mulVec_sum, dotProduct_sum, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hk, ↓reduceIte]; ring

/-- Exact Parseval `B`-energy formula for the local spectral projection residual:
`energyQuad B (v - localSpectralProj B V S v) = ∑ k ∈ Sᶜ, ((V.col k) ⬝ᵥ (B *ᵥ v)) ^ 2`. -/
theorem IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj {A B V : Matrix m m ℝ}
    {d : m → ℝ} (hEig : IsPencilEigenbasis A B V d) (S : Finset m) (v : m → ℝ) :
    energyQuad B (v - localSpectralProj B V S v) =
      ∑ k ∈ Sᶜ, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) ^ 2 := by
  rw [IsPencilEigenbasis.sub_localSpectralProj_eq_sum hEig S v]
  exact IsPencilEigenbasis.energyQuad_right_sum hEig Sᶜ _

/-- Exact Parseval `A`-energy formula:
`energyQuad A v = ∑ k : m, d k * ((V.col k) ⬝ᵥ (B *ᵥ v)) ^ 2`. -/
theorem IsPencilEigenbasis.energyQuad_left_eq_sum {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (v : m → ℝ) :
    energyQuad A v = ∑ k : m, d k * ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) ^ 2 := by
  nth_rw 1 [← IsPencilEigenbasis.localSpectralProj_univ hEig v, localSpectralProj_def]
  exact IsPencilEigenbasis.energyQuad_left_sum hEig Finset.univ _

/-- Nonnegativity of every generalized eigenvalue `d k` when `A.PosSemidef`. -/
theorem IsPencilEigenbasis.eigenvalues_nonneg {A B V : Matrix m m ℝ} {d : m → ℝ}
    (hEig : IsPencilEigenbasis A B V d) (hA : A.PosSemidef) (k : m) : 0 ≤ d k := by
  have h := congr_fun₂ (isPencilEigenbasis_iff.mp hEig).2 k k
  rw [Matrix.mul_assoc, diagonal_apply_eq] at h
  have hquad : 0 ≤ (fun j ↦ V j k) ⬝ᵥ (A *ᵥ (fun j ↦ V j k)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (fun j ↦ V j k)
  have heq : (fun j ↦ V j k) ⬝ᵥ (A *ᵥ (fun j ↦ V j k)) = d k := by
    simpa only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using h
  linarith

/-- **Local spectral projection error estimate**: if `A.PosSemidef`, `0 < lam`, and every discarded
mode `k ∉ S` satisfies `lam ≤ d k`, then
`energyQuad B (v - localSpectralProj B V S v) ≤ lam⁻¹ * energyQuad A v`. -/
theorem IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le {A B V : Matrix m m ℝ}
    {d : m → ℝ} (hEig : IsPencilEigenbasis A B V d) (hA : A.PosSemidef) (S : Finset m)
    {lam : ℝ} (hlam : 0 < lam) (hcutoff : ∀ k : m, k ∉ S → lam ≤ d k) (v : m → ℝ) :
    energyQuad B (v - localSpectralProj B V S v) ≤ lam⁻¹ * energyQuad A v := by
  rw [IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj hEig S v,
    IsPencilEigenbasis.energyQuad_left_eq_sum hEig v, Finset.mul_sum]
  have hsub : ∑ k ∈ Sᶜ, ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) ^ 2 ≤
      ∑ k ∈ Sᶜ, lam⁻¹ * (d k * ((fun j ↦ V j k) ⬝ᵥ (B *ᵥ v)) ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 : 1 ≤ lam⁻¹ * d k := by
      rw [← mul_inv_cancel₀ hlam.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left (hcutoff k (Finset.mem_compl.mp hk)) (inv_nonneg.mpr hlam.le)
    exact (le_trans (one_mul _).symm.le
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))).trans_eq (by ring)
  exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦
    mul_nonneg (inv_nonneg.mpr hlam.le)
      (mul_nonneg (IsPencilEigenbasis.eigenvalues_nonneg hEig hA k) (sq_nonneg _)))

/-- Adaptive threshold specialization `S = {k | d k < lam}` of the local spectral projection error
estimate. -/
theorem IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_filter_lt {A B V : Matrix m m ℝ}
    {d : m → ℝ} (hEig : IsPencilEigenbasis A B V d) (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (v : m → ℝ) :
    energyQuad B (v - localSpectralProj B V (Finset.univ.filter fun k ↦ d k < lam) v) ≤
      lam⁻¹ * energyQuad A v :=
  IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le hEig hA _ hlam
    (fun _ hk ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hk) v

/-- Monotone prefix specialization `S = Finset.Iio r` on `Fin n` when `d` is monotone. -/
theorem IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_prefix {n : ℕ}
    {A B V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hEig : IsPencilEigenbasis A B V d)
    (hA : A.PosSemidef) (hd : Monotone d) (r : Fin n) (hr : 0 < d r) (v : Fin n → ℝ) :
    energyQuad B (v - localSpectralProj B V (Finset.Iio r) v) ≤ (d r)⁻¹ * energyQuad A v :=
  IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le hEig hA (Finset.Iio r) hr
    (fun _ hk ↦ hd (by simpa only [Finset.mem_Iio, not_lt] using hk)) v

end EigenbasisTheory

end LocalSpectralProj

/-! ### 4. Partition-of-Unity Aggregation, Combined Two-Grid Convergence, and Witnesses -/

section PoUAggregation

/-- Finite-overlap Cauchy–Schwarz aggregation in the diagonal `d_glob`-energy norm:
if each fine DOF `j` lies in at most `C_ov` subdomain supports `supp i` and `χ i j = 0` outside
`supp i`, then
`energyQuad (diagonal d_glob) (∑ i, χ i * e i) ≤
  C_ov * ∑ i, energyQuad (diagonal d_glob) (χ i * e i)`. -/
theorem energyQuad_diagonal_sum_pou_le {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]
    {d_glob : I → ℝ} (hd_nn : ∀ j : I, 0 ≤ d_glob j) (supp : ι → Finset I)
    (χ e : ι → I → ℝ) (hχ_supp : ∀ i : ι, ∀ j : I, j ∉ supp i → χ i j = 0)
    {C_ov : ℕ} (hov : ∀ j : I, ({i : ι | j ∈ supp i}.toFinset).card ≤ C_ov) :
    energyQuad (diagonal d_glob) (∑ i : ι, χ i * e i) ≤
      (C_ov : ℝ) * ∑ i : ι, energyQuad (diagonal d_glob) (χ i * e i) := by
  classical
  have hdiag_eq : ∀ u : I → ℝ, energyQuad (diagonal d_glob) u = ∑ j : I, d_glob j * (u j) ^ 2 :=
    fun u ↦ by
      simp only [energyQuad_apply, dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag_eq]; simp_rw [hdiag_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let T_j : Finset ι := {i : ι | j ∈ supp i}.toFinset
  have hsum_j : (∑ i : ι, χ i j * e i j) = ∑ i ∈ T_j, χ i j * e i j := by
    symm; refine Finset.sum_subset (Finset.subset_univ T_j) fun i _ hi ↦ ?_
    simp [hχ_supp i j (by simpa [T_j] using hi)]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T_j) (f := fun i ↦ χ i j * e i j)
  have hcard : (T_j.card : ℝ) ≤ (C_ov : ℝ) := by exact_mod_cast hov j
  have hsub : ∑ i ∈ T_j, (χ i j * e i j) ^ 2 ≤ ∑ i : ι, (χ i j * e i j) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hsq : ((∑ i : ι, χ i * e i) j) ^ 2 ≤ (C_ov : ℝ) * ∑ i : ι, (χ i j * e i j) ^ 2 := by
    rw [Finset.sum_apply]; simp only [Pi.mul_apply]; rw [hsum_j]
    exact hcs.trans (mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg C_ov))
  calc d_glob j * ((∑ i : ι, χ i * e i) j) ^ 2
    _ ≤ d_glob j * ((C_ov : ℝ) * ∑ i : ι, (χ i j * e i j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hd_nn j)
    _ = ∑ i : ι, (C_ov : ℝ) * (d_glob j * (χ i j * e i j) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Partition-of-unity global `D`-energy approximation bound from local spectral bounds and
subdomain energy stability. -/
theorem energyQuad_diagonal_sub_agg_le_of_local {ι I : Type*} [Fintype ι] [Fintype I]
    [DecidableEq I] {m : ι → Type*} [∀ i, Fintype (m i)]
    {d_glob : I → ℝ} (hd_nn : ∀ j : I, 0 ≤ d_glob j) (supp : ι → Finset I)
    (χ : ι → I → ℝ) (hpou : ∀ j : I, ∑ i : ι, χ i j = 1)
    (hχ_supp : ∀ i : ι, ∀ j : I, j ∉ supp i → χ i j = 0)
    {C_ov : ℕ} (hov : ∀ j : I, ({i : ι | j ∈ supp i}.toFinset).card ≤ C_ov)
    (res : ∀ i, Matrix (m i) I ℝ) (extM : ∀ i, Matrix I (m i) ℝ)
    (hext_res : ∀ i : ι, ∀ v : I → ℝ, ∀ j ∈ supp i, (extM i *ᵥ (res i *ᵥ v)) j = v j)
    (p_i : ∀ i, (m i → ℝ) → (m i → ℝ)) (A_i B_i : ∀ i, Matrix (m i) (m i) ℝ)
    (hdiag_loc : ∀ i : ι, ∀ u : m i → ℝ,
      energyQuad (diagonal d_glob) (χ i * (extM i *ᵥ u)) ≤ energyQuad (B_i i) u)
    {lam : ℝ} (hlam : 0 < lam)
    (hloc_bound : ∀ i : ι, ∀ u : m i → ℝ,
      energyQuad (B_i i) (u - p_i i u) ≤ lam⁻¹ * energyQuad (A_i i) u)
    {A : Matrix I I ℝ} {C_A : ℝ}
    (hstab_A : ∀ v : I → ℝ, ∑ i : ι, energyQuad (A_i i) (res i *ᵥ v) ≤ C_A * energyQuad A v)
    (v : I → ℝ) :
    energyQuad (diagonal d_glob) (v - ∑ i : ι, χ i * (extM i *ᵥ p_i i (res i *ᵥ v))) ≤
      (C_ov : ℝ) * C_A * lam⁻¹ * energyQuad A v := by
  have hv_eq : v - ∑ i : ι, χ i * (extM i *ᵥ p_i i (res i *ᵥ v)) =
      ∑ i : ι, χ i * (v - extM i *ᵥ p_i i (res i *ᵥ v)) := by
    ext j; simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hpou j, one_mul]
  rw [hv_eq]
  have hpou_agg := energyQuad_diagonal_sum_pou_le hd_nn supp χ
    (fun i ↦ v - extM i *ᵥ p_i i (res i *ᵥ v)) hχ_supp hov
  have hterm : ∀ i : ι,
      energyQuad (diagonal d_glob) (χ i * (v - extM i *ᵥ p_i i (res i *ᵥ v))) ≤
        lam⁻¹ * energyQuad (A_i i) (res i *ᵥ v) := fun i ↦ by
    have hmatch : χ i * (v - extM i *ᵥ p_i i (res i *ᵥ v)) =
        χ i * (extM i *ᵥ (res i *ᵥ v - p_i i (res i *ᵥ v))) := by
      ext j; by_cases hj : j ∈ supp i
      · simp only [Pi.mul_apply, Pi.sub_apply, mulVec_sub, hext_res i v j hj]
      · simp [hχ_supp i j hj]
    rw [hmatch]; exact (hdiag_loc i _).trans (hloc_bound i _)
  calc energyQuad (diagonal d_glob) (∑ i : ι, χ i * (v - extM i *ᵥ p_i i (res i *ᵥ v)))
    _ ≤ (C_ov : ℝ) * ∑ i : ι,
          energyQuad (diagonal d_glob) (χ i * (v - extM i *ᵥ p_i i (res i *ᵥ v))) := hpou_agg
    _ ≤ (C_ov : ℝ) * ∑ i : ι, lam⁻¹ * energyQuad (A_i i) (res i *ᵥ v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg C_ov)
    _ ≤ (C_ov : ℝ) * (lam⁻¹ * (C_A * energyQuad A v)) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hstab_A v) (inv_nonneg.mpr hlam.le))
            (Nat.cast_nonneg C_ov)
    _ = (C_ov : ℝ) * C_A * lam⁻¹ * energyQuad A v := by ring

/-- Partition-of-unity aggregated spectral prolongation matrix `P : Matrix I (Σ i, S_i) ℝ`
whose `(i, k)` column is `χ i * (extM i *ᵥ V_i i.col k)`. -/
def spectralAggProlongation {ι I : Type*} {m : ι → Type*} [∀ i, Fintype (m i)] (χ : ι → I → ℝ)
    (extM : ∀ i, Matrix I (m i) ℝ) (V_i : ∀ i, Matrix (m i) (m i) ℝ)
    (S_i : ∀ i, Finset (m i)) : Matrix I (Σ i : ι, {k : m i // k ∈ S_i i}) ℝ :=
  Matrix.of fun j p ↦ χ p.1 j * (extM p.1 *ᵥ fun r ↦ V_i p.1 r p.2.1) j

/-- Definitional expansion of `Matrix.spectralAggProlongation`. -/
theorem spectralAggProlongation_def {ι I : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]
    (χ : ι → I → ℝ) (extM : ∀ i, Matrix I (m i) ℝ) (V_i : ∀ i, Matrix (m i) (m i) ℝ)
    (S_i : ∀ i, Finset (m i)) :
    spectralAggProlongation χ extM V_i S_i =
      Matrix.of fun j p ↦ χ p.1 j * (extM p.1 *ᵥ fun r ↦ V_i p.1 r p.2.1) j := rfl

@[simp, grind =]
theorem spectralAggProlongation_apply {ι I : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]
    (χ : ι → I → ℝ) (extM : ∀ i, Matrix I (m i) ℝ) (V_i : ∀ i, Matrix (m i) (m i) ℝ)
    (S_i : ∀ i, Finset (m i)) (j : I) (p : Σ i : ι, {k : m i // k ∈ S_i i}) :
    spectralAggProlongation χ extM V_i S_i j p =
      χ p.1 j * (extM p.1 *ᵥ fun r ↦ V_i p.1 r p.2.1) j := rfl

/-- Exact action of `spectralAggProlongation`: applying `spectralAggProlongation` to the local
spectral coefficients `c ⟨i, k⟩ = (V_i i.col k) ⬝ᵥ (B_i i *ᵥ (res i *ᵥ v))` reproduces the
partition-of-unity sum
`∑ i, χ i * (extM i *ᵥ localSpectralProj (B_i i) (V_i i) (S_i i) (res i *ᵥ v))`. -/
theorem spectralAggProlongation_mulVec_localCoeffs {ι I : Type*} [Fintype ι] [Fintype I]
    {m : ι → Type*} [∀ i, Fintype (m i)]
    (χ : ι → I → ℝ) (extM : ∀ i, Matrix I (m i) ℝ) (res : ∀ i, Matrix (m i) I ℝ)
    (B_i V_i : ∀ i, Matrix (m i) (m i) ℝ) (S_i : ∀ i, Finset (m i)) (v : I → ℝ) :
    spectralAggProlongation χ extM V_i S_i *ᵥ
        (fun p : Σ i : ι, {k : m i // k ∈ S_i i} ↦
          (fun r ↦ V_i p.1 r p.2.1) ⬝ᵥ (B_i p.1 *ᵥ (res p.1 *ᵥ v))) =
      ∑ i : ι, χ i * (extM i *ᵥ localSpectralProj (B_i i) (V_i i) (S_i i) (res i *ᵥ v)) := by
  ext j; rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [spectralAggProlongation_apply, Pi.mul_apply, localSpectralProj_def, mulVec_sum,
    mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_coe_sort (S_i i) (fun k ↦
    χ i j * (extM i *ᵥ fun r ↦ V_i i r k) j * ((fun r ↦ V_i i r k) ⬝ᵥ (B_i i *ᵥ (res i *ᵥ v))))]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Combined spectral two-grid AMG convergence with forward Gauss–Seidel smoothing**:
combining row-sparsity (`s`), finite subdomain overlap (`C_ov`), local `D`-norm dominance
(`energyQuad A.diagPart (χ i * extM i u) ≤ energyQuad (B_i i) u`), local generalized-eigenbasis
spectral cutoffs (`lam`), and subdomain `A`-stability (`C_A`), the `ν`-step (`ν ≥ 1`) Gauss–Seidel
two-grid propagator with `P = spectralAggProlongation χ extM V_i S_i` contracts in the
`A`-energy norm with factor `1 - 1 / (s ^ 2 * C_ov * C_A * lam⁻¹)`. -/
theorem energyQuad_twoGridErrorMatrix_gaussSeidel_spectral_le {ι I : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype I] [DecidableEq I] [LinearOrder I] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {A : Matrix I I ℝ} (hA : A.PosDef) {s : ℕ}
    (hs : ∀ i : I, ({j : I | A i j ≠ 0}.toFinset).card ≤ s)
    (supp : ι → Finset I) (χ : ι → I → ℝ) (hpou : ∀ j : I, ∑ i : ι, χ i j = 1)
    (hχ_supp : ∀ i : ι, ∀ j : I, j ∉ supp i → χ i j = 0)
    {C_ov : ℕ} (hov : ∀ j : I, ({i : ι | j ∈ supp i}.toFinset).card ≤ C_ov)
    (res : ∀ i, Matrix (m i) I ℝ) (extM : ∀ i, Matrix I (m i) ℝ)
    (hext_res : ∀ i : ι, ∀ v : I → ℝ, ∀ j ∈ supp i, (extM i *ᵥ (res i *ᵥ v)) j = v j)
    (A_i B_i V_i : ∀ i, Matrix (m i) (m i) ℝ) (d_i : ∀ i, m i → ℝ)
    (hA_i : ∀ i, (A_i i).PosSemidef)
    (hEig : ∀ i, IsPencilEigenbasis (A_i i) (B_i i) (V_i i) (d_i i))
    (S_i : ∀ i, Finset (m i))
    (hdiag_loc : ∀ i : ι, ∀ u : m i → ℝ,
      energyQuad A.diagPart (χ i * (extM i *ᵥ u)) ≤ energyQuad (B_i i) u)
    {lam : ℝ} (hlam : 0 < lam) (hcutoff : ∀ i : ι, ∀ k : m i, k ∉ S_i i → lam ≤ d_i i k)
    {C_A : ℝ}
    (hstab_A : ∀ v : I → ℝ, ∑ i : ι, energyQuad (A_i i) (res i *ᵥ v) ≤ C_A * energyQuad A v)
    (hP_inj : Function.Injective (spectralAggProlongation χ extM V_i S_i).mulVec)
    (hK1 : 1 ≤ (s : ℝ) ^ 2 * (C_ov : ℝ) * C_A * lam⁻¹) {ν : ℕ} (hν : 1 ≤ ν) (v : I → ℝ) :
    let M := A.diagPart - A.strictLowerNegPart
    let P := spectralAggProlongation χ extM V_i S_i
    energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) ν *ᵥ v) ≤
      (1 - 1 / ((s : ℝ) ^ 2 * (C_ov : ℝ) * C_A * lam⁻¹)) * energyQuad A v := by
  intro M P
  have hS : (M + Mᵀ - A).PosDef := by
    dsimp only [M]; convert hA.posDef_diagPart using 1
    convert add_transpose_sub_gaussSeidel hA.isHermitian.isSymm
  refine energyQuad_twoGridErrorMatrix_le_of_weakApprox hA
    (by convert hA.isUnit_diagPart_sub_strictLowerNegPart) hS hP_inj hK1 (fun u ↦ ?_) hν v
  refine ⟨fun p ↦ (fun r ↦ V_i p.1 r p.2.1) ⬝ᵥ (B_i p.1 *ᵥ (res p.1 *ᵥ u)), ?_⟩
  rw [spectralAggProlongation_mulVec_localCoeffs]
  have hgs : energyQuad (adjointSymmSmoother A M) (u - ∑ i : ι,
      χ i * (extM i *ᵥ localSpectralProj (B_i i) (V_i i) (S_i i) (res i *ᵥ u))) ≤
      (s : ℝ) ^ 2 * energyQuad A.diagPart (u - ∑ i : ι,
        χ i * (extM i *ᵥ localSpectralProj (B_i i) (V_i i) (S_i i) (res i *ᵥ u))) := by
    dsimp only [M]; convert hA.energyQuad_adjointSymmSmoother_gaussSeidel_le hs _
  have hagg := energyQuad_diagonal_sub_agg_le_of_local (d_glob := A.diag)
    (fun j ↦ hA.diag_pos.le) supp χ hpou hχ_supp hov res extM hext_res
    (fun i ↦ localSpectralProj (B_i i) (V_i i) (S_i i)) A_i B_i
    (fun i z ↦ by simpa only [diagPart_def] using hdiag_loc i z) hlam (fun i z ↦
      IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le
        (hEig i) (hA_i i) (S_i i) hlam (hcutoff i) z)
    hstab_A u
  rw [← diagPart_def] at hagg
  exact hgs.trans ((mul_le_mul_of_nonneg_left hagg (sq_nonneg _)).trans_eq (by ring))

end PoUAggregation

section Witnesses

/-- **Nontrivial witness 1**: a high-contrast `3 × 3` symmetric positive-definite tridiagonal
matrix (`A = !![1001, -1000, 0; -1000, 2000, -1000; 0, -1000, 1001]`) with forward Gauss–Seidel
smoother `M = A.diagPart - A.strictLowerNegPart` and coarse constant vector `P = !![1; 1; 1]`
satisfies `adjointSymmSmoother A M ≤ 9 • A.diagPart` and Falgout–Vassilevski two-grid
contraction `17 / 18` (`< 1`), independent of the `1000` jump contrast. -/
theorem exists_symmGaussSeidel_twoGrid_highContrast_fin_three :
    ∃ (A M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 1) ℝ),
      A.PosDef ∧ IsUnit M ∧ (M + Mᵀ - A).PosDef ∧ Function.Injective P.mulVec ∧
      adjointSymmSmoother A M ≤ (9 : ℝ) • A.diagPart ∧
      ∀ v : Fin 3 → ℝ,
        energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
          ((17 : ℝ) / 18) * energyQuad A v := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1001, -1000, 0; -1000, 2000, -1000; 0, -1000, 1001]
  let M : Matrix (Fin 3) (Fin 3) ℝ := A.diagPart - A.strictLowerNegPart
  let P : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 1]
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_quad : ∀ x : Fin 3 → ℝ, energyQuad A x =
      1000 * (x 0 - x 1) ^ 2 + 1000 * (x 2 - x 1) ^ 2 + (x 0) ^ 2 + (x 2) ^ 2 := fun x ↦ by
    simp [energyQuad_apply, dotProduct, mulVec, Fin.sum_univ_three, A]; ring
  have hA : A.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hA_symm, fun x hx ↦ ?_⟩
    rw [star_trivial]; have hq := hA_quad x; rw [energyQuad_apply] at hq; rw [hq]
    by_contra hle; push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 1), sq_nonneg (x 0)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 1)]
    apply hx; ext i; fin_cases i <;> assumption
  have hS : (M + Mᵀ - A).PosDef := by
    simpa only [M, add_transpose_sub_gaussSeidel hA_symm] using hA.posDef_diagPart
  have hs : ∀ i : Fin 3, ({j : Fin 3 | A i j ≠ 0}.toFinset).card ≤ 3 := fun _ ↦
    (Finset.card_le_univ _).trans_eq (by simp)
  have hloew := hA.adjointSymmSmoother_gaussSeidel_le hs
  have hP : Function.Injective P.mulVec := fun u v huv ↦ by
    have h0 : u 0 = v 0 := by simpa [mulVec, dotProduct, P] using congr_fun huv 0
    ext i; fin_cases i; exact h0
  refine ⟨A, M, P, hA, hA.isUnit_diagPart_sub_strictLowerNegPart, hS, hP,
    by simpa only [show ((3 : ℕ) : ℝ) ^ 2 = (9 : ℝ) by norm_num] using hloew, fun v ↦ ?_⟩
  have hweak : ∀ u : Fin 3 → ℝ, ∃ w : Fin 1 → ℝ,
      energyQuad (adjointSymmSmoother A M) (u - P *ᵥ w) ≤ 18 * energyQuad A u := fun u ↦ by
    refine ⟨![u 1], ?_⟩
    have hD_quad : energyQuad A.diagPart (u - P *ᵥ ![u 1]) =
        1001 * (u 0 - u 1) ^ 2 + 1001 * (u 2 - u 1) ^ 2 := by
      simp [energyQuad_apply, diagPart_def, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
        mulVec, P, A]; ring
    have hgs := hA.energyQuad_adjointSymmSmoother_gaussSeidel_le hs (u - P *ᵥ ![u 1])
    have hD_le : energyQuad A.diagPart (u - P *ᵥ ![u 1]) ≤ 2 * energyQuad A u := by
      rw [hD_quad, hA_quad u]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 0 - u 1), sq_nonneg (u 2 - u 1)]
    calc energyQuad (adjointSymmSmoother A M) (u - P *ᵥ ![u 1])
      _ ≤ ((3 : ℕ) : ℝ) ^ 2 * energyQuad A.diagPart (u - P *ᵥ ![u 1]) := hgs
      _ ≤ 9 * (2 * energyQuad A u) := by norm_num at *; linarith
      _ = 18 * energyQuad A u := by ring
  simpa only [show (1 : ℝ) - 1 / 18 = 17 / 18 by norm_num] using
    energyQuad_twoGridErrorMatrix_one_le_of_weakApprox hA hA.isUnit_diagPart_sub_strictLowerNegPart
      hS hP (by norm_num : (1 : ℝ) ≤ 18) hweak v

/-- **Nontrivial witness 2**: a non-diagonal `2 × 2` SPD matrix with orthogonal generalized
eigenbasis `(V, ![1, 10])` relative to `B = 1` gives an explicit rank-1 local spectral projection
`localSpectralProj 1 V {0}` satisfying `energyQuad 1 (v - Π v) ≤ (1 / 10) * energyQuad A_loc v`. -/
theorem exists_localSpectralProj_eigenbasis_fin_two :
    ∃ (A_loc B_loc V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A_loc.PosDef ∧ B_loc.PosDef ∧ IsPencilEigenbasis A_loc B_loc V d ∧
      localSpectralProj B_loc V ({0} : Finset (Fin 2)) ![3 / 5, 4 / 5] ≠ 0 ∧
      ∀ v : Fin 2 → ℝ,
        energyQuad B_loc (v - localSpectralProj B_loc V ({0} : Finset (Fin 2)) v) ≤
          (1 / 10 : ℝ) * energyQuad A_loc v := by
  let A_loc : Matrix (Fin 2) (Fin 2) ℝ := !![169 / 25, -108 / 25; -108 / 25, 106 / 25]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  let d : Fin 2 → ℝ := ![1, 10]
  have hEig : IsPencilEigenbasis A_loc 1 V d := by
    rw [isPencilEigenbasis_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A_loc, V, d, Matrix.mul_apply] <;> norm_num
  have hA_pd : A_loc.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hEig.isSymm_left, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hq : x ⬝ᵥ (A_loc *ᵥ x) =
        ((3 / 5 * x 0 + 4 / 5 * x 1) ^ 2 + 10 * (-4 / 5 * x 0 + 3 / 5 * x 1) ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, A_loc]; ring
    rw [hq]; by_contra hle; push Not at hle
    have h1 : 3 / 5 * x 0 + 4 / 5 * x 1 = 0 := by nlinarith [sq_nonneg (-4 / 5 * x 0 + 3 / 5 * x 1)]
    have h2 : -4 / 5 * x 0 + 3 / 5 * x 1 = 0 := by nlinarith [sq_nonneg (3 / 5 * x 0 + 4 / 5 * x 1)]
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    apply hx; ext i; fin_cases i <;> [exact hx0; exact hx1]
  have hne : localSpectralProj (1 : Matrix (Fin 2) (Fin 2) ℝ) V ({0} : Finset (Fin 2))
      ![3 / 5, 4 / 5] ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [localSpectralProj_def, V, dotProduct, mulVec, Fin.sum_univ_two] at h; norm_num at h
  refine ⟨A_loc, 1, V, d, hA_pd, PosDef.one, hEig, hne, fun v ↦ ?_⟩
  have hcut : ∀ k : Fin 2, k ∉ ({0} : Finset (Fin 2)) → 10 ≤ d k := fun k hk ↦
    Fin.cases (fun hk0 ↦ absurd (by simp) hk0) (fun _ _ ↦ by simp [d]) k hk
  simpa only [one_div] using
    IsPencilEigenbasis.energyQuad_right_sub_localSpectralProj_le hEig hA_pd.posSemidef
      ({0} : Finset (Fin 2)) (by norm_num : (0 : ℝ) < 10) hcut v

private def w3A : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

private def w3Supp : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}

private noncomputable def w3Chi : Fin 2 → Fin 3 → ℝ :=
  fun i ↦ if i = 0 then ![1, 1 / 2, 0] else ![0, 1 / 2, 1]

private def w3Res : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ :=
  fun i ↦ if i = 0 then !![1, 0, 0; 0, 1, 0] else !![0, 1, 0; 0, 0, 1]

private def w3Ext (i : Fin 2) : Matrix (Fin 3) (Fin 2) ℝ := (w3Res i)ᵀ

private def w3ALoc : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

private def w3BLoc : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]

private noncomputable def w3VLoc : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]

private noncomputable def w3DLoc : Fin 2 → ℝ := ![1 / 2, 3 / 2]

private def w3S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}

/-- **Nontrivial witness 3**: an overlapping `2`-subdomain partition-of-unity spectral two-grid
system on `Fin 3` (`supp 0 = {0, 1}`, `supp 1 = {1, 2}`, overlap `C_ov = 2`) with forward
Gauss–Seidel smoothing and coarse dimension `2 < 3`, satisfying the combined spectral two-grid
contraction theorem. -/
theorem exists_overlapping_pou_spectralTwoGrid_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (χ : Fin 2 → Fin 3 → ℝ)
      (res : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (extM : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (A_i B_i V_i : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (d_i : Fin 2 → Fin 2 → ℝ)
      (S_i : Fin 2 → Finset (Fin 2)),
      A.PosDef ∧ (∀ j : Fin 3, ∑ i : Fin 2, χ i j = 1) ∧
      (∀ i : Fin 2, (A_i i).PosSemidef ∧ IsPencilEigenbasis (A_i i) (B_i i) (V_i i) (d_i i)) ∧
      (∀ v : Fin 3 → ℝ, ∑ i : Fin 2, energyQuad (A_i i) (res i *ᵥ v) ≤ 3 * energyQuad A v) ∧
      Function.Injective (spectralAggProlongation χ extM V_i S_i).mulVec ∧
      (∀ v : Fin 3 → ℝ,
        let M := A.diagPart - A.strictLowerNegPart
        let P := spectralAggProlongation χ extM V_i S_i
        energyQuad A (twoGridErrorMatrix A P (1 - M⁻¹ * A) (1 - (Mᵀ)⁻¹ * A) 1 *ᵥ v) ≤
          (1 - 1 / ((3 : ℝ) ^ 2 * 2 * 3 * (1 : ℝ)⁻¹)) * energyQuad A v) := by
  have hA_symm : w3A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [w3A]
  have hA : w3A.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hA_symm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hq : x ⬝ᵥ (w3A *ᵥ x) = x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + x 2 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, w3A]; ring
    rw [hq]; by_contra hle; push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1 - x 2)]
    apply hx; ext i; fin_cases i <;> assumption
  have hpou : ∀ j : Fin 3, ∑ i : Fin 2, w3Chi i j = 1 := fun j ↦ by
    fin_cases j <;> simp [w3Chi, Fin.sum_univ_two]; norm_num
  have hχ_supp : ∀ i : Fin 2, ∀ j : Fin 3, j ∉ w3Supp i → w3Chi i j = 0 := fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp [w3Supp, w3Chi] at hj ⊢
  have hov : ∀ j : Fin 3, ({i : Fin 2 | j ∈ w3Supp i}.toFinset).card ≤ 2 := fun _ ↦
    (Finset.card_le_univ _).trans_eq (by simp)
  have hext_res : ∀ i : Fin 2, ∀ v : Fin 3 → ℝ, ∀ j ∈ w3Supp i,
      (w3Ext i *ᵥ (w3Res i *ᵥ v)) j = v j := fun i v j hj ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [w3Supp, w3Ext, w3Res, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] at hj ⊢
  have hEig : IsPencilEigenbasis w3ALoc w3BLoc w3VLoc w3DLoc := by
    rw [isPencilEigenbasis_iff]; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [w3ALoc, w3BLoc, w3VLoc, w3DLoc, Matrix.mul_apply] <;> norm_num
  have hA_loc_psd : w3ALoc.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hEig.isSymm_left, fun u ↦ ?_⟩
    rw [star_trivial]
    have hq : u ⬝ᵥ (w3ALoc *ᵥ u) = u 0 ^ 2 + (u 0 - u 1) ^ 2 + u 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, w3ALoc]; ring
    rw [hq]; positivity
  have hdiag_loc : ∀ i : Fin 2, ∀ u : Fin 2 → ℝ,
      energyQuad w3A.diagPart (w3Chi i * (w3Ext i *ᵥ u)) ≤ energyQuad w3BLoc u := fun i u ↦ by
    have hAd : ∀ j : Fin 3, w3A j j = 2 := fun j ↦ by fin_cases j <;> simp [w3A]
    have hB : energyQuad w3BLoc u = 2 * u 0 ^ 2 + 2 * u 1 ^ 2 := by
      simp [energyQuad_apply, w3BLoc, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have h0v : w3Chi 0 * (w3Ext 0 *ᵥ u) = ![u 0, u 1 / 2, 0] := by
      ext j; fin_cases j <;> simp [w3Chi, w3Ext, w3Res, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h1v : w3Chi 1 * (w3Ext 1 *ᵥ u) = ![0, u 0 / 2, u 1] := by
      ext j; fin_cases j <;> simp [w3Chi, w3Ext, w3Res, mulVec, dotProduct, Fin.sum_univ_two]; ring
    fin_cases i
    · change energyQuad w3A.diagPart (w3Chi 0 * (w3Ext 0 *ᵥ u)) ≤ energyQuad w3BLoc u; rw [h0v]
      have h1 : energyQuad w3A.diagPart ![u 0, u 1 / 2, 0] = 2 * u 0 ^ 2 + (1 / 2) * u 1 ^ 2 := by
        simp [energyQuad_apply, diagPart_def, dotProduct, mulVec_diagonal, diag_apply,
          Fin.sum_univ_three, hAd]; ring
      rw [h1, hB]; nlinarith [sq_nonneg (u 1)]
    · change energyQuad w3A.diagPart (w3Chi 1 * (w3Ext 1 *ᵥ u)) ≤ energyQuad w3BLoc u; rw [h1v]
      have h1 : energyQuad w3A.diagPart ![0, u 0 / 2, u 1] = (1 / 2) * u 0 ^ 2 + 2 * u 1 ^ 2 := by
        simp [energyQuad_apply, diagPart_def, dotProduct, mulVec_diagonal, diag_apply,
          Fin.sum_univ_three, hAd]; ring
      rw [h1, hB]; nlinarith [sq_nonneg (u 0)]
  have hstab_A : ∀ v : Fin 3 → ℝ,
      ∑ i : Fin 2, energyQuad w3ALoc (w3Res i *ᵥ v) ≤ 3 * energyQuad w3A v := fun v ↦ by
    have hlhs : ∑ i : Fin 2, energyQuad w3ALoc (w3Res i *ᵥ v) =
        2 * v 0 ^ 2 - 2 * v 0 * v 1 + 4 * v 1 ^ 2 - 2 * v 1 * v 2 + 2 * v 2 ^ 2 := by
      simp [Fin.sum_univ_two, energyQuad_apply, w3ALoc, w3Res, dotProduct, mulVec,
        Fin.sum_univ_three]; ring
    have hrhs : energyQuad w3A v =
        2 * v 0 ^ 2 - 2 * v 0 * v 1 + 2 * v 1 ^ 2 - 2 * v 1 * v 2 + 2 * v 2 ^ 2 := by
      simp [energyQuad_apply, w3A, dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [hlhs, hrhs]; nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 2 - v 1 / 2),
      sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 1)]
  have hP_inj :
      Function.Injective (spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S).mulVec := by
    intro u w huw
    have hsig : ∀ g : (Σ i : Fin 2, {k : Fin 2 // k ∈ w3S i}) → ℝ,
        (∑ p, g p) = g ⟨0, ⟨0, by simp [w3S]⟩⟩ + g ⟨1, ⟨0, by simp [w3S]⟩⟩ := fun g ↦ by
      rw [Fintype.sum_sigma, Fin.sum_univ_two]
      have hs0 : ∀ i : Fin 2, (∑ k : {k : Fin 2 // k ∈ w3S i}, g ⟨i, k⟩) =
          g ⟨i, ⟨0, by simp [w3S]⟩⟩ := fun i ↦ by
        refine Fintype.sum_eq_single (⟨0, by simp [w3S]⟩ : {k : Fin 2 // k ∈ w3S i}) ?_
        rintro ⟨b, hb⟩ hne; exfalso; apply hne; ext; simpa [w3S] using hb
      rw [hs0 0, hs0 1]
    have hsum : ∀ (f : (Σ i : Fin 2, {k : Fin 2 // k ∈ w3S i}) → ℝ) (j : Fin 3),
        (spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S *ᵥ f) j =
          spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S j ⟨0, ⟨0, by simp [w3S]⟩⟩ *
              f ⟨0, ⟨0, by simp [w3S]⟩⟩ +
            spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S j ⟨1, ⟨0, by simp [w3S]⟩⟩ *
              f ⟨1, ⟨0, by simp [w3S]⟩⟩ := fun f j ↦ by rw [mulVec, dotProduct, hsig]
    have ha00 :
        spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S 0 ⟨0, ⟨0, by simp [w3S]⟩⟩ =
          1 / 2 := by
      simp [spectralAggProlongation_apply, w3Chi, w3Ext, w3Res, w3VLoc, mulVec, dotProduct]
    have ha01 :
        spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S 0 ⟨1, ⟨0, by simp [w3S]⟩⟩ = 0 := by
      simp [spectralAggProlongation_apply, w3Chi, w3Ext, w3Res, w3VLoc, mulVec, dotProduct]
    have ha20 :
        spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S 2 ⟨0, ⟨0, by simp [w3S]⟩⟩ = 0 := by
      simp [spectralAggProlongation_apply, w3Chi, w3Ext, w3Res, w3VLoc, mulVec, dotProduct]
    have ha21 :
        spectralAggProlongation w3Chi w3Ext (fun _ ↦ w3VLoc) w3S 2 ⟨1, ⟨0, by simp [w3S]⟩⟩ =
          1 / 2 := by
      simp [spectralAggProlongation_apply, w3Chi, w3Ext, w3Res, w3VLoc, mulVec, dotProduct]
    have h0 := congr_fun huw 0; rw [hsum u 0, hsum w 0, ha00, ha01] at h0
    have h2 := congr_fun huw 2; rw [hsum u 2, hsum w 2, ha20, ha21] at h2
    have h0' : u ⟨0, ⟨0, by simp [w3S]⟩⟩ = w ⟨0, ⟨0, by simp [w3S]⟩⟩ := by linarith
    have h2' : u ⟨1, ⟨0, by simp [w3S]⟩⟩ = w ⟨1, ⟨0, by simp [w3S]⟩⟩ := by linarith
    ext ⟨i, k, hk⟩; have hk0 : k = 0 := by simpa [w3S] using hk
    fin_cases i <;> subst hk0 <;> assumption
  refine ⟨w3A, w3Chi, w3Res, w3Ext, fun _ ↦ w3ALoc, fun _ ↦ w3BLoc, fun _ ↦ w3VLoc,
    fun _ ↦ w3DLoc, w3S, hA, hpou, fun _ ↦ ⟨hA_loc_psd, hEig⟩, hstab_A, hP_inj, fun v ↦ ?_⟩
  exact energyQuad_twoGridErrorMatrix_gaussSeidel_spectral_le hA (s := 3)
    (fun _ ↦ (Finset.card_le_univ _).trans_eq (by simp)) w3Supp w3Chi hpou hχ_supp hov w3Res w3Ext
    hext_res (fun _ ↦ w3ALoc) (fun _ ↦ w3BLoc) (fun _ ↦ w3VLoc) (fun _ ↦ w3DLoc)
    (fun _ ↦ hA_loc_psd) (fun _ ↦ hEig) w3S hdiag_loc (lam := 1) (by norm_num)
    (fun _ k hk ↦ Fin.cases (fun h0 ↦ absurd (by simp [w3S]) h0)
      (fun _ _ ↦ by simp [w3DLoc]; norm_num) k hk) (C_A := 3) hstab_A hP_inj (by norm_num)
    (by norm_num) v

end Witnesses
end Matrix
