/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Bifurcation.Basic
public import PaperLib.Analysis.Calculus.AdjointSensitivity.MatrixVec
public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import PaperLib.Analysis.PDE.ShallowWater

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Branches, Row-Vector Kronecker Adjoints, and Shallow-Water Jacobians

This module unifies row-vector Kronecker product algebra (`Matrix.rowVecKronecker`),
parameterized matrix-valued solution branches (`Bifurcation.solutionSet`,
`Bifurcation.IsSolutionBranchOn`, `Bifurcation.IsSolutionBranch`, and
`Bifurcation.IsBifurcationPointAlong`), first-order and block lower-bidiagonal adjoint
sensitivity (`AdjointSensitivity`), and $\gamma = 2$ shallow-water sonic flux-Jacobian
identities (`PDE.ShallowWater.swFluxJacobian`, `CompressibleEuler.isenPressure`,
`ConservationLaw.soundSpeed`, `ConservationLaw.charSpeedOne`, `ConservationLaw.charSpeedThree`),
proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.AdjointSensitivity.IsRowKroneckerAdjoint`: adjoint equation for a row-Kronecker
  spatial linearization paired with a matrix-valued objective gradient.
* `PaperLib.AdjointSensitivity.prevStage`: previous-stage accessor for coupled multi-stage
  branches indexed by `Fin N`.
* `PaperLib.AdjointSensitivity.shallowWaterSonicBranch`: $\gamma = 2$ sonic shallow-water
  flux-Jacobian branch.
* `PaperLib.AdjointSensitivity.shallowWaterSonicResidual`: matrix-vector residual vanishing along
  the $\gamma = 2$ sonic shallow-water branch.

## Main results

1. **Row-vector Kronecker transpose, trace, and adjoint pairing algebra (`PaperLib.Matrix`)**:
   `PaperLib.Matrix.rowVecKronecker_transpose_mulVec`,
   `PaperLib.Matrix.dotProduct_rowVecKronecker_mulVec_vec`,
   `PaperLib.Matrix.dotProduct_transpose_rowVecKronecker_mulVec_vec`,
   `PaperLib.Matrix.dotProduct_rowVecKronecker_eq_trace`,
   `PaperLib.Matrix.dotProduct_vecMulVec_mul_eq_trace`,
   `PaperLib.Matrix.rowVecKronecker_adjointTranspose_pairing`, and bilinearity/factorization
   identities (`PaperLib.Matrix.rowVecKronecker_add_left`,
   `PaperLib.Matrix.rowVecKronecker_add_right`, `PaperLib.Matrix.rowVecKronecker_smul_left`,
   `PaperLib.Matrix.rowVecKronecker_smul_right`, `PaperLib.Matrix.rowVecKronecker_mulVec_right`,
   `PaperLib.Matrix.rowVecKronecker_mul_left`, `PaperLib.Matrix.rowVecKronecker_mul_right`,
   `PaperLib.Matrix.rowVecKronecker_mulVec_vec_mul_right`).
2. **Matrix-valued bifurcation branches and implicit tangents (`PaperLib.AdjointSensitivity`)**:
   `PaperLib.AdjointSensitivity.rowVecKronecker_branchTangent_implicit_eq`,
   `PaperLib.AdjointSensitivity.rowVecKronecker_branchTangent_implicit_eq_of_solutionSet`,
   `PaperLib.AdjointSensitivity.rowVecKronecker_branchTangent_implicit_eq_left`,
   `PaperLib.AdjointSensitivity.rowVecKronecker_isSolutionBranch_tangent_eq`,
   `PaperLib.AdjointSensitivity.matrixVecActionJac_slice_eq_rowVecKronecker`,
   `PaperLib.AdjointSensitivity.rowVecKronecker_multiParam_branchTangent_eq`,
   `PaperLib.AdjointSensitivity.rowVecKronecker_mul_coordJacobian_branch`,
   `PaperLib.AdjointSensitivity.kronecker_matrixBranchTangent_implicit_eq`, and
   `PaperLib.AdjointSensitivity.not_bijective_rowVecKronecker_of_isBifurcationPointAlong`.
3. **Adjoint sensitivity and block-bidiagonal backward sweep bridges
   (`PaperLib.AdjointSensitivity`)**:
   `PaperLib.AdjointSensitivity.isRowKroneckerAdjoint_iff_vecMulVec`,
   `PaperLib.AdjointSensitivity.branch_adjointSensitivity_eq`,
   `PaperLib.AdjointSensitivity.branch_multiParam_adjointSensitivity_coordGrad`,
   `PaperLib.AdjointSensitivity.sum_dotProduct_blockVecMulVec_transpose`, and
   `PaperLib.AdjointSensitivity.blockBidiag_rowVecKronecker_branch_adjoint`.
4. **Shallow-water ($\gamma = 2$) sonic flux-Jacobian identities
   (`PaperLib.PDE.ShallowWater`, `PaperLib.AdjointSensitivity`)**:
   `PaperLib.PDE.ShallowWater.det_swFluxJacobian`,
   `PaperLib.PDE.ShallowWater.trace_swFluxJacobian`,
   `PaperLib.PDE.ShallowWater.hasDerivAt_swFluxJacobian`,
   `PaperLib.AdjointSensitivity.swFluxJacobian_det_eq_charSpeed_prod`,
   `PaperLib.AdjointSensitivity.swFluxJacobian_sonic_nullspace`,
   `PaperLib.AdjointSensitivity.swFluxJacobian_sonic_threeMode`, and
   `PaperLib.AdjointSensitivity.hasDerivAt_shallowWaterSonicBranch_comp`.

## References

* E. L. Allgower and K. Georg, *Numerical Continuation Methods*, Springer, 1990.
  DOI: `10.1007/978-3-642-61257-2`.
* A. Griewank and A. Walther, *Evaluating Derivatives*, SIAM, 2008.
  DOI: `10.1137/1.9780898717761`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, SIAM, 2003.
  DOI: `10.1137/1.9780898718003`.
-/

public section

open Filter Set Topology
open scoped ContDiff Kronecker Matrix Matrix.Norms.Operator

/-! ### 1. Row-Vector Kronecker Transpose, Trace, and Adjoint Pairing Algebra -/

namespace PaperLib.Matrix

section RowVecKroneckerAlgebra

variable {R l m n p : Type*}

/-- Transposed matrix-vector product of `Matrix.rowVecKronecker u P` with `lam` equals the
vectorization of the rank-one outer product `Matrix.vecMulVec (Pᵀ *ᵥ lam) u`. -/
theorem rowVecKronecker_transpose_mulVec [CommSemiring R] [Fintype l]
    (u : n → R) (P : Matrix l m R) (lam : l → R) :
    (Matrix.rowVecKronecker u P)ᵀ *ᵥ lam = (Matrix.vecMulVec (Pᵀ *ᵥ lam) u).vec := by
  ext ⟨j, k⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.rowVecKronecker_apply,
    Matrix.vec, Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Adjoint pairing identity: `lam ⬝ᵥ (rowVecKronecker u P *ᵥ X.vec) = (Pᵀ *ᵥ lam) ⬝ᵥ (X *ᵥ u)`.
-/
theorem dotProduct_rowVecKronecker_mulVec_vec [CommSemiring R] [Fintype l] [Fintype m] [Fintype n]
    (lam : l → R) (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    dotProduct lam (Matrix.rowVecKronecker u P *ᵥ X.vec) =
      dotProduct (Pᵀ *ᵥ lam) (X *ᵥ u) := by
  rw [Matrix.rowVecKronecker_mulVec_vec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.transpose_transpose P, Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-- Transpose-side pairing identity:
`((rowVecKronecker u P)ᵀ *ᵥ lam) ⬝ᵥ X.vec = (Pᵀ *ᵥ lam) ⬝ᵥ (X *ᵥ u)`. -/
theorem dotProduct_transpose_rowVecKronecker_mulVec_vec [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n]
    (lam : l → R) (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    dotProduct ((Matrix.rowVecKronecker u P)ᵀ *ᵥ lam) X.vec =
      dotProduct (Pᵀ *ᵥ lam) (X *ᵥ u) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  exact dotProduct_rowVecKronecker_mulVec_vec lam u P X

/-- Trace characterization of the row-Kronecker pairing:
`lam ⬝ᵥ (rowVecKronecker u P *ᵥ X.vec) = (P * X * Matrix.vecMulVec u lam).trace`. -/
theorem dotProduct_rowVecKronecker_eq_trace [CommSemiring R] [Fintype l] [Fintype m] [Fintype n]
    (lam : l → R) (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    dotProduct lam (Matrix.rowVecKronecker u P *ᵥ X.vec) =
      (P * X * Matrix.vecMulVec u lam).trace := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose (Matrix.rowVecKronecker u P),
    Matrix.vecMul_transpose, rowVecKronecker_transpose_mulVec, Matrix.vec_dotProduct_vec,
    Matrix.transpose_vecMulVec, ← Matrix.transpose_transpose P, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, ← Matrix.vecMulVec_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Trace characterization of the rank-one outer product pairing with `X.vec`. -/
theorem dotProduct_vecMulVec_mul_eq_trace [CommSemiring R] [Fintype l] [Fintype m] [Fintype n]
    (lam : l → R) (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    dotProduct (Matrix.vecMulVec (Pᵀ *ᵥ lam) u).vec X.vec =
      (P * X * Matrix.vecMulVec u lam).trace := by
  rw [← rowVecKronecker_transpose_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  exact dotProduct_rowVecKronecker_eq_trace lam u P X

/-- **Unified Bidirectional Row-Kronecker Adjoint-Transpose Pairing Theorem**:
relates the forward action pairing `lam ⬝ᵥ (rowVecKronecker u P *ᵥ X.vec)`, the transposed
adjoint pairing `((rowVecKronecker u P)ᵀ *ᵥ lam) ⬝ᵥ X.vec`, and the factored bilinear pairing
`(Pᵀ *ᵥ lam) ⬝ᵥ (X *ᵥ u)`. -/
theorem rowVecKronecker_adjointTranspose_pairing [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n]
    (lam : l → R) (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    dotProduct lam (Matrix.rowVecKronecker u P *ᵥ X.vec) =
        dotProduct ((Matrix.rowVecKronecker u P)ᵀ *ᵥ lam) X.vec ∧
      dotProduct ((Matrix.rowVecKronecker u P)ᵀ *ᵥ lam) X.vec =
        dotProduct (Pᵀ *ᵥ lam) (X *ᵥ u) ∧
      dotProduct lam (Matrix.rowVecKronecker u P *ᵥ X.vec) =
        dotProduct (Pᵀ *ᵥ lam) (X *ᵥ u) := by
  have h1 := dotProduct_rowVecKronecker_mulVec_vec lam u P X
  have h2 := dotProduct_transpose_rowVecKronecker_mulVec_vec lam u P X
  exact ⟨h1.trans h2.symm, h2, h1⟩

/-- Left additivity of `Matrix.rowVecKronecker` in the vector argument. -/
theorem rowVecKronecker_add_left [Mul R] [Add R] [RightDistribClass R]
    (u₁ u₂ : n → R) (P : Matrix l m R) :
    Matrix.rowVecKronecker (u₁ + u₂) P =
      Matrix.rowVecKronecker u₁ P + Matrix.rowVecKronecker u₂ P := by
  ext i ⟨j, k⟩
  simp [Matrix.rowVecKronecker_apply, add_mul]

/-- Right additivity of `Matrix.rowVecKronecker` in the matrix argument. -/
theorem rowVecKronecker_add_right [Mul R] [Add R] [LeftDistribClass R]
    (u : n → R) (P₁ P₂ : Matrix l m R) :
    Matrix.rowVecKronecker u (P₁ + P₂) =
      Matrix.rowVecKronecker u P₁ + Matrix.rowVecKronecker u P₂ := by
  ext i ⟨j, k⟩
  simp [Matrix.rowVecKronecker_apply, mul_add]

/-- Left scalar compatibility of `Matrix.rowVecKronecker`. -/
theorem rowVecKronecker_smul_left {S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (u : n → R) (P : Matrix l m R) :
    Matrix.rowVecKronecker (c • u) P = c • Matrix.rowVecKronecker u P := by
  ext i ⟨j, k⟩
  simp [Matrix.rowVecKronecker_apply, smul_mul_assoc]

/-- Right scalar compatibility of `Matrix.rowVecKronecker`. -/
theorem rowVecKronecker_smul_right {S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (u : n → R) (P : Matrix l m R) :
    Matrix.rowVecKronecker u (c • P) = c • Matrix.rowVecKronecker u P := by
  ext i ⟨j, k⟩
  simp [Matrix.rowVecKronecker_apply, mul_smul_comm]

/-- Right-factorization of `Matrix.rowVecKronecker (Q *ᵥ y) P` via right multiplication by
`Qᵀ ⊗ₖ 1`. -/
theorem rowVecKronecker_mulVec_right [CommSemiring R] [Fintype m] [Fintype p] [DecidableEq m]
    (Q : Matrix n p R) (y : p → R) (P : Matrix l m R) :
    Matrix.rowVecKronecker (Q *ᵥ y) P =
      Matrix.rowVecKronecker y P * (Qᵀ ⊗ₖ (1 : Matrix m m R)) := by
  ext i ⟨j, k⟩
  simp only [Matrix.rowVecKronecker_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  calc
    (∑ r : p, Q j r * y r) * P i k
      = ∑ r : p, y r * P i k * Q j r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ∑ r : p, ∑ s : m, y r * P i s * (Q j r * if s = k then (1 : R) else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro s _ hsk; simp [hsk]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Left-factorization of `Matrix.rowVecKronecker u (A * P)` as `A * Matrix.rowVecKronecker u P`.
-/
theorem rowVecKronecker_mul_left [CommSemiring R] [Fintype l]
    (A : Matrix p l R) (u : n → R) (P : Matrix l m R) :
    Matrix.rowVecKronecker u (A * P) = A * Matrix.rowVecKronecker u P := by
  ext r ⟨j, k⟩
  simp only [Matrix.rowVecKronecker_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right matrix multiplication factorization in the second slot of `Matrix.rowVecKronecker`. -/
theorem rowVecKronecker_mul_right [Semiring R] [Fintype m] [Fintype n] [DecidableEq n]
    (u : n → R) (P : Matrix l m R) (B : Matrix m p R) :
    Matrix.rowVecKronecker u (P * B) =
      Matrix.rowVecKronecker u P * ((1 : Matrix n n R) ⊗ₖ B) := by
  ext i ⟨j, k⟩
  simp only [Matrix.rowVecKronecker_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [mul_assoc]
  · intro r _ hrj; simp [hrj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Vectorized right-multiplication action
`(rowVecKronecker u P) *ᵥ (X * Q).vec = (P * X * Q) *ᵥ u`. -/
theorem rowVecKronecker_mulVec_vec_mul_right [CommSemiring R] [Fintype m] [Fintype n] [Fintype p]
    (u : p → R) (P : Matrix l m R) (X : Matrix m n R) (Q : Matrix n p R) :
    Matrix.rowVecKronecker u P *ᵥ (X * Q).vec = (P * X * Q) *ᵥ u := by
  rw [Matrix.rowVecKronecker_mulVec_vec, Matrix.mul_assoc]

end RowVecKroneckerAlgebra

end PaperLib.Matrix

/-! ### 2. Matrix-Valued Bifurcation Branches, Implicit Tangents, and Obstructions -/

namespace PaperLib.AdjointSensitivity

section BranchTangents

variable {l m n p UIdx : Type*}

private lemma hasDerivAt_comp_matrixBranch_eventually [Fintype l] [Fintype m] [Fintype n]
    {F : ℝ × Matrix m n ℝ → (l → ℝ)} {Γ : ℝ → Matrix m n ℝ} {μ₀ : ℝ} {Γ' : Matrix m n ℝ}
    (hev : ∀ᶠ μ in 𝓝 μ₀, F (μ, Γ μ) = 0)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀) :
    timeFDeriv F μ₀ (Γ μ₀) + spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ Γ' = 0 := by
  have hcomp := TauCeti.hasDerivAt_comp_prodMk hF hΓ
  have hzero : HasDerivAt (fun μ ↦ F (μ, Γ μ)) (0 : l → ℝ) μ₀ :=
    (hasDerivAt_const μ₀ (0 : l → ℝ)).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

/-- **Implicit Tangent Equation Along a Matrix-Valued Solution Branch**:
if `Γ : ℝ → Matrix m n ℝ` is a local solution branch of `F : ℝ × Matrix m n ℝ → (l → ℝ)` on
`S ∈ 𝓝 μ₀` with `spatialFDeriv F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y`, then the derivative `Γ'`
satisfies `Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ Γ'.vec = -timeFDeriv F μ₀ (Γ μ₀)`. -/
theorem rowVecKronecker_branchTangent_implicit_eq
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : ℝ × Matrix m n ℝ → (l → ℝ)} {Γ : ℝ → Matrix m n ℝ} {S : Set ℝ} {μ₀ : ℝ}
    {Γ' : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hS : S ∈ 𝓝 μ₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y) :
    Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ Γ'.vec = -timeFDeriv F μ₀ (Γ μ₀) := by
  have hsum := hasDerivAt_comp_matrixBranch_eventually (hbranch.eventually_eq_zero hS) hF hΓ
  rw [hspatial Γ'] at hsum
  have heq : (P * Γ' * Q) *ᵥ y = -timeFDeriv F μ₀ (Γ μ₀) := eq_neg_of_add_eq_zero_right hsum
  rwa [Matrix.rowVecKronecker_mulVec_vec, Matrix.mulVec_mulVec]

/-- Solution-set variant of `rowVecKronecker_branchTangent_implicit_eq` assuming
`∀ᶠ μ in 𝓝 μ₀, (μ, Γ μ) ∈ Bifurcation.solutionSet F`. -/
theorem rowVecKronecker_branchTangent_implicit_eq_of_solutionSet
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : ℝ × Matrix m n ℝ → (l → ℝ)} {Γ : ℝ → Matrix m n ℝ} {μ₀ : ℝ}
    {Γ' : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hsol : ∀ᶠ μ in 𝓝 μ₀, (μ, Γ μ) ∈ Bifurcation.solutionSet F)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y) :
    Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ Γ'.vec = -timeFDeriv F μ₀ (Γ μ₀) := by
  have hev : ∀ᶠ μ in 𝓝 μ₀, F (μ, Γ μ) = 0 :=
    hsol.mono fun _ hμ ↦ (Bifurcation.mem_solutionSet_iff).mp hμ
  have hsum := hasDerivAt_comp_matrixBranch_eventually hev hF hΓ
  rw [hspatial Γ'] at hsum
  have heq : (P * Γ' * Q) *ᵥ y = -timeFDeriv F μ₀ (Γ μ₀) := eq_neg_of_add_eq_zero_right hsum
  rwa [Matrix.rowVecKronecker_mulVec_vec, Matrix.mulVec_mulVec]

/-- Left-action (`Q = 1`) specialization of `rowVecKronecker_branchTangent_implicit_eq`. -/
theorem rowVecKronecker_branchTangent_implicit_eq_left
    [Fintype l] [Fintype m] [Fintype n]
    {F : ℝ × Matrix m n ℝ → (l → ℝ)} {Γ : ℝ → Matrix m n ℝ} {S : Set ℝ} {μ₀ : ℝ}
    {Γ' : Matrix m n ℝ} {P : Matrix l m ℝ} {y : n → ℝ}
    (hS : S ∈ 𝓝 μ₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX) *ᵥ y) :
    Matrix.rowVecKronecker y P *ᵥ Γ'.vec = -timeFDeriv F μ₀ (Γ μ₀) := by
  have hsum := hasDerivAt_comp_matrixBranch_eventually (hbranch.eventually_eq_zero hS) hF hΓ
  rw [hspatial Γ'] at hsum
  have heq : (P * Γ') *ᵥ y = -timeFDeriv F μ₀ (Γ μ₀) := eq_neg_of_add_eq_zero_right hsum
  rwa [Matrix.rowVecKronecker_mulVec_vec]

/-- Global `Bifurcation.IsSolutionBranch` specialization of
`rowVecKronecker_branchTangent_implicit_eq`. -/
theorem rowVecKronecker_isSolutionBranch_tangent_eq
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : ℝ × Matrix m n ℝ → (l → ℝ)} {Γ : ℝ → Matrix m n ℝ} {μ₀ : ℝ}
    {Γ' : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hbranch : Bifurcation.IsSolutionBranch F Γ)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y) :
    Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ Γ'.vec = -timeFDeriv F μ₀ (Γ μ₀) :=
  rowVecKronecker_branchTangent_implicit_eq Filter.univ_mem
    (hbranch.isSolutionBranchOn Set.univ) hF hΓ hspatial

/-- Identification of the vectorized action Jacobian `AdjointSensitivity.matrixVecActionJac` of
the fixed-parameter slice `X ↦ F (μ₀, X)` with `Matrix.rowVecKronecker (Q *ᵥ y) P`. -/
theorem matrixVecActionJac_slice_eq_rowVecKronecker
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq m]
    {F : Λ × Matrix m n ℝ → (l → ℝ)} {μ₀ : Λ} {A : Matrix m n ℝ}
    {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hF : DifferentiableAt ℝ F (μ₀, A))
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F A μ₀ dX = (P * dX * Q) *ᵥ y) :
    AdjointSensitivity.matrixVecActionJac (fun X ↦ F (μ₀, X)) A =
      Matrix.rowVecKronecker (Q *ᵥ y) P :=
  AdjointSensitivity.matrixVecActionJac_of_hasFDerivAt
    (hasFDerivAt_timeSlice hF) P Q y hspatial

private lemma fderiv_comp_paramBranch {Λ E Y : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Λ × E → Y} {Γ : Λ → E} {μ₀ : Λ} {Γ' : Λ →L[ℝ] E}
    (hev : ∀ᶠ μ in 𝓝 μ₀, F (μ, Γ μ) = 0)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasFDerivAt Γ Γ' μ₀) (w : Λ) :
    fderiv ℝ (fun μ ↦ F (μ, Γ μ₀)) μ₀ w +
      spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ (Γ' w) = 0 := by
  have hcomp : HasFDerivAt (fun μ ↦ F (μ, Γ μ))
      ((fderiv ℝ F (μ₀, Γ μ₀)).comp ((ContinuousLinearMap.id ℝ Λ).prod Γ')) μ₀ :=
    hF.hasFDerivAt.comp μ₀ ((hasFDerivAt_id μ₀).prodMk hΓ)
  have hzero : HasFDerivAt (fun μ ↦ F (μ, Γ μ)) (0 : Λ →L[ℝ] Y) μ₀ :=
    (hasFDerivAt_const (0 : Y) μ₀).congr_of_eventuallyEq hev
  have hL : (fderiv ℝ F (μ₀, Γ μ₀)).comp ((ContinuousLinearMap.id ℝ Λ).prod Γ') = 0 :=
    hcomp.unique hzero
  have hw := DFunLike.congr_fun hL w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at hw
  have hsplit : (w, Γ' w) = (w, (0 : E)) + ((0 : Λ), Γ' w) := by simp
  have hparam : HasFDerivAt (fun μ ↦ F (μ, Γ μ₀))
      ((fderiv ℝ F (μ₀, Γ μ₀)).comp (ContinuousLinearMap.inl ℝ Λ E)) μ₀ :=
    hF.hasFDerivAt.comp μ₀ ((hasFDerivAt_id μ₀).prodMk (hasFDerivAt_const (Γ μ₀) μ₀))
  rw [hsplit, map_add] at hw
  have h1 : fderiv ℝ F (μ₀, Γ μ₀) (w, (0 : E)) = fderiv ℝ (fun μ ↦ F (μ, Γ μ₀)) μ₀ w := by
    rw [hparam.fderiv]
    rfl
  have h2 : fderiv ℝ F (μ₀, Γ μ₀) ((0 : Λ), Γ' w) =
      spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ (Γ' w) :=
    (spatialFDeriv_apply F (Γ μ₀) μ₀ (Γ' w)).symm
  rwa [h1, h2] at hw

/-- Multi-parameter Fréchet tangent equation along a matrix-valued branch `Γ : Λ → Matrix m n ℝ`
for an arbitrary normed parameter space `Λ`. -/
theorem rowVecKronecker_multiParam_branchTangent_eq
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : Λ × Matrix m n ℝ → (l → ℝ)} {Γ : Λ → Matrix m n ℝ} {S : Set Λ} {μ₀ : Λ}
    {Γ' : Λ →L[ℝ] Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hS : S ∈ 𝓝 μ₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasFDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y)
    (w : Λ) :
    Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ (Γ' w).vec =
      -fderiv ℝ (fun μ ↦ F (μ, Γ μ₀)) μ₀ w := by
  have hsum := fderiv_comp_paramBranch (hbranch.eventually_eq_zero hS) hF hΓ w
  erw [hspatial (Γ' w)] at hsum
  have heq : (P * Γ' w * Q) *ᵥ y = -fderiv ℝ (fun μ ↦ F (μ, Γ μ₀)) μ₀ w :=
    eq_neg_of_add_eq_zero_right hsum
  rwa [Matrix.rowVecKronecker_mulVec_vec, Matrix.mulVec_mulVec]

/-- Coordinate Jacobian identity along a multi-parameter matrix branch
`Γ : (UIdx → ℝ) → Matrix m n ℝ`: multiplying `Matrix.rowVecKronecker (Q *ᵥ y) P` on the right by
the vectorized branch Jacobian equals minus the parameter Jacobian
`AdjointSensitivity.coordJacobian (fun u ↦ F (u, Γ u₀)) u₀`. -/
theorem rowVecKronecker_mul_coordJacobian_branch
    [Fintype UIdx] [DecidableEq UIdx] [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : (UIdx → ℝ) × Matrix m n ℝ → (l → ℝ)} {Γ : (UIdx → ℝ) → Matrix m n ℝ}
    {S : Set (UIdx → ℝ)} {u₀ : UIdx → ℝ}
    {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hS : S ∈ 𝓝 u₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hF : DifferentiableAt ℝ F (u₀, Γ u₀)) (hΓ : DifferentiableAt ℝ Γ u₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ u₀) u₀ dX = (P * dX * Q) *ᵥ y) :
    Matrix.rowVecKronecker (Q *ᵥ y) P *
        AdjointSensitivity.coordJacobian (fun u ↦ (Γ u).vec) u₀ =
      -AdjointSensitivity.coordJacobian (fun u ↦ F (u, Γ u₀)) u₀ := by
  have hvec_diff : DifferentiableAt ℝ (fun u ↦ (Γ u).vec) u₀ :=
    (AdjointSensitivity.hasFDerivAt_matrix_vec hΓ.hasFDerivAt).differentiableAt
  have hparam_diff : DifferentiableAt ℝ (fun u ↦ F (u, Γ u₀)) u₀ :=
    (hF.hasFDerivAt.comp u₀
      ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (Γ u₀) u₀))).differentiableAt
  ext i j
  have htan := rowVecKronecker_multiParam_branchTangent_eq hS hbranch hF hΓ.hasFDerivAt hspatial
    (Pi.single j (1 : ℝ))
  have hi := congr_fun htan i
  have hcol : (fun kl ↦ AdjointSensitivity.coordJacobian (fun u ↦ (Γ u).vec) u₀ kl j) =
      (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))).vec := by
    ext kl
    rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hvec_diff,
      (AdjointSensitivity.hasFDerivAt_matrix_vec hΓ.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, AdjointSensitivity.vecCLM_apply]
  have hmul : (Matrix.rowVecKronecker (Q *ᵥ y) P *
      AdjointSensitivity.coordJacobian (fun u ↦ (Γ u).vec) u₀) i j =
      (Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))).vec) i := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [congr_fun hcol kl]
  rw [hmul, hi, Matrix.neg_apply, Pi.neg_apply,
    AdjointSensitivity.coordJacobian_apply_eq_fderiv hparam_diff]

/-- Full Kronecker-product branch tangent equation when `F : ℝ × Matrix m n ℝ → Matrix l p ℝ`
has spatial derivative `dX ↦ P * dX * Q`: `(Qᵀ ⊗ₖ P) *ᵥ Γ'.vec = -(timeFDeriv F μ₀ (Γ μ₀)).vec`.
-/
theorem kronecker_matrixBranchTangent_implicit_eq
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : ℝ × Matrix m n ℝ → Matrix l p ℝ} {Γ : ℝ → Matrix m n ℝ} {S : Set ℝ} {μ₀ : ℝ}
    {Γ' : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ}
    (hS : S ∈ 𝓝 μ₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀)) (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = P * dX * Q) :
    (Qᵀ ⊗ₖ P) *ᵥ Γ'.vec = -(timeFDeriv F μ₀ (Γ μ₀)).vec := by
  have hcomp := TauCeti.hasDerivAt_comp_prodMk hF hΓ
  have hzero : HasDerivAt (fun μ ↦ F (μ, Γ μ)) (0 : Matrix l p ℝ) μ₀ :=
    (hasDerivAt_const μ₀ (0 : Matrix l p ℝ)).congr_of_eventuallyEq (hbranch.eventually_eq_zero hS)
  have hsum := hcomp.unique hzero
  rw [hspatial Γ'] at hsum
  have heq : P * Γ' * Q = -timeFDeriv F μ₀ (Γ μ₀) := eq_neg_of_add_eq_zero_right hsum
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, heq, Matrix.vec_neg]

/-- **Implicit Function Theorem Obstruction for Row-Kronecker Branch Linearizations**:
if `F : Λ × Matrix m n ℝ → (l → ℝ)` is $C^k$ ($1 \le k$) at a bifurcation point `μ₀` along a
continuous local solution branch `Γ` with spatial derivative `dX ↦ (P * dX * Q) *ᵥ y`, then
`(Matrix.rowVecKronecker (Q *ᵥ y) P).mulVec` cannot be bijective. -/
theorem not_bijective_rowVecKronecker_of_isBifurcationPointAlong
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {F : Λ × Matrix m n ℝ → (l → ℝ)} {Γ : Λ → Matrix m n ℝ} {μ₀ : Λ} {k : ℕ∞ω}
    {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ}
    (hF : ContDiffAt ℝ k F (μ₀, Γ μ₀)) (hk : 1 ≤ k)
    (hΓ : ∀ᶠ μ in 𝓝 μ₀, F (μ, Γ μ) = 0) (hΓc : ContinuousAt Γ μ₀)
    (hbif : Bifurcation.IsBifurcationPointAlong F Γ μ₀)
    (hspatial : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y) :
    ¬ Function.Bijective (Matrix.rowVecKronecker (Q *ᵥ y) P).mulVec := by
  intro hbij
  have hnotinv := hF.not_isInvertible_spatialFDeriv_of_isBifurcationPointAlong hk hΓ hΓc hbif
  let vecLE : Matrix m n ℝ ≃ₗ[ℝ] (n × m → ℝ) := Matrix.vecLinearEquiv ℝ m n
  let mulLE : (n × m → ℝ) ≃ₗ[ℝ] (l → ℝ) :=
    LinearEquiv.ofBijective (Matrix.rowVecKronecker (Q *ᵥ y) P).mulVecLin hbij
  let mulCLE : (n × m → ℝ) ≃L[ℝ] (l → ℝ) := mulLE.toContinuousLinearEquiv
  let L := spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀
  have hL_eq : ∀ dX : Matrix m n ℝ, L dX = mulCLE dX.vec := fun dX ↦ by
    rw [hspatial dX]
    have h1 : mulCLE dX.vec = Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ dX.vec := rfl
    rw [h1, Matrix.rowVecKronecker_mulVec_vec, Matrix.mulVec_mulVec]
  let L_inv : (l → ℝ) →L[ℝ] Matrix m n ℝ :=
    { toFun := fun v ↦ (Matrix.ofContinuousLinearEquiv ℝ) (fun i j ↦ mulCLE.symm v (j, i))
      map_add' := fun v₁ v₂ ↦ by
        ext i j; simp [map_add]
      map_smul' := fun r v ↦ by
        ext i j; simp [map_smul]
      cont := (Matrix.ofContinuousLinearEquiv ℝ).continuous.comp
        (continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply (j, i)).comp mulCLE.symm.continuous) }
  have hleft : Function.LeftInverse L_inv L := fun dX ↦ by
    rw [hL_eq dX]
    ext i j
    simp [L_inv, Matrix.vec]
  have hright : Function.RightInverse L_inv L := fun v ↦ by
    rw [hL_eq (L_inv v)]
    have hvec : (L_inv v).vec = mulCLE.symm v := by
      ext ⟨j, i⟩
      simp [L_inv, Matrix.vec]
    rw [hvec, ContinuousLinearEquiv.apply_symm_apply]
  exact hnotinv ⟨ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright, rfl⟩

end BranchTangents

/-! ### 3. Adjoint Sensitivity and Block-Bidiagonal Backward Sweep Bridges -/

section AdjointSensitivityBridges

variable {R l m n p UIdx : Type*}

/-- Adjoint equation for a row-Kronecker spatial linearization `Matrix.rowVecKronecker u P`
paired with matrix-valued objective gradient `gradX : Matrix m n R`:
`(Matrix.rowVecKronecker u P)ᵀ *ᵥ lam = -gradX.vec`. -/
def IsRowKroneckerAdjoint [CommRing R] [Fintype l]
    (u : n → R) (P : Matrix l m R) (gradX : Matrix m n R) (lam : l → R) : Prop :=
  (Matrix.rowVecKronecker u P)ᵀ *ᵥ lam = -gradX.vec

/-- Definitional unfolding of `IsRowKroneckerAdjoint`. -/
lemma isRowKroneckerAdjoint_def [CommRing R] [Fintype l]
    (u : n → R) (P : Matrix l m R) (gradX : Matrix m n R) (lam : l → R) :
    IsRowKroneckerAdjoint u P gradX lam =
      ((Matrix.rowVecKronecker u P)ᵀ *ᵥ lam = -gradX.vec) := by rfl

/-- Characterization of `IsRowKroneckerAdjoint`. -/
@[simp, grind =] lemma isRowKroneckerAdjoint_iff [CommRing R] [Fintype l]
    (u : n → R) (P : Matrix l m R) (gradX : Matrix m n R) (lam : l → R) :
    IsRowKroneckerAdjoint u P gradX lam ↔
      (Matrix.rowVecKronecker u P)ᵀ *ᵥ lam = -gradX.vec := by exact Iff.rfl

/-- Matrix rank-one outer-product characterization of `IsRowKroneckerAdjoint`:
`Matrix.vecMulVec (Pᵀ *ᵥ lam) u = -gradX`. -/
theorem isRowKroneckerAdjoint_iff_vecMulVec [CommRing R] [Fintype l]
    (u : n → R) (P : Matrix l m R) (gradX : Matrix m n R) (lam : l → R) :
    IsRowKroneckerAdjoint u P gradX lam ↔
      Matrix.vecMulVec (Pᵀ *ᵥ lam) u = -gradX := by
  rw [isRowKroneckerAdjoint_iff, PaperLib.Matrix.rowVecKronecker_transpose_mulVec,
    ← Matrix.vec_neg, Matrix.vec_inj]

/-- **First-Order Adjoint Sensitivity Theorem Along a Matrix Branch**:
for an objective `J (μ, X)` along a branch `Γ` solving `F (μ, Γ μ) = 0` near `μ₀`, a single
solve `lam` of `IsRowKroneckerAdjoint (Q *ᵥ y) P gradX lam` yields the total derivative
`timeFDeriv J μ₀ (Γ μ₀) + dotProduct lam (timeFDeriv F μ₀ (Γ μ₀))`. -/
theorem branch_adjointSensitivity_eq
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {J : ℝ × Matrix m n ℝ → ℝ} {F : ℝ × Matrix m n ℝ → (l → ℝ)}
    {Γ : ℝ → Matrix m n ℝ} {S : Set ℝ} {μ₀ : ℝ}
    {Γ' gradX : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ} {lam : l → ℝ}
    (hS : S ∈ 𝓝 μ₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hJ : DifferentiableAt ℝ J (μ₀, Γ μ₀)) (hF : DifferentiableAt ℝ F (μ₀, Γ μ₀))
    (hΓ : HasDerivAt Γ Γ' μ₀)
    (hspatial_F : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ μ₀) μ₀ dX = (P * dX * Q) *ᵥ y)
    (hspatial_J : ∀ dX, spatialFDeriv (𝕜 := ℝ) J (Γ μ₀) μ₀ dX = dotProduct gradX.vec dX.vec)
    (hlam : IsRowKroneckerAdjoint (Q *ᵥ y) P gradX lam) :
    HasDerivAt (fun μ ↦ J (μ, Γ μ))
      (timeFDeriv J μ₀ (Γ μ₀) + dotProduct lam (timeFDeriv F μ₀ (Γ μ₀))) μ₀ := by
  have hcomp := TauCeti.hasDerivAt_comp_prodMk hJ hΓ
  have htan := rowVecKronecker_branchTangent_implicit_eq hS hbranch hF hΓ hspatial_F
  have hpair := (PaperLib.Matrix.rowVecKronecker_adjointTranspose_pairing lam (Q *ᵥ y) P Γ').1
  have hadj : spatialFDeriv (𝕜 := ℝ) J (Γ μ₀) μ₀ Γ' =
      dotProduct lam (timeFDeriv F μ₀ (Γ μ₀)) := by
    rw [hspatial_J Γ', ← neg_neg (dotProduct gradX.vec Γ'.vec), ← neg_dotProduct,
      ← (isRowKroneckerAdjoint_iff _ _ _ _).mp hlam, ← hpair, htan, dotProduct_neg, neg_neg]
  rwa [hadj] at hcomp

/-- **Multi-Parameter Adjoint Gradient Theorem Along a Matrix Branch**:
computes `AdjointSensitivity.coordGrad (fun u ↦ J (u, Γ u)) u₀` via a single row-Kronecker
adjoint vector `lam`. -/
theorem branch_multiParam_adjointSensitivity_coordGrad
    [Fintype UIdx] [DecidableEq UIdx] [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    {J : (UIdx → ℝ) × Matrix m n ℝ → ℝ} {F : (UIdx → ℝ) × Matrix m n ℝ → (l → ℝ)}
    {Γ : (UIdx → ℝ) → Matrix m n ℝ} {S : Set (UIdx → ℝ)} {u₀ : UIdx → ℝ}
    {gradX : Matrix m n ℝ} {P : Matrix l m ℝ} {Q : Matrix n p ℝ} {y : p → ℝ} {lam : l → ℝ}
    (hS : S ∈ 𝓝 u₀) (hbranch : Bifurcation.IsSolutionBranchOn F Γ S)
    (hJ : DifferentiableAt ℝ J (u₀, Γ u₀)) (hF : DifferentiableAt ℝ F (u₀, Γ u₀))
    (hΓ : DifferentiableAt ℝ Γ u₀)
    (hspatial_F : ∀ dX, spatialFDeriv (𝕜 := ℝ) F (Γ u₀) u₀ dX = (P * dX * Q) *ᵥ y)
    (hspatial_J : ∀ dX, spatialFDeriv (𝕜 := ℝ) J (Γ u₀) u₀ dX = dotProduct gradX.vec dX.vec)
    (hlam : IsRowKroneckerAdjoint (Q *ᵥ y) P gradX lam) :
    AdjointSensitivity.coordGrad (fun u ↦ J (u, Γ u)) u₀ =
      AdjointSensitivity.coordGrad (fun u ↦ J (u, Γ u₀)) u₀ +
        (AdjointSensitivity.coordJacobian (fun u ↦ F (u, Γ u₀)) u₀)ᵀ *ᵥ lam := by
  have hF_param_diff : DifferentiableAt ℝ (fun u ↦ F (u, Γ u₀)) u₀ :=
    (hF.hasFDerivAt.comp u₀
      ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (Γ u₀) u₀))).differentiableAt
  ext j
  have hJ_split :
      fderiv ℝ (fun u ↦ J (u, Γ u)) u₀ (Pi.single j (1 : ℝ)) =
        fderiv ℝ (fun u ↦ J (u, Γ u₀)) u₀ (Pi.single j (1 : ℝ)) +
          spatialFDeriv (𝕜 := ℝ) J (Γ u₀) u₀ (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))) := by
    have hcompJ : HasFDerivAt (fun u ↦ J (u, Γ u))
        ((fderiv ℝ J (u₀, Γ u₀)).comp ((ContinuousLinearMap.id ℝ (UIdx → ℝ)).prod (fderiv ℝ Γ u₀)))
        u₀ :=
      hJ.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk hΓ.hasFDerivAt)
    have hparamJ : HasFDerivAt (fun u ↦ J (u, Γ u₀))
        ((fderiv ℝ J (u₀, Γ u₀)).comp (ContinuousLinearMap.inl ℝ (UIdx → ℝ) (Matrix m n ℝ))) u₀ :=
      hJ.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (Γ u₀) u₀))
    rw [hcompJ.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    have hsplit : (Pi.single j (1 : ℝ), fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))) =
        (Pi.single j (1 : ℝ), (0 : Matrix m n ℝ)) +
          ((0 : UIdx → ℝ), fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))) := by simp
    rw [hsplit, map_add, hparamJ.fderiv]
    simp [spatialFDeriv_apply]
    rfl
  have htan_j := rowVecKronecker_multiParam_branchTangent_eq hS hbranch hF hΓ.hasFDerivAt
    hspatial_F (Pi.single j (1 : ℝ))
  have hpair := (PaperLib.Matrix.rowVecKronecker_adjointTranspose_pairing lam (Q *ᵥ y) P
    (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ)))).1
  have hadj_j :
      spatialFDeriv (𝕜 := ℝ) J (Γ u₀) u₀ (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))) =
        dotProduct lam (fderiv ℝ (fun u ↦ F (u, Γ u₀)) u₀ (Pi.single j (1 : ℝ))) := by
    rw [hspatial_J, ← neg_neg (dotProduct gradX.vec (fderiv ℝ Γ u₀ (Pi.single j (1 : ℝ))).vec),
      ← neg_dotProduct, ← (isRowKroneckerAdjoint_iff _ _ _ _).mp hlam, ← hpair, htan_j,
      dotProduct_neg, neg_neg]
  have hjac_j :
      ((AdjointSensitivity.coordJacobian (fun u ↦ F (u, Γ u₀)) u₀)ᵀ *ᵥ lam) j =
        dotProduct lam (fderiv ℝ (fun u ↦ F (u, Γ u₀)) u₀ (Pi.single j (1 : ℝ))) := by
    rw [Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, AdjointSensitivity.coordJacobian_apply_eq_fderiv hF_param_diff,
      mul_comm]
  rw [Pi.add_apply, AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply,
    hJ_split, hadj_j, hjac_j]

/-- Previous-stage accessor for coupled multi-stage branches indexed by `k : Fin N`, returning
`γ ⟨k.val - 1, _⟩` when `0 < k.val` and `0` when `k.val = 0`. -/
def prevStage {α : Type*} [Zero α] {N : ℕ} (γ : Fin N → α) (k : Fin N) : α :=
  if hk : 0 < k.val then γ ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩ else 0

/-- Definitional unfolding of `prevStage`. -/
lemma prevStage_def {α : Type*} [Zero α] {N : ℕ} (γ : Fin N → α) (k : Fin N) :
    prevStage γ k =
      if hk : 0 < k.val then γ ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩
      else 0 := by rfl

/-- At stage `0`, `prevStage` vanishes. -/
@[simp, grind =] lemma prevStage_zero {α : Type*} [Zero α] {N : ℕ} (γ : Fin N → α)
    {k : Fin N} (hk : k.val = 0) : prevStage γ k = 0 := by
  simp [prevStage_def, hk]

/-- At stage `k` with `0 < k.val`, `prevStage γ k` returns `γ ⟨k.val - 1, _⟩`. -/
@[simp, grind =] lemma prevStage_pos {α : Type*} [Zero α] {N : ℕ} (γ : Fin N → α)
    {k : Fin N} (hk : 0 < k.val) :
    prevStage γ k =
      γ ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩ := by
  simp [prevStage_def, hk]

private lemma hasDerivAt_prevStage {m n : Type*} {N : ℕ}
    {Γ : Fin N → ℝ → Matrix m n ℝ} {Γ' : Fin N → Matrix m n ℝ} {μ₀ : ℝ}
    (hΓ : ∀ k, HasDerivAt (Γ k) (Γ' k) μ₀) (k : Fin N) :
    HasDerivAt (fun μ ↦ prevStage (fun j ↦ Γ j μ) k) (prevStage Γ' k) μ₀ := by
  by_cases hk : 0 < k.val
  · simpa [prevStage_pos _ hk] using
      hΓ ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩
  · have hk0 : k.val = 0 := Nat.eq_zero_of_not_pos hk
    rw [show (fun μ ↦ prevStage (fun j ↦ Γ j μ) k) = fun _ ↦ (0 : Matrix m n ℝ) from
      funext fun _ ↦ prevStage_zero _ hk0, prevStage_zero _ hk0]
    exact (hasFDerivAt_const (0 : Matrix m n ℝ) μ₀).congr_fderiv (by ext; simp)

end AdjointSensitivityBridges

/-- Blockwise transpose duality for `AdjointSensitivity.blockVecMulVec` and
`AdjointSensitivity.blockTransposeVec`. -/
theorem sum_dotProduct_blockVecMulVec_transpose {B : Type*} [Fintype B] (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) (ψ v : Fin N → B → ℝ) :
    ∑ p : Fin N, dotProduct
        (AdjointSensitivity.blockVecMulVec N (AdjointSensitivity.blockTransposeVec N M) ψ p)
        (v p) =
      ∑ q : Fin N, dotProduct (ψ q) (AdjointSensitivity.blockVecMulVec N M v q) := by
  calc
    ∑ p : Fin N, dotProduct
        (AdjointSensitivity.blockVecMulVec N (AdjointSensitivity.blockTransposeVec N M) ψ p)
        (v p)
      = ∑ p : Fin N, ∑ q : Fin N, dotProduct ((M q p)ᵀ *ᵥ ψ q) (v p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [AdjointSensitivity.blockVecMulVec_apply, AdjointSensitivity.blockTransposeVec_apply,
            sum_dotProduct]
    _ = ∑ p : Fin N, ∑ q : Fin N, dotProduct (ψ q) (M q p *ᵥ v p) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Matrix.transpose_transpose (M q p), ← Matrix.vecMul_transpose,
            Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
    _ = ∑ q : Fin N, ∑ p : Fin N, dotProduct (ψ q) (M q p *ᵥ v p) := Finset.sum_comm
    _ = ∑ q : Fin N, dotProduct (ψ q) (AdjointSensitivity.blockVecMulVec N M v q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [AdjointSensitivity.blockVecMulVec_apply, dotProduct_sum]

section BlockBidiagonalBridges

variable {l m n p : Type*}

private lemma blockVecMulVec_blockBidiag_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {N : ℕ} (A_sub : ℕ → Matrix (n × m) (n × m) ℝ) (Γ' : Fin N → Matrix m n ℝ) (k : Fin N) :
    AdjointSensitivity.blockVecMulVec N (Matrix.blockBidiag N A_sub) (fun j ↦ (Γ' j).vec) k =
      (Γ' k).vec + A_sub k.val *ᵥ (prevStage Γ' k).vec := by
  rw [AdjointSensitivity.blockVecMulVec_apply]
  by_cases hk : 0 < k.val
  · let q : Fin N := ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩
    have hkq : k ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [q] at this; omega
    have hsub : k.val = q.val + 1 := by dsimp [q]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkq.symm, Finset.mem_univ q⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase k).erase q,
        Matrix.blockBidiag N A_sub k j *ᵥ (Γ' j).vec = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      have h1 : k.val ≠ j.val := fun h ↦ hj.2.1 (Fin.ext h.symm)
      have h2 : k.val ≠ j.val + 1 := fun h ↦ hj.1 (Fin.ext (by dsimp [q]; omega))
      simp [Matrix.blockBidiag_apply_of_ne N A_sub h1 h2]
    rw [hrest, add_zero, Matrix.blockBidiag_apply_diag, Matrix.one_mulVec,
      Matrix.blockBidiag_apply_subdiag N A_sub hsub, prevStage_pos Γ' hk]
  · have hk0 : k.val = 0 := Nat.eq_zero_of_not_pos hk
    rw [Finset.sum_eq_single k]
    · simp [prevStage_zero Γ' hk0]
    · intro j _ hjk
      have h1 : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm)
      have h2 : k.val ≠ j.val + 1 := by omega
      simp [Matrix.blockBidiag_apply_of_ne N A_sub h1 h2]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k))

/-- **Multi-Stage Block-Bidiagonal Row-Kronecker Adjoint Sweep Theorem**:
connects a coupled `N`-stage matrix branch `Γ : Fin N → ℝ → Matrix m n ℝ` solving stage equations
`G k (μ, (Γ k μ, prevStage (fun j ↦ Γ j μ) k)) = 0` near `μ₀` to `Matrix.blockBidiag N A_sub` and
the backward sweep `AdjointSensitivity.adjointSweepBackward N A_sub rhs` with stagewise
row-Kronecker adjoints `IsRowKroneckerAdjoint (Q k *ᵥ y k) (P k) (gradX k) (lam k)`, yielding
the total sensitivity of `μ ↦ ∑ k, J k (μ, Γ k μ)`. -/
theorem blockBidiag_rowVecKronecker_branch_adjoint
    [Fintype l] [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    {N : ℕ}
    {G : Fin N → ℝ × (Matrix m n ℝ × Matrix m n ℝ) → (n × m → ℝ)}
    {J : Fin N → ℝ × Matrix m n ℝ → ℝ}
    {Γ : Fin N → ℝ → Matrix m n ℝ} {S : Set ℝ} {μ₀ : ℝ}
    {Γ' gradX : Fin N → Matrix m n ℝ}
    {A_sub : ℕ → Matrix (n × m) (n × m) ℝ}
    {P : Fin N → Matrix l m ℝ} {Q : Fin N → Matrix n p ℝ}
    {y : Fin N → p → ℝ} {lam : Fin N → l → ℝ}
    (hS : S ∈ 𝓝 μ₀)
    (hbranch : ∀ k, Bifurcation.IsSolutionBranchOn (G k)
      (fun μ ↦ (Γ k μ, prevStage (fun j ↦ Γ j μ) k)) S)
    (hG : ∀ k, DifferentiableAt ℝ (G k) (μ₀, (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k)))
    (hJ : ∀ k, DifferentiableAt ℝ (J k) (μ₀, Γ k μ₀))
    (hΓ : ∀ k, HasDerivAt (Γ k) (Γ' k) μ₀)
    (hspatial_G : ∀ k dX dX_prev,
      spatialFDeriv (𝕜 := ℝ) (G k) (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k) μ₀ (dX, dX_prev) =
        dX.vec + A_sub k.val *ᵥ dX_prev.vec)
    (hspatial_J : ∀ k dX,
      spatialFDeriv (𝕜 := ℝ) (J k) (Γ k μ₀) μ₀ dX = dotProduct (gradX k).vec dX.vec)
    (hlam : ∀ k, IsRowKroneckerAdjoint (Q k *ᵥ y k) (P k) (gradX k) (lam k)) :
    let rhs : Fin N → (n × m → ℝ) :=
      fun k ↦ (Matrix.rowVecKronecker (Q k *ᵥ y k) (P k))ᵀ *ᵥ lam k
    let ψ := AdjointSensitivity.adjointSweepBackward N A_sub rhs
    AdjointSensitivity.blockVecMulVec N
        (AdjointSensitivity.blockTransposeVec N (Matrix.blockBidiag N A_sub)) ψ = rhs ∧
      AdjointSensitivity.blockVecMulVec N (Matrix.blockBidiag N A_sub) (fun k ↦ (Γ' k).vec) =
        (fun k ↦ -timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k)) ∧
      HasDerivAt (fun μ ↦ ∑ k : Fin N, J k (μ, Γ k μ))
        (∑ k : Fin N, timeFDeriv (J k) μ₀ (Γ k μ₀) +
          ∑ k : Fin N,
            dotProduct (ψ k) (timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k)))
        μ₀ := by
  intro rhs ψ
  have hψ_sol :
      AdjointSensitivity.blockVecMulVec N
          (AdjointSensitivity.blockTransposeVec N (Matrix.blockBidiag N A_sub)) ψ = rhs :=
    (AdjointSensitivity.blockVecMulVec_transpose_blockBidiag_eq_iff N A_sub ψ rhs).mpr rfl
  have hfwd :
      AdjointSensitivity.blockVecMulVec N (Matrix.blockBidiag N A_sub) (fun k ↦ (Γ' k).vec) =
        fun k ↦ -timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k) := by
    ext k ij
    have hpair_deriv : HasDerivAt (fun μ ↦ (Γ k μ, prevStage (fun j ↦ Γ j μ) k))
        (Γ' k, prevStage Γ' k) μ₀ :=
      (hΓ k).prodMk (hasDerivAt_prevStage hΓ k)
    have hcompG := TauCeti.hasDerivAt_comp_prodMk (hG k) hpair_deriv
    have hevG : ∀ᶠ μ in 𝓝 μ₀, G k (μ, (Γ k μ, prevStage (fun j ↦ Γ j μ) k)) = 0 :=
      (hbranch k).eventually_eq_zero hS
    have hzeroG : HasDerivAt (fun μ ↦ G k (μ, (Γ k μ, prevStage (fun j ↦ Γ j μ) k)))
        (0 : n × m → ℝ) μ₀ :=
      (hasDerivAt_const μ₀ (0 : n × m → ℝ)).congr_of_eventuallyEq hevG
    have hsumG := hcompG.unique hzeroG
    rw [hspatial_G k (Γ' k) (prevStage Γ' k)] at hsumG
    rw [blockVecMulVec_blockBidiag_eq A_sub Γ' k]
    exact congr_fun (eq_neg_of_add_eq_zero_right hsumG) ij
  have hJ_sum : HasDerivAt (fun μ ↦ ∑ k : Fin N, J k (μ, Γ k μ))
      (∑ k : Fin N, (timeFDeriv (J k) μ₀ (Γ k μ₀) + dotProduct (gradX k).vec (Γ' k).vec)) μ₀ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk := TauCeti.hasDerivAt_comp_prodMk (hJ k) (hΓ k)
    rwa [hspatial_J k (Γ' k)] at hk
  have hpair_sum :
      ∑ k : Fin N, dotProduct (gradX k).vec (Γ' k).vec =
        ∑ k : Fin N,
          dotProduct (ψ k) (timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k)) := by
    calc
      ∑ k : Fin N, dotProduct (gradX k).vec (Γ' k).vec
        = ∑ k : Fin N, dotProduct (-(rhs k)) (Γ' k).vec := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := (isRowKroneckerAdjoint_iff _ _ _ _).mp (hlam k)
            change dotProduct (gradX k).vec (Γ' k).vec = dotProduct (-rhs k) (Γ' k).vec
            rw [show rhs k = (Matrix.rowVecKronecker (Q k *ᵥ y k) (P k))ᵀ *ᵥ lam k from rfl,
              hk, neg_neg]
      _ = -(∑ k : Fin N, dotProduct (rhs k) (Γ' k).vec) := by
            simp only [neg_dotProduct, Finset.sum_neg_distrib]
      _ = -(∑ k : Fin N, dotProduct
            (AdjointSensitivity.blockVecMulVec N
              (AdjointSensitivity.blockTransposeVec N (Matrix.blockBidiag N A_sub)) ψ k)
            (Γ' k).vec) := by
            rw [hψ_sol]
      _ = -(∑ k : Fin N, dotProduct (ψ k)
            (AdjointSensitivity.blockVecMulVec N (Matrix.blockBidiag N A_sub)
              (fun j ↦ (Γ' j).vec) k)) := by
            rw [sum_dotProduct_blockVecMulVec_transpose]
      _ = -(∑ k : Fin N, dotProduct (ψ k)
            (-timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k))) := by
            rw [hfwd]
      _ = ∑ k : Fin N,
            dotProduct (ψ k) (timeFDeriv (G k) μ₀ (Γ k μ₀, prevStage (fun j ↦ Γ j μ₀) k)) := by
            simp only [dotProduct_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_add_distrib, hpair_sum] at hJ_sum
  exact ⟨hψ_sol, hfwd, hJ_sum⟩

end BlockBidiagonalBridges

end PaperLib.AdjointSensitivity

/-! ### 4. Shallow-Water ($\gamma = 2$) Sonic Branch and Flux-Jacobian Identities -/

namespace PaperLib.PDE.ShallowWater

section ShallowWaterJacobianCalculus

open _root_.PDE.ShallowWater

private lemma hasDerivAt_matrix_of_entries {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {μ₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun μ ↦ A μ i j) (A' i j) μ₀) :
    HasDerivAt A A' μ₀ := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  let ofCLM : (m → n → ℝ) →L[ℝ] Matrix m n ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id }
  have hpi : HasDerivAt (fun μ i j ↦ A μ i j) (fun i j ↦ A' i j) μ₀ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  exact ofCLM.hasFDerivAt.comp_hasDerivAt μ₀ hpi

/-- Determinant of `PDE.ShallowWater.swFluxJacobian g ![ρ, u]`:
`(swFluxJacobian g ![ρ, u]).det = u ^ 2 - g * ρ`. -/
theorem det_swFluxJacobian (g ρ u : ℝ) :
    (swFluxJacobian g ![ρ, u]).det = u ^ 2 - g * ρ := by
  rw [Matrix.det_fin_two]
  simp only [swFluxJacobian_zero_zero, swFluxJacobian_one_one, swFluxJacobian_zero_one,
    swFluxJacobian_one_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Trace of `PDE.ShallowWater.swFluxJacobian g ![ρ, u]`:
`(swFluxJacobian g ![ρ, u]).trace = 2 * u`. -/
theorem trace_swFluxJacobian (g ρ u : ℝ) :
    (swFluxJacobian g ![ρ, u]).trace = 2 * u := by
  rw [Matrix.trace_fin_two]
  simp only [swFluxJacobian_zero_zero, swFluxJacobian_one_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, zero_add]

/-- Derivative of `s ↦ PDE.ShallowWater.swFluxJacobian g ![ρ s, u s]` along differentiable scalar
curves `ρ, u : ℝ → ℝ`. -/
theorem hasDerivAt_swFluxJacobian (g : ℝ) {ρ u : ℝ → ℝ} {ρ' u' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ swFluxJacobian g ![ρ s, u s])
      (Matrix.of ![![0, 0], ![g * ρ' - 2 * u t * u', 2 * u']]) t := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [swFluxJacobian_def] using hasDerivAt_const t (0 : ℝ)
  · simpa [swFluxJacobian_def] using hasDerivAt_const t (1 : ℝ)
  · have hsq : HasDerivAt (fun s ↦ u s ^ 2) (2 * u t * u') t := by
      have hp := hu.pow 2
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simpa [swFluxJacobian_def] using (hρ.const_mul g).fun_sub hsq
  · simpa [swFluxJacobian_def] using hu.const_mul 2

end ShallowWaterJacobianCalculus

end PaperLib.PDE.ShallowWater

namespace PaperLib.AdjointSensitivity

section ShallowWaterBranchIdentities

/-- Determinant of `PDE.ShallowWater.swFluxJacobian 1 ![ρ, u]` factors as the product of the
first and third characteristic speeds `charSpeedOne id ρ u * charSpeedThree id ρ u` for `0 ≤ ρ`.
-/
theorem swFluxJacobian_det_eq_charSpeed_prod {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) :
    (PDE.ShallowWater.swFluxJacobian 1 ![ρ, u]).det =
      ConservationLaw.charSpeedOne id ρ u * ConservationLaw.charSpeedThree id ρ u := by
  rw [PaperLib.PDE.ShallowWater.det_swFluxJacobian, one_mul, ConservationLaw.charSpeedOne_def,
    ConservationLaw.charSpeedThree_def]
  have hsq : ConservationLaw.soundSpeed id ρ ^ 2 = ρ :=
    ConservationLaw.sq_soundSpeed (P' := id) hρ
  nlinarith

/-- At the sonic state `u = soundSpeed id ρ` (`ρ > 0`), `![1, 0]` spans the right nullspace of
`PDE.ShallowWater.swFluxJacobian 1 ![ρ, soundSpeed id ρ]`. -/
theorem swFluxJacobian_sonic_nullspace {ρ : ℝ} (hρ : 0 < ρ) :
    PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ ![1, 0] = 0 ∧
      ∀ v : Fin 2 → ℝ,
        PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ v = 0 ↔
          v 1 = 0 := by
  have hsq : ConservationLaw.soundSpeed id ρ ^ 2 = ρ :=
    ConservationLaw.sq_soundSpeed (P' := id) hρ.le
  have hiff : ∀ v : Fin 2 → ℝ,
      PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ v = 0 ↔
        v 1 = 0 := by
    intro v
    constructor
    · intro hv
      have hv0 := congr_fun hv 0
      simpa [Matrix.mulVec, dotProduct] using hv0
    · intro hv1
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, hv1]
      · simp [Matrix.mulVec, dotProduct, hv1, hsq]
  exact ⟨(hiff ![1, 0]).mpr rfl, hiff⟩

/-- At the sonic state `u = soundSpeed id ρ` (`ρ ≥ 0`), `![1, 2 * soundSpeed id ρ]` is a right
eigenvector of `PDE.ShallowWater.swFluxJacobian 1 ![ρ, soundSpeed id ρ]` with eigenvalue
`charSpeedThree id ρ (soundSpeed id ρ)`. -/
theorem swFluxJacobian_sonic_threeMode {ρ : ℝ} (hρ : 0 ≤ ρ) :
    PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ
        ![1, 2 * ConservationLaw.soundSpeed id ρ] =
      ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ) •
        ![1, 2 * ConservationLaw.soundSpeed id ρ] := by
  have hsq : ConservationLaw.soundSpeed id ρ ^ 2 = ρ :=
    ConservationLaw.sq_soundSpeed (P' := id) hρ
  have h0 : (PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ
        ![1, 2 * ConservationLaw.soundSpeed id ρ]) 0 =
      (ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ) •
        ![1, 2 * ConservationLaw.soundSpeed id ρ]) 0 := by
    simp [Matrix.mulVec, dotProduct, ConservationLaw.charSpeedThree_def]
    ring
  have h1 : (PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] *ᵥ
        ![1, 2 * ConservationLaw.soundSpeed id ρ]) 1 =
      (ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ) •
        ![1, 2 * ConservationLaw.soundSpeed id ρ]) 1 := by
    simp only [Matrix.mulVec, dotProduct, PDE.ShallowWater.swFluxJacobian_one_zero,
      PDE.ShallowWater.swFluxJacobian_one_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Pi.smul_apply, smul_eq_mul,
      ConservationLaw.charSpeedThree_def]
    nlinarith [hsq]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Sonic shallow-water flux-Jacobian branch
`ρ ↦ PDE.ShallowWater.swFluxJacobian 1 ![ρ, soundSpeed id ρ]`. -/
noncomputable def shallowWaterSonicBranch (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ]

/-- Definitional unfolding of `shallowWaterSonicBranch`. -/
lemma shallowWaterSonicBranch_def (ρ : ℝ) :
    shallowWaterSonicBranch ρ =
      PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] := by
  rfl

/-- Evaluation of `shallowWaterSonicBranch`. -/
@[simp, grind =] lemma shallowWaterSonicBranch_apply (ρ : ℝ) (i j : Fin 2) :
    shallowWaterSonicBranch ρ i j =
      PDE.ShallowWater.swFluxJacobian 1 ![ρ, ConservationLaw.soundSpeed id ρ] i j := by rfl

/-- Matrix-vector residual `(ρ, X) ↦ X *ᵥ ![1, 1] - ![1, 2 * soundSpeed id ρ]` vanishing
identically along the $\gamma = 2$ sonic branch for `ρ > 0`. -/
noncomputable def shallowWaterSonicResidual (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  p.2 *ᵥ ![1, 1] - ![1, 2 * ConservationLaw.soundSpeed id p.1]

/-- Definitional unfolding of `shallowWaterSonicResidual`. -/
lemma shallowWaterSonicResidual_def (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ) :
    shallowWaterSonicResidual p =
      p.2 *ᵥ ![1, 1] - ![1, 2 * ConservationLaw.soundSpeed id p.1] := by rfl

/-- Evaluation of `shallowWaterSonicResidual`. -/
@[simp, grind =] lemma shallowWaterSonicResidual_apply (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 2) :
    shallowWaterSonicResidual p i =
      (p.2 *ᵥ ![1, 1] - ![1, 2 * ConservationLaw.soundSpeed id p.1]) i := by rfl

/-- Derivative of `s ↦ shallowWaterSonicBranch (ρ s)` along any differentiable positive density
curve `ρ : ℝ → ℝ` with `0 < ρ t`. -/
theorem hasDerivAt_shallowWaterSonicBranch_comp {ρ : ℝ → ℝ} {ρ' t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hρ_pos : 0 < ρ t) :
    HasDerivAt (fun s ↦ shallowWaterSonicBranch (ρ s))
      (Matrix.of ![![0, 0], ![0, ρ' / Real.sqrt (ρ t)]]) t := by
  have hsqrt_pos : 0 < Real.sqrt (ρ t) := Real.sqrt_pos.mpr hρ_pos
  have hsqrt_ne : Real.sqrt (ρ t) ≠ 0 := hsqrt_pos.ne'
  have hcomp : HasDerivAt (fun s ↦ Real.sqrt (ρ s)) (1 / (2 * Real.sqrt (ρ t)) * ρ') t :=
    (Real.hasDerivAt_sqrt hρ_pos.ne').comp t hρ
  have hu : HasDerivAt
      (fun s ↦ ConservationLaw.soundSpeed id (ρ s))
      (1 / (2 * Real.sqrt (ρ t)) * ρ') t := by
    simpa only [ConservationLaw.soundSpeed_def, id_eq] using hcomp
  refine (PaperLib.PDE.ShallowWater.hasDerivAt_swFluxJacobian 1 hρ hu).congr_deriv ?_
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp [ConservationLaw.soundSpeed_def]
    field_simp [hsqrt_ne]
    ring
  · simp
    field_simp [hsqrt_ne]

private lemma hasDerivAt_shallowWaterSonicBranch_one :
    HasDerivAt shallowWaterSonicBranch (Matrix.of ![![0, 0], ![0, 1]]) (1 : ℝ) := by
  simpa using hasDerivAt_shallowWaterSonicBranch_comp (hasDerivAt_id (1 : ℝ)) one_pos

private lemma hasFDerivAt_shallowWaterSonicResidual_one :
    HasFDerivAt shallowWaterSonicResidual
      ((AdjointSensitivity.mulVecRightCLM (Fin 2) (Fin 2) ![1, 1]).comp
          (ContinuousLinearMap.snd ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ)) -
        ((1 : ℝ →L[ℝ] ℝ).smulRight ![0, 1]).comp
          (ContinuousLinearMap.fst ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
      ((1 : ℝ), shallowWaterSonicBranch 1) := by
  have hlin : HasFDerivAt (fun p : ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 *ᵥ ![1, 1])
      ((AdjointSensitivity.mulVecRightCLM (Fin 2) (Fin 2) ![1, 1]).comp
        (ContinuousLinearMap.snd ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
      ((1 : ℝ), shallowWaterSonicBranch 1) :=
    ((AdjointSensitivity.mulVecRightCLM (Fin 2) (Fin 2) ![1, 1]).comp
      (ContinuousLinearMap.snd ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ))).hasFDerivAt
  have hfst : HasFDerivAt
      (fun p : ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ (![1, 2 * Real.sqrt p.1] : Fin 2 → ℝ))
      (((1 : ℝ →L[ℝ] ℝ).smulRight ![0, 1]).comp
        (ContinuousLinearMap.fst ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
      ((1 : ℝ), shallowWaterSonicBranch 1) := by
    have h1_deriv : HasDerivAt (fun ρ : ℝ ↦ 2 * Real.sqrt ρ) 1
        (Prod.fst ((1 : ℝ), shallowWaterSonicBranch 1)) :=
      ((Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul 2).congr_deriv (by norm_num)
    have hfst_map :
        HasFDerivAt (Prod.fst : ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ)
          (ContinuousLinearMap.fst ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ))
          ((1 : ℝ), shallowWaterSonicBranch 1) :=
      hasFDerivAt_fst
    have h1' : HasFDerivAt (fun p : ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦ 2 * Real.sqrt p.1)
        (ContinuousLinearMap.fst ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ))
        ((1 : ℝ), shallowWaterSonicBranch 1) := by
      convert h1_deriv.comp_hasFDerivAt ((1 : ℝ), shallowWaterSonicBranch 1)
        (by convert hfst_map <;> rfl) using 1 <;> (try simp) <;> rfl
    have hsmul := (hasFDerivAt_const (![1, 0] : Fin 2 → ℝ)
      ((1 : ℝ), shallowWaterSonicBranch 1)).fun_add (h1'.smul_const (![0, 1] : Fin 2 → ℝ))
    refine (hsmul.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    · apply ContinuousLinearMap.ext
      rintro ⟨dt, dX⟩
      ext i
      erw [zero_add]
      rfl
    · ext i
      fin_cases i <;> simp
  have hsub := hlin.fun_sub hfst
  exact hsub.congr_fderiv (by
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dX⟩
    ext i
    rfl)

/-- **Positive $\gamma = 2$ Shallow-Water Sonic Branch & Kronecker Adjoint Pairing Witness**:
verifies the pressure law `CompressibleEuler.isenPressure (1 / 2) 2` with derivative `id` on
`(0, ∞)`, the sonic branch `shallowWaterSonicBranch` solving `shallowWaterSonicResidual` in
`Bifurcation.IsSolutionBranchOn` and `Bifurcation.solutionSet` on `(0, ∞)`,
`charSpeedOne id ρ (soundSpeed id ρ) = 0 < charSpeedThree id ρ (soundSpeed id ρ)`, the explicit
tangent `Matrix.of ![![0, 0], ![0, 1]]` at `ρ = 1`, the row-Kronecker implicit tangent equation,
and a nonzero `PaperLib.Matrix.rowVecKronecker_adjointTranspose_pairing`. -/
private theorem isentropicGammaTwo_sonicBranch_witness :
    (∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (CompressibleEuler.isenPressure (1 / 2) 2) (id ρ) ρ) ∧
    Bifurcation.IsSolutionBranchOn shallowWaterSonicResidual shallowWaterSonicBranch (Set.Ioi 0) ∧
    (∀ ρ ∈ Set.Ioi (0 : ℝ),
      (ρ, shallowWaterSonicBranch ρ) ∈ Bifurcation.solutionSet shallowWaterSonicResidual ∧
      ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) = 0 ∧
      ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) <
        ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ)) ∧
    HasDerivAt shallowWaterSonicBranch (Matrix.of ![![0, 0], ![0, 1]]) 1 ∧
    Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec =
      -timeFDeriv shallowWaterSonicResidual 1 (shallowWaterSonicBranch 1) ∧
    (dotProduct ![0, 1]
        (Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec) =
      dotProduct
        ((Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
          (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *ᵥ ![0, 1])
        (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec ∧
      dotProduct
        ((Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
          (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *ᵥ ![0, 1])
        (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec =
      dotProduct ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ![0, 1])
        ((Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])) ∧
      dotProduct ![0, 1]
        (Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec) ≠ 0) := by
  have hP : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (CompressibleEuler.isenPressure (1 / 2) 2) (id ρ) ρ := by
    intro ρ hρ
    have hd := CompressibleEuler.hasDerivAt_isenPressure (C := (1 / 2 : ℝ)) (γ := 2) hρ
    refine hd.congr_deriv ?_
    rw [CompressibleEuler.isenSoundSpeedSq_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    simp [id_eq]
  have hbranch :
      Bifurcation.IsSolutionBranchOn shallowWaterSonicResidual shallowWaterSonicBranch
        (Set.Ioi 0) := by
    intro ρ hρ
    have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt (Set.mem_Ioi.mp hρ).le
    ext i
    fin_cases i <;>
      simp [ConservationLaw.soundSpeed_def, Matrix.mulVec, dotProduct, hsq]
  have hIoi : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (ρ, shallowWaterSonicBranch ρ) ∈ Bifurcation.solutionSet shallowWaterSonicResidual ∧
      ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) = 0 ∧
      ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) <
        ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ) := by
    intro ρ hρ
    have hmem : (ρ, shallowWaterSonicBranch ρ) ∈
        Bifurcation.solutionSet shallowWaterSonicResidual :=
      Bifurcation.mem_solutionSet_iff.mpr (hbranch ρ hρ)
    have h1 : ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) = 0 := by
      simp [ConservationLaw.charSpeedOne_def]
    have hlt : ConservationLaw.charSpeedOne id ρ (ConservationLaw.soundSpeed id ρ) <
        ConservationLaw.charSpeedThree id ρ (ConservationLaw.soundSpeed id ρ) :=
      ConservationLaw.charSpeedOne_lt_charSpeedThree hρ
    exact ⟨hmem, h1, hlt⟩
  have hF_deriv := hasFDerivAt_shallowWaterSonicResidual_one
  have hF_diff :
      DifferentiableAt ℝ shallowWaterSonicResidual ((1 : ℝ), shallowWaterSonicBranch 1) := by
    convert hF_deriv.differentiableAt
  have hspatial : ∀ dX : Matrix (Fin 2) (Fin 2) ℝ,
      spatialFDeriv (𝕜 := ℝ) shallowWaterSonicResidual (shallowWaterSonicBranch 1) 1 dX =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * dX * (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 1] := by
    intro dX
    let L_sw : ℝ × Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
      (AdjointSensitivity.mulVecRightCLM (Fin 2) (Fin 2) ![1, 1]).comp
          (ContinuousLinearMap.snd ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ)) -
        ((1 : ℝ →L[ℝ] ℝ).smulRight ![0, 1]).comp
          (ContinuousLinearMap.fst ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    have hval : L_sw ((0 : ℝ), dX) =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * dX * (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 1] := by
      simp [L_sw, ContinuousLinearMap.smulRight_apply]
    erw [spatialFDeriv_apply, hF_deriv.fderiv]
    exact hval
  have htan := rowVecKronecker_branchTangent_implicit_eq (Ioi_mem_nhds one_pos) hbranch
    hF_diff (by convert hasDerivAt_shallowWaterSonicBranch_one) hspatial
  have hpair := PaperLib.Matrix.rowVecKronecker_adjointTranspose_pairing ![0, 1]
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)
  have hnz : dotProduct ![0, 1]
      (Matrix.rowVecKronecker ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1])
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).vec) ≠ 0 := by
    rw [hpair.2.2]
    norm_num [Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  exact ⟨hP, hbranch, hIoi, hasDerivAt_shallowWaterSonicBranch_one, htan, hpair.1, hpair.2.1, hnz⟩

/-- **Negative Subsonic Non-Branch and Non-Adjoint Witness**:
verifies that the subsonic state `(1, PDE.ShallowWater.swFluxJacobian 1 ![1, 0])` does not lie
in `Bifurcation.solutionSet shallowWaterSonicResidual`, has nonvanishing determinant `-1 ≠ 0`, and
exhibits an explicit vector failing `IsRowKroneckerAdjoint`. -/
private theorem isentropicGammaTwo_subsonicNonBranch_witness :
    (1, PDE.ShallowWater.swFluxJacobian 1 ![1, 0]) ∉
        Bifurcation.solutionSet shallowWaterSonicResidual ∧
    (PDE.ShallowWater.swFluxJacobian 1 ![1, 0]).det = -1 ∧
    (PDE.ShallowWater.swFluxJacobian 1 ![1, 0]).det ≠ 0 ∧
    ∃ (u : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
        (gradX : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      ¬ IsRowKroneckerAdjoint u P gradX lam := by
  have hnotmem :
      (1, PDE.ShallowWater.swFluxJacobian 1 ![1, 0]) ∉
        Bifurcation.solutionSet shallowWaterSonicResidual := by
    rw [Bifurcation.mem_solutionSet_iff]
    intro hzero
    have h1 := congr_fun hzero 1
    simp [ConservationLaw.soundSpeed_def, Matrix.mulVec, dotProduct] at h1
    norm_num at h1
  have hdet : (PDE.ShallowWater.swFluxJacobian 1 ![1, 0]).det = -1 := by
    rw [PaperLib.PDE.ShallowWater.det_swFluxJacobian]
    norm_num
  have hdet_ne : (PDE.ShallowWater.swFluxJacobian 1 ![1, 0]).det ≠ 0 := by
    rw [hdet]
    norm_num
  have hnonadj :
      ¬ IsRowKroneckerAdjoint ![1, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.of ![![0, 0], ![1, 1]]) ![1, 0] := by
    rw [isRowKroneckerAdjoint_iff_vecMulVec]
    intro heq
    have h11 := congr_fun (congr_fun heq 1) 1
    simp [Matrix.vecMulVec_apply, Matrix.transpose_one, Matrix.one_mulVec] at h11
  exact ⟨hnotmem, hdet, hdet_ne, ![1, 1], 1, Matrix.of ![![0, 0], ![1, 1]], ![1, 0], hnonadj⟩

end ShallowWaterBranchIdentities

end PaperLib.AdjointSensitivity
