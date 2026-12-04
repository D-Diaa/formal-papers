/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AugmentedKrylov.ObliqueProjection

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Two-Space Augmented Petrov–Galerkin Decoupling and Extended Arnoldi Relation

Reusable matrix and Euclidean framework for two-space augmented and deflated Petrov–Galerkin
linear solvers over finite index sets `I`, `J`, and `K`:

1. **Block LU elimination and Schur complement**: coupled `(K ⊕ J) × (K ⊕ J)` Petrov–Galerkin
   block matrix `Matrix.coupledPetrovGalerkinMat`, decoupling matrix
   `Matrix.augDecouplingMat`, oblique deflation projector `Matrix.augDeflationProj`, deflated
   operator `Matrix.augDeflatedMat`, Schur complement `Matrix.augSchurMat`, unit
   lower-block-triangular Gauss factor `Matrix.augBlockElimMat`, exact block LU factorization,
   and invertibility equivalence.
2. **Coupled-versus-decoupled Petrov–Galerkin equivalences**: projected initial residual
   `Matrix.augProjResidual`, initial shift `Matrix.augInitGuess`, step-two correction
   `Matrix.augStepTwoCorr`, full augmented iterate `Matrix.augFullIterate`, exact residual
   identities, equivalences between the coupled Petrov–Galerkin problem on `range U ⊔ range V`
   against `range Utilde ⊔ range Vtilde`, the Schur-complement system, the projected step-one
   problem, and the unprojected step-one problem, and unique solvability when `Utildeᴴ * A * U`
   and `Matrix.augSchurMat` are units.
3. **Extended projected Arnoldi relation**: the extended Arnoldi identity
   `A * V = (A * U) * B + Vext * Hbar` and residual update for rectangular Arnoldi
   decompositions of `Matrix.augDeflatedMat`.

## Main definitions

- `Matrix.coupledPetrovGalerkinMat`: coupled `(K ⊕ J) × (K ⊕ J)` Petrov–Galerkin block matrix.
- `Matrix.augDecouplingMat`: augmentation decoupling matrix
  `(Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V)`.
- `Matrix.augDeflationProj`: oblique deflation projector `obliqueProjMat (A * U) Utilde`.
- `Matrix.augDeflatedMat`: deflated operator `(1 - augDeflationProj A U Utilde) * A`.
- `Matrix.augSchurMat`: Schur complement `Vtildeᴴ * augDeflatedMat A U Utilde * V`.
- `Matrix.augBlockElimMat`: unit lower-block-triangular elimination matrix.
- `Matrix.augProjResidual`: projected residual `(1 - augDeflationProj A U Utilde) * r₀`.
- `Matrix.augInitGuess`: pre-projected initial guess
  `x₀ + U * (Utildeᴴ * A * U)⁻¹ * Utildeᴴ * r₀`.
- `Matrix.augStepTwoCorr`: step-two augmentation correction
  `(Utildeᴴ * A * U)⁻¹ * Utildeᴴ * r₀ - augDecouplingMat A U Utilde V * y`.
- `Matrix.augFullIterate`: full augmented iterate `x₀ + U * z(y) + V * y`.

## Main results

- `Matrix.augBlockElimMat_mul_coupledPetrovGalerkinMat`,
  `Matrix.isUnit_coupledPetrovGalerkinMat_iff`: block LU factorization and invertibility
  equivalence between `Matrix.coupledPetrovGalerkinMat` and `Matrix.augSchurMat`.
- `Matrix.augFullIterate_eq_augInitGuess_add`, `Matrix.linearResidual_augInitGuess`,
  `Matrix.linearResidual_augFullIterate`: affine-shift and linear-residual identities.
- `Matrix.isPetrovGalerkinSol_sup_iff_coupled`,
  `Matrix.isPetrovGalerkinSol_sup_iff_decoupled`,
  `Matrix.isPetrovGalerkinSol_sup_iff_projected`,
  `Matrix.isPetrovGalerkinSol_sup_iff_unprojected`,
  `Matrix.isPetrovGalerkinSol_sup_iff_unprojected_add`,
  `Matrix.existsUnique_isPetrovGalerkinSol_sup_of_isUnit`: coupled, Schur-decoupled, projected,
  and unprojected Petrov–Galerkin equivalences and unique solvability.
- `Matrix.IsRectArnoldi.aug_mul_firstCols_eq`,
  `Matrix.IsRectArnoldi.linearResidual_augFullIterate_eq_of_isRectArnoldi`: extended projected
  Arnoldi relation and residual update.

## References

- M. L. Parks, E. de Sturler, G. Mackey, D. D. Johnson, and S. Maiti, *Recycling Krylov Subspaces
  for Sequences of Linear Systems*, SIAM J. Sci. Comput. **28** (2006), no. 5, 1651–1674,
  `doi:10.1137/040607277`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  `doi:10.1137/1.9780898718003`, ISBN `978-0-89871-534-7`.
- G. W. Stewart, *On the Numerical Analysis of Oblique Projectors*, SIAM J. Matrix Anal. Appl.
  **32** (2011), no. 1, 309–348, `doi:10.1137/100792093`.
- J. Liesen and Z. Strakos, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2012, `doi:10.1093/acprof:oso/9780199655410.001.0001`.

## Tags

numerical linear algebra, Krylov subspace methods, augmented Petrov-Galerkin, deflation,
Schur complement, oblique projection, extended Arnoldi
-/

public section

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### 1. Block Petrov–Galerkin matrix, deflation projector, and block LU factorization -/

section AlgebraicDecoupling

variable {I J K R : Type*} [CommRing R] [StarRing R]

section CoupledMatrixDefs

/-- The coupled `(K ⊕ J) × (K ⊕ J)` Petrov–Galerkin block matrix
`[[Utildeᴴ * A * U, Utildeᴴ * A * V], [Vtildeᴴ * A * U, Vtildeᴴ * A * V]]`. -/
@[expose] def coupledPetrovGalerkinMat [Fintype I] (A : Matrix I I R) (U : Matrix I K R)
    (V : Matrix I J R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    Matrix (K ⊕ J) (K ⊕ J) R :=
  Matrix.fromBlocks (Utildeᴴ * A * U) (Utildeᴴ * A * V) (Vtildeᴴ * A * U) (Vtildeᴴ * A * V)

/-- Definitional expansion of `Matrix.coupledPetrovGalerkinMat`. -/
theorem coupledPetrovGalerkinMat_def [Fintype I] (A : Matrix I I R) (U : Matrix I K R)
    (V : Matrix I J R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    coupledPetrovGalerkinMat A U V Utilde Vtilde =
      Matrix.fromBlocks (Utildeᴴ * A * U) (Utildeᴴ * A * V)
        (Vtildeᴴ * A * U) (Vtildeᴴ * A * V) := by rfl

/-- Zero simplification when `A = 0`. -/
@[simp, grind =] theorem coupledPetrovGalerkinMat_zero_left [Fintype I] (U : Matrix I K R)
    (V : Matrix I J R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    coupledPetrovGalerkinMat (0 : Matrix I I R) U V Utilde Vtilde = 0 := by
  simp [coupledPetrovGalerkinMat_def, Matrix.fromBlocks_zero]

end CoupledMatrixDefs

section AugDecouplingDefs

variable [Fintype I] [Fintype K] [DecidableEq K]

/-- The augmentation decoupling matrix `B = (Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V)`. -/
@[expose] noncomputable def augDecouplingMat (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (V : Matrix I J R) : Matrix K J R :=
  (Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V)

/-- Definitional expansion of `Matrix.augDecouplingMat`. -/
theorem augDecouplingMat_def (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (V : Matrix I J R) :
    augDecouplingMat A U Utilde V = (Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V) := by rfl

/-- Zero simplification when `V = 0`. -/
@[simp, grind =] theorem augDecouplingMat_zero_right (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) :
    augDecouplingMat A U Utilde (0 : Matrix I J R) = 0 := by
  simp [augDecouplingMat_def]

/-- The oblique deflation projector `Φ_{A U, Utilde} = obliqueProjMat (A * U) Utilde`. -/
@[expose] noncomputable def augDeflationProj (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) : Matrix I I R :=
  obliqueProjMat (A * U) Utilde

/-- Definitional expansion of `Matrix.augDeflationProj`. -/
theorem augDeflationProj_def (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) :
    augDeflationProj A U Utilde = obliqueProjMat (A * U) Utilde := by rfl

/-- Zero simplification when `U = 0`. -/
@[simp, grind =] theorem augDeflationProj_zero_mid (A : Matrix I I R) (Utilde : Matrix I K R) :
    augDeflationProj A (0 : Matrix I K R) Utilde = 0 := by
  simp [augDeflationProj_def]

/-- Zero simplification when `Utilde = 0`. -/
@[simp, grind =] theorem augDeflationProj_zero_right (A : Matrix I I R) (U : Matrix I K R) :
    augDeflationProj A U (0 : Matrix I K R) = 0 := by
  simp [augDeflationProj_def]

/-- The deflated operator `A_proj = (1 - augDeflationProj A U Utilde) * A`. -/
@[expose] noncomputable def augDeflatedMat [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) : Matrix I I R :=
  (1 - augDeflationProj A U Utilde) * A

/-- Definitional expansion of `Matrix.augDeflatedMat`. -/
theorem augDeflatedMat_def [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) :
    augDeflatedMat A U Utilde = (1 - augDeflationProj A U Utilde) * A := by rfl

/-- Zero simplification when `A = 0`. -/
@[simp, grind =] theorem augDeflatedMat_zero_left [DecidableEq I]
    (U : Matrix I K R) (Utilde : Matrix I K R) :
    augDeflatedMat (0 : Matrix I I R) U Utilde = 0 := by
  simp [augDeflatedMat_def]

/-- Simplification of `augDeflatedMat` when `U = 0`. -/
@[simp, grind =] theorem augDeflatedMat_zero_mid [DecidableEq I]
    (A : Matrix I I R) (Utilde : Matrix I K R) :
    augDeflatedMat A (0 : Matrix I K R) Utilde = A := by
  simp [augDeflatedMat_def]

/-- Simplification of `augDeflatedMat` when `Utilde = 0`. -/
@[simp, grind =] theorem augDeflatedMat_zero_right [DecidableEq I]
    (A : Matrix I I R) (U : Matrix I K R) :
    augDeflatedMat A U (0 : Matrix I K R) = A := by
  simp [augDeflatedMat_def]

/-- Expanding `augDeflatedMat A U Utilde * V` in terms of `A`, `U`, and `augDecouplingMat`. -/
theorem augDeflatedMat_mul [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (V : Matrix I J R) :
    augDeflatedMat A U Utilde * V = A * V - (A * U) * augDecouplingMat A U Utilde V := by
  rw [augDeflatedMat_def, augDeflationProj_def, obliqueProjMat_def, augDecouplingMat_def,
    Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- The Schur complement `S = Vtildeᴴ * augDeflatedMat A U Utilde * V` of the coupled
Petrov–Galerkin matrix. -/
@[expose] noncomputable def augSchurMat [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R)
    (V : Matrix I J R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) : Matrix J J R :=
  Vtildeᴴ * augDeflatedMat A U Utilde * V

/-- Definitional expansion of `Matrix.augSchurMat`. -/
theorem augSchurMat_def [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R) (V : Matrix I J R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    augSchurMat A U V Utilde Vtilde = Vtildeᴴ * augDeflatedMat A U Utilde * V := by rfl

/-- Zero simplification when `A = 0`. -/
@[simp, grind =] theorem augSchurMat_zero_left [DecidableEq I]
    (U : Matrix I K R) (V : Matrix I J R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    augSchurMat (0 : Matrix I I R) U V Utilde Vtilde = 0 := by
  simp [augSchurMat_def]

/-- Expanded Schur-complement formula:
`augSchurMat A U V Utilde Vtilde =
  Vtildeᴴ * A * V - (Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V)`. -/
theorem augSchurMat_eq_sub [DecidableEq I] (A : Matrix I I R) (U : Matrix I K R)
    (V : Matrix I J R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    augSchurMat A U V Utilde Vtilde =
      Vtildeᴴ * A * V - (Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹ * (Utildeᴴ * A * V) := by
  rw [augSchurMat_def, Matrix.mul_assoc, augDeflatedMat_mul, Matrix.mul_sub,
    augDecouplingMat_def]
  simp only [Matrix.mul_assoc]

/-- The lower-block-triangular Gauss elimination factor for the coupled Petrov–Galerkin system:
`[[1, 0], [-(Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹, 1]]`. -/
@[expose] noncomputable def augBlockElimMat [DecidableEq J] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) : Matrix (K ⊕ J) (K ⊕ J) R :=
  Matrix.fromBlocks 1 0 (-(Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹) 1

/-- Definitional expansion of `Matrix.augBlockElimMat`. -/
theorem augBlockElimMat_def [DecidableEq J] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    augBlockElimMat A U Utilde Vtilde =
      Matrix.fromBlocks 1 0 (-(Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹) 1 := by rfl

/-- Every `augBlockElimMat` has determinant `1`. -/
@[simp, grind =] theorem det_augBlockElimMat [Fintype J] [DecidableEq J] (A : Matrix I I R)
    (U : Matrix I K R) (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    (augBlockElimMat A U Utilde Vtilde).det = 1 := by
  rw [augBlockElimMat_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

/-- Every `augBlockElimMat` is unconditionally invertible. -/
theorem isUnit_augBlockElimMat [Fintype J] [DecidableEq J] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    IsUnit (augBlockElimMat A U Utilde Vtilde) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_augBlockElimMat]; exact isUnit_one)

/-- Explicit inverse of `augBlockElimMat`. -/
theorem inv_augBlockElimMat_mul [Fintype J] [DecidableEq J] (A : Matrix I I R) (U : Matrix I K R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R) :
    Matrix.fromBlocks 1 0 ((Vtildeᴴ * A * U) * (Utildeᴴ * A * U)⁻¹) 1 *
      augBlockElimMat A U Utilde Vtilde = 1 := by
  rw [augBlockElimMat_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, add_neg_cancel, Matrix.fromBlocks_one]

/-- **Block LU elimination of the coupled Petrov–Galerkin matrix**: when `IsUnit (Utildeᴴ * A * U)`,
left-multiplying `coupledPetrovGalerkinMat` by `augBlockElimMat` yields the upper-block-triangular
matrix `fromBlocks (Utildeᴴ * A * U) (Utildeᴴ * A * V) 0 (augSchurMat A U V Utilde Vtilde)`. -/
theorem augBlockElimMat_mul_coupledPetrovGalerkinMat [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I R) (U : Matrix I K R) (V : Matrix I J R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R)
    (hU : IsUnit (Utildeᴴ * A * U)) :
    augBlockElimMat A U Utilde Vtilde * coupledPetrovGalerkinMat A U V Utilde Vtilde =
      Matrix.fromBlocks (Utildeᴴ * A * U) (Utildeᴴ * A * V) 0
        (augSchurMat A U V Utilde Vtilde) := by
  have hdetU : IsUnit (Utildeᴴ * A * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [augBlockElimMat_def, coupledPetrovGalerkinMat_def, Matrix.fromBlocks_multiply,
    augSchurMat_eq_sub]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul]
  congr 1
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hdetU, Matrix.mul_one, neg_add_cancel]
  · rw [sub_eq_add_neg, add_comm]

/-- **Invertibility equivalence for the coupled Petrov–Galerkin matrix**: when
`IsUnit (Utildeᴴ * A * U)`, the coupled block matrix is invertible iff the Schur complement
`augSchurMat A U V Utilde Vtilde` is invertible. -/
theorem isUnit_coupledPetrovGalerkinMat_iff [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I R) (U : Matrix I K R) (V : Matrix I J R)
    (Utilde : Matrix I K R) (Vtilde : Matrix I J R)
    (hU : IsUnit (Utildeᴴ * A * U)) :
    IsUnit (coupledPetrovGalerkinMat A U V Utilde Vtilde) ↔
      IsUnit (augSchurMat A U V Utilde Vtilde) := by
  rcases isUnit_augBlockElimMat A U Utilde Vtilde with ⟨uL, huL⟩
  have hprod : IsUnit (coupledPetrovGalerkinMat A U V Utilde Vtilde) ↔
      IsUnit (augBlockElimMat A U Utilde Vtilde *
        coupledPetrovGalerkinMat A U V Utilde Vtilde) := by
    refine ⟨fun hM ↦ ⟨uL * hM.unit, by simp [huL]⟩, fun hLM ↦ ?_⟩
    have hEq : coupledPetrovGalerkinMat A U V Utilde Vtilde =
        (↑uL⁻¹ : Matrix (K ⊕ J) (K ⊕ J) R) *
          (augBlockElimMat A U Utilde Vtilde * coupledPetrovGalerkinMat A U V Utilde Vtilde) := by
      rw [← huL, ← Matrix.mul_assoc, uL.inv_mul, Matrix.one_mul]
    rw [hEq]
    exact ⟨uL⁻¹ * hLM.unit, by simp⟩
  rw [hprod, augBlockElimMat_mul_coupledPetrovGalerkinMat A U V Utilde Vtilde hU,
    Matrix.isUnit_fromBlocks_zero₂₁, and_iff_right hU]

end AugDecouplingDefs

end AlgebraicDecoupling

/-! ### 2. Euclidean augmented iterates and coupled-vs-decoupled Petrov–Galerkin equivalence -/

section EuclideanHelpers

private lemma toEuclideanLin_mul_inv_self {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {M : Matrix m m 𝕜} (hM : IsUnit M) (w : EuclideanSpace 𝕜 m) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin w) = w := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv M hdet,
    toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_inv_mul_self {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {M : Matrix m m 𝕜} (hM : IsUnit M) (w : EuclideanSpace 𝕜 m) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin w) = w := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul M hdet,
    toLpLin_one, LinearMap.id_apply]

end EuclideanHelpers

section EuclideanDecoupling

variable {I J K 𝕜 : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [RCLike 𝕜]

/-- The projected residual `r_hat = (1 - augDeflationProj A U Utilde) * r₀`. -/
@[expose] noncomputable def augProjResidual (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) (r₀ : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  (1 - augDeflationProj A U Utilde).toEuclideanLin r₀

/-- Definitional expansion of `Matrix.augProjResidual`. -/
theorem augProjResidual_def (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    augProjResidual A U Utilde r₀ = (1 - augDeflationProj A U Utilde).toEuclideanLin r₀ := by rfl

/-- Zero simplification of `Matrix.augProjResidual` at `r₀ = 0`. -/
@[simp, grind =] theorem augProjResidual_zero (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) :
    augProjResidual A U Utilde 0 = 0 := by
  simp [augProjResidual_def]

/-- The pre-projected initial guess `x_hat = x₀ + U (Utildeᴴ A U)⁻¹ Utildeᴴ r₀`. -/
@[expose] noncomputable def augInitGuess (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) (r₀ x₀ : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  x₀ + (U * (Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀

/-- Definitional expansion of `Matrix.augInitGuess`. -/
theorem augInitGuess_def (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) (r₀ x₀ : EuclideanSpace 𝕜 I) :
    augInitGuess A U Utilde r₀ x₀ =
      x₀ + (U * (Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀ := by rfl

/-- The step-two augmentation correction
`z(y) = (Utildeᴴ * A * U)⁻¹ * Utildeᴴ * r₀ - augDecouplingMat A U Utilde V * y`. -/
@[expose] noncomputable def augStepTwoCorr (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) : EuclideanSpace 𝕜 K :=
  ((Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀ -
    (augDecouplingMat A U Utilde V).toEuclideanLin y

/-- Definitional expansion of `Matrix.augStepTwoCorr`. -/
theorem augStepTwoCorr_def (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) :
    augStepTwoCorr A U V Utilde r₀ y =
      ((Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀ -
        (augDecouplingMat A U Utilde V).toEuclideanLin y := by rfl

/-- The full augmented iterate `x_aug(y) = x₀ + U z(y) + V y`. -/
@[expose] noncomputable def augFullIterate (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (r₀ x₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) : EuclideanSpace 𝕜 I :=
  x₀ + U.toEuclideanLin (augStepTwoCorr A U V Utilde r₀ y) + V.toEuclideanLin y

/-- Definitional expansion of `Matrix.augFullIterate`. -/
theorem augFullIterate_def (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (r₀ x₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) :
    augFullIterate A U V Utilde r₀ x₀ y =
      x₀ + U.toEuclideanLin (augStepTwoCorr A U V Utilde r₀ y) + V.toEuclideanLin y := by rfl

/-- Rearranged form
`augFullIterate A U V Utilde r₀ x₀ y = augInitGuess A U Utilde r₀ x₀ + (V - U * B) y`. -/
theorem augFullIterate_eq_augInitGuess_add (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (r₀ x₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) :
    augFullIterate A U V Utilde r₀ x₀ y =
      augInitGuess A U Utilde r₀ x₀ +
        (V - U * augDecouplingMat A U Utilde V).toEuclideanLin y := by
  rw [augFullIterate_def, augStepTwoCorr_def, augInitGuess_def, map_sub, toEuclideanLin,
    map_sub, LinearMap.sub_apply]
  have h1 : U.toEuclideanLin (((Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀) =
      (U * (Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin r₀ := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
  have h2 : U.toEuclideanLin ((augDecouplingMat A U Utilde V).toEuclideanLin y) =
      (U * augDecouplingMat A U Utilde V).toEuclideanLin y := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [h1, h2]
  abel

omit [Fintype K] [DecidableEq K] in
private lemma toEuclideanLin_one_sub (P : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (1 - P).toEuclideanLin v = v - P.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]

/-- Residual of the pre-projected initial guess `augInitGuess`:
when `r₀ = b - A x₀`, `b - A x_hat = augProjResidual A U Utilde r₀`. -/
theorem linearResidual_augInitGuess (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (Utilde : Matrix I K 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.linearResidual b (augInitGuess A U Utilde (b - A.toEuclideanLin x₀) x₀) =
      augProjResidual A U Utilde (b - A.toEuclideanLin x₀) := by
  rw [linearResidual_def, augInitGuess_def, augProjResidual_def, augDeflationProj_def,
    obliqueProjMat_def, toEuclideanLin_one_sub, map_add]
  have hmul : A.toEuclideanLin
      ((U * (Utildeᴴ * A * U)⁻¹ * Utildeᴴ).toEuclideanLin (b - A.toEuclideanLin x₀)) =
      (A * U * (Utildeᴴ * (A * U))⁻¹ * Utildeᴴ).toEuclideanLin (b - A.toEuclideanLin x₀) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [hmul]
  abel

/-- Residual identity for the full augmented iterate:
`b - A x_aug(y) = r_hat - A V y + A U B y`. -/
theorem linearResidual_augFullIterate (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (y : EuclideanSpace 𝕜 J) :
    A.linearResidual b (augFullIterate A U V Utilde (b - A.toEuclideanLin x₀) x₀ y) =
      augProjResidual A U Utilde (b - A.toEuclideanLin x₀) -
        A.toEuclideanLin (V.toEuclideanLin y) +
        (A * U).toEuclideanLin ((augDecouplingMat A U Utilde V).toEuclideanLin y) := by
  have hinit : b - A.toEuclideanLin (augInitGuess A U Utilde (b - A.toEuclideanLin x₀) x₀) =
      augProjResidual A U Utilde (b - A.toEuclideanLin x₀) := by
    rw [← linearResidual_def]
    exact linearResidual_augInitGuess A U Utilde b x₀
  rw [augFullIterate_eq_augInitGuess_add, linearResidual_def, map_add, ← sub_sub, hinit,
    toEuclideanLin, map_sub, LinearMap.sub_apply, map_sub]
  have h1 : A.toEuclideanLin ((toLpLin 2 2 V) y) = A.toEuclideanLin (V.toEuclideanLin y) := rfl
  have h2 : A.toEuclideanLin ((toLpLin 2 2 (U * augDecouplingMat A U Utilde V)) y) =
      (A * U).toEuclideanLin ((augDecouplingMat A U Utilde V).toEuclideanLin y) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [h1, h2]
  abel

omit [DecidableEq I] in
private lemma mem_orthogonal_sup_iff (S₁ S₂ : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (x : EuclideanSpace 𝕜 I) :
    x ∈ (S₁ ⊔ S₂)ᗮ ↔ x ∈ S₁ᗮ ∧ x ∈ S₂ᗮ := by
  simp only [Submodule.mem_orthogonal, Submodule.mem_sup]
  constructor
  · intro h
    exact ⟨fun u hu ↦ h u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩,
      fun v hv ↦ h v ⟨0, Submodule.zero_mem _, v, hv, zero_add v⟩⟩
  · rintro ⟨h₁, h₂⟩ _ ⟨u, hu, v, hv, rfl⟩
    rw [inner_add_left, h₁ u hu, h₂ v hv, add_zero]

private lemma mem_orthogonal_range_iff {M : Type*} [Fintype M] [DecidableEq M]
    (W : Matrix I M 𝕜) (x : EuclideanSpace 𝕜 I) :
    x ∈ (LinearMap.range W.toEuclideanLin)ᗮ ↔ Wᴴ.toEuclideanLin x = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ?_, fun hx u hu ↦ ?_⟩
  · have hself : ⟪Wᴴ.toEuclideanLin x, Wᴴ.toEuclideanLin x⟫_𝕜 = 0 := by
      calc ⟪Wᴴ.toEuclideanLin x, Wᴴ.toEuclideanLin x⟫_𝕜
          = ⟪W.toEuclideanLin (Wᴴ.toEuclideanLin x), x⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ = 0 := hx _ ⟨Wᴴ.toEuclideanLin x, rfl⟩
    exact inner_self_eq_zero.mp hself
  · rcases hu with ⟨z, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hx,
      inner_zero_right]

private lemma coupled_mulVec_sum_elim (A : Matrix I I 𝕜) (U : Matrix I K 𝕜) (V : Matrix I J 𝕜)
    (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) (r₀ : EuclideanSpace 𝕜 I) :
    (coupledPetrovGalerkinMat A U V Utilde Vtilde).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim z.ofLp y.ofLp)) =
      WithLp.toLp 2 (Sum.elim (Utildeᴴ.toEuclideanLin r₀).ofLp
        (Vtildeᴴ.toEuclideanLin r₀).ofLp) ↔
    (Utildeᴴ * A * U).toEuclideanLin z + (Utildeᴴ * A * V).toEuclideanLin y =
        Utildeᴴ.toEuclideanLin r₀ ∧
      (Vtildeᴴ * A * U).toEuclideanLin z + (Vtildeᴴ * A * V).toEuclideanLin y =
        Vtildeᴴ.toEuclideanLin r₀ := by
  have heq : (coupledPetrovGalerkinMat A U V Utilde Vtilde).toEuclideanLin
      (WithLp.toLp 2 (Sum.elim z.ofLp y.ofLp)) =
      WithLp.toLp 2 (Sum.elim
        ((Utildeᴴ * A * U).toEuclideanLin z + (Utildeᴴ * A * V).toEuclideanLin y).ofLp
        ((Vtildeᴴ * A * U).toEuclideanLin z + (Vtildeᴴ * A * V).toEuclideanLin y).ofLp) := by
    apply WithLp.ofLp_injective 2
    ext s
    rcases s with k | j <;>
      simp [coupledPetrovGalerkinMat_def, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.mul_assoc]
  rw [heq]
  constructor
  · intro h
    have h' := congr_arg WithLp.ofLp h
    constructor <;> apply WithLp.ofLp_injective 2 <;> ext i
    · exact congr_fun h' (Sum.inl i)
    · exact congr_fun h' (Sum.inr i)
  · rintro ⟨h₁, h₂⟩
    apply WithLp.ofLp_injective 2
    ext s
    rcases s with k | j
    · simpa using congr_arg (fun v : EuclideanSpace 𝕜 K ↦ v.ofLp k) h₁
    · simpa using congr_arg (fun v : EuclideanSpace 𝕜 J ↦ v.ofLp j) h₂

private lemma conjTranspose_toEuclideanLin_residual_eq_zero_iff {M : Type*}
    (A : Matrix I I 𝕜) (U : Matrix I K 𝕜) (V : Matrix I J 𝕜) (W : Matrix I M 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    Wᴴ.toEuclideanLin (b - A.toEuclideanLin (x₀ + U.toEuclideanLin z + V.toEuclideanLin y)) =
        0 ↔
      (Wᴴ * A * U).toEuclideanLin z + (Wᴴ * A * V).toEuclideanLin y =
        Wᴴ.toEuclideanLin (b - A.toEuclideanLin x₀) := by
  have hlin : Wᴴ.toEuclideanLin
      (b - A.toEuclideanLin (x₀ + U.toEuclideanLin z + V.toEuclideanLin y)) =
      Wᴴ.toEuclideanLin (b - A.toEuclideanLin x₀) -
        ((Wᴴ * A * U).toEuclideanLin z + (Wᴴ * A * V).toEuclideanLin y) := by
    simp only [add_assoc, map_add, map_sub, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply]
    abel
  rw [hlin, sub_eq_zero, eq_comm]

/-- **Coupled block Petrov–Galerkin equivalence**: a vector `x₀ + U z + V y` solves the augmented
Petrov–Galerkin problem for `(A, b, x₀)` with trial space `range U ⊔ range V` and constraint space
`range Utilde ⊔ range Vtilde` iff `(z, y)` solves the coupled block linear system
`coupledPetrovGalerkinMat A U V Utilde Vtilde * (z, y) = (Utildeᴴ r₀, Vtildeᴴ r₀)`. -/
theorem isPetrovGalerkinSol_sup_iff_coupled (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin z + V.toEuclideanLin y) ↔
      (coupledPetrovGalerkinMat A U V Utilde Vtilde).toEuclideanLin
          (WithLp.toLp 2 (Sum.elim z.ofLp y.ofLp)) =
        WithLp.toLp 2 (Sum.elim (Utildeᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)).ofLp
          (Vtildeᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)).ofLp) := by
  rw [isPetrovGalerkinSol_iff, mem_orthogonal_sup_iff, mem_orthogonal_range_iff,
    mem_orthogonal_range_iff, coupled_mulVec_sum_elim]
  have hmem : x₀ + U.toEuclideanLin z + V.toEuclideanLin y - x₀ ∈
      LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin := by
    rw [add_assoc, add_sub_cancel_left]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨y, rfl⟩
  rw [and_iff_right hmem,
    conjTranspose_toEuclideanLin_residual_eq_zero_iff A U V Utilde b x₀ z y,
    conjTranspose_toEuclideanLin_residual_eq_zero_iff A U V Vtilde b x₀ z y]

private lemma conjTranspose_mul_augStepTwoCorr (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (r₀ : EuclideanSpace 𝕜 I) (y : EuclideanSpace 𝕜 J) :
    (Vtildeᴴ * A * U).toEuclideanLin (augStepTwoCorr A U V Utilde r₀ y) =
      (Vtildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin (Utildeᴴ.toEuclideanLin r₀)) -
        (Vtildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin ((Utildeᴴ * A * V).toEuclideanLin y)) := by
  rw [augStepTwoCorr_def, augDecouplingMat_def, map_sub]
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]

/-- **Decoupled Schur-complement equivalence**: assuming `IsUnit (Utildeᴴ * A * U)`,
`x₀ + U z + V y` solves the coupled augmented Petrov–Galerkin problem iff `y` solves the decoupled
Schur-complement system `augSchurMat A U V Utilde Vtilde * y = Vtildeᴴ * r_hat` and
`z = augStepTwoCorr ... y`. -/
theorem isPetrovGalerkinSol_sup_iff_decoupled (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (hU : IsUnit (Utildeᴴ * A * U)) (b x₀ : EuclideanSpace 𝕜 I)
    (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin z + V.toEuclideanLin y) ↔
      (augSchurMat A U V Utilde Vtilde).toEuclideanLin y =
          Vtildeᴴ.toEuclideanLin (augProjResidual A U Utilde (b - A.toEuclideanLin x₀)) ∧
        z = augStepTwoCorr A U V Utilde (b - A.toEuclideanLin x₀) y := by
  let r₀ := b - A.toEuclideanLin x₀
  rw [isPetrovGalerkinSol_sup_iff_coupled, coupled_mulVec_sum_elim]
  -- Step 1: Solve the upper block equation for `z` as `augStepTwoCorr ... y`.
  have hz_iff : (Utildeᴴ * A * U).toEuclideanLin z + (Utildeᴴ * A * V).toEuclideanLin y =
      Utildeᴴ.toEuclideanLin r₀ ↔ z = augStepTwoCorr A U V Utilde r₀ y := by
    rw [augStepTwoCorr_def, augDecouplingMat_def]
    constructor
    · intro h
      have hsub : (Utildeᴴ * A * U).toEuclideanLin z =
          Utildeᴴ.toEuclideanLin r₀ - (Utildeᴴ * A * V).toEuclideanLin y :=
        eq_sub_of_add_eq h
      have hinv := congr_arg (Utildeᴴ * A * U)⁻¹.toEuclideanLin hsub
      rw [toEuclideanLin_inv_mul_self hU z, map_sub] at hinv
      simpa only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same] using hinv
    · rintro rfl
      rw [map_sub]
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
      have h1 : (Utildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin (Utildeᴴ.toEuclideanLin r₀)) =
          Utildeᴴ.toEuclideanLin r₀ :=
        toEuclideanLin_mul_inv_self hU _
      have h2 : (Utildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin ((Utildeᴴ * A * V).toEuclideanLin y)) =
          (Utildeᴴ * A * V).toEuclideanLin y :=
        toEuclideanLin_mul_inv_self hU _
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
        at h1 h2
      rw [h1, h2, sub_add_cancel]
  -- Step 2: Expand `augSchurMat * y` and `Vtildeᴴ * augProjResidual` via `(Utildeᴴ * A * U)⁻¹`.
  have hS : (augSchurMat A U V Utilde Vtilde).toEuclideanLin y =
      (Vtildeᴴ * A * V).toEuclideanLin y -
        (Vtildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin ((Utildeᴴ * A * V).toEuclideanLin y)) := by
    rw [augSchurMat_eq_sub, toEuclideanLin, map_sub, LinearMap.sub_apply]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  have hrhat : Vtildeᴴ.toEuclideanLin (augProjResidual A U Utilde r₀) =
      Vtildeᴴ.toEuclideanLin r₀ -
        (Vtildeᴴ * A * U).toEuclideanLin
          ((Utildeᴴ * A * U)⁻¹.toEuclideanLin (Utildeᴴ.toEuclideanLin r₀)) := by
    rw [augProjResidual_def, augDeflationProj_def, obliqueProjMat_def, toEuclideanLin_one_sub,
      map_sub]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  -- Step 3: Substitute `z = augStepTwoCorr ... y` into the lower block equation.
  constructor
  · rintro ⟨h1, h2⟩
    have hz : z = augStepTwoCorr A U V Utilde r₀ y := hz_iff.mp h1
    refine ⟨?_, hz⟩
    rw [hS, hrhat, eq_sub_of_add_eq' h2, hz, conjTranspose_mul_augStepTwoCorr]
    abel
  · rintro ⟨hS_eq, rfl⟩
    refine ⟨hz_iff.mpr rfl, ?_⟩
    rw [hS, hrhat] at hS_eq
    change (Vtildeᴴ * A * U).toEuclideanLin (augStepTwoCorr A U V Utilde r₀ y) +
      (Vtildeᴴ * A * V).toEuclideanLin y = Vtildeᴴ.toEuclideanLin r₀
    rw [conjTranspose_mul_augStepTwoCorr, eq_add_of_sub_eq hS_eq]
    abel

/-- **Projected step-one equivalence**: assuming `IsUnit (Utildeᴴ * A * U)`, `x₀ + U z + V y` solves
the coupled augmented Petrov–Galerkin problem iff `V y` solves the projected step-one problem
`(augDeflatedMat A U Utilde).IsPetrovGalerkinSol (augProjResidual A U Utilde r₀) 0
(range V) (range Vtilde) (V y)` and `z = augStepTwoCorr ... y`. -/
theorem isPetrovGalerkinSol_sup_iff_projected (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (hU : IsUnit (Utildeᴴ * A * U)) (b x₀ : EuclideanSpace 𝕜 I)
    (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin z + V.toEuclideanLin y) ↔
      (augDeflatedMat A U Utilde).IsPetrovGalerkinSol
          (augProjResidual A U Utilde (b - A.toEuclideanLin x₀)) 0
          (LinearMap.range V.toEuclideanLin) (LinearMap.range Vtilde.toEuclideanLin)
          (V.toEuclideanLin y) ∧
        z = augStepTwoCorr A U V Utilde (b - A.toEuclideanLin x₀) y := by
  rw [isPetrovGalerkinSol_sup_iff_decoupled A U V Utilde Vtilde hU b x₀ z y,
    isPetrovGalerkinSol_iff, mem_orthogonal_range_iff]
  have hmem : V.toEuclideanLin y - 0 ∈ LinearMap.range V.toEuclideanLin := by
    rw [sub_zero]; exact ⟨y, rfl⟩
  rw [and_iff_right hmem]
  have hres : Vtildeᴴ.toEuclideanLin
      (augProjResidual A U Utilde (b - A.toEuclideanLin x₀) -
        (augDeflatedMat A U Utilde).toEuclideanLin (V.toEuclideanLin y)) = 0 ↔
      (augSchurMat A U V Utilde Vtilde).toEuclideanLin y =
        Vtildeᴴ.toEuclideanLin (augProjResidual A U Utilde (b - A.toEuclideanLin x₀)) := by
    have hmul : Vtildeᴴ.toEuclideanLin
        ((augDeflatedMat A U Utilde).toEuclideanLin (V.toEuclideanLin y)) =
        (augSchurMat A U V Utilde Vtilde).toEuclideanLin y := by
      rw [augSchurMat_def]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [map_sub, hmul, sub_eq_zero, eq_comm]
  rw [hres]

/-- **Unprojected step-one equivalence (zero-shift form)**: assuming `IsUnit (Utildeᴴ * A * U)`,
`x₀ + U z + V y` solves the coupled augmented Petrov–Galerkin problem iff `V y` solves the
unprojected step-one problem `A.IsPetrovGalerkinSol (b - A x₀) 0 (range V)
((range Vtilde).map (1 - augDeflationProj A U Utilde)ᴴ) (V y)` and `z = augStepTwoCorr ... y`. -/
theorem isPetrovGalerkinSol_sup_iff_unprojected (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (hU : IsUnit (Utildeᴴ * A * U)) (b x₀ : EuclideanSpace 𝕜 I)
    (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin z + V.toEuclideanLin y) ↔
      A.IsPetrovGalerkinSol (b - A.toEuclideanLin x₀) 0
          (LinearMap.range V.toEuclideanLin)
          ((LinearMap.range Vtilde.toEuclideanLin).map
            (1 - augDeflationProj A U Utilde)ᴴ.toEuclideanLin)
          (V.toEuclideanLin y) ∧
        z = augStepTwoCorr A U V Utilde (b - A.toEuclideanLin x₀) y := by
  rw [isPetrovGalerkinSol_sup_iff_projected A U V Utilde Vtilde hU b x₀ z y, augDeflatedMat_def,
    augProjResidual_def, isPetrovGalerkinSol_mul_iff_map_conjTranspose]

/-- **Unprojected step-one equivalence (shifted `(b, x₀)` form)**: assuming
`IsUnit (Utildeᴴ * A * U)`, `x₀ + U z + V y` solves the coupled augmented Petrov–Galerkin problem
iff `x₀ + V y` solves
`A.IsPetrovGalerkinSol b x₀ (range V) ((range Vtilde).map (1 - augDeflationProj A U Utilde)ᴴ)` and
`z = augStepTwoCorr ... y`. -/
theorem isPetrovGalerkinSol_sup_iff_unprojected_add (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (hU : IsUnit (Utildeᴴ * A * U)) (b x₀ : EuclideanSpace 𝕜 I)
    (z : EuclideanSpace 𝕜 K) (y : EuclideanSpace 𝕜 J) :
    A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin z + V.toEuclideanLin y) ↔
      A.IsPetrovGalerkinSol b x₀
          (LinearMap.range V.toEuclideanLin)
          ((LinearMap.range Vtilde.toEuclideanLin).map
            (1 - augDeflationProj A U Utilde)ᴴ.toEuclideanLin)
          (x₀ + V.toEuclideanLin y) ∧
        z = augStepTwoCorr A U V Utilde (b - A.toEuclideanLin x₀) y := by
  rw [isPetrovGalerkinSol_sup_iff_projected A U V Utilde Vtilde hU b x₀ z y, augDeflatedMat_def,
    augProjResidual_def, isPetrovGalerkinSol_mul_sub_iff_map_conjTranspose]

/-- **Existence and uniqueness for the coupled augmented Petrov–Galerkin problem**: when
`IsUnit (Utildeᴴ * A * U)` and `IsUnit (augSchurMat A U V Utilde Vtilde)`, there exists a unique
`(z, y) : EuclideanSpace 𝕜 K × EuclideanSpace 𝕜 J` (and hence a corresponding unique iterate
`augFullIterate ... y`) solving the coupled Petrov–Galerkin condition. -/
theorem existsUnique_isPetrovGalerkinSol_sup_of_isUnit (A : Matrix I I 𝕜) (U : Matrix I K 𝕜)
    (V : Matrix I J 𝕜) (Utilde : Matrix I K 𝕜) (Vtilde : Matrix I J 𝕜)
    (hU : IsUnit (Utildeᴴ * A * U)) (hS : IsUnit (augSchurMat A U V Utilde Vtilde))
    (b x₀ : EuclideanSpace 𝕜 I) :
    ∃! p : EuclideanSpace 𝕜 K × EuclideanSpace 𝕜 J,
      A.IsPetrovGalerkinSol b x₀
        (LinearMap.range U.toEuclideanLin ⊔ LinearMap.range V.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin ⊔ LinearMap.range Vtilde.toEuclideanLin)
        (x₀ + U.toEuclideanLin p.1 + V.toEuclideanLin p.2) := by
  let r₀ := b - A.toEuclideanLin x₀
  let S := augSchurMat A U V Utilde Vtilde
  let y₀ : EuclideanSpace 𝕜 J :=
    S⁻¹.toEuclideanLin (Vtildeᴴ.toEuclideanLin (augProjResidual A U Utilde r₀))
  let z₀ : EuclideanSpace 𝕜 K := augStepTwoCorr A U V Utilde r₀ y₀
  refine ⟨(z₀, y₀), ?_, ?_⟩
  · dsimp only
    rw [isPetrovGalerkinSol_sup_iff_decoupled A U V Utilde Vtilde hU]
    exact ⟨toEuclideanLin_mul_inv_self hS _, rfl⟩
  · rintro ⟨z, y⟩ hzy
    dsimp only at hzy
    rw [isPetrovGalerkinSol_sup_iff_decoupled A U V Utilde Vtilde hU] at hzy
    have hy : y = y₀ := by
      have h' := congr_arg S⁻¹.toEuclideanLin hzy.1
      rwa [toEuclideanLin_inv_mul_self hS y] at h'
    ext
    · rw [hzy.2, hy]
    · rw [hy]

end EuclideanDecoupling

/-! ### 3. Extended projected Arnoldi relation -/

section ExtendedArnoldi

variable {I K 𝕜 : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [RCLike 𝕜]

/-- **Extended projected Arnoldi relation**: whenever `(Vext, Hbar)` is a rectangular Arnoldi
decomposition for the deflated operator `augDeflatedMat A U Utilde`, writing `V = Vext.firstCols`,
`C = A * U`, and `B = augDecouplingMat A U Utilde V`, one has `A * V = C * B + Vext * Hbar`. -/
theorem IsRectArnoldi.aug_mul_firstCols_eq {A : Matrix I I 𝕜} {U Utilde : Matrix I K 𝕜}
    {j : ℕ} {Vext : Matrix I (Fin (j + 1)) 𝕜} {Hbar : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : (augDeflatedMat A U Utilde).IsRectArnoldi Vext Hbar) :
    A * Vext.firstCols = (A * U) * augDecouplingMat A U Utilde Vext.firstCols + Vext * Hbar := by
  have harn : augDeflatedMat A U Utilde * Vext.firstCols = Vext * Hbar :=
    (isRectArnoldi_iff.mp h).2.2
  rw [augDeflatedMat_mul] at harn
  exact eq_add_of_sub_eq' harn

/-- **Cheap residual update via the extended projected Arnoldi relation**: whenever `(Vext, Hbar)`
is a rectangular Arnoldi decomposition for `augDeflatedMat A U Utilde`, for every `y`,
`A.linearResidual b (augFullIterate A U Vext.firstCols Utilde (b - A x₀) x₀ y) =
  augProjResidual A U Utilde (b - A x₀) - Vext.toEuclideanLin (Hbar.toEuclideanLin y)`. -/
theorem IsRectArnoldi.linearResidual_augFullIterate_eq_of_isRectArnoldi {A : Matrix I I 𝕜}
    {U Utilde : Matrix I K 𝕜} {j : ℕ} {Vext : Matrix I (Fin (j + 1)) 𝕜}
    {Hbar : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : (augDeflatedMat A U Utilde).IsRectArnoldi Vext Hbar)
    (b x₀ : EuclideanSpace 𝕜 I) (y : EuclideanSpace 𝕜 (Fin j)) :
    A.linearResidual b
        (augFullIterate A U Vext.firstCols Utilde (b - A.toEuclideanLin x₀) x₀ y) =
      augProjResidual A U Utilde (b - A.toEuclideanLin x₀) -
        Vext.toEuclideanLin (Hbar.toEuclideanLin y) := by
  rw [linearResidual_augFullIterate]
  have hext := h.aug_mul_firstCols_eq
  have hlin : A.toEuclideanLin (Vext.firstCols.toEuclideanLin y) =
      (A * U).toEuclideanLin ((augDecouplingMat A U Utilde Vext.firstCols).toEuclideanLin y) +
        Vext.toEuclideanLin (Hbar.toEuclideanLin y) := by
    have hmul : (A * Vext.firstCols).toEuclideanLin y =
        ((A * U) * augDecouplingMat A U Utilde Vext.firstCols + Vext * Hbar).toEuclideanLin y :=
      congr_arg (fun M : Matrix I (Fin j) 𝕜 ↦ M.toEuclideanLin y) hext
    rw [toEuclideanLin, map_add, LinearMap.add_apply] at hmul
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
      using hmul
  rw [hlin]
  abel

end ExtendedArnoldi

end Matrix
