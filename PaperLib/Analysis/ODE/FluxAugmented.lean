/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Structural Bifurcation Analysis: Flux-Augmented Matrices and the Law of Localization

Algebraic and linear-analytic theory of **Structural Bifurcation Analysis (SBA)** for reaction
networks `ν *ᵥ r(x) = 0` on arbitrary finite index types `σ` and `ρ`: flux-augmented matrices and
kernel bases, determinant proportionality with the reduced Jacobian over `ℝ` (Okada--Mochizuki 2018;
Huang et al. 2025), left/right null-vector correspondence and Sotomayor contraction (Okada et al.
2021), buffering structures, block upper-triangular determinant factorization, and the Law of
Localization (Okada--Mochizuki 2016; Hirono et al. 2021), plus positive and negative witnesses.

## Main declarations

- `ODE.fluxAugmentedMatrix`, `ODE.fluxAugmentedSquare`,
  `ODE.fluxAugmentedSquare_det_eq_zero_iff_equiv`, `ODE.IsRightKernelMatrix`,
  `ODE.IsLeftKernelMatrix`, `ODE.exists_isRightKernelMatrix`, `ODE.exists_isLeftKernelMatrix`,
  `ODE.card_sum_eq_card_sum_of_isKernelMatrix`, `ODE.exists_ne_zero_det_fluxAugmentedSquare_eq_mul`.
- `ODE.exists_stoichiometricBasis_factorization`,
  `ODE.exists_ne_zero_det_reducedJacobian_eq_mul_det_fluxAugmentedSquare`,
  `ODE.det_reducedJacobian_eq_zero_iff_det_fluxAugmentedSquare_eq_zero`,
  `ODE.exists_ne_zero_det_jacobian_eq_mul_det_fluxAugmentedSquare`,
  `ODE.det_jacobian_eq_zero_iff_det_fluxAugmentedSquare_eq_zero`.
- `ODE.jacobian_mulVec_eq_zero_of_fluxAugmented_mulVec_eq_zero`,
  `ODE.exists_fluxAugmented_mulVec_eq_zero_of_jacobian_mulVec_eq_zero`,
  `ODE.exists_leftNullVec_eq_transpose_mulVec`,
  `ODE.exists_leftNullVec_eq_transpose_mulVec_of_isEmpty`.
- `ODE.IsOutputComplete`, `ODE.internalCycleSubmodule`, `ODE.internalCycleDim`,
  `ODE.externalConservedSubmodule`, `ODE.conservedRestrictMap`, `ODE.activeConservedDim`,
  `ODE.bufferingIndex`, `ODE.IsBufferingStructure`, `ODE.exists_adaptedKernelMatrices`,
  `ODE.exists_blockUpperTriangular_det_factorization_of_isBufferingStructure`,
  `ODE.law_of_localization_of_mulVec_injective`, `ODE.law_of_localization`.
- `ODE.chainStoichMatrix`, `ODE.chainSensitivityMatrix`, `ODE.chainRightKernelMatrix`,
  `ODE.chainLeftKernelMatrix`, `ODE.isBufferingStructure_chain_witness`,
  `ODE.law_of_localization_chain_witness`, `ODE.not_isBufferingStructure_outputComplete_witness`,
  `ODE.not_isBufferingStructure_indexZero_witness`, `ODE.det_reducedJacobian_revTwoSpecies_witness`.
-/

@[expose] public section

open Matrix

namespace ODE

/-! ## 1. Flux-Augmented Matrix and Kernel-Basis Matrices -/

section FluxAugmented
variable {ρ σ ιC ιD K : Type*}

/-- The flux-augmented matrix `A = fromBlocks R C Dᵀ 0` associated with a reaction-sensitivity
matrix `R : Matrix ρ σ K`, a right-kernel basis matrix `C : Matrix ρ ιC K`, and a left-kernel
(conservation-law) basis matrix `D : Matrix σ ιD K`. -/
def fluxAugmentedMatrix [Zero K] (R : Matrix ρ σ K) (C : Matrix ρ ιC K) (D : Matrix σ ιD K) :
    Matrix (ρ ⊕ ιD) (σ ⊕ ιC) K := Matrix.fromBlocks R C Dᵀ 0

/-- Square reindexed form of `fluxAugmentedMatrix` along `e : ρ ⊕ ιD ≃ σ ⊕ ιC`, matching
`(fluxAugmentedMatrix R C D).reindex (Equiv.refl _) e.symm`. -/
def fluxAugmentedSquare [Zero K] (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (R : Matrix ρ σ K) (C : Matrix ρ ιC K)
    (D : Matrix σ ιD K) : Matrix (ρ ⊕ ιD) (ρ ⊕ ιD) K := (fluxAugmentedMatrix R C D).submatrix id e

section BasicAPI
variable [Zero K] (R : Matrix ρ σ K) (C : Matrix ρ ιC K) (D : Matrix σ ιD K)
theorem fluxAugmentedMatrix_def :
    fluxAugmentedMatrix R C D = Matrix.fromBlocks R C Dᵀ 0 := rfl
@[simp, grind =] theorem fluxAugmentedMatrix_inl_inl (j : ρ) (i : σ) :
    fluxAugmentedMatrix R C D (.inl j) (.inl i) = R j i := rfl
@[simp, grind =] theorem fluxAugmentedMatrix_inl_inr (j : ρ) (c : ιC) :
    fluxAugmentedMatrix R C D (.inl j) (.inr c) = C j c := rfl
@[simp, grind =] theorem fluxAugmentedMatrix_inr_inl (d : ιD) (i : σ) :
    fluxAugmentedMatrix R C D (.inr d) (.inl i) = D i d := rfl
@[simp, grind =] theorem fluxAugmentedMatrix_inr_inr (d : ιD) (c : ιC) :
    fluxAugmentedMatrix R C D (.inr d) (.inr c) = 0 := rfl
@[simp, grind =] theorem toBlocks₁₁_fluxAugmentedMatrix :
    (fluxAugmentedMatrix R C D).toBlocks₁₁ = R := rfl
@[simp, grind =] theorem toBlocks₁₂_fluxAugmentedMatrix :
    (fluxAugmentedMatrix R C D).toBlocks₁₂ = C := rfl
@[simp, grind =] theorem toBlocks₂₁_fluxAugmentedMatrix :
    (fluxAugmentedMatrix R C D).toBlocks₂₁ = Dᵀ := rfl
@[simp, grind =] theorem toBlocks₂₂_fluxAugmentedMatrix :
    (fluxAugmentedMatrix R C D).toBlocks₂₂ = 0 := rfl
theorem fluxAugmentedSquare_def (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    fluxAugmentedSquare e R C D = (fluxAugmentedMatrix R C D).submatrix id e := rfl
@[simp, grind =] theorem fluxAugmentedSquare_apply (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (a b : ρ ⊕ ιD) :
    fluxAugmentedSquare e R C D a b = fluxAugmentedMatrix R C D a (e b) := rfl
theorem fluxAugmentedSquare_eq_reindex (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    fluxAugmentedSquare e R C D = (fluxAugmentedMatrix R C D).reindex (Equiv.refl _) e.symm := rfl
end BasicAPI

section MulVecAPI
variable (R : Matrix ρ σ K) (C : Matrix ρ ιC K) (D : Matrix σ ιD K)
@[simp, grind =] theorem fluxAugmentedMatrix_mulVec [Fintype σ] [Fintype ιC]
    [NonUnitalNonAssocSemiring K] (u : σ → K) (v : ιC → K) :
    fluxAugmentedMatrix R C D *ᵥ Sum.elim u v = Sum.elim (R *ᵥ u + C *ᵥ v) (Dᵀ *ᵥ u) := by
  simp [fluxAugmentedMatrix, Matrix.fromBlocks_mulVec]
@[simp, grind =] theorem vecMul_fluxAugmentedMatrix [Fintype ρ] [Fintype ιD]
    [NonUnitalNonAssocSemiring K] (wR : ρ → K) (wD : ιD → K) :
    Sum.elim wR wD ᵥ* fluxAugmentedMatrix R C D = Sum.elim (wR ᵥ* R + wD ᵥ* Dᵀ) (wR ᵥ* C) := by
  simp [fluxAugmentedMatrix, Matrix.vecMul_fromBlocks]
theorem fluxAugmentedMatrix_mulVec_eq_zero_iff [Fintype σ] [Fintype ιC] [NonUnitalNonAssocRing K]
    (u : σ → K) (v : ιC → K) :
    fluxAugmentedMatrix R C D *ᵥ Sum.elim u v = 0 ↔ R *ᵥ u + C *ᵥ v = 0 ∧ Dᵀ *ᵥ u = 0 := by
  rw [fluxAugmentedMatrix_mulVec]
  exact ⟨fun h ↦ ⟨funext fun j ↦ congrFun h (.inl j), funext fun d ↦ congrFun h (.inr d)⟩,
    fun ⟨h₁, h₂⟩ ↦ funext fun x ↦ by rcases x with j | d <;> simp [h₁, h₂]⟩
theorem vecMul_fluxAugmentedMatrix_eq_zero_iff [Fintype ρ] [Fintype ιD] [NonUnitalNonAssocRing K]
    (wR : ρ → K) (wD : ιD → K) :
    Sum.elim wR wD ᵥ* fluxAugmentedMatrix R C D = 0 ↔
      wR ᵥ* R + wD ᵥ* Dᵀ = 0 ∧ wR ᵥ* C = 0 := by
  rw [vecMul_fluxAugmentedMatrix]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i), funext fun c ↦ congrFun h (.inr c)⟩,
    fun ⟨h₁, h₂⟩ ↦ funext fun x ↦ by rcases x with i | c <;> simp [h₁, h₂]⟩
/-- Over any commutative ring, vanishing of `det (fluxAugmentedSquare e R C D)` is independent of
the column-reindexing bijection `e`. -/
theorem fluxAugmentedSquare_det_eq_zero_iff_equiv [Fintype ρ] [Fintype ιD]
    [DecidableEq ρ] [DecidableEq ιD] [CommRing K] (e₁ e₂ : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    (fluxAugmentedSquare e₁ R C D).det = 0 ↔ (fluxAugmentedSquare e₂ R C D).det = 0 := by
  let π : Equiv.Perm (ρ ⊕ ιD) := e₂.trans e₁.symm
  rw [show fluxAugmentedSquare e₂ R C D = (fluxAugmentedSquare e₁ R C D).submatrix id π from by
    ext a b; simp [fluxAugmentedSquare, π], Matrix.det_permute']
  exact (Units.map (Int.castRingHom K).toMonoidHom
    (Equiv.Perm.sign π)).isUnit.mul_right_eq_zero.symm
theorem fluxAugmentedSquare_mulVec_injective_iff [Fintype ρ] [Fintype ιD] [Fintype σ]
    [Fintype ιC] [NonUnitalNonAssocSemiring K] (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    Function.Injective (fluxAugmentedSquare e R C D).mulVec ↔
      Function.Injective (fluxAugmentedMatrix R C D).mulVec := by
  have hmul (x : ρ ⊕ ιD → K) :
      fluxAugmentedSquare e R C D *ᵥ x = fluxAugmentedMatrix R C D *ᵥ (x ∘ e.symm) := by
    ext a; exact Fintype.sum_equiv e (fun b ↦ fluxAugmentedMatrix R C D a (e b) * x b)
      (fun c ↦ fluxAugmentedMatrix R C D a c * x (e.symm c)) (fun b ↦ by simp)
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h' : x ∘ e = y ∘ e := h (by
      rw [hmul, hmul, show (x ∘ e) ∘ e.symm = x from funext fun c ↦ by simp,
        show (y ∘ e) ∘ e.symm = y from funext fun c ↦ by simp]; exact hxy)
    ext c; simpa using congrFun h' (e.symm c)
  · have h' : x ∘ e.symm = y ∘ e.symm := h (by rwa [← hmul, ← hmul])
    ext b; simpa using congrFun h' (e b)
/-- Over any field, nonvanishing of `det (fluxAugmentedSquare e R C D)` is equivalent to
injectivity of `(fluxAugmentedMatrix R C D).mulVec`. -/
theorem fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective [Fintype ρ] [Fintype ιD]
    [Fintype σ] [Fintype ιC] [DecidableEq ρ] [DecidableEq ιD] [Field K] (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    (fluxAugmentedSquare e R C D).det ≠ 0 ↔
      Function.Injective (fluxAugmentedMatrix R C D).mulVec := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, fluxAugmentedSquare_mulVec_injective_iff]
end MulVecAPI
end FluxAugmented

section KernelBases
variable {σ ρ ιC ιD K : Type*}

/-- Columns of `C : Matrix ρ ιC K` form a `K`-basis of `LinearMap.ker ν.mulVecLin`. -/
def IsRightKernelMatrix [Fintype ρ] [CommSemiring K] (ν : Matrix σ ρ K) (C : Matrix ρ ιC K) :
    Prop :=
  LinearIndependent K (fun c i ↦ C i c) ∧
    Submodule.span K (Set.range fun c i ↦ C i c) = LinearMap.ker ν.mulVecLin
theorem isRightKernelMatrix_def [Fintype ρ] [CommSemiring K] (ν : Matrix σ ρ K)
    (C : Matrix ρ ιC K) :
    IsRightKernelMatrix ν C ↔ LinearIndependent K (fun c i ↦ C i c) ∧
      Submodule.span K (Set.range fun c i ↦ C i c) = LinearMap.ker ν.mulVecLin := Iff.rfl
/-- Columns of `D : Matrix σ ιD K` form a `K`-basis of `LinearMap.ker νᵀ.mulVecLin`
(the space of linear stoichiometric conservation laws). -/
def IsLeftKernelMatrix [Fintype σ] [CommSemiring K] (ν : Matrix σ ρ K) (D : Matrix σ ιD K) :
    Prop := IsRightKernelMatrix νᵀ D
theorem isLeftKernelMatrix_def [Fintype σ] [CommSemiring K] (ν : Matrix σ ρ K)
    (D : Matrix σ ιD K) :
    IsLeftKernelMatrix ν D ↔ LinearIndependent K (fun d i ↦ D i d) ∧
      Submodule.span K (Set.range fun d i ↦ D i d) = LinearMap.ker νᵀ.mulVecLin := Iff.rfl
theorem isLeftKernelMatrix_iff_isRightKernelMatrix_transpose [Fintype σ] [CommSemiring K]
    (ν : Matrix σ ρ K) (D : Matrix σ ιD K) :
    IsLeftKernelMatrix ν D ↔ IsRightKernelMatrix νᵀ D := Iff.rfl
private theorem finrank_range_mulVecLin_add_ker {σ ρ K : Type*} [Fintype ρ] [Field K]
    (ν : Matrix σ ρ K) :
    Module.finrank K (LinearMap.range ν.mulVecLin) + Module.finrank K (LinearMap.ker ν.mulVecLin) =
      Fintype.card ρ := by
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_range_add_finrank_ker ν.mulVecLin
private theorem finrank_range_transpose_eq {σ ρ K : Type*} [Fintype σ] [Fintype ρ] [Field K]
    (ν : Matrix σ ρ K) :
    Module.finrank K (LinearMap.range νᵀ.mulVecLin) =
      Module.finrank K (LinearMap.range ν.mulVecLin) := by
  simpa [Matrix.rank] using Matrix.rank_transpose ν

namespace IsRightKernelMatrix
section Semiring
variable [Fintype ρ] [CommSemiring K] {ν : Matrix σ ρ K} {C : Matrix ρ ιC K}
theorem linearIndependent (hC : IsRightKernelMatrix ν C) :
    LinearIndependent K (fun c i ↦ C i c) := hC.1
theorem span_eq_ker (hC : IsRightKernelMatrix ν C) :
    Submodule.span K (Set.range fun c i ↦ C i c) = LinearMap.ker ν.mulVecLin := hC.2
theorem range_mulVecLin (hC : IsRightKernelMatrix ν C) [Fintype ιC] :
    LinearMap.range C.mulVecLin = LinearMap.ker ν.mulVecLin := by
  rw [Matrix.range_mulVecLin]; exact hC.2
theorem mulVec_injective (hC : IsRightKernelMatrix ν C) [Fintype ιC] :
    Function.Injective C.mulVec := by rw [Matrix.mulVec_injective_iff]; exact hC.1
theorem mulVec_col_eq_zero (hC : IsRightKernelMatrix ν C) (c : ιC) :
    ν *ᵥ (fun j ↦ C j c) = 0 := by
  have hmem : (fun j ↦ C j c) ∈ LinearMap.ker ν.mulVecLin := by
    rw [← hC.2]; exact Submodule.subset_span ⟨c, rfl⟩
  simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
theorem mul_eq_zero (hC : IsRightKernelMatrix ν C) : ν * C = 0 := by
  ext i c
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hC.mulVec_col_eq_zero c) i
theorem mem_ker_iff_exists_mulVec (hC : IsRightKernelMatrix ν C) [Fintype ιC] (v : ρ → K) :
    v ∈ LinearMap.ker ν.mulVecLin ↔ ∃ μ : ιC → K, C *ᵥ μ = v := by
  rw [← hC.range_mulVecLin, LinearMap.mem_range]; rfl
end Semiring
section Field
variable [Fintype ρ] [Field K] {ν : Matrix σ ρ K} {C : Matrix ρ ιC K}
theorem card_eq_finrank_ker [Fintype ιC] (hC : IsRightKernelMatrix ν C) :
    Fintype.card ιC = Module.finrank K (LinearMap.ker ν.mulVecLin) := by
  rw [← hC.2, finrank_span_eq_card hC.1]
theorem range_transpose_eq_ker_transpose [Fintype σ] (hC : IsRightKernelMatrix ν C) :
    LinearMap.range νᵀ.mulVecLin = LinearMap.ker Cᵀ.mulVecLin := by
  have : Finite ιC := hC.1.finite; cases nonempty_fintype ιC
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hC.mul_eq_zero, Matrix.transpose_zero, Matrix.zero_mulVec]
  · have h1 := finrank_range_mulVecLin_add_ker ν; have hC_ker := finrank_range_mulVecLin_add_ker Cᵀ
    have hrν := finrank_range_transpose_eq ν; have hcard := hC.card_eq_finrank_ker
    have hrC : Module.finrank K (LinearMap.range Cᵀ.mulVecLin) = Fintype.card ιC := by
      have h := finrank_range_transpose_eq C
      rw [LinearMap.finrank_range_of_inj (show Function.Injective C.mulVecLin from
        hC.mulVec_injective), Module.finrank_fintype_fun_eq_card] at h; exact h
    omega
end Field
end IsRightKernelMatrix

namespace IsLeftKernelMatrix
section Semiring
variable [Fintype σ] [CommSemiring K] {ν : Matrix σ ρ K} {D : Matrix σ ιD K}
theorem linearIndependent (hD : IsLeftKernelMatrix ν D) :
    LinearIndependent K (fun d i ↦ D i d) := hD.1
theorem span_eq_ker_transpose (hD : IsLeftKernelMatrix ν D) :
    Submodule.span K (Set.range fun d i ↦ D i d) = LinearMap.ker νᵀ.mulVecLin := hD.2
theorem range_mulVecLin (hD : IsLeftKernelMatrix ν D) [Fintype ιD] :
    LinearMap.range D.mulVecLin = LinearMap.ker νᵀ.mulVecLin :=
  IsRightKernelMatrix.range_mulVecLin hD
theorem mulVec_injective (hD : IsLeftKernelMatrix ν D) [Fintype ιD] :
    Function.Injective D.mulVec := IsRightKernelMatrix.mulVec_injective hD
theorem mulVec_col_transpose_eq_zero (hD : IsLeftKernelMatrix ν D) (d : ιD) :
    νᵀ *ᵥ (fun i ↦ D i d) = 0 := IsRightKernelMatrix.mulVec_col_eq_zero hD d
theorem transpose_mul_eq_zero (hD : IsLeftKernelMatrix ν D) : Dᵀ * ν = 0 := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (IsRightKernelMatrix.mul_eq_zero hD)
end Semiring
section Field
variable [Fintype σ] [Field K] {ν : Matrix σ ρ K} {D : Matrix σ ιD K}
theorem card_eq_finrank_ker_transpose [Fintype ιD] (hD : IsLeftKernelMatrix ν D) :
    Fintype.card ιD = Module.finrank K (LinearMap.ker νᵀ.mulVecLin) :=
  IsRightKernelMatrix.card_eq_finrank_ker hD
theorem range_eq_ker_transpose [Fintype ρ] (hD : IsLeftKernelMatrix ν D) :
    LinearMap.range ν.mulVecLin = LinearMap.ker Dᵀ.mulVecLin := by
  simpa only [Matrix.transpose_transpose] using
    IsRightKernelMatrix.range_transpose_eq_ker_transpose hD
theorem mem_range_iff_transpose_mulVec_eq_zero [Fintype ρ] (hD : IsLeftKernelMatrix ν D)
    (u : σ → K) : u ∈ LinearMap.range ν.mulVecLin ↔ Dᵀ *ᵥ u = 0 := by
  rw [hD.range_eq_ker_transpose, LinearMap.mem_ker, Matrix.mulVecLin_apply]
end Field
end IsLeftKernelMatrix

private theorem exists_basis_matrix_of_submodule {ι K : Type*} [Field K]
    (V : Submodule K (ι → K)) [Module.Finite K V] :
    ∃ B : Matrix ι (Fin (Module.finrank K V)) K,
      LinearIndependent K (fun c i ↦ B i c) ∧
        Submodule.span K (Set.range fun c i ↦ B i c) = V := by
  let b := Module.finBasis K V
  refine ⟨Matrix.of fun i c ↦ (b c : ι → K) i,
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype V), ?_⟩
  rw [show (Set.range fun c i ↦ Matrix.of (fun i c ↦ (b c : ι → K) i) i c) =
    V.subtype '' Set.range b from by ext x; simp [Set.mem_range],
    ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
/-- Existence of a right-kernel basis matrix over any field on `Fin (finrank (ker ν.mulVecLin))`. -/
theorem exists_isRightKernelMatrix [Fintype ρ] [Field K] (ν : Matrix σ ρ K) :
    ∃ C : Matrix ρ (Fin (Module.finrank K (LinearMap.ker ν.mulVecLin))) K,
      IsRightKernelMatrix ν C := exists_basis_matrix_of_submodule (LinearMap.ker ν.mulVecLin)
/-- Existence of a left-kernel basis matrix over any field on
`Fin (finrank (ker νᵀ.mulVecLin))`. -/
theorem exists_isLeftKernelMatrix [Fintype σ] [Field K] (ν : Matrix σ ρ K) :
    ∃ D : Matrix σ (Fin (Module.finrank K (LinearMap.ker νᵀ.mulVecLin))) K,
      IsLeftKernelMatrix ν D := exists_isRightKernelMatrix νᵀ
/-- Columns of a left-kernel matrix of `M.stoichiometricMatrixRing K` are stoichiometric first
integrals of `M`. -/
theorem IsLeftKernelMatrix.isStoichiometricFirstIntegral_col {κ R₀ : Type*} [Fintype σ]
    [CommRing K] {M : MassActionNetwork σ κ ρ R₀} {D : Matrix σ ιD K}
    (hD : IsLeftKernelMatrix (M.stoichiometricMatrixRing K) D) (d : ιD) :
    M.IsStoichiometricFirstIntegral (fun i ↦ D i d) := by
  rw [M.isStoichiometricFirstIntegral_iff_transpose_mulVec]; exact hD.mulVec_col_transpose_eq_zero d
/-- Over a commutative ring, `c : σ → K` is a stoichiometric first integral of `M` iff it lies in
the column span of any left-kernel matrix `D` of `M.stoichiometricMatrixRing K`. -/
theorem IsLeftKernelMatrix.isStoichiometricFirstIntegral_iff_mem_range {κ R₀ : Type*} [Fintype σ]
    [Fintype ιD] [CommRing K] {M : MassActionNetwork σ κ ρ R₀} {D : Matrix σ ιD K}
    (hD : IsLeftKernelMatrix (M.stoichiometricMatrixRing K) D) (c : σ → K) :
    M.IsStoichiometricFirstIntegral c ↔ c ∈ LinearMap.range D.mulVecLin := by
  rw [M.isStoichiometricFirstIntegral_iff_transpose_mulVec, hD.range_mulVecLin]; rfl
/-- **Squareness of the flux-augmented matrix**: if `C` and `D` are right- and left-kernel basis
matrices of `ν`, then `ρ ⊕ ιD` and `σ ⊕ ιC` have equal cardinality. -/
theorem card_sum_eq_card_sum_of_isKernelMatrix [Fintype σ] [Fintype ρ] [Fintype ιC]
    [Fintype ιD] [Field K] {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D) :
    Fintype.card (ρ ⊕ ιD) = Fintype.card (σ ⊕ ιC) := by
  have h1 := finrank_range_mulVecLin_add_ker ν; have h2 := finrank_range_mulVecLin_add_ker νᵀ
  have hr := finrank_range_transpose_eq ν
  rw [Fintype.card_sum, Fintype.card_sum, hC.card_eq_finrank_ker, hD.card_eq_finrank_ker_transpose]
  omega

private theorem exists_mul_eq_submatrix_of_span_eq {m n n' K : Type*} [Fintype n] [Field K]
    {A : Matrix m n K} {A' : Matrix m n' K}
    (hA'_li : LinearIndependent K (fun c i ↦ A' i c))
    (hspan : Submodule.span K (Set.range fun c i ↦ A' i c) =
      Submodule.span K (Set.range fun c i ↦ A i c)) (φ : n ≃ n') :
    ∃ P : Matrix n n K, A * P = A'.submatrix id φ ∧ Function.Injective P.mulVec := by
  classical
  have hcol : ∀ k : n, ∃ p : n → K, A *ᵥ p = fun i ↦ A' i (φ k) := fun k ↦ by
    change (fun i ↦ A' i (φ k)) ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]; change _ ∈ Submodule.span K (Set.range fun c i ↦ A i c)
    rw [← hspan]; exact Submodule.subset_span ⟨φ k, rfl⟩
  choose P hP using hcol; let M : Matrix n n K := Matrix.of fun c k ↦ P k c
  have hmul : A * M = A'.submatrix id φ := by
    ext i k; simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hP k) i
  have hA'_inj : Function.Injective (A'.submatrix id φ).mulVec :=
    Matrix.mulVec_injective_iff.mpr (hA'_li.comp φ φ.injective)
  refine ⟨M, hmul, fun x y hxy ↦ hA'_inj ?_⟩
  rw [← hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- **Basis-change invariance**: replacing `(C, D, e)` with any other kernel bases `(C', D', e')`
scales `det (fluxAugmentedSquare e R C D)` by a nonzero constant independent of `R`. -/
theorem exists_ne_zero_det_fluxAugmentedSquare_eq_mul {ιC' ιD' : Type*}
    [Fintype σ] [Fintype ρ] [Fintype ιD] [Fintype ιD']
    [DecidableEq ρ] [DecidableEq ιD] [DecidableEq ιD'] [Field K]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {C' : Matrix ρ ιC' K}
    {D : Matrix σ ιD K} {D' : Matrix σ ιD' K}
    (hC : IsRightKernelMatrix ν C) (hC' : IsRightKernelMatrix ν C')
    (hD : IsLeftKernelMatrix ν D) (hD' : IsLeftKernelMatrix ν D')
    (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (e' : ρ ⊕ ιD' ≃ σ ⊕ ιC') :
    ∃ κ : K, κ ≠ 0 ∧ ∀ R : Matrix ρ σ K,
      (fluxAugmentedSquare e' R C' D').det = κ * (fluxAugmentedSquare e R C D).det := by
  classical
  have : Finite ιC := hC.1.finite; have : Finite ιC' := hC'.1.finite
  cases nonempty_fintype ιC; cases nonempty_fintype ιC'
  let φC := Fintype.equivOfCardEq (hC.card_eq_finrank_ker.trans hC'.card_eq_finrank_ker.symm)
  let φD := Fintype.equivOfCardEq
    (hD.card_eq_finrank_ker_transpose.trans hD'.card_eq_finrank_ker_transpose.symm)
  obtain ⟨P, hP_mul, hP_inj⟩ := exists_mul_eq_submatrix_of_span_eq hC'.1 (hC'.2.trans hC.2.symm) φC
  obtain ⟨Q, hQ_mul, hQ_inj⟩ := exists_mul_eq_submatrix_of_span_eq hD'.1 (hD'.2.trans hD.2.symm) φD
  let ψRow := Equiv.sumCongr (Equiv.refl ρ) φD; let ψCol := Equiv.sumCongr (Equiv.refl σ) φC
  let e₀ := ψRow.trans (e'.trans ψCol.symm); let π : Equiv.Perm (ρ ⊕ ιD) := e₀.trans e.symm
  let L : Matrix (ρ ⊕ ιD) (ρ ⊕ ιD) K := Matrix.fromBlocks 1 0 0 Qᵀ
  let U : Matrix (σ ⊕ ιC) (σ ⊕ ιC) K := Matrix.fromBlocks 1 0 0 P
  let U' := U.submatrix e (π.trans e)
  refine ⟨L.det * ((Equiv.Perm.sign π : ℤ) : K) * U.det, ?_, fun R ↦ ?_⟩
  · have hPdet : P.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det P).mp (Matrix.mulVec_injective_iff_isUnit.mp hP_inj)).ne_zero
    have hQdet : Q.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.mulVec_injective_iff_isUnit.mp hQ_inj)).ne_zero
    have hsign : ((Equiv.Perm.sign π : ℤ) : K) ≠ 0 :=
      (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign π)).isUnit.ne_zero
    simp only [L, U, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_transpose, one_mul]
    exact mul_ne_zero (mul_ne_zero hQdet hsign) hPdet
  · have hmid : (fluxAugmentedMatrix R C' D').submatrix ψRow ψCol =
        L * fluxAugmentedMatrix R C D * U := by
      have h1 : (fluxAugmentedMatrix R C' D').submatrix ψRow ψCol =
          fluxAugmentedMatrix R (C'.submatrix id φC) (D'.submatrix id φD) := by
        ext (j | d) (i | c) <;> simp [ψRow, ψCol, fluxAugmentedMatrix]
      rw [h1, ← hP_mul, ← hQ_mul]
      simp only [fluxAugmentedMatrix, L, U, Matrix.fromBlocks_multiply, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_mul]
    have hsub : (fluxAugmentedSquare e' R C' D').submatrix ψRow ψRow =
        (L * fluxAugmentedMatrix R C D * U).submatrix id e₀ := by
      ext a b; simpa [fluxAugmentedSquare, ψRow, ψCol, e₀] using congrFun (congrFun hmid a) (e₀ b)
    have hfac : (L * fluxAugmentedMatrix R C D * U).submatrix id e₀ =
        L * fluxAugmentedSquare e R C D * U' := by
      ext a b; have he₀ : π.trans e = e₀ := by ext x; simp [π]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, U', fluxAugmentedSquare, he₀]
      exact (Fintype.sum_equiv e
        (fun x ↦ (∑ k, L a k * fluxAugmentedMatrix R C D k (e x)) * U (e x) (e₀ b))
        (fun c ↦ (∑ k, L a k * fluxAugmentedMatrix R C D k c) * U c (e₀ b)) (fun _ ↦ rfl)).symm
    have hU' : U'.det = (Equiv.Perm.sign π : ℤ) * U.det := by
      rw [show U' = (U.submatrix e e).submatrix id π from by ext a b; simp [U'],
        Matrix.det_permute', Matrix.det_submatrix_equiv_self]
    rw [← Matrix.det_submatrix_equiv_self ψRow (fluxAugmentedSquare e' R C' D'), hsub, hfac,
      Matrix.det_mul, Matrix.det_mul, hU']; ring

/-- Injectivity of `(fluxAugmentedMatrix R C D).mulVec` is independent of the choice of kernel
basis matrices `(C, D)`. -/
theorem fluxAugmentedMatrix_mulVec_injective_iff_of_isKernelMatrix {ιC' ιD' : Type*}
    [Fintype σ] [Fintype ρ] [Fintype ιC] [Fintype ιC'] [Field K]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {C' : Matrix ρ ιC' K}
    {D : Matrix σ ιD K} {D' : Matrix σ ιD' K}
    (hC : IsRightKernelMatrix ν C) (hC' : IsRightKernelMatrix ν C')
    (hD : IsLeftKernelMatrix ν D) (hD' : IsLeftKernelMatrix ν D') (R : Matrix ρ σ K) :
    Function.Injective (fluxAugmentedMatrix R C D).mulVec ↔
      Function.Injective (fluxAugmentedMatrix R C' D').mulVec := by
  classical
  have : Finite ιD := hD.1.finite; have : Finite ιD' := hD'.1.finite
  cases nonempty_fintype ιD; cases nonempty_fintype ιD'
  let e := Fintype.equivOfCardEq (card_sum_eq_card_sum_of_isKernelMatrix hC hD)
  let e' := Fintype.equivOfCardEq (card_sum_eq_card_sum_of_isKernelMatrix hC' hD')
  rw [← fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective R C D e,
    ← fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective R C' D' e']
  obtain ⟨κ, hκ, hdet⟩ := exists_ne_zero_det_fluxAugmentedSquare_eq_mul hC hC' hD hD' e e'
  rw [hdet R]; simp [hκ]
end KernelBases

/-! ## 2. Determinant Proportionality with the Reduced Jacobian -/

section DeterminantProportionality

/-- Existence of a stoichiometric basis `B` spanning `LinearMap.range ν.mulVecLin` and reduced
stoichiometric matrix `νRed` satisfying `B * νRed = ν` over any field. -/
theorem exists_stoichiometricBasis_factorization {σ ρ K : Type*} [Fintype ρ] [Field K]
    (ν : Matrix σ ρ K) :
    ∃ (B : Matrix σ (Fin (Module.finrank K (LinearMap.range ν.mulVecLin))) K)
      (νRed : Matrix (Fin (Module.finrank K (LinearMap.range ν.mulVecLin))) ρ K),
      LinearIndependent K (fun s i ↦ B i s) ∧
        Submodule.span K (Set.range fun s i ↦ B i s) = LinearMap.range ν.mulVecLin ∧
        B * νRed = ν := by
  classical
  let S := LinearMap.range ν.mulVecLin
  have : Module.Finite K S := Module.Finite.range ν.mulVecLin
  let b := Module.finBasis K S
  let B : Matrix σ (Fin (Module.finrank K S)) K := Matrix.of fun i k ↦ (b k : σ → K) i
  have hcol_mem (j : ρ) : (fun i ↦ ν i j) ∈ S :=
    ⟨Pi.single j 1, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  let νRed : Matrix (Fin (Module.finrank K S)) ρ K :=
    Matrix.of fun k j ↦ b.repr ⟨fun i ↦ ν i j, hcol_mem j⟩ k
  refine ⟨B, νRed, b.linearIndependent.map' S.subtype (Submodule.ker_subtype S), ?_, ?_⟩
  · rw [show (Set.range fun k i ↦ B i k) = S.subtype '' Set.range b from by
      ext x; simp [B, Set.mem_range], ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  · ext i j
    have hrepr := congrArg S.subtype (b.sum_repr ⟨fun i ↦ ν i j, hcol_mem j⟩)
    rw [map_sum] at hrepr; have hi := congrFun hrepr i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_subtype] at hi
    simpa [B, νRed, Matrix.mul_apply, mul_comm] using hi

private theorem det_transpose_mul_self_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (hM : Function.Injective M.mulVec) : 0 < (Mᵀ * M).det := by
  have hsymm : (Mᵀ * M).IsHermitian := by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  refine (Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_).det_pos
  have hMx : M *ᵥ x ≠ 0 := fun h ↦ hx (hM (h.trans (Matrix.mulVec_zero M).symm))
  have hsum : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ i : m, (M *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hsum]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hMx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private theorem det_fromRows_submatrix_ne_zero {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n] [DecidableEq m₁] [DecidableEq m₂]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (e : m₁ ⊕ m₂ ≃ n)
    (hAB : A * Bᵀ = 0) (hA : Function.Injective A.vecMul) (hB : Function.Injective B.vecMul) :
    ((Matrix.fromRows A B).submatrix id e).det ≠ 0 := by
  let M := Matrix.fromRows A B
  have hsq : ((M.submatrix id e).det) ^ 2 = (M * Mᵀ).det := by
    have hmul : (M.submatrix id e) * (M.submatrix id e)ᵀ = M * Mᵀ := by
      ext a b; simpa [Matrix.mul_apply] using Fintype.sum_equiv e
        (fun k ↦ M a (e k) * M b (e k)) (fun i ↦ M a i * M b i) (fun _ ↦ rfl)
    rw [sq, show (M.submatrix id e).det * (M.submatrix id e).det =
      (M.submatrix id e).det * (M.submatrix id e)ᵀ.det from by rw [Matrix.det_transpose],
      ← Matrix.det_mul, hmul]
  have hBA : B * Aᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAB
  have hgram : M * Mᵀ = Matrix.fromBlocks (A * Aᵀ) 0 0 (B * Bᵀ) := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]; simp [hAB, hBA]
  have hposA : 0 < (A * Aᵀ).det := by
    simpa [Matrix.transpose_transpose] using det_transpose_mul_self_pos Aᵀ
      (fun x y hxy ↦ hA (by simpa only [Matrix.mulVec_transpose] using hxy))
  have hposB : 0 < (B * Bᵀ).det := by
    simpa [Matrix.transpose_transpose] using det_transpose_mul_self_pos Bᵀ
      (fun x y hxy ↦ hB (by simpa only [Matrix.mulVec_transpose] using hxy))
  have hpos : 0 < ((M.submatrix id e).det) ^ 2 := by
    rw [hsq, hgram, Matrix.det_fromBlocks_zero₂₁]; exact mul_pos hposA hposB
  intro hz; rw [hz, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos

private theorem det_reducedJacobian_mul_eq {σ ρ ιC ιD ιS : Type*}
    [Fintype σ] [Fintype ρ] [Fintype ιC] [Fintype ιD] [Fintype ιS]
    [DecidableEq ρ] [DecidableEq ιC] [DecidableEq ιD] [DecidableEq ιS]
    {C : Matrix ρ ιC ℝ} {D : Matrix σ ιD ℝ} {B : Matrix σ ιS ℝ} {νRed : Matrix ιS ρ ℝ}
    (eρ : ιS ⊕ ιC ≃ ρ) (eσ : ιS ⊕ ιD ≃ σ) (hνRed_C : νRed * C = 0) (hD_B : Dᵀ * B = 0)
    (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ R : Matrix ρ σ ℝ,
      ((Dᵀ * D).det * (Cᵀ * C).det) * (νRed * R * B).det =
        (((Matrix.fromRows νRed Cᵀ).submatrix id eρ).det * s *
          ((Matrix.fromCols B D).submatrix eσ id).det) * (fluxAugmentedSquare e R C D).det := by
  let L₀ := (Matrix.fromRows νRed Cᵀ).submatrix id eρ
  let R₀ := (Matrix.fromCols B D).submatrix eσ id
  let L_mat : Matrix ((ιS ⊕ ιC) ⊕ ιD) ((ιS ⊕ ιC) ⊕ ιD) ℝ := Matrix.fromBlocks L₀ 0 0 1
  let R_mat : Matrix ((ιS ⊕ ιD) ⊕ ιC) ((ιS ⊕ ιD) ⊕ ιC) ℝ := Matrix.fromBlocks R₀ 0 0 1
  let f₁ := Equiv.sumCongr eρ (Equiv.refl ιD); let f₂ := Equiv.sumCongr eσ (Equiv.refl ιC)
  let eMid := f₁.trans (e.trans f₂.symm)
  let φCol := Equiv.sumCongr (Equiv.sumComm ιD ιS) (Equiv.refl ιC)
  let χ : (ιS ⊕ ιC) ⊕ ιD ≃ (ιS ⊕ ιD) ⊕ ιC := (Equiv.sumAssoc ιS ιC ιD).trans
    ((Equiv.sumCongr (Equiv.refl ιS) (Equiv.sumComm ιC ιD)).trans (Equiv.sumAssoc ιS ιD ιC).symm)
  let φRow := φCol.trans χ.symm; let π : Equiv.Perm ((ιS ⊕ ιD) ⊕ ιC) := χ.symm.trans eMid
  refine ⟨((Equiv.Perm.sign π.symm : ℤ) : ℝ),
    (Units.map (Int.castRingHom ℝ).toMonoidHom (Equiv.Perm.sign π.symm)).isUnit.ne_zero, fun R ↦ ?_⟩
  let M_mid := (fluxAugmentedMatrix R C D).submatrix f₁ f₂
  let T := (L_mat * M_mid * R_mat).submatrix φRow φCol
  have hbig : L_mat * M_mid * R_mat =
      Matrix.fromBlocks (Matrix.fromRows νRed Cᵀ) 0 0 1 * fluxAugmentedMatrix R C D *
        Matrix.fromBlocks (Matrix.fromCols B D) 0 0 1 := by
    have h1 : L_mat * M_mid = Matrix.fromBlocks (Matrix.fromRows νRed Cᵀ) 0 0 1 *
        (fluxAugmentedMatrix R C D).submatrix id f₂ := by
      ext a b; simp only [L_mat, M_mid, Matrix.mul_apply, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ (by rcases a with _ | _ <;> simp [f₁])
      simpa [L₀, f₁] using Fintype.sum_equiv eρ
        (fun k ↦ Matrix.fromBlocks L₀ 0 0 (1 : Matrix ιD ιD ℝ) a (.inl k) *
          fluxAugmentedMatrix R C D (.inl (eρ k)) (f₂ b))
        (fun j ↦ Matrix.fromBlocks (Matrix.fromRows νRed Cᵀ) 0 0 (1 : Matrix ιD ιD ℝ) a (.inl j) *
          fluxAugmentedMatrix R C D (.inl j) (f₂ b)) (fun k ↦ by rcases a with _ | _ <;> simp [L₀])
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]; congr 1; ext a b
    simp only [R_mat, Matrix.mul_apply, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ (by rcases b with _ | _ <;> simp [f₂])
    simpa [R₀, f₂] using Fintype.sum_equiv eσ
      (fun k ↦ fluxAugmentedMatrix R C D a (.inl (eσ k)) *
        Matrix.fromBlocks R₀ 0 0 (1 : Matrix ιC ιC ℝ) (.inl k) b)
      (fun i ↦ fluxAugmentedMatrix R C D a (.inl i) *
        Matrix.fromBlocks (Matrix.fromCols B D) 0 0 (1 : Matrix ιC ιC ℝ) (.inl i) b)
      (fun k ↦ by rcases b with _ | _ <;> simp [R₀])
  have hT_blk : T = Matrix.fromBlocks (Matrix.fromBlocks (Dᵀ * D) 0 (νRed * R * D) (νRed * R * B))
      0 (Matrix.fromCols (Cᵀ * R * D) (Cᵀ * R * B)) (Cᵀ * C) := by
    have hprod : Matrix.fromBlocks (Matrix.fromRows νRed Cᵀ) 0 0 1 * fluxAugmentedMatrix R C D *
        Matrix.fromBlocks (Matrix.fromCols B D) 0 0 1 = Matrix.fromBlocks
          (Matrix.fromBlocks (νRed * R * B) (νRed * R * D) (Cᵀ * R * B) (Cᵀ * R * D))
          (Matrix.fromRows 0 (Cᵀ * C)) (Matrix.fromCols 0 (Dᵀ * D)) 0 := by
      simp only [fluxAugmentedMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.fromRows_mul,
        Matrix.mul_fromCols, hνRed_C, hD_B]
      congr 1; ext (s | c) (s' | d) <;> simp [Matrix.mul_assoc]
    change (L_mat * M_mid * R_mat).submatrix φRow φCol = _
    rw [hbig, hprod]; ext ((d | s) | c) ((d' | s') | c') <;> simp [φRow, φCol, χ]
  have hsub : T.submatrix φRow.symm φRow.symm =
      L_mat * (M_mid.submatrix id eMid) * (R_mat.submatrix eMid χ) := by
    ext a b; simp only [T, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, Matrix.mul_apply]
    rw [show φCol (φRow.symm b) = χ b from by rcases b with ((s | c) | d) <;> rfl]
    exact (Fintype.sum_equiv eMid
      (fun x ↦ (∑ k, L_mat a k * M_mid k (eMid x)) * R_mat (eMid x) (χ b))
      (fun y ↦ (∑ k, L_mat a k * M_mid k y) * R_mat y (χ b)) (fun _ ↦ rfl)).symm
  have hdetT : T.det = (Dᵀ * D).det * (νRed * R * B).det * (Cᵀ * C).det := by
    rw [hT_blk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  have hdetT2 : T.det = L₀.det * ((Equiv.Perm.sign π.symm : ℤ) : ℝ) * R₀.det *
      (fluxAugmentedSquare e R C D).det := by
    rw [← Matrix.det_submatrix_equiv_self φRow.symm T, hsub, Matrix.det_mul, Matrix.det_mul,
      show (M_mid.submatrix id eMid).det = (fluxAugmentedSquare e R C D).det from by
        rw [show M_mid.submatrix id eMid = (fluxAugmentedSquare e R C D).submatrix f₁ f₁ from by
          ext a b; simp [M_mid, eMid, fluxAugmentedSquare], Matrix.det_submatrix_equiv_self],
      show (R_mat.submatrix eMid χ).det = ((Equiv.Perm.sign π.symm : ℤ) : ℝ) * R_mat.det from by
        rw [show R_mat.submatrix eMid χ = ((R_mat.submatrix id π.symm).submatrix eMid eMid) from by
          ext a b; simp [π], Matrix.det_submatrix_equiv_self, Matrix.det_permute']]
    simp only [L_mat, R_mat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; ring
  linear_combination hdetT2 - hdetT

section DetPropMain
variable {σ ρ ιC ιD : Type*} [Fintype σ] [Fintype ρ] [Fintype ιD] [DecidableEq ρ] [DecidableEq ιD]

/-- **Determinant proportionality with the reduced Jacobian** (Huang et al. 2025): over `ℝ`, for any
stoichiometric matrix `ν`, kernel basis matrices `(C, D)`, stoichiometric basis `B` with
`B * νRed = ν`, and square reindexing `e`, there exists `κ ≠ 0` independent of `R` such that
`(νRed * R * B).det = κ * (fluxAugmentedSquare e R C D).det` for every `R`. -/
theorem exists_ne_zero_det_reducedJacobian_eq_mul_det_fluxAugmentedSquare {ιS : Type*}
    [Fintype ιS] [DecidableEq ιS] {ν : Matrix σ ρ ℝ} {C : Matrix ρ ιC ℝ} {D : Matrix σ ιD ℝ}
    {B : Matrix σ ιS ℝ} {νRed : Matrix ιS ρ ℝ}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (hB_li : LinearIndependent ℝ (fun s i ↦ B i s))
    (hB_span : Submodule.span ℝ (Set.range fun s i ↦ B i s) = LinearMap.range ν.mulVecLin)
    (hB_fac : B * νRed = ν) (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ R : Matrix ρ σ ℝ,
      (νRed * R * B).det = κ * (fluxAugmentedSquare e R C D).det := by
  classical
  have : Finite ιC := hC.1.finite; cases nonempty_fintype ιC
  have hcardS : Fintype.card ιS = Module.finrank ℝ (LinearMap.range ν.mulVecLin) := by
    rw [← hB_span, finrank_span_eq_card hB_li]
  let eρ : ιS ⊕ ιC ≃ ρ := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, hcardS, hC.card_eq_finrank_ker]; exact finrank_range_mulVecLin_add_ker ν)
  let eσ : ιS ⊕ ιD ≃ σ := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, hcardS, hD.card_eq_finrank_ker_transpose, ← finrank_range_transpose_eq ν]
    exact finrank_range_mulVecLin_add_ker νᵀ)
  have hB_inj : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hB_li
  have hνRed_C : νRed * C = 0 := by
    ext s c; refine congrFun (hB_inj ((?_ : B *ᵥ (fun s' ↦ (νRed * C) s' c) = 0).trans
      (Matrix.mulVec_zero B).symm)) s
    have hBνC : B * (νRed * C) = 0 := by rw [← Matrix.mul_assoc, hB_fac, hC.mul_eq_zero]
    ext i; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hBνC i) c
  have hD_B : Dᵀ * B = 0 := by
    ext d s
    have hs : Dᵀ *ᵥ (fun i ↦ B i s) = 0 := (hD.mem_range_iff_transpose_mulVec_eq_zero _).mp
      (by rw [← hB_span]; exact Submodule.subset_span ⟨s, rfl⟩)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hs d
  have hνRed_vecMul_inj : Function.Injective νRed.vecMul := fun z₁ z₂ hz ↦ sub_eq_zero.mp <| by
    have hBy : B *ᵥ (z₁ - z₂) ∈ LinearMap.range ν.mulVecLin := by
      rw [← hB_span]; change B *ᵥ _ ∈ Submodule.span ℝ (Set.range B.col)
      rw [← Matrix.range_mulVecLin]; exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := hBy
    have hx' : νRed *ᵥ x = z₁ - z₂ := hB_inj (by rw [Matrix.mulVec_mulVec, hB_fac]; exact hx)
    have hdot : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) = 0 := by
      have hdm := Matrix.dotProduct_mulVec (z₁ - z₂) νRed x
      rwa [hx', Matrix.sub_vecMul, sub_eq_zero.mpr hz, zero_dotProduct] at hdm
    ext s; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
      (by simpa [dotProduct, sq] using hdot) s (Finset.mem_univ s))
  obtain ⟨s, hs, hmul⟩ := det_reducedJacobian_mul_eq eρ eσ hνRed_C hD_B e
  have hL₀_det : ((Matrix.fromRows νRed Cᵀ).submatrix id eρ).det ≠ 0 :=
    det_fromRows_submatrix_ne_zero νRed Cᵀ eρ (by simpa using hνRed_C) hνRed_vecMul_inj
      fun x y hxy ↦ hC.mulVec_injective (by simpa [Matrix.vecMul_transpose] using hxy)
  have hR₀_det : ((Matrix.fromCols B D).submatrix eσ id).det ≠ 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_fromCols]
    exact det_fromRows_submatrix_ne_zero Bᵀ Dᵀ eσ
      (by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hD_B)
      (fun x y hxy ↦ hB_inj (by simpa [Matrix.vecMul_transpose] using hxy))
      (fun x y hxy ↦ hD.mulVec_injective (by simpa [Matrix.vecMul_transpose] using hxy))
  have hdenom : (Dᵀ * D).det * (Cᵀ * C).det ≠ 0 :=
    mul_ne_zero (det_transpose_mul_self_pos D hD.mulVec_injective).ne'
      (det_transpose_mul_self_pos C hC.mulVec_injective).ne'
  refine ⟨(((Matrix.fromRows νRed Cᵀ).submatrix id eρ).det * s *
      ((Matrix.fromCols B D).submatrix eσ id).det) / ((Dᵀ * D).det * (Cᵀ * C).det),
    div_ne_zero (mul_ne_zero (mul_ne_zero hL₀_det hs) hR₀_det) hdenom, fun R ↦ ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hdenom]; linear_combination hmul R

/-- Singularity equivalence between `νRed * R * B` and `fluxAugmentedSquare e R C D` over `ℝ`. -/
theorem det_reducedJacobian_eq_zero_iff_det_fluxAugmentedSquare_eq_zero {ιS : Type*}
    [Fintype ιS] [DecidableEq ιS] {ν : Matrix σ ρ ℝ} {C : Matrix ρ ιC ℝ} {D : Matrix σ ιD ℝ}
    {B : Matrix σ ιS ℝ} {νRed : Matrix ιS ρ ℝ}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (hB_li : LinearIndependent ℝ (fun s i ↦ B i s))
    (hB_span : Submodule.span ℝ (Set.range fun s i ↦ B i s) = LinearMap.range ν.mulVecLin)
    (hB_fac : B * νRed = ν) (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (R : Matrix ρ σ ℝ) :
    (νRed * R * B).det = 0 ↔ (fluxAugmentedSquare e R C D).det = 0 := by
  obtain ⟨κ, hκ, hdet⟩ :=
    exists_ne_zero_det_reducedJacobian_eq_mul_det_fluxAugmentedSquare hC hD hB_li hB_span hB_fac e
  rw [hdet R, mul_eq_zero]; simp [hκ]

/-- **Determinant proportionality without conservation laws** (Okada--Mochizuki 2018): when
`IsEmpty ιD`, there exists `κ ≠ 0` independent of `R` such that
`(ν * R).det = κ * (fluxAugmentedSquare e R C D).det` for every `R`. -/
theorem exists_ne_zero_det_jacobian_eq_mul_det_fluxAugmentedSquare [DecidableEq σ]
    {ν : Matrix σ ρ ℝ} {C : Matrix ρ ιC ℝ} {D : Matrix σ ιD ℝ}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D) [IsEmpty ιD]
    (e : ρ ⊕ ιD ≃ σ ⊕ ιC) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ R : Matrix ρ σ ℝ,
      (ν * R).det = κ * (fluxAugmentedSquare e R C D).det := by
  have hspan_top : LinearMap.range ν.mulVecLin = ⊤ := by
    rw [hD.range_eq_ker_transpose, Submodule.eq_top_iff']
    intro u; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext d
    exact IsEmpty.elim inferInstance d
  have h1_li : LinearIndependent ℝ (fun s i ↦ (1 : Matrix σ σ ℝ) i s) := by
    change LinearIndependent ℝ (1 : Matrix σ σ ℝ).col
    rw [← Matrix.mulVec_injective_iff]; intro x y hxy; simpa using hxy
  have h1_span : Submodule.span ℝ (Set.range fun s i ↦ (1 : Matrix σ σ ℝ) i s) =
      LinearMap.range ν.mulVecLin := by
    change Submodule.span ℝ (Set.range (1 : Matrix σ σ ℝ).col) = LinearMap.range ν.mulVecLin
    rw [hspan_top, ← Matrix.range_mulVecLin, Matrix.mulVecLin_one, LinearMap.range_id]
  obtain ⟨κ, hκ, hdet⟩ := exists_ne_zero_det_reducedJacobian_eq_mul_det_fluxAugmentedSquare
    hC hD h1_li h1_span (Matrix.one_mul ν) e
  exact ⟨κ, hκ, fun R ↦ by simpa only [Matrix.mul_one] using hdet R⟩

/-- Singularity equivalence between `ν * R` and `fluxAugmentedSquare e R C D` when `IsEmpty ιD`. -/
theorem det_jacobian_eq_zero_iff_det_fluxAugmentedSquare_eq_zero [DecidableEq σ]
    {ν : Matrix σ ρ ℝ} {C : Matrix ρ ιC ℝ} {D : Matrix σ ιD ℝ}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D) [IsEmpty ιD]
    (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (R : Matrix ρ σ ℝ) :
    (ν * R).det = 0 ↔ (fluxAugmentedSquare e R C D).det = 0 := by
  obtain ⟨κ, hκ, hdet⟩ := exists_ne_zero_det_jacobian_eq_mul_det_fluxAugmentedSquare hC hD e
  rw [hdet R, mul_eq_zero]; simp [hκ]
end DetPropMain
end DeterminantProportionality

/-! ## 3. Left and Right Null-Vector Correspondence -/

section NullVectors
variable {σ ρ ιC ιD K : Type*} [Fintype σ] [Fintype ρ] [Field K]

/-- **Right null-vector correspondence (forward)**: any right null vector `Sum.elim u v` of
`fluxAugmentedMatrix R C D` satisfies `R *ᵥ u + C *ᵥ v = 0`, `Dᵀ *ᵥ u = 0`,
`u ∈ LinearMap.range ν.mulVecLin`, and `(ν * R) *ᵥ u = 0`. -/
theorem jacobian_mulVec_eq_zero_of_fluxAugmented_mulVec_eq_zero [Fintype ιC]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (R : Matrix ρ σ K) {u : σ → K} {v : ιC → K}
    (hnull : fluxAugmentedMatrix R C D *ᵥ Sum.elim u v = 0) :
    R *ᵥ u + C *ᵥ v = 0 ∧ Dᵀ *ᵥ u = 0 ∧ u ∈ LinearMap.range ν.mulVecLin ∧ (ν * R) *ᵥ u = 0 := by
  obtain ⟨hRC, hDu⟩ := (fluxAugmentedMatrix_mulVec_eq_zero_iff R C D u v).mp hnull
  refine ⟨hRC, hDu, (hD.mem_range_iff_transpose_mulVec_eq_zero u).mpr hDu, ?_⟩
  have hmul : ν *ᵥ (R *ᵥ u + C *ᵥ v) = 0 := by rw [hRC, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC.mul_eq_zero,
    Matrix.zero_mulVec, add_zero] at hmul

/-- **Right null-vector correspondence (converse)**: every stoichiometric-class null vector
`u ∈ LinearMap.range ν.mulVecLin` of `ν * R` lifts to `fluxAugmentedMatrix R C D`. -/
theorem exists_fluxAugmented_mulVec_eq_zero_of_jacobian_mulVec_eq_zero [Fintype ιC]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (R : Matrix ρ σ K) {u : σ → K}
    (hu : u ∈ LinearMap.range ν.mulVecLin) (hJ : (ν * R) *ᵥ u = 0) :
    ∃ v : ιC → K, fluxAugmentedMatrix R C D *ᵥ Sum.elim u v = 0 := by
  obtain ⟨v, hv⟩ := (hC.mem_ker_iff_exists_mulVec _).mp (show -(R *ᵥ u) ∈ LinearMap.ker ν.mulVecLin
    by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hJ,
      neg_zero])
  refine ⟨v, (fluxAugmentedMatrix_mulVec_eq_zero_iff R C D u v).mpr
    ⟨by rw [hv, add_neg_cancel], ?_⟩⟩
  obtain ⟨y, rfl⟩ := hu
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hD.transpose_mul_eq_zero, Matrix.zero_mulVec]

/-- **Left null-vector decomposition and Sotomayor contraction** (Okada et al. 2021): any left
null vector `Sum.elim wR wD` of `fluxAugmentedMatrix R C D` satisfies `wR ᵥ* C = 0`, lifts as
`wR = νᵀ *ᵥ w`, annihilates `LinearMap.range ν.mulVecLin`, and satisfies
`w ⬝ᵥ (ν *ᵥ g) = wR ⬝ᵥ g`. -/
theorem exists_leftNullVec_eq_transpose_mulVec [Fintype ιD]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (R : Matrix ρ σ K) {wR : ρ → K} {wD : ιD → K}
    (hnull : Sum.elim wR wD ᵥ* fluxAugmentedMatrix R C D = 0) :
    wR ᵥ* C = 0 ∧ ∃ w : σ → K, wR = νᵀ *ᵥ w ∧
      (∀ v ∈ LinearMap.range ν.mulVecLin, (w ᵥ* (ν * R)) ⬝ᵥ v = 0) ∧
      (∀ g : ρ → K, w ⬝ᵥ (ν *ᵥ g) = wR ⬝ᵥ g) := by
  obtain ⟨hRD, hwC⟩ := (vecMul_fluxAugmentedMatrix_eq_zero_iff R C D wR wD).mp hnull
  obtain ⟨w, hw⟩ : wR ∈ LinearMap.range νᵀ.mulVecLin := by
    rw [hC.range_transpose_eq_ker_transpose, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]; exact hwC
  have hwR' : w ᵥ* ν = wR := (Matrix.mulVec_transpose ν w).symm.trans hw
  refine ⟨hwC, w, hw.symm, ?_, fun g ↦ by rw [Matrix.dotProduct_mulVec, hwR']⟩
  rintro _ ⟨y, rfl⟩
  rw [show w ᵥ* (ν * R) = -(wD ᵥ* Dᵀ) from by
    rw [← Matrix.vecMul_vecMul, hwR']; exact eq_neg_of_add_eq_zero_left hRD,
    Matrix.mulVecLin_apply, neg_dotProduct, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hD.transpose_mul_eq_zero, Matrix.zero_mulVec, dotProduct_zero, neg_zero]

/-- Left null-vector decomposition when `IsEmpty ιD`: `w ᵥ* (ν * R) = 0` holds globally. -/
theorem exists_leftNullVec_eq_transpose_mulVec_of_isEmpty [Fintype ιD]
    {ν : Matrix σ ρ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    (hC : IsRightKernelMatrix ν C) [IsEmpty ιD]
    (R : Matrix ρ σ K) {wR : ρ → K} {wD : ιD → K}
    (hnull : Sum.elim wR wD ᵥ* fluxAugmentedMatrix R C D = 0) :
    wR ᵥ* C = 0 ∧ ∃ w : σ → K, wR = νᵀ *ᵥ w ∧ w ᵥ* (ν * R) = 0 ∧
      (∀ g : ρ → K, w ⬝ᵥ (ν *ᵥ g) = wR ⬝ᵥ g) := by
  obtain ⟨hRD, hwC⟩ := (vecMul_fluxAugmentedMatrix_eq_zero_iff R C D wR wD).mp hnull
  rw [show wD = 0 from funext fun d ↦ IsEmpty.elim inferInstance d, Matrix.zero_vecMul,
    add_zero] at hRD
  obtain ⟨w, hw⟩ : wR ∈ LinearMap.range νᵀ.mulVecLin := by
    rw [hC.range_transpose_eq_ker_transpose, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]; exact hwC
  have hwR' : w ᵥ* ν = wR := (Matrix.mulVec_transpose ν w).symm.trans hw
  exact ⟨hwC, w, hw.symm, by rw [← Matrix.vecMul_vecMul, hwR', hRD],
    fun g ↦ by rw [Matrix.dotProduct_mulVec, hwR']⟩
end NullVectors

/-! ## 4. Buffering Structures, Block Triangularization, and the Law of Localization -/

section BufferingStructure
variable {σ ρ K : Type*}

/-- Output-completeness of `(ΓS, ΓR)` for `R`: species in `ΓS` do not affect fluxes outside
`ΓR`. -/
def IsOutputComplete [Zero K] (R : Matrix ρ σ K) (ΓS : Finset σ) (ΓR : Finset ρ) : Prop :=
  ∀ j ∉ ΓR, ∀ i ∈ ΓS, R j i = 0
theorem isOutputComplete_def [Zero K] (R : Matrix ρ σ K) (ΓS : Finset σ) (ΓR : Finset ρ) :
    IsOutputComplete R ΓS ΓR ↔ ∀ j ∉ ΓR, ∀ i ∈ ΓS, R j i = 0 := Iff.rfl
@[simp] theorem isOutputComplete_empty_left [Zero K] (R : Matrix ρ σ K) (ΓR : Finset ρ) :
    IsOutputComplete R ∅ ΓR := fun _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim
@[simp] theorem isOutputComplete_univ_right [Fintype ρ] [Zero K] (R : Matrix ρ σ K)
    (ΓS : Finset σ) : IsOutputComplete R ΓS Finset.univ := fun j hj ↦ (hj (Finset.mem_univ j)).elim
theorem mulVec_eq_zero_of_isOutputComplete [Fintype σ] [NonUnitalNonAssocSemiring K]
    {R : Matrix ρ σ K} {ΓS : Finset σ} {ΓR : Finset ρ}
    (hOut : IsOutputComplete R ΓS ΓR) {u : σ → K} (hu : ∀ i ∉ ΓS, u i = 0)
    {j : ρ} (hj : j ∉ ΓR) : (R *ᵥ u) j = 0 := by
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ ΓS
  · rw [hOut j hj i hi, zero_mul]
  · rw [hu i hi, mul_zero]

section InternalCycle
variable [Fintype ρ] [CommSemiring K] (ν : Matrix σ ρ K)
/-- Submodule of right-kernel (cycle) vectors of `ν` supported inside `ΓR`. -/
def internalCycleSubmodule (ΓR : Finset ρ) : Submodule K (ρ → K) where
  carrier := {v | v ∈ LinearMap.ker ν.mulVecLin ∧ ∀ j ∉ ΓR, v j = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨hv, hvs⟩ ⟨hw, hws⟩ ↦
    ⟨Submodule.add_mem _ hv hw, fun j hj ↦ by simp [hvs j hj, hws j hj]⟩
  smul_mem' := fun a _ ⟨hv, hvs⟩ ↦ ⟨Submodule.smul_mem _ a hv, fun j hj ↦ by simp [hvs j hj]⟩
@[simp, grind =] theorem mem_internalCycleSubmodule (ΓR : Finset ρ) (v : ρ → K) :
    v ∈ internalCycleSubmodule ν ΓR ↔ v ∈ LinearMap.ker ν.mulVecLin ∧ ∀ j ∉ ΓR, v j = 0 := Iff.rfl
theorem internalCycleSubmodule_le_ker (ΓR : Finset ρ) :
    internalCycleSubmodule ν ΓR ≤ LinearMap.ker ν.mulVecLin := fun _ hv ↦ hv.1
@[simp, grind =] theorem internalCycleSubmodule_empty : internalCycleSubmodule ν ∅ = ⊥ := by
  ext v; simp only [mem_internalCycleSubmodule, Finset.notMem_empty, not_false_eq_true,
    forall_const, Submodule.mem_bot, funext_iff, Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [LinearMap.mem_ker, show v = 0 from funext h, map_zero], h⟩⟩
@[simp, grind =] theorem internalCycleSubmodule_univ :
    internalCycleSubmodule ν Finset.univ = LinearMap.ker ν.mulVecLin := by ext v; simp
end InternalCycle

section ExternalConserved
variable [Fintype σ] [CommSemiring K] (ν : Matrix σ ρ K)
/-- Submodule of left-kernel (conservation-law) vectors of `ν` supported outside `ΓS`. -/
def externalConservedSubmodule (ΓS : Finset σ) : Submodule K (σ → K) where
  carrier := {d | d ∈ LinearMap.ker νᵀ.mulVecLin ∧ ∀ i ∈ ΓS, d i = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨hd₁, hs₁⟩ ⟨hd₂, hs₂⟩ ↦
    ⟨Submodule.add_mem _ hd₁ hd₂, fun i hi ↦ by simp [hs₁ i hi, hs₂ i hi]⟩
  smul_mem' := fun a _ ⟨hd, hs⟩ ↦ ⟨Submodule.smul_mem _ a hd, fun i hi ↦ by simp [hs i hi]⟩
@[simp, grind =] theorem mem_externalConservedSubmodule (ΓS : Finset σ) (d : σ → K) :
    d ∈ externalConservedSubmodule ν ΓS ↔ d ∈ LinearMap.ker νᵀ.mulVecLin ∧ ∀ i ∈ ΓS, d i = 0 :=
  Iff.rfl
theorem externalConservedSubmodule_le_ker_transpose (ΓS : Finset σ) :
    externalConservedSubmodule ν ΓS ≤ LinearMap.ker νᵀ.mulVecLin := fun _ hd ↦ hd.1
@[simp, grind =] theorem externalConservedSubmodule_empty :
    externalConservedSubmodule ν ∅ = LinearMap.ker νᵀ.mulVecLin := by ext d; simp
@[simp, grind =] theorem externalConservedSubmodule_univ :
    externalConservedSubmodule ν Finset.univ = ⊥ := by
  ext d; simp only [mem_externalConservedSubmodule, Finset.mem_univ, forall_const,
    Submodule.mem_bot, funext_iff, Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [LinearMap.mem_ker, show d = 0 from funext h, map_zero], h⟩⟩
/-- Restriction of left-kernel (conservation-law) vectors `ker νᵀ.mulVecLin` to `ΓS`. -/
def conservedRestrictMap (ΓS : Finset σ) : LinearMap.ker νᵀ.mulVecLin →ₗ[K] (ΓS → K) where
  toFun d i := (d : σ → K) i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem conservedRestrictMap_apply (ΓS : Finset σ)
    (d : LinearMap.ker νᵀ.mulVecLin) (i : ΓS) :
    conservedRestrictMap ν ΓS d i = (d : σ → K) i.1 := rfl
end ExternalConserved

section InternalCycleDim
variable [Fintype ρ] [Field K] (ν : Matrix σ ρ K)
/-- Dimension `|c(ΓR)|` of internal stoichiometric cycles supported inside `ΓR`. -/
noncomputable def internalCycleDim (ΓR : Finset ρ) : ℕ :=
  Module.finrank K (internalCycleSubmodule ν ΓR)
theorem internalCycleDim_def (ΓR : Finset ρ) :
    internalCycleDim ν ΓR = Module.finrank K (internalCycleSubmodule ν ΓR) := rfl
theorem internalCycleDim_le_finrank_ker (ΓR : Finset ρ) :
    internalCycleDim ν ΓR ≤ Module.finrank K (LinearMap.ker ν.mulVecLin) :=
  Submodule.finrank_mono (internalCycleSubmodule_le_ker ν ΓR)
theorem internalCycleDim_le_card (ΓR : Finset ρ) : internalCycleDim ν ΓR ≤ ΓR.card := by
  let rest : internalCycleSubmodule ν ΓR →ₗ[K] (ΓR → K) :=
    { toFun := fun v j ↦ (v : ρ → K) j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective rest := fun v₁ v₂ h ↦ by
    ext j; by_cases hj : j ∈ ΓR
    · exact congrFun h ⟨j, hj⟩
    · rw [v₁.2.2 j hj, v₂.2.2 j hj]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
@[simp, grind =] theorem internalCycleDim_empty : internalCycleDim ν (∅ : Finset ρ) = 0 := by
  rw [internalCycleDim_def, internalCycleSubmodule_empty, finrank_bot]
@[simp, grind =] theorem internalCycleDim_univ :
    internalCycleDim ν (Finset.univ : Finset ρ) = Module.finrank K (LinearMap.ker ν.mulVecLin) := by
  rw [internalCycleDim_def, internalCycleSubmodule_univ]
end InternalCycleDim

section ActiveConservedDim
variable [Fintype σ] [Field K] (ν : Matrix σ ρ K)
/-- Number of independent conservation laws active on `ΓS` (projection rank onto `ΓS`). -/
noncomputable def activeConservedDim (ΓS : Finset σ) : ℕ :=
  Module.finrank K (LinearMap.ker νᵀ.mulVecLin) -
    Module.finrank K (externalConservedSubmodule ν ΓS)
theorem activeConservedDim_def (ΓS : Finset σ) :
    activeConservedDim ν ΓS = Module.finrank K (LinearMap.ker νᵀ.mulVecLin) -
      Module.finrank K (externalConservedSubmodule ν ΓS) := rfl
theorem finrank_externalConservedSubmodule_le (ΓS : Finset σ) :
    Module.finrank K (externalConservedSubmodule ν ΓS) ≤
      Module.finrank K (LinearMap.ker νᵀ.mulVecLin) :=
  Submodule.finrank_mono (externalConservedSubmodule_le_ker_transpose ν ΓS)
theorem activeConservedDim_le_finrank_ker_transpose (ΓS : Finset σ) :
    activeConservedDim ν ΓS ≤ Module.finrank K (LinearMap.ker νᵀ.mulVecLin) := Nat.sub_le _ _
theorem activeConservedDim_eq_zero_of_isEmpty {ιD : Type*} [IsEmpty ιD]
    {ν : Matrix σ ρ K} {D : Matrix σ ιD K} (hD : IsLeftKernelMatrix ν D) (ΓS : Finset σ) :
    activeConservedDim ν ΓS = 0 := by
  let _ : Fintype ιD := Fintype.ofIsEmpty
  have hle := activeConservedDim_le_finrank_ker_transpose ν ΓS
  rw [← hD.card_eq_finrank_ker_transpose, Fintype.card_eq_zero] at hle; omega
/-- Exact identification of `activeConservedDim` with the dimension of the restriction of
`ker νᵀ.mulVecLin` to `ΓS → K`, proving zero natural-number clamping. -/
theorem activeConservedDim_eq_finrank_range_restrict (ΓS : Finset σ) :
    activeConservedDim ν ΓS = Module.finrank K (LinearMap.range (conservedRestrictMap ν ΓS)) := by
  let e : LinearMap.ker (conservedRestrictMap ν ΓS) ≃ₗ[K] externalConservedSubmodule ν ΓS :=
    { toFun := fun d ↦ ⟨(d : σ → K), d.1.2, fun i hi ↦ congrFun d.2 ⟨i, hi⟩⟩
      invFun := fun d ↦ ⟨⟨(d : σ → K), d.2.1⟩, funext fun i ↦ d.2.2 i.1 i.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrm := LinearMap.finrank_range_add_finrank_ker (conservedRestrictMap ν ΓS)
  rw [e.finrank_eq] at hrm; rw [activeConservedDim_def]; omega
theorem activeConservedDim_le_card (ΓS : Finset σ) : activeConservedDim ν ΓS ≤ ΓS.card := by
  rw [activeConservedDim_eq_finrank_range_restrict]
  exact (Submodule.finrank_le _).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
@[simp, grind =] theorem activeConservedDim_empty : activeConservedDim ν (∅ : Finset σ) = 0 := by
  rw [activeConservedDim_def, externalConservedSubmodule_empty, Nat.sub_self]
@[simp, grind =] theorem activeConservedDim_univ :
    activeConservedDim ν (Finset.univ : Finset σ) =
      Module.finrank K (LinearMap.ker νᵀ.mulVecLin) := by
  rw [activeConservedDim_def, externalConservedSubmodule_univ, finrank_bot, Nat.sub_zero]
end ActiveConservedDim

section BlockTriangularAndLocalization
variable [Fintype σ] [Fintype ρ] [Field K]
/-- Topological buffering index
`-λ(Γ) = |ΓS| - |ΓR| + dim c(ΓR) - d_active(ΓS)` of a subnetwork `(ΓS, ΓR)`. -/
noncomputable def bufferingIndex (ν : Matrix σ ρ K) (ΓS : Finset σ) (ΓR : Finset ρ) : ℤ :=
  (ΓS.card : ℤ) - (ΓR.card : ℤ) + (internalCycleDim ν ΓR : ℤ) - (activeConservedDim ν ΓS : ℤ)
theorem bufferingIndex_def (ν : Matrix σ ρ K) (ΓS : Finset σ) (ΓR : Finset ρ) :
    bufferingIndex ν ΓS ΓR = (ΓS.card : ℤ) - (ΓR.card : ℤ) +
      (internalCycleDim ν ΓR : ℤ) - (activeConservedDim ν ΓS : ℤ) := rfl
@[simp, grind =] theorem bufferingIndex_empty (ν : Matrix σ ρ K) :
    bufferingIndex ν (∅ : Finset σ) (∅ : Finset ρ) = 0 := by simp [bufferingIndex]
@[simp, grind =] theorem bufferingIndex_univ (ν : Matrix σ ρ K) :
    bufferingIndex ν (Finset.univ : Finset σ) (Finset.univ : Finset ρ) = 0 := by
  have h1 := finrank_range_mulVecLin_add_ker ν; have h2 := finrank_range_mulVecLin_add_ker νᵀ
  have hr := finrank_range_transpose_eq ν
  simp only [bufferingIndex, Finset.card_univ, internalCycleDim_univ, activeConservedDim_univ]
  omega
/-- A subnetwork `(ΓS, ΓR)` is a **buffering structure** for `(ν, R)` if it is output-complete
and has vanishing buffering index. -/
def IsBufferingStructure (ν : Matrix σ ρ K) (R : Matrix ρ σ K) (ΓS : Finset σ)
    (ΓR : Finset ρ) : Prop :=
  IsOutputComplete R ΓS ΓR ∧ bufferingIndex ν ΓS ΓR = 0
theorem isBufferingStructure_def (ν : Matrix σ ρ K) (R : Matrix ρ σ K) (ΓS : Finset σ)
    (ΓR : Finset ρ) :
    IsBufferingStructure ν R ΓS ΓR ↔
      IsOutputComplete R ΓS ΓR ∧ bufferingIndex ν ΓS ΓR = 0 := Iff.rfl
@[simp] theorem isBufferingStructure_empty (ν : Matrix σ ρ K) (R : Matrix ρ σ K) :
    IsBufferingStructure ν R ∅ ∅ := ⟨isOutputComplete_empty_left R ∅, bufferingIndex_empty ν⟩
@[simp] theorem isBufferingStructure_univ (ν : Matrix σ ρ K) (R : Matrix ρ σ K) :
    IsBufferingStructure ν R Finset.univ Finset.univ :=
  ⟨isOutputComplete_univ_right R Finset.univ, bufferingIndex_univ ν⟩

private theorem exists_adapted_basis_pair {ι : Type*} [Finite ι]
    (V U : Submodule K (ι → K)) (hUV : U ≤ V) {kU kW : ℕ}
    (hkU : Module.finrank K U = kU) (hkW : Module.finrank K V - kU = kW) :
    ∃ (B₁ : Matrix ι (Fin kU) K) (B₂ : Matrix ι (Fin kW) K),
      LinearIndependent K (fun c i ↦ Matrix.fromCols B₁ B₂ i c) ∧
      Submodule.span K (Set.range fun c i ↦ Matrix.fromCols B₁ B₂ i c) = V ∧
      (∀ c : Fin kU, (fun i ↦ B₁ i c) ∈ U) ∧ (∀ c : Fin kW, (fun i ↦ B₂ i c) ∈ V) := by
  classical
  let U' : Submodule K V := U.comap V.subtype
  have hU'_fin : Module.finrank K U' = kU := by
    let e : U' ≃ₗ[K] U :=
      { toFun := fun x ↦ ⟨(x : ι → K), x.2⟩, invFun := fun x ↦ ⟨⟨(x : ι → K), hUV x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, hkU]
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U'
  have hW_fin : Module.finrank K W = kW := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUW; rw [hU'_fin] at hsum; omega
  let bU := Module.finBasisOfFinrankEq K U' hU'_fin; let bW := Module.finBasisOfFinrankEq K W hW_fin
  let B₁ : Matrix ι (Fin kU) K := Matrix.of fun i c ↦ (bU c : ι → K) i
  let B₂ : Matrix ι (Fin kW) K := Matrix.of fun i c ↦ (bW c : ι → K) i
  refine ⟨B₁, B₂, ?_, le_antisymm ?_ ?_, fun c ↦ (bU c).2, fun c ↦ (bW c).1.2⟩
  · rw [Fintype.linearIndependent_iff]; intro a ha; rw [Fintype.sum_sum_type] at ha
    let uV : V := ∑ c : Fin kU, a (.inl c) • (bU c : V)
    let wV : V := ∑ c : Fin kW, a (.inr c) • (bW c : V)
    have huw : uV + wV = 0 := by
      ext i; simpa [uV, wV, B₁, B₂, Finset.sum_apply] using congrFun ha i
    have hu0 : uV = 0 := (Submodule.disjoint_def.mp hUW.disjoint) uV
      (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (bU c).2)
      (by rw [eq_neg_of_add_eq_zero_left huw]
          exact W.neg_mem (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (bW c).2))
    rintro (c | c)
    · exact Fintype.linearIndependent_iff.mp
        (bU.linearIndependent.map' U'.subtype (Submodule.ker_subtype U')) _ hu0 c
    · exact Fintype.linearIndependent_iff.mp
        (bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)) _
        (by simpa [hu0] using huw) c
  · rw [Submodule.span_le]; rintro _ ⟨c | c, rfl⟩; exacts [hUV (bU c).2, (bW c).1.2]
  · intro x hx
    obtain ⟨u, hu, w, hw, hux⟩ := Submodule.mem_sup.mp (show (⟨x, hx⟩ : V) ∈ U' ⊔ W by
      rw [hUW.sup_eq_top]; trivial)
    rw [← show (u : ι → K) + (w : ι → K) = x from congrArg Subtype.val hux,
      show (u : ι → K) = ∑ c : Fin kU,
        bU.repr ⟨u, hu⟩ c • (fun i ↦ Matrix.fromCols B₁ B₂ i (.inl c)) from by
        have h := congrArg (V.subtype.comp U'.subtype) (bU.sum_repr ⟨u, hu⟩)
        rw [map_sum] at h; simpa [B₁, map_smul] using h.symm,
      show (w : ι → K) = ∑ c : Fin kW,
        bW.repr ⟨w, hw⟩ c • (fun i ↦ Matrix.fromCols B₁ B₂ i (.inr c)) from by
        have h := congrArg (V.subtype.comp W.subtype) (bW.sum_repr ⟨w, hw⟩)
        rw [map_sum] at h; simpa [B₂, map_smul] using h.symm]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl c, rfl⟩))
      (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr c, rfl⟩))

/-- Existence of adapted right- and left-kernel basis matrices `(C_in, C_out)` and
`(D_in, D_out)` adapted to any subnetwork `(ΓS, ΓR)`: columns of `C_in` are supported in `ΓR` and
columns of `D_out` vanish on `ΓS`. -/
theorem exists_adaptedKernelMatrices (ν : Matrix σ ρ K) (ΓS : Finset σ) (ΓR : Finset ρ) :
    ∃ (C_in : Matrix ρ (Fin (internalCycleDim ν ΓR)) K)
      (C_out : Matrix ρ (Fin (Module.finrank K (LinearMap.ker ν.mulVecLin) -
        internalCycleDim ν ΓR)) K)
      (D_in : Matrix σ (Fin (activeConservedDim ν ΓS)) K)
      (D_out : Matrix σ (Fin (Module.finrank K (externalConservedSubmodule ν ΓS))) K),
      IsRightKernelMatrix ν (Matrix.fromCols C_in C_out) ∧ (∀ j ∉ ΓR, ∀ c, C_in j c = 0) ∧
      IsLeftKernelMatrix ν (Matrix.fromCols D_in D_out) ∧ (∀ i ∈ ΓS, ∀ d, D_out i d = 0) := by
  obtain ⟨C_in, C_out, hC_li, hC_span, hC_in, _⟩ :=
    exists_adapted_basis_pair (LinearMap.ker ν.mulVecLin) (internalCycleSubmodule ν ΓR)
      (internalCycleSubmodule_le_ker ν ΓR) (internalCycleDim_def ν ΓR).symm rfl
  obtain ⟨D_out, D_in, hD_li, hD_span, hD_out, _⟩ :=
    exists_adapted_basis_pair (LinearMap.ker νᵀ.mulVecLin) (externalConservedSubmodule ν ΓS)
      (externalConservedSubmodule_le_ker_transpose ν ΓS) rfl (activeConservedDim_def ν ΓS).symm
  let D := Matrix.fromCols D_in D_out
  have hD_li' : LinearIndependent K (fun d i ↦ D i d) := by
    convert hD_li.comp (Equiv.sumComm _ _) (Equiv.sumComm _ _).injective using 1
    ext d i; rcases d with d | d <;> rfl
  have hD_span' : Submodule.span K (Set.range fun d i ↦ D i d) = LinearMap.ker νᵀ.mulVecLin := by
    rw [show (Set.range fun d i ↦ D i d) = Set.range fun d i ↦ Matrix.fromCols D_out D_in i d from
      Set.ext fun v ↦ ⟨fun ⟨d, hd⟩ ↦ ⟨Equiv.sumComm _ _ d, by rcases d with d | d <;> exact hd⟩,
        fun ⟨d, hd⟩ ↦ ⟨Equiv.sumComm _ _ d, by rcases d with d | d <;> exact hd⟩⟩, hD_span]
  exact ⟨C_in, C_out, D_in, D_out, ⟨hC_li, hC_span⟩, fun j hj c ↦ (hC_in c).2 j hj,
    ⟨hD_li', hD_span'⟩, fun i hi d ↦ (hD_out d).2 i hi⟩

private def partitionSumEquiv {α β γ : Type*} (S : Finset α) [DecidablePred (· ∈ S)] :
    α ⊕ (β ⊕ γ) ≃ ({a : α // a ∈ S} ⊕ β) ⊕ ({a : α // a ∉ S} ⊕ γ) where
  toFun := Sum.elim
    (fun a ↦ if ha : a ∈ S then .inl (.inl ⟨a, ha⟩) else .inr (.inl ⟨a, ha⟩))
    (Sum.elim (.inl ∘ .inr) (.inr ∘ .inr))
  invFun := Sum.elim (Sum.elim (.inl ∘ Subtype.val) (.inr ∘ .inl))
    (Sum.elim (.inl ∘ Subtype.val) (.inr ∘ .inr))
  left_inv := by rintro (a | (b | c)); exacts [by by_cases ha : a ∈ S <;> simp [ha], rfl, rfl]
  right_inv := by
    rintro ((⟨a, ha⟩ | b) | (⟨a, ha⟩ | c)); exacts [by simp [ha], rfl, by simp [ha], rfl]

/-- **Block upper-triangular decomposition and determinant factorization** (Hirono et al. 2021):
for any buffering structure `(ΓS, ΓR)`, there exist adapted kernel basis matrices
`C = fromCols C_in C_out` and `D = fromCols D_in D_out`, index reindexings `eRow`, `eCol`, and
square diagonal blocks `A_Γ`, `A_Γ' R` such that the permuted flux-augmented matrix is
`fromBlocks A_Γ B 0 (A_Γ' R)`, `A_Γ' R` depends on `R` only outside `(ΓR, ΓS)`, and
`det (fluxAugmentedSquare e R C D) = ± det A_Γ * det (A_Γ' R)` for every square reindexing `e`. -/
theorem exists_blockUpperTriangular_det_factorization_of_isBufferingStructure
    [DecidableEq ρ] {ν : Matrix σ ρ K} {R : Matrix ρ σ K} {ΓS : Finset σ} {ΓR : Finset ρ}
    (hBuf : IsBufferingStructure ν R ΓS ΓR) :
    let m₁ := {j : ρ // j ∈ ΓR} ⊕ Fin (activeConservedDim ν ΓS)
    let m₂ := {j : ρ // j ∉ ΓR} ⊕ Fin (Module.finrank K (externalConservedSubmodule ν ΓS))
    let ιC_in := Fin (internalCycleDim ν ΓR)
    let ιC_out := Fin (Module.finrank K (LinearMap.ker ν.mulVecLin) - internalCycleDim ν ΓR)
    let ιD_in := Fin (activeConservedDim ν ΓS)
    let ιD_out := Fin (Module.finrank K (externalConservedSubmodule ν ΓS))
    ∃ (C_in : Matrix ρ ιC_in K) (C_out : Matrix ρ ιC_out K)
      (D_in : Matrix σ ιD_in K) (D_out : Matrix σ ιD_out K)
      (eRow : ρ ⊕ (ιD_in ⊕ ιD_out) ≃ m₁ ⊕ m₂) (eCol : σ ⊕ (ιC_in ⊕ ιC_out) ≃ m₁ ⊕ m₂)
      (A_Γ : Matrix m₁ m₁ K) (B : Matrix m₁ m₂ K) (A_Γ' : Matrix ρ σ K → Matrix m₂ m₂ K),
      IsRightKernelMatrix ν (Matrix.fromCols C_in C_out) ∧
      IsLeftKernelMatrix ν (Matrix.fromCols D_in D_out) ∧
      (∀ j ∉ ΓR, ∀ c, C_in j c = 0) ∧ (∀ i ∈ ΓS, ∀ d, D_out i d = 0) ∧
      (∀ (j : ρ) (hj : j ∉ ΓR), eRow (Sum.inl j) = Sum.inr (Sum.inl ⟨j, hj⟩)) ∧
      (∀ d, eRow (Sum.inr (Sum.inr d)) = Sum.inr (Sum.inr d)) ∧
      (∀ i ∉ ΓS, ∃ b, eCol (Sum.inl i) = Sum.inr b) ∧
      (∀ c, ∃ b, eCol (Sum.inr (Sum.inr c)) = Sum.inr b) ∧
      (∀ R₁ R₂ : Matrix ρ σ K, (∀ j ∉ ΓR, ∀ i ∉ ΓS, R₁ j i = R₂ j i) → A_Γ' R₁ = A_Γ' R₂) ∧
      (fluxAugmentedMatrix R (Matrix.fromCols C_in C_out)
        (Matrix.fromCols D_in D_out)).submatrix eRow.symm eCol.symm =
          Matrix.fromBlocks A_Γ B 0 (A_Γ' R) ∧
      (∀ e : ρ ⊕ (ιD_in ⊕ ιD_out) ≃ σ ⊕ (ιC_in ⊕ ιC_out),
        (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          (fluxAugmentedSquare e R (Matrix.fromCols C_in C_out)
            (Matrix.fromCols D_in D_out)).det = (s : K) * A_Γ.det * (A_Γ' R).det) ∧
        ((fluxAugmentedSquare e R (Matrix.fromCols C_in C_out)
          (Matrix.fromCols D_in D_out)).det = 0 ↔ A_Γ.det = 0 ∨ (A_Γ' R).det = 0)) := by
  classical
  intro m₁ m₂ ιC_in ιC_out ιD_in ιD_out
  obtain ⟨C_in, C_out, D_in, D_out, hC, hCin_supp, hD, hDout_supp⟩ :=
    exists_adaptedKernelMatrices ν ΓS ΓR
  let C := Matrix.fromCols C_in C_out; let D := Matrix.fromCols D_in D_out
  let n₁ := {i : σ // i ∈ ΓS} ⊕ ιC_in; let n₂ := {i : σ // i ∉ ΓS} ⊕ ιC_out
  have hcard1 : Fintype.card n₁ = Fintype.card m₁ := by
    simp only [n₁, m₁, ιC_in, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have hidx := hBuf.2; rw [bufferingIndex_def] at hidx; omega
  have hcard2 : Fintype.card n₂ = Fintype.card m₂ := by
    have hsq := card_sum_eq_card_sum_of_isKernelMatrix hC hD
    have hρ : Fintype.card {j : ρ // j ∉ ΓR} = Fintype.card ρ - ΓR.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hσ : Fintype.card {i : σ // i ∉ ΓS} = Fintype.card σ - ΓS.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hleρ := Finset.card_le_univ ΓR; have hleσ := Finset.card_le_univ ΓS
    simp only [n₁, n₂, m₁, m₂, ιC_in, ιC_out, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_fin] at hcard1 hsq ⊢; omega
  let e1 : n₁ ≃ m₁ := Fintype.equivOfCardEq hcard1; let e2 : n₂ ≃ m₂ := Fintype.equivOfCardEq hcard2
  let eRow := partitionSumEquiv (β := ιD_in) (γ := ιD_out) ΓR
  let eColRaw := partitionSumEquiv (β := ιC_in) (γ := ιC_out) ΓS
  let eCol := eColRaw.trans (Equiv.sumCongr e1 e2)
  let M_perm := (fluxAugmentedMatrix R C D).submatrix eRow.symm eCol.symm
  let A_Γ' : Matrix ρ σ K → Matrix m₂ m₂ K := fun R' ↦ (Matrix.fromBlocks
    (R'.submatrix (Subtype.val : {j : ρ // j ∉ ΓR} → ρ) (Subtype.val : {i : σ // i ∉ ΓS} → σ))
    (C_out.submatrix (Subtype.val : {j : ρ // j ∉ ΓR} → ρ) id)
    (D_out.submatrix (Subtype.val : {i : σ // i ∉ ΓS} → σ) id)ᵀ 0).submatrix id e2.symm
  have h21 : M_perm.toBlocks₂₁ = 0 := by
    ext (⟨j, hj⟩ | d) b
    · rcases hb : e1.symm b with ⟨i, hi⟩ | c
      · simp [M_perm, Matrix.toBlocks₂₁, eRow, eCol, eColRaw, partitionSumEquiv, hb,
          hBuf.1 j hj i hi]
      · simp [M_perm, Matrix.toBlocks₂₁, eRow, eCol, eColRaw, partitionSumEquiv, hb, C,
          hCin_supp j hj c]
    · rcases hb : e1.symm b with ⟨i, hi⟩ | c
      · simp [M_perm, Matrix.toBlocks₂₁, eRow, eCol, eColRaw, partitionSumEquiv, hb, D,
          hDout_supp i hi d]
      · simp [M_perm, Matrix.toBlocks₂₁, eRow, eCol, eColRaw, partitionSumEquiv, hb]
  have h22 : M_perm.toBlocks₂₂ = A_Γ' R := by
    ext (⟨j, hj⟩ | d) b <;> rcases hb : e2.symm b with ⟨i, hi⟩ | c <;>
      simp [M_perm, A_Γ', Matrix.toBlocks₂₂, eRow, eCol, eColRaw, partitionSumEquiv, C, D, hb]
  have hM_eq : M_perm = Matrix.fromBlocks M_perm.toBlocks₁₁ M_perm.toBlocks₁₂ 0 (A_Γ' R) := by
    rw [← h21, ← h22, M_perm.fromBlocks_toBlocks]
  refine ⟨C_in, C_out, D_in, D_out, eRow, eCol, M_perm.toBlocks₁₁, M_perm.toBlocks₁₂, A_Γ',
    hC, hD, hCin_supp, hDout_supp, fun j hj ↦ by simp [eRow, partitionSumEquiv, hj], fun d ↦ rfl,
    fun i hi ↦ ⟨e2 (.inl ⟨i, hi⟩), by simp [eCol, eColRaw, partitionSumEquiv, hi]⟩,
    fun c ↦ ⟨e2 (.inr c), by simp [eCol, eColRaw, partitionSumEquiv]⟩,
    fun R₁ R₂ hR ↦ ?_, hM_eq, fun e ↦ ?_⟩
  · ext (⟨j, hj⟩ | d) b
    · rcases hb : e2.symm b with ⟨i, hi⟩ | c
      · simp [A_Γ', hb, hR j hj i hi]
      · simp [A_Γ', hb]
    · rcases hb : e2.symm b with ⟨i, hi⟩ | c <;> simp [A_Γ', hb]
  · let π : Equiv.Perm (m₁ ⊕ m₂) := eRow.symm.trans (e.trans eCol)
    have hdet : (fluxAugmentedSquare e R C D).det =
        ((Equiv.Perm.sign π : ℤ) : K) * (M_perm.toBlocks₁₁.det * (A_Γ' R).det) := by
      have hdetM : M_perm.det = M_perm.toBlocks₁₁.det * (A_Γ' R).det := by
        conv_lhs => rw [hM_eq]
        exact Matrix.det_fromBlocks_zero₂₁ _ _ _
      rw [← Matrix.det_submatrix_equiv_self eRow.symm, ← show M_perm.submatrix id π =
        (fluxAugmentedSquare e R C D).submatrix eRow.symm eRow.symm from by
          ext a b; simp [M_perm, π, fluxAugmentedSquare], Matrix.det_permute', hdetM]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
    · refine ⟨⟨1, Or.inl rfl, (by rw [hdet, h1]; simp)⟩, by rw [hdet, h1]; simp⟩
    · refine ⟨⟨-1, Or.inr rfl, (by rw [hdet, hm1]; simp)⟩, by rw [hdet, hm1]; simp [mul_eq_zero]⟩

/-- **Law of Localization** (injective-`mulVec` form): for any buffering structure `(ΓS, ΓR)`,
kernel bases `(C, D)` with `Function.Injective (fluxAugmentedMatrix R C D).mulVec`, and
perturbation `δr` supported inside `ΓR`, any solution `(δx, δμ)` of `R *ᵥ δx + C *ᵥ δμ = -δr`,
`Dᵀ *ᵥ δx = 0` vanishes outside `(ΓS, ΓR)`: `∀ i ∉ ΓS, δx i = 0` and
`∀ j ∉ ΓR, (C *ᵥ δμ) j = 0`. -/
theorem law_of_localization_of_mulVec_injective {ιC ιD : Type*} [Fintype ιC]
    {ν : Matrix σ ρ K} {R : Matrix ρ σ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    {ΓS : Finset σ} {ΓR : Finset ρ}
    (hBuf : IsBufferingStructure ν R ΓS ΓR)
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (hInj : Function.Injective (fluxAugmentedMatrix R C D).mulVec)
    {δx : σ → K} {δμ : ιC → K} {δr : ρ → K}
    (hEq : R *ᵥ δx + C *ᵥ δμ = -δr) (hCons : Dᵀ *ᵥ δx = 0) (hSupp : ∀ j ∉ ΓR, δr j = 0) :
    (∀ i ∉ ΓS, δx i = 0) ∧ (∀ j ∉ ΓR, (C *ᵥ δμ) j = 0) := by
  classical
  obtain ⟨C_in, C_out, D_in, D_out, eRow, eCol, A_Γ, B, A_Γ',
    hC', hD', hC_in_supp, _, heRow_j, heRow_d, heCol_i, heCol_c, _, hBlk, hDet⟩ :=
    exists_blockUpperTriangular_det_factorization_of_isBufferingStructure hBuf
  let C' := Matrix.fromCols C_in C_out; let D' := Matrix.fromCols D_in D_out
  obtain ⟨δμ', hδμ'⟩ : C *ᵥ δμ ∈ LinearMap.range C'.mulVecLin := by
    rw [hC'.range_mulVecLin, ← hC.range_mulVecLin]; exact ⟨δμ, rfl⟩
  have hδμ'eq : C' *ᵥ δμ' = C *ᵥ δμ := hδμ'
  have hSys' : fluxAugmentedMatrix R C' D' *ᵥ Sum.elim δx δμ' = Sum.elim (-δr) 0 := by
    rw [fluxAugmentedMatrix_mulVec, hδμ'eq, hEq, (hD'.mem_range_iff_transpose_mulVec_eq_zero δx).mp
      ((hD.mem_range_iff_transpose_mulVec_eq_zero δx).mpr hCons)]
  have hAout_det : (A_Γ' R).det ≠ 0 := fun h0 ↦
    (fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective R C' D' (eRow.trans eCol.symm)).mpr
      ((fluxAugmentedMatrix_mulVec_injective_iff_of_isKernelMatrix hC hC' hD hD' R).mp hInj)
      (((hDet (eRow.trans eCol.symm)).2).mpr (Or.inr h0))
  have hAout_inj : Function.Injective (A_Γ' R).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hAout_det.isUnit)
  let z : _ → K := Sum.elim δx δμ' ∘ eCol.symm
  have hz_mul : Matrix.fromBlocks A_Γ B 0 (A_Γ' R) *ᵥ z = (Sum.elim (-δr) 0) ∘ eRow.symm := by
    rw [← hBlk]; ext a
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, z]
    rw [Fintype.sum_equiv eCol.symm
      (fun b ↦ fluxAugmentedMatrix R C' D' (eRow.symm a) (eCol.symm b) *
        Sum.elim δx δμ' (eCol.symm b))
      (fun c ↦ fluxAugmentedMatrix R C' D' (eRow.symm a) c * Sum.elim δx δμ' c) (fun _ ↦ rfl)]
    exact congrFun hSys' (eRow.symm a)
  have hz_out : A_Γ' R *ᵥ (z ∘ Sum.inr) = 0 := by
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add] at hz_mul
    ext (⟨j, hj⟩ | d)
    · simpa [show eRow.symm (.inr (.inl ⟨j, hj⟩)) = .inl j from by
        rw [← heRow_j j hj, Equiv.symm_apply_apply], hSupp j hj] using
          congrFun hz_mul (.inr (.inl ⟨j, hj⟩))
    · simpa [show eRow.symm (.inr (.inr d)) = .inr (.inr d) from by
        rw [← heRow_d d, Equiv.symm_apply_apply]] using congrFun hz_mul (.inr (.inr d))
  have hz_col : ∀ b, Sum.elim δx δμ' (eCol.symm (.inr b)) = 0 :=
    congrFun (hAout_inj (hz_out.trans (Matrix.mulVec_zero _).symm))
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨b, hb⟩ := heCol_i i hi; have h := hz_col b; rwa [← hb, Equiv.symm_apply_apply] at h
  · have hμ_out : ∀ c, δμ' (.inr c) = 0 := fun c ↦ by
      obtain ⟨b, hb⟩ := heCol_c c; have h := hz_col b; rwa [← hb, Equiv.symm_apply_apply] at h
    rw [← hδμ'eq]; change (∑ c : _ ⊕ _, C' j c * δμ' c) = 0
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun c _ ↦ by simp [C', hC_in_supp j hj c],
      Finset.sum_eq_zero fun c _ ↦ by simp [hμ_out c], add_zero]

/-- **Law of Localization** (Okada--Mochizuki 2016; Hirono et al. 2021): suppose `(ΓS, ΓR)` is a
buffering structure for `(ν, R)`, `(C, D)` are right- and left-kernel basis matrices of `ν`, and
`det (fluxAugmentedSquare e R C D) ≠ 0`. For any flux perturbation `δr` supported inside `ΓR` and
solution `(δx, δμ)` of `R *ᵥ δx + C *ᵥ δμ = -δr` and `Dᵀ *ᵥ δx = 0`, all concentration shifts
vanish outside `ΓS` (`∀ i ∉ ΓS, δx i = 0`) and all flux shifts vanish outside `ΓR`
(`∀ j ∉ ΓR, (C *ᵥ δμ) j = 0`). -/
theorem law_of_localization {ιC ιD : Type*} [Fintype ιC] [Fintype ιD]
    [DecidableEq ρ] [DecidableEq ιD]
    {ν : Matrix σ ρ K} {R : Matrix ρ σ K} {C : Matrix ρ ιC K} {D : Matrix σ ιD K}
    {ΓS : Finset σ} {ΓR : Finset ρ}
    (hBuf : IsBufferingStructure ν R ΓS ΓR)
    (hC : IsRightKernelMatrix ν C) (hD : IsLeftKernelMatrix ν D)
    (e : ρ ⊕ ιD ≃ σ ⊕ ιC) (hDet : (fluxAugmentedSquare e R C D).det ≠ 0)
    {δx : σ → K} {δμ : ιC → K} {δr : ρ → K}
    (hEq : R *ᵥ δx + C *ᵥ δμ = -δr) (hCons : Dᵀ *ᵥ δx = 0) (hSupp : ∀ j ∉ ΓR, δr j = 0) :
    (∀ i ∉ ΓS, δx i = 0) ∧ (∀ j ∉ ΓR, (C *ᵥ δμ) j = 0) :=
  law_of_localization_of_mulVec_injective hBuf hC hD
    ((fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective R C D e).mp hDet) hEq hCons hSupp
end BlockTriangularAndLocalization
end BufferingStructure

/-! ## 5. Nontrivial Witnesses and Separation Examples -/

section Witnesses

/-- Stoichiometric matrix `ν : Matrix (Fin 3) (Fin 6) K` of the 3-species, 6-reaction open linear
chain `∅ → X₀ ⇌ X₁ ⇌ X₂ → ∅`. -/
def chainStoichMatrix (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 6) K :=
  Matrix.of ![![1, -1, 1, 0, 0, 0], ![0, 1, -1, -1, 1, 0], ![0, 0, 0, 1, -1, -1]]

/-- Reaction-sensitivity matrix `R : Matrix (Fin 6) (Fin 3) K` for `∅ → X₀ ⇌ X₁ ⇌ X₂ → ∅` with
unit sensitivities on each reaction's source species. -/
def chainSensitivityMatrix (K : Type*) [Ring K] : Matrix (Fin 6) (Fin 3) K :=
  Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]

/-- Right-kernel basis matrix `C : Matrix (Fin 6) (Fin 3) K` for `chainStoichMatrix K`, with columns
`(0, 1, 1, 0, 0, 0)`, `(0, 0, 0, 1, 1, 0)`, and `(1, 1, 0, 1, 0, 1)`. -/
def chainRightKernelMatrix (K : Type*) [Ring K] : Matrix (Fin 6) (Fin 3) K :=
  Matrix.of ![![0, 0, 1], ![1, 0, 1], ![1, 0, 0], ![0, 1, 1], ![0, 1, 0], ![0, 0, 1]]

/-- Empty left-kernel basis matrix `D : Matrix (Fin 3) (Fin 0) K` for `chainStoichMatrix K`. -/
def chainLeftKernelMatrix (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 0) K := 0

/-- Columns of `chainRightKernelMatrix K` form a right-kernel basis for `chainStoichMatrix K`. -/
theorem isRightKernelMatrix_chainStoichMatrix (K : Type*) [Field K] :
    IsRightKernelMatrix (chainStoichMatrix K) (chainRightKernelMatrix K) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro a ha c
    fin_cases c
    · simpa [chainRightKernelMatrix, Fin.sum_univ_three] using congrFun ha 2
    · simpa [chainRightKernelMatrix, Fin.sum_univ_three] using congrFun ha 4
    · simpa [chainRightKernelMatrix, Fin.sum_univ_three] using congrFun ha 0
  · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases c <;> fin_cases i <;>
      simp [chainStoichMatrix, chainRightKernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hr0 := congrFun hv 0; have hr1 := congrFun hv 1; have hr2 := congrFun hv 2
    simp only [chainStoichMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply,
      Matrix.cons_val, Pi.zero_apply, one_mul, neg_mul, zero_mul, zero_add, add_zero] at hr0 hr1 hr2
    rw [show v = v 2 • (fun j ↦ chainRightKernelMatrix K j 0) +
        v 4 • (fun j ↦ chainRightKernelMatrix K j 1) +
        v 0 • (fun j ↦ chainRightKernelMatrix K j 2) from by
      ext j; fin_cases j <;> simp [chainRightKernelMatrix]
      · linear_combination -hr0
      · linear_combination -hr1 - hr0
      · linear_combination -hr2 - hr1 - hr0]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- `chainLeftKernelMatrix K` is a left-kernel basis for `chainStoichMatrix K`. -/
theorem isLeftKernelMatrix_chainStoichMatrix (K : Type*) [Field K] :
    IsLeftKernelMatrix (chainStoichMatrix K) (chainLeftKernelMatrix K) := by
  refine ⟨linearIndependent_empty_type, le_antisymm (by simp) fun d hd ↦ ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hd
  have h0 := congrFun hd 0; have h1 := congrFun hd 1; have h5 := congrFun hd 5
  simp only [chainStoichMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose,
    Matrix.of_apply, Matrix.cons_val, Pi.zero_apply, one_mul, neg_mul, zero_mul, zero_add,
    add_zero] at h0 h1 h5
  rw [show d = 0 from by
    ext i; fin_cases i <;> simp only [Pi.zero_apply]
    · exact h0
    · change d 1 = 0; linear_combination h0 + h1
    · change d 2 = 0; linear_combination -h5]; exact Submodule.zero_mem _

/-- Nonsingularity of the flux-augmented square matrix for the 3-species open linear chain. -/
theorem det_fluxAugmentedSquare_chain_ne_zero (K : Type*) [Field K]
    (e : Fin 6 ⊕ Fin 0 ≃ Fin 3 ⊕ Fin 3) :
    (fluxAugmentedSquare e (chainSensitivityMatrix K) (chainRightKernelMatrix K)
      (chainLeftKernelMatrix K)).det ≠ 0 := by
  rw [fluxAugmentedSquare_det_ne_zero_iff_mulVec_injective]; intro x y hxy
  have hdiff : fluxAugmentedMatrix (chainSensitivityMatrix K) (chainRightKernelMatrix K)
      (chainLeftKernelMatrix K) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  let u : Fin 3 → K := fun i ↦ (x - y) (.inl i); let v : Fin 3 → K := fun c ↦ (x - y) (.inr c)
  have hxy_elim : x - y = Sum.elim u v := funext fun z ↦ by rcases z with i | c <;> rfl
  rw [hxy_elim, fluxAugmentedMatrix_mulVec_eq_zero_iff] at hdiff
  have r0 := congrFun hdiff.1 0; have r1 := congrFun hdiff.1 1; have r2 := congrFun hdiff.1 2
  have r3 := congrFun hdiff.1 3; have r4 := congrFun hdiff.1 4; have r5 := congrFun hdiff.1 5
  simp only [chainSensitivityMatrix, chainRightKernelMatrix, Pi.add_apply, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul,
    one_mul, zero_add, add_zero] at r0 r1 r2 r3 r4 r5
  refine sub_eq_zero.mp (by
    rw [hxy_elim]; ext (i | c) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    · fin_cases i
      · change u 0 = 0; linear_combination r1 - r2 + r3 - r4 + r5 - 3 * r0
      · change u 1 = 0; linear_combination r3 - r4 + r5 - 2 * r0
      · change u 2 = 0; linear_combination r5 - r0
    · fin_cases c
      · change v 0 = 0; linear_combination r2 - r3 + r4 - r5 + 2 * r0
      · change v 1 = 0; linear_combination r4 - r5 + r0
      · exact r0)

private theorem internalCycleDim_chain_pair (K : Type*) [Field K] :
    internalCycleDim (chainStoichMatrix K) ({1, 2} : Finset (Fin 6)) = 1 := by
  let S := internalCycleSubmodule (chainStoichMatrix K) ({1, 2} : Finset (Fin 6))
  let c₀ : S := ⟨fun j ↦ chainRightKernelMatrix K j 0,
    ⟨(isRightKernelMatrix_chainStoichMatrix K).mulVec_col_eq_zero 0,
      fun j hj ↦ by fin_cases j <;> simp at hj <;> simp [chainRightKernelMatrix]⟩⟩
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) 1; simp [c₀, chainRightKernelMatrix] at h1
  have hspan : Submodule.span K ({c₀} : Set S) = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨a, ha⟩ :=
      ((isRightKernelMatrix_chainStoichMatrix K).mem_ker_iff_exists_mulVec _).mp v.2.1
    have ha2 : a 2 = 0 := by
      simpa [chainRightKernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        v.2.2 0 (by decide)] using congrFun ha 0
    have ha1 : a 1 = 0 := by
      simpa [chainRightKernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        v.2.2 4 (by decide)] using congrFun ha 4
    rw [show v = a 0 • c₀ from by
      ext j; simpa [c₀, ha1, ha2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using
        (congrFun ha j).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c₀))
  rw [internalCycleDim_def, ← finrank_top K S, ← hspan, finrank_span_singleton hc₀_ne]

/-- **Positive witness**: in the 3-species, 6-reaction chain network, `({0}, {1, 2})` is a
proper buffering structure with `internalCycleDim = 1`, `activeConservedDim = 0`, and
`bufferingIndex = 0`. -/
theorem isBufferingStructure_chain_witness (K : Type*) [Field K] :
    IsBufferingStructure (chainStoichMatrix K) (chainSensitivityMatrix K)
      ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 6)) ∧
      internalCycleDim (chainStoichMatrix K) ({1, 2} : Finset (Fin 6)) = 1 := by
  refine ⟨⟨fun j hj i hi ↦ ?_, ?_⟩, internalCycleDim_chain_pair K⟩
  · rw [Finset.mem_singleton] at hi; subst hi; fin_cases j <;> simp at hj <;> rfl
  · rw [bufferingIndex_def, internalCycleDim_chain_pair,
      activeConservedDim_eq_zero_of_isEmpty (isLeftKernelMatrix_chainStoichMatrix K)]; norm_num

/-- **Active Law of Localization witness**: perturbing reaction `2` (`X₁ → X₀`) in `{1, 2}` yields
nonzero localized shifts `δx 0 = 1` and `(C *ᵥ δμ) 2 = -1`, while `δx 1 = δx 2 = 0` and
`(C *ᵥ δμ) j = 0` for all `j ∉ {1, 2}`. -/
theorem law_of_localization_chain_witness (K : Type*) [Field K] :
    let δx : Fin 3 → K := ![1, 0, 0]
    let δμ : Fin 3 → K := ![-1, 0, 0]
    let δr : Fin 6 → K := ![0, 0, 1, 0, 0, 0]
    (chainSensitivityMatrix K *ᵥ δx + chainRightKernelMatrix K *ᵥ δμ = -δr) ∧
      ((chainLeftKernelMatrix K)ᵀ *ᵥ δx = 0) ∧
      (∀ i ∉ ({0} : Finset (Fin 3)), δx i = 0) ∧
      (∀ j ∉ ({1, 2} : Finset (Fin 6)), (chainRightKernelMatrix K *ᵥ δμ) j = 0) ∧
      δx 0 = 1 ∧ (chainRightKernelMatrix K *ᵥ δμ) 2 = -1 := by
  intro δx δμ δr
  have hEq : chainSensitivityMatrix K *ᵥ δx + chainRightKernelMatrix K *ᵥ δμ = -δr := by
    ext j; fin_cases j <;> simp [δx, δμ, δr, chainSensitivityMatrix, chainRightKernelMatrix]
  have hCons : (chainLeftKernelMatrix K)ᵀ *ᵥ δx = 0 := by ext d; exact Fin.elim0 d
  let e : Fin 6 ⊕ Fin 0 ≃ Fin 3 ⊕ Fin 3 := Fintype.equivOfCardEq (by decide)
  obtain ⟨hLocX, hLocC⟩ := law_of_localization (isBufferingStructure_chain_witness K).1
    (isRightKernelMatrix_chainStoichMatrix K) (isLeftKernelMatrix_chainStoichMatrix K)
    e (det_fluxAugmentedSquare_chain_ne_zero K e) hEq hCons
    (fun j hj ↦ by fin_cases j <;> simp at hj <;> rfl)
  exact ⟨hEq, hCons, hLocX, hLocC, rfl, by
    simp [δμ, chainRightKernelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- **Negative separation witness 1**: `({0}, {0, 1})` in the chain network is output-complete
but has `bufferingIndex = -1 ≠ 0`, separating `IsOutputComplete` from `IsBufferingStructure`. -/
theorem not_isBufferingStructure_outputComplete_witness (K : Type*) [Field K] :
    IsOutputComplete (chainSensitivityMatrix K) ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 6)) ∧
      bufferingIndex (chainStoichMatrix K) ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 6)) = -1 ∧
      ¬ IsBufferingStructure (chainStoichMatrix K) (chainSensitivityMatrix K)
        ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 6)) := by
  have hOut : IsOutputComplete (chainSensitivityMatrix K) {0} {0, 1} := fun j hj i hi ↦ by
    rw [Finset.mem_singleton] at hi; subst hi; fin_cases j <;> simp at hj <;> rfl
  have hCyc : internalCycleDim (chainStoichMatrix K) ({0, 1} : Finset (Fin 6)) = 0 := by
    rw [internalCycleDim_def, show internalCycleSubmodule (chainStoichMatrix K)
        ({0, 1} : Finset (Fin 6)) = ⊥ from eq_bot_iff.mpr fun v hv ↦ by
      obtain ⟨a, ha⟩ :=
        ((isRightKernelMatrix_chainStoichMatrix K).mem_ker_iff_exists_mulVec _).mp hv.1
      have ha0 : a 0 = 0 := by simpa [chainRightKernelMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hv.2 2 (by decide)] using congrFun ha 2
      have ha1 : a 1 = 0 := by simpa [chainRightKernelMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hv.2 4 (by decide)] using congrFun ha 4
      have ha2 : a 2 = 0 := by simpa [chainRightKernelMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hv.2 5 (by decide)] using congrFun ha 5
      rw [Submodule.mem_bot, ← ha]; ext j
      simp [Matrix.mulVec, dotProduct, ha0, ha1, ha2, Fin.sum_univ_three], finrank_bot]
  have hIdx : bufferingIndex (chainStoichMatrix K) ({0} : Finset (Fin 3))
      ({0, 1} : Finset (Fin 6)) = -1 := by
    rw [bufferingIndex_def, hCyc,
      activeConservedDim_eq_zero_of_isEmpty (isLeftKernelMatrix_chainStoichMatrix K)]; norm_num
  exact ⟨hOut, hIdx, fun h ↦ by linarith [h.2, hIdx]⟩

/-- **Negative separation witness 2**: `({1}, {1, 2})` in the chain network has
`bufferingIndex = 0` but fails output-completeness (`R 3 1 = 1 ≠ 0`). -/
theorem not_isBufferingStructure_indexZero_witness (K : Type*) [Field K] :
    bufferingIndex (chainStoichMatrix K) ({1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 6)) = 0 ∧
      ¬ IsOutputComplete (chainSensitivityMatrix K) ({1} : Finset (Fin 3))
        ({1, 2} : Finset (Fin 6)) ∧
      ¬ IsBufferingStructure (chainStoichMatrix K) (chainSensitivityMatrix K)
        ({1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 6)) := by
  have hIdx : bufferingIndex (chainStoichMatrix K) ({1} : Finset (Fin 3))
      ({1, 2} : Finset (Fin 6)) = 0 := by
    rw [bufferingIndex_def, internalCycleDim_chain_pair,
      activeConservedDim_eq_zero_of_isEmpty (isLeftKernelMatrix_chainStoichMatrix K)]; norm_num
  have hNotOut : ¬ IsOutputComplete (chainSensitivityMatrix K) ({1} : Finset (Fin 3))
      ({1, 2} : Finset (Fin 6)) := fun h ↦ by
    have h31 := h 3 (by decide) 1 (by simp); simp [chainSensitivityMatrix] at h31
  exact ⟨hIdx, hNotOut, fun h ↦ hNotOut h.1⟩

/-- **Nontrivial conservation-law witness over `ℝ`**: the 2-species reversible conversion
`X₀ ⇌ X₁` has 1-dimensional right and left kernels, `activeConservedDim` equal to `1` on `{0}`,
and reduced Jacobian determinant proportionality with `κ = 1`. -/
theorem det_reducedJacobian_revTwoSpecies_witness :
    let ν : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![1]]
    let νRed : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -1]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e : Fin 2 ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 1 := Equiv.refl _
    IsRightKernelMatrix ν C ∧ IsLeftKernelMatrix ν D ∧
      activeConservedDim ν ({0} : Finset (Fin 2)) = 1 ∧
      B * νRed = ν ∧ (νRed * R * B).det = -2 ∧ (fluxAugmentedSquare e R C D).det = -2 ∧
      (∃ κ : ℝ, κ ≠ 0 ∧ ∀ R' : Matrix (Fin 2) (Fin 2) ℝ,
        (νRed * R' * B).det = κ * (fluxAugmentedSquare e R' C D).det) := by
  intro ν C D B νRed R e
  have hC : IsRightKernelMatrix ν C := ⟨by
    rw [Fintype.linearIndependent_iff]; intro a ha c; fin_cases c; simpa [C] using congrFun ha 0,
    le_antisymm (Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ by
      rw [← hc, SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; fin_cases i <;> simp [ν, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) fun v hv ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have h0 : -v 0 + v 1 = 0 := by
        simpa [ν, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
      rw [show v = v 0 • (fun j ↦ C j 0) from by
        ext j; fin_cases j <;> simp [C]; linear_combination h0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)⟩
  have hD : IsLeftKernelMatrix ν D := by
    rw [isLeftKernelMatrix_def, show νᵀ = ν from by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    exact hC
  have hAct : activeConservedDim ν ({0} : Finset (Fin 2)) = 1 := by
    rw [activeConservedDim_def, show Module.finrank ℝ (LinearMap.ker νᵀ.mulVecLin) = 1 from by
      rw [← hD.card_eq_finrank_ker_transpose]; simp, show externalConservedSubmodule ν
        ({0} : Finset (Fin 2)) = ⊥ from eq_bot_iff.mpr fun d hd ↦ by
      obtain ⟨a, ha⟩ : d ∈ LinearMap.range D.mulVecLin := by rw [hD.range_mulVecLin]; exact hd.1
      have ha0 : a 0 = 0 := by
        simpa [← ha, D, Matrix.mulVec, dotProduct] using hd.2 0 (Finset.mem_singleton_self 0)
      rw [Submodule.mem_bot, ← ha, show a = 0 from funext fun k ↦ by fin_cases k; exact ha0,
        map_zero], finrank_bot]
  have hfac : B * νRed = ν := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, νRed, ν, Matrix.mul_apply]
  have hB_li : LinearIndependent ℝ (fun s i ↦ B i s) := by
    rw [Fintype.linearIndependent_iff]; intro a ha s; fin_cases s; simpa [B] using congrFun ha 0
  have hB_span : Submodule.span ℝ (Set.range fun s i ↦ B i s) = LinearMap.range ν.mulVecLin :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ by
      rw [← hs, SetLike.mem_coe, ← hfac]
      exact ⟨Pi.single 0 1, funext fun i ↦ by fin_cases i <;>
        simp [B, νRed, Matrix.mulVec, dotProduct]⟩) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Matrix.mulVecLin_apply, show ν *ᵥ x = (x 0 - x 1) • (fun i ↦ B i 0) from by
        ext i; fin_cases i <;> simp [ν, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hdetRed : (νRed * R * B).det = -2 := by
    rw [Matrix.det_unique]; simp [νRed, R, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdetAug : (fluxAugmentedSquare e R C D).det = -2 := by
    let e3 : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
      { toFun := fun k ↦ if h : k.1 < 2 then .inl ⟨k.1, h⟩ else .inr 0
        invFun := Sum.elim Fin.castSucc (fun _ ↦ 2)
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := by rintro (i | d); { fin_cases i <;> rfl }; { fin_cases d; rfl } }
    rw [← Matrix.det_submatrix_equiv_self e3, Matrix.det_fin_three]
    simp [e3, e, fluxAugmentedSquare, fluxAugmentedMatrix, R, C, D]; norm_num
  exact ⟨hC, hD, hAct, hfac, hdetRed, hdetAug,
    exists_ne_zero_det_reducedJacobian_eq_mul_det_fluxAugmentedSquare hC hD hB_li hB_span hfac e⟩

end Witnesses

end ODE
