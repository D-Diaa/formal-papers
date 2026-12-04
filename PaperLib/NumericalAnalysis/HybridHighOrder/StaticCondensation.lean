module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.NumericalAnalysis.HybridHighOrder.LocalOperator
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Matrix.SchurComplement

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Static Condensation for Hybrid High-Order (HHO) Methods

Algebraic block-matrix and variational static condensation for Hybrid High-Order (HHO) methods.
Given a positive-definite block stiffness matrix `A = fromBlocks A_KK A_KF A_FK A_FF` and cell
mass matrix `M_KK`, cell elimination yields the source Schur complement
`K_FF = A_FF - A_FK A_KK⁻¹ A_KF` and reversed face elimination yields the eigenvalue Schur
complement `K_KK = A_KK - A_KF A_FF⁻¹ A_FK`, with positive definiteness proved via
`TauCeti.Analysis.Matrix.SchurComplement`, exact linear/eigenvalue equivalences, and strict
positivity of eigenvalues. On real Hilbert spaces `V_K × V_F0`, Lax--Milgram on the face block
constructs `Z_{F,0}`, `Z_{F,0}^†`, `a_K`, and `T_K`, establishing energy minimization,
`T̂_h = Z_{F,0}^† ∘ T_K`, symmetry, positivity, compactness, and the 3-way `List.TFAE` spectral
equivalence.

## Main declarations

* Algebraic: `sourceSchurMatrix`, `eigenSchurMatrix`, `posDef_sourceSchurMatrix`,
  `posDef_eigenSchurMatrix`, `fromBlocks_mulVec_eq_iff_sourceSchur`,
  `fromBlocks_eigenpair_iff_eigenSchur`, `eigenvalue_pos_of_fromBlocks_eigenpair`.
* Variational: `faceBilinForm`, `isCoercive_faceBilinForm`, `faceLift`, `a_hat_faceLift`,
  `eq_faceLift`, `norm_faceLift_apply_le`, `norm_faceLift_le`, `liftHybrid`, `condensedBilinForm`,
  `condensedBilinForm_eq_left`, `condensedBilinForm_symm`, `isCoercive_condensedBilinForm`,
  `condensedBilinForm_self_le`, `condensedBilinForm_self_eq_iff`.
* Solution operator & spectrum: `coupledSolutionOp`, `condensedSolutionOp`,
  `hatTh_eq_liftHybrid_TK`, `condensedSolutionOp_isSymmetric`, `condensedSolutionOp_isPositive`,
  `condensedSolutionOp_inner_pos`, `isCompactOperator_condensedSolutionOp`, `hhoEigenpair_tfae`.
* Concrete 1D `k = 0` example: `oneDimStaticBlockMatrix`, `posDef_oneDimStaticBlockMatrix`,
  `sourceSchurMatrix_oneDimStaticBlockMatrix`, `eigenSchurMatrix_oneDimStaticBlockMatrix`,
  `oneDimHybridForm`, `hhoEigenpair_tfae_oneDimWitness`.
-/

public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped InnerProductSpace Matrix
namespace HybridHighOrder

/-! ### 1. Algebraic Block-Matrix Static Condensation -/

section AlgebraicStaticCondensation
variable {ιK ιF : Type*}

/-- Source-problem Schur complement `K_FF = A_FF - A_FK A_KK⁻¹ A_KF` eliminating cell DOFs. -/
def sourceSchurMatrix [Fintype ιK] [DecidableEq ιK] (A_KK : Matrix ιK ιK ℝ)
    (A_KF : Matrix ιK ιF ℝ) (A_FK : Matrix ιF ιK ℝ) (A_FF : Matrix ιF ιF ℝ) : Matrix ιF ιF ℝ :=
  A_FF - A_FK * A_KK⁻¹ * A_KF

/-- Definitional unfolding of `sourceSchurMatrix`. -/
theorem sourceSchurMatrix_def [Fintype ιK] [DecidableEq ιK] (A_KK : Matrix ιK ιK ℝ)
    (A_KF : Matrix ιK ιF ℝ) (A_FK : Matrix ιF ιK ℝ) (A_FF : Matrix ιF ιF ℝ) :
    sourceSchurMatrix A_KK A_KF A_FK A_FF = A_FF - A_FK * A_KK⁻¹ * A_KF := by rfl

/-- Reversed eigenvalue Schur complement `K_KK = A_KK - A_KF A_FF⁻¹ A_FK` eliminating face DOFs. -/
def eigenSchurMatrix [Fintype ιF] [DecidableEq ιF] (A_KK : Matrix ιK ιK ℝ)
    (A_KF : Matrix ιK ιF ℝ) (A_FK : Matrix ιF ιK ℝ) (A_FF : Matrix ιF ιF ℝ) : Matrix ιK ιK ℝ :=
  A_KK - A_KF * A_FF⁻¹ * A_FK

/-- Definitional unfolding of `eigenSchurMatrix`. -/
theorem eigenSchurMatrix_def [Fintype ιF] [DecidableEq ιF] (A_KK : Matrix ιK ιK ℝ)
    (A_KF : Matrix ιK ιF ℝ) (A_FK : Matrix ιF ιK ℝ) (A_FF : Matrix ιF ιF ℝ) :
    eigenSchurMatrix A_KK A_KF A_FK A_FF = A_KK - A_KF * A_FF⁻¹ * A_FK := by rfl

private theorem posDef_toBlocks₁₁ {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ}
    {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) : A_KK.PosDef := by
  have h := hA.submatrix Sum.inl_injective
  rwa [← toBlocks₁₁_eq_submatrix, toBlocks_fromBlocks₁₁] at h

private theorem posDef_toBlocks₂₂ {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ}
    {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) : A_FF.PosDef := by
  have h := hA.submatrix Sum.inr_injective
  rwa [← toBlocks₂₂_eq_submatrix, toBlocks_fromBlocks₂₂] at h

private theorem eq_conjTranspose_of_posDef_fromBlocks {A_KK : Matrix ιK ιK ℝ}
    {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) : A_FK = A_KFᴴ :=
  ((isHermitian_fromBlocks_iff.mp hA.isHermitian).2.1).symm

/-- The source Schur complement `K_FF = A_FF - A_FK A_KK⁻¹ A_KF` of a positive-definite block
matrix is positive definite (via `TauCeti.Analysis.Matrix.SchurComplement`). -/
theorem posDef_sourceSchurMatrix [Fintype ιK] [DecidableEq ιK] [Finite ιF]
    {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) :
    (sourceSchurMatrix A_KK A_KF A_FK A_FF).PosDef := by
  classical
  have _ : Fintype ιF := Fintype.ofFinite ιF
  have hKK := posDef_toBlocks₁₁ hA
  obtain rfl := eq_conjTranspose_of_posDef_fromBlocks hA
  have hpsd : (sourceSchurMatrix A_KK A_KF A_KFᴴ A_FF).PosSemidef := by
    have h := hA.posSemidef.schur_complement₁₁_covariancePseudoInverse
    rwa [covariancePseudoInverse_of_posDef hKK] at h
  refine hpsd.posDef_iff_isUnit.mpr ?_
  let _ : Invertible A_KK := hKK.isUnit.invertible
  simpa only [sourceSchurMatrix_def, invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₁₁ (A := A_KK) (B := A_KF) (C := A_KFᴴ) (D := A_FF)).mp
      hA.isUnit

/-- The reversed eigenvalue Schur complement `K_KK = A_KK - A_KF A_FF⁻¹ A_FK` of a positive-definite
block matrix is positive definite (via `TauCeti.Analysis.Matrix.SchurComplement`). -/
theorem posDef_eigenSchurMatrix [Finite ιK] [Fintype ιF] [DecidableEq ιF]
    {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) :
    (eigenSchurMatrix A_KK A_KF A_FK A_FF).PosDef := by
  classical
  have _ : Fintype ιK := Fintype.ofFinite ιK
  have hFF := posDef_toBlocks₂₂ hA
  obtain rfl := eq_conjTranspose_of_posDef_fromBlocks hA
  have hpsd : (eigenSchurMatrix A_KK A_KF A_KFᴴ A_FF).PosSemidef := by
    have h := hA.posSemidef.schur_complement₂₂_covariancePseudoInverse
    rwa [covariancePseudoInverse_of_posDef hFF] at h
  refine hpsd.posDef_iff_isUnit.mpr ?_
  let _ : Invertible A_FF := hFF.isUnit.invertible
  simpa only [eigenSchurMatrix_def, invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₂₂ (A := A_KK) (B := A_KF) (C := A_KFᴴ) (D := A_FF)).mp
      hA.isUnit

/-- **Source-problem block static condensation**: eliminating cell DOFs `u_K` reduces
`A *ᵥ (u_K ⊕ᵥ u_F) = f_K ⊕ᵥ 0` equivalently to `u_K = A_KK⁻¹ *ᵥ (f_K - A_KF *ᵥ u_F)` and
`K_FF *ᵥ u_F = -(A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K))`. -/
theorem fromBlocks_mulVec_eq_iff_sourceSchur [Fintype ιK] [DecidableEq ιK] [Fintype ιF]
    {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) (u_K f_K : ιK → ℝ) (u_F : ιF → ℝ) :
    fromBlocks A_KK A_KF A_FK A_FF *ᵥ Sum.elim u_K u_F = Sum.elim f_K 0 ↔
      u_K = A_KK⁻¹ *ᵥ (f_K - A_KF *ᵥ u_F) ∧
        sourceSchurMatrix A_KK A_KF A_FK A_FF *ᵥ u_F = -(A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K)) := by
  have hKKdet : IsUnit A_KK.det :=
    (Matrix.isUnit_iff_isUnit_det A_KK).mp (posDef_toBlocks₁₁ hA).isUnit
  have hrow : fromBlocks A_KK A_KF A_FK A_FF *ᵥ Sum.elim u_K u_F = Sum.elim f_K 0 ↔
      A_KK *ᵥ u_K + A_KF *ᵥ u_F = f_K ∧ A_FK *ᵥ u_K + A_FF *ᵥ u_F = 0 := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨fun h ↦ ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨h1, h2⟩ ↦ by ext (i | j) <;> simp [h1, h2]⟩
  rw [hrow, sourceSchurMatrix_def]
  constructor
  · rintro ⟨h1, h2⟩
    have huK : u_K = A_KK⁻¹ *ᵥ (f_K - A_KF *ᵥ u_F) := by
      rw [← eq_sub_of_add_eq h1, mulVec_mulVec, nonsing_inv_mul _ hKKdet, one_mulVec]
    refine ⟨huK, ?_⟩
    rw [huK, mulVec_sub, mulVec_sub] at h2
    rw [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    calc A_FF *ᵥ u_F - A_FK *ᵥ (A_KK⁻¹ *ᵥ (A_KF *ᵥ u_F))
        = (A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K) - A_FK *ᵥ (A_KK⁻¹ *ᵥ (A_KF *ᵥ u_F)) + A_FF *ᵥ u_F) -
            A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K) := by abel
      _ = -(A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K)) := by rw [h2, zero_sub]
  · rintro ⟨huK, hF⟩
    refine ⟨by rw [huK, mulVec_mulVec, mul_nonsing_inv _ hKKdet, one_mulVec, sub_add_cancel], ?_⟩
    rw [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hF
    rw [huK, mulVec_sub, mulVec_sub]
    calc A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K) - A_FK *ᵥ (A_KK⁻¹ *ᵥ (A_KF *ᵥ u_F)) + A_FF *ᵥ u_F
        = A_FK *ᵥ (A_KK⁻¹ *ᵥ f_K) +
            (A_FF *ᵥ u_F - A_FK *ᵥ (A_KK⁻¹ *ᵥ (A_KF *ᵥ u_F))) := by abel
      _ = 0 := by rw [hF, add_neg_cancel]

/-- **Reversed eigenvalue block static condensation**: eliminating face DOFs `u_F` reduces
`A *ᵥ (u_K ⊕ᵥ u_F) = μ • ((M_KK *ᵥ u_K) ⊕ᵥ 0)` equivalently to
`u_F = -(A_FF⁻¹ *ᵥ (A_FK *ᵥ u_K))` and `K_KK *ᵥ u_K = μ • (M_KK *ᵥ u_K)`. -/
theorem fromBlocks_eigenpair_iff_eigenSchur [Fintype ιK] [Fintype ιF] [DecidableEq ιF]
    {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef)
    (M_KK : Matrix ιK ιK ℝ) (μ : ℝ) (u_K : ιK → ℝ) (u_F : ιF → ℝ) :
    fromBlocks A_KK A_KF A_FK A_FF *ᵥ Sum.elim u_K u_F = μ • Sum.elim (M_KK *ᵥ u_K) 0 ↔
      u_F = -(A_FF⁻¹ *ᵥ (A_FK *ᵥ u_K)) ∧
        eigenSchurMatrix A_KK A_KF A_FK A_FF *ᵥ u_K = μ • (M_KK *ᵥ u_K) := by
  have hFFdet : IsUnit A_FF.det :=
    (Matrix.isUnit_iff_isUnit_det A_FF).mp (posDef_toBlocks₂₂ hA).isUnit
  have hrow : fromBlocks A_KK A_KF A_FK A_FF *ᵥ Sum.elim u_K u_F =
        μ • Sum.elim (M_KK *ᵥ u_K) 0 ↔
      A_KK *ᵥ u_K + A_KF *ᵥ u_F = μ • (M_KK *ᵥ u_K) ∧ A_FK *ᵥ u_K + A_FF *ᵥ u_F = 0 := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
        funext fun j ↦ by simpa using congrFun h (Sum.inr j)⟩,
      fun ⟨h1, h2⟩ ↦ funext fun k ↦ by
        rcases k with i | j <;> [simpa using congrFun h1 i; simpa using congrFun h2 j]⟩
  rw [hrow, eigenSchurMatrix_def]
  constructor
  · rintro ⟨h1, h2⟩
    have huF : u_F = -(A_FF⁻¹ *ᵥ (A_FK *ᵥ u_K)) := by
      have h2' := eq_neg_of_add_eq_zero_right h2
      calc u_F = (A_FF⁻¹ * A_FF) *ᵥ u_F := by rw [nonsing_inv_mul _ hFFdet, one_mulVec]
        _ = A_FF⁻¹ *ᵥ (A_FF *ᵥ u_F) := by rw [mulVec_mulVec]
        _ = -(A_FF⁻¹ *ᵥ (A_FK *ᵥ u_K)) := by rw [h2', mulVec_neg]
    refine ⟨huF, ?_⟩
    rw [huF, mulVec_neg, ← sub_eq_add_neg] at h1
    simpa only [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec] using h1
  · rintro ⟨huF, hK⟩
    refine ⟨?_, by rw [huF, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hFFdet, one_mulVec,
      add_neg_cancel]⟩
    rw [huF, mulVec_neg, ← sub_eq_add_neg]
    simpa only [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec] using hK

/-- Every generalized eigenvalue `μ` of `(A, blockDiag(M_KK, 0))` with `A.PosDef` and `M_KK.PosDef`
is strictly positive whenever `u_K ≠ 0`. -/
theorem eigenvalue_pos_of_fromBlocks_eigenpair [Fintype ιK] [Fintype ιF]
    {A_KK : Matrix ιK ιK ℝ} {A_KF : Matrix ιK ιF ℝ} {A_FK : Matrix ιF ιK ℝ} {A_FF : Matrix ιF ιF ℝ}
    {M_KK : Matrix ιK ιK ℝ} (hA : (fromBlocks A_KK A_KF A_FK A_FF).PosDef) (hM : M_KK.PosDef)
    {μ : ℝ} {u_K : ιK → ℝ} {u_F : ιF → ℝ} (huK : u_K ≠ 0)
    (heig : fromBlocks A_KK A_KF A_FK A_FF *ᵥ Sum.elim u_K u_F = μ • Sum.elim (M_KK *ᵥ u_K) 0) :
    0 < μ := by
  classical
  have hK := ((fromBlocks_eigenpair_iff_eigenSchur hA M_KK μ u_K u_F).mp heig).2
  have hnum : 0 < u_K ⬝ᵥ (eigenSchurMatrix A_KK A_KF A_FK A_FF *ᵥ u_K) := by
    simpa using (posDef_eigenSchurMatrix hA).dotProduct_mulVec_pos huK
  have hden : 0 < u_K ⬝ᵥ (M_KK *ᵥ u_K) := by simpa using hM.dotProduct_mulVec_pos huK
  rw [hK, dotProduct_smul, smul_eq_mul] at hnum
  exact (mul_pos_iff_of_pos_right hden).mp hnum
end AlgebraicStaticCondensation

/-! ### 2. Variational Static Condensation (`Z_{F,0}`, `Z_{F,0}^†`, `a_K`, `T_K`) -/

section VariationalStaticCondensation
variable {V_K V_F0 : Type*}
  [NormedAddCommGroup V_K] [InnerProductSpace ℝ V_K]
  [NormedAddCommGroup V_F0] [InnerProductSpace ℝ V_F0]

/-- The face-block bilinear form `a_FF(v_F, w_F) = â((0, v_F), (0, w_F))` on `V_F0`. -/
def faceBilinForm (a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ) :
    V_F0 →L[ℝ] V_F0 →L[ℝ] ℝ :=
  a_hat.bilinearComp (inr ℝ V_K V_F0) (inr ℝ V_K V_F0)

@[simp]
theorem faceBilinForm_apply (a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ)
    (v_F w_F : V_F0) : faceBilinForm a_hat v_F w_F = a_hat (0, v_F) (0, w_F) := by rfl

/-- Coercivity of `â` restricts directly to coercivity of `faceBilinForm a_hat`. -/
theorem isCoercive_faceBilinForm {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : IsCoercive (faceBilinForm a_hat) := by
  rcases hCoer with ⟨α, hα, hle⟩
  refine ⟨α, hα, fun v_F ↦ ?_⟩
  have hnorm : ‖((0 : V_K), v_F)‖ = ‖v_F‖ := by simp [Prod.norm_def]
  simpa only [faceBilinForm_apply, hnorm] using hle (0, v_F)

section CompleteFace
variable [CompleteSpace V_F0]

/-- The **face-lifting operator** `Z_{F,0} : V_K →L[ℝ] V_F0`, mapping `v_K` to the unique face
value satisfying `â((v_K, Z_{F,0} v_K), (0, w_F)) = 0` for all `w_F ∈ V_F0`. -/
def faceLift {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : V_K →L[ℝ] V_F0 :=
  ((isCoercive_faceBilinForm hCoer).solutionOfFunctional).comp
    (-((a_hat.bilinearComp (inl ℝ V_K V_F0) (inr ℝ V_K V_F0))))

/-- Definitional unfolding of `faceLift` via Lax--Milgram on the face block. -/
theorem faceLift_def {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (v_K : V_K) :
    faceLift hCoer v_K =
      (isCoercive_faceBilinForm hCoer).solutionOfFunctional
        (-(a_hat.bilinearComp (inl ℝ V_K V_F0) (inr ℝ V_K V_F0) v_K)) := by rfl

/-- **Variational characterization of face lifting**: `â((v_K, Z_{F,0} v_K), (0, w_F)) = 0`. -/
@[simp]
theorem a_hat_faceLift {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (v_K : V_K) (w_F : V_F0) :
    a_hat (v_K, faceLift hCoer v_K) (0, w_F) = 0 := by
  have hsplit : (v_K, faceLift hCoer v_K) =
      (v_K, (0 : V_F0)) + ((0 : V_K), faceLift hCoer v_K) := by ext <;> simp
  have hface : a_hat (0, faceLift hCoer v_K) (0, w_F) = -a_hat (v_K, 0) (0, w_F) := by
    have h := (isCoercive_faceBilinForm hCoer).apply_solutionOfFunctional_eq
      (-(a_hat.bilinearComp (inl ℝ V_K V_F0) (inr ℝ V_K V_F0) v_K)) w_F
    rw [← faceLift_def hCoer v_K, faceBilinForm_apply] at h; exact h
  rw [hsplit, map_add, add_apply, hface, add_neg_cancel]

/-- Right-slot face orthogonality for a symmetric hybrid bilinear form. -/
@[simp]
theorem a_hat_faceLift_right {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (w_F : V_F0) (v_K : V_K) :
    a_hat (0, w_F) (v_K, faceLift hCoer v_K) = 0 := by rw [hSymm, a_hat_faceLift]

/-- Uniqueness of the face-lifting value `Z_{F,0} v_K`. -/
theorem eq_faceLift {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) {v_K : V_K} {v_F : V_F0}
    (hv : ∀ w_F : V_F0, a_hat (v_K, v_F) (0, w_F) = 0) : v_F = faceLift hCoer v_K := by
  refine (isCoercive_faceBilinForm hCoer).eq_solutionOfFunctional fun w_F ↦ ?_
  have hsplit : (v_K, v_F) = (v_K, (0 : V_F0)) + ((0 : V_K), v_F) := by ext <;> simp
  have hsum : a_hat (v_K, 0) (0, w_F) + a_hat (0, v_F) (0, w_F) = 0 := by
    have := hv w_F; rwa [hsplit, map_add, add_apply] at this
  simpa [faceBilinForm_apply] using eq_neg_of_add_eq_zero_right hsum

/-- Explicit pointwise bound `‖Z_{F,0} v_K‖ ≤ (‖â‖ / α) * ‖v_K‖`. -/
theorem norm_faceLift_apply_le {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) {α : ℝ} (hα : 0 < α)
    (hle : ∀ x : V_K × V_F0, α * ‖x‖ * ‖x‖ ≤ a_hat x x) (v_K : V_K) :
    ‖faceLift hCoer v_K‖ ≤ (‖a_hat‖ / α) * ‖v_K‖ := by
  set v_F := faceLift hCoer v_K
  have hnormF : ‖((0 : V_K), v_F)‖ = ‖v_F‖ := by simp [Prod.norm_def]
  have hnormK : ‖(v_K, (0 : V_F0))‖ = ‖v_K‖ := by simp [Prod.norm_def]
  have hface : a_hat (0, v_F) (0, v_F) = -a_hat (v_K, 0) (0, v_F) := by
    have hsplit : (v_K, v_F) = (v_K, (0 : V_F0)) + ((0 : V_K), v_F) := by ext <;> simp
    have h0 := a_hat_faceLift hCoer v_K v_F
    rw [hsplit, map_add, add_apply] at h0; exact eq_neg_of_add_eq_zero_right h0
  have hsq : α * ‖v_F‖ * ‖v_F‖ ≤ ‖a_hat‖ * ‖v_K‖ * ‖v_F‖ := by
    calc α * ‖v_F‖ * ‖v_F‖
        ≤ a_hat (0, v_F) (0, v_F) := by simpa only [hnormF] using hle (0, v_F)
      _ = -a_hat (v_K, 0) (0, v_F) := hface
      _ ≤ ‖a_hat (v_K, 0) (0, v_F)‖ := (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
      _ ≤ ‖a_hat‖ * ‖(v_K, (0 : V_F0))‖ * ‖((0 : V_K), v_F)‖ := a_hat.le_opNorm₂ _ _
      _ = ‖a_hat‖ * ‖v_K‖ * ‖v_F‖ := by rw [hnormK, hnormF]
  by_cases hvF : ‖v_F‖ = 0
  · rw [hvF]; positivity
  · have h1 := le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg v_F) (Ne.symm hvF))
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith

/-- Operator-norm bound `‖Z_{F,0}‖ ≤ ‖â‖ / α` for the face-lifting operator. -/
theorem norm_faceLift_le {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) {α : ℝ} (hα : 0 < α)
    (hle : ∀ x : V_K × V_F0, α * ‖x‖ * ‖x‖ ≤ a_hat x x) : ‖faceLift hCoer‖ ≤ ‖a_hat‖ / α :=
  ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hα.le)
    (norm_faceLift_apply_le hCoer hα hle)

/-- The **lifted cell-to-hybrid map** `Z_{F,0}^† v_K = (v_K, Z_{F,0} v_K)`. -/
def liftHybrid {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : V_K →L[ℝ] V_K × V_F0 :=
  (ContinuousLinearMap.id ℝ V_K).prod (faceLift hCoer)

@[simp]
theorem liftHybrid_apply {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (v_K : V_K) : liftHybrid hCoer v_K = (v_K, faceLift hCoer v_K) := by
  rfl

/-- The **condensed cell bilinear form** `a_K(v_K, w_K) = â(Z_{F,0}^† v_K, Z_{F,0}^† w_K)`. -/
def condensedBilinForm {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : V_K →L[ℝ] V_K →L[ℝ] ℝ :=
  a_hat.bilinearComp (liftHybrid hCoer) (liftHybrid hCoer)

/-- Definitional unfolding of `condensedBilinForm`. -/
theorem condensedBilinForm_def {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) :
    condensedBilinForm hCoer = a_hat.bilinearComp (liftHybrid hCoer) (liftHybrid hCoer) := by rfl

@[simp]
theorem condensedBilinForm_apply {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (v_K w_K : V_K) :
    condensedBilinForm hCoer v_K w_K = a_hat (v_K, faceLift hCoer v_K) (w_K, faceLift hCoer w_K) :=
  by rfl

/-- **Face-orthogonality**: `a_K(v_K, w_K) = â((v_K, Z_{F,0} v_K), (w_K, w_F))` for all `w_F`. -/
theorem condensedBilinForm_eq_left {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (v_K w_K : V_K) (w_F : V_F0) :
    condensedBilinForm hCoer v_K w_K = a_hat (v_K, faceLift hCoer v_K) (w_K, w_F) := by
  have hdiff : (w_K, faceLift hCoer w_K) =
      (w_K, w_F) + ((0 : V_K), faceLift hCoer w_K - w_F) := by ext <;> simp
  rw [condensedBilinForm_apply, hdiff, map_add, a_hat_faceLift, add_zero]

/-- Symmetric counterpart of `condensedBilinForm_eq_left`. -/
theorem condensedBilinForm_eq_right {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (v_K w_K : V_K) (v_F : V_F0) :
    condensedBilinForm hCoer v_K w_K = a_hat (v_K, v_F) (w_K, faceLift hCoer w_K) := by
  rw [condensedBilinForm_apply, hSymm, ← condensedBilinForm_apply,
    condensedBilinForm_eq_left hCoer w_K v_K v_F, hSymm]

/-- Symmetry of `a_K` inherited from symmetry of `â`. -/
theorem condensedBilinForm_symm {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (v_K w_K : V_K) :
    condensedBilinForm hCoer v_K w_K = condensedBilinForm hCoer w_K v_K := hSymm _ _

/-- Coercivity of `a_K` on `V_K` with the same coercivity constant as `â`. -/
theorem isCoercive_condensedBilinForm {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : IsCoercive (condensedBilinForm hCoer) := by
  rcases hCoer with ⟨α, hα, hle⟩
  refine ⟨α, hα, fun v_K ↦ ?_⟩
  have hnorm : ‖v_K‖ ≤ ‖(v_K, faceLift ⟨α, hα, hle⟩ v_K)‖ := le_max_left _ _
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hnorm hα.le) hnorm (norm_nonneg _)
    (by positivity)).trans (hle (v_K, faceLift ⟨α, hα, hle⟩ v_K))

/-- **Energy decomposition** around `Z_{F,0} v_K` for symmetric `â`. -/
theorem a_hat_self_eq_condensed_add {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (v_K : V_K) (v_F : V_F0) :
    a_hat (v_K, v_F) (v_K, v_F) =
      condensedBilinForm hCoer v_K v_K +
        a_hat (0, v_F - faceLift hCoer v_K) (0, v_F - faceLift hCoer v_K) := by
  have hsplit : (v_K, v_F) =
      (v_K, faceLift hCoer v_K) + ((0 : V_K), v_F - faceLift hCoer v_K) := by ext <;> simp
  rw [hsplit]
  simp only [map_add, add_apply, a_hat_faceLift, a_hat_faceLift_right hCoer hSymm,
    condensedBilinForm_apply, add_zero, zero_add]

/-- **Energy minimization**: `Z_{F,0} v_K` minimizes `v_F ↦ â((v_K, v_F), (v_K, v_F))`. -/
theorem condensedBilinForm_self_le {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (v_K : V_K) (v_F : V_F0) :
    condensedBilinForm hCoer v_K v_K ≤ a_hat (v_K, v_F) (v_K, v_F) := by
  rw [a_hat_self_eq_condensed_add hCoer hSymm v_K v_F]
  have hnonneg : 0 ≤ a_hat (0, v_F - faceLift hCoer v_K) (0, v_F - faceLift hCoer v_K) :=
    (isCoercive_faceBilinForm hCoer).apply_self_nonneg (v_F - faceLift hCoer v_K)
  linarith

/-- **Strict uniqueness of the energy minimizer**: `a_K(v_K, v_K) = â((v_K, v_F), (v_K, v_F))`
if and only if `v_F = Z_{F,0} v_K`. -/
theorem condensedBilinForm_self_eq_iff {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (v_K : V_K) (v_F : V_F0) :
    condensedBilinForm hCoer v_K v_K = a_hat (v_K, v_F) (v_K, v_F) ↔ v_F = faceLift hCoer v_K := by
  rw [a_hat_self_eq_condensed_add hCoer hSymm v_K v_F]
  constructor
  · intro heq
    have hzero : a_hat (0, v_F - faceLift hCoer v_K) (0, v_F - faceLift hCoer v_K) = 0 := by
      linarith
    rcases isCoercive_faceBilinForm hCoer with ⟨α, hα, hle⟩
    have hle0 : α * ‖v_F - faceLift hCoer v_K‖ * ‖v_F - faceLift hCoer v_K‖ ≤ 0 := by
      simpa only [faceBilinForm_apply, hzero] using hle (v_F - faceLift hCoer v_K)
    refine sub_eq_zero.mp ?_; by_contra h
    linarith [show 0 < α * ‖v_F - faceLift hCoer v_K‖ * ‖v_F - faceLift hCoer v_K‖ by positivity]
  · rintro rfl
    have h0 : ((0 : V_K), (0 : V_F0)) = (0 : V_K × V_F0) := rfl
    rw [sub_self, h0, map_zero, add_zero]

/-! ### 3. Condensed Solution Operator `T_K` and 3-Way Eigenvalue `List.TFAE` -/

section SolutionOperators
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Every variational HHO eigenvalue `μ` with `u_K ≠ 0` and `ι_K u_K ≠ 0` is strictly positive. -/
theorem eigenvalue_pos_of_condensed_eigenpair
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) {μ : ℝ} {u_K : V_K}
    (hu : u_K ≠ 0) (hι : ι_K u_K ≠ 0)
    (hcond : ∀ w_K : V_K, condensedBilinForm hCoer u_K w_K = μ * ⟪ι_K u_K, ι_K w_K⟫_ℝ) :
    0 < μ := by
  rcases isCoercive_condensedBilinForm hCoer with ⟨α, hα, hle⟩
  have hpos : 0 < condensedBilinForm hCoer u_K u_K :=
    lt_of_lt_of_le (by positivity : 0 < α * ‖u_K‖ * ‖u_K‖) (hle u_K)
  rw [hcond u_K] at hpos; exact (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hι)).mp hpos

variable [CompleteSpace V_K]

private def prodL2Equiv : WithLp 2 (V_K × V_F0) ≃L[ℝ] V_K × V_F0 :=
  WithLp.prodContinuousLinearEquiv 2 ℝ V_K V_F0

private def hybridBilinFormL2 (a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ) :
    WithLp 2 (V_K × V_F0) →L[ℝ] WithLp 2 (V_K × V_F0) →L[ℝ] ℝ :=
  a_hat.bilinearComp prodL2Equiv.toContinuousLinearMap prodL2Equiv.toContinuousLinearMap

omit [CompleteSpace V_K] [CompleteSpace V_F0] in
private theorem isCoercive_hybridBilinFormL2
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) : IsCoercive (hybridBilinFormL2 a_hat) := by
  rcases hCoer with ⟨α, hα, hle⟩
  refine ⟨α / 2, half_pos hα, fun x ↦ ?_⟩
  have h1 : ‖x.fst‖ ≤ ‖prodL2Equiv x‖ := le_max_left _ _
  have h2 : ‖x.snd‖ ≤ ‖prodL2Equiv x‖ := le_max_right _ _
  have hsq : ‖x‖ * ‖x‖ ≤ 2 * (‖prodL2Equiv x‖ * ‖prodL2Equiv x‖) := by
    rw [← sq, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg x.fst, norm_nonneg x.snd, norm_nonneg (prodL2Equiv x)]
  exact (by nlinarith : α / 2 * ‖x‖ * ‖x‖ ≤ α * ‖prodL2Equiv x‖ * ‖prodL2Equiv x‖).trans
    (hle (prodL2Equiv x))

private def dualPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] L) : L →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E L ℝ).flip g |>.comp (innerSL ℝ)

/-- The **coupled hybrid solution operator** `T̂_h : L →L[ℝ] V_K × V_F0` solving
`â(T̂_h f, (w_K, w_F)) = ⟪f, ι_K w_K⟫_ℝ`. -/
def coupledSolutionOp {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) : L →L[ℝ] V_K × V_F0 :=
  prodL2Equiv.toContinuousLinearMap.comp
    ((isCoercive_hybridBilinFormL2 hCoer).solutionOfFunctional.comp
      (dualPullback (ι_K.comp ((fst ℝ V_K V_F0).comp prodL2Equiv.toContinuousLinearMap))))

/-- Variational characterization of `coupledSolutionOp`. -/
@[simp]
theorem a_hat_coupledSolutionOp {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) (f : L) (w_K : V_K) (w_F : V_F0) :
    a_hat (coupledSolutionOp hCoer ι_K f) (w_K, w_F) = ⟪f, ι_K w_K⟫_ℝ := by
  simpa [coupledSolutionOp, hybridBilinFormL2, prodL2Equiv, dualPullback] using
    (isCoercive_hybridBilinFormL2 hCoer).apply_solutionOfFunctional_eq
      (dualPullback (ι_K.comp ((fst ℝ V_K V_F0).comp prodL2Equiv.toContinuousLinearMap)) f)
      (WithLp.toLp 2 (w_K, w_F))

/-- Uniqueness of the coupled hybrid solution `T̂_h f`. -/
theorem eq_coupledSolutionOp {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) {f : L} {u : V_K × V_F0}
    (hu : ∀ w_K w_F, a_hat u (w_K, w_F) = ⟪f, ι_K w_K⟫_ℝ) :
    u = coupledSolutionOp hCoer ι_K f := by
  have hL2 : WithLp.toLp 2 u =
      (isCoercive_hybridBilinFormL2 hCoer).solutionOfFunctional
        (dualPullback (ι_K.comp ((fst ℝ V_K V_F0).comp prodL2Equiv.toContinuousLinearMap)) f) := by
    refine (isCoercive_hybridBilinFormL2 hCoer).eq_solutionOfFunctional fun w ↦ ?_
    have hw : w.ofLp = (w.fst, w.snd) := rfl
    simpa [hybridBilinFormL2, prodL2Equiv, dualPullback, hw] using hu w.fst w.snd
  simpa [coupledSolutionOp, prodL2Equiv] using congrArg prodL2Equiv hL2

/-- The **condensed cell solution operator** `T_K : L →L[ℝ] V_K` solving
`a_K(T_K f, w_K) = ⟪f, ι_K w_K⟫_ℝ`. -/
def condensedSolutionOp {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) : L →L[ℝ] V_K :=
  (isCoercive_condensedBilinForm hCoer).solutionOfFunctional.comp (dualPullback ι_K)

/-- Definitional unfolding of `condensedSolutionOp`. -/
theorem condensedSolutionOp_def {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) (f : L) :
    condensedSolutionOp hCoer ι_K f =
      (isCoercive_condensedBilinForm hCoer).solutionOfFunctional ((innerSL ℝ f).comp ι_K) := by rfl

/-- Variational characterization of `condensedSolutionOp`. -/
theorem condensedBilinForm_condensedSolutionOp
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) (f : L) (w_K : V_K) :
    condensedBilinForm hCoer (condensedSolutionOp hCoer ι_K f) w_K = ⟪f, ι_K w_K⟫_ℝ := by
  simp [condensedSolutionOp_def]

/-- Uniqueness of the condensed cell solution `T_K f`. -/
theorem eq_condensedSolutionOp {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) {f : L} {u_K : V_K}
    (hu : ∀ w_K : V_K, condensedBilinForm hCoer u_K w_K = ⟪f, ι_K w_K⟫_ℝ) :
    u_K = condensedSolutionOp hCoer ι_K f := by
  rw [condensedSolutionOp_def]
  exact (isCoercive_condensedBilinForm hCoer).eq_solutionOfFunctional fun w_K ↦ by
    simpa using hu w_K

/-- **Static condensation factorization** (`T̂_h f = Z_{F,0}^† (T_K f)`). -/
theorem hatTh_eq_liftHybrid_TK {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) (f : L) :
    coupledSolutionOp hCoer ι_K f = liftHybrid hCoer (condensedSolutionOp hCoer ι_K f) := by
  symm; refine eq_coupledSolutionOp hCoer ι_K fun w_K w_F ↦ ?_
  rw [liftHybrid_apply, ← condensedBilinForm_eq_left hCoer _ w_K w_F,
    condensedBilinForm_condensedSolutionOp]

/-- Componentwise form of `hatTh_eq_liftHybrid_TK`: `(T̂_h f).1 = T_K f` and
`(T̂_h f).2 = Z_{F,0} (T_K f)`. -/
theorem coupledSolutionOp_fst_snd {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) (f : L) :
    (coupledSolutionOp hCoer ι_K f).1 = condensedSolutionOp hCoer ι_K f ∧
      (coupledSolutionOp hCoer ι_K f).2 = faceLift hCoer (condensedSolutionOp hCoer ι_K f) := by
  rw [hatTh_eq_liftHybrid_TK hCoer ι_K f]; exact ⟨rfl, rfl⟩

/-- **Symmetry / self-adjointness** of `ι_K ∘ T_K : L →L[ℝ] L`. -/
theorem condensedSolutionOp_isSymmetric {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (ι_K : V_K →L[ℝ] L) :
    (ι_K.comp (condensedSolutionOp hCoer ι_K)).IsSymmetric := by
  intro f g
  calc ⟪ι_K (condensedSolutionOp hCoer ι_K f), g⟫_ℝ
      = ⟪g, ι_K (condensedSolutionOp hCoer ι_K f)⟫_ℝ := real_inner_comm _ _
    _ = condensedBilinForm hCoer (condensedSolutionOp hCoer ι_K g)
          (condensedSolutionOp hCoer ι_K f) := (condensedBilinForm_condensedSolutionOp ..).symm
    _ = condensedBilinForm hCoer (condensedSolutionOp hCoer ι_K f)
          (condensedSolutionOp hCoer ι_K g) := condensedBilinForm_symm hCoer hSymm _ _
    _ = ⟪f, ι_K (condensedSolutionOp hCoer ι_K g)⟫_ℝ := condensedBilinForm_condensedSolutionOp ..

/-- **Self-adjointness** of `ι_K ∘ T_K` in `IsSelfAdjoint` form. -/
theorem condensedSolutionOp_isSelfAdjoint [CompleteSpace L]
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (ι_K : V_K →L[ℝ] L) :
    IsSelfAdjoint (ι_K.comp (condensedSolutionOp hCoer ι_K)) :=
  (condensedSolutionOp_isSymmetric hCoer hSymm ι_K).isSelfAdjoint

/-- **Positivity** of `ι_K ∘ T_K : L →L[ℝ] L`. -/
theorem condensedSolutionOp_isPositive {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (hSymm : ∀ x y, a_hat x y = a_hat y x) (ι_K : V_K →L[ℝ] L) :
    (ι_K.comp (condensedSolutionOp hCoer ι_K)).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨condensedSolutionOp_isSymmetric hCoer hSymm ι_K, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, real_inner_comm,
    ← condensedBilinForm_condensedSolutionOp hCoer ι_K f]
  exact (isCoercive_condensedBilinForm hCoer).apply_self_nonneg (condensedSolutionOp hCoer ι_K f)

/-- **Strict positivity** on nonzero embedded cell functions (`ι_K v_K ≠ 0`). -/
theorem condensedSolutionOp_inner_pos {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) {v_K : V_K} (hv : ι_K v_K ≠ 0) :
    0 < ⟪ι_K (condensedSolutionOp hCoer ι_K (ι_K v_K)), ι_K v_K⟫_ℝ := by
  rw [real_inner_comm, ← condensedBilinForm_condensedSolutionOp hCoer ι_K (ι_K v_K)]
  have hne : condensedSolutionOp hCoer ι_K (ι_K v_K) ≠ 0 := by
    intro h0
    have h := condensedBilinForm_condensedSolutionOp hCoer ι_K (ι_K v_K) v_K
    rw [h0, map_zero, zero_apply] at h; exact hv (inner_self_eq_zero.mp h.symm)
  rcases isCoercive_condensedBilinForm hCoer with ⟨α, hα, hle⟩
  exact lt_of_lt_of_le (by positivity : 0 < α * ‖condensedSolutionOp hCoer ι_K (ι_K v_K)‖ *
    ‖condensedSolutionOp hCoer ι_K (ι_K v_K)‖) (hle _)

/-- **Compactness** of `T_K : L →L[ℝ] V_K` when `V_K` is finite-dimensional. -/
theorem isCompactOperator_condensedSolutionOp [FiniteDimensional ℝ V_K]
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) :
    IsCompactOperator (condensedSolutionOp hCoer ι_K) :=
  LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance)

/-- **Compactness** of `ι_K ∘ T_K : L →L[ℝ] L` when `V_K` is finite-dimensional. -/
theorem isCompactOperator_comp_condensedSolutionOp [FiniteDimensional ℝ V_K]
    {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) :
    IsCompactOperator (ι_K.comp (condensedSolutionOp hCoer ι_K)) :=
  (isCompactOperator_condensedSolutionOp hCoer ι_K).clm_comp ι_K

/-- **Three-way `List.TFAE` spectral equivalence** for HHO static condensation (`μ ≠ 0`). -/
theorem hhoEigenpair_tfae {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) (ι_K : V_K →L[ℝ] L) {μ : ℝ} (hμ : μ ≠ 0) (u_K : V_K) :
    List.TFAE [
      ∃ u_F : V_F0, ∀ w_K : V_K, ∀ w_F : V_F0,
        a_hat (u_K, u_F) (w_K, w_F) = μ * ⟪ι_K u_K, ι_K w_K⟫_ℝ,
      ∀ w_K : V_K, condensedBilinForm hCoer u_K w_K = μ * ⟪ι_K u_K, ι_K w_K⟫_ℝ,
      condensedSolutionOp hCoer ι_K (ι_K u_K) = μ⁻¹ • u_K
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨u_F, hfull⟩ w_K
    have huF : u_F = faceLift hCoer u_K :=
      eq_faceLift hCoer fun w_F ↦ by simpa using hfull 0 w_F
    subst huF; rw [condensedBilinForm_apply]; exact hfull w_K (faceLift hCoer w_K)
  tfae_have 2 → 3 := by
    intro hcond; symm; refine eq_condensedSolutionOp hCoer ι_K fun w_K ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, hcond w_K, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  tfae_have 3 → 1 := by
    intro heig; refine ⟨faceLift hCoer u_K, fun w_K w_F ↦ ?_⟩
    rw [← condensedBilinForm_eq_left hCoer u_K w_K w_F]
    have h1 := condensedBilinForm_condensedSolutionOp hCoer ι_K (ι_K u_K) w_K
    rw [heig, map_smul, smul_apply, smul_eq_mul] at h1
    simpa [← mul_assoc, mul_inv_cancel₀ hμ] using congrArg (μ * ·) h1
  tfae_finish

/-- Direct cell-space specialization (`L = V_K`, `ι_K = id`) of `hhoEigenpair_tfae`. -/
theorem hhoEigenpair_tfae_self {a_hat : (V_K × V_F0) →L[ℝ] (V_K × V_F0) →L[ℝ] ℝ}
    (hCoer : IsCoercive a_hat) {μ : ℝ} (hμ : μ ≠ 0) (u_K : V_K) :
    List.TFAE [
      ∃ u_F : V_F0, ∀ w_K : V_K, ∀ w_F : V_F0,
        a_hat (u_K, u_F) (w_K, w_F) = μ * ⟪u_K, w_K⟫_ℝ,
      ∀ w_K : V_K, condensedBilinForm hCoer u_K w_K = μ * ⟪u_K, w_K⟫_ℝ,
      condensedSolutionOp hCoer (ContinuousLinearMap.id ℝ V_K) u_K = μ⁻¹ • u_K
    ] :=
  hhoEigenpair_tfae hCoer (ContinuousLinearMap.id ℝ V_K) hμ u_K
end SolutionOperators
end CompleteFace
end VariationalStaticCondensation

/-! ### 4. Concrete 2×2 Block Matrix and 1D `k = 0` HHO Example -/

section ConcreteOneDimWitness

/-- Assembled `2 × 2` hybrid block stiffness matrix `fromBlocks [[4]] [[-2]] [[-2]] [[2]]` for 1D
`k = 0` HHO at `h = 1`, `η = 2` with left Dirichlet endpoint `v_L = 0` and free right face `v_F`. -/
def oneDimStaticBlockMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ))
    (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))

/-- `oneDimStaticBlockMatrix` matches `localBilinForm` of 1D `k = 0` HHO at `h = 1`, `η = 2`. -/
theorem oneDimStaticBlockMatrix_eq_localBilinForm (u_K u_F : ℝ) :
    Sum.elim (fun _ : Fin 1 ↦ u_K) (fun _ : Fin 1 ↦ u_F) ⬝ᵥ
        (oneDimStaticBlockMatrix *ᵥ Sum.elim (fun _ : Fin 1 ↦ u_K) (fun _ : Fin 1 ↦ u_F)) =
      localBilinForm (oneDimP0GradForm 1) (oneDimP0Recon zero_lt_one) (oneDimP0Stab zero_lt_one)
        (oneDimP0ScaleF 1) 2 (u_K, u_F • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (u_K, u_F • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [localBilinForm_oneDimP0_self zero_lt_one 2]
  have h1 : (u_F • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by
    simp [EuclideanSpace.single]
  have h2 : (u_F • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = u_F := by
    simp [EuclideanSpace.single]
  rw [h1, h2]
  simp only [oneDimStaticBlockMatrix, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr]
  change u_K * (4 * u_K + -2 * u_F) + u_F * (-2 * u_K + 2 * u_F) =
    1⁻¹ * ((u_F - 0) ^ 2 + 2 * 2 * ((0 + u_F) / 2 - u_K) ^ 2); ring

/-- The concrete `2 × 2` 1D `k = 0` HHO block stiffness matrix is positive definite. -/
theorem posDef_oneDimStaticBlockMatrix : oneDimStaticBlockMatrix.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [oneDimStaticBlockMatrix, isHermitian_fromBlocks_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · set a := x (Sum.inl 0); set b := x (Sum.inr 0)
    have hval : star x ⬝ᵥ (oneDimStaticBlockMatrix *ᵥ x) = 2 * (a - b) ^ 2 + 2 * a ^ 2 := by
      simp only [oneDimStaticBlockMatrix, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one]
      change a * (4 * a + -2 * b) + b * (-2 * a + 2 * b) = 2 * (a - b) ^ 2 + 2 * a ^ 2; ring
    rw [hval]
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext k
      rcases k with i | j <;> [fin_cases i; fin_cases j] <;> [exact h.1; exact h.2]
    rcases hab with ha | hb
    · positivity
    · by_cases ha : a = 0 <;> [rw [ha]; skip] <;> positivity

/-- Explicit source Schur complement: `K_FF = [[2]] - [[-2]][[4]]⁻¹[[-2]] = [[1]]`. -/
theorem sourceSchurMatrix_oneDimStaticBlockMatrix :
    sourceSchurMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ))
      (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ))
      (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ)) = Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ) := by
  ext i j; fin_cases i; fin_cases j
  have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ))⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ)⁻¹ :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r; fin_cases s; simp [Matrix.mul_apply])
  simp only [sourceSchurMatrix_def, hinv, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.of_apply]; norm_num

/-- Explicit eigenvalue Schur complement: `K_KK = [[4]] - [[-2]][[2]]⁻¹[[-2]] = [[2]]`. -/
theorem eigenSchurMatrix_oneDimStaticBlockMatrix :
    eigenSchurMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ))
      (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ))
      (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ)) = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
  ext i j; fin_cases i; fin_cases j
  have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ)⁻¹ :=
    Matrix.inv_eq_right_inv (by ext r s; fin_cases r; fin_cases s; simp [Matrix.mul_apply])
  simp only [eigenSchurMatrix_def, hinv, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.of_apply]; norm_num

/-- Both concrete Schur complements `[[1]]` and `[[2]]` are positive definite. -/
theorem posDef_oneDimSchurMatrices :
    (sourceSchurMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ))
        (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ))
        (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))).PosDef ∧
      (eigenSchurMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (4 : ℝ))
        (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ)) (Matrix.of fun (_ _ : Fin 1) ↦ (-2 : ℝ))
        (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))).PosDef :=
  ⟨posDef_sourceSchurMatrix posDef_oneDimStaticBlockMatrix,
    posDef_eigenSchurMatrix posDef_oneDimStaticBlockMatrix⟩

/-- Exact algebraic generalized eigenpair `(μ = 2, u_K = ![1], u_F = ![1])` with `M_KK = 1`. -/
theorem oneDimStaticBlockMatrix_eigenpair :
    oneDimStaticBlockMatrix *ᵥ Sum.elim (![1] : Fin 1 → ℝ) ![1] =
        (2 : ℝ) • Sum.elim ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1]) 0 ∧ (0 : ℝ) < 2 := by
  have heig : oneDimStaticBlockMatrix *ᵥ Sum.elim (![1] : Fin 1 → ℝ) ![1] =
      (2 : ℝ) • Sum.elim ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1]) 0 := by
    ext k; rcases k with i | j
    · fin_cases i; simp [oneDimStaticBlockMatrix, mulVec, dotProduct]; norm_num
    · fin_cases j; simp [oneDimStaticBlockMatrix, mulVec, dotProduct]
  exact ⟨heig, eigenvalue_pos_of_fromBlocks_eigenpair posDef_oneDimStaticBlockMatrix
    PosDef.one (by simp) heig⟩

/-- Concrete continuous hybrid bilinear form `â((u_K, u_F), (w_K, w_F)) = 4 u_K w_K - 2 u_K w_F -
2 u_F w_K + 2 u_F w_F` on `ℝ × ℝ`, representing 1D `k = 0` HHO (`h = 1`, `η = 2`). -/
def oneDimHybridForm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (4 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ)
  - (2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (snd ℝ ℝ ℝ)
  - (2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (fst ℝ ℝ ℝ)
  + (2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

@[simp]
theorem oneDimHybridForm_apply (v w : ℝ × ℝ) :
    oneDimHybridForm v w = 4 * v.1 * w.1 - 2 * v.1 * w.2 - 2 * v.2 * w.1 + 2 * v.2 * w.2 := by
  simp only [oneDimHybridForm, add_apply, sub_apply, smul_apply, bilinearComp_apply,
    coe_fst', coe_snd', ContinuousLinearMap.mul_apply', smul_eq_mul]; ring

/-- Symmetry of `oneDimHybridForm`. -/
theorem oneDimHybridForm_symm (v w : ℝ × ℝ) :
    oneDimHybridForm v w = oneDimHybridForm w v := by simp only [oneDimHybridForm_apply]; ring

/-- Coercivity of `oneDimHybridForm` on `ℝ × ℝ` with explicit constant `1 / 2`. -/
theorem isCoercive_oneDimHybridForm : IsCoercive oneDimHybridForm := by
  refine ⟨(1 : ℝ) / 2, by norm_num, fun v ↦ ?_⟩
  rw [oneDimHybridForm_apply]
  have hnorm : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |v.1| |v.2| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg v.1]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg v.2]
  have hquad : (1 / 2 : ℝ) * (v.1 ^ 2 + v.2 ^ 2) ≤
      4 * v.1 * v.1 - 2 * v.1 * v.2 - 2 * v.2 * v.1 + 2 * v.2 * v.2 := by
    nlinarith [sq_nonneg (2 * v.1 - v.2), sq_nonneg v.1, sq_nonneg v.2]
  rw [show (1 / 2 : ℝ) * ‖v‖ * ‖v‖ = (1 / 2 : ℝ) * ‖v‖ ^ 2 by ring]; linarith

/-- Explicit face lift for 1D `k = 0` HHO (`h = 1`, `η = 2`): `Z_{F,0}(v_K) = v_K`. -/
@[simp]
theorem faceLift_oneDimHybridForm (v_K : ℝ) :
    faceLift isCoercive_oneDimHybridForm v_K = v_K :=
  (eq_faceLift isCoercive_oneDimHybridForm fun w_F ↦ by
    simp only [oneDimHybridForm_apply]; ring).symm

/-- Explicit condensed cell bilinear form for 1D `k = 0` HHO: `a_K(v_K, w_K) = 2 * v_K * w_K`. -/
theorem condensedBilinForm_oneDimHybridForm (v_K w_K : ℝ) :
    condensedBilinForm isCoercive_oneDimHybridForm v_K w_K = 2 * v_K * w_K := by
  simp only [condensedBilinForm_apply, faceLift_oneDimHybridForm, oneDimHybridForm_apply]; ring

/-- Concrete example of the 3-way `List.TFAE` spectral equivalence on `ℝ × ℝ` at `μ = 2`,
`u_K = 1`: all three equivalent statements of `hhoEigenpair_tfae_self` hold simultaneously. -/
theorem hhoEigenpair_tfae_oneDimWitness :
    (∃ u_F : ℝ, ∀ w_K w_F : ℝ,
      oneDimHybridForm (1, u_F) (w_K, w_F) = 2 * ⟪(1 : ℝ), w_K⟫_ℝ) ∧
    (∀ w_K : ℝ, condensedBilinForm isCoercive_oneDimHybridForm 1 w_K = 2 * ⟪(1 : ℝ), w_K⟫_ℝ) ∧
    (condensedSolutionOp isCoercive_oneDimHybridForm (ContinuousLinearMap.id ℝ ℝ) 1 =
      (2 : ℝ)⁻¹ • (1 : ℝ)) := by
  have htfae := hhoEigenpair_tfae_self isCoercive_oneDimHybridForm (by norm_num : (2 : ℝ) ≠ 0) 1
  have h2 : ∀ w_K : ℝ,
      condensedBilinForm isCoercive_oneDimHybridForm 1 w_K = 2 * ⟪(1 : ℝ), w_K⟫_ℝ := fun w_K ↦ by
    simp only [condensedBilinForm_oneDimHybridForm, RCLike.inner_apply, conj_trivial]; ring
  exact ⟨(htfae.out 2 1).mp h2, h2, (htfae.out 2 3).mp h2⟩
end ConcreteOneDimWitness
end HybridHighOrder
end
