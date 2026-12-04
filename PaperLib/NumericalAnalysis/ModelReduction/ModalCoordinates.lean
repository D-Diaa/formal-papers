module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generalized Symmetric-SPD Eigenproblems, Modal Coordinate Reduction, and Companion Linearization

Reusable theory for generalized symmetric–positive-definite (SPD) matrix eigenproblems
$W v = \lambda D v$, $D$-orthonormal modal coordinate reduction (MCR) of second-order linear ODE
systems $\phi \ddot{u} + \psi \dot{u} = L u$ with $L = D^{-1} W$, and first-order companion block
linearization on top of `PaperLib.NumericalAnalysis.ModelReduction.WeightedProj`,
`Mathlib.Analysis.Matrix.Order`, and `Mathlib.Analysis.Matrix.Spectrum`.

## Main declarations

- **Generalized symmetric-SPD eigenproblem and similarity transformation**:
  - `PaperLib.NumericalAnalysis.symmetrizedOperator`,
    `PaperLib.NumericalAnalysis.symmetrizedOperator_def`,
    `PaperLib.NumericalAnalysis.isHermitian_symmetrizedOperator`,
    `PaperLib.NumericalAnalysis.inv_mul_eq_similarity_symmetrizedOperator`.
  - `PaperLib.NumericalAnalysis.mulVec_col_of_mul_eq_mul_diagonal`,
    `PaperLib.NumericalAnalysis.exists_dOrthonormal_eigenbasis`,
    `PaperLib.NumericalAnalysis.exists_dOrthonormal_eigenbasis_monotone`,
    `PaperLib.NumericalAnalysis.exists_dOrthonormal_eigenbasis_antitone`.
  - `PaperLib.NumericalAnalysis.eigenvalue_nonpos_of_neg_posSemidef`,
    `PaperLib.NumericalAnalysis.eigenvalue_nonneg_of_posSemidef`,
    `PaperLib.NumericalAnalysis.inv_mul_mulVec_ones_eq_zero`.
- **Modal Coordinate Reduction (MCR) for second-order linear ODE systems**:
  - `PaperLib.NumericalAnalysis.reducedBasis`, `PaperLib.NumericalAnalysis.reducedBasis_def`,
    `PaperLib.NumericalAnalysis.reducedBasis_apply`, `PaperLib.NumericalAnalysis.reducedEigenDiag`,
    `PaperLib.NumericalAnalysis.reducedEigenDiag_def`,
    `PaperLib.NumericalAnalysis.reducedEigenDiag_apply_same`,
    `PaperLib.NumericalAnalysis.reducedEigenDiag_apply_of_ne`,
    `PaperLib.NumericalAnalysis.reducedEigenDiag_mulVec`.
  - `PaperLib.NumericalAnalysis.isQOrthonormal_reducedBasis`,
    `PaperLib.NumericalAnalysis.mul_reducedBasis_eq`,
    `PaperLib.NumericalAnalysis.transpose_reducedBasis_mul_mul_eq`,
    `PaperLib.NumericalAnalysis.transpose_reducedBasis_mul_inv_mul_eq`.
  - `PaperLib.NumericalAnalysis.fullModalCoord_ode_iff`,
    `PaperLib.NumericalAnalysis.reducedModalCoord_ode`,
    `PaperLib.NumericalAnalysis.reconstructedModal_ode`,
    `PaperLib.NumericalAnalysis.reducedModal_dirac_init`,
    `PaperLib.NumericalAnalysis.reducedModal_zero_init`.
- **First-order companion block linearization**:
  - `PaperLib.NumericalAnalysis.companionMatrix`, `PaperLib.NumericalAnalysis.companionMatrix_def`,
    `PaperLib.NumericalAnalysis.companionMatrix_one_left`,
    `PaperLib.NumericalAnalysis.companionMatrix_mulVec_elim`,
    `PaperLib.NumericalAnalysis.elim_eq_companionMatrix_mulVec_iff`,
    `PaperLib.NumericalAnalysis.hasDerivAt_companion_of_hasDerivAt_iff`,
    `PaperLib.NumericalAnalysis.hasDerivAt_companion_iff`,
    `PaperLib.NumericalAnalysis.fromBlocks_mul_companionMatrix_eq`,
    `PaperLib.NumericalAnalysis.reducedCompanion_ode`.
- **Non-vacuity and sharpness witness on `Fin 2`**:
  - `PaperLib.NumericalAnalysis.modalCoordinates_witness_fin_two`.
-/

public section

open scoped Matrix MatrixOrder

namespace PaperLib.NumericalAnalysis

/-! ### 1. Generalized Symmetric-SPD Eigenproblem and Similarity Transformation -/

section GeneralizedEigenproblem

variable {n : Type*} [Fintype n]

private lemma posDef_of_posSemidef_mul_self_eq {S D : Matrix n n ℝ} (hD : D.PosDef)
    (hpsd : S.PosSemidef) (hsq : S * S = D) : S.PosDef := by
  classical
  rw [hpsd.posDef_iff_det_ne_zero]
  intro hdet
  have hdet_sq : (S * S).det = D.det := congrArg Matrix.det hsq
  rw [Matrix.det_mul, hdet, zero_mul] at hdet_sq
  exact hD.det_pos.ne' hdet_sq.symm

private lemma cfcSqrt_inv_mul_self [DecidableEq n] {D : Matrix n n ℝ} (hD : D.PosDef) :
    (CFC.sqrt D)⁻¹ * (CFC.sqrt D)⁻¹ = D⁻¹ := by
  rw [hD.posSemidef.inv_sqrt]
  exact CFC.sqrt_mul_sqrt_self D⁻¹ hD.inv.posSemidef.nonneg

/-- The symmetrized operator $B = D^{-1/2} W D^{-1/2}$ associated to a matrix `W` and weight
matrix `D`, defined via the continuous functional calculus square root `CFC.sqrt D`. -/
noncomputable def symmetrizedOperator [DecidableEq n] (W D : Matrix n n ℝ) : Matrix n n ℝ :=
  (CFC.sqrt D)⁻¹ * W * (CFC.sqrt D)⁻¹

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.symmetrizedOperator`. -/
theorem symmetrizedOperator_def [DecidableEq n] (W D : Matrix n n ℝ) :
    symmetrizedOperator W D = (CFC.sqrt D)⁻¹ * W * (CFC.sqrt D)⁻¹ := by
  rfl

/-- If `W` is symmetric (`W.IsHermitian`) and `D` is positive definite, then the symmetrized
operator $D^{-1/2} W D^{-1/2}$ is symmetric. -/
theorem isHermitian_symmetrizedOperator [DecidableEq n] {W D : Matrix n n ℝ}
    (hW : W.IsHermitian) (hD : D.PosDef) :
    (symmetrizedOperator W D).IsHermitian := by
  have hS : (CFC.sqrt D).PosDef :=
    posDef_of_posSemidef_mul_self_eq hD (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D))
      (CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg)
  have hSinv : ((CFC.sqrt D)⁻¹).IsHermitian := hS.inv.isHermitian
  rw [symmetrizedOperator_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hSinv.eq, hW.eq, Matrix.mul_assoc]

/-- Similarity relation $D^{-1} W = D^{-1/2} (D^{-1/2} W D^{-1/2}) D^{1/2}$ for positive-definite
`D`. -/
theorem inv_mul_eq_similarity_symmetrizedOperator [DecidableEq n] {D : Matrix n n ℝ}
    (W : Matrix n n ℝ) (hD : D.PosDef) :
    D⁻¹ * W = (CFC.sqrt D)⁻¹ * symmetrizedOperator W D * CFC.sqrt D := by
  have hS : (CFC.sqrt D).PosDef :=
    posDef_of_posSemidef_mul_self_eq hD (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D))
      (CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg)
  have hSdet : IsUnit (CFC.sqrt D).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [symmetrizedOperator_def]
  calc D⁻¹ * W
    _ = ((CFC.sqrt D)⁻¹ * (CFC.sqrt D)⁻¹) * W * ((CFC.sqrt D)⁻¹ * CFC.sqrt D) := by
      rw [cfcSqrt_inv_mul_self hD, Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one]
    _ = (CFC.sqrt D)⁻¹ * ((CFC.sqrt D)⁻¹ * W * (CFC.sqrt D)⁻¹) * CFC.sqrt D := by
      simp only [Matrix.mul_assoc]

/-- Column-wise generalized eigenrelation extracted from the matrix equation
$W V = D V \mathrm{diag}(\lambda)$. -/
theorem mulVec_col_of_mul_eq_mul_diagonal [DecidableEq n] {W D V : Matrix n n ℝ} {lam : n → ℝ}
    (heig : W * V = D * V * Matrix.diagonal lam) (j : n) :
    W *ᵥ (fun i ↦ V i j) = lam j • (D *ᵥ (fun i ↦ V i j)) := by
  ext i
  have h := congrArg (fun M : Matrix n n ℝ ↦ M i j) heig
  rw [Matrix.mul_diagonal] at h
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (lam j)] using h

private theorem dOrthonormal_eigenbasis_of_basic [DecidableEq n] {W D V : Matrix n n ℝ}
    {lam : n → ℝ} (hD : D.PosDef) (hV : Matrix.IsQOrthonormal D V)
    (hWV : W * V = D * V * Matrix.diagonal lam) :
    Matrix.IsQOrthonormal D V ∧
      IsUnit V.det ∧ V⁻¹ = Vᵀ * D ∧
      W * V = D * V * Matrix.diagonal lam ∧
      (D⁻¹ * W) * V = V * Matrix.diagonal lam ∧
      D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D ∧
      Matrix.diagonal lam = Vᵀ * W * V ∧
      LinearIndependent ℝ (fun j : n ↦ fun i : n ↦ V i j) := by
  have hVtDV : Vᵀ * D * V = 1 := (Matrix.isQOrthonormal_def D V).mp hV
  have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have hVdet : IsUnit V.det := by
    have hdet : V.det * (D.det * V.det) = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose, mul_assoc] using congrArg Matrix.det hVtDV
    exact IsUnit.of_mul_eq_one (D.det * V.det) hdet
  have hVinv : V⁻¹ = Vᵀ * D := Matrix.inv_eq_left_inv hVtDV
  have hDV : (D⁻¹ * W) * V = V * Matrix.diagonal lam := by
    calc (D⁻¹ * W) * V
      _ = D⁻¹ * (W * V) := Matrix.mul_assoc D⁻¹ W V
      _ = D⁻¹ * (D * V * Matrix.diagonal lam) := by rw [hWV]
      _ = (D⁻¹ * D) * (V * Matrix.diagonal lam) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lam := by rw [Matrix.nonsing_inv_mul D hDdet, Matrix.one_mul]
  have hDW : D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D := by
    calc D⁻¹ * W
      _ = (D⁻¹ * W) * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
      _ = ((D⁻¹ * W) * V) * (Vᵀ * D) := by rw [hVinv]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lam * Vᵀ * D := by rw [hDV]; simp only [Matrix.mul_assoc]
  have hdiag : Matrix.diagonal lam = Vᵀ * W * V := by
    calc Matrix.diagonal lam
      _ = (Vᵀ * D * V) * Matrix.diagonal lam := by rw [hVtDV, Matrix.one_mul]
      _ = Vᵀ * (D * V * Matrix.diagonal lam) := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (W * V) := by rw [hWV]
      _ = Vᵀ * W * V := (Matrix.mul_assoc Vᵀ W V).symm
  have hli : LinearIndependent ℝ (fun j : n ↦ fun i : n ↦ V i j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero (isUnit_iff_ne_zero.mp hVdet)
  exact ⟨hV, hVdet, hVinv, hWV, hDV, hDW, hdiag, hli⟩

private theorem dOrthonormal_eigenbasis_reindex [DecidableEq n] {W D V : Matrix n n ℝ}
    {lam : n → ℝ} (hD : D.PosDef) (hV : Matrix.IsQOrthonormal D V)
    (hWV : W * V = D * V * Matrix.diagonal lam) (σ : Equiv.Perm n) :
    let V' : Matrix n n ℝ := Matrix.of fun i j ↦ V i (σ j)
    let lam' : n → ℝ := lam ∘ σ
    Matrix.IsQOrthonormal D V' ∧
      IsUnit V'.det ∧ V'⁻¹ = V'ᵀ * D ∧
      W * V' = D * V' * Matrix.diagonal lam' ∧
      (D⁻¹ * W) * V' = V' * Matrix.diagonal lam' ∧
      D⁻¹ * W = V' * Matrix.diagonal lam' * V'ᵀ * D ∧
      Matrix.diagonal lam' = V'ᵀ * W * V' ∧
      LinearIndependent ℝ (fun j : n ↦ fun i : n ↦ V' i j) := by
  dsimp only
  let V' : Matrix n n ℝ := Matrix.of fun i j ↦ V i (σ j)
  let lam' : n → ℝ := lam ∘ σ
  have hVtDV : Vᵀ * D * V = 1 := (Matrix.isQOrthonormal_def D V).mp hV
  have hV' : Matrix.IsQOrthonormal D V' := by
    rw [Matrix.isQOrthonormal_def]
    ext j k
    have hjk := congrArg (fun M : Matrix n n ℝ ↦ M (σ j) (σ k)) hVtDV
    simpa [V', Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using hjk
  have hWV' : W * V' = D * V' * Matrix.diagonal lam' := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℝ ↦ M i (σ j)) hWV
    rw [Matrix.mul_diagonal] at hij
    rw [Matrix.mul_diagonal]
    simpa [V', lam', Matrix.mul_apply] using hij
  exact dOrthonormal_eigenbasis_of_basic hD hV' hWV'

/-- **Spectral decomposition for generalized symmetric-SPD eigenproblems**: for symmetric `W` and
positive-definite `D`, there exist a $D$-orthonormal eigenvector matrix `V` and real eigenvalues
`lam` simultaneously diagonalizing the pencil `(W, D)` and the operator $D^{-1} W$. -/
theorem exists_dOrthonormal_eigenbasis [DecidableEq n] {W D : Matrix n n ℝ}
    (hW : W.IsHermitian) (hD : D.PosDef) :
    ∃ (V : Matrix n n ℝ) (lam : n → ℝ),
      Matrix.IsQOrthonormal D V ∧
        IsUnit V.det ∧ V⁻¹ = Vᵀ * D ∧
        W * V = D * V * Matrix.diagonal lam ∧
        (D⁻¹ * W) * V = V * Matrix.diagonal lam ∧
        D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D ∧
        Matrix.diagonal lam = Vᵀ * W * V ∧
        LinearIndependent ℝ (fun j : n ↦ fun i : n ↦ V i j) := by
  let S : Matrix n n ℝ := CFC.sqrt D
  let Sinv : Matrix n n ℝ := (CFC.sqrt D)⁻¹
  have hS_mul_S : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hS : S.PosDef := posDef_of_posSemidef_mul_self_eq hD
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)) hS_mul_S
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSinv_mul_S : Sinv * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hS_mul_Sinv : S * Sinv = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSinv_symm : Sinvᵀ = Sinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.inv.isHermitian
  let B : Matrix n n ℝ := symmetrizedOperator W D
  have hB : B.IsHermitian := isHermitian_symmetrizedOperator hW hD
  let Q : Matrix n n ℝ := hB.eigenvectorUnitary
  let lam : n → ℝ := hB.eigenvalues
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hBQ : B * Q = Q * Matrix.diagonal lam := by
    have hspec : B = Q * Matrix.diagonal lam * Qᵀ := by
      simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hB.spectral_theorem
    calc B * Q
      _ = (Q * Matrix.diagonal lam * Qᵀ) * Q := by rw [hspec]
      _ = Q * Matrix.diagonal lam * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam := by rw [hQtQ, Matrix.mul_one]
  let V : Matrix n n ℝ := Sinv * Q
  have hV : Matrix.IsQOrthonormal D V := by
    rw [Matrix.isQOrthonormal_def]
    calc Vᵀ * D * V
      _ = (Qᵀ * Sinvᵀ) * (S * S) * (Sinv * Q) := by
        rw [Matrix.transpose_mul, hS_mul_S]
      _ = Qᵀ * (Sinv * S) * (S * Sinv) * Q := by
        rw [hSinv_symm]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hSinv_mul_S, hS_mul_Sinv, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hQtQ
  have hW_eq : W = S * B * S := by
    calc W
      _ = (S * Sinv) * W * (Sinv * S) := by rw [hS_mul_Sinv, hSinv_mul_S, Matrix.one_mul,
          Matrix.mul_one]
      _ = S * (Sinv * W * Sinv) * S := by simp only [Matrix.mul_assoc]
      _ = S * B * S := rfl
  have hWV : W * V = D * V * Matrix.diagonal lam := by
    calc W * V
      _ = (S * B * S) * (Sinv * Q) := by rw [hW_eq]
      _ = S * B * (S * Sinv) * Q := by simp only [Matrix.mul_assoc]
      _ = S * (B * Q) := by rw [hS_mul_Sinv, Matrix.mul_one, Matrix.mul_assoc]
      _ = S * (Q * Matrix.diagonal lam) := by rw [hBQ]
      _ = (S * (S * Sinv)) * Q * Matrix.diagonal lam := by
        rw [hS_mul_Sinv, Matrix.mul_one, Matrix.mul_assoc]
      _ = (S * S) * (Sinv * Q) * Matrix.diagonal lam := by simp only [Matrix.mul_assoc]
      _ = D * V * Matrix.diagonal lam := by rw [hS_mul_S]
  exact ⟨V, lam, dOrthonormal_eigenbasis_of_basic hD hV hWV⟩

/-- **Monotone ordered spectral decomposition on `Fin N`**: same conclusion as
`exists_dOrthonormal_eigenbasis` with eigenvalues ordered nondecreasingly (`Monotone lam`). -/
theorem exists_dOrthonormal_eigenbasis_monotone {N : ℕ} {W D : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsHermitian) (hD : D.PosDef) :
    ∃ (V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Monotone lam ∧
        Matrix.IsQOrthonormal D V ∧
        IsUnit V.det ∧ V⁻¹ = Vᵀ * D ∧
        W * V = D * V * Matrix.diagonal lam ∧
        (D⁻¹ * W) * V = V * Matrix.diagonal lam ∧
        D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D ∧
        Matrix.diagonal lam = Vᵀ * W * V ∧
        LinearIndependent ℝ (fun j : Fin N ↦ fun i : Fin N ↦ V i j) := by
  obtain ⟨V, lam, hV, -, -, hWV, -, -, -, -⟩ := exists_dOrthonormal_eigenbasis hW hD
  let σ : Equiv.Perm (Fin N) := Tuple.sort lam
  exact ⟨Matrix.of fun i j ↦ V i (σ j), lam ∘ σ, Tuple.monotone_sort lam,
    dOrthonormal_eigenbasis_reindex hD hV hWV σ⟩

/-- **Antitone ordered spectral decomposition on `Fin N`**: same conclusion as
`exists_dOrthonormal_eigenbasis` with eigenvalues ordered nonincreasingly (`Antitone lam`). -/
theorem exists_dOrthonormal_eigenbasis_antitone {N : ℕ} {W D : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsHermitian) (hD : D.PosDef) :
    ∃ (V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Antitone lam ∧
        Matrix.IsQOrthonormal D V ∧
        IsUnit V.det ∧ V⁻¹ = Vᵀ * D ∧
        W * V = D * V * Matrix.diagonal lam ∧
        (D⁻¹ * W) * V = V * Matrix.diagonal lam ∧
        D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D ∧
        Matrix.diagonal lam = Vᵀ * W * V ∧
        LinearIndependent ℝ (fun j : Fin N ↦ fun i : Fin N ↦ V i j) := by
  obtain ⟨V, lam, hV, -, -, hWV, -, -, -, -⟩ := exists_dOrthonormal_eigenbasis hW hD
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc lam
  exact ⟨Matrix.of fun i j ↦ V i (σ j), lam ∘ σ, Tuple.antitone_sortDesc lam,
    dOrthonormal_eigenbasis_reindex hD hV hWV σ⟩

/-- Generalized eigenvalues of a negative-semidefinite matrix `W` (`(-W).PosSemidef`) relative to a
positive-definite `D` are nonpositive. -/
theorem eigenvalue_nonpos_of_neg_posSemidef {W D : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (hW : (-W).PosSemidef) (hD : D.PosDef) (heig : W *ᵥ v = lam • (D *ᵥ v)) (hv : v ≠ 0) :
    lam ≤ 0 := by
  have hneg : 0 ≤ v ⬝ᵥ ((-W) *ᵥ v) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg v
  have hWle : v ⬝ᵥ (W *ᵥ v) ≤ 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg] at hneg
    linarith
  have hDpos : 0 < v ⬝ᵥ (D *ᵥ v) := by
    simpa only [star_trivial] using hD.dotProduct_mulVec_pos hv
  have hray : v ⬝ᵥ (W *ᵥ v) = lam * (v ⬝ᵥ (D *ᵥ v)) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- Generalized eigenvalues of a positive-semidefinite matrix `W` relative to a positive-definite
`D` are nonnegative. -/
theorem eigenvalue_nonneg_of_posSemidef {W D : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (hW : W.PosSemidef) (hD : D.PosDef) (heig : W *ᵥ v = lam • (D *ᵥ v)) (hv : v ≠ 0) :
    0 ≤ lam := by
  have hnegW : (-(-W)).PosSemidef := by simpa using hW
  have hnegeig : (-W) *ᵥ v = (-lam) • (D *ᵥ v) := by
    rw [Matrix.neg_mulVec, heig, neg_smul]
  linarith [eigenvalue_nonpos_of_neg_posSemidef hnegW hD hnegeig hv]

/-- If the constant-ones vector lies in the kernel of `W`, then it also lies in the kernel of
$D^{-1} W$. -/
theorem inv_mul_mulVec_ones_eq_zero [DecidableEq n] {W D : Matrix n n ℝ}
    (hW : W *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    (D⁻¹ * W) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [← Matrix.mulVec_mulVec, hW, Matrix.mulVec_zero]

end GeneralizedEigenproblem

/-! ### 2. Modal Coordinate Reduction for Second-Order Linear ODE Systems -/

section ModalCoordinateReduction

variable {n r : Type*}

private lemma hasDerivAt_mulVec {m k : Type*} [Fintype k] (A : Matrix m k ℝ)
    {u : ℝ → k → ℝ} {u' : k → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ A *ᵥ u s) (A *ᵥ u') t := by
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hu j).const_mul (A i j)

/-- The reduced modal basis matrix $V_r \in \mathbb{R}^{n \times r}$ formed by selecting columns of
`V` along an embedding `ι : r ↪ n`. -/
def reducedBasis (V : Matrix n n ℝ) (ι : r ↪ n) : Matrix n r ℝ :=
  Matrix.of fun i j ↦ V i (ι j)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.reducedBasis`. -/
theorem reducedBasis_def (V : Matrix n n ℝ) (ι : r ↪ n) :
    reducedBasis V ι = Matrix.of fun i j ↦ V i (ι j) := by
  rfl

@[simp, grind =]
theorem reducedBasis_apply (V : Matrix n n ℝ) (ι : r ↪ n) (i : n) (j : r) :
    reducedBasis V ι i j = V i (ι j) := by
  rfl

/-- The reduced diagonal eigenvalue matrix $\Lambda_r = \mathrm{diag}(\lambda \circ \iota)$
selected along `ι : r ↪ n`. -/
def reducedEigenDiag [DecidableEq r] (lam : n → ℝ) (ι : r ↪ n) : Matrix r r ℝ :=
  Matrix.diagonal (lam ∘ ι)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.reducedEigenDiag`. -/
theorem reducedEigenDiag_def [DecidableEq r] (lam : n → ℝ) (ι : r ↪ n) :
    reducedEigenDiag lam ι = Matrix.diagonal (lam ∘ ι) := by
  rfl

@[simp, grind =]
theorem reducedEigenDiag_apply_same [DecidableEq r] (lam : n → ℝ) (ι : r ↪ n) (j : r) :
    reducedEigenDiag lam ι j j = lam (ι j) := by
  simp [reducedEigenDiag]

@[simp, grind =]
theorem reducedEigenDiag_apply_of_ne [DecidableEq r] (lam : n → ℝ) (ι : r ↪ n) {j k : r}
    (hjk : j ≠ k) :
    reducedEigenDiag lam ι j k = 0 := by
  simp [reducedEigenDiag, hjk]

@[simp, grind =]
theorem reducedEigenDiag_mulVec [Fintype r] [DecidableEq r] (lam : n → ℝ) (ι : r ↪ n)
    (w : r → ℝ) :
    reducedEigenDiag lam ι *ᵥ w = fun j ↦ lam (ι j) * w j := by
  ext j
  simp [reducedEigenDiag, Matrix.mulVec_diagonal]

variable [Fintype n]

/-- Column subselection preserves $D$-orthonormality: if `Matrix.IsQOrthonormal D V`, then
`Matrix.IsQOrthonormal D (reducedBasis V ι)`. -/
theorem isQOrthonormal_reducedBasis [DecidableEq n] [DecidableEq r] {D V : Matrix n n ℝ}
    (hV : Matrix.IsQOrthonormal D V) (ι : r ↪ n) :
    Matrix.IsQOrthonormal D (reducedBasis V ι) := by
  rw [Matrix.isQOrthonormal_def] at hV ⊢
  ext j k
  have hjk := congrArg (fun M : Matrix n n ℝ ↦ M (ι j) (ι k)) hV
  simpa [reducedBasis_def, Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff] using hjk

/-- Right intertwining on the reduced basis: if `L * V = V * Matrix.diagonal lam`, then
$L V_r = V_r \Lambda_r$. -/
theorem mul_reducedBasis_eq [Fintype r] [DecidableEq n] [DecidableEq r] {L V : Matrix n n ℝ}
    {lam : n → ℝ} (hL : L * V = V * Matrix.diagonal lam) (ι : r ↪ n) :
    L * reducedBasis V ι = reducedBasis V ι * reducedEigenDiag lam ι := by
  ext i j
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i (ι j)) hL
  rw [Matrix.mul_diagonal] at hij
  rw [reducedEigenDiag_def, Matrix.mul_diagonal]
  simpa [reducedBasis_def, Matrix.mul_apply] using hij

/-- Left intertwining of the modal projection matrix $V_r^{\mathsf{T}} D$ with
$L = V \mathrm{diag}(\lambda) V^{\mathsf{T}} D$:
$(V_r^{\mathsf{T}} D) L = \Lambda_r (V_r^{\mathsf{T}} D)$. -/
theorem transpose_reducedBasis_mul_mul_eq [Fintype r] [DecidableEq n] [DecidableEq r]
    {D L V : Matrix n n ℝ} {lam : n → ℝ} (hV : Matrix.IsQOrthonormal D V)
    (hL : L = V * Matrix.diagonal lam * Vᵀ * D) (ι : r ↪ n) :
    (reducedBasis V ι)ᵀ * D * L = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D) := by
  have hVtDV : Vᵀ * D * V = 1 := (Matrix.isQOrthonormal_def D V).mp hV
  have hVVtD : V * (Vᵀ * D) = 1 := mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using hVtDV)
  have hmid : (reducedBasis V ι)ᵀ * D * V * Matrix.diagonal lam =
      reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D * V) := by
    ext j k
    have hjk : ((reducedBasis V ι)ᵀ * D * V) j k = (1 : Matrix n n ℝ) (ι j) k := by
      have h := congrArg (fun M : Matrix n n ℝ ↦ M (ι j) k) hVtDV
      simpa [reducedBasis_def, Matrix.mul_apply] using h
    rw [Matrix.mul_diagonal, reducedEigenDiag_def, Matrix.diagonal_mul, hjk]
    by_cases h : ι j = k
    · subst h; simp
    · simp [h]
  calc (reducedBasis V ι)ᵀ * D * L
    _ = ((reducedBasis V ι)ᵀ * D * V * Matrix.diagonal lam) * (Vᵀ * D) := by
      rw [hL]; simp only [Matrix.mul_assoc]
    _ = (reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D * V)) * (Vᵀ * D) := by rw [hmid]
    _ = reducedEigenDiag lam ι * (((reducedBasis V ι)ᵀ * D) * (V * (Vᵀ * D))) := by
      simp only [Matrix.mul_assoc]
    _ = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D) := by rw [hVVtD, Matrix.mul_one]

/-- Left intertwining of $V_r^{\mathsf{T}} D$ with $L = D^{-1} W$ directly from the symmetric
pencil equation $W V = D V \mathrm{diag}(\lambda)$ when `W.IsHermitian` and `D.PosDef`. -/
theorem transpose_reducedBasis_mul_inv_mul_eq [Fintype r] [DecidableEq n] [DecidableEq r]
    {W D V : Matrix n n ℝ} {lam : n → ℝ} (hW : W.IsHermitian) (hD : D.PosDef)
    (hWV : W * V = D * V * Matrix.diagonal lam) (ι : r ↪ n) :
    (reducedBasis V ι)ᵀ * D * (D⁻¹ * W) = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D) := by
  have hDdet : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have hWsymm : Wᵀ = W := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW
  have hDsymm : Dᵀ = D := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD.isHermitian
  have hVr : W * reducedBasis V ι = D * reducedBasis V ι * reducedEigenDiag lam ι := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℝ ↦ M i (ι j)) hWV
    rw [Matrix.mul_diagonal] at hij
    rw [reducedEigenDiag_def, Matrix.mul_diagonal]
    simpa [reducedBasis_def, Matrix.mul_apply] using hij
  have htr := congrArg Matrix.transpose hVr
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hWsymm, hDsymm,
    reducedEigenDiag_def, Matrix.diagonal_transpose, ← reducedEigenDiag_def] at htr
  calc (reducedBasis V ι)ᵀ * D * (D⁻¹ * W)
    _ = (reducedBasis V ι)ᵀ * (D * D⁻¹) * W := by simp only [Matrix.mul_assoc]
    _ = (reducedBasis V ι)ᵀ * W := by rw [Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one]
    _ = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D) := by
      simpa only [Matrix.mul_assoc] using htr

/-- **Full modal ODE equivalence**: under a $D$-orthonormal eigenbasis `V` diagonalizing
$L = V \mathrm{diag}(\lambda) V^{\mathsf{T}} D$, the change of coordinates $u(s) = V w(s)$ gives
an exact equivalence between $\phi \ddot{u} + \psi \dot{u} = L u$ and the decoupled system
$\phi \ddot{w} + \psi \dot{w} = \mathrm{diag}(\lambda) w$. -/
theorem fullModalCoord_ode_iff [DecidableEq n] {D L V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : Matrix.IsQOrthonormal D V) (hL : L = V * Matrix.diagonal lam * Vᵀ * D)
    (φ ψ t : ℝ) {w w' : ℝ → n → ℝ} {w'' : n → ℝ} :
    (HasDerivAt (fun s ↦ V *ᵥ w s) (V *ᵥ w' t) t ∧
      HasDerivAt (fun s ↦ V *ᵥ w' s) (V *ᵥ w'') t ∧
      φ • (V *ᵥ w'') + ψ • (V *ᵥ w' t) = L *ᵥ (V *ᵥ w t)) ↔
    (HasDerivAt w (w' t) t ∧ HasDerivAt w' w'' t ∧
      φ • w'' + ψ • w' t = Matrix.diagonal lam *ᵥ w t) := by
  have hVtDV : Vᵀ * D * V = 1 := (Matrix.isQOrthonormal_def D V).mp hV
  have hLV : L * V = V * Matrix.diagonal lam := by
    calc L * V
      _ = V * Matrix.diagonal lam * (Vᵀ * D * V) := by rw [hL]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lam := by rw [hVtDV, Matrix.mul_one]
  have hcancel : ∀ x : n → ℝ, (Vᵀ * D) *ᵥ (V *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hVtDV, Matrix.one_mulVec]
  constructor
  · rintro ⟨hu, hu', hode⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hcancel] using hasDerivAt_mulVec (Vᵀ * D) hu
    · simpa only [hcancel] using hasDerivAt_mulVec (Vᵀ * D) hu'
    · apply hV.mulVec_injective
      calc V *ᵥ (φ • w'' + ψ • w' t)
        _ = φ • (V *ᵥ w'') + ψ • (V *ᵥ w' t) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = L *ᵥ (V *ᵥ w t) := hode
        _ = (L * V) *ᵥ w t := Matrix.mulVec_mulVec (w t) L V
        _ = (V * Matrix.diagonal lam) *ᵥ w t := by rw [hLV]
        _ = V *ᵥ (Matrix.diagonal lam *ᵥ w t) := (Matrix.mulVec_mulVec (w t) V _).symm
  · rintro ⟨hw, hw', hode⟩
    refine ⟨hasDerivAt_mulVec V hw, hasDerivAt_mulVec V hw', ?_⟩
    calc φ • (V *ᵥ w'') + ψ • (V *ᵥ w' t)
      _ = V *ᵥ (φ • w'' + ψ • w' t) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = V *ᵥ (Matrix.diagonal lam *ᵥ w t) := by rw [hode]
      _ = (V * Matrix.diagonal lam) *ᵥ w t := Matrix.mulVec_mulVec (w t) V _
      _ = (L * V) *ᵥ w t := by rw [← hLV]
      _ = L *ᵥ (V *ᵥ w t) := (Matrix.mulVec_mulVec (w t) L V).symm

/-- **Exact reduced modal projection**: if $u$ solves $\phi \ddot{u} + \psi \dot{u} = L u$ at `t`
and $(V_r^{\mathsf{T}} D) L = \Lambda_r (V_r^{\mathsf{T}} D)$, then the projected trajectory
$w_r(s) = (V_r^{\mathsf{T}} D) u(s)$ satisfies the exact decoupled reduced ODE
$\phi \ddot{w}_r + \psi \dot{w}_r = \Lambda_r w_r$. -/
theorem reducedModalCoord_ode [Fintype r] [DecidableEq r]
    {D L V : Matrix n n ℝ} {lam : n → ℝ} (ι : r ↪ n)
    {φ ψ t : ℝ} {u u' : ℝ → n → ℝ} {u'' : n → ℝ}
    (hproj : (reducedBasis V ι)ᵀ * D * L = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D))
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u'' t)
    (hode : φ • u'' + ψ • u' t = L *ᵥ u t) :
    let P : Matrix r n ℝ := (reducedBasis V ι)ᵀ * D
    HasDerivAt (fun s ↦ P *ᵥ u s) (P *ᵥ u' t) t ∧
      HasDerivAt (fun s ↦ P *ᵥ u' s) (P *ᵥ u'') t ∧
      φ • (P *ᵥ u'') + ψ • (P *ᵥ u' t) = reducedEigenDiag lam ι *ᵥ (P *ᵥ u t) := by
  dsimp only
  set P : Matrix r n ℝ := (reducedBasis V ι)ᵀ * D
  refine ⟨hasDerivAt_mulVec P hu, hasDerivAt_mulVec P hu', ?_⟩
  calc φ • (P *ᵥ u'') + ψ • (P *ᵥ u' t)
    _ = P *ᵥ (φ • u'' + ψ • u' t) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    _ = P *ᵥ (L *ᵥ u t) := by rw [hode]
    _ = (P * L) *ᵥ u t := Matrix.mulVec_mulVec (u t) P L
    _ = (reducedEigenDiag lam ι * P) *ᵥ u t := by rw [hproj]
    _ = reducedEigenDiag lam ι *ᵥ (P *ᵥ u t) := (Matrix.mulVec_mulVec (u t) _ P).symm

/-- **Exact modal reconstruction**: if $w_r$ solves the reduced ODE
$\phi \ddot{w}_r + \psi \dot{w}_r = \Lambda_r w_r$, then $u(s) = V_r w_r(s)$ solves the full ODE
$\phi \ddot{u} + \psi \dot{u} = L u$ and projects back via $(V_r^{\mathsf{T}} D) u = w_r$. -/
theorem reconstructedModal_ode [Fintype r] [DecidableEq r]
    {D L V : Matrix n n ℝ} {lam : n → ℝ} (ι : r ↪ n)
    {φ ψ t : ℝ} {w w' : ℝ → r → ℝ} {w'' : r → ℝ}
    (hV : Matrix.IsQOrthonormal D (reducedBasis V ι))
    (heig : L * reducedBasis V ι = reducedBasis V ι * reducedEigenDiag lam ι)
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' w'' t)
    (hode : φ • w'' + ψ • w' t = reducedEigenDiag lam ι *ᵥ w t) :
    let Vr : Matrix n r ℝ := reducedBasis V ι
    HasDerivAt (fun s ↦ Vr *ᵥ w s) (Vr *ᵥ w' t) t ∧
      HasDerivAt (fun s ↦ Vr *ᵥ w' s) (Vr *ᵥ w'') t ∧
      φ • (Vr *ᵥ w'') + ψ • (Vr *ᵥ w' t) = L *ᵥ (Vr *ᵥ w t) ∧
      ∀ s, ((Vrᵀ * D) *ᵥ (Vr *ᵥ w s)) = w s := by
  dsimp only
  set Vr : Matrix n r ℝ := reducedBasis V ι
  refine ⟨hasDerivAt_mulVec Vr hw, hasDerivAt_mulVec Vr hw', ?_, fun s ↦ ?_⟩
  · calc φ • (Vr *ᵥ w'') + ψ • (Vr *ᵥ w' t)
      _ = Vr *ᵥ (φ • w'' + ψ • w' t) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = Vr *ᵥ (reducedEigenDiag lam ι *ᵥ w t) := by rw [hode]
      _ = (Vr * reducedEigenDiag lam ι) *ᵥ w t := Matrix.mulVec_mulVec (w t) Vr _
      _ = (L * Vr) *ᵥ w t := by rw [← heig]
      _ = L *ᵥ (Vr *ᵥ w t) := (Matrix.mulVec_mulVec (w t) L Vr).symm
  · rw [Matrix.mulVec_mulVec, (Matrix.isQOrthonormal_def D Vr).mp hV, Matrix.one_mulVec]

/-- Normalized Dirac initial condition transformation under a diagonal weight matrix
$D = \mathrm{diag}(d)$ with $d_i \neq 0$:
$(V_r^{\mathsf{T}} D) (d_i^{-1} e_i) = V_r^{\mathsf{T}} e_i$. -/
theorem reducedModal_dirac_init [DecidableEq n] (V : Matrix n n ℝ) (ι : r ↪ n)
    {d : n → ℝ} {i : n} (hd : d i ≠ 0) :
    ((reducedBasis V ι)ᵀ * Matrix.diagonal d) *ᵥ Pi.single i (d i)⁻¹ =
      (reducedBasis V ι)ᵀ *ᵥ Pi.single i (1 : ℝ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_inv_cancel₀ hd]

/-- Zero initial velocity maps to zero reduced modal velocity. -/
theorem reducedModal_zero_init (D V : Matrix n n ℝ) (ι : r ↪ n) :
    ((reducedBasis V ι)ᵀ * D) *ᵥ (0 : n → ℝ) = 0 :=
  Matrix.mulVec_zero _

end ModalCoordinateReduction

/-! ### 3. First-Order Companion Block Linearization -/

section CompanionLinearization

variable {n r : Type*}

/-- The first-order companion block matrix
$H = \begin{pmatrix} 0 & I \\ \phi^{-1} L & -(\psi / \phi) I \end{pmatrix}$
linearizing $\phi \ddot{u} + \psi \dot{u} = L u$. -/
noncomputable def companionMatrix [DecidableEq n] (φ ψ : ℝ) (L : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 1 (φ⁻¹ • L) (-(ψ / φ) • 1)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.companionMatrix`. -/
theorem companionMatrix_def [DecidableEq n] (φ ψ : ℝ) (L : Matrix n n ℝ) :
    companionMatrix φ ψ L = Matrix.fromBlocks 0 1 (φ⁻¹ • L) (-(ψ / φ) • 1) := by
  rfl

@[simp, grind =]
theorem companionMatrix_one_left [DecidableEq n] (ψ : ℝ) (L : Matrix n n ℝ) :
    companionMatrix 1 ψ L = Matrix.fromBlocks 0 1 L (-ψ • 1) := by
  simp [companionMatrix_def]

/-- Explicit action of `companionMatrix φ ψ L` on a stacked state `Sum.elim u v`. -/
theorem companionMatrix_mulVec_elim [Fintype n] [DecidableEq n] (φ ψ : ℝ) (L : Matrix n n ℝ)
    (u v : n → ℝ) :
    companionMatrix φ ψ L *ᵥ Sum.elim u v =
      Sum.elim v (φ⁻¹ • (L *ᵥ u) - (ψ / φ) • v) := by
  rw [companionMatrix_def, Matrix.fromBlocks_mulVec]
  have hinl : Sum.elim u v ∘ Sum.inl = u := rfl
  have hinr : Sum.elim u v ∘ Sum.inr = v := rfl
  rw [hinl, hinr, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, ← sub_eq_add_neg]

/-- Algebraic equivalence between the first-order companion equation and the second-order system
for `φ ≠ 0`. -/
theorem elim_eq_companionMatrix_mulVec_iff [Fintype n] [DecidableEq n] {φ : ℝ} (hφ : φ ≠ 0)
    (ψ : ℝ) (L : Matrix n n ℝ) (u v u' v' : n → ℝ) :
    Sum.elim u' v' = companionMatrix φ ψ L *ᵥ Sum.elim u v ↔
      u' = v ∧ φ • v' + ψ • v = L *ᵥ u := by
  rw [companionMatrix_mulVec_elim]
  have helim : Sum.elim u' v' = Sum.elim v (φ⁻¹ • (L *ᵥ u) - (ψ / φ) • v) ↔
      u' = v ∧ v' = φ⁻¹ • (L *ᵥ u) - (ψ / φ) • v := by
    constructor
    · intro h
      exact ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [helim]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hv'
    ext i
    have hi := congr_fun hv' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hi]
    field_simp [hφ]
    ring
  · intro hode
    ext i
    have hi := congr_fun hode i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hφ]
    linarith

private lemma hasDerivAt_sum_elim_iff {u v : ℝ → n → ℝ} {u' v' : n → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ Sum.elim (u s) (v s)) (Sum.elim u' v') t ↔
      HasDerivAt u u' t ∧ HasDerivAt v v' t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, hasDerivAt_pi, Sum.forall]
  rfl

/-- **Pointwise derivative companion ODE equivalence**: for `φ ≠ 0` and curves `u, v` with
derivatives `u', v'` at `t`, the stacked trajectory `s ↦ Sum.elim (u s) (v s)` has derivative
`companionMatrix φ ψ L *ᵥ Sum.elim (u t) (v t)` at `t` if and only if `u' = v t` and
`φ • v' + ψ • v t = L *ᵥ u t`. -/
theorem hasDerivAt_companion_of_hasDerivAt_iff [Fintype n] [DecidableEq n] {φ : ℝ} (hφ : φ ≠ 0)
    (ψ : ℝ) (L : Matrix n n ℝ) {u v : ℝ → n → ℝ} {u' v' : n → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Sum.elim (u s) (v s)) (companionMatrix φ ψ L *ᵥ Sum.elim (u t) (v t)) t ↔
      u' = v t ∧ φ • v' + ψ • v t = L *ᵥ u t := by
  have hsum : HasDerivAt (fun s ↦ Sum.elim (u s) (v s)) (Sum.elim u' v') t :=
    hasDerivAt_sum_elim_iff.mpr ⟨hu, hv⟩
  rw [← elim_eq_companionMatrix_mulVec_iff hφ ψ L (u t) (v t) u' v']
  exact ⟨fun h ↦ hsum.unique h, fun h ↦ h ▸ hsum⟩

/-- **First-order companion ODE equivalence**: for `φ ≠ 0`, the stacked trajectory
$p(s) = (u(s), v(s))$ satisfies $\dot{p}(t) = H p(t)$ if and only if $\dot{u}(t) = v(t)$ and
$v$ has a derivative $v'$ at $t$ solving $\phi v' + \psi v(t) = L u(t)$. -/
theorem hasDerivAt_companion_iff [Fintype n] [DecidableEq n] {φ : ℝ} (hφ : φ ≠ 0)
    (ψ : ℝ) (L : Matrix n n ℝ) {u v : ℝ → n → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ Sum.elim (u s) (v s)) (companionMatrix φ ψ L *ᵥ Sum.elim (u t) (v t)) t ↔
      HasDerivAt u (v t) t ∧ ∃ v', HasDerivAt v v' t ∧ φ • v' + ψ • v t = L *ᵥ u t := by
  constructor
  · intro h
    rw [companionMatrix_mulVec_elim, hasDerivAt_sum_elim_iff] at h
    refine ⟨h.1, φ⁻¹ • (L *ᵥ u t) - (ψ / φ) • v t, h.2, ?_⟩
    exact ((hasDerivAt_companion_of_hasDerivAt_iff hφ ψ L h.1 h.2).mp
      (by rw [companionMatrix_mulVec_elim, hasDerivAt_sum_elim_iff]; exact h)).2
  · rintro ⟨hu, v', hv', hode⟩
    exact (hasDerivAt_companion_of_hasDerivAt_iff hφ ψ L hu hv').mpr ⟨rfl, hode⟩

/-- Block-diagonal intertwining of companion matrices: whenever $P L = \Lambda_r P$, the block
projection $\mathrm{diag}(P, P)$ intertwines `companionMatrix φ ψ L` with
`companionMatrix φ ψ Λ_r`. -/
theorem fromBlocks_mul_companionMatrix_eq [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (φ ψ : ℝ) {L : Matrix n n ℝ} {Λr : Matrix r r ℝ} {P : Matrix r n ℝ}
    (hproj : P * L = Λr * P) :
    Matrix.fromBlocks P 0 0 P * companionMatrix φ ψ L =
      companionMatrix φ ψ Λr * Matrix.fromBlocks P 0 0 P := by
  rw [companionMatrix_def, companionMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hproj]

/-- **Exact reduced companion projection**: if $(u, v)$ solves the full companion ODE at `t` and
$(V_r^{\mathsf{T}} D) L = \Lambda_r (V_r^{\mathsf{T}} D)$, then the projected stacked trajectory
$p_r(s) = ((V_r^{\mathsf{T}} D) u(s), (V_r^{\mathsf{T}} D) v(s))$ solves the reduced companion ODE
with matrix `companionMatrix φ ψ (reducedEigenDiag lam ι)`. -/
theorem reducedCompanion_ode [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {D L V : Matrix n n ℝ} {lam : n → ℝ} (ι : r ↪ n)
    {φ ψ t : ℝ} {u v : ℝ → n → ℝ}
    (hproj : (reducedBasis V ι)ᵀ * D * L = reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D))
    (hfull : HasDerivAt (fun s ↦ Sum.elim (u s) (v s))
      (companionMatrix φ ψ L *ᵥ Sum.elim (u t) (v t)) t) :
    let P : Matrix r n ℝ := (reducedBasis V ι)ᵀ * D
    HasDerivAt (fun s ↦ Sum.elim (P *ᵥ u s) (P *ᵥ v s))
      (companionMatrix φ ψ (reducedEigenDiag lam ι) *ᵥ Sum.elim (P *ᵥ u t) (P *ᵥ v t)) t := by
  dsimp only
  set P : Matrix r n ℝ := (reducedBasis V ι)ᵀ * D
  set B : Matrix (r ⊕ r) (n ⊕ n) ℝ := Matrix.fromBlocks P 0 0 P
  have hBmul : ∀ a b : n → ℝ, B *ᵥ Sum.elim a b = Sum.elim (P *ᵥ a) (P *ᵥ b) := fun a b ↦ by
    rw [Matrix.fromBlocks_mulVec]
    have hinl : Sum.elim a b ∘ Sum.inl = a := rfl
    have hinr : Sum.elim a b ∘ Sum.inr = b := rfl
    rw [hinl, hinr, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  have hderiv := hasDerivAt_mulVec B hfull
  have hfun : (fun s ↦ B *ᵥ Sum.elim (u s) (v s)) = fun s ↦ Sum.elim (P *ᵥ u s) (P *ᵥ v s) :=
    funext fun s ↦ hBmul (u s) (v s)
  have hrhs : B *ᵥ (companionMatrix φ ψ L *ᵥ Sum.elim (u t) (v t)) =
      companionMatrix φ ψ (reducedEigenDiag lam ι) *ᵥ Sum.elim (P *ᵥ u t) (P *ᵥ v t) := by
    rw [Matrix.mulVec_mulVec, fromBlocks_mul_companionMatrix_eq φ ψ hproj,
      ← Matrix.mulVec_mulVec, hBmul]
  rwa [hfun, hrhs] at hderiv

end CompanionLinearization

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness on `Fin 2` -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity and sharpness witness**: for the negative-semidefinite graph
Laplacian $W = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ and diagonal SPD weight
$D = \mathrm{diag}(2, 1)$, the operator $L = D^{-1} W$ is nonsymmetric (`Lᵀ ≠ L`), yet possesses
explicit real generalized eigenvalues `0` and `-3/2`, an explicit $D$-orthonormal eigenbasis `V`,
and an exact 1-mode reduced modal projection satisfying the intertwining identity. -/
theorem modalCoordinates_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 0 then (Real.sqrt 3)⁻¹
      else if i = 0 then (Real.sqrt 6)⁻¹ else -2 * (Real.sqrt 6)⁻¹
    let lam : Fin 2 → ℝ := ![0, -(3 / 2 : ℝ)]
    let ι : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    W.IsHermitian ∧ (-W).PosSemidef ∧ D.PosDef ∧
      (D⁻¹ * W)ᵀ ≠ D⁻¹ * W ∧
      Matrix.IsQOrthonormal D V ∧
      W * V = D * V * Matrix.diagonal lam ∧
      (D⁻¹ * W) * V = V * Matrix.diagonal lam ∧
      D⁻¹ * W = V * Matrix.diagonal lam * Vᵀ * D ∧
      Matrix.IsQOrthonormal D (reducedBasis V ι) ∧
      (reducedBasis V ι)ᵀ * D * (D⁻¹ * W) =
        reducedEigenDiag lam ι * ((reducedBasis V ι)ᵀ * D) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (Real.sqrt 3)⁻¹
    else if i = 0 then (Real.sqrt 6)⁻¹ else -2 * (Real.sqrt 6)⁻¹
  let lam : Fin 2 → ℝ := ![0, -(3 / 2 : ℝ)]
  let ι : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hW : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hnegW : (-W).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hW.neg, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_two, W,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, neg_neg]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hDinv : D⁻¹ = Matrix.diagonal ![((2 : ℝ)⁻¹), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  have hnonsym : (D⁻¹ * W)ᵀ ≠ D⁻¹ * W := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [hDinv, W, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hsq3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hsq6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (6 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hV : Matrix.IsQOrthonormal D V := by
    rw [Matrix.isQOrthonormal_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq,
        mul_zero, add_zero, zero_add]
    · linear_combination 3 * hsq3
    · ring
    · ring
    · linear_combination 6 * hsq6
  have hWV : W * V = D * V * Matrix.diagonal lam := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, D, V, lam, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have hfull := dOrthonormal_eigenbasis_of_basic hD hV hWV
  exact ⟨hW, hnegW, hD, hnonsym, hV, hWV, hfull.2.2.2.2.1, hfull.2.2.2.2.2.1,
    isQOrthonormal_reducedBasis hV ι,
    transpose_reducedBasis_mul_inv_mul_eq hW hD hWV ι⟩

end Witnesses

end PaperLib.NumericalAnalysis
