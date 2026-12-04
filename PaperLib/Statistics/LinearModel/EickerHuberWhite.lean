module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Eicker–Huber–White Heteroskedasticity-Robust Covariance, Linear Invariance, Block Decoupling,
and Frisch–Waugh–Lovell Identities

Finite-sample Eicker–Huber–White (HC0) heteroskedasticity-consistent sandwich covariance estimator
for multivariate ordinary least squares on a real design matrix `X : Matrix ι κ ℝ` and response
vector `y : ι → ℝ`, together with full invertible column-reparametrization equivariance,
row-disjoint block decoupling, sub-population restriction, and the two-block Frisch–Waugh–Lovell
(FWL) partial-regression theorem.

All theorems are proved under standard Lean axioms over arbitrary finite observation and predictor
index types `[Fintype ι]` and `[Fintype κ]`.

## Main declarations

- `ProbabilityTheory.ehwMeatMatrix`, `ProbabilityTheory.ehwCovMatrix`, `ProbabilityTheory.ehwVar`,
  `ProbabilityTheory.ehwStdError`: the HC0 meat matrix
  $X^{\mathsf{T}} \mathrm{diag}(\hat{e}_i^2) X$, sandwich covariance
  $(X^{\mathsf{T}} X)^{-1} (X^{\mathsf{T}} \mathrm{diag}(\hat{e}_i^2) X) (X^{\mathsf{T}} X)^{-1}$,
  coordinate variance, and coordinate standard error, with `_def` and `@[simp]` `_apply` APIs.
- `ProbabilityTheory.ehwMeatMatrix_isSymm`, `ProbabilityTheory.ehwMeatMatrix_transpose`,
  `ProbabilityTheory.ehwMeatMatrix_apply_sum`, `ProbabilityTheory.dotProduct_ehwMeatMatrix_mulVec`,
  `ProbabilityTheory.ehwMeatMatrix_posSemidef`, `ProbabilityTheory.ehwCovMatrix_isSymm`,
  `ProbabilityTheory.ehwCovMatrix_transpose`, `ProbabilityTheory.ehwCovMatrix_posSemidef`,
  `ProbabilityTheory.ehwVar_nonneg`, `ProbabilityTheory.ehwStdError_nonneg`,
  `ProbabilityTheory.ehwStdError_sq`: unconditional symmetry, quadratic-form identity, positive
  semidefiniteness, variance nonnegativity, and standard-error square identity.
- `ProbabilityTheory.gramMatrix_mul_right`, `ProbabilityTheory.isUnit_det_gramMatrix_mul_right`,
  `ProbabilityTheory.multipleOlsEstimate_eq_mulVec_mul_right`,
  `ProbabilityTheory.mulVec_multipleOlsEstimate_mul_right`,
  `ProbabilityTheory.multipleOlsResidual_mul_right`, `ProbabilityTheory.ehwMeatMatrix_mul_right`,
  `ProbabilityTheory.ehwCovMatrix_eq_mul_mul_transpose_mul_right`,
  `ProbabilityTheory.multipleOlsEstimate_mul_right_coord_eq`,
  `ProbabilityTheory.ehwVar_mul_right_coord_eq`,
  `ProbabilityTheory.ehwStdError_mul_right_coord_eq`: full invertible column-transformation
  equivariance and coordinatewise invariance when row `j` of `Γ` is `Pi.single j 1`.
- `ProbabilityTheory.gramMatrix_eq_fromBlocks_of_rowDisjoint`,
  `ProbabilityTheory.isUnit_det_gramMatrix_of_rowDisjoint`,
  `ProbabilityTheory.multipleOlsEstimate_inl_of_rowDisjoint`,
  `ProbabilityTheory.multipleOlsEstimate_inr_of_rowDisjoint`,
  `ProbabilityTheory.ehwMeatMatrix_eq_fromBlocks_of_rowDisjoint`,
  `ProbabilityTheory.ehwCovMatrix_eq_fromBlocks_of_rowDisjoint`,
  `ProbabilityTheory.dotProduct_ehwCovMatrix_sumElim_of_rowDisjoint`,
  `ProbabilityTheory.gramMatrix_eq_subtype_of_zero_outside`,
  `ProbabilityTheory.multipleOlsEstimate_eq_subtype_of_zero_outside`,
  `ProbabilityTheory.ehwMeatMatrix_eq_subtype_of_zero_outside`,
  `ProbabilityTheory.ehwCovMatrix_eq_subtype_of_zero_outside`: two-stratum row-disjoint block
  decoupling and sub-population restriction.
- `ProbabilityTheory.fwlResidualize`, `ProbabilityTheory.transpose_mulVec_multipleOlsResidual_inl`,
  `ProbabilityTheory.transpose_mulVec_multipleOlsResidual_inr`,
  `ProbabilityTheory.transpose_mul_fwlResidualize`,
  `ProbabilityTheory.isUnit_det_gramMatrix_inl_of_isUnit_det_gramMatrix`,
  `ProbabilityTheory.isUnit_det_gramMatrix_fwlResidualize`,
  `ProbabilityTheory.gramMatrix_fwlResidualize_mulVec_inr_eq_residual`,
  `ProbabilityTheory.gramMatrix_fwlResidualize_mulVec_inr`,
  `ProbabilityTheory.multipleOlsEstimate_inr_eq_fwlResidualize`,
  `ProbabilityTheory.multipleOlsEstimate_inr_eq_fwlResidualize_residual`,
  `ProbabilityTheory.multipleOlsResidual_eq_fwlResidualize`: two-block Frisch–Waugh–Lovell
  partial-regression normal equations, coefficient equality, and residual equality.
- `ProbabilityTheory.ehw_fin_four_two_equivariance_witness`: concrete heteroskedastic
  `Fin 4 × Fin 2` witness verifying OLS and EHW equivariance under a non-diagonal invertible `Γ`.
-/

public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Eicker–Huber–White Definitions and Basic PSD Properties -/

section EHWDefsAndPSD

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The Eicker–Huber–White (HC0) meat matrix
$\sum_{i \in \iota} \hat{e}_i^2 x_i x_i^{\mathsf{T}} =
  X^{\mathsf{T}} \mathrm{diag}(\hat{e}_i^2) X$. -/
noncomputable def ehwMeatMatrix (X : Matrix ι κ ℝ) (y : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ ∑ i : ι, multipleOlsResidual X y i ^ 2 * X i j * X i k

/-- Matrix-sandwich representation of `ehwMeatMatrix` via `Matrix.diagonal`. -/
lemma ehwMeatMatrix_def [DecidableEq ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ehwMeatMatrix X y =
      Xᵀ * Matrix.diagonal (fun i ↦ multipleOlsResidual X y i ^ 2) * X := by
  ext j k
  change (∑ i : ι, multipleOlsResidual X y i ^ 2 * X i j * X i k) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- Entrywise sum formula for `ehwMeatMatrix`. -/
@[simp, grind =]
lemma ehwMeatMatrix_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j k : κ) :
    ehwMeatMatrix X y j k = ∑ i : ι, multipleOlsResidual X y i ^ 2 * X i j * X i k := by
  rfl

/-- Explicit entrywise sum representation of `ehwMeatMatrix`. -/
theorem ehwMeatMatrix_apply_sum (X : Matrix ι κ ℝ) (y : ι → ℝ) (j k : κ) :
    ehwMeatMatrix X y j k = ∑ i : ι, multipleOlsResidual X y i ^ 2 * X i j * X i k :=
  ehwMeatMatrix_apply X y j k

/-- The Eicker–Huber–White (HC0) heteroskedasticity-consistent sandwich covariance matrix
$(X^{\mathsf{T}} X)^{-1} (X^{\mathsf{T}} \mathrm{diag}(\hat{e}_i^2) X) (X^{\mathsf{T}} X)^{-1}$. -/
noncomputable def ehwCovMatrix (X : Matrix ι κ ℝ) (y : ι → ℝ) : Matrix κ κ ℝ :=
  (gramMatrix X)⁻¹ * ehwMeatMatrix X y * (gramMatrix X)⁻¹

/-- Definition equation for `ehwCovMatrix`. -/
lemma ehwCovMatrix_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ehwCovMatrix X y = (gramMatrix X)⁻¹ * ehwMeatMatrix X y * (gramMatrix X)⁻¹ := by
  rfl

/-- Entrywise evaluation of `ehwCovMatrix`. -/
@[simp, grind =]
lemma ehwCovMatrix_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j k : κ) :
    ehwCovMatrix X y j k = ((gramMatrix X)⁻¹ * ehwMeatMatrix X y * (gramMatrix X)⁻¹) j k := by
  rfl

/-- The Eicker–Huber–White (HC0) variance estimate for coordinate `j`. -/
noncomputable def ehwVar (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) : ℝ :=
  ehwCovMatrix X y j j

/-- Function-level definition equation for `ehwVar`. -/
lemma ehwVar_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ehwVar X y = fun j ↦ ehwCovMatrix X y j j := by
  rfl

/-- Coordinatewise evaluation of `ehwVar`. -/
@[simp, grind =]
lemma ehwVar_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    ehwVar X y j = ehwCovMatrix X y j j := by
  rfl

/-- The Eicker–Huber–White (HC0) standard error for coordinate `j`. -/
noncomputable def ehwStdError (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) : ℝ :=
  Real.sqrt (ehwCovMatrix X y j j)

/-- Function-level definition equation for `ehwStdError`. -/
lemma ehwStdError_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ehwStdError X y = fun j ↦ Real.sqrt (ehwCovMatrix X y j j) := by
  rfl

/-- Coordinatewise evaluation of `ehwStdError`. -/
@[simp, grind =]
lemma ehwStdError_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    ehwStdError X y j = Real.sqrt (ehwCovMatrix X y j j) := by
  rfl

/-- The Eicker–Huber–White meat matrix is unconditionally symmetric. -/
theorem ehwMeatMatrix_isSymm (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwMeatMatrix X y).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, ehwMeatMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Transpose invariance of `ehwMeatMatrix`. -/
@[simp, grind =]
theorem ehwMeatMatrix_transpose (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwMeatMatrix X y)ᵀ = ehwMeatMatrix X y :=
  ehwMeatMatrix_isSymm X y

/-- Quadratic-form identity for the EHW meat matrix:
$v^{\mathsf{T}} M_{\mathrm{EHW}} v = \sum_{i \in \iota} \hat{e}_i^2 (X v)_i^2$. -/
theorem dotProduct_ehwMeatMatrix_mulVec (X : Matrix ι κ ℝ) (y : ι → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (ehwMeatMatrix X y *ᵥ v) = ∑ i : ι, multipleOlsResidual X y i ^ 2 * (X *ᵥ v) i ^ 2 := by
  classical
  rw [ehwMeatMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Eicker–Huber–White meat matrix is unconditionally positive semidefinite. -/
theorem ehwMeatMatrix_posSemidef (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwMeatMatrix X y).PosSemidef := by
  classical
  rw [ehwMeatMatrix_def]
  have hdiag : (Matrix.diagonal (fun i ↦ multipleOlsResidual X y i ^ 2)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sq_nonneg _
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same X

/-- The Eicker–Huber–White sandwich covariance matrix is unconditionally symmetric. -/
theorem ehwCovMatrix_isSymm (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwCovMatrix X y).IsSymm := by
  rw [Matrix.IsSymm, ehwCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, ehwMeatMatrix_transpose, Matrix.mul_assoc]

/-- Transpose invariance of `ehwCovMatrix`. -/
@[simp, grind =]
theorem ehwCovMatrix_transpose (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwCovMatrix X y)ᵀ = ehwCovMatrix X y :=
  ehwCovMatrix_isSymm X y

/-- The Eicker–Huber–White sandwich covariance matrix is unconditionally positive semidefinite. -/
theorem ehwCovMatrix_posSemidef (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (ehwCovMatrix X y).PosSemidef := by
  have hinvT : (gramMatrix X)⁻¹ᵀ = (gramMatrix X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  have h := (ehwMeatMatrix_posSemidef X y).mul_mul_conjTranspose_same (gramMatrix X)⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hinvT, ← ehwCovMatrix_def] at h
  exact h

/-- The Eicker–Huber–White variance estimate is unconditionally nonnegative. -/
theorem ehwVar_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    0 ≤ ehwVar X y j :=
  (ehwCovMatrix_posSemidef X y).diag_nonneg

/-- The Eicker–Huber–White standard error is unconditionally nonnegative. -/
theorem ehwStdError_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    0 ≤ ehwStdError X y j :=
  Real.sqrt_nonneg _

/-- Squaring the Eicker–Huber–White standard error recovers the EHW variance estimate. -/
theorem ehwStdError_sq (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    ehwStdError X y j ^ 2 = ehwVar X y j :=
  Real.sq_sqrt (ehwVar_nonneg X y j)

end EHWDefsAndPSD

/-! ### Invertible Column-Reparametrization Equivariance and Invariance -/

section LinearEquivariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Congruence transformation of the Gram matrix under right multiplication:
`gramMatrix (X₁ * Γ) = Γᵀ * gramMatrix X₁ * Γ`. -/
theorem gramMatrix_mul_right (X₁ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ) :
    gramMatrix (X₁ * Γ) = Γᵀ * gramMatrix X₁ * Γ := by
  simp only [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]

variable [DecidableEq κ]

/-- Right multiplication by an invertible matrix `Γ` preserves invertibility of the Gram
determinant. -/
theorem isUnit_det_gramMatrix_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) :
    IsUnit (gramMatrix (X₁ * Γ)).det := by
  rw [gramMatrix_mul_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact (hΓ.mul hX₁).mul hΓ

private lemma gramMatrix_mul_right_inv {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) :
    (gramMatrix (X₁ * Γ))⁻¹ = Γ⁻¹ * (gramMatrix X₁)⁻¹ * Γᵀ⁻¹ := by
  have hΓT : IsUnit Γᵀ.det := by rwa [Matrix.det_transpose]
  apply Matrix.inv_eq_right_inv
  rw [gramMatrix_mul_right]
  calc
    (Γᵀ * gramMatrix X₁ * Γ) * (Γ⁻¹ * (gramMatrix X₁)⁻¹ * Γᵀ⁻¹)
        = Γᵀ * (gramMatrix X₁ * ((Γ * Γ⁻¹) * (gramMatrix X₁)⁻¹)) * Γᵀ⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Γᵀ * (gramMatrix X₁ * (gramMatrix X₁)⁻¹) * Γᵀ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hΓ, Matrix.one_mul]
    _ = Γᵀ * Γᵀ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hX₁, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hΓT

/-- Full invertible linear-transformation equivariance of multivariate OLS:
`multipleOlsEstimate X₁ y = Γ *ᵥ multipleOlsEstimate (X₁ * Γ) y`. -/
theorem multipleOlsEstimate_eq_mulVec_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    multipleOlsEstimate X₁ y = Γ *ᵥ multipleOlsEstimate (X₁ * Γ) y := by
  have hΓT : IsUnit Γᵀ.det := by rwa [Matrix.det_transpose]
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, gramMatrix_mul_right_inv hΓ hX₁,
    Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc
    (gramMatrix X₁)⁻¹ * X₁ᵀ
        = ((1 : Matrix κ κ ℝ) * (gramMatrix X₁)⁻¹) * ((1 : Matrix κ κ ℝ) * X₁ᵀ) := by
          rw [Matrix.one_mul, Matrix.one_mul]
    _ = ((Γ * Γ⁻¹) * (gramMatrix X₁)⁻¹) * ((Γᵀ⁻¹ * Γᵀ) * X₁ᵀ) := by
          rw [Matrix.mul_nonsing_inv _ hΓ, Matrix.nonsing_inv_mul _ hΓT]
    _ = Γ * (Γ⁻¹ * (gramMatrix X₁)⁻¹ * Γᵀ⁻¹) * (Γᵀ * X₁ᵀ) := by
          simp only [Matrix.mul_assoc]

/-- Invariance of fitted values under invertible column reparametrization. -/
theorem mulVec_multipleOlsEstimate_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    (X₁ * Γ) *ᵥ multipleOlsEstimate (X₁ * Γ) y = X₁ *ᵥ multipleOlsEstimate X₁ y := by
  rw [← Matrix.mulVec_mulVec, ← multipleOlsEstimate_eq_mulVec_mul_right hΓ hX₁ y]

/-- Invariance of OLS residuals under invertible column reparametrization. -/
theorem multipleOlsResidual_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    multipleOlsResidual (X₁ * Γ) y = multipleOlsResidual X₁ y := by
  ext i
  rw [multipleOlsResidual_apply, multipleOlsResidual_apply,
    mulVec_multipleOlsEstimate_mul_right hΓ hX₁ y]

/-- Congruence transformation of the EHW meat matrix under invertible column reparametrization:
`ehwMeatMatrix (X₁ * Γ) y = Γᵀ * ehwMeatMatrix X₁ y * Γ`. -/
theorem ehwMeatMatrix_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    ehwMeatMatrix (X₁ * Γ) y = Γᵀ * ehwMeatMatrix X₁ y * Γ := by
  classical
  rw [ehwMeatMatrix_def, ehwMeatMatrix_def, multipleOlsResidual_mul_right hΓ hX₁ y,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Full equivariance of the EHW sandwich covariance matrix under invertible column
reparametrization: `ehwCovMatrix X₁ y = Γ * ehwCovMatrix (X₁ * Γ) y * Γᵀ`. -/
theorem ehwCovMatrix_eq_mul_mul_transpose_mul_right {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    ehwCovMatrix X₁ y = Γ * ehwCovMatrix (X₁ * Γ) y * Γᵀ := by
  have hΓT : IsUnit Γᵀ.det := by rwa [Matrix.det_transpose]
  rw [ehwCovMatrix_def, ehwCovMatrix_def, gramMatrix_mul_right_inv hΓ hX₁,
    ehwMeatMatrix_mul_right hΓ hX₁ y]
  calc
    (gramMatrix X₁)⁻¹ * ehwMeatMatrix X₁ y * (gramMatrix X₁)⁻¹
        = (1 * (gramMatrix X₁)⁻¹) * (1 * ehwMeatMatrix X₁ y) *
            ((1 * (gramMatrix X₁)⁻¹) * 1) := by simp
    _ = ((Γ * Γ⁻¹) * (gramMatrix X₁)⁻¹) * ((Γᵀ⁻¹ * Γᵀ) * ehwMeatMatrix X₁ y) *
            (((Γ * Γ⁻¹) * (gramMatrix X₁)⁻¹) * (Γᵀ⁻¹ * Γᵀ)) := by
          rw [Matrix.mul_nonsing_inv _ hΓ, Matrix.nonsing_inv_mul _ hΓT]
    _ = Γ * (Γ⁻¹ * (gramMatrix X₁)⁻¹ * Γᵀ⁻¹ * (Γᵀ * ehwMeatMatrix X₁ y * Γ) *
            (Γ⁻¹ * (gramMatrix X₁)⁻¹ * Γᵀ⁻¹)) * Γᵀ := by
          simp only [Matrix.mul_assoc]

/-- Coordinatewise OLS invariance: if row `j` of an invertible reparametrization `Γ` is the `j`-th
standard basis vector `Pi.single j 1`, then the `j`-th OLS coefficient is unchanged. -/
theorem multipleOlsEstimate_mul_right_coord_eq {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) {j : κ}
    (hrow : Γ j = Pi.single j 1) :
    multipleOlsEstimate (X₁ * Γ) y j = multipleOlsEstimate X₁ y j := by
  have h := congrFun (multipleOlsEstimate_eq_mulVec_mul_right hΓ hX₁ y) j
  rw [h]
  simp [Matrix.mulVec, dotProduct, hrow, Pi.single_apply]

/-- Coordinatewise EHW variance invariance when row `j` of `Γ` is `Pi.single j 1`. -/
theorem ehwVar_mul_right_coord_eq {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) {j : κ}
    (hrow : Γ j = Pi.single j 1) :
    ehwVar (X₁ * Γ) y j = ehwVar X₁ y j := by
  have h := congrFun (congrFun (ehwCovMatrix_eq_mul_mul_transpose_mul_right hΓ hX₁ y) j) j
  rw [ehwVar_apply, ehwVar_apply, h, Matrix.mul_apply]
  have hinner : ∀ a : κ, (Γ * ehwCovMatrix (X₁ * Γ) y) j a = ehwCovMatrix (X₁ * Γ) y j a := by
    intro a
    rw [Matrix.mul_apply]
    simp [hrow, Pi.single_apply]
  simp [hinner, hrow, Pi.single_apply]

/-- Coordinatewise EHW standard-error invariance when row `j` of `Γ` is `Pi.single j 1`. -/
theorem ehwStdError_mul_right_coord_eq {X₁ : Matrix ι κ ℝ} {Γ : Matrix κ κ ℝ}
    (hΓ : IsUnit Γ.det) (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) {j : κ}
    (hrow : Γ j = Pi.single j 1) :
    ehwStdError (X₁ * Γ) y j = ehwStdError X₁ y j := by
  rw [ehwStdError_apply, ehwStdError_apply]
  exact congrArg Real.sqrt (ehwVar_mul_right_coord_eq hΓ hX₁ y hrow)

end LinearEquivariance

/-! ### Block-Orthogonal (Two-Stratum) Decoupling and Sub-Population Restriction -/

section BlockDecoupling

variable {ι κ₁ κ₂ : Type*} [Fintype ι]

/-- Two-stratum row-disjoint Gram matrix decoupling: if every row of `X : Matrix ι (κ₁ ⊕ κ₂) ℝ`
vanishes on either the left or the right block, then `gramMatrix X` is block-diagonal. -/
theorem gramMatrix_eq_fromBlocks_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0)) :
    gramMatrix X =
      Matrix.fromBlocks
        (gramMatrix (X.submatrix id Sum.inl)) 0
        0 (gramMatrix (X.submatrix id Sum.inr)) := by
  ext j k
  cases j with
  | inl j₁ =>
    cases k with
    | inl k₁ => simp [gramMatrix_apply]
    | inr k₂ =>
      simp only [gramMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · simp [h₁ j₁]
      · simp [h₂ k₂]
  | inr j₂ =>
    cases k with
    | inl k₁ =>
      simp only [gramMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · simp [h₁ k₁]
      · simp [h₂ j₂]
    | inr k₂ => simp [gramMatrix_apply]

variable [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- Invertibility of a two-stratum row-disjoint Gram matrix from invertibility of both blocks. -/
theorem isUnit_det_gramMatrix_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det) :
    IsUnit (gramMatrix X).det := by
  rw [gramMatrix_eq_fromBlocks_of_rowDisjoint hdisj, Matrix.det_fromBlocks_zero₂₁]
  exact hX₁.mul hX₂

private lemma inv_gramMatrix_eq_fromBlocks_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det) :
    (gramMatrix X)⁻¹ =
      Matrix.fromBlocks
        (gramMatrix (X.submatrix id Sum.inl))⁻¹ 0
        0 (gramMatrix (X.submatrix id Sum.inr))⁻¹ := by
  rw [gramMatrix_eq_fromBlocks_of_rowDisjoint hdisj]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ hX₁, Matrix.mul_nonsing_inv _ hX₂, Matrix.fromBlocks_one]

/-- Left-block OLS decoupling for row-disjoint two-stratum designs. -/
theorem multipleOlsEstimate_inl_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det)
    (y : ι → ℝ) (k₁ : κ₁) :
    multipleOlsEstimate X y (Sum.inl k₁) =
      multipleOlsEstimate (X.submatrix id Sum.inl) y k₁ := by
  rw [multipleOlsEstimate_apply, multipleOlsEstimate_apply,
    inv_gramMatrix_eq_fromBlocks_of_rowDisjoint hdisj hX₁ hX₂]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Right-block OLS decoupling for row-disjoint two-stratum designs. -/
theorem multipleOlsEstimate_inr_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det)
    (y : ι → ℝ) (k₂ : κ₂) :
    multipleOlsEstimate X y (Sum.inr k₂) =
      multipleOlsEstimate (X.submatrix id Sum.inr) y k₂ := by
  rw [multipleOlsEstimate_apply, multipleOlsEstimate_apply,
    inv_gramMatrix_eq_fromBlocks_of_rowDisjoint hdisj hX₁ hX₂]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Two-stratum row-disjoint EHW meat matrix decoupling. -/
theorem ehwMeatMatrix_eq_fromBlocks_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det)
    (y : ι → ℝ) :
    ehwMeatMatrix X y =
      Matrix.fromBlocks
        (ehwMeatMatrix (X.submatrix id Sum.inl) y) 0
        0 (ehwMeatMatrix (X.submatrix id Sum.inr) y) := by
  have hfit : ∀ i : ι,
      (X *ᵥ multipleOlsEstimate X y) i =
        ((X.submatrix id Sum.inl) *ᵥ multipleOlsEstimate (X.submatrix id Sum.inl) y) i +
          ((X.submatrix id Sum.inr) *ᵥ multipleOlsEstimate (X.submatrix id Sum.inr) y) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.submatrix_apply, id_eq,
      multipleOlsEstimate_inl_of_rowDisjoint hdisj hX₁ hX₂ y,
      multipleOlsEstimate_inr_of_rowDisjoint hdisj hX₁ hX₂ y]
  ext j k
  cases j with
  | inl j₁ =>
    cases k with
    | inl k₁ =>
      simp only [ehwMeatMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, id_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · simp [h₁ j₁]
      · have hfit₂ :
            ((X.submatrix id Sum.inr) *ᵥ multipleOlsEstimate (X.submatrix id Sum.inr) y) i = 0 := by
          simp [Matrix.mulVec, dotProduct, h₂]
        have hr : multipleOlsResidual X y i =
            multipleOlsResidual (X.submatrix id Sum.inl) y i := by
          rw [multipleOlsResidual_apply, multipleOlsResidual_apply, hfit i, hfit₂, add_zero]
        rw [hr]
    | inr k₂ =>
      simp only [ehwMeatMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · simp [h₁ j₁]
      · simp [h₂ k₂]
  | inr j₂ =>
    cases k with
    | inl k₁ =>
      simp only [ehwMeatMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · simp [h₁ k₁]
      · simp [h₂ j₂]
    | inr k₂ =>
      simp only [ehwMeatMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, id_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hdisj i with h₁ | h₂
      · have hfit₁ :
            ((X.submatrix id Sum.inl) *ᵥ multipleOlsEstimate (X.submatrix id Sum.inl) y) i = 0 := by
          simp [Matrix.mulVec, dotProduct, h₁]
        have hr : multipleOlsResidual X y i =
            multipleOlsResidual (X.submatrix id Sum.inr) y i := by
          rw [multipleOlsResidual_apply, multipleOlsResidual_apply, hfit i, hfit₁, zero_add]
        rw [hr]
      · simp [h₂ j₂]

/-- Two-stratum row-disjoint EHW sandwich covariance decoupling. -/
theorem ehwCovMatrix_eq_fromBlocks_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det)
    (y : ι → ℝ) :
    ehwCovMatrix X y =
      Matrix.fromBlocks
        (ehwCovMatrix (X.submatrix id Sum.inl) y) 0
        0 (ehwCovMatrix (X.submatrix id Sum.inr) y) := by
  rw [ehwCovMatrix_def, inv_gramMatrix_eq_fromBlocks_of_rowDisjoint hdisj hX₁ hX₂,
    ehwMeatMatrix_eq_fromBlocks_of_rowDisjoint hdisj hX₁ hX₂ y,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [← ehwCovMatrix_def]

/-- Additive EHW variance decomposition for a linear combination `Sum.elim c₁ c₂` of coefficients
across two row-disjoint strata. -/
theorem dotProduct_ehwCovMatrix_sumElim_of_rowDisjoint {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hdisj : ∀ i : ι, (∀ k₁ : κ₁, X i (Sum.inl k₁) = 0) ∨ (∀ k₂ : κ₂, X i (Sum.inr k₂) = 0))
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂ : IsUnit (gramMatrix (X.submatrix id Sum.inr)).det)
    (y : ι → ℝ) (c₁ : κ₁ → ℝ) (c₂ : κ₂ → ℝ) :
    Sum.elim c₁ c₂ ⬝ᵥ (ehwCovMatrix X y *ᵥ Sum.elim c₁ c₂) =
      c₁ ⬝ᵥ (ehwCovMatrix (X.submatrix id Sum.inl) y *ᵥ c₁) +
        c₂ ⬝ᵥ (ehwCovMatrix (X.submatrix id Sum.inr) y *ᵥ c₂) := by
  rw [ehwCovMatrix_eq_fromBlocks_of_rowDisjoint hdisj hX₁ hX₂ y]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

end BlockDecoupling

section SubpopulationRestriction

variable {ι κ : Type*} [Fintype ι]

private lemma sum_eq_sum_subtype_of_zero_outside {P : ι → Prop} [DecidablePred P]
    {f : ι → ℝ} (hf : ∀ i : ι, ¬ P i → f i = 0) :
    (∑ i : ι, f i) = ∑ i : {i // P i}, f i.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  have hzero : (∑ i : {i // ¬ P i}, f i.1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hf i.1 i.2
  rw [hzero, add_zero]

/-- Sub-population restriction of the Gram matrix when all rows outside `P` vanish. -/
theorem gramMatrix_eq_subtype_of_zero_outside {P : ι → Prop} [DecidablePred P]
    {X : Matrix ι κ ℝ} (hzero : ∀ i : ι, ¬ P i → ∀ k : κ, X i k = 0) :
    gramMatrix X = gramMatrix (X.submatrix (Subtype.val : {i // P i} → ι) id) := by
  ext j k
  rw [gramMatrix_apply, gramMatrix_apply]
  exact sum_eq_sum_subtype_of_zero_outside fun i hi ↦ by simp [hzero i hi j]

variable [Fintype κ] [DecidableEq κ]

/-- Sub-population restriction of `multipleOlsEstimate` when all rows outside `P` vanish. -/
theorem multipleOlsEstimate_eq_subtype_of_zero_outside {P : ι → Prop} [DecidablePred P]
    {X : Matrix ι κ ℝ} (hzero : ∀ i : ι, ¬ P i → ∀ k : κ, X i k = 0) (y : ι → ℝ) :
    multipleOlsEstimate X y =
      multipleOlsEstimate (X.submatrix (Subtype.val : {i // P i} → ι) id) (fun i ↦ y i.1) := by
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def,
    gramMatrix_eq_subtype_of_zero_outside hzero]
  congr 1
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact sum_eq_sum_subtype_of_zero_outside fun i hi ↦ by simp [hzero i hi k]

/-- Sub-population restriction of `ehwMeatMatrix` when all rows outside `P` vanish. -/
theorem ehwMeatMatrix_eq_subtype_of_zero_outside {P : ι → Prop} [DecidablePred P]
    {X : Matrix ι κ ℝ} (hzero : ∀ i : ι, ¬ P i → ∀ k : κ, X i k = 0) (y : ι → ℝ) :
    ehwMeatMatrix X y =
      ehwMeatMatrix (X.submatrix (Subtype.val : {i // P i} → ι) id) (fun i ↦ y i.1) := by
  have hres : ∀ i : {i // P i},
      multipleOlsResidual X y i.1 =
        multipleOlsResidual (X.submatrix (Subtype.val : {i // P i} → ι) id) (fun i ↦ y i.1) i := by
    intro i
    rw [multipleOlsResidual_apply, multipleOlsResidual_apply,
      multipleOlsEstimate_eq_subtype_of_zero_outside hzero y]
    rfl
  ext j k
  rw [ehwMeatMatrix_apply, ehwMeatMatrix_apply]
  rw [sum_eq_sum_subtype_of_zero_outside (P := P) fun i hi ↦ by simp [hzero i hi j]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hres i, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq]

/-- Sub-population restriction of `ehwCovMatrix` when all rows outside `P` vanish. -/
theorem ehwCovMatrix_eq_subtype_of_zero_outside {P : ι → Prop} [DecidablePred P]
    {X : Matrix ι κ ℝ} (hzero : ∀ i : ι, ¬ P i → ∀ k : κ, X i k = 0) (y : ι → ℝ) :
    ehwCovMatrix X y =
      ehwCovMatrix (X.submatrix (Subtype.val : {i // P i} → ι) id) (fun i ↦ y i.1) := by
  rw [ehwCovMatrix_def, ehwCovMatrix_def, gramMatrix_eq_subtype_of_zero_outside hzero,
    ehwMeatMatrix_eq_subtype_of_zero_outside hzero y]

end SubpopulationRestriction

/-! ### Two-Block Frisch–Waugh–Lovell (FWL) Partial-Regression Identities -/

section FrischWaughLovell

variable {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [DecidableEq κ₁]

/-- Residualization of a predictor block `X₂` against `X₁`:
$X_{2,\perp} = X_2 - X_1 (X_1^{\mathsf{T}} X_1)^{-1} X_1^{\mathsf{T}} X_2$. -/
noncomputable def fwlResidualize (X₁ : Matrix ι κ₁ ℝ) (X₂ : Matrix ι κ₂ ℝ) : Matrix ι κ₂ ℝ :=
  X₂ - X₁ * ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂))

/-- Definition equation for `fwlResidualize`. -/
lemma fwlResidualize_def (X₁ : Matrix ι κ₁ ℝ) (X₂ : Matrix ι κ₂ ℝ) :
    fwlResidualize X₁ X₂ = X₂ - X₁ * ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂)) := by
  rfl

/-- Entrywise evaluation of `fwlResidualize`. -/
@[simp, grind =]
lemma fwlResidualize_apply (X₁ : Matrix ι κ₁ ℝ) (X₂ : Matrix ι κ₂ ℝ) (i : ι) (k₂ : κ₂) :
    fwlResidualize X₁ X₂ i k₂ = (X₂ - X₁ * ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂))) i k₂ := by
  rfl

/-- Orthogonality of the FWL-residualized block `fwlResidualize X₁ X₂` to `X₁`:
`X₁ᵀ * fwlResidualize X₁ X₂ = 0`. -/
theorem transpose_mul_fwlResidualize {X₁ : Matrix ι κ₁ ℝ} (hX₁ : IsUnit (gramMatrix X₁).det)
    (X₂ : Matrix ι κ₂ ℝ) :
    X₁ᵀ * fwlResidualize X₁ X₂ = 0 := by
  rw [fwlResidualize_def, Matrix.mul_sub, ← Matrix.mul_assoc X₁ᵀ X₁, ← gramMatrix_def,
    ← Matrix.mul_assoc (gramMatrix X₁) (gramMatrix X₁)⁻¹, Matrix.mul_nonsing_inv _ hX₁,
    Matrix.one_mul, sub_self]

variable [Fintype κ₂] [DecidableEq κ₂]

/-- Left-block split normal equation: `X₁ᵀ *ᵥ multipleOlsResidual X y = 0`. -/
theorem transpose_mulVec_multipleOlsResidual_inl {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    (X.submatrix id Sum.inl)ᵀ *ᵥ multipleOlsResidual X y = 0 := by
  have h := transpose_mulVec_multipleOlsResidual hX y
  ext k₁
  exact congrFun h (Sum.inl k₁)

/-- Right-block split normal equation: `X₂ᵀ *ᵥ multipleOlsResidual X y = 0`. -/
theorem transpose_mulVec_multipleOlsResidual_inr {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    (X.submatrix id Sum.inr)ᵀ *ᵥ multipleOlsResidual X y = 0 := by
  have h := transpose_mulVec_multipleOlsResidual hX y
  ext k₂
  exact congrFun h (Sum.inr k₂)

/-- Full column rank of a two-block design `X` implies full column rank of its left block `X₁`. -/
theorem isUnit_det_gramMatrix_inl_of_isUnit_det_gramMatrix {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    IsUnit (gramMatrix (X.submatrix id Sum.inl)).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro u v huv
  have hsum : X *ᵥ Sum.elim u 0 = X *ᵥ Sum.elim v 0 := by
    ext i
    have hi := congrFun huv i
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
  have heq := hX hsum
  ext k₁
  exact congrFun heq (Sum.inl k₁)

/-- Full column rank of a two-block design `X` implies full column rank of the FWL-residualized
right block `fwlResidualize X₁ X₂`. -/
theorem isUnit_det_gramMatrix_fwlResidualize {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    IsUnit (gramMatrix
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))).det := by
  set X₁ : Matrix ι κ₁ ℝ := X.submatrix id Sum.inl
  set X₂ : Matrix ι κ₂ ℝ := X.submatrix id Sum.inr
  set P₁₂ : Matrix κ₁ κ₂ ℝ := (gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂)
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro u v huv
  have hsum : X *ᵥ Sum.elim (-(P₁₂ *ᵥ u)) u = X *ᵥ Sum.elim (-(P₁₂ *ᵥ v)) v := by
    ext i
    have hi := congrFun huv i
    change ((X₂ - X₁ * P₁₂) *ᵥ u) i = ((X₂ - X₁ * P₁₂) *ᵥ v) i at hi
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply,
      ← Matrix.mulVec_mulVec u X₁ P₁₂, ← Matrix.mulVec_mulVec v X₁ P₁₂] at hi
    have h₁ : ∀ w : κ₂ → ℝ,
        (X *ᵥ Sum.elim (-(P₁₂ *ᵥ w)) w) i = (X₂ *ᵥ w) i - (X₁ *ᵥ (P₁₂ *ᵥ w)) i := by
      intro w
      simp only [X₁, X₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Matrix.submatrix_apply, id_eq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [h₁ u, h₁ v]
    exact hi
  have heq := hX hsum
  ext k₂
  exact congrFun heq (Sum.inr k₂)

private lemma multipleOlsResidual_eq_sub_fwlResidualize {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det) (y : ι → ℝ) :
    multipleOlsResidual X y =
      multipleOlsResidual (X.submatrix id Sum.inl) y -
        fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr) *ᵥ
          (fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)) := by
  let X₁ : Matrix ι κ₁ ℝ := X.submatrix id Sum.inl
  let X₂ : Matrix ι κ₂ ℝ := X.submatrix id Sum.inr
  let β₁ : κ₁ → ℝ := fun k₁ ↦ multipleOlsEstimate X y (Sum.inl k₁)
  let β₂ : κ₂ → ℝ := fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)
  have hfit : X *ᵥ multipleOlsEstimate X y = X₁ *ᵥ β₁ + X₂ *ᵥ β₂ := by
    ext i
    simp [X₁, X₂, β₁, β₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hr : multipleOlsResidual X y = y - X₁ *ᵥ β₁ - X₂ *ᵥ β₂ := by
    ext i
    rw [multipleOlsResidual_apply, hfit, Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
    ring
  have hnorm₁ : gramMatrix X₁ *ᵥ β₁ = X₁ᵀ *ᵥ y - (X₁ᵀ * X₂) *ᵥ β₂ := by
    have h0 := transpose_mulVec_multipleOlsResidual_inl hX y
    change X₁ᵀ *ᵥ multipleOlsResidual X y = 0 at h0
    rw [hr, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← gramMatrix_def] at h0
    ext k₁
    have hk := congrFun h0 k₁
    simp only [Pi.sub_apply, Pi.zero_apply] at hk ⊢
    linarith
  have hβ₁ : β₁ = multipleOlsEstimate X₁ y - ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂)) *ᵥ β₂ := by
    have hmul := congrArg ((gramMatrix X₁)⁻¹ *ᵥ ·) hnorm₁
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX₁, Matrix.one_mulVec,
      Matrix.mulVec_sub, ← multipleOlsEstimate_def, Matrix.mulVec_mulVec] at hmul
    exact hmul
  rw [hr, hβ₁]
  change y - X₁ *ᵥ (multipleOlsEstimate X₁ y - ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂)) *ᵥ β₂) -
      X₂ *ᵥ β₂ =
    multipleOlsResidual X₁ y - fwlResidualize X₁ X₂ *ᵥ β₂
  rw [fwlResidualize_def]
  ext i
  simp only [multipleOlsResidual_apply, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec, Pi.sub_apply]
  ring

/-- Frisch–Waugh–Lovell normal equation with residualized response `multipleOlsResidual X₁ y`:
`gramMatrix X₂_perp *ᵥ β₂ = X₂_perpᵀ *ᵥ multipleOlsResidual X₁ y`. -/
theorem gramMatrix_fwlResidualize_mulVec_inr_eq_residual {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det) (y : ι → ℝ) :
    gramMatrix (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr)) *ᵥ
        (fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)) =
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))ᵀ *ᵥ
        multipleOlsResidual (X.submatrix id Sum.inl) y := by
  let X₁ : Matrix ι κ₁ ℝ := X.submatrix id Sum.inl
  let X₂ : Matrix ι κ₂ ℝ := X.submatrix id Sum.inr
  let X₂p : Matrix ι κ₂ ℝ := fwlResidualize X₁ X₂
  have horth : X₂pᵀ *ᵥ multipleOlsResidual X y = 0 := by
    rw [show X₂p = X₂ - X₁ * ((gramMatrix X₁)⁻¹ * (X₁ᵀ * X₂)) from rfl, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      transpose_mulVec_multipleOlsResidual_inl hX y,
      transpose_mulVec_multipleOlsResidual_inr hX y, Matrix.mulVec_zero, sub_self]
  rw [multipleOlsResidual_eq_sub_fwlResidualize hX hX₁ y, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← gramMatrix_def] at horth
  exact (sub_eq_zero.mp horth).symm

/-- Frisch–Waugh–Lovell normal equation with the raw response `y`:
`gramMatrix X₂_perp *ᵥ β₂ = X₂_perpᵀ *ᵥ y`. -/
theorem gramMatrix_fwlResidualize_mulVec_inr {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det) (y : ι → ℝ) :
    gramMatrix (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr)) *ᵥ
        (fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)) =
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))ᵀ *ᵥ y := by
  let X₁ : Matrix ι κ₁ ℝ := X.submatrix id Sum.inl
  let X₂ : Matrix ι κ₂ ℝ := X.submatrix id Sum.inr
  let X₂p : Matrix ι κ₂ ℝ := fwlResidualize X₁ X₂
  rw [gramMatrix_fwlResidualize_mulVec_inr_eq_residual hX hX₁ y]
  have hres : multipleOlsResidual X₁ y = y - X₁ *ᵥ multipleOlsEstimate X₁ y := rfl
  have hX₂pX₁ : X₂pᵀ * X₁ = 0 := by
    calc
      X₂pᵀ * X₁ = (X₁ᵀ * X₂p)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [transpose_mul_fwlResidualize hX₁ X₂, Matrix.transpose_zero]
  change X₂pᵀ *ᵥ multipleOlsResidual X₁ y = X₂pᵀ *ᵥ y
  rw [hres, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hX₂pX₁, Matrix.zero_mulVec, sub_zero]

/-- Frisch–Waugh–Lovell coefficient theorem (raw response): the right-block OLS coefficients
coincide with regressing `y` on `fwlResidualize X₁ X₂`. -/
theorem multipleOlsEstimate_inr_eq_fwlResidualize {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂p : IsUnit (gramMatrix
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))).det)
    (y : ι → ℝ) :
    (fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)) =
      multipleOlsEstimate
        (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr)) y := by
  rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX₂p, isMinOn_olsObjective_iff_normalEq]
  exact gramMatrix_fwlResidualize_mulVec_inr hX hX₁ y

/-- Frisch–Waugh–Lovell coefficient theorem (residualized response): the right-block OLS
coefficients coincide with regressing `multipleOlsResidual X₁ y` on `fwlResidualize X₁ X₂`. -/
theorem multipleOlsEstimate_inr_eq_fwlResidualize_residual {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂p : IsUnit (gramMatrix
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))).det)
    (y : ι → ℝ) :
    (fun k₂ ↦ multipleOlsEstimate X y (Sum.inr k₂)) =
      multipleOlsEstimate
        (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))
        (multipleOlsResidual (X.submatrix id Sum.inl) y) := by
  rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX₂p, isMinOn_olsObjective_iff_normalEq]
  exact gramMatrix_fwlResidualize_mulVec_inr_eq_residual hX hX₁ y

/-- Frisch–Waugh–Lovell residual theorem: the full regression residuals equal the residuals from
regressing `multipleOlsResidual X₁ y` on `fwlResidualize X₁ X₂`. -/
theorem multipleOlsResidual_eq_fwlResidualize {X : Matrix ι (κ₁ ⊕ κ₂) ℝ}
    (hX : IsUnit (gramMatrix X).det)
    (hX₁ : IsUnit (gramMatrix (X.submatrix id Sum.inl)).det)
    (hX₂p : IsUnit (gramMatrix
      (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))).det)
    (y : ι → ℝ) :
    multipleOlsResidual X y =
      multipleOlsResidual
        (fwlResidualize (X.submatrix id Sum.inl) (X.submatrix id Sum.inr))
        (multipleOlsResidual (X.submatrix id Sum.inl) y) := by
  rw [multipleOlsResidual_eq_sub_fwlResidualize hX hX₁ y,
    multipleOlsEstimate_inr_eq_fwlResidualize_residual hX hX₁ hX₂p y]
  rfl

end FrischWaughLovell

/-! ### Concrete Non-Vacuity Witness on `Fin 4 × Fin 2` -/

section EHWWitness

/-- Concrete heteroskedastic `Fin 4 × Fin 2` witness with non-diagonal invertible transformation
`Γ = !![1, 0; 1, 2]`: verifies explicit OLS estimate `![5/2, 3/2]`, nonzero residuals
`![-1, 1, -2, 2]`, heteroskedastic EHW covariance `!![5/8, 3/8; 3/8, 5/8]`, full equivariance
under `X₁ * Γ`, and invariance of the first coordinate. -/
theorem ehw_fin_four_two_equivariance_witness :
    let X₁ : Matrix (Fin 4) (Fin 2) ℝ := designMatrixTwo ![1, 1, 1, 1] ![-1, -1, 1, 1]
    let y : Fin 4 → ℝ := ![0, 2, 2, 6]
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 2]
    IsUnit (gramMatrix X₁).det ∧
      IsUnit Γ.det ∧
      multipleOlsEstimate X₁ y = ![5 / 2, 3 / 2] ∧
      multipleOlsResidual X₁ y = ![-1, 1, -2, 2] ∧
      ehwCovMatrix X₁ y = !![5 / 8, 3 / 8; 3 / 8, 5 / 8] ∧
      multipleOlsEstimate X₁ y = Γ *ᵥ multipleOlsEstimate (X₁ * Γ) y ∧
      multipleOlsResidual (X₁ * Γ) y = multipleOlsResidual X₁ y ∧
      ehwCovMatrix X₁ y = Γ * ehwCovMatrix (X₁ * Γ) y * Γᵀ ∧
      multipleOlsEstimate (X₁ * Γ) y 0 = multipleOlsEstimate X₁ y 0 ∧
      ehwVar (X₁ * Γ) y 0 = ehwVar X₁ y 0 := by
  intro X₁ y Γ
  have hG : gramMatrix X₁ = !![4, 0; 0, 4] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [X₁, gramMatrix_apply, Fin.sum_univ_four] <;> norm_num
  have hX₁ : IsUnit (gramMatrix X₁).det := by
    rw [hG, Matrix.det_fin_two, isUnit_iff_ne_zero]
    norm_num
  have hΓ : IsUnit Γ.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    norm_num [Γ]
  have hGinv : (gramMatrix X₁)⁻¹ = !![1 / 4, 0; 0, 1 / 4] := by
    apply Matrix.inv_eq_right_inv
    rw [hG]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hest : multipleOlsEstimate X₁ y = ![5 / 2, 3 / 2] := by
    ext j
    rw [multipleOlsEstimate_apply, hGinv]
    fin_cases j <;>
      simp [X₁, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] <;> norm_num
  have hres : multipleOlsResidual X₁ y = ![-1, 1, -2, 2] := by
    ext i
    rw [multipleOlsResidual_apply, hest]
    fin_cases i <;> simp [X₁, y, designMatrixTwo_mulVec] <;> norm_num
  have hmeat : ehwMeatMatrix X₁ y = !![10, 6; 6, 10] := by
    ext j k
    rw [ehwMeatMatrix_apply, hres]
    fin_cases j <;> fin_cases k <;> simp [X₁, Fin.sum_univ_four] <;> norm_num
  have hcov : ehwCovMatrix X₁ y = !![5 / 8, 3 / 8; 3 / 8, 5 / 8] := by
    ext j k
    rw [ehwCovMatrix_apply, hGinv, hmeat]
    fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hrow0 : Γ 0 = Pi.single 0 1 := by
    ext k
    fin_cases k <;> simp [Γ]
  exact ⟨hX₁, hΓ, hest, hres, hcov,
    multipleOlsEstimate_eq_mulVec_mul_right hΓ hX₁ y,
    multipleOlsResidual_mul_right hΓ hX₁ y,
    ehwCovMatrix_eq_mul_mul_transpose_mul_right hΓ hX₁ y,
    multipleOlsEstimate_mul_right_coord_eq hΓ hX₁ y hrow0,
    ehwVar_mul_right_coord_eq hΓ hX₁ y hrow0⟩

end EHWWitness

end ProbabilityTheory
