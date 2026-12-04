module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Pushforward and Conditioning of Multivariate Gaussian Distributions

This module develops the affine pushforward law for multivariate Gaussian measures on
`EuclideanSpace ℝ ι` together with the finite-dimensional Gaussian conditional mean and
conditional covariance (Schur complement) operators.

## Main declarations

* `ProbabilityTheory.map_affine_multivariateGaussian`,
  `ProbabilityTheory.map_affine_toEuclideanLin_multivariateGaussian`,
  `ProbabilityTheory.map_affine_toEuclideanCLM_multivariateGaussian`,
  `ProbabilityTheory.map_linear_multivariateGaussian`: affine and linear pushforward laws for
  `ProbabilityTheory.multivariateGaussian`.
* `ProbabilityTheory.gaussianCondMean`, `ProbabilityTheory.gaussianCondCov`: conditional mean
  `μ₁ + S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (y₂ - μ₂))` and conditional covariance `S₁₁ - S₁₂ * S₂₂⁻¹ * S₁₂ᵀ`,
  together with `_def` and `@[simp]` `_apply` lemmas, centered/zero-cross simplifications, and
  symmetry.
* `ProbabilityTheory.posSemidef_gaussianCondCov`,
  `ProbabilityTheory.posSemidef_fromBlocks_iff_posSemidef_gaussianCondCov`: positive
  semidefiniteness of the conditional covariance matrix when the joint block covariance matrix is
  positive semidefinite and `S₂₂` is positive definite.
* `ProbabilityTheory.gaussianCondMean_linear_constraint`,
  `ProbabilityTheory.gaussianCondCov_linear_constraint`,
  `ProbabilityTheory.mul_gaussianCondCov_eq_zero`,
  `ProbabilityTheory.gaussianCondCov_mul_transpose_eq_zero`: exact linear constraint satisfaction
  `A *ᵥ μ_{1|2}(0) = y_target` and vanishing residual covariance `A * S_{1|2} = 0` and
  `S_{1|2} * Aᵀ = 0` under linear observations `S₁₂ = S₁₁ * Aᵀ`, `S₂₂ = A * S₁₁ * Aᵀ`.
* `ProbabilityTheory.gaussianCondMean_smul`, `ProbabilityTheory.gaussianCondCov_smul`: scale
  invariance of the conditional mean and linear homogeneity of the conditional covariance under
  nonzero scalar multiplication `c ≠ 0`.
* `ProbabilityTheory.map_condResidual_multivariateGaussian`: affine pushforward of a partitioned
  joint Gaussian distribution on `EuclideanSpace ℝ (ι₁ ⊕ ι₂)` to the conditional Gaussian law
  with mean `gaussianCondMean` and covariance `gaussianCondCov`.
* `ProbabilityTheory.gaussianCond_fin_two_witness`,
  `ProbabilityTheory.gaussianCondCov_not_posSemidef_witness`: explicit positive non-vacuity and
  negative sharpness witnesses on `Fin 1` and `Fin 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Affine Pushforward of Multivariate Gaussian Measures -/

section AffinePushforward

private lemma toEuclideanLin_eq_equiv_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (A : Matrix ι₂ ι₁ ℝ) (x : EuclideanSpace ℝ ι₁) :
    A.toEuclideanLin x =
      (EuclideanSpace.equiv ι₂ ℝ).symm (A *ᵥ (EuclideanSpace.equiv ι₁ ℝ x)) :=
  rfl

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Pushforward of a multivariate Gaussian measure `multivariateGaussian μ S` on
`EuclideanSpace ℝ ι₁` along an affine map `x ↦ b + A x` (expressed via `EuclideanSpace.equiv` and
matrix-vector multiplication `Matrix.mulVec`). -/
theorem map_affine_multivariateGaussian
    (μ : EuclideanSpace ℝ ι₁) {S : Matrix ι₁ ι₁ ℝ} (hS : S.PosSemidef)
    (A : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ι₂) :
    (multivariateGaussian μ S).map
        (fun x ↦ b + (EuclideanSpace.equiv ι₂ ℝ).symm
          (A *ᵥ (EuclideanSpace.equiv ι₁ ℝ x))) =
      multivariateGaussian
        (b + (EuclideanSpace.equiv ι₂ ℝ).symm
          (A *ᵥ (EuclideanSpace.equiv ι₁ ℝ μ)))
        (A * S * Aᵀ) := by
  have hfun :
      (fun x : EuclideanSpace ℝ ι₁ ↦
        b + (EuclideanSpace.equiv ι₂ ℝ).symm (A *ᵥ (EuclideanSpace.equiv ι₁ ℝ x))) =
      fun x ↦ A.toEuclideanLin x + b := by
    funext x
    rw [← toEuclideanLin_eq_equiv_mulVec, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hS A b,
    ← toEuclideanLin_eq_equiv_mulVec, add_comm]

/-- Pushforward of `multivariateGaussian μ S` along `x ↦ b + A.toEuclideanLin x`. -/
theorem map_affine_toEuclideanLin_multivariateGaussian
    (μ : EuclideanSpace ℝ ι₁) {S : Matrix ι₁ ι₁ ℝ} (hS : S.PosSemidef)
    (A : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ι₂) :
    (multivariateGaussian μ S).map (fun x ↦ b + A.toEuclideanLin x) =
      multivariateGaussian (b + A.toEuclideanLin μ) (A * S * Aᵀ) := by
  simpa only [toEuclideanLin_eq_equiv_mulVec] using
    map_affine_multivariateGaussian μ hS A b

/-- Pushforward of `multivariateGaussian μ S` along `x ↦ b + Matrix.toEuclideanCLM (𝕜 := ℝ) A x`
for a square matrix `A : Matrix ι₁ ι₁ ℝ`. -/
theorem map_affine_toEuclideanCLM_multivariateGaussian
    (μ : EuclideanSpace ℝ ι₁) {S : Matrix ι₁ ι₁ ℝ} (hS : S.PosSemidef)
    (A : Matrix ι₁ ι₁ ℝ) (b : EuclideanSpace ℝ ι₁) :
    (multivariateGaussian μ S).map
        (fun x ↦ b + Matrix.toEuclideanCLM (𝕜 := ℝ) A x) =
      multivariateGaussian
        (b + Matrix.toEuclideanCLM (𝕜 := ℝ) A μ) (A * S * Aᵀ) := by
  exact map_affine_multivariateGaussian μ hS A b

/-- Linear pushforward of `multivariateGaussian μ S` along `A.toEuclideanLin`. -/
theorem map_linear_multivariateGaussian
    (μ : EuclideanSpace ℝ ι₁) {S : Matrix ι₁ ι₁ ℝ} (hS : S.PosSemidef)
    (A : Matrix ι₂ ι₁ ℝ) :
    (multivariateGaussian μ S).map A.toEuclideanLin =
      multivariateGaussian (A.toEuclideanLin μ) (A * S * Aᵀ) := by
  simpa only [zero_add] using
    map_affine_toEuclideanLin_multivariateGaussian μ hS A 0

end AffinePushforward

/-! ### Gaussian Conditional Mean and Conditional Covariance -/

section ConditioningDefs

variable {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]

/-- Conditional mean `μ₁ + S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (y₂ - μ₂))` of a partitioned Gaussian random vector
`(X₁, X₂)` given `X₂ = y₂`. -/
def gaussianCondMean (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) : ι₁ → ℝ :=
  μ₁ + S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (y₂ - μ₂))

/-- Conditional covariance matrix `S₁₁ - S₁₂ * S₂₂⁻¹ * S₁₂ᵀ` (Schur complement) of a partitioned
Gaussian random vector `(X₁, X₂)` given `X₂`. -/
def gaussianCondCov (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) : Matrix ι₁ ι₁ ℝ :=
  S₁₁ - S₁₂ * S₂₂⁻¹ * S₁₂ᵀ

/-- Definitional unfolding of `gaussianCondMean`. -/
theorem gaussianCondMean_def (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) :
    gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂ = μ₁ + S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (y₂ - μ₂)) :=
  rfl

/-- Coordinatewise evaluation of `gaussianCondMean`. -/
@[simp]
theorem gaussianCondMean_apply (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) (i : ι₁) :
    gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂ i = μ₁ i + (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (y₂ - μ₂))) i :=
  rfl

/-- Definitional unfolding of `gaussianCondCov`. -/
theorem gaussianCondCov_def (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    gaussianCondCov S₁₁ S₁₂ S₂₂ = S₁₁ - S₁₂ * S₂₂⁻¹ * S₁₂ᵀ :=
  rfl

/-- Entrywise evaluation of `gaussianCondCov`. -/
@[simp]
theorem gaussianCondCov_apply (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (i j : ι₁) :
    gaussianCondCov S₁₁ S₁₂ S₂₂ i j = S₁₁ i j - (S₁₂ * S₂₂⁻¹ * S₁₂ᵀ) i j :=
  rfl

/-- Observing `y₂ = μ₂` leaves the conditional mean equal to the prior mean `μ₁`. -/
@[simp]
theorem gaussianCondMean_self (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ μ₂ = μ₁ := by
  simp [gaussianCondMean_def]

/-- For centered prior means `μ₁ = 0` and `μ₂ = 0`, `gaussianCondMean` simplifies to
`S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ y₂)`. -/
@[simp]
theorem gaussianCondMean_zero_mean (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) :
    gaussianCondMean (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) S₁₂ S₂₂ y₂ =
      S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ y₂) := by
  simp [gaussianCondMean_def]

/-- When the cross-covariance block `S₁₂` vanishes, the conditional mean equals `μ₁`. -/
@[simp]
theorem gaussianCondMean_zero_cross (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) :
    gaussianCondMean μ₁ μ₂ 0 S₂₂ y₂ = μ₁ := by
  simp [gaussianCondMean_def]

/-- When the cross-covariance block `S₁₂` vanishes, the conditional covariance equals `S₁₁`. -/
@[simp]
theorem gaussianCondCov_zero_cross (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    gaussianCondCov S₁₁ 0 S₂₂ = S₁₁ := by
  simp [gaussianCondCov_def]

/-- If `S₁₁` and `S₂₂` are symmetric, then `gaussianCondCov S₁₁ S₁₂ S₂₂` is symmetric. -/
theorem gaussianCondCov_isSymm {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ}
    {S₂₂ : Matrix ι₂ ι₂ ℝ} (hS₁₁ : S₁₁.IsSymm) (hS₂₂ : S₂₂.IsSymm) :
    (gaussianCondCov S₁₁ S₁₂ S₂₂).IsSymm := by
  rw [Matrix.IsSymm, gaussianCondCov_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hS₁₁.eq, hS₂₂.eq, Matrix.mul_assoc]

end ConditioningDefs

/-! ### Positive Semidefiniteness via Block Schur Complements -/

section PosSemidef

variable {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- A symmetric block matrix `fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂` with `S₂₂.PosDef` is positive
semidefinite if and only if `gaussianCondCov S₁₁ S₁₂ S₂₂` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_posSemidef_gaussianCondCov
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS₂₂ : S₂₂.PosDef) :
    (Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef ↔
      (gaussianCondCov S₁₁ S₁₂ S₂₂).PosSemidef := by
  let _ := (inferInstance : Finite ι₁)
  let _ := hS₂₂.isUnit.invertible
  simpa only [gaussianCondCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.fromBlocks₂₂ S₁₁ S₁₂ hS₂₂

/-- If the joint covariance matrix `Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂` is positive semidefinite
and `S₂₂` is positive definite, then `gaussianCondCov S₁₁ S₁₂ S₂₂` is positive semidefinite. -/
theorem posSemidef_gaussianCondCov
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hBlock : (Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef)
    (hS₂₂ : S₂₂.PosDef) :
    (gaussianCondCov S₁₁ S₁₂ S₂₂).PosSemidef :=
  (posSemidef_fromBlocks_iff_posSemidef_gaussianCondCov S₁₁ S₁₂ hS₂₂).mp hBlock

end PosSemidef

/-! ### Linear Conditioning Constraints -/

section LinearConstraints

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]

private lemma mul_cross_inv_eq_one
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (A : Matrix ι₂ ι₁ ℝ) (hS₁₂ : S₁₂ = S₁₁ * Aᵀ) (hS₂₂_eq : S₂₂ = A * S₁₁ * Aᵀ)
    (hS₂₂ : S₂₂.PosDef) :
    A * S₁₂ * S₂₂⁻¹ = 1 := by
  have h1 : A * S₁₂ = S₂₂ := by
    rw [hS₁₂, hS₂₂_eq, Matrix.mul_assoc]
  rw [h1]
  exact Matrix.mul_nonsing_inv S₂₂ ((Matrix.isUnit_iff_isUnit_det S₂₂).mp hS₂₂.isUnit)

/-- Conditioning a Gaussian vector with prior mean `μ₁` and covariance `S₁₁` on a noise-free
linear observation `A *ᵥ X₁ = y_target` (modeled by `S₁₂ = S₁₁ * Aᵀ`, `S₂₂ = A * S₁₁ * Aᵀ`,
`μ₂ = A *ᵥ μ₁ - y_target`, and `y₂ = 0`) produces a conditional mean satisfying
`A *ᵥ gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ 0 = y_target`. -/
theorem gaussianCondMean_linear_constraint
    {μ₁ : ι₁ → ℝ} {μ₂ y_target : ι₂ → ℝ} {S₁₁ : Matrix ι₁ ι₁ ℝ}
    {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ} (A : Matrix ι₂ ι₁ ℝ)
    (hS₁₂ : S₁₂ = S₁₁ * Aᵀ) (hS₂₂_eq : S₂₂ = A * S₁₁ * Aᵀ)
    (hS₂₂ : S₂₂.PosDef) (hμ₂ : μ₂ = A *ᵥ μ₁ - y_target) :
    A *ᵥ gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ 0 = y_target := by
  have hcancel := mul_cross_inv_eq_one A hS₁₂ hS₂₂_eq hS₂₂
  have hvec : A *ᵥ (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (0 - μ₂))) = (A * S₁₂ * S₂₂⁻¹) *ᵥ (0 - μ₂) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [gaussianCondMean_def, Matrix.mulVec_add, hvec, hcancel, Matrix.one_mulVec, hμ₂]
  ext i
  simp

/-- Left multiplication of `gaussianCondCov S₁₁ S₁₂ S₂₂` by `A` vanishes when `S₁₁` is symmetric,
`S₁₂ = S₁₁ * Aᵀ`, and `S₂₂ = A * S₁₁ * Aᵀ` is positive definite. -/
theorem mul_gaussianCondCov_eq_zero
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (A : Matrix ι₂ ι₁ ℝ) (hS₁₁ : S₁₁.IsSymm)
    (hS₁₂ : S₁₂ = S₁₁ * Aᵀ) (hS₂₂_eq : S₂₂ = A * S₁₁ * Aᵀ)
    (hS₂₂ : S₂₂.PosDef) :
    A * gaussianCondCov S₁₁ S₁₂ S₂₂ = 0 := by
  have hcancel := mul_cross_inv_eq_one A hS₁₂ hS₂₂_eq hS₂₂
  rw [gaussianCondCov_def, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hcancel, Matrix.one_mul, hS₁₂, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS₁₁.eq, sub_self]

/-- Right multiplication of `gaussianCondCov S₁₁ S₁₂ S₂₂` by `Aᵀ` vanishes when `S₁₁` is
symmetric, `S₁₂ = S₁₁ * Aᵀ`, and `S₂₂ = A * S₁₁ * Aᵀ` is positive definite. -/
theorem gaussianCondCov_mul_transpose_eq_zero
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (A : Matrix ι₂ ι₁ ℝ) (hS₁₁ : S₁₁.IsSymm)
    (hS₁₂ : S₁₂ = S₁₁ * Aᵀ) (hS₂₂_eq : S₂₂ = A * S₁₁ * Aᵀ)
    (hS₂₂ : S₂₂.PosDef) :
    gaussianCondCov S₁₁ S₁₂ S₂₂ * Aᵀ = 0 := by
  have hleft := mul_gaussianCondCov_eq_zero A hS₁₁ hS₁₂ hS₂₂_eq hS₂₂
  have hsymm : (gaussianCondCov S₁₁ S₁₂ S₂₂).IsSymm :=
    gaussianCondCov_isSymm hS₁₁ hS₂₂.isHermitian
  calc
    gaussianCondCov S₁₁ S₁₂ S₂₂ * Aᵀ
        = (gaussianCondCov S₁₁ S₁₂ S₂₂)ᵀ * Aᵀ := by rw [hsymm.eq]
    _ = (A * gaussianCondCov S₁₁ S₁₂ S₂₂)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 0 := by rw [hleft, Matrix.transpose_zero]

/-- Combined residual covariance annihilation `A * S_{1|2} = 0 ∧ S_{1|2} * Aᵀ = 0` under a
noise-free linear observation `S₁₂ = S₁₁ * Aᵀ`, `S₂₂ = A * S₁₁ * Aᵀ`. -/
theorem gaussianCondCov_linear_constraint
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (A : Matrix ι₂ ι₁ ℝ) (hS₁₁ : S₁₁.IsSymm)
    (hS₁₂ : S₁₂ = S₁₁ * Aᵀ) (hS₂₂_eq : S₂₂ = A * S₁₁ * Aᵀ)
    (hS₂₂ : S₂₂.PosDef) :
    A * gaussianCondCov S₁₁ S₁₂ S₂₂ = 0 ∧
      gaussianCondCov S₁₁ S₁₂ S₂₂ * Aᵀ = 0 :=
  ⟨mul_gaussianCondCov_eq_zero A hS₁₁ hS₁₂ hS₂₂_eq hS₂₂,
   gaussianCondCov_mul_transpose_eq_zero A hS₁₁ hS₁₂ hS₂₂_eq hS₂₂⟩

end LinearConstraints

/-! ### Scalar Multiplication Equivariance -/

section Scaling

variable {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]

private lemma smul_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix n n ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · have hcM : IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hc) hM.ne_zero
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M hM]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      exact fun h0 ↦ hM (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h0))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM,
      Matrix.nonsing_inv_apply_not_isUnit _ hcM, smul_zero]

/-- Scaling both `S₁₂` and `S₂₂` by a nonzero scalar `c ≠ 0` leaves `gaussianCondMean`
invariant. -/
theorem gaussianCondMean_smul
    (μ₁ : ι₁ → ℝ) (μ₂ : ι₂ → ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) (y₂ : ι₂ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussianCondMean μ₁ μ₂ (c • S₁₂) (c • S₂₂) y₂ =
      gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂ := by
  rw [gaussianCondMean_def, gaussianCondMean_def, smul_matrix_inv hc,
    Matrix.smul_mulVec c⁻¹, Matrix.smul_mulVec c, Matrix.mulVec_smul,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Scaling `S₁₁`, `S₁₂`, and `S₂₂` by a nonzero scalar `c ≠ 0` scales `gaussianCondCov`
linearly by `c`. -/
theorem gaussianCondCov_smul
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) (S₂₂ : Matrix ι₂ ι₂ ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    gaussianCondCov (c • S₁₁) (c • S₁₂) (c • S₂₂) =
      c • gaussianCondCov S₁₁ S₁₂ S₂₂ := by
  have hscalar : c * c * c⁻¹ = c := by
    rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  rw [gaussianCondCov_def, gaussianCondCov_def, smul_matrix_inv hc, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_mul, smul_smul, hscalar, smul_sub]

end Scaling

/-! ### Partitioned Joint Gaussian Residual Decomposition -/

section ResidualLaw

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private def condResidualMatrix (S₁₂ : Matrix ι₁ ι₂ ℝ) (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    Matrix ι₁ (ι₁ ⊕ ι₂) ℝ :=
  Matrix.of fun i ↦ Sum.elim ((1 : Matrix ι₁ ι₁ ℝ) i) ((-(S₁₂ * S₂₂⁻¹)) i)

private lemma condResidualMatrix_mul_fromBlocks
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS₂₂ : S₂₂.PosDef) :
    condResidualMatrix S₁₂ S₂₂ * Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂ =
      Matrix.of fun i ↦ Sum.elim ((gaussianCondCov S₁₁ S₁₂ S₂₂) i) (0 : ι₂ → ℝ) := by
  have hinv : S₂₂⁻¹ * S₂₂ = 1 :=
    Matrix.nonsing_inv_mul S₂₂ ((Matrix.isUnit_iff_isUnit_det S₂₂).mp hS₂₂.isUnit)
  ext i b
  cases b with
  | inl j =>
    simp [condResidualMatrix, gaussianCondCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, sub_eq_add_neg]
  | inr k =>
    have hcancel : (S₁₂ * S₂₂⁻¹ * S₂₂) i k = S₁₂ i k := by
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have hsum : ∑ l : ι₂, (∑ j : ι₂, S₁₂ i j * S₂₂⁻¹ j l) * S₂₂ l k = S₁₂ i k := by
      simpa [Matrix.mul_apply] using hcancel
    simp only [condResidualMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
    rw [hsum, add_neg_cancel]

private lemma condResidualMatrix_mul_fromBlocks_mul_transpose
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS₂₂ : S₂₂.PosDef) :
    condResidualMatrix S₁₂ S₂₂ * Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂ *
        (condResidualMatrix S₁₂ S₂₂)ᵀ =
      gaussianCondCov S₁₁ S₁₂ S₂₂ := by
  rw [condResidualMatrix_mul_fromBlocks S₁₁ S₁₂ hS₂₂]
  ext i j
  simp [condResidualMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap, Matrix.one_apply]

private lemma condResidualMatrix_mulVec
    (S₁₂ : Matrix ι₁ ι₂ ℝ) (S₂₂ : Matrix ι₂ ι₂ ℝ) (v : ι₁ ⊕ ι₂ → ℝ) :
    condResidualMatrix S₁₂ S₂₂ *ᵥ v =
      (fun i ↦ v (Sum.inl i)) - S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (fun k ↦ v (Sum.inr k))) := by
  ext i
  simp [condResidualMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply, sub_eq_add_neg]

/-- Pushing forward a partitioned multivariate Gaussian distribution on
`EuclideanSpace ℝ (ι₁ ⊕ ι₂)` with mean `Sum.elim μ₁ μ₂` and block covariance
`Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂` along the conditional residual map
`x ↦ x₁ - S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (x₂ - y₂))` yields the multivariate Gaussian distribution with mean
`gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂` and covariance `gaussianCondCov S₁₁ S₁₂ S₂₂`. -/
theorem map_condResidual_multivariateGaussian
    (μ₁ : ι₁ → ℝ) (μ₂ y₂ : ι₂ → ℝ)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hBlock : (Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).PosSemidef)
    (hS₂₂ : S₂₂.PosDef) :
    (multivariateGaussian
        ((EuclideanSpace.equiv (ι₁ ⊕ ι₂) ℝ).symm (Sum.elim μ₁ μ₂))
        (Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂)).map
      (fun x ↦
        (EuclideanSpace.equiv ι₁ ℝ).symm
          (fun i ↦ x (Sum.inl i) - (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (fun k ↦ x (Sum.inr k) - y₂ k))) i)) =
    multivariateGaussian
      ((EuclideanSpace.equiv ι₁ ℝ).symm (gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂))
      (gaussianCondCov S₁₁ S₁₂ S₂₂) := by
  let b : EuclideanSpace ℝ ι₁ :=
    (EuclideanSpace.equiv ι₁ ℝ).symm (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ y₂))
  have hmap_eq :
      (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        (EuclideanSpace.equiv ι₁ ℝ).symm
          (fun i ↦ x (Sum.inl i) - (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (fun k ↦ x (Sum.inr k) - y₂ k))) i)) =
      fun x ↦ b + (EuclideanSpace.equiv ι₁ ℝ).symm
        (condResidualMatrix S₁₂ S₂₂ *ᵥ (EuclideanSpace.equiv (ι₁ ⊕ ι₂) ℝ x)) := by
    funext x
    ext i
    change x.ofLp (Sum.inl i) - (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ (fun k ↦ x.ofLp (Sum.inr k) - y₂ k))) i =
      (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ y₂)) i +
        (condResidualMatrix S₁₂ S₂₂ *ᵥ x.ofLp) i
    rw [condResidualMatrix_mulVec]
    have hsub : (fun k ↦ x.ofLp (Sum.inr k) - y₂ k) =
        (fun k ↦ x.ofLp (Sum.inr k)) - y₂ := rfl
    rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    abel_nf
  rw [hmap_eq, map_affine_multivariateGaussian _ hBlock (condResidualMatrix S₁₂ S₂₂) b,
    condResidualMatrix_mul_fromBlocks_mul_transpose S₁₁ S₁₂ hS₂₂]
  congr 1
  ext i
  change (S₁₂ *ᵥ (S₂₂⁻¹ *ᵥ y₂)) i +
      (condResidualMatrix S₁₂ S₂₂ *ᵥ (Sum.elim μ₁ μ₂)) i =
    gaussianCondMean μ₁ μ₂ S₁₂ S₂₂ y₂ i
  rw [condResidualMatrix_mulVec, gaussianCondMean_apply]
  simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_sub]
  abel_nf

end ResidualLaw

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def witnessJointCov : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
    (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
    (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))ᵀ
    (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))

private lemma witnessJointCov_posSemidef : witnessJointCov.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessJointCov]
  · intro x
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      witnessJointCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.transpose_apply]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0))]

private lemma witnessSigma22_posDef :
    (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i; fin_cases j; simp
  · intro x hx
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.of_apply]
    nlinarith [sq_pos_of_ne_zero hx0]

/-- Positive non-vacuity witness: for a jointly Gaussian pair with block covariance
`[[2, 1], [1, 2]]` and mean `(0, 0)` conditioned on `y₂ = 4`, the conditional covariance is
positive semidefinite with entry `3 / 2` and the conditional mean equals `2`. -/
theorem gaussianCond_fin_two_witness :
    (gaussianCondCov
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))).PosSemidef ∧
    gaussianCondCov
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) 0 0 = 3 / 2 ∧
    gaussianCondMean
      (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (0 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (fun _ : Fin 1 ↦ (4 : ℝ)) 0 = 2 := by
  have hpsd : (gaussianCondCov
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))).PosSemidef :=
    posSemidef_gaussianCondCov witnessJointCov_posSemidef witnessSigma22_posDef
  have hinv : (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  refine ⟨hpsd, ?_, ?_⟩
  · simp [gaussianCondCov_apply, hinv, Matrix.mul_apply]
    norm_num
  · simp [gaussianCondMean_apply, hinv, Matrix.mulVec, dotProduct]
    norm_num

/-- Negative sharpness witness: if the joint block matrix fails to be positive semidefinite
(here `[[1, 2], [2, 1]]` has determinant `-3 < 0`), then even with `S₂₂ = [[1]]` positive
definite, `gaussianCondCov` equals `[[-3]]` and is not positive semidefinite. -/
theorem gaussianCondCov_not_posSemidef_witness :
    ¬ (gaussianCondCov
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))).PosSemidef := by
  intro h
  have hdiag := h.diag_nonneg (i := 0)
  have hone : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simp only [gaussianCondCov_apply, hone, hinv1, Matrix.mul_one, Matrix.mul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
  norm_num at hdiag

end Witnesses

end ProbabilityTheory
