/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Logistic Inverse Link, PQL Weight Cancellation, and Hat-Matrix Recursion

Foundational analytic and matrix-algebraic identities for penalized quasi-likelihood (PQL)
estimation in generalized linear mixed models with canonical logistic link. All proofs use only
standard Lean axioms.

1. **Logit inverse link and derivative identities
   (`PaperLib.Statistics.GeneralizedLinear.logisticLink`)**:
   equivalence with `Real.sigmoid`, complement identity
   `1 - logisticLink η = (1 + Real.exp η)⁻¹`, variance factorization
   `logisticLink η * (1 - logisticLink η) = Real.exp η / (1 + Real.exp η) ^ 2`, derivative
   `HasDerivAt logisticLink (logisticLink η * (1 - logisticLink η)) η`, and the exponential
   negative Bernoulli log-likelihood score identity `neg_bernoulliNLL_deriv_exp_identity`.
2. **Diagonal Jacobian, covariance, and PQL weight matrix cancellation**:
   diagonal derivative matrix `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag`, diagonal
   Bernoulli variance matrix `PaperLib.Statistics.GeneralizedLinear.logitCovDiag`, working weight
   matrix `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix`, exact canonical-link
   cancellation `pqlWeightMatrix η = logitDerivDiag η`, right-inverse identity
   `pqlWeightMatrix η * (logitDerivDiag η)⁻¹ = 1`, positive definiteness on nonempty finite
   index types (`pqlWeightMatrix_posDef`), and unconditional positive semidefiniteness
   (`pqlWeightMatrix_posSemidef`).
3. **PQL pseudo-Fisher matrix, ridge-fairness Hessian, score simplification, and hat-matrix
   recursion**:
   pseudo-Fisher matrix `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher`, ridge-fairness
   regularized Hessian `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian`, score vector
   `PaperLib.Statistics.GeneralizedLinear.pqlScore` and canonical-link simplification
   `pqlScore_eq_of_eq_diag`, rank-one positive semidefiniteness `vecMulVec_posSemidef`, positive
   definiteness and invertibility criteria (`pqlPseudoFisher_posDef_of_injective`,
   `pqlPseudoFisher_posDef_of_posDef`, `fairPqlHessian_posDef_of_injective`,
   `fairPqlHessian_posDef_of_posDef`, `isUnit_fairPqlHessian_of_injective`,
   `isUnit_fairPqlHessian_of_posDef`), recursive residual factors
   `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor`, and accumulated hat matrices
   `PaperLib.Statistics.GeneralizedLinear.hatMatrix` satisfying `one_sub_hatMatrix_succ`.
4. **Non-vacuity and sharpness examples**:
   a concrete `Fin 3 × Fin 2` full-column-rank positive-definiteness example and a rank-deficient
   `Fin 2 × Fin 2` sharpness example showing failure of positive definiteness when `K = 0`,
   `ρ = 0`, and `A` has rank `1`.

## Main definitions

- `PaperLib.Statistics.GeneralizedLinear.logisticLink`: standard logistic inverse link function
  `η ↦ Real.exp η / (1 + Real.exp η)`.
- `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag`: diagonal Jacobian matrix of the
  componentwise logistic mean map.
- `PaperLib.Statistics.GeneralizedLinear.logitCovDiag`: diagonal Bernoulli conditional variance
  matrix.
- `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix`: PQL working weight matrix
  `D(η) V(η)⁻¹ D(η)ᵀ`.
- `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher`: PQL pseudo-Fisher information matrix
  `Aᵀ * W * A + K`.
- `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian`: ridge-fairness regularized PQL Hessian
  `Aᵀ * W * A + K + ρ • Matrix.vecMulVec a a`.
- `PaperLib.Statistics.GeneralizedLinear.pqlScore`: PQL score vector
  `Aᵀ *ᵥ (W *ᵥ (D⁻¹ *ᵥ (y - μ))) - K *ᵥ δ`.
- `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor`: recursive residual operator
  `(1 - M l) * ... * (1 - M 0)`.
- `PaperLib.Statistics.GeneralizedLinear.hatMatrix`: accumulated hat matrix
  `1 - hatMatrixFactor M l`.

## Main results

- `PaperLib.Statistics.GeneralizedLinear.logisticLink_def`,
  `PaperLib.Statistics.GeneralizedLinear.logisticLink_eq_sigmoid`,
  `PaperLib.Statistics.GeneralizedLinear.logisticLink_one_sub`,
  `PaperLib.Statistics.GeneralizedLinear.logisticLink_mul_one_sub`,
  `PaperLib.Statistics.GeneralizedLinear.hasDerivAt_logisticLink`,
  `PaperLib.Statistics.GeneralizedLinear.neg_bernoulliNLL_deriv_exp_identity`: equivalence with
  `Real.sigmoid`, complement/variance formulas, derivative, and exponential score identity.
- `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag_def`,
  `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag_apply`,
  `PaperLib.Statistics.GeneralizedLinear.logitCovDiag_def`,
  `PaperLib.Statistics.GeneralizedLinear.logitCovDiag_apply`,
  `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag_eq_logitCovDiag`,
  `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag_transpose`,
  `PaperLib.Statistics.GeneralizedLinear.isUnit_logitCovDiag`,
  `PaperLib.Statistics.GeneralizedLinear.isUnit_logitDerivDiag`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_def`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_apply`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_eq_logitDerivDiag`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_eq_transpose`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_mul_inv_logitDerivDiag`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix_posSemidef`: diagonal Jacobian and
  covariance matrices and PQL working weight simplification.
- `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher_def`,
  `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher_apply`,
  `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian_def`,
  `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian_apply`,
  `PaperLib.Statistics.GeneralizedLinear.pqlScore_def`,
  `PaperLib.Statistics.GeneralizedLinear.pqlScore_apply`,
  `PaperLib.Statistics.GeneralizedLinear.pqlScore_eq_of_eq_diag`,
  `PaperLib.Statistics.GeneralizedLinear.vecMulVec_posSemidef`,
  `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher_posDef_of_injective`,
  `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher_posDef_of_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian_posDef_of_injective`,
  `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian_posDef_of_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.isUnit_fairPqlHessian_of_injective`,
  `PaperLib.Statistics.GeneralizedLinear.isUnit_fairPqlHessian_of_posDef`,
  `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor_zero`,
  `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor_succ`,
  `PaperLib.Statistics.GeneralizedLinear.hatMatrix_def`,
  `PaperLib.Statistics.GeneralizedLinear.hatMatrix_apply`,
  `PaperLib.Statistics.GeneralizedLinear.one_sub_hatMatrix_succ`: PQL pseudo-Fisher and
  ridge-fairness Hessians, score cancellation, and hat-matrix recursion.
- Concrete `Fin 3 × Fin 2` positive-definiteness and rank-deficient `Fin 2 × Fin 2` sharpness
  examples (unnamed `example` declarations).

## References

- P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  `doi:10.1007/978-1-4899-3242-6`.
- N. E. Breslow and D. G. Clayton, "Approximate Inference in Generalized Linear Mixed Models",
  *Journal of the American Statistical Association* **88** (1993), 9--25,
  `doi:10.1080/01621459.1993.10594284`.
- C. E. McCulloch and S. R. Searle, *Generalized, Linear, and Mixed Models*, John Wiley & Sons,
  2001, `doi:10.1002/0471722073`.
-/

public section

open scoped Matrix

namespace PaperLib.Statistics.GeneralizedLinear

/-! ### Logit Inverse Link and Derivative Identities -/

section LogitInverseLink

/-- The standard logistic inverse link function `η ↦ Real.exp η / (1 + Real.exp η)` on `ℝ`. -/
@[expose]
noncomputable def logisticLink (η : ℝ) : ℝ :=
  Real.exp η / (1 + Real.exp η)

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.logisticLink`. -/
theorem logisticLink_def (η : ℝ) :
    logisticLink η = Real.exp η / (1 + Real.exp η) :=
  rfl

/-- `PaperLib.Statistics.GeneralizedLinear.logisticLink` coincides pointwise with
`Real.sigmoid`. -/
@[simp, grind =]
theorem logisticLink_eq_sigmoid (η : ℝ) :
    logisticLink η = Real.sigmoid η := by
  rw [logisticLink_def, Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- Complement identity `1 - logisticLink η = (1 + Real.exp η)⁻¹`. -/
theorem logisticLink_one_sub (η : ℝ) :
    1 - logisticLink η = (1 + Real.exp η)⁻¹ := by
  rw [logisticLink_eq_sigmoid, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]

/-- Variance factorization
`logisticLink η * (1 - logisticLink η) = Real.exp η / (1 + Real.exp η) ^ 2`. -/
theorem logisticLink_mul_one_sub (η : ℝ) :
    logisticLink η * (1 - logisticLink η) = Real.exp η / (1 + Real.exp η) ^ 2 := by
  rw [logisticLink_one_sub, logisticLink_def]
  field_simp

/-- Derivative of `PaperLib.Statistics.GeneralizedLinear.logisticLink` at `η : ℝ`:
`HasDerivAt logisticLink (logisticLink η * (1 - logisticLink η)) η`. -/
theorem hasDerivAt_logisticLink (η : ℝ) :
    HasDerivAt logisticLink (logisticLink η * (1 - logisticLink η)) η := by
  have hfun : logisticLink = Real.sigmoid := funext logisticLink_eq_sigmoid
  have hderiv : Real.sigmoid η * (1 - Real.sigmoid η) =
      logisticLink η * (1 - logisticLink η) := by
    rw [logisticLink_eq_sigmoid]
  rw [← hderiv, hfun]
  exact Real.hasDerivAt_sigmoid η

/-- Exponential form of the negative Bernoulli log-likelihood derivative with respect to `η`:
`-(y * (1 / (1 + Real.exp η)) - (1 - y) * (1 / (1 + Real.exp (-η)))) = Real.sigmoid η - y`. -/
theorem neg_bernoulliNLL_deriv_exp_identity (y η : ℝ) :
    -(y * (1 / (1 + Real.exp η)) - (1 - y) * (1 / (1 + Real.exp (-η)))) =
      Real.sigmoid η - y := by
  have h1 : 1 / (1 + Real.exp η) = 1 - Real.sigmoid η := by
    rw [one_div, ← logisticLink_one_sub, logisticLink_eq_sigmoid]
  have h2 : 1 / (1 + Real.exp (-η)) = Real.sigmoid η := by
    rw [one_div, Real.sigmoid_def]
  rw [h1, h2]
  ring

end LogitInverseLink

/-! ### Diagonal Jacobian, Covariance, and PQL Weight Matrix Cancellation -/

section PQLWeightMatrix

section DiagonalDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal Jacobian matrix of the logistic mean map `η ↦ Real.sigmoid ∘ η`, with `k`-th
diagonal entry `Real.sigmoid (η k) * (1 - Real.sigmoid (η k))`. -/
@[expose]
noncomputable def logitDerivDiag (η : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun k ↦ Real.sigmoid (η k) * (1 - Real.sigmoid (η k)))

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag`. -/
theorem logitDerivDiag_def (η : ι → ℝ) :
    logitDerivDiag η =
      Matrix.diagonal (fun k ↦ Real.sigmoid (η k) * (1 - Real.sigmoid (η k))) :=
  rfl

/-- Entrywise formula for `PaperLib.Statistics.GeneralizedLinear.logitDerivDiag`. -/
@[simp, grind =]
theorem logitDerivDiag_apply (η : ι → ℝ) (i j : ι) :
    logitDerivDiag η i j =
      if i = j then Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) else 0 := by
  rw [logitDerivDiag_def, Matrix.diagonal_apply]

/-- Diagonal Bernoulli conditional variance matrix `V(η)` with `k`-th diagonal entry
`Real.sigmoid (η k) * (1 - Real.sigmoid (η k))`. -/
@[expose]
noncomputable def logitCovDiag (η : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun k ↦ Real.sigmoid (η k) * (1 - Real.sigmoid (η k)))

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.logitCovDiag`. -/
theorem logitCovDiag_def (η : ι → ℝ) :
    logitCovDiag η =
      Matrix.diagonal (fun k ↦ Real.sigmoid (η k) * (1 - Real.sigmoid (η k))) :=
  rfl

/-- Entrywise formula for `PaperLib.Statistics.GeneralizedLinear.logitCovDiag`. -/
@[simp, grind =]
theorem logitCovDiag_apply (η : ι → ℝ) (i j : ι) :
    logitCovDiag η i j =
      if i = j then Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) else 0 := by
  rw [logitCovDiag_def, Matrix.diagonal_apply]

/-- For the canonical logistic link, the mean Jacobian `logitDerivDiag η` coincides with the
Bernoulli variance matrix `logitCovDiag η`. -/
theorem logitDerivDiag_eq_logitCovDiag (η : ι → ℝ) :
    logitDerivDiag η = logitCovDiag η :=
  rfl

/-- Symmetry of `logitDerivDiag η` under matrix transposition. -/
@[simp, grind =]
theorem logitDerivDiag_transpose (η : ι → ℝ) :
    (logitDerivDiag η)ᵀ = logitDerivDiag η := by
  rw [logitDerivDiag_def, Matrix.diagonal_transpose]

end DiagonalDefs

section WeightSimplification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertibility of the diagonal Bernoulli covariance matrix `logitCovDiag η` for every
`η : ι → ℝ`. -/
theorem isUnit_logitCovDiag (η : ι → ℝ) :
    IsUnit (logitCovDiag η) := by
  rw [logitCovDiag_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro k
  exact (mul_pos (Real.sigmoid_pos (η k)) (sub_pos.mpr (Real.sigmoid_lt_one (η k)))).ne'.isUnit

/-- Invertibility of the diagonal logistic derivative matrix `logitDerivDiag η` for every
`η : ι → ℝ`. -/
theorem isUnit_logitDerivDiag (η : ι → ℝ) :
    IsUnit (logitDerivDiag η) := by
  rw [logitDerivDiag_eq_logitCovDiag]
  exact isUnit_logitCovDiag η

/-- Penalized quasi-likelihood (PQL) working weight matrix
`W(η) = D(η) V(η)⁻¹ D(η)ᵀ`, where `D(η) = logitDerivDiag η` and `V(η) = logitCovDiag η`. -/
@[expose]
noncomputable def pqlWeightMatrix (η : ι → ℝ) : Matrix ι ι ℝ :=
  logitDerivDiag η * (logitCovDiag η)⁻¹ * (logitDerivDiag η)ᵀ

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix`. -/
theorem pqlWeightMatrix_def (η : ι → ℝ) :
    pqlWeightMatrix η = logitDerivDiag η * (logitCovDiag η)⁻¹ * (logitDerivDiag η)ᵀ :=
  rfl

/-- Canonical-link PQL weight cancellation: `pqlWeightMatrix η = logitDerivDiag η`. -/
theorem pqlWeightMatrix_eq_logitDerivDiag (η : ι → ℝ) :
    pqlWeightMatrix η = logitDerivDiag η := by
  have hdet : IsUnit (logitCovDiag η).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_logitCovDiag η)
  rw [pqlWeightMatrix_def, logitDerivDiag_transpose, logitDerivDiag_eq_logitCovDiag,
    Matrix.mul_nonsing_inv _ hdet, one_mul]

/-- Entrywise formula for `PaperLib.Statistics.GeneralizedLinear.pqlWeightMatrix`. -/
@[simp, grind =]
theorem pqlWeightMatrix_apply (η : ι → ℝ) (i j : ι) :
    pqlWeightMatrix η i j =
      if i = j then Real.sigmoid (η i) * (1 - Real.sigmoid (η i)) else 0 := by
  rw [pqlWeightMatrix_eq_logitDerivDiag, logitDerivDiag_apply]

/-- Transpose identity `pqlWeightMatrix η = (logitDerivDiag η)ᵀ`. -/
theorem pqlWeightMatrix_eq_transpose (η : ι → ℝ) :
    pqlWeightMatrix η = (logitDerivDiag η)ᵀ := by
  rw [pqlWeightMatrix_eq_logitDerivDiag, logitDerivDiag_transpose]

/-- Right-inverse cancellation `pqlWeightMatrix η * (logitDerivDiag η)⁻¹ = 1` appearing in the
PQL score equation. -/
theorem pqlWeightMatrix_mul_inv_logitDerivDiag (η : ι → ℝ) :
    pqlWeightMatrix η * (logitDerivDiag η)⁻¹ = 1 := by
  have hdet : IsUnit (logitDerivDiag η).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_logitDerivDiag η)
  rw [pqlWeightMatrix_eq_logitDerivDiag, Matrix.mul_nonsing_inv _ hdet]

/-- When `ι` is nonempty, `pqlWeightMatrix η` is positive definite for every `η : ι → ℝ`. -/
theorem pqlWeightMatrix_posDef [Nonempty ι] (η : ι → ℝ) :
    (pqlWeightMatrix η).PosDef := by
  refine Nonempty.elim ‹Nonempty ι› fun _ ↦ ?_
  rw [pqlWeightMatrix_eq_logitDerivDiag, logitDerivDiag_def]
  exact Matrix.PosDef.diagonal fun k ↦
    mul_pos (Real.sigmoid_pos (η k)) (sub_pos.mpr (Real.sigmoid_lt_one (η k)))

/-- `pqlWeightMatrix η` is positive semidefinite for every `η : ι → ℝ`. -/
theorem pqlWeightMatrix_posSemidef (η : ι → ℝ) :
    (pqlWeightMatrix η).PosSemidef := by
  rw [pqlWeightMatrix_eq_logitDerivDiag, logitDerivDiag_def]
  exact Matrix.PosSemidef.diagonal fun k ↦
    (mul_pos (Real.sigmoid_pos (η k)) (sub_pos.mpr (Real.sigmoid_lt_one (η k)))).le

end WeightSimplification

end PQLWeightMatrix

/-! ### PQL Pseudo-Fisher Matrix, Ridge-Fairness Hessian, Score, and Hat Recursion -/

section PQLFisherAndHatRecursion

section FisherAndHessianDefs

variable {ι κ : Type*} [Fintype ι]

/-- PQL pseudo-Fisher information matrix `Aᵀ * W * A + K`. -/
@[expose]
def pqlPseudoFisher (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  Aᵀ * W * A + K

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher`. -/
theorem pqlPseudoFisher_def (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ) :
    pqlPseudoFisher A W K = Aᵀ * W * A + K :=
  rfl

/-- Entrywise expansion of `PaperLib.Statistics.GeneralizedLinear.pqlPseudoFisher`. -/
@[grind =]
theorem pqlPseudoFisher_apply (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (j k : κ) :
    pqlPseudoFisher A W K j k = (Aᵀ * W * A) j k + K j k :=
  rfl

/-- Ridge-fairness regularized PQL Hessian `Aᵀ * W * A + K + ρ • Matrix.vecMulVec a a`. -/
@[expose]
def fairPqlHessian (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (ρ : ℝ) (a : κ → ℝ) : Matrix κ κ ℝ :=
  Aᵀ * W * A + K + ρ • Matrix.vecMulVec a a

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian`. -/
theorem fairPqlHessian_def (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (ρ : ℝ) (a : κ → ℝ) :
    fairPqlHessian A W K ρ a = Aᵀ * W * A + K + ρ • Matrix.vecMulVec a a :=
  rfl

/-- Entrywise expansion of `PaperLib.Statistics.GeneralizedLinear.fairPqlHessian`. -/
@[simp, grind =]
theorem fairPqlHessian_apply (A : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (ρ : ℝ) (a : κ → ℝ) (j k : κ) :
    fairPqlHessian A W K ρ a j k = (Aᵀ * W * A) j k + K j k + ρ * (a j * a k) := by
  simp [fairPqlHessian_def, Matrix.vecMulVec_apply]

end FisherAndHessianDefs

section PQLScoreSection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- PQL score vector `Aᵀ *ᵥ (W *ᵥ (D⁻¹ *ᵥ (y - μ))) - K *ᵥ δ`. -/
@[expose]
noncomputable def pqlScore (A : Matrix ι κ ℝ) (W D : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (y μ : ι → ℝ) (δ : κ → ℝ) : κ → ℝ :=
  Aᵀ *ᵥ (W *ᵥ (D⁻¹ *ᵥ (y - μ))) - K *ᵥ δ

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.pqlScore`. -/
theorem pqlScore_def (A : Matrix ι κ ℝ) (W D : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (y μ : ι → ℝ) (δ : κ → ℝ) :
    pqlScore A W D K y μ δ = Aᵀ *ᵥ (W *ᵥ (D⁻¹ *ᵥ (y - μ))) - K *ᵥ δ :=
  rfl

/-- Entrywise expansion of `PaperLib.Statistics.GeneralizedLinear.pqlScore`. -/
@[grind =]
theorem pqlScore_apply (A : Matrix ι κ ℝ) (W D : Matrix ι ι ℝ) (K : Matrix κ κ ℝ)
    (y μ : ι → ℝ) (δ : κ → ℝ) (k : κ) :
    pqlScore A W D K y μ δ k = (Aᵀ *ᵥ (W *ᵥ (D⁻¹ *ᵥ (y - μ)))) k - (K *ᵥ δ) k :=
  rfl

/-- Canonical-link PQL score simplification: whenever `W = D` and `IsUnit D`,
`pqlScore A W D K y μ δ` simplifies to `Aᵀ *ᵥ (y - μ) - K *ᵥ δ`. -/
theorem pqlScore_eq_of_eq_diag (A : Matrix ι κ ℝ) {W D : Matrix ι ι ℝ} (hWD : W = D)
    (hD : IsUnit D) (K : Matrix κ κ ℝ) (y μ : ι → ℝ) (δ : κ → ℝ) :
    pqlScore A W D K y μ δ = Aᵀ *ᵥ (y - μ) - K *ᵥ δ := by
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  rw [pqlScore_def, hWD, Matrix.mulVec_mulVec (y - μ) D D⁻¹, Matrix.mul_nonsing_inv D hD_det,
    Matrix.one_mulVec]

end PQLScoreSection

section PosDefAndInvertibility

/-- For any real vector `a : κ → ℝ`, the rank-one outer product `Matrix.vecMulVec a a` is
positive semidefinite. -/
theorem vecMulVec_posSemidef {κ : Type*} (a : κ → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec a a i j * xj) =
          (x.sum fun i xi ↦ xi * a i) * (x.sum fun j xj ↦ xj * a j) := by
      rw [Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp only [Matrix.vecMulVec_apply, star_trivial]
      ring
    rw [hsum]
    exact mul_self_nonneg _

/-- Positive definiteness of `pqlPseudoFisher A W K` when `W` is positive definite, `K` is
positive semidefinite, and `A.mulVec` is injective. -/
theorem pqlPseudoFisher_posDef_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosDef) (hK : K.PosSemidef) (hA : Function.Injective A.mulVec) :
    (pqlPseudoFisher A W K).PosDef := by
  rw [pqlPseudoFisher_def]
  have hAWA : (Aᵀ * W * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.conjTranspose_mul_mul_same hA
  exact hAWA.add_posSemidef hK

/-- Positive definiteness of `pqlPseudoFisher A W K` when `W` is positive semidefinite and `K` is
positive definite. -/
theorem pqlPseudoFisher_posDef_of_posDef {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosSemidef) (hK : K.PosDef) :
    (pqlPseudoFisher A W K).PosDef := by
  rw [pqlPseudoFisher_def]
  have hAWA : (Aᵀ * W * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.conjTranspose_mul_mul_same A
  exact hK.posSemidef_add hAWA

/-- Positive definiteness of `fairPqlHessian A W K ρ a` when `W` is positive definite, `K` is
positive semidefinite, `A.mulVec` is injective, and `0 ≤ ρ`. -/
theorem fairPqlHessian_posDef_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosDef) (hK : K.PosSemidef) (hA : Function.Injective A.mulVec)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : κ → ℝ) :
    (fairPqlHessian A W K ρ a).PosDef := by
  have hF : (pqlPseudoFisher A W K).PosDef :=
    pqlPseudoFisher_posDef_of_injective hW hK hA
  have hR : (ρ • Matrix.vecMulVec a a).PosSemidef :=
    (vecMulVec_posSemidef a).smul hρ
  rw [fairPqlHessian_def, ← pqlPseudoFisher_def]
  exact hF.add_posSemidef hR

/-- Positive definiteness of `fairPqlHessian A W K ρ a` when `W` is positive semidefinite, `K` is
positive definite, and `0 ≤ ρ`. -/
theorem fairPqlHessian_posDef_of_posDef {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosSemidef) (hK : K.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : κ → ℝ) :
    (fairPqlHessian A W K ρ a).PosDef := by
  have hF : (pqlPseudoFisher A W K).PosDef :=
    pqlPseudoFisher_posDef_of_posDef A hW hK
  have hR : (ρ • Matrix.vecMulVec a a).PosSemidef :=
    (vecMulVec_posSemidef a).smul hρ
  rw [fairPqlHessian_def, ← pqlPseudoFisher_def]
  exact hF.add_posSemidef hR

/-- Invertibility (`IsUnit`) of `fairPqlHessian A W K ρ a` under `W.PosDef`, `K.PosSemidef`,
`Function.Injective A.mulVec`, and `0 ≤ ρ`. -/
theorem isUnit_fairPqlHessian_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosDef) (hK : K.PosSemidef) (hA : Function.Injective A.mulVec)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : κ → ℝ) :
    IsUnit (fairPqlHessian A W K ρ a) :=
  (fairPqlHessian_posDef_of_injective hW hK hA hρ a).isUnit

/-- Invertibility (`IsUnit`) of `fairPqlHessian A W K ρ a` under `W.PosSemidef`, `K.PosDef`, and
`0 ≤ ρ`. -/
theorem isUnit_fairPqlHessian_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} {K : Matrix κ κ ℝ}
    (hW : W.PosSemidef) (hK : K.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : κ → ℝ) :
    IsUnit (fairPqlHessian A W K ρ a) :=
  (fairPqlHessian_posDef_of_posDef A hW hK hρ a).isUnit

end PosDefAndInvertibility

section HatMatrixRecursion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive residual operator `(1 - M l) * ... * (1 - M 0)` for a sequence of update matrices
`M : ℕ → Matrix ι ι ℝ`. -/
@[expose]
def hatMatrixFactor (M : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1 - M 0
  | l + 1 => (1 - M (l + 1)) * hatMatrixFactor M l

/-- Base case for `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor` at index `0`. -/
@[simp, grind =]
theorem hatMatrixFactor_zero (M : ℕ → Matrix ι ι ℝ) :
    hatMatrixFactor M 0 = 1 - M 0 :=
  rfl

/-- Inductive step for `PaperLib.Statistics.GeneralizedLinear.hatMatrixFactor`. -/
@[simp, grind =]
theorem hatMatrixFactor_succ (M : ℕ → Matrix ι ι ℝ) (l : ℕ) :
    hatMatrixFactor M (l + 1) = (1 - M (l + 1)) * hatMatrixFactor M l :=
  rfl

/-- Accumulated hat matrix `hatMatrix M l = 1 - hatMatrixFactor M l` at step `l : ℕ`. -/
@[expose]
def hatMatrix (M : ℕ → Matrix ι ι ℝ) (l : ℕ) : Matrix ι ι ℝ :=
  1 - hatMatrixFactor M l

/-- Definitional expansion of `PaperLib.Statistics.GeneralizedLinear.hatMatrix`. -/
theorem hatMatrix_def (M : ℕ → Matrix ι ι ℝ) (l : ℕ) :
    hatMatrix M l = 1 - hatMatrixFactor M l :=
  rfl

/-- Entrywise expansion of `PaperLib.Statistics.GeneralizedLinear.hatMatrix`. -/
@[grind =]
theorem hatMatrix_apply (M : ℕ → Matrix ι ι ℝ) (l : ℕ) (i j : ι) :
    hatMatrix M l i j = (1 : Matrix ι ι ℝ) i j - hatMatrixFactor M l i j :=
  rfl

/-- Multiplicative recursion `1 - hatMatrix M (l + 1) = (1 - M (l + 1)) * (1 - hatMatrix M l)`.
-/
theorem one_sub_hatMatrix_succ (M : ℕ → Matrix ι ι ℝ) (l : ℕ) :
    1 - hatMatrix M (l + 1) = (1 - M (l + 1)) * (1 - hatMatrix M l) := by
  rw [hatMatrix_def, hatMatrix_def, sub_sub_cancel, sub_sub_cancel, hatMatrixFactor_succ]

end HatMatrixRecursion

end PQLFisherAndHatRecursion

/-! ### Non-Vacuity and Sharpness Examples -/

section LogisticLinkExamples

/- Positive `Fin 3 × Fin 2` example: for a full-column-rank design matrix `A`, working weight
matrix `W = pqlWeightMatrix η`, positive semidefinite penalty `K`, and nonnegative fairness
parameter `ρ`, both `W` and `fairPqlHessian A W K ρ a` are positive definite (hence invertible),
and `pqlScore A W (logitDerivDiag η) K y μ δ` simplifies to `Aᵀ *ᵥ (y - μ) - K *ᵥ δ`. -/
example :
    let η : Fin 3 → ℝ := ![0, 0, 0]
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1], ![1, 2]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let ρ : ℝ := 2
    let a : Fin 2 → ℝ := ![1, -1]
    let y : Fin 3 → ℝ := ![1, 0, 1]
    let μ : Fin 3 → ℝ := ![2⁻¹, 2⁻¹, 2⁻¹]
    let δ : Fin 2 → ℝ := ![1, 1]
    (pqlWeightMatrix η).PosDef ∧
      (fairPqlHessian A (pqlWeightMatrix η) K ρ a).PosDef ∧
      IsUnit (fairPqlHessian A (pqlWeightMatrix η) K ρ a) ∧
      pqlScore A (pqlWeightMatrix η) (logitDerivDiag η) K y μ δ =
        Aᵀ *ᵥ (y - μ) - K *ᵥ δ := by
  intro η A K ρ a y μ δ
  have hW : (pqlWeightMatrix η).PosDef := pqlWeightMatrix_posDef η
  have hK : K.PosSemidef := Matrix.PosSemidef.diagonal fun j ↦ by
    fin_cases j <;> norm_num
  have hA : Function.Injective A.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j
    fin_cases j <;> dsimp <;> linarith
  have hH : (fairPqlHessian A (pqlWeightMatrix η) K ρ a).PosDef :=
    fairPqlHessian_posDef_of_injective hW hK hA (by norm_num) a
  have hU : IsUnit (fairPqlHessian A (pqlWeightMatrix η) K ρ a) := hH.isUnit
  have hScore :
      pqlScore A (pqlWeightMatrix η) (logitDerivDiag η) K y μ δ =
        Aᵀ *ᵥ (y - μ) - K *ᵥ δ :=
    pqlScore_eq_of_eq_diag A (pqlWeightMatrix_eq_logitDerivDiag η)
      (isUnit_logitDerivDiag η) K y μ δ
  exact ⟨hW, hH, hU, hScore⟩

/- Degenerate `Fin 2 × Fin 2` sharpness example: when `K = 0`, `ρ = 0`, `a = 0`, and `A` has
rank `1` (collinear columns), `fairPqlHessian A (pqlWeightMatrix η) 0 0 0` is not positive
definite (and `0 : Matrix (Fin 2) (Fin 2) ℝ` is not positive definite). -/
example :
    let η : Fin 2 → ℝ := ![0, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    ¬ Function.Injective A.mulVec ∧
      ¬ (fairPqlHessian A (pqlWeightMatrix η) 0 0 0).PosDef ∧
      ¬ IsUnit (fairPqlHessian A (pqlWeightMatrix η) 0 0 0) ∧
      ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  intro η A
  let v : Fin 2 → ℝ := ![1, -1]
  have hv_ne : v ≠ 0 := by
    intro hv
    have h0 := congrFun hv 0
    norm_num [v] at h0
  have hAv : A *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_inj : ¬ Function.Injective A.mulVec := by
    intro hinj
    exact hv_ne (hinj (hAv.trans (Matrix.mulVec_zero A).symm))
  have hHv : fairPqlHessian A (pqlWeightMatrix η) 0 0 0 *ᵥ v = 0 := by
    rw [fairPqlHessian_def, zero_smul, add_zero, add_zero, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hnot_pd : ¬ (fairPqlHessian A (pqlWeightMatrix η) 0 0 0).PosDef := by
    intro hpd
    exact hv_ne (hpd.mulVec_injective (hHv.trans (Matrix.mulVec_zero _).symm))
  have hnot_unit : ¬ IsUnit (fairPqlHessian A (pqlWeightMatrix η) 0 0 0) := by
    intro hunit
    exact hv_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
      (hHv.trans (Matrix.mulVec_zero _).symm))
  have hzero_not_pd : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    intro hpd
    exact hv_ne (hpd.mulVec_injective ((Matrix.zero_mulVec v).trans (Matrix.mulVec_zero 0).symm))
  exact ⟨hnot_inj, hnot_pd, hnot_unit, hzero_not_pd⟩

end LogisticLinkExamples

end PaperLib.Statistics.GeneralizedLinear
