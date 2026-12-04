module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical-Link Generalized Linear Models: Score, Fisher Information, and IRLS

This module develops the analytical and optimization foundations of canonical-link
generalized linear models (GLMs) with twice continuously differentiable log-partition
(cumulant) function $b : \mathbb{R} \to \mathbb{R}$ and positive dispersion parameter
$\varphi > 0$.

## Main definitions

* `PaperLib.Statistics.GeneralizedLinear.CanonicalGLM`: a canonical-link exponential-dispersion
  GLM specified by its $C^2$ log-partition function `logPartition` with nonnegative second
  derivative and positive `dispersion`.
* `CanonicalGLM.meanFn`, `CanonicalGLM.varFn`, `CanonicalGLM.meanVec`,
  `CanonicalGLM.varVec`: the mean function $b'$, variance function $b''$, and their
  coordinatewise vector evaluations.
* `CanonicalGLM.negLogLik`, `CanonicalGLM.scaledNegLogLik`: the unscaled and
  dispersion-scaled negative log-likelihood objectives.
* `CanonicalGLM.negLogLikGrad`, `CanonicalGLM.score`: the negative log-likelihood gradient
  and the dispersion-scaled score vector.
* `CanonicalGLM.fisherInfo`, `CanonicalGLM.scaledFisherInfo`: the unscaled and
  dispersion-scaled Fisher information matrices $X^{\top} W(\beta) X$ and
  $\varphi^{-1} X^{\top} W(\beta) X$.
* `CanonicalGLM.workingWeight`, `CanonicalGLM.workingResponse`, `CanonicalGLM.newtonStep`,
  `CanonicalGLM.irlsStep`, `CanonicalGLM.wlsObjective`: the IRLS weights, working
  response, Newton--Raphson step, IRLS update, and weighted least-squares objective.

## Main results

* `PaperLib.Statistics.GeneralizedLinear.negLogLik_grad_eq_design_residual`: exact Fréchet
  derivative and Euclidean gradient of the canonical-link negative log-likelihood.
* `PaperLib.Statistics.GeneralizedLinear.negLogLik_hessian_eq_fisherInfo_psd`: exact Hessian
  identity (independent of the response vector $y$) and positive semidefiniteness of the
  Fisher information matrix, together with positive definiteness under positive variance
  and full column rank.
* `PaperLib.Statistics.GeneralizedLinear.convexOn_negLogLik`,
  `PaperLib.Statistics.GeneralizedLinear.strictConvexOn_negLogLik`,
  `PaperLib.Statistics.GeneralizedLinear.isMinOn_negLogLik_iff_normalEq`,
  `PaperLib.Statistics.GeneralizedLinear.unique_isMinOn_negLogLik`: global convexity, strict
  convexity, normal-equation characterization of global maximum likelihood estimators, and
  uniqueness.
* `PaperLib.Statistics.GeneralizedLinear.irlsStep_eq_newton_weightedLeastSquares`: equivalence
  of IRLS, Newton--Raphson (with dispersion invariance), and the unique minimizer of the
  weighted least-squares subproblem.
* Non-vacuity and sharpness witnesses for the Gaussian canonical GLM under full-rank and
  rank-deficient $2 \times 2$ designs.

## References

* P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  doi:10.1007/978-1-4899-3242-6.
* J. A. Nelder and R. W. M. Wedderburn, *Generalized Linear Models*, Journal of the Royal
  Statistical Society Series A (1972), doi:10.2307/2344614.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Now Publishers, 2007, doi:10.1561/9781601981851.

All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib.Statistics.GeneralizedLinear

open Matrix
open scoped RCLike RealInnerProductSpace

/-! ### Canonical-link GLM structure and derived functionals -/

/-- A canonical-link exponential-dispersion generalized linear model, specified by a
twice continuously differentiable log-partition (cumulant) function $b : \mathbb{R} \to
\mathbb{R}$ with nonnegative second derivative and a positive dispersion parameter
$\varphi > 0$. -/
@[ext]
structure CanonicalGLM where
  /-- The log-partition (cumulant) function $b : \mathbb{R} \to \mathbb{R}$. -/
  logPartition : ℝ → ℝ
  /-- The dispersion parameter $\varphi > 0$. -/
  dispersion : ℝ
  /-- Positivity of the dispersion parameter. -/
  dispersion_pos : 0 < dispersion
  /-- Twice continuous differentiability of the log-partition function. -/
  contDiff_logPartition : ContDiff ℝ 2 logPartition
  /-- Nonnegativity of the second derivative $b''(\eta) \ge 0$. -/
  secondDeriv_nonneg : ∀ η : ℝ, 0 ≤ deriv (deriv logPartition) η

namespace CanonicalGLM

/-- The dispersion parameter is nonzero. -/
theorem dispersion_ne_zero (m : CanonicalGLM) : m.dispersion ≠ 0 :=
  m.dispersion_pos.ne'

/-- The inverse dispersion parameter $\varphi^{-1}$ is strictly positive. -/
theorem inv_dispersion_pos (m : CanonicalGLM) : 0 < m.dispersion⁻¹ :=
  inv_pos.mpr m.dispersion_pos

/-- The canonical mean function $\mu(\eta) = b'(\eta)$. -/
@[expose] noncomputable def meanFn (m : CanonicalGLM) (η : ℝ) : ℝ :=
  deriv m.logPartition η

/-- Defining equation for `CanonicalGLM.meanFn`. -/
theorem meanFn_def (m : CanonicalGLM) (η : ℝ) :
    m.meanFn η = deriv m.logPartition η :=
  rfl

/-- The canonical variance function $V(\eta) = b''(\eta)$. -/
@[expose] noncomputable def varFn (m : CanonicalGLM) (η : ℝ) : ℝ :=
  deriv (deriv m.logPartition) η

/-- Defining equation for `CanonicalGLM.varFn`. -/
theorem varFn_def (m : CanonicalGLM) (η : ℝ) :
    m.varFn η = deriv (deriv m.logPartition) η :=
  rfl

/-- Coordinatewise application of the mean function to a linear predictor vector $\eta$. -/
@[expose] noncomputable def meanVec {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) : ι → ℝ :=
  fun i ↦ m.meanFn (η i)

/-- Defining equation for `CanonicalGLM.meanVec`. -/
theorem meanVec_def {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) :
    m.meanVec η = fun i ↦ m.meanFn (η i) :=
  rfl

/-- Coordinatewise evaluation of `CanonicalGLM.meanVec`. -/
@[simp]
theorem meanVec_apply {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) (i : ι) :
    m.meanVec η i = m.meanFn (η i) :=
  rfl

/-- Coordinatewise application of the variance function to a linear predictor vector $\eta$. -/
@[expose] noncomputable def varVec {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) : ι → ℝ :=
  fun i ↦ m.varFn (η i)

/-- Defining equation for `CanonicalGLM.varVec`. -/
theorem varVec_def {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) :
    m.varVec η = fun i ↦ m.varFn (η i) :=
  rfl

/-- Coordinatewise evaluation of `CanonicalGLM.varVec`. -/
@[simp]
theorem varVec_apply {ι : Type*} (m : CanonicalGLM) (η : ι → ℝ) (i : ι) :
    m.varVec η i = m.varFn (η i) :=
  rfl

/-- The unscaled canonical-link negative log-likelihood
$\ell(\beta) = \sum_{i} \bigl(b((X\beta)_i) - y_i (X\beta)_i\bigr)$. -/
@[expose] def negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, (m.logPartition ((X *ᵥ β) i) - y i * (X *ᵥ β) i)

/-- Defining equation for `CanonicalGLM.negLogLik`. -/
theorem negLogLik_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.negLogLik X y β = ∑ i : ι, (m.logPartition ((X *ᵥ β) i) - y i * (X *ᵥ β) i) :=
  rfl

/-- The dispersion-scaled canonical-link negative log-likelihood $\varphi^{-1}\ell(\beta)$. -/
@[expose] noncomputable def scaledNegLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  m.dispersion⁻¹ * m.negLogLik X y β

/-- Defining equation for `CanonicalGLM.scaledNegLogLik`. -/
theorem scaledNegLogLik_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.scaledNegLogLik X y β = m.dispersion⁻¹ * m.negLogLik X y β :=
  rfl

/-- The gradient of the unscaled negative log-likelihood:
$\nabla \ell(\beta) = X^{\top}(\mu(X\beta) - y)$. -/
@[expose] noncomputable def negLogLikGrad {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : κ → ℝ :=
  Xᵀ *ᵥ (m.meanVec (X *ᵥ β) - y)

/-- Defining equation for `CanonicalGLM.negLogLikGrad`. -/
theorem negLogLikGrad_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.negLogLikGrad X y β = Xᵀ *ᵥ (m.meanVec (X *ᵥ β) - y) :=
  rfl

/-- The canonical-link score vector
$U(\beta) = \varphi^{-1} X^{\top}(y - \mu(X\beta))$. -/
@[expose] noncomputable def score {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : κ → ℝ :=
  m.dispersion⁻¹ • (Xᵀ *ᵥ (y - m.meanVec (X *ᵥ β)))

/-- Defining equation for `CanonicalGLM.score`. -/
theorem score_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.score X y β = m.dispersion⁻¹ • (Xᵀ *ᵥ (y - m.meanVec (X *ᵥ β))) :=
  rfl

/-- The score vector is the negative dispersion-scaled gradient of the unscaled negative
log-likelihood. -/
theorem score_eq_neg_scaled_negLogLikGrad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.score X y β = -(m.dispersion⁻¹ • m.negLogLikGrad X y β) := by
  rw [score_def, negLogLikGrad_def]
  have hsub : y - m.meanVec (X *ᵥ β) = -(m.meanVec (X *ᵥ β) - y) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hsub, Matrix.mulVec_neg, smul_neg]

/-- The diagonal working-weight matrix $W(\beta) = \mathrm{diag}(V(X\beta))$. -/
@[expose] noncomputable def workingWeight {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (m.varVec (X *ᵥ β))

/-- Defining equation for `CanonicalGLM.workingWeight`. -/
theorem workingWeight_def {ι κ : Type*} [DecidableEq ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    m.workingWeight X β = Matrix.diagonal (m.varVec (X *ᵥ β)) :=
  rfl

/-- Entrywise evaluation of `CanonicalGLM.workingWeight`. -/
@[simp]
theorem workingWeight_apply {ι κ : Type*} [DecidableEq ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (β : κ → ℝ) (i j : ι) :
    m.workingWeight X β i j = if i = j then m.varFn ((X *ᵥ β) i) else 0 := by
  rw [workingWeight_def, Matrix.diagonal_apply, varVec_apply]

/-- The unscaled Fisher information matrix
$\mathcal{I}(\beta) = X^{\top} \mathrm{diag}(V(X\beta)) X$. -/
@[expose] noncomputable def fisherInfo {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  Xᵀ * Matrix.diagonal (m.varVec (X *ᵥ β)) * X

/-- Defining equation for `CanonicalGLM.fisherInfo`. -/
theorem fisherInfo_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    m.fisherInfo X β = Xᵀ * Matrix.diagonal (m.varVec (X *ᵥ β)) * X :=
  rfl

/-- Expressing the Fisher information matrix in terms of `CanonicalGLM.workingWeight`. -/
theorem fisherInfo_eq_transpose_mul_workingWeight_mul {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    m.fisherInfo X β = Xᵀ * m.workingWeight X β * X :=
  rfl

/-- The dispersion-scaled Fisher information matrix $\varphi^{-1} \mathcal{I}(\beta)$. -/
@[expose] noncomputable def scaledFisherInfo {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) : Matrix κ κ ℝ :=
  m.dispersion⁻¹ • m.fisherInfo X β

/-- Defining equation for `CanonicalGLM.scaledFisherInfo`. -/
theorem scaledFisherInfo_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    m.scaledFisherInfo X β = m.dispersion⁻¹ • m.fisherInfo X β :=
  rfl

/-- The IRLS working response vector
$z_i(\beta) = (X\beta)_i + (y_i - \mu((X\beta)_i)) / V((X\beta)_i)$. -/
@[expose] noncomputable def workingResponse {ι κ : Type*} [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ι → ℝ :=
  fun i ↦ (X *ᵥ β) i + (y i - m.meanFn ((X *ᵥ β) i)) / m.varFn ((X *ᵥ β) i)

/-- Defining equation for `CanonicalGLM.workingResponse`. -/
theorem workingResponse_def {ι κ : Type*} [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.workingResponse X y β =
      fun i ↦ (X *ᵥ β) i + (y i - m.meanFn ((X *ᵥ β) i)) / m.varFn ((X *ᵥ β) i) :=
  rfl

/-- Coordinatewise evaluation of `CanonicalGLM.workingResponse`. -/
@[simp]
theorem workingResponse_apply {ι κ : Type*} [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) (i : ι) :
    m.workingResponse X y β i =
      (X *ᵥ β) i + (y i - m.meanFn ((X *ᵥ β) i)) / m.varFn ((X *ᵥ β) i) :=
  rfl

/-- One Newton--Raphson step for minimizing the negative log-likelihood:
$\beta - \mathcal{I}(\beta)^{-1} \nabla \ell(\beta)$. -/
@[expose] noncomputable def newtonStep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : κ → ℝ :=
  β - (m.fisherInfo X β)⁻¹ *ᵥ m.negLogLikGrad X y β

/-- Defining equation for `CanonicalGLM.newtonStep`. -/
theorem newtonStep_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.newtonStep X y β = β - (m.fisherInfo X β)⁻¹ *ᵥ m.negLogLikGrad X y β :=
  rfl

/-- One iteratively reweighted least-squares (IRLS) update:
$(X^{\top} W(\beta) X)^{-1} X^{\top} W(\beta) z(\beta)$. -/
@[expose] noncomputable def irlsStep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : κ → ℝ :=
  (Xᵀ * m.workingWeight X β * X)⁻¹ *ᵥ
    (Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β))

/-- Defining equation for `CanonicalGLM.irlsStep`. -/
theorem irlsStep_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.irlsStep X y β =
      (Xᵀ * m.workingWeight X β * X)⁻¹ *ᵥ
        (Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β)) :=
  rfl

/-- The weighted least-squares objective minimized by the IRLS update at iterate $\beta$:
$\sum_{i} V((X\beta)_i) \bigl(z_i(\beta) - (X\beta_{\mathrm{next}})_i\bigr)^2$. -/
@[expose] noncomputable def wlsObjective {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β βNext : κ → ℝ) : ℝ :=
  ∑ i : ι, m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βNext) i) ^ 2

/-- Defining equation for `CanonicalGLM.wlsObjective`. -/
theorem wlsObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β βNext : κ → ℝ) :
    m.wlsObjective X y β βNext =
      ∑ i : ι, m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βNext) i) ^ 2 :=
  rfl

end CanonicalGLM

/-! ### Regularity and convexity of the log-partition function -/

/-- The log-partition function is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_logPartition (m : CanonicalGLM) :
    Differentiable ℝ m.logPartition :=
  m.contDiff_logPartition.differentiable (by norm_num)

/-- The derivative of the log-partition function at $\eta$ is `m.meanFn η`. -/
theorem hasDerivAt_logPartition (m : CanonicalGLM) (η : ℝ) :
    HasDerivAt m.logPartition (m.meanFn η) η := by
  rw [CanonicalGLM.meanFn_def]
  exact (differentiable_logPartition m η).hasDerivAt

/-- The mean function $b'$ is continuously differentiable of order $1$. -/
theorem contDiff_meanFn (m : CanonicalGLM) : ContDiff ℝ 1 m.meanFn := by
  have h : m.meanFn = deriv m.logPartition := funext m.meanFn_def
  rw [h]
  have h2 : ContDiff ℝ (1 + 1 : ℕ) m.logPartition := by
    simpa using m.contDiff_logPartition
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- The mean function $b'$ is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_meanFn (m : CanonicalGLM) : Differentiable ℝ m.meanFn :=
  (contDiff_meanFn m).differentiable (by norm_num)

/-- The derivative of the mean function at $\eta$ is `m.varFn η`. -/
theorem hasDerivAt_meanFn (m : CanonicalGLM) (η : ℝ) :
    HasDerivAt m.meanFn (m.varFn η) η := by
  have h : m.meanFn = deriv m.logPartition := funext m.meanFn_def
  rw [CanonicalGLM.varFn_def, ← h]
  exact ((differentiable_meanFn m) η).hasDerivAt

/-- The log-partition function is continuous on $\mathbb{R}$. -/
theorem continuous_logPartition (m : CanonicalGLM) : Continuous m.logPartition :=
  (differentiable_logPartition m).continuous

/-- The mean function is continuous on $\mathbb{R}$. -/
theorem continuous_meanFn (m : CanonicalGLM) : Continuous m.meanFn :=
  (differentiable_meanFn m).continuous

/-- The variance function $b''$ is continuous on $\mathbb{R}$. -/
theorem continuous_varFn (m : CanonicalGLM) : Continuous m.varFn := by
  have h1 : m.meanFn = deriv m.logPartition := funext m.meanFn_def
  have h2 : m.varFn = deriv m.meanFn := by
    ext η
    rw [CanonicalGLM.varFn_def, h1]
  rw [h2]
  have hcd : ContDiff ℝ (0 + 1 : WithTop ℕ∞) m.meanFn := by
    simpa using contDiff_meanFn m
  exact (contDiff_succ_iff_deriv.mp hcd).2.2.continuous

/-- The variance function is everywhere nonnegative. -/
theorem varFn_nonneg (m : CanonicalGLM) (η : ℝ) : 0 ≤ m.varFn η :=
  m.secondDeriv_nonneg η

/-- The mean function is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_meanFn (m : CanonicalGLM) : Monotone m.meanFn := by
  refine monotone_of_deriv_nonneg (differentiable_meanFn m) fun η ↦ ?_
  rw [(hasDerivAt_meanFn m η).deriv]
  exact varFn_nonneg m η

/-- The log-partition function is globally convex on $\mathbb{R}$. -/
theorem convexOn_logPartition (m : CanonicalGLM) : ConvexOn ℝ Set.univ m.logPartition := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_logPartition m) ?_
  have h : deriv m.logPartition = m.meanFn := (funext m.meanFn_def).symm
  rw [h]
  exact monotone_meanFn m

/-- If the variance function is everywhere strictly positive, then the mean function is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_meanFn (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η) :
    StrictMono m.meanFn := by
  refine strictMono_of_deriv_pos fun η ↦ ?_
  rw [(hasDerivAt_meanFn m η).deriv]
  exact hvar η

/-- If the variance function is everywhere strictly positive, then the log-partition
function is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_logPartition (m : CanonicalGLM) (hvar : ∀ η : ℝ, 0 < m.varFn η) :
    StrictConvexOn ℝ Set.univ m.logPartition := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_logPartition m) ?_
  have h : deriv m.logPartition = m.meanFn := (funext m.meanFn_def).symm
  rw [h]
  exact strictMono_meanFn m hvar

/-! ### Exact Fréchet derivative and gradient of the negative log-likelihood -/

private noncomputable def linPredCLM {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ)
    (i : ι) : (κ → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β ↦ (X *ᵥ β) i
      map_add' := fun β₁ β₂ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c β ↦ by simp [Matrix.mulVec_smul] }

private theorem linPredCLM_apply {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ)
    (i : ι) (β : κ → ℝ) :
    linPredCLM X i β = (X *ᵥ β) i :=
  rfl

private noncomputable def dotCLM {κ : Type*} [Fintype κ] (v : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ v ⬝ᵥ h
      map_add' := fun h₁ h₂ ↦ dotProduct_add v h₁ h₂
      map_smul' := fun c h ↦ by simp [dotProduct_smul] }

private theorem dotCLM_apply {κ : Type*} [Fintype κ] (v h : κ → ℝ) :
    dotCLM v h = v ⬝ᵥ h :=
  rfl

private theorem hasFDerivAt_negLogLik_summand {ι κ : Type*} [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) (i : ι) :
    HasFDerivAt (fun w : κ → ℝ ↦ m.logPartition ((X *ᵥ w) i) - y i * (X *ᵥ w) i)
      ((m.meanFn ((X *ᵥ β) i) - y i) • linPredCLM X i) β := by
  have hlin : HasFDerivAt (fun w : κ → ℝ ↦ (X *ᵥ w) i) (linPredCLM X i) β :=
    (linPredCLM X i).hasFDerivAt
  have hcomp :
      HasFDerivAt (fun w : κ → ℝ ↦ m.logPartition ((X *ᵥ w) i))
        (m.meanFn ((X *ᵥ β) i) • linPredCLM X i) β :=
    (hasDerivAt_logPartition m ((X *ᵥ β) i)).comp_hasFDerivAt β hlin
  have hy :
      HasFDerivAt (fun w : κ → ℝ ↦ y i * (X *ᵥ w) i) (y i • linPredCLM X i) β :=
    hlin.const_mul (y i)
  exact (hcomp.sub hy).congr_fderiv (by ext v; simp [sub_mul])

/-- Exact Fréchet derivative of `m.negLogLik X y` on `κ → ℝ` directly, given by the
inner-product linear functional `h ↦ m.negLogLikGrad X y β ⬝ᵥ h`. -/
theorem hasFDerivAt_negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    HasFDerivAt (m.negLogLik X y)
      (LinearMap.toContinuousLinearMap
        (dotProductBilin (R := ℝ) (S := ℝ) (m.negLogLikGrad X y β))) β := by
  have hsum :
      HasFDerivAt (fun w : κ → ℝ ↦ ∑ i : ι, (m.logPartition ((X *ᵥ w) i) - y i * (X *ᵥ w) i))
        (∑ i : ι, (m.meanFn ((X *ᵥ β) i) - y i) • linPredCLM X i) β :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_negLogLik_summand m X y β i
  have hderiv :
      LinearMap.toContinuousLinearMap
          (dotProductBilin (R := ℝ) (S := ℝ) (m.negLogLikGrad X y β)) =
        ∑ i : ι, (m.meanFn ((X *ᵥ β) i) - y i) • linPredCLM X i := by
    ext h
    simp only [LinearMap.coe_toContinuousLinearMap', FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      linPredCLM_apply]
    change m.negLogLikGrad X y β ⬝ᵥ h = _
    rw [CanonicalGLM.negLogLikGrad_def, Matrix.mulVec_transpose]
    calc
      ((m.meanVec (X *ᵥ β) - y) ᵥ* X) ⬝ᵥ h
          = (m.meanVec (X *ᵥ β) - y) ⬝ᵥ (X *ᵥ h) := (Matrix.dotProduct_mulVec _ X h).symm
      _ = ∑ i : ι, (m.meanFn ((X *ᵥ β) i) - y i) * (X *ᵥ h) i := by
          simp [dotProduct]
  rw [hderiv]
  exact hsum

/-- Exact Fréchet derivative of the canonical-link negative log-likelihood on
`EuclideanSpace ℝ κ`, expressed via `innerSL ℝ` and the design-residual vector
$X^{\top}(\mu(X\beta) - y)$. -/
theorem negLogLik_grad_eq_design_residual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ m.negLogLik X y w.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (Xᵀ *ᵥ (m.meanVec (X *ᵥ β.ofLp) - y)))) β := by
  let e : EuclideanSpace ℝ κ →L[ℝ] (κ → ℝ) :=
    (EuclideanSpace.equiv κ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp :
      HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ m.negLogLik X y (e w))
        ((LinearMap.toContinuousLinearMap
          (dotProductBilin (R := ℝ) (S := ℝ) (m.negLogLikGrad X y (e β)))).comp e) β :=
    (hasFDerivAt_negLogLik m X y (e β)).comp β e.hasFDerivAt
  have hderiv :
      innerSL ℝ (WithLp.toLp 2 (Xᵀ *ᵥ (m.meanVec (X *ᵥ β.ofLp) - y))) =
        (LinearMap.toContinuousLinearMap
          (dotProductBilin (R := ℝ) (S := ℝ) (m.negLogLikGrad X y (e β)))).comp e := by
    ext h
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    change ⟪WithLp.toLp 2 (Xᵀ *ᵥ (m.meanVec (X *ᵥ β.ofLp) - y)), h⟫ =
      m.negLogLikGrad X y β.ofLp ⬝ᵥ h.ofLp
    rw [CanonicalGLM.negLogLikGrad_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hderiv]
  exact hcomp

/-- The Euclidean gradient of the canonical-link negative log-likelihood equals
$X^{\top}(\mu(X\beta) - y)$. -/
theorem gradient_negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : EuclideanSpace ℝ κ) :
    gradient (fun w : EuclideanSpace ℝ κ ↦ m.negLogLik X y w.ofLp) β =
      WithLp.toLp 2 (Xᵀ *ᵥ (m.meanVec (X *ᵥ β.ofLp) - y)) := by
  have hgrad :
      HasGradientAt (fun w : EuclideanSpace ℝ κ ↦ m.negLogLik X y w.ofLp)
        (WithLp.toLp 2 (Xᵀ *ᵥ (m.meanVec (X *ᵥ β.ofLp) - y))) β := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact negLogLik_grad_eq_design_residual m X y β
  exact hgrad.gradient

/-- Exact Fréchet derivative of the dispersion-scaled negative log-likelihood on
`EuclideanSpace ℝ κ`, identifying it with the negative score vector. -/
theorem hasFDerivAt_scaledNegLogLik {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ m.scaledNegLogLik X y w.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (-m.score X y β.ofLp))) β := by
  have hfn :
      (fun w : EuclideanSpace ℝ κ ↦ m.scaledNegLogLik X y w.ofLp) =
        fun w : EuclideanSpace ℝ κ ↦ m.dispersion⁻¹ * m.negLogLik X y w.ofLp := by
    ext w
    exact CanonicalGLM.scaledNegLogLik_def m X y w.ofLp
  rw [hfn]
  have h1 := (negLogLik_grad_eq_design_residual m X y β).const_mul m.dispersion⁻¹
  convert h1 using 1
  ext h
  simp only [innerSL_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [CanonicalGLM.score_eq_neg_scaled_negLogLikGrad, neg_neg, CanonicalGLM.negLogLikGrad_def]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_smul, smul_eq_mul]

/-- The Euclidean gradient of the dispersion-scaled negative log-likelihood equals the
negative score vector. -/
theorem gradient_scaledNegLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : EuclideanSpace ℝ κ) :
    gradient (fun w : EuclideanSpace ℝ κ ↦ m.scaledNegLogLik X y w.ofLp) β =
      WithLp.toLp 2 (-m.score X y β.ofLp) := by
  have hgrad :
      HasGradientAt (fun w : EuclideanSpace ℝ κ ↦ m.scaledNegLogLik X y w.ofLp)
        (WithLp.toLp 2 (-m.score X y β.ofLp)) β := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hasFDerivAt_scaledNegLogLik m X y β
  exact hgrad.gradient

/-! ### Exact Hessian, Fisher information, and positive (semi)definiteness -/

/-- Quadratic form of the Fisher information matrix:
$v^{\top} \mathcal{I}(\beta) v = \sum_i V((X\beta)_i) (Xv)_i^2$. -/
theorem dotProduct_fisherInfo_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β v : κ → ℝ) :
    v ⬝ᵥ (m.fisherInfo X β *ᵥ v) = ∑ i : ι, m.varFn ((X *ᵥ β) i) * (X *ᵥ v) i ^ 2 := by
  rw [CanonicalGLM.fisherInfo_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, CanonicalGLM.varVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Fisher information matrix is symmetric. -/
theorem fisherInfo_isSymm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (m.fisherInfo X β).IsSymm := by
  rw [Matrix.IsSymm, CanonicalGLM.fisherInfo_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- The Fisher information matrix is positive semidefinite for every design matrix $X$
and parameter vector $\beta$. -/
theorem fisherInfo_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (m.fisherInfo X β).PosSemidef := by
  have hdiag : (Matrix.diagonal (m.varVec (X *ᵥ β))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ varFn_nonneg m ((X *ᵥ β) i)
  have h := hdiag.conjTranspose_mul_mul_same X
  simpa [CanonicalGLM.fisherInfo_def, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Exact Fréchet derivative of `m.negLogLikGrad X y` on `κ → ℝ`: the Hessian of the
canonical-link negative log-likelihood equals the Fisher information matrix
`m.fisherInfo X β` and does not depend on the response vector `y`. -/
theorem hasFDerivAt_negLogLikGrad {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    HasFDerivAt (m.negLogLikGrad X y)
      (Matrix.toLin' (m.fisherInfo X β)).toContinuousLinearMap β := by
  rw [hasFDerivAt_pi']
  intro k
  have hcoord :
      (fun w : κ → ℝ ↦ m.negLogLikGrad X y w k) =
        fun w : κ → ℝ ↦ ∑ i : ι, X i k * (m.meanFn ((X *ᵥ w) i) - y i) := by
    ext w
    simp [CanonicalGLM.negLogLikGrad_def, Matrix.mulVec, dotProduct]
  rw [hcoord]
  have hterm : ∀ i : ι,
      HasFDerivAt (fun w : κ → ℝ ↦ X i k * (m.meanFn ((X *ᵥ w) i) - y i))
        ((X i k * m.varFn ((X *ᵥ β) i)) • linPredCLM X i) β := by
    intro i
    have hlin : HasFDerivAt (fun w : κ → ℝ ↦ (X *ᵥ w) i) (linPredCLM X i) β :=
      (linPredCLM X i).hasFDerivAt
    have hmean :
        HasFDerivAt (fun w : κ → ℝ ↦ m.meanFn ((X *ᵥ w) i))
          (m.varFn ((X *ᵥ β) i) • linPredCLM X i) β :=
      (hasDerivAt_meanFn m ((X *ᵥ β) i)).comp_hasFDerivAt β hlin
    have hsub := hmean.sub_const (y i)
    rw [mul_smul]
    exact hsub.const_mul (X i k)
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hderiv :
      (ContinuousLinearMap.proj (R := ℝ) k).comp
          (Matrix.toLin' (m.fisherInfo X β)).toContinuousLinearMap =
        ∑ i : ι, (X i k * m.varFn ((X *ᵥ β) i)) • linPredCLM X i := by
    ext h
    simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, linPredCLM_apply]
    rw [CanonicalGLM.fisherInfo_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.mulVec_diagonal, CanonicalGLM.varVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hderiv]
  exact hsum

/-- Exact Fréchet derivative of the negative log-likelihood gradient on
`EuclideanSpace ℝ κ`, given by the Fisher information matrix conjugated by
`EuclideanSpace.equiv κ ℝ`. -/
theorem hasFDerivAt_negLogLikGrad_euclidean {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : EuclideanSpace ℝ κ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ κ ↦ WithLp.toLp 2 (m.negLogLikGrad X y w.ofLp))
      ((EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.toLin' (m.fisherInfo X β.ofLp)).toContinuousLinearMap.comp
          (EuclideanSpace.equiv κ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)) β := by
  let e : EuclideanSpace ℝ κ →L[ℝ] (κ → ℝ) :=
    (EuclideanSpace.equiv κ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let eInv : (κ → ℝ) →L[ℝ] EuclideanSpace ℝ κ :=
    (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 := (hasFDerivAt_negLogLikGrad m X y (e β)).comp β e.hasFDerivAt
  exact eInv.hasFDerivAt.comp β h1

/-- Headline Hessian--Fisher theorem: the exact Fréchet derivative of the negative
log-likelihood gradient equals the Fisher information matrix (independently of $y$), and
the Fisher information matrix is positive semidefinite. -/
theorem negLogLik_hessian_eq_fisherInfo_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    HasFDerivAt (m.negLogLikGrad X y)
      (Matrix.toLin' (m.fisherInfo X β)).toContinuousLinearMap β ∧
      (m.fisherInfo X β).PosSemidef :=
  ⟨hasFDerivAt_negLogLikGrad m X y β, fisherInfo_posSemidef m X β⟩

/-- Under strictly positive variance at $X\beta$ and full column rank of $X$, the Fisher
information matrix is positive definite. -/
theorem fisherInfo_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (hvar : ∀ i : ι, 0 < m.varFn ((X *ᵥ β) i)) (hX : Function.Injective X.mulVec) :
    (m.fisherInfo X β).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact fisherInfo_isSymm m X β
  · have hpos : 0 < v ⬝ᵥ (m.fisherInfo X β *ᵥ v) := by
      rw [dotProduct_fisherInfo_mulVec]
      have hXv : X *ᵥ v ≠ 0 := by
        intro h0
        exact hv (hX (by simpa using h0))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (X *ᵥ v) i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hXv (funext h)
      have hterm_pos : 0 < m.varFn ((X *ᵥ β) i₀) * (X *ᵥ v) i₀ ^ 2 :=
        mul_pos (hvar i₀) (sq_pos_of_ne_zero hi₀)
      have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
          0 ≤ m.varFn ((X *ᵥ β) i) * (X *ᵥ v) i ^ 2 := fun i _ ↦
        mul_nonneg (hvar i).le (sq_nonneg _)
      exact Finset.sum_pos' hterm_nonneg ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    simpa [star_trivial] using hpos

/-- A positive definite Fisher information matrix has unit determinant. -/
theorem isUnit_det_fisherInfo_of_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (hpd : (m.fisherInfo X β).PosDef) :
    IsUnit (m.fisherInfo X β).det :=
  isUnit_iff_ne_zero.mpr hpd.det_pos.ne'

/-- Under strictly positive variance at $X\beta$ and full column rank of $X$, the Fisher
information matrix has unit determinant. -/
theorem isUnit_det_fisherInfo {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (hvar : ∀ i : ι, 0 < m.varFn ((X *ᵥ β) i)) (hX : Function.Injective X.mulVec) :
    IsUnit (m.fisherInfo X β).det :=
  isUnit_det_fisherInfo_of_posDef m X β (fisherInfo_posDef m X β hvar hX)

/-- The dispersion-scaled Fisher information matrix is positive semidefinite. -/
theorem scaledFisherInfo_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (m.scaledFisherInfo X β).PosSemidef :=
  (fisherInfo_posSemidef m X β).smul m.inv_dispersion_pos.le

/-- Under strictly positive variance at $X\beta$ and full column rank of $X$, the
dispersion-scaled Fisher information matrix is positive definite. -/
theorem scaledFisherInfo_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (hvar : ∀ i : ι, 0 < m.varFn ((X *ᵥ β) i)) (hX : Function.Injective X.mulVec) :
    (m.scaledFisherInfo X β).PosDef :=
  (fisherInfo_posDef m X β hvar hX).smul m.inv_dispersion_pos

/-! ### Convexity, strict convexity, normal equations, and uniqueness of the MLE -/

/-- The canonical-link negative log-likelihood is globally convex on $\mathbb{R}^{\kappa}$. -/
theorem convexOn_negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ConvexOn ℝ Set.univ (m.negLogLik X y) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [CanonicalGLM.negLogLik_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : (X *ᵥ (a • β₁ + b • β₂)) i = a * (X *ᵥ β₁) i + b * (X *ᵥ β₂) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hconv := (convexOn_logPartition m).2 (Set.mem_univ ((X *ᵥ β₁) i))
    (Set.mem_univ ((X *ᵥ β₂) i)) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hlin]
  linarith

/-- Under strictly positive variance everywhere and full column rank of $X$, the
canonical-link negative log-likelihood is strictly convex on $\mathbb{R}^{\kappa}$. -/
theorem strictConvexOn_negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (hX : Function.Injective X.mulVec) :
    StrictConvexOn ℝ Set.univ (m.negLogLik X y) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [CanonicalGLM.negLogLik_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hXne : X *ᵥ β₁ ≠ X *ᵥ β₂ := fun h ↦ hne (hX h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, (X *ᵥ β₁) i₀ ≠ (X *ᵥ β₂) i₀ := by
    by_contra h
    push Not at h
    exact hXne (funext h)
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      m.logPartition ((X *ᵥ (a • β₁ + b • β₂)) i) - y i * (X *ᵥ (a • β₁ + b • β₂)) i ≤
        a * (m.logPartition ((X *ᵥ β₁) i) - y i * (X *ᵥ β₁) i) +
          b * (m.logPartition ((X *ᵥ β₂) i) - y i * (X *ᵥ β₂) i) := by
    intro i _
    have hlin : (X *ᵥ (a • β₁ + b • β₂)) i = a * (X *ᵥ β₁) i + b * (X *ᵥ β₂) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hconv := (convexOn_logPartition m).2 (Set.mem_univ ((X *ᵥ β₁) i))
      (Set.mem_univ ((X *ᵥ β₂) i)) ha.le hb.le hab
    simp only [smul_eq_mul] at hconv
    rw [hlin]
    linarith
  have hlt :
      m.logPartition ((X *ᵥ (a • β₁ + b • β₂)) i₀) - y i₀ * (X *ᵥ (a • β₁ + b • β₂)) i₀ <
        a * (m.logPartition ((X *ᵥ β₁) i₀) - y i₀ * (X *ᵥ β₁) i₀) +
          b * (m.logPartition ((X *ᵥ β₂) i₀) - y i₀ * (X *ᵥ β₂) i₀) := by
    have hlin : (X *ᵥ (a • β₁ + b • β₂)) i₀ = a * (X *ᵥ β₁) i₀ + b * (X *ᵥ β₂) i₀ := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hsc := (strictConvexOn_logPartition m hvar).2 (Set.mem_univ ((X *ᵥ β₁) i₀))
      (Set.mem_univ ((X *ᵥ β₂) i₀)) hi₀ ha hb hab
    simp only [smul_eq_mul] at hsc
    rw [hlin]
    linarith
  exact Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩

private theorem hasDerivAt_negLogLik_line {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β v : κ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ m.negLogLik X y (β + t • v))
      (m.negLogLikGrad X y β ⬝ᵥ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ β + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add β
  have hfd := hasFDerivAt_negLogLik m X y (β + (0 : ℝ) • v)
  have hcomp := hfd.comp_hasDerivAt 0 hline
  rw [zero_smul, add_zero] at hcomp
  exact hcomp

private theorem negLogLikGrad_eq_zero_iff_normalEq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    m.negLogLikGrad X y β = 0 ↔ Xᵀ *ᵥ m.meanVec (X *ᵥ β) = Xᵀ *ᵥ y := by
  rw [CanonicalGLM.negLogLikGrad_def, Matrix.mulVec_sub, sub_eq_zero]

/-- First-order optimality characterization of global maximum likelihood estimators:
`βHat` minimizes `m.negLogLik X y` globally if and only if it satisfies the canonical-link
normal equations $X^{\top} \mu(X\hat{\beta}) = X^{\top} y$. -/
theorem isMinOn_negLogLik_iff_normalEq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat : κ → ℝ) :
    IsMinOn (m.negLogLik X y) Set.univ βHat ↔ Xᵀ *ᵥ m.meanVec (X *ᵥ βHat) = Xᵀ *ᵥ y := by
  rw [← negLogLikGrad_eq_zero_iff_normalEq]
  constructor
  · intro hmin
    have hdot : ∀ v : κ → ℝ, m.negLogLikGrad X y βHat ⬝ᵥ v = 0 := by
      intro v
      have hloc : IsLocalMin (fun t : ℝ ↦ m.negLogLik X y (βHat + t • v)) 0 := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        simpa [zero_smul, add_zero] using hmin (Set.mem_univ (βHat + t • v))
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_negLogLik_line m X y βHat v)
    have hself := hdot (m.negLogLikGrad X y βHat)
    ext k
    have hsq : ∑ j : κ, (m.negLogLikGrad X y βHat j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hself
    have hk : (m.negLogLikGrad X y βHat k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · intro hgrad β _
    let φ : ℝ → ℝ := fun t ↦ m.negLogLik X y (βHat + t • (β - βHat))
    have hconv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      have haff :
          βHat + (a * t₁ + b * t₂) • (β - βHat) =
            a • (βHat + t₁ • (β - βHat)) + b • (βHat + t₂ • (β - βHat)) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc
          βHat j + (a * t₁ + b * t₂) * (β j - βHat j)
              = (a + b) * βHat j + (a * t₁ + b * t₂) * (β j - βHat j) := by rw [hab, one_mul]
          _ = a * (βHat j + t₁ * (β j - βHat j)) + b * (βHat j + t₂ * (β j - βHat j)) := by
              ring
      have h := (convexOn_negLogLik m X y).2 (Set.mem_univ (βHat + t₁ • (β - βHat)))
        (Set.mem_univ (βHat + t₂ • (β - βHat))) ha hb hab
      simpa [φ, haff, smul_eq_mul] using h
    have hd : HasDerivAt φ 0 0 := by
      have h := hasDerivAt_negLogLik_line m X y βHat (β - βHat)
      simpa [φ, hgrad] using h
    have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one hd
    simp only [slope_def_field, sub_zero, div_one, φ, one_smul, zero_smul, add_zero,
      add_sub_cancel] at hslope
    exact sub_nonneg.mp hslope

/-- Uniqueness of the global maximum likelihood estimator under strictly positive variance
and full column rank of $X$. -/
theorem unique_isMinOn_negLogLik {ι κ : Type*} [Fintype ι] [Fintype κ] (m : CanonicalGLM)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (hX : Function.Injective X.mulVec) {β₁ β₂ : κ → ℝ}
    (h₁ : IsMinOn (m.negLogLik X y) Set.univ β₁)
    (h₂ : IsMinOn (m.negLogLik X y) Set.univ β₂) :
    β₁ = β₂ := by
  by_contra hne
  have hsc := (strictConvexOn_negLogLik m X y hvar hX).2 (Set.mem_univ β₁)
    (Set.mem_univ β₂) hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have heq : m.negLogLik X y β₁ = m.negLogLik X y β₂ :=
    le_antisymm (h₁ (Set.mem_univ β₂)) (h₂ (Set.mem_univ β₁))
  have hle : m.negLogLik X y β₁ ≤ m.negLogLik X y ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) :=
    h₁ (Set.mem_univ _)
  simp only [smul_eq_mul] at hsc
  linarith

/-- Global minimizers of the dispersion-scaled and unscaled negative log-likelihoods
coincide. -/
theorem isMinOn_scaledNegLogLik_iff_isMinOn_negLogLik {ι κ : Type*} [Fintype ι]
    [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (βHat : κ → ℝ) :
    IsMinOn (m.scaledNegLogLik X y) Set.univ βHat ↔ IsMinOn (m.negLogLik X y) Set.univ βHat := by
  simp only [isMinOn_iff, Set.mem_univ, true_implies, CanonicalGLM.scaledNegLogLik_def]
  constructor
  · intro h β
    exact (mul_le_mul_iff_right₀ m.inv_dispersion_pos).mp (h β)
  · intro h β
    exact (mul_le_mul_iff_right₀ m.inv_dispersion_pos).mpr (h β)

/-! ### IRLS, Newton--Raphson, dispersion invariance, and weighted least squares -/

/-- Fundamental weighted-working-response identity: when $V((X\beta)_i) \ne 0$ for all $i$,
$W(\beta) z(\beta) = W(\beta) X \beta + (y - \mu(X\beta))$. -/
theorem workingWeight_mulVec_workingResponse {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ)
    (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0) :
    m.workingWeight X β *ᵥ m.workingResponse X y β =
      m.workingWeight X β *ᵥ (X *ᵥ β) + (y - m.meanVec (X *ᵥ β)) := by
  ext i
  simp only [CanonicalGLM.workingWeight_def, Matrix.mulVec_diagonal,
    CanonicalGLM.varVec_apply, CanonicalGLM.workingResponse_apply, Pi.add_apply,
    Pi.sub_apply, CanonicalGLM.meanVec_apply]
  have hv := hvar i
  field_simp [hv]

/-- Projected working-response identity:
$X^{\top} W(\beta) z(\beta) = \mathcal{I}(\beta) \beta - \nabla \ell(\beta)$. -/
theorem transpose_mulVec_workingWeight_workingResponse {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0) :
    Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β) =
      m.fisherInfo X β *ᵥ β - m.negLogLikGrad X y β := by
  rw [workingWeight_mulVec_workingResponse m X y β hvar, Matrix.mulVec_add]
  have h1 : Xᵀ *ᵥ (m.workingWeight X β *ᵥ (X *ᵥ β)) = m.fisherInfo X β *ᵥ β := by
    rw [CanonicalGLM.fisherInfo_eq_transpose_mul_workingWeight_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have h2 : Xᵀ *ᵥ (y - m.meanVec (X *ᵥ β)) = -m.negLogLikGrad X y β := by
    rw [CanonicalGLM.negLogLikGrad_def, ← Matrix.mulVec_neg]
    congr 1
    ext i
    simp
  rw [h1, h2, sub_eq_add_neg]

/-- Linear-system equivalence between the IRLS normal equations and the Newton--Raphson
step equation, valid without assuming invertibility or positive definiteness of the
Fisher information matrix. -/
theorem irls_linearSystem_iff_newton_linearSystem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β βNext : κ → ℝ)
    (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0) :
    m.fisherInfo X β *ᵥ βNext = Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β) ↔
      m.fisherInfo X β *ᵥ (βNext - β) = -m.negLogLikGrad X y β := by
  rw [transpose_mulVec_workingWeight_workingResponse m X y β hvar, Matrix.mulVec_sub]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      m.fisherInfo X β *ᵥ βNext
          = m.fisherInfo X β *ᵥ βNext - m.fisherInfo X β *ᵥ β + m.fisherInfo X β *ᵥ β := by
              abel
      _ = -m.negLogLikGrad X y β + m.fisherInfo X β *ᵥ β := by rw [h]
      _ = m.fisherInfo X β *ᵥ β - m.negLogLikGrad X y β := by abel

/-- Algebraic equivalence of IRLS and Newton--Raphson under nonsingularity of the Fisher
information matrix. -/
theorem irlsStep_eq_newtonStep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ)
    (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0) (hdet : IsUnit (m.fisherInfo X β).det) :
    m.irlsStep X y β = m.newtonStep X y β := by
  rw [CanonicalGLM.irlsStep_def, CanonicalGLM.newtonStep_def,
    ← CanonicalGLM.fisherInfo_eq_transpose_mul_workingWeight_mul,
    transpose_mulVec_workingWeight_workingResponse m X y β hvar, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Dispersion invariance of the Newton--Raphson step: using the dispersion-scaled Fisher
information matrix and score vector produces the exact same step as the unscaled form. -/
theorem newtonStep_eq_scaled {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ)
    (hdet : IsUnit (m.fisherInfo X β).det) :
    m.newtonStep X y β = β + (m.scaledFisherInfo X β)⁻¹ *ᵥ m.score X y β := by
  have hinv : (m.scaledFisherInfo X β)⁻¹ = m.dispersion • (m.fisherInfo X β)⁻¹ := by
    have hmul :
        (m.dispersion • (m.fisherInfo X β)⁻¹) * m.scaledFisherInfo X β = 1 := by
      rw [CanonicalGLM.scaledFisherInfo_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ m.dispersion_ne_zero, one_smul, Matrix.nonsing_inv_mul _ hdet]
    exact Matrix.inv_eq_left_inv hmul
  rw [CanonicalGLM.newtonStep_def, hinv, CanonicalGLM.score_eq_neg_scaled_negLogLikGrad,
    Matrix.mulVec_neg, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ m.dispersion_ne_zero, one_smul, sub_eq_add_neg]

/-- Exact quadratic expansion of `m.wlsObjective X y β` around any solution `βStar` of the
IRLS normal equations. -/
theorem wlsObjective_eq_add_quad_of_normalEq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β βStar βNext : κ → ℝ)
    (hsol : m.fisherInfo X β *ᵥ βStar =
      Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β)) :
    m.wlsObjective X y β βNext =
      m.wlsObjective X y β βStar +
        (βNext - βStar) ⬝ᵥ (m.fisherInfo X β *ᵥ (βNext - βStar)) := by
  set d : κ → ℝ := βNext - βStar
  have hquad := dotProduct_fisherInfo_mulVec m X β d
  have hcross :
      ∑ i : ι, m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βStar) i) *
        (X *ᵥ d) i = 0 := by
    have h1 :
        ∑ i : ι, m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βStar) i) *
          (X *ᵥ d) i =
          (m.workingWeight X β *ᵥ (m.workingResponse X y β - X *ᵥ βStar)) ⬝ᵥ (X *ᵥ d) := by
      simp only [CanonicalGLM.workingWeight_def, Matrix.mulVec_diagonal,
        CanonicalGLM.varVec_apply, Pi.sub_apply, dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub]
    have h2 :
        Xᵀ *ᵥ (m.workingWeight X β *ᵥ m.workingResponse X y β -
          m.workingWeight X β *ᵥ (X *ᵥ βStar)) = 0 := by
      rw [Matrix.mulVec_sub]
      have h3 : Xᵀ *ᵥ (m.workingWeight X β *ᵥ (X *ᵥ βStar)) = m.fisherInfo X β *ᵥ βStar := by
        rw [CanonicalGLM.fisherInfo_eq_transpose_mul_workingWeight_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [h3, hsol, sub_self]
    rw [h2, zero_dotProduct]
  rw [hquad, CanonicalGLM.wlsObjective_def, CanonicalGLM.wlsObjective_def,
    ← Finset.sum_add_distrib]
  have hsplit :
      ∑ i : ι, m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βNext) i) ^ 2 =
        ∑ i : ι,
          (m.varFn ((X *ᵥ β) i) * (m.workingResponse X y β i - (X *ᵥ βStar) i) ^ 2 +
            m.varFn ((X *ᵥ β) i) * (X *ᵥ d) i ^ 2) -
        2 * ∑ i : ι, m.varFn ((X *ᵥ β) i) *
          (m.workingResponse X y β i - (X *ᵥ βStar) i) * (X *ᵥ d) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXd : (X *ᵥ βNext) i = (X *ᵥ βStar) i + (X *ᵥ d) i := by
      have : βNext = βStar + d := by simp [d]
      rw [this, Matrix.mulVec_add, Pi.add_apply]
    rw [hXd]
    ring
  rw [hsplit, hcross, mul_zero, sub_zero]

/-- Exact quadratic expansion of `m.wlsObjective X y β` around `m.irlsStep X y β` under
nonsingularity of the Fisher information matrix. -/
theorem wlsObjective_eq_irlsStep_add_quad {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β βNext : κ → ℝ) (hdet : IsUnit (m.fisherInfo X β).det) :
    m.wlsObjective X y β βNext =
      m.wlsObjective X y β (m.irlsStep X y β) +
        (βNext - m.irlsStep X y β) ⬝ᵥ
          (m.fisherInfo X β *ᵥ (βNext - m.irlsStep X y β)) := by
  refine wlsObjective_eq_add_quad_of_normalEq m X y β (m.irlsStep X y β) βNext ?_
  rw [CanonicalGLM.irlsStep_def, ← CanonicalGLM.fisherInfo_eq_transpose_mul_workingWeight_mul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Headline IRLS--Newton--WLS theorem: when the variance vector at $X\beta$ is nonzero
and the Fisher information matrix is positive definite, the IRLS update equals the
Newton--Raphson step and is the unique global minimizer of the weighted least-squares
subproblem `m.wlsObjective X y β`. -/
theorem irlsStep_eq_newton_weightedLeastSquares {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0)
    (hpd : (m.fisherInfo X β).PosDef) :
    m.irlsStep X y β = m.newtonStep X y β ∧
      IsMinOn (m.wlsObjective X y β) Set.univ (m.irlsStep X y β) ∧
      ∀ βNext : κ → ℝ,
        IsMinOn (m.wlsObjective X y β) Set.univ βNext ↔ βNext = m.irlsStep X y β := by
  have hdet : IsUnit (m.fisherInfo X β).det := isUnit_det_fisherInfo_of_posDef m X β hpd
  have heq : m.irlsStep X y β = m.newtonStep X y β :=
    irlsStep_eq_newtonStep m X y β hvar hdet
  have hmin : IsMinOn (m.wlsObjective X y β) Set.univ (m.irlsStep X y β) := by
    intro βNext _
    change m.wlsObjective X y β (m.irlsStep X y β) ≤ m.wlsObjective X y β βNext
    rw [wlsObjective_eq_irlsStep_add_quad m X y β βNext hdet]
    have hnn : 0 ≤ (βNext - m.irlsStep X y β) ⬝ᵥ
        (m.fisherInfo X β *ᵥ (βNext - m.irlsStep X y β)) := by
      simpa [star_trivial] using
        hpd.posSemidef.dotProduct_mulVec_nonneg (βNext - m.irlsStep X y β)
    linarith
  refine ⟨heq, hmin, fun βNext ↦ ⟨fun hNext ↦ ?_, fun h ↦ h ▸ hmin⟩⟩
  have hle :
      m.wlsObjective X y β βNext ≤ m.wlsObjective X y β (m.irlsStep X y β) :=
    hNext (Set.mem_univ (m.irlsStep X y β))
  rw [wlsObjective_eq_irlsStep_add_quad m X y β βNext hdet] at hle
  by_contra hne
  have hpos :
      0 < (βNext - m.irlsStep X y β) ⬝ᵥ
        (m.fisherInfo X β *ᵥ (βNext - m.irlsStep X y β)) := by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Fixed-point characterization of IRLS: under nonzero variance at $X\beta$ and positive
definite Fisher information, $\beta$ is a fixed point of IRLS if and only if it satisfies
the canonical-link normal equations $X^{\top} \mu(X\beta) = X^{\top} y$. -/
theorem irlsStep_eq_self_iff_normalEq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : CanonicalGLM) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) (hvar : ∀ i : ι, m.varFn ((X *ᵥ β) i) ≠ 0)
    (hpd : (m.fisherInfo X β).PosDef) :
    m.irlsStep X y β = β ↔ Xᵀ *ᵥ m.meanVec (X *ᵥ β) = Xᵀ *ᵥ y := by
  have hdet : IsUnit (m.fisherInfo X β).det := isUnit_det_fisherInfo_of_posDef m X β hpd
  rw [irlsStep_eq_newtonStep m X y β hvar hdet, CanonicalGLM.newtonStep_def,
    ← negLogLikGrad_eq_zero_iff_normalEq]
  constructor
  · intro h
    have hinv0 : (m.fisherInfo X β)⁻¹ *ᵥ m.negLogLikGrad X y β = 0 := by
      have := congrArg (fun w ↦ β - w) h
      simpa using this
    calc
      m.negLogLikGrad X y β
          = (m.fisherInfo X β * (m.fisherInfo X β)⁻¹) *ᵥ m.negLogLikGrad X y β := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = m.fisherInfo X β *ᵥ ((m.fisherInfo X β)⁻¹ *ᵥ m.negLogLikGrad X y β) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hinv0, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero, sub_zero]

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- The Gaussian canonical-link GLM with $b(\eta) = \eta^2 / 2$ and unit dispersion
$\varphi = 1$. -/
noncomputable def gaussianCanonicalGLM : CanonicalGLM where
  logPartition := fun η ↦ η ^ 2 / 2
  dispersion := 1
  dispersion_pos := zero_lt_one
  contDiff_logPartition := ((contDiff_id.pow 2).div_const 2)
  secondDeriv_nonneg := by
    intro η
    have h1 : deriv (fun x : ℝ ↦ x ^ 2 / 2) = id := by
      ext x
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      exact hd.deriv
    rw [h1]
    simp

/-- The mean function of `gaussianCanonicalGLM` is the identity map. -/
@[simp]
theorem gaussianCanonicalGLM_meanFn (η : ℝ) : gaussianCanonicalGLM.meanFn η = η := by
  rw [CanonicalGLM.meanFn_def]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) η η := by
    simpa using ((hasDerivAt_pow 2 η).div_const 2)
  exact hd.deriv

/-- The variance function of `gaussianCanonicalGLM` is identically $1$. -/
@[simp]
theorem gaussianCanonicalGLM_varFn (η : ℝ) : gaussianCanonicalGLM.varFn η = 1 := by
  rw [CanonicalGLM.varFn_def]
  have h1 : deriv gaussianCanonicalGLM.logPartition = id := funext gaussianCanonicalGLM_meanFn
  rw [h1]
  simp

/-- Full-rank $2 \times 2$ design matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
used as a concrete positive witness. -/
def fullRankExampleDesign : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![1, 1]]

/-- Response vector $(1, 3)^{\top}$ for the full-rank Gaussian GLM witness. -/
def fullRankExampleResponse : Fin 2 → ℝ :=
  ![1, 3]

/-- Unique MLE $(1, 2)^{\top}$ for `fullRankExampleDesign` and
`fullRankExampleResponse`. -/
def fullRankExampleMLE : Fin 2 → ℝ :=
  ![1, 2]

/-- `fullRankExampleDesign` has injective matrix-vector multiplication (full column rank). -/
theorem fullRankExampleDesign_injective :
    Function.Injective fullRankExampleDesign.mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp [fullRankExampleDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i <;> simp <;> linarith

/-- Positive non-vacuity witness: for the Gaussian canonical GLM with
`fullRankExampleDesign` and `fullRankExampleResponse`, the Fisher information matrix is
positive definite at every $\beta$, `fullRankExampleMLE` is the unique global MLE, and
IRLS converges to `fullRankExampleMLE` in a single step from any starting vector $\beta$. -/
private theorem gaussian_fullRank_nonvacuity (β : Fin 2 → ℝ) :
    (gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β).PosDef ∧
      IsMinOn (gaussianCanonicalGLM.negLogLik fullRankExampleDesign fullRankExampleResponse)
        Set.univ fullRankExampleMLE ∧
      (∀ βHat : Fin 2 → ℝ,
        IsMinOn (gaussianCanonicalGLM.negLogLik fullRankExampleDesign fullRankExampleResponse)
          Set.univ βHat → βHat = fullRankExampleMLE) ∧
      gaussianCanonicalGLM.irlsStep fullRankExampleDesign fullRankExampleResponse β =
        fullRankExampleMLE := by
  have hvar : ∀ η : ℝ, 0 < gaussianCanonicalGLM.varFn η := fun η ↦ by simp
  have hpd : (gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β).PosDef :=
    fisherInfo_posDef gaussianCanonicalGLM fullRankExampleDesign β
      (fun i ↦ hvar _) fullRankExampleDesign_injective
  have hmin :
      IsMinOn (gaussianCanonicalGLM.negLogLik fullRankExampleDesign fullRankExampleResponse)
        Set.univ fullRankExampleMLE := by
    rw [isMinOn_negLogLik_iff_normalEq]
    ext k
    fin_cases k <;>
      norm_num [fullRankExampleDesign, fullRankExampleResponse, fullRankExampleMLE,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huniq :
      ∀ βHat : Fin 2 → ℝ,
        IsMinOn (gaussianCanonicalGLM.negLogLik fullRankExampleDesign fullRankExampleResponse)
          Set.univ βHat → βHat = fullRankExampleMLE := fun βHat hβHat ↦
    unique_isMinOn_negLogLik gaussianCanonicalGLM fullRankExampleDesign
      fullRankExampleResponse hvar fullRankExampleDesign_injective hβHat hmin
  have hirls :
      gaussianCanonicalGLM.irlsStep fullRankExampleDesign fullRankExampleResponse β =
        fullRankExampleMLE := by
    have hdet := isUnit_det_fisherInfo_of_posDef gaussianCanonicalGLM fullRankExampleDesign β hpd
    have hW : gaussianCanonicalGLM.workingWeight fullRankExampleDesign β = 1 := by
      ext i j
      simp [CanonicalGLM.workingWeight_apply, Matrix.one_apply]
    have hz :
        gaussianCanonicalGLM.workingResponse fullRankExampleDesign fullRankExampleResponse β =
          fullRankExampleResponse := by
      ext i
      simp [CanonicalGLM.workingResponse_apply]
    have hsol :
        gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β *ᵥ fullRankExampleMLE =
          fullRankExampleDesignᵀ *ᵥ
            (gaussianCanonicalGLM.workingWeight fullRankExampleDesign β *ᵥ
              gaussianCanonicalGLM.workingResponse fullRankExampleDesign
                fullRankExampleResponse β) := by
      rw [CanonicalGLM.fisherInfo_eq_transpose_mul_workingWeight_mul, hW, hz, Matrix.mul_one,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      ext k
      fin_cases k <;>
        norm_num [fullRankExampleDesign, fullRankExampleResponse, fullRankExampleMLE,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc
      gaussianCanonicalGLM.irlsStep fullRankExampleDesign fullRankExampleResponse β
          = (gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β)⁻¹ *ᵥ
              (fullRankExampleDesignᵀ *ᵥ
                (gaussianCanonicalGLM.workingWeight fullRankExampleDesign β *ᵥ
                  gaussianCanonicalGLM.workingResponse fullRankExampleDesign
                    fullRankExampleResponse β)) := rfl
      _ = (gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β)⁻¹ *ᵥ
            (gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β *ᵥ
              fullRankExampleMLE) := by rw [← hsol]
      _ = ((gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β)⁻¹ *
            gaussianCanonicalGLM.fisherInfo fullRankExampleDesign β) *ᵥ
              fullRankExampleMLE := by rw [Matrix.mulVec_mulVec]
      _ = fullRankExampleMLE := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨hpd, hmin, huniq, hirls⟩

/-- Rank-deficient $2 \times 2$ design matrix $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$
demonstrating sharpness of the full-column-rank hypothesis. -/
def rankDeficientExampleDesign : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 1], ![1, 1]]

/-- Response vector $(2, 2)^{\top}$ for the rank-deficient Gaussian GLM sharpness witness. -/
def rankDeficientExampleResponse : Fin 2 → ℝ :=
  ![2, 2]

/-- Negative sharpness witness: when the design matrix fails to have full column rank, the
Fisher information matrix fails to be positive definite and the Gaussian canonical GLM
admits two distinct global maximum likelihood estimators. -/
theorem gaussian_rankDeficient_nonunique_mle (β : Fin 2 → ℝ) :
    ¬ Function.Injective rankDeficientExampleDesign.mulVec ∧
      ¬ (gaussianCanonicalGLM.fisherInfo rankDeficientExampleDesign β).PosDef ∧
      IsMinOn
        (gaussianCanonicalGLM.negLogLik rankDeficientExampleDesign
          rankDeficientExampleResponse) Set.univ ![1, 1] ∧
      IsMinOn
        (gaussianCanonicalGLM.negLogLik rankDeficientExampleDesign
          rankDeficientExampleResponse) Set.univ ![2, 0] ∧
      (![1, 1] : Fin 2 → ℝ) ≠ ![2, 0] := by
  have hker : rankDeficientExampleDesign *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;>
      simp [rankDeficientExampleDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnotinj : ¬ Function.Injective rankDeficientExampleDesign.mulVec := by
    intro hinj
    have h0 : (![1, -1] : Fin 2 → ℝ) = 0 := hinj (by simpa using hker)
    have h00 := congrFun h0 0
    norm_num at h00
  have hnotpd : ¬ (gaussianCanonicalGLM.fisherInfo rankDeficientExampleDesign β).PosDef := by
    intro hpd
    have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have h00 := congrFun h 0
      norm_num at h00
    have hpos :
        0 < (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
          (gaussianCanonicalGLM.fisherInfo rankDeficientExampleDesign β *ᵥ ![1, -1]) := by
      simpa [star_trivial] using hpd.dotProduct_mulVec_pos hne
    rw [dotProduct_fisherInfo_mulVec, hker] at hpos
    simp at hpos
  have hmin1 :
      IsMinOn
        (gaussianCanonicalGLM.negLogLik rankDeficientExampleDesign
          rankDeficientExampleResponse) Set.univ ![1, 1] := by
    rw [isMinOn_negLogLik_iff_normalEq]
    ext k
    fin_cases k <;>
      norm_num [rankDeficientExampleDesign, rankDeficientExampleResponse,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmin2 :
      IsMinOn
        (gaussianCanonicalGLM.negLogLik rankDeficientExampleDesign
          rankDeficientExampleResponse) Set.univ ![2, 0] := by
    rw [isMinOn_negLogLik_iff_normalEq]
    ext k
    fin_cases k <;>
      norm_num [rankDeficientExampleDesign, rankDeficientExampleResponse,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ ![2, 0] := by
    intro h
    have h00 := congrFun h 0
    norm_num at h00
  exact ⟨hnotinj, hnotpd, hmin1, hmin2, hne⟩

end PaperLib.Statistics.GeneralizedLinear
