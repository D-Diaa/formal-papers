module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Cox--Snell Cumulants and Post-Inversion Score-Difference Expansion

This module formalizes the Cox--Snell higher-order cumulant tensors for parametric statistical
models, the Cordeiro--Klein matrix-vectorization identity, Jeffreys-volume-centered log-determinant
penalty gradients, and the post-inversion $O(n^{-1})$ score-difference expansion between penalized
and unpenalized maximum likelihood estimators:

1. **Cox--Snell cumulants and Cordeiro--Klein matrix representation**: defines third-order
   coordinate derivatives `PaperLib.Statistics.coordPartial3`, and—for a parametric family of
   measures `P : EuclideanSpace ℝ (Fin d) → Measure Ω`—expected second-order log-likelihood
   matrices `PaperLib.Statistics.expectedHessianMat`, expected third-order derivative arrays
   `PaperLib.Statistics.expectedThirdDeriv`, and partial derivatives of expected Hessians
   `PaperLib.Statistics.derivExpectedHessian` (differentiating with respect to both integrand and
   measure `P ϑ`, thereby capturing the score--Hessian covariance term $\kappa_{ij,l}$); defines
   the Cox--Snell cumulant combination `PaperLib.Statistics.coxSnellCumulantEntry`
   ($a_{ij}^l = \kappa_{ij}^{(l)} - \frac{1}{2}\kappa_{ijl}$),
   the triple-sum bias coordinate `PaperLib.Statistics.coxSnellBiasEntry`, and the Cordeiro--Klein
   matrix-vectorized action `PaperLib.Statistics.coxSnellCumulantAction`
   ($K^{-1} A \mathrm{vec}(K^{-1})$),
   proving their exact equality `PaperLib.Statistics.coxSnellBias_eq_cordeiroKlein` for symmetric
   information matrices $K$.
2. **Penalty gradient identities and post-inversion score-difference expansion**: defines
   `PaperLib.Statistics.logPriorSubHalfLogDet` and `PaperLib.Statistics.jeffreysCenteredPenaltyGrad`
   (the Riemannian-MAP / Jeffreys-volume-centered log-prior gradient
   $\nabla \log \pi - \frac{1}{2}\nabla \log\det I$), proves the exact gradient and Jacobi trace
   identities (`PaperLib.Statistics.hasGradientAt_logDet_of_det_pos`,
   `PaperLib.Statistics.hasGradientAt_logPriorSubHalfLogDet`,
   `PaperLib.Statistics.hasGradientAt_logPriorSubHalfLogDet_trace`), exact vanishing under Jeffreys'
   prior (`PaperLib.Statistics.jeffreysCenteredPenaltyGrad_eq_zero_of_jeffreys`), and the
   determinant-proportional prior identity
   (`PaperLib.Statistics.jeffreysCenteredPenaltyGrad_eq_half_logDet_of_det`). Proves the
   post-inversion score-difference asymptotic expansion
   `PaperLib.Statistics.tendsto_estimatorDiff_scaled_inMeasure` showing
   $n(\hat{\theta}_{\mathrm{pen}, n} - \hat{\theta}_{\mathrm{MLE}, n}) \xrightarrow{p}
   I(\theta_0)^{-1}\mathbf{a}(\theta_0)$
   and
   $\hat{\theta}_{\mathrm{pen}, n} - \hat{\theta}_{\mathrm{MLE}, n} -
   n^{-1} I(\theta_0)^{-1}\mathbf{a}(\theta_0) = o_P(n^{-1})$,
   together with `PaperLib.Statistics.tendsto_postInversion_taylorRemainder_of_cubicBound` deriving
   both conclusions from a local third-derivative bound
   $\|\nabla^2(\nabla \ell_n)(\vartheta)\| \le C n$.

## Main declarations

* `PaperLib.Statistics.coordPartial3`, `PaperLib.Statistics.expectedHessianMat`,
  `PaperLib.Statistics.expectedThirdDeriv`, `PaperLib.Statistics.derivExpectedHessian`,
  `PaperLib.Statistics.coxSnellCumulantEntry`, `PaperLib.Statistics.coxSnellBiasEntry`,
  `PaperLib.Statistics.cordeiroKleinMat`, `PaperLib.Statistics.matrixVec`,
  `PaperLib.Statistics.coxSnellCumulantAction`, `PaperLib.Statistics.coxSnellBiasVec`,
  `PaperLib.Statistics.coxSnellBias_eq_cordeiroKlein`.
* `PaperLib.Statistics.logPriorSubHalfLogDet`, `PaperLib.Statistics.jeffreysCenteredPenaltyGrad`,
  `PaperLib.Statistics.hasGradientAt_logDet_of_det_pos`,
  `PaperLib.Statistics.hasGradientAt_logPriorSubHalfLogDet`,
  `PaperLib.Statistics.hasGradientAt_logPriorSubHalfLogDet_trace`,
  `PaperLib.Statistics.jeffreysCenteredPenaltyGrad_eq_zero_of_jeffreys`,
  `PaperLib.Statistics.jeffreysCenteredPenaltyGrad_eq_half_logDet_of_det`.
* `PaperLib.Statistics.obsInfoCLM`, `PaperLib.Statistics.scoreTaylorRemainder`,
  `PaperLib.Statistics.tendsto_estimatorDiff_scaled_inMeasure`,
  `PaperLib.Statistics.tendsto_postInversion_taylorRemainder_of_cubicBound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology Matrix

namespace PaperLib.Statistics

/-! ### 1. Cox--Snell Cumulants and Cordeiro--Klein Matrix Representation -/

section CoxSnellAndCordeiroKlein

/-- Third-order coordinate mixed partial derivative `∂³f / (∂θ_i ∂θ_j ∂θ_l)` at `θ`, defined by
iterating `fderiv ℝ` three times along `PiLp.basisFun 2 ℝ (Fin d)`. -/
@[expose] noncomputable def coordPartial3 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i j l : Fin d) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) θ
    (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j) (PiLp.basisFun 2 ℝ (Fin d) l)

/-- Definitional formula for `PaperLib.Statistics.coordPartial3`. -/
theorem coordPartial3_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j l : Fin d) :
    coordPartial3 f i j l = fun θ ↦
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) θ
        (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j)
        (PiLp.basisFun 2 ℝ (Fin d) l) :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.coordPartial3`. -/
@[simp, grind =]
theorem coordPartial3_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i j l : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    coordPartial3 f i j l θ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) θ
        (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j)
        (PiLp.basisFun 2 ℝ (Fin d) l) :=
  rfl

/-- Differentiating a second coordinate partial derivative along `e_l` yields `coordPartial3`
when the second Fréchet derivative is differentiable at `θ`. -/
theorem coordPartial3_eq_fderiv_second {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) θ)
    (i j l : Fin d) :
    fderiv ℝ (fun ϑ ↦ fderiv ℝ (fderiv ℝ f) ϑ
      (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j)) θ
      (PiLp.basisFun 2 ℝ (Fin d) l) =
      coordPartial3 f l i j θ := by
  let ei := PiLp.basisFun 2 ℝ (Fin d) i
  let ej := PiLp.basisFun 2 ℝ (Fin d) j
  let el := PiLp.basisFun 2 ℝ (Fin d) l
  let L1 : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ei
  let L2 : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ej
  have h1 : HasFDerivAt (fun ϑ ↦ fderiv ℝ (fderiv ℝ f) ϑ ei)
      (L1.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) θ)) θ :=
    L1.hasFDerivAt.comp θ hf.hasFDerivAt
  have h2 : HasFDerivAt (fun ϑ ↦ fderiv ℝ (fderiv ℝ f) ϑ ei ej)
      (L2.comp (L1.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) θ))) θ :=
    L2.hasFDerivAt.comp θ h1
  rw [h2.fderiv]
  rfl

/-- Symmetry of `coordPartial3` in its first two indices when `fderiv ℝ f` is differentiable on a
neighborhood of `θ`. -/
theorem coordPartial3_comm_left {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hf1 : ∀ᶠ ϑ in 𝓝 θ, DifferentiableAt ℝ (fderiv ℝ f) ϑ)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) θ) (i j l : Fin d) :
    coordPartial3 f i j l θ = coordPartial3 f j i l θ := by
  have hsymm := second_derivative_symmetric_of_eventually
    (hf1.mono fun _ hy ↦ hy.hasFDerivAt) hf2.hasFDerivAt
    (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (PiLp.basisFun 2 ℝ (Fin d) l)) hsymm

/-- Symmetry of `coordPartial3` in its last two indices when `f` is twice differentiable on a
neighborhood of `θ` and thrice differentiable at `θ`. -/
theorem coordPartial3_comm_right {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hf0 : ∀ᶠ ϑ in 𝓝 θ, DifferentiableAt ℝ f ϑ)
    (hf1 : ∀ᶠ ϑ in 𝓝 θ, DifferentiableAt ℝ (fderiv ℝ f) ϑ)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) θ) (i j l : Fin d) :
    coordPartial3 f i j l θ = coordPartial3 f i l j θ := by
  rw [← coordPartial3_eq_fderiv_second hf2 j l i, ← coordPartial3_eq_fderiv_second hf2 l j i]
  have hev_eq : (fun ϑ ↦ fderiv ℝ (fderiv ℝ f) ϑ
      (PiLp.basisFun 2 ℝ (Fin d) j) (PiLp.basisFun 2 ℝ (Fin d) l)) =ᶠ[𝓝 θ]
      (fun ϑ ↦ fderiv ℝ (fderiv ℝ f) ϑ
        (PiLp.basisFun 2 ℝ (Fin d) l) (PiLp.basisFun 2 ℝ (Fin d) j)) := by
    filter_upwards [eventually_eventually_nhds.2 hf0, hf1] with ϑ hev h1
    exact second_derivative_symmetric_of_eventually
      (hev.mono fun _ hy ↦ hy.hasFDerivAt) h1.hasFDerivAt
      (PiLp.basisFun 2 ℝ (Fin d) j) (PiLp.basisFun 2 ℝ (Fin d) l)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (PiLp.basisFun 2 ℝ (Fin d) i)) hev_eq.fderiv_eq

/-- Expected second-order log-likelihood derivative matrix
`κ_{ij}(θ) = ∫ ∂²ℓ(ω, θ) / (∂θ_i ∂θ_j) d(P θ)(ω)` for a parametric family of measures
`P : EuclideanSpace ℝ (Fin d) → Measure Ω`. -/
@[expose] noncomputable def expectedHessianMat {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, fderiv ℝ (fderiv ℝ (ℓ ω)) θ
    (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j) ∂(P θ)

/-- Definitional formula for `PaperLib.Statistics.expectedHessianMat`. -/
theorem expectedHessianMat_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    expectedHessianMat P ℓ θ =
      Matrix.of fun i j ↦ ∫ ω, fderiv ℝ (fderiv ℝ (ℓ ω)) θ
        (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j) ∂(P θ) :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.expectedHessianMat`. -/
@[simp, grind =]
theorem expectedHessianMat_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    expectedHessianMat P ℓ θ i j =
      ∫ ω, fderiv ℝ (fderiv ℝ (ℓ ω)) θ
        (PiLp.basisFun 2 ℝ (Fin d) i) (PiLp.basisFun 2 ℝ (Fin d) j) ∂(P θ) :=
  rfl

/-- Symmetry of `expectedHessianMat P ℓ θ` when each `ℓ ω` is twice differentiable near `θ`. -/
theorem isSymm_expectedHessianMat {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    {ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ ω, ∀ᶠ ϑ in 𝓝 θ, DifferentiableAt ℝ (ℓ ω) ϑ)
    (h2 : ∀ ω, DifferentiableAt ℝ (fderiv ℝ (ℓ ω)) θ) :
    (expectedHessianMat P ℓ θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, expectedHessianMat_apply]
  congr 1 with ω
  exact second_derivative_symmetric_of_eventually
    ((h1 ω).mono fun _ hy ↦ hy.hasFDerivAt) (h2 ω).hasFDerivAt
    (PiLp.basisFun 2 ℝ (Fin d) j) (PiLp.basisFun 2 ℝ (Fin d) i)

/-- Expected third-order log-likelihood derivative array
`κ_{ijl}(θ) = ∫ ∂³ℓ(ω, θ) / (∂θ_i ∂θ_j ∂θ_l) d(P θ)(ω)` for a parametric family of measures
`P : EuclideanSpace ℝ (Fin d) → Measure Ω`. -/
@[expose] noncomputable def expectedThirdDeriv {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) : ℝ :=
  ∫ ω, coordPartial3 (ℓ ω) i j l θ ∂(P θ)

/-- Definitional formula for `PaperLib.Statistics.expectedThirdDeriv`. -/
theorem expectedThirdDeriv_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    expectedThirdDeriv P ℓ θ = fun i j l ↦ ∫ ω, coordPartial3 (ℓ ω) i j l θ ∂(P θ) :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.expectedThirdDeriv`. -/
@[simp, grind =]
theorem expectedThirdDeriv_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) :
    expectedThirdDeriv P ℓ θ i j l = ∫ ω, coordPartial3 (ℓ ω) i j l θ ∂(P θ) :=
  rfl

/-- Partial derivative `κ_{ij}^{(l)}(θ) = ∂κ_{ij}(θ) / ∂θ_l` of the expected second-order
log-likelihood derivative matrix `ϑ ↦ expectedHessianMat P ℓ ϑ i j`, differentiating with respect
to both the integrand and the parametric measure `P ϑ` (thereby including the score--Hessian
covariance term `κ_{ij,l}`). -/
@[expose] noncomputable def derivExpectedHessian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) : ℝ :=
  fderiv ℝ (fun ϑ ↦ expectedHessianMat P ℓ ϑ i j) θ (PiLp.basisFun 2 ℝ (Fin d) l)

/-- Definitional formula for `PaperLib.Statistics.derivExpectedHessian`. -/
theorem derivExpectedHessian_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    derivExpectedHessian P ℓ θ = fun i j l ↦
      fderiv ℝ (fun ϑ ↦ expectedHessianMat P ℓ ϑ i j) θ (PiLp.basisFun 2 ℝ (Fin d) l) :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.derivExpectedHessian`. -/
@[simp, grind =]
theorem derivExpectedHessian_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) :
    derivExpectedHessian P ℓ θ i j l =
      fderiv ℝ (fun ϑ ↦ expectedHessianMat P ℓ ϑ i j) θ (PiLp.basisFun 2 ℝ (Fin d) l) :=
  rfl

/-- Cox--Snell cumulant combination `a_{ij}^l(θ) = κ_{ij}^{(l)}(θ) - (1 / 2) * κ_{ijl}(θ)` for a
parametric family of measures `P : EuclideanSpace ℝ (Fin d) → Measure Ω`. -/
@[expose] noncomputable def coxSnellCumulantEntry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) : ℝ :=
  derivExpectedHessian P ℓ θ i j l - (1 / 2 : ℝ) * expectedThirdDeriv P ℓ θ i j l

/-- Definitional formula for `PaperLib.Statistics.coxSnellCumulantEntry`. -/
theorem coxSnellCumulantEntry_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    coxSnellCumulantEntry P ℓ θ = fun i j l ↦
      derivExpectedHessian P ℓ θ i j l - (1 / 2 : ℝ) * expectedThirdDeriv P ℓ θ i j l :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.coxSnellCumulantEntry`. -/
@[simp, grind =]
theorem coxSnellCumulantEntry_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j l : Fin d) :
    coxSnellCumulantEntry P ℓ θ i j l =
      derivExpectedHessian P ℓ θ i j l - (1 / 2 : ℝ) * expectedThirdDeriv P ℓ θ i j l :=
  rfl

/-- Coordinate `s` of the Cox--Snell `O(n⁻¹)` bias coefficient
`∑_{i, j, l} K^{si} K^{jl} a_{ij}^l` for an information matrix `K` and cumulant array `a`. -/
@[expose] noncomputable def coxSnellBiasEntry {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) (s : Fin d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, K⁻¹ s i * K⁻¹ j l * a i j l

/-- Definitional formula for `PaperLib.Statistics.coxSnellBiasEntry`. -/
theorem coxSnellBiasEntry_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) :
    coxSnellBiasEntry K a = fun s ↦
      ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, K⁻¹ s i * K⁻¹ j l * a i j l :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.coxSnellBiasEntry`. -/
@[simp, grind =]
theorem coxSnellBiasEntry_apply {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) (s : Fin d) :
    coxSnellBiasEntry K a s =
      ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, K⁻¹ s i * K⁻¹ j l * a i j l :=
  rfl

/-- Cordeiro--Klein `d × d²` cumulant matrix `A` with entries `A_{i, (j, l)} = a_{ij}^l`. -/
@[expose] noncomputable def cordeiroKleinMat {d : ℕ} (a : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun i jl ↦ a i jl.1 jl.2

/-- Definitional formula for `PaperLib.Statistics.cordeiroKleinMat`. -/
theorem cordeiroKleinMat_def {d : ℕ} (a : Fin d → Fin d → Fin d → ℝ) :
    cordeiroKleinMat a = Matrix.of fun i jl ↦ a i jl.1 jl.2 :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.cordeiroKleinMat`. -/
@[simp, grind =]
theorem cordeiroKleinMat_apply {d : ℕ} (a : Fin d → Fin d → Fin d → ℝ)
    (i : Fin d) (jl : Fin d × Fin d) :
    cordeiroKleinMat a i jl = a i jl.1 jl.2 :=
  rfl

/-- Column-major vectorization `vec(M) ∈ ℝ^{d²}` of a `d × d` matrix `M`, mapping
`(j, l) ↦ M_{l, j}`. -/
@[expose] def matrixVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Fin d × Fin d → ℝ :=
  fun jl ↦ M jl.2 jl.1

/-- Definitional formula for `PaperLib.Statistics.matrixVec`. -/
theorem matrixVec_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixVec M = fun jl ↦ M jl.2 jl.1 :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.matrixVec`. -/
@[simp, grind =]
theorem matrixVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (jl : Fin d × Fin d) :
    matrixVec M jl = M jl.2 jl.1 :=
  rfl

/-- Cordeiro--Klein matrix-vectorized Cox--Snell bias representation
`K⁻¹ *ᵥ (A *ᵥ vec(K⁻¹))` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def coxSnellCumulantAction {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (K⁻¹ *ᵥ (cordeiroKleinMat a *ᵥ matrixVec K⁻¹))

/-- Definitional formula for `PaperLib.Statistics.coxSnellCumulantAction`. -/
theorem coxSnellCumulantAction_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) :
    coxSnellCumulantAction K a = WithLp.toLp 2 (K⁻¹ *ᵥ (cordeiroKleinMat a *ᵥ matrixVec K⁻¹)) :=
  rfl

/-- Coordinate evaluation formula for `PaperLib.Statistics.coxSnellCumulantAction`. -/
@[simp, grind =]
theorem coxSnellCumulantAction_apply {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → Fin d → Fin d → ℝ) (s : Fin d) :
    coxSnellCumulantAction K a s = (K⁻¹ *ᵥ (cordeiroKleinMat a *ᵥ matrixVec K⁻¹)) s :=
  rfl

/-- **Cordeiro--Klein matrix-vectorization identity**: when `K` is symmetric (`K.IsSymm`),
the triple index sum `coxSnellBiasEntry K a s` equals the `s`-th coordinate of the
matrix-vector product `coxSnellCumulantAction K a = K⁻¹ A vec(K⁻¹)`. -/
theorem coxSnellBias_eq_cordeiroKlein {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.IsSymm) (a : Fin d → Fin d → Fin d → ℝ) (s : Fin d) :
    coxSnellBiasEntry K a s = coxSnellCumulantAction K a s := by
  have hKinv : K⁻¹.IsSymm := hK.inv
  simp only [coxSnellBiasEntry_apply, coxSnellCumulantAction_apply,
    Matrix.mulVec, dotProduct, cordeiroKleinMat_apply, matrixVec_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hKinv.apply l j]
  ring

/-- Model-level Cox--Snell `O(n⁻¹)` bias vector `b_CS(θ)` using `K = -expectedHessianMat P ℓ θ`
and `a = coxSnellCumulantEntry P ℓ θ` for a parametric family of measures
`P : EuclideanSpace ℝ (Fin d) → Measure Ω`. -/
@[expose] noncomputable def coxSnellBiasVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  coxSnellCumulantAction (-expectedHessianMat P ℓ θ) (coxSnellCumulantEntry P ℓ θ)

/-- Definitional formula for `PaperLib.Statistics.coxSnellBiasVec`. -/
theorem coxSnellBiasVec_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    coxSnellBiasVec P ℓ θ =
      coxSnellCumulantAction (-expectedHessianMat P ℓ θ) (coxSnellCumulantEntry P ℓ θ) :=
  rfl

/-- Coordinate evaluation formula for `PaperLib.Statistics.coxSnellBiasVec`. -/
@[simp, grind =]
theorem coxSnellBiasVec_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    coxSnellBiasVec P ℓ θ s =
      coxSnellCumulantAction (-expectedHessianMat P ℓ θ) (coxSnellCumulantEntry P ℓ θ) s :=
  rfl

/-- Coordinate expansion of `PaperLib.Statistics.coxSnellBiasVec` via Cordeiro--Klein symmetry
when each `ℓ ω` is twice differentiable near `θ`. -/
theorem coxSnellBiasVec_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    {ℓ : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ ω, ∀ᶠ ϑ in 𝓝 θ, DifferentiableAt ℝ (ℓ ω) ϑ)
    (h2 : ∀ ω, DifferentiableAt ℝ (fderiv ℝ (ℓ ω)) θ) (s : Fin d) :
    coxSnellBiasVec P ℓ θ s =
      coxSnellBiasEntry (-expectedHessianMat P ℓ θ) (coxSnellCumulantEntry P ℓ θ) s :=
  (coxSnellBias_eq_cordeiroKlein (-expectedHessianMat P ℓ θ)
    (isSymm_expectedHessianMat P h1 h2).neg (coxSnellCumulantEntry P ℓ θ) s).symm

end CoxSnellAndCordeiroKlein

/-! ### 2. Jeffreys-Centered Penalty Gradient and Score-Difference Expansion -/

section PenaltyGradientAndScoreDiff

/-- Jeffreys-volume-centered (Riemannian-MAP) log-prior objective
`θ ↦ log π(θ) - (1 / 2) * log det I(θ)`, representing the log-density of `π` relative to the
Jeffreys Riemannian volume element `√(det I(θ)) dθ`. -/
@[expose] noncomputable def logPriorSubHalfLogDet {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (π θ) - (1 / 2 : ℝ) * Real.log (I θ).det

/-- Definitional formula for `PaperLib.Statistics.logPriorSubHalfLogDet`. -/
theorem logPriorSubHalfLogDet_def {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    logPriorSubHalfLogDet π I = fun θ ↦ Real.log (π θ) - (1 / 2 : ℝ) * Real.log (I θ).det :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.logPriorSubHalfLogDet`. -/
@[simp, grind =]
theorem logPriorSubHalfLogDet_apply {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    logPriorSubHalfLogDet π I θ = Real.log (π θ) - (1 / 2 : ℝ) * Real.log (I θ).det :=
  rfl

/-- Jeffreys-volume-centered (Riemannian-MAP) penalty gradient
`a(θ) = ∇ log π(θ) - (1 / 2) • ∇ log det I(θ)`, equal to the gradient of the log-density of `π`
with respect to the Fisher--Rao / Jeffreys volume measure `√(det I(θ)) dθ`. -/
@[expose] noncomputable def jeffreysCenteredPenaltyGrad {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun ϑ ↦ Real.log (π ϑ)) θ -
    (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ

/-- Definitional formula for `PaperLib.Statistics.jeffreysCenteredPenaltyGrad`. -/
theorem jeffreysCenteredPenaltyGrad_def {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    jeffreysCenteredPenaltyGrad π I = fun θ ↦
      gradient (fun ϑ ↦ Real.log (π ϑ)) θ -
        (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.jeffreysCenteredPenaltyGrad`. -/
@[simp, grind =]
theorem jeffreysCenteredPenaltyGrad_apply {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    jeffreysCenteredPenaltyGrad π I θ =
      gradient (fun ϑ ↦ Real.log (π ϑ)) θ -
        (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ :=
  rfl

private lemma matrix_eq_sum_single {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, (M i j) • Matrix.single i j (1 : ℝ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · simp
  · intro j _ hj; simp [hj]
  · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro hr; exact absurd (Finset.mem_univ r) hr

section MatrixLogDetGrad

open scoped Matrix.Norms.Operator

private lemma differentiableAt_matrix_of_entries {d : ℕ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hI : ∀ i j : Fin d, DifferentiableAt ℝ (fun ϑ ↦ I ϑ i j) θ) :
    DifferentiableAt ℝ I θ := by
  have hsum : I = fun ϑ ↦ ∑ i : Fin d, ∑ j : Fin d,
      (I ϑ i j) • Matrix.single i j (1 : ℝ) :=
    funext fun ϑ ↦ matrix_eq_sum_single (I ϑ)
  rw [hsum]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (hI i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma fderiv_matrix_apply_entry {d : ℕ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ v : EuclideanSpace ℝ (Fin d)}
    (hI : ∀ i j : Fin d, DifferentiableAt ℝ (fun ϑ ↦ I ϑ i j) θ) :
    fderiv ℝ I θ v = Matrix.of fun i j ↦ fderiv ℝ (fun ϑ ↦ I ϑ i j) θ v := by
  have hhas_sum : HasFDerivAt
      (fun ϑ ↦ ∑ i : Fin d, ∑ j : Fin d, (I ϑ i j) • Matrix.single i j (1 : ℝ))
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fun ϑ ↦ I ϑ i j) θ).smulRight (Matrix.single i j (1 : ℝ))) θ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (hI i j).hasFDerivAt.smul_const (Matrix.single i j (1 : ℝ))
  have hhas : HasFDerivAt I
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fun ϑ ↦ I ϑ i j) θ).smulRight (Matrix.single i j (1 : ℝ))) θ :=
    hhas_sum.congr_of_eventuallyEq (Eventually.of_forall fun ϑ ↦ matrix_eq_sum_single (I ϑ))
  rw [hhas.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  exact (matrix_eq_sum_single (Matrix.of fun i j ↦ fderiv ℝ (fun ϑ ↦ I ϑ i j) θ v)).symm

private lemma hasFDerivAt_toLp_of_coords {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {g : Fin d → ℝ}
    (hf : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 g)) θ) :
    HasGradientAt f (WithLp.toLp 2 g) θ :=
  hf

/-- **Jacobi's log-determinant gradient identity**: for a matrix map
`I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` with `0 < (I θ).det` and
entrywise differentiability at `θ`, the gradient of `ϑ ↦ log det I(ϑ)` at `θ` has `j`-th
coordinate `trace (I(θ)⁻¹ * ∂I(θ)/∂θ_j)`. -/
theorem hasGradientAt_logDet_of_det_pos {d : ℕ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hI_det : 0 < (I θ).det)
    (hI_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun ϑ ↦ I ϑ i j) θ) :
    HasGradientAt (fun ϑ ↦ Real.log (I ϑ).det)
      (WithLp.toLp 2 fun j : Fin d ↦
        Matrix.trace ((I θ)⁻¹ * Matrix.of fun r s ↦
          fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (PiLp.basisFun 2 ℝ (Fin d) j))) θ := by
  have hI_da : DifferentiableAt ℝ I θ := differentiableAt_matrix_of_entries hI_diff
  have hdet_unit : IsUnit (I θ).det := isUnit_iff_ne_zero.mpr hI_det.ne'
  have hc : HasFDerivAt (fun ϑ ↦ (I ϑ).det)
      ((fderiv ℝ Matrix.det (I θ)).comp (fderiv ℝ I θ)) θ :=
    (Matrix.differentiable_det (I θ)).hasFDerivAt.comp θ hI_da.hasFDerivAt
  have hlog : HasFDerivAt (fun ϑ ↦ Real.log (I ϑ).det)
      (((I θ).det)⁻¹ • ((fderiv ℝ Matrix.det (I θ)).comp (fderiv ℝ I θ))) θ :=
    hc.log hI_det.ne'
  refine hasFDerivAt_toLp_of_coords (hlog.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
  have hv_basis : v = ∑ j : Fin d, v j • PiLp.basisFun 2 ℝ (Fin d) j := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_toBasis] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  have hleft : (((I θ).det)⁻¹ •
      ((fderiv ℝ Matrix.det (I θ)).comp (fderiv ℝ I θ))) v =
      Matrix.trace ((I θ)⁻¹ * fderiv ℝ I θ v) := by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Matrix.fderiv_det_apply hdet_unit (fderiv ℝ I θ v)]
    rw [← mul_assoc, inv_mul_cancel₀ hI_det.ne', one_mul]
  rw [hleft, fderiv_matrix_apply_entry hI_diff]
  conv_lhs => rw [hv_basis]
  have hmat_sum : (Matrix.of fun r s ↦
      fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (∑ j : Fin d, v j • PiLp.basisFun 2 ℝ (Fin d) j)) =
      ∑ j : Fin d, v j • Matrix.of fun r s ↦
        fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (PiLp.basisFun 2 ℝ (Fin d) j) := by
    ext r s
    simp only [Matrix.of_apply, map_sum, map_smul, smul_eq_mul, Matrix.sum_apply,
      Matrix.smul_apply]
  rw [hmat_sum, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- **Exact gradient of the Jeffreys-volume-centered log-prior**: for positive differentiable `π`
and entrywise-differentiable `I` with `0 < (I θ).det`, `logPriorSubHalfLogDet π I` has gradient
`jeffreysCenteredPenaltyGrad π I θ` at `θ`. -/
theorem hasGradientAt_logPriorSubHalfLogDet {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hπ_pos : 0 < π θ) (hπ_diff : DifferentiableAt ℝ π θ)
    (hI_det : 0 < (I θ).det)
    (hI_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun ϑ ↦ I ϑ i j) θ) :
    HasGradientAt (logPriorSubHalfLogDet π I) (jeffreysCenteredPenaltyGrad π I θ) θ := by
  have hlogπ : DifferentiableAt ℝ (fun ϑ ↦ Real.log (π ϑ)) θ := hπ_diff.log hπ_pos.ne'
  have hlogI : DifferentiableAt ℝ (fun ϑ ↦ Real.log (I ϑ).det) θ :=
    (hasGradientAt_logDet_of_det_pos hI_det hI_diff).differentiableAt
  have hgrad : gradient (logPriorSubHalfLogDet π I) θ = jeffreysCenteredPenaltyGrad π I θ := by
    rw [logPriorSubHalfLogDet_def, jeffreysCenteredPenaltyGrad_apply]
    have hsub := TauCeti.gradient_sub hlogπ (hlogI.const_smul (1 / 2 : ℝ))
    have hsmul : gradient ((1 / 2 : ℝ) • fun ϑ ↦ Real.log (I ϑ).det) θ =
        (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ := by
      simpa only [starRingEnd_apply, star_trivial] using
        (TauCeti.gradient_const_smul (𝕜 := ℝ) (f := fun ϑ ↦ Real.log (I ϑ).det) (x := θ) (1 / 2))
    exact hsub.trans (congrArg (gradient (fun ϑ ↦ Real.log (π ϑ)) θ - ·) hsmul)
  exact hgrad ▸ (hlogπ.sub (hlogI.const_smul (1 / 2 : ℝ))).hasGradientAt

/-- Explicit Jacobi-trace coordinate form of
`PaperLib.Statistics.hasGradientAt_logPriorSubHalfLogDet`. -/
theorem hasGradientAt_logPriorSubHalfLogDet_trace {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hπ_pos : 0 < π θ) (hπ_diff : DifferentiableAt ℝ π θ)
    (hI_det : 0 < (I θ).det)
    (hI_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun ϑ ↦ I ϑ i j) θ) :
    HasGradientAt (logPriorSubHalfLogDet π I)
      (WithLp.toLp 2 fun j : Fin d ↦
        (π θ)⁻¹ * fderiv ℝ π θ (PiLp.basisFun 2 ℝ (Fin d) j) -
          (1 / 2 : ℝ) * Matrix.trace ((I θ)⁻¹ * Matrix.of fun r s ↦
            fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (PiLp.basisFun 2 ℝ (Fin d) j))) θ := by
  have hlogπ : HasGradientAt (fun ϑ ↦ Real.log (π ϑ))
      (WithLp.toLp 2 fun j : Fin d ↦
        (π θ)⁻¹ * fderiv ℝ π θ (PiLp.basisFun 2 ℝ (Fin d) j)) θ := by
    refine hasFDerivAt_toLp_of_coords
      ((hπ_diff.hasFDerivAt.log hπ_pos.ne').congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
    have hv_basis : v = ∑ j : Fin d, v j • PiLp.basisFun 2 ℝ (Fin d) j := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_toBasis] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    conv_lhs => rw [hv_basis, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  have hlogI := hasGradientAt_logDet_of_det_pos hI_det hI_diff
  have hsub := hlogπ.hasFDerivAt.sub (hlogI.hasFDerivAt.const_smul (1 / 2 : ℝ))
  have hgrad_eq : (WithLp.toLp 2 fun j : Fin d ↦
      (π θ)⁻¹ * fderiv ℝ π θ (PiLp.basisFun 2 ℝ (Fin d) j)) -
      (1 / 2 : ℝ) • (WithLp.toLp 2 fun j : Fin d ↦
        Matrix.trace ((I θ)⁻¹ * Matrix.of fun r s ↦
          fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (PiLp.basisFun 2 ℝ (Fin d) j))) =
      WithLp.toLp 2 fun j : Fin d ↦
        (π θ)⁻¹ * fderiv ℝ π θ (PiLp.basisFun 2 ℝ (Fin d) j) -
          (1 / 2 : ℝ) * Matrix.trace ((I θ)⁻¹ * Matrix.of fun r s ↦
            fderiv ℝ (fun ϑ ↦ I ϑ r s) θ (PiLp.basisFun 2 ℝ (Fin d) j)) := by
    ext j; simp [smul_eq_mul]
  refine hasFDerivAt_toLp_of_coords (hsub.congr_fderiv ?_)
  rw [← hgrad_eq]
  simp only [map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial]

/-- **Jeffreys prior vanishing**: if `π(ϑ) = c * √(det I(ϑ))` (`c > 0`) for continuous
`I` with `0 < (I θ).det`, then `jeffreysCenteredPenaltyGrad π I θ = 0` (the Riemannian-MAP /
Jeffreys-volume-centered objective is locally constant, so the MAP score equals the ordinary
score). -/
theorem jeffreysCenteredPenaltyGrad_eq_zero_of_jeffreys {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (hI_det : 0 < (I θ).det) (hI_cont : ContinuousAt I θ)
    (hπ : ∀ ϑ, π ϑ = c * Real.sqrt (I ϑ).det) :
    jeffreysCenteredPenaltyGrad π I θ = 0 := by
  have hdet_cont : ContinuousAt (fun ϑ ↦ (I ϑ).det) θ :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin d) (r := 0)).continuous.continuousAt.comp hI_cont
  have hev_pos : ∀ᶠ ϑ in 𝓝 θ, 0 < (I ϑ).det :=
    hdet_cont.eventually (Ioi_mem_nhds hI_det)
  have hev_eq : (fun ϑ ↦ Real.log (π ϑ)) =ᶠ[𝓝 θ]
      (fun ϑ ↦ Real.log c + (1 / 2 : ℝ) * Real.log (I ϑ).det) := by
    filter_upwards [hev_pos] with ϑ hϑ
    rw [hπ ϑ, Real.log_mul hc.ne' (Real.sqrt_pos.mpr hϑ).ne', Real.sqrt_eq_rpow,
      Real.log_rpow hϑ (1 / 2 : ℝ)]
  have hfderiv_eq : fderiv ℝ (fun ϑ ↦ Real.log (π ϑ)) θ =
      (1 / 2 : ℝ) • fderiv ℝ (fun ϑ ↦ Real.log (I ϑ).det) θ := by
    rw [hev_eq.fderiv_eq, fderiv_const_add]
    change fderiv ℝ ((1 / 2 : ℝ) • fun ϑ ↦ Real.log (I ϑ).det) θ = _
    exact congrFun
      (fderiv_const_smul_field (𝕜 := ℝ) (f := fun ϑ ↦ Real.log (I ϑ).det) (1 / 2 : ℝ)) θ
  have hgrad_eq : gradient (fun ϑ ↦ Real.log (π ϑ)) θ =
      (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    simp only [toDual_gradient, map_smul]
    exact hfderiv_eq
  rw [jeffreysCenteredPenaltyGrad_apply, hgrad_eq, sub_self]

/-- **Determinant-proportional prior identity (Riemannian-MAP equivalence with Firth's Jeffreys
penalty)**: if `π(ϑ) = c * det I(ϑ)` (`c > 0`) for continuous `I` with `0 < (I θ).det`, then in the
Jeffreys-volume-centered / Riemannian-MAP convention (penalizing by `log (π / √det I)`) the
penalty gradient equals `(1 / 2) • ∇ log det I(θ)`, matching the gradient of Firth's Jeffreys
log-likelihood penalty `(1 / 2) log det I(θ)` in Euclidean coordinates. -/
theorem jeffreysCenteredPenaltyGrad_eq_half_logDet_of_det {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {I : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (hI_det : 0 < (I θ).det) (hI_cont : ContinuousAt I θ)
    (hπ : ∀ ϑ, π ϑ = c * (I ϑ).det) :
    jeffreysCenteredPenaltyGrad π I θ = (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ := by
  have hdet_cont : ContinuousAt (fun ϑ ↦ (I ϑ).det) θ :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin d) (r := 0)).continuous.continuousAt.comp hI_cont
  have hev_pos : ∀ᶠ ϑ in 𝓝 θ, 0 < (I ϑ).det :=
    hdet_cont.eventually (Ioi_mem_nhds hI_det)
  have hev_eq : (fun ϑ ↦ Real.log (π ϑ)) =ᶠ[𝓝 θ]
      (fun ϑ ↦ Real.log c + Real.log (I ϑ).det) := by
    filter_upwards [hev_pos] with ϑ hϑ
    rw [hπ ϑ, Real.log_mul hc.ne' hϑ.ne']
  have hfderiv_eq : fderiv ℝ (fun ϑ ↦ Real.log (π ϑ)) θ =
      fderiv ℝ (fun ϑ ↦ Real.log (I ϑ).det) θ := by
    rw [hev_eq.fderiv_eq, fderiv_const_add]
  have hgrad_eq : gradient (fun ϑ ↦ Real.log (π ϑ)) θ =
      gradient (fun ϑ ↦ Real.log (I ϑ).det) θ := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    simp only [toDual_gradient]
    exact hfderiv_eq
  rw [jeffreysCenteredPenaltyGrad_apply, hgrad_eq]
  module

end MatrixLogDetGrad

/-- Observed Fisher information operator `-∇²f(θ)` as a continuous linear endomorphism. -/
@[expose] noncomputable def obsInfoCLM {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  -fderiv ℝ (gradient f) θ

/-- Definitional formula for `PaperLib.Statistics.obsInfoCLM`. -/
theorem obsInfoCLM_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    obsInfoCLM f = fun θ ↦ -fderiv ℝ (gradient f) θ :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.obsInfoCLM`. -/
@[simp, grind =]
theorem obsInfoCLM_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    obsInfoCLM f θ = -fderiv ℝ (gradient f) θ :=
  rfl

/-- First-order Taylor remainder of the score map `∇f` between `θ₁` and `θ₂`:
`∇f(θ₂) - ∇f(θ₁) - ∇²f(θ₁)(θ₂ - θ₁)`. -/
@[expose] noncomputable def scoreTaylorRemainder {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient f θ₂ - gradient f θ₁ - fderiv ℝ (gradient f) θ₁ (θ₂ - θ₁)

/-- Definitional formula for `PaperLib.Statistics.scoreTaylorRemainder`. -/
theorem scoreTaylorRemainder_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    scoreTaylorRemainder f = fun θ₁ θ₂ ↦
      gradient f θ₂ - gradient f θ₁ - fderiv ℝ (gradient f) θ₁ (θ₂ - θ₁) :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.scoreTaylorRemainder`. -/
@[simp, grind =]
theorem scoreTaylorRemainder_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    scoreTaylorRemainder f θ₁ θ₂ =
      gradient f θ₂ - gradient f θ₁ - fderiv ℝ (gradient f) θ₁ (θ₂ - θ₁) :=
  rfl

private lemma tendsto_measureReal_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {S A B : ℕ → Set Ω}
    (hsub : ∀ᶠ n in atTop, S n ⊆ A n ∪ B n)
    (hA : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real (S n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hA.add hB)
  filter_upwards [hsub] with n hn
  exact (measureReal_mono hn).trans (measureReal_union_le (A n) (B n))

private lemma tendstoInMeasure_const_add {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {X Y : ℕ → Ω → E} {x₀ y₀ : E}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ x₀))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ y₀)) :
    TendstoInMeasure P (fun n ω ↦ X n ω + Y n ω) atTop (fun _ ↦ x₀ + y₀) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  refine tendsto_measureReal_of_subset_union (Eventually.of_forall fun n ω hω ↦ ?_)
    (hX (ε / 2) (half_pos hε)) (hY (ε / 2) (half_pos hε))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hlt
  have htri : ‖(X n ω + Y n ω) - (x₀ + y₀)‖ ≤ ‖X n ω - x₀‖ + ‖Y n ω - y₀‖ := by
    rw [show (X n ω + Y n ω) - (x₀ + y₀) = (X n ω - x₀) + (Y n ω - y₀) by abel]
    exact norm_add_le _ _
  linarith

private lemma tendstoInMeasure_const_comp_continuousAt {Ω E F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X : ℕ → Ω → E} {x₀ : E} {f : E → F}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ x₀)) (hf : ContinuousAt f x₀) :
    TendstoInMeasure P (fun n ω ↦ f (X n ω)) atTop (fun _ ↦ f x₀) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_) (hX δ hδ_pos)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  exact hω.not_gt (by simpa only [dist_eq_norm] using hδ (by simpa only [dist_eq_norm] using hlt))

private lemma tendstoInMeasure_const_clm_apply {Ω E F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℕ → Ω → E →L[ℝ] F} {L₀ : E →L[ℝ] F} {X : ℕ → Ω → E} {x₀ : E}
    (hL : TendstoInMeasure P L atTop (fun _ ↦ L₀))
    (hX : TendstoInMeasure P X atTop (fun _ ↦ x₀)) :
    TendstoInMeasure P (fun n ω ↦ L n ω (X n ω)) atTop (fun _ ↦ L₀ x₀) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hL hX ⊢
  intro ε hε
  let M : ℝ := max ‖L₀‖ ‖x₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hL₀_le : ‖L₀‖ ≤ M := by dsimp [M]; linarith [le_max_left ‖L₀‖ ‖x₀‖]
  have hx₀_le : ‖x₀‖ ≤ M := by dsimp [M]; linarith [le_max_right ‖L₀‖ ‖x₀‖]
  have h1_le : 1 ≤ M := by dsimp [M]; linarith [le_max_left ‖L₀‖ ‖x₀‖, norm_nonneg L₀]
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine tendsto_measureReal_of_subset_union (Eventually.of_forall fun n ω hω ↦ ?_)
    (hL δ hδ_pos) (hX δ hδ_pos)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hlt
  have hL_lt : ‖L n ω - L₀‖ < δ := hlt.1
  have hX_lt : ‖X n ω - x₀‖ < δ := hlt.2
  have hid : L n ω (X n ω) - L₀ x₀ =
      (L n ω - L₀) (X n ω - x₀) + (L n ω - L₀) x₀ + L₀ (X n ω - x₀) := by
    simp only [sub_apply, map_sub]; abel
  have h1 : ‖(L n ω - L₀) (X n ω - x₀)‖ ≤ δ * δ :=
    ((L n ω - L₀).le_opNorm _).trans (mul_le_mul hL_lt.le hX_lt.le (norm_nonneg _) hδ_pos.le)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h1' : δ * δ ≤ M * δ := mul_le_mul_of_nonneg_right (hδ1.trans h1_le) hδ_pos.le
  have h2 : ‖(L n ω - L₀) x₀‖ ≤ M * δ :=
    ((L n ω - L₀).le_opNorm x₀).trans
      ((mul_le_mul hL_lt.le hx₀_le (norm_nonneg _) hδ_pos.le).trans_eq (mul_comm δ M))
  have hL₀_lt_M : ‖L₀‖ < M := by dsimp [M]; linarith [le_max_left ‖L₀‖ ‖x₀‖]
  have h3 : ‖L₀ (X n ω - x₀)‖ < M * δ :=
    calc ‖L₀ (X n ω - x₀)‖ ≤ ‖L₀‖ * ‖X n ω - x₀‖ := L₀.le_opNorm _
      _ ≤ ‖L₀‖ * δ := mul_le_mul_of_nonneg_left hX_lt.le (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_right hL₀_lt_M hδ_pos
  have htri : ‖L n ω (X n ω) - L₀ x₀‖ ≤
      ‖(L n ω - L₀) (X n ω - x₀)‖ + ‖(L n ω - L₀) x₀‖ + ‖L₀ (X n ω - x₀)‖ := by
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hMδ : M * δ ≤ ε / 3 := by
    calc M * δ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  linarith

private lemma clm_inverse_sub_inverse_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E} (hA : A.IsInvertible) (hB : B.IsInvertible) :
    B.inverse - A.inverse = B.inverse.comp ((A - B).comp A.inverse) := by
  ext x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  have hAA : A (A.inverse x) = x := hA.self_apply_inverse x
  have hBB : B.inverse (B (A.inverse x)) = A.inverse x := hB.inverse_apply_self (A.inverse x)
  rw [hAA, hBB]

private lemma tendstoInMeasure_const_clm_inverse {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℕ → Ω → E →L[ℝ] E} {L₀ : E →L[ℝ] E}
    (hL : TendstoInMeasure P L atTop (fun _ ↦ L₀)) (hL₀ : L₀.IsInvertible) :
    TendstoInMeasure P (fun n ω ↦ (L n ω).inverse) atTop (fun _ ↦ L₀.inverse) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hL ⊢
  intro ε hε
  let M : ℝ := ‖L₀.inverse‖ + 1
  have hM_pos : 0 < M := by positivity
  have hL₀_le : ‖L₀.inverse‖ ≤ M := by dsimp [M]; linarith
  let δ : ℝ := min (1 / (2 * M)) (ε / (2 * M ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_) (hL δ hδ_pos)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hM_mul_half : M * ‖L n ω - L₀‖ ≤ 1 / 2 := by
    calc M * ‖L n ω - L₀‖ ≤ M * (1 / (2 * M)) :=
          mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_left _ _)) hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hM_mul : M * ‖L n ω - L₀‖ < 1 := by linarith
  have hLn_inv : (L n ω).IsInvertible := hL₀.of_mul_norm_sub_lt hL₀_le hM_mul
  have hnorm_inv : ‖(L n ω).inverse‖ ≤ 2 * M := by
    have hbd := hL₀.norm_inverse_le_of_mul_norm_sub_lt hL₀_le hM_mul
    have hhalf : (1 / 2 : ℝ) ≤ 1 - M * ‖L n ω - L₀‖ := by linarith
    calc ‖(L n ω).inverse‖ ≤ M / (1 - M * ‖L n ω - L₀‖) := hbd
      _ ≤ M / (1 / 2) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hhalf
      _ = 2 * M := by ring
  rw [clm_inverse_sub_inverse_eq hL₀ hLn_inv] at hω
  have hcomp_bd : ‖(L n ω).inverse.comp ((L₀ - L n ω).comp L₀.inverse)‖ ≤
      (2 * M) * ‖L n ω - L₀‖ * M := by
    refine ((L n ω).inverse.opNorm_comp_le _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul hnorm_inv ?_ (norm_nonneg _) (by positivity)
    refine ((L₀ - L n ω).opNorm_comp_le _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hL₀_le (norm_nonneg _)
  have h2M2 : (2 * M) * ‖L n ω - L₀‖ * M < ε := by
    calc (2 * M) * ‖L n ω - L₀‖ * M = (2 * M ^ 2) * ‖L n ω - L₀‖ := by ring
      _ < (2 * M ^ 2) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ (2 * M ^ 2) * (ε / (2 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp [hM_pos.ne']
  linarith

private lemma isInvertible_toEuclideanCLM_of_posDef {d : ℕ}
    {I₀ : Matrix (Fin d) (Fin d) ℝ} (hI₀ : I₀.PosDef) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).IsInvertible ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).inverse = Matrix.toEuclideanCLM (𝕜 := ℝ) I₀⁻¹ := by
  have hdet : I₀.det ≠ 0 := hI₀.det_pos.ne'
  let V := I₀.toEuclideanCLE hdet
  have hV : (V : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) I₀ :=
    Matrix.coe_toEuclideanCLE I₀ hdet
  have hinv : (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).IsInvertible := ⟨V, hV⟩
  refine ⟨hinv, ?_⟩
  rw [← hV, ContinuousLinearMap.inverse_equiv]
  ext x
  simp [V]

private lemma smul_clm_inverse_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] E) (v : E) :
    (c • L).inverse v = c⁻¹ • L.inverse v := by
  rw [ContinuousLinearMap.inverse_smul, smul_apply]

private lemma tendsto_measureReal_sub_inv_of_tendstoInMeasure {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hX : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • X n ω) atTop (fun _ ↦ v)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω |
      ε * (n : ℝ)⁻¹ ≤ ‖X n ω - (n : ℝ)⁻¹ • v‖}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX
  intro ε hε
  refine (hX ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have hid : (n : ℝ) • (X n ω - (n : ℝ)⁻¹ • v) = (n : ℝ) • X n ω - v := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hnorm : ‖(n : ℝ) • X n ω - v‖ = (n : ℝ) * ‖X n ω - (n : ℝ)⁻¹ • v‖ := by
    rw [← hid, norm_smul, Real.norm_of_nonneg hn_pos.le]
  rw [hnorm, mul_comm ε (n : ℝ)⁻¹, ← div_eq_inv_mul, div_le_iff₀' hn_pos]

/-- **Post-inversion score-difference asymptotic expansion**: if `θ_mle` and `θ_pen` solve
`∇ℓ_n(θ_mle) = 0` and `∇ℓ_n(θ_pen) + a(θ_pen) = 0`, with `-n⁻¹ • ∇²ℓ_n(θ_mle) →_p I₀`
(`I₀.PosDef`), `θ_mle →_p θ₀`, `θ_pen - θ_mle →_p 0`, `a` continuous at `θ₀`, and
`n • H_n⁻¹ R_n →_p 0` (where `H_n = -∇²ℓ_n(θ_mle)` and
`R_n = ∇ℓ_n(θ_pen) - ∇ℓ_n(θ_mle) - ∇²ℓ_n(θ_mle)(θ_pen - θ_mle)`), then:
1. `n • (θ_pen - θ_mle) →_p I₀⁻¹ a(θ₀)` in measure, and
2. `θ_pen - θ_mle - n⁻¹ • I₀⁻¹ a(θ₀) = o_P(n⁻¹)`. -/
theorem tendsto_estimatorDiff_scaled_inMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    (hI₀ : I₀.PosDef) (ha_cont : ContinuousAt a θ₀)
    (h_mle_score : ∀ n ω, gradient (ℓ n ω) (θ_mle n ω) = 0)
    (h_pen_score : ∀ n ω, gradient (ℓ n ω) (θ_pen n ω) + a (θ_pen n ω) = 0)
    (h_hess_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (ℓ n ω)) (θ_mle n ω))
      atTop (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) I₀))
    (h_mle_cons : TendstoInMeasure P θ_mle atTop (fun _ ↦ θ₀))
    (h_diff_cons : TendstoInMeasure P (fun n ω ↦ θ_pen n ω - θ_mle n ω) atTop 0)
    (h_rem_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) •
        (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
          (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
      atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω |
      ε * (n : ℝ)⁻¹ ≤
        ‖θ_pen n ω - θ_mle n ω - (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀)‖})
      atTop (𝓝 0)) := by
  obtain ⟨hL₀_inv, hL₀_eq⟩ := isInvertible_toEuclideanCLM_of_posDef hI₀
  let K_n : ℕ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun n ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (ℓ n ω)) (θ_mle n ω)
  have hKn_inv : TendstoInMeasure P (fun n ω ↦ (K_n n ω).inverse) atTop
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) I₀⁻¹) :=
    hL₀_eq ▸ tendstoInMeasure_const_clm_inverse h_hess_conv hL₀_inv
  have hpen_cons : TendstoInMeasure P θ_pen atTop (fun _ ↦ θ₀) := by
    have hdiff' : TendstoInMeasure P (fun n ω ↦ θ_pen n ω - θ_mle n ω) atTop (fun _ ↦ 0) :=
      h_diff_cons
    convert tendstoInMeasure_const_add h_mle_cons hdiff' using 1
    · funext n ω; abel
    · funext _; simp
  have ha_conv : TendstoInMeasure P (fun n ω ↦ a (θ_pen n ω)) atTop (fun _ ↦ a θ₀) :=
    tendstoInMeasure_const_comp_continuousAt hpen_cons ha_cont
  have hlead_conv : TendstoInMeasure P
      (fun n ω ↦ (K_n n ω).inverse (a (θ_pen n ω))) atTop
      (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)) := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      tendstoInMeasure_const_clm_apply hKn_inv ha_conv
  have hrhs_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (K_n n ω).inverse (a (θ_pen n ω)) +
        (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
          (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)) := by
    have hrem' : TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
          (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
        atTop (fun _ ↦ 0) := h_rem_conv
    convert tendstoInMeasure_const_add hlead_conv hrem' using 1
    funext _; simp
  let M₀ : ℝ := ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).inverse‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hL₀_le : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) I₀).inverse‖ ≤ M₀ := by
    dsimp [M₀]; linarith
  have h_inv_prob : Tendsto (fun n : ℕ ↦ P.real {ω | (1 / (2 * M₀) : ℝ) ≤
      ‖K_n n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) I₀‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp h_hess_conv) (1 / (2 * M₀)) (by positivity)
  have hmain : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hrhs_conv ⊢
    intro ε hε
    refine tendsto_measureReal_of_subset_union ?_ h_inv_prob (hrhs_conv ε hε)
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hbad : (1 / (2 * M₀) : ℝ) ≤ ‖K_n n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) I₀‖
    · exact Or.inl hbad
    · refine Or.inr ?_
      push Not at hbad
      have hM_mul : M₀ * ‖K_n n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) I₀‖ < 1 := by
        calc M₀ * ‖K_n n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) I₀‖
            < M₀ * (1 / (2 * M₀)) := mul_lt_mul_of_pos_left hbad hM₀_pos
          _ = 1 / 2 := by field_simp [hM₀_pos.ne']
          _ < 1 := by norm_num
      have hKn_isInv : (K_n n ω).IsInvertible :=
        hL₀_inv.of_mul_norm_sub_lt hL₀_le hM_mul
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hKn_eq : K_n n ω = (n : ℝ)⁻¹ • obsInfoCLM (ℓ n ω) (θ_mle n ω) := by
        dsimp only [K_n]
        rw [obsInfoCLM_apply, smul_neg, neg_smul]
      have hobs_eq : obsInfoCLM (ℓ n ω) (θ_mle n ω) = (n : ℝ) • K_n n ω := by
        rw [hKn_eq, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have hobs_isInv : (obsInfoCLM (ℓ n ω) (θ_mle n ω)).IsInvertible :=
        hobs_eq ▸ (ContinuousLinearMap.isInvertible_smul_iff hn_pos.ne').mpr hKn_isInv
      have hR_eq : scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω) =
          obsInfoCLM (ℓ n ω) (θ_mle n ω) (θ_pen n ω - θ_mle n ω) - a (θ_pen n ω) := by
        rw [scoreTaylorRemainder_apply, h_mle_score n ω,
          eq_neg_of_add_eq_zero_left (h_pen_score n ω), obsInfoCLM_apply, neg_apply]
        abel
      have hrem_apply : (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
            (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)) =
          (n : ℝ) • (θ_pen n ω - θ_mle n ω) - (K_n n ω).inverse (a (θ_pen n ω)) := by
        rw [hR_eq, map_sub, hobs_isInv.inverse_apply_self, smul_sub]
        congr 1
        rw [hKn_eq, smul_clm_inverse_apply, inv_inv]
      have hid : (K_n n ω).inverse (a (θ_pen n ω)) +
            (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
              (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)) =
          (n : ℝ) • (θ_pen n ω - θ_mle n ω) := by
        rw [hrem_apply]; abel
      rwa [hid]
  exact ⟨hmain, tendsto_measureReal_sub_inv_of_tendstoInMeasure hmain⟩

private lemma quadratic_score_taylor_remainder_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ x y : EuclideanSpace ℝ (Fin d)} {r M : ℝ}
    (hx : x ∈ Metric.ball θ₀ r) (hy : y ∈ Metric.ball θ₀ r)
    (hg1 : ∀ ϑ ∈ Metric.ball θ₀ r, DifferentiableAt ℝ g ϑ)
    (hg2 : ∀ ϑ ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (fderiv ℝ g) ϑ)
    (hbound : ∀ ϑ ∈ Metric.ball θ₀ r, ‖fderiv ℝ (fderiv ℝ g) ϑ‖ ≤ M) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hM_nn : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ g) x)).trans (hbound x hx)
  have hderiv_diff : ∀ z ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ M * ‖z - x‖ := fun z hz ↦
    (convex_ball θ₀ r).norm_image_sub_le_of_norm_fderiv_le hg2 hbound hx hz
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ g z - g x - fderiv ℝ g x (z - x)
  have hh_deriv : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt h (fderiv ℝ g z - fderiv ℝ g x) (segment ℝ x y) z := by
    intro z hz
    have hz_ball : z ∈ Metric.ball θ₀ r := (convex_ball θ₀ r).segment_subset hx hy hz
    have hg_z : HasFDerivAt g (fderiv ℝ g z) z := (hg1 z hz_ball).hasFDerivAt
    have hlin_z : HasFDerivAt (fun w ↦ fderiv ℝ g x (w - x)) (fderiv ℝ g x) z := by
      have hid : (fun w ↦ fderiv ℝ g x (w - x)) = fun w ↦ fderiv ℝ g x w - fderiv ℝ g x x :=
        funext fun w ↦ map_sub _ w x
      rw [hid]
      exact (ContinuousLinearMap.hasFDerivAt (fderiv ℝ g x) (x := z)).sub_const _
    exact ((hg_z.sub_const (g x)).sub hlin_z).hasFDerivWithinAt
  have hh_bound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ M * ‖y - x‖ := by
    intro z hz
    have hz_ball : z ∈ Metric.ball θ₀ r := (convex_ball θ₀ r).segment_subset hx hy hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hzx : (a • x + b • y) - x = b • (y - x) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; module
    have hnorm_zx : ‖(a • x + b • y) - x‖ ≤ ‖y - x‖ := by
      rw [hzx, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (hderiv_diff _ hz_ball).trans (mul_le_mul_of_nonneg_left hnorm_zx hM_nn)
  have hseg := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hh_bound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hhx : h x = 0 := by simp [h]
  rw [hhx, sub_zero] at hseg
  simpa only [h, sq, mul_assoc] using hseg

/-- **Post-inversion Taylor remainder and scaled estimator difference under a local
third-derivative bound**: if `‖∇²(∇ℓ_n)(ϑ)‖ ≤ C * n` on `Metric.ball θ₀ r` (`0 < r`), and
`θ_mle →_p θ₀`, `θ_pen - θ_mle →_p 0`, `-n⁻¹ • ∇²ℓ_n(θ_mle) →_p I₀` (`I₀.PosDef`),
with `∇ℓ_n(θ_mle) = 0`, `∇ℓ_n(θ_pen) + a(θ_pen) = 0`, and `a` continuous at `θ₀`, then
BOTH `n • (θ_pen - θ_mle) →_p I₀⁻¹ a(θ₀)` AND `n • H_n⁻¹ R_n →_p 0` hold automatically. -/
theorem tendsto_postInversion_taylorRemainder_of_cubicBound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    {r C : ℝ} (hr : 0 < r)
    (h_diff2 : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (gradient (ℓ n ω)) ϑ)
    (h_diff3 : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r,
      DifferentiableAt ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ)
    (h_cubic : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ‖ ≤ C * (n : ℝ))
    (hI₀ : I₀.PosDef) (ha_cont : ContinuousAt a θ₀)
    (h_mle_score : ∀ n ω, gradient (ℓ n ω) (θ_mle n ω) = 0)
    (h_pen_score : ∀ n ω, gradient (ℓ n ω) (θ_pen n ω) + a (θ_pen n ω) = 0)
    (h_hess_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (ℓ n ω)) (θ_mle n ω))
      atTop (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) I₀))
    (h_mle_cons : TendstoInMeasure P θ_mle atTop (fun _ ↦ θ₀))
    (h_diff_cons : TendstoInMeasure P (fun n ω ↦ θ_pen n ω - θ_mle n ω) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) •
        (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
          (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
      atTop 0 := by
  obtain ⟨ω₀, -⟩ := nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  have hC_nn : 0 ≤ C := by
    have h0 := (norm_nonneg (fderiv ℝ (fderiv ℝ (gradient (ℓ 1 ω₀))) θ₀)).trans
      (h_cubic 1 ω₀ θ₀ (Metric.mem_ball_self hr))
    simpa only [Nat.cast_one, mul_one] using h0
  obtain ⟨hL₀_inv, _⟩ := isInvertible_toEuclideanCLM_of_posDef hI₀
  let L₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) I₀
  let K_n : ℕ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun n ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (ℓ n ω)) (θ_mle n ω)
  let M₀ : ℝ := ‖L₀.inverse‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hL₀_le : ‖L₀.inverse‖ ≤ M₀ := by dsimp [M₀]; linarith
  let M : ℝ := 2 * M₀
  have hM_pos : 0 < M := by positivity
  have hpen_cons : TendstoInMeasure P θ_pen atTop (fun _ ↦ θ₀) := by
    have hdiff' : TendstoInMeasure P (fun n ω ↦ θ_pen n ω - θ_mle n ω) atTop (fun _ ↦ 0) :=
      h_diff_cons
    convert tendstoInMeasure_const_add h_mle_cons hdiff' using 1
    · funext n ω; abel
    · funext _; simp
  have h_rem_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) •
        (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
          (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
      atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    obtain ⟨δ_a, hδa_pos, hδa⟩ := Metric.continuousAt_iff.mp ha_cont 1 zero_lt_one
    let K_bd : ℝ := 2 * M * (‖a θ₀‖ + 1)
    have hKbd_nn : 0 ≤ K_bd := by positivity
    let C_lip : ℝ := M * C * K_bd + 1
    have hClip_pos : 0 < C_lip := by positivity
    let δ_diff : ℝ := min (1 / (2 * (M * C + 1))) (min (δ_a / 2) (ε / C_lip))
    have hδdiff_pos : 0 < δ_diff :=
      lt_min (by positivity) (lt_min (half_pos hδa_pos) (div_pos hε hClip_pos))
    have h1 := (tendstoInMeasure_iff_measureReal_norm.mp h_mle_cons) r hr
    have h1_half :=
      (tendstoInMeasure_iff_measureReal_norm.mp h_mle_cons) (δ_a / 2) (half_pos hδa_pos)
    have h2 := (tendstoInMeasure_iff_measureReal_norm.mp hpen_cons) r hr
    have h3 := (tendstoInMeasure_iff_measureReal_norm.mp h_hess_conv)
      (1 / (2 * M₀)) (by positivity)
    have h4 := (tendstoInMeasure_iff_measureReal_norm.mp h_diff_cons) δ_diff hδdiff_pos
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using (((h1.add h1_half).add h2).add h3).add h4)
    filter_upwards [eventually_ge_atTop 1] with n hn
    let E1 := {ω | r ≤ ‖θ_mle n ω - θ₀‖}
    let E1_half := {ω | δ_a / 2 ≤ ‖θ_mle n ω - θ₀‖}
    let E2 := {ω | r ≤ ‖θ_pen n ω - θ₀‖}
    let E3 := {ω | (1 / (2 * M₀) : ℝ) ≤ ‖K_n n ω - L₀‖}
    let E4 := {ω | δ_diff ≤ ‖(θ_pen n ω - θ_mle n ω) - 0‖}
    have hsub : {ω | ε ≤ ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
        (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)) - 0‖} ⊆
        (((E1 ∪ E1_half) ∪ E2) ∪ E3) ∪ E4 := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero] at hω ⊢
      by_contra! hgood
      simp only [E1, E1_half, E2, E3, E4, Set.mem_ofPred_eq, not_le, sub_zero] at hgood
      have hmle_ball : θ_mle n ω ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hgood.1.1.1.1
      have hmle_half : ‖θ_mle n ω - θ₀‖ < δ_a / 2 := hgood.1.1.1.2
      have hpen_ball : θ_pen n ω ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hgood.1.1.2
      have hKn_lt : ‖K_n n ω - L₀‖ < 1 / (2 * M₀) := hgood.1.2
      have hdiff_lt : ‖θ_pen n ω - θ_mle n ω‖ < δ_diff := hgood.2
      have hM_mul_half : M₀ * ‖K_n n ω - L₀‖ < 1 / 2 := by
        calc M₀ * ‖K_n n ω - L₀‖ < M₀ * (1 / (2 * M₀)) := mul_lt_mul_of_pos_left hKn_lt hM₀_pos
          _ = 1 / 2 := by field_simp [hM₀_pos.ne']
      have hM_mul : M₀ * ‖K_n n ω - L₀‖ < 1 := by linarith
      have hKn_isInv : (K_n n ω).IsInvertible :=
        hL₀_inv.of_mul_norm_sub_lt hL₀_le hM_mul
      have hKn_inv_norm : ‖(K_n n ω).inverse‖ ≤ M := by
        have hbd := hL₀_inv.norm_inverse_le_of_mul_norm_sub_lt hL₀_le hM_mul
        have hhalf : (1 / 2 : ℝ) ≤ 1 - M₀ * ‖K_n n ω - L₀‖ := by linarith
        calc ‖(K_n n ω).inverse‖ ≤ M₀ / (1 - M₀ * ‖K_n n ω - L₀‖) := hbd
          _ ≤ M₀ / (1 / 2) := div_le_div_of_nonneg_left hM₀_pos.le (by positivity) hhalf
          _ = M := by dsimp [M]; ring
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hKn_eq : K_n n ω = (n : ℝ)⁻¹ • obsInfoCLM (ℓ n ω) (θ_mle n ω) := by
        dsimp only [K_n]
        rw [obsInfoCLM_apply, smul_neg, neg_smul]
      have hobs_eq : obsInfoCLM (ℓ n ω) (θ_mle n ω) = (n : ℝ) • K_n n ω := by
        rw [hKn_eq, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have hobs_isInv : (obsInfoCLM (ℓ n ω) (θ_mle n ω)).IsInvertible :=
        hobs_eq ▸ (ContinuousLinearMap.isInvertible_smul_iff hn_pos.ne').mpr hKn_isInv
      have hobs_inv_eq : (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse =
          (K_n n ω).inverse := by
        ext v
        simp only [smul_apply]
        rw [hKn_eq, smul_clm_inverse_apply, inv_inv]
      have hrem_norm : ‖scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)‖ ≤
          (C * (n : ℝ)) * ‖θ_pen n ω - θ_mle n ω‖ ^ 2 :=
        quadratic_score_taylor_remainder_le hmle_ball hpen_ball (h_diff2 n ω) (h_diff3 n ω)
          (h_cubic n ω)
      have hpost_rem_le : ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
            (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ ≤
          M * C * ‖θ_pen n ω - θ_mle n ω‖ * ((n : ℝ) * ‖θ_pen n ω - θ_mle n ω‖) := by
        have hstep1 : ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
              (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ =
            ‖(K_n n ω).inverse (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ := by
          rw [← hobs_inv_eq]; simp
        rw [hstep1]
        refine ((K_n n ω).inverse.le_opNorm _).trans ?_
        refine (mul_le_mul hKn_inv_norm hrem_norm (norm_nonneg _) hM_pos.le).trans_eq ?_
        ring
      have hR_eq : scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω) =
          obsInfoCLM (ℓ n ω) (θ_mle n ω) (θ_pen n ω - θ_mle n ω) - a (θ_pen n ω) := by
        rw [scoreTaylorRemainder_apply, h_mle_score n ω,
          eq_neg_of_add_eq_zero_left (h_pen_score n ω), obsInfoCLM_apply, neg_apply]
        abel
      have hdiff_id : (n : ℝ) • (θ_pen n ω - θ_mle n ω) =
          (K_n n ω).inverse (a (θ_pen n ω)) +
            (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
              (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)) := by
        rw [hR_eq, map_sub, hobs_isInv.inverse_apply_self]
        have h1' : (n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse (a (θ_pen n ω)) =
            (K_n n ω).inverse (a (θ_pen n ω)) := by
          have := congrArg
            (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
              T (a (θ_pen n ω))) hobs_inv_eq
          simpa only [smul_apply] using this
        rw [smul_sub (n : ℝ) (θ_pen n ω - θ_mle n ω), h1']
        abel
      have ha_norm : ‖a (θ_pen n ω)‖ ≤ ‖a θ₀‖ + 1 := by
        have hpen_θ₀ : ‖θ_pen n ω - θ₀‖ < δ_a := by
          have h1' : ‖θ_pen n ω - θ₀‖ ≤ ‖θ_pen n ω - θ_mle n ω‖ + ‖θ_mle n ω - θ₀‖ := by
            rw [show θ_pen n ω - θ₀ = (θ_pen n ω - θ_mle n ω) + (θ_mle n ω - θ₀) by abel]
            exact norm_add_le _ _
          have h2' : ‖θ_pen n ω - θ_mle n ω‖ < δ_a / 2 :=
            hdiff_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          linarith
        have hda : ‖a (θ_pen n ω) - a θ₀‖ < 1 := by
          simpa only [dist_eq_norm] using hδa (by simpa only [dist_eq_norm] using hpen_θ₀)
        calc ‖a (θ_pen n ω)‖ = ‖(a (θ_pen n ω) - a θ₀) + a θ₀‖ := by abel_nf
          _ ≤ ‖a (θ_pen n ω) - a θ₀‖ + ‖a θ₀‖ := norm_add_le _ _
          _ ≤ ‖a θ₀‖ + 1 := by linarith
      have hMC_diff : M * C * ‖θ_pen n ω - θ_mle n ω‖ ≤ 1 / 2 := by
        have hMC_nn : 0 ≤ M * C := mul_nonneg hM_pos.le hC_nn
        have hdiff_le1 : ‖θ_pen n ω - θ_mle n ω‖ ≤ 1 / (2 * (M * C + 1)) :=
          hdiff_lt.le.trans (min_le_left _ _)
        calc M * C * ‖θ_pen n ω - θ_mle n ω‖
            ≤ M * C * (1 / (2 * (M * C + 1))) := mul_le_mul_of_nonneg_left hdiff_le1 hMC_nn
          _ ≤ (M * C + 1) * (1 / (2 * (M * C + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp
      have hscaled_bd : ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ ≤ K_bd := by
        have htri : ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ ≤
            ‖(K_n n ω).inverse (a (θ_pen n ω))‖ +
              ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
                (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ := by
          rw [hdiff_id]; exact norm_add_le _ _
        have hfirst : ‖(K_n n ω).inverse (a (θ_pen n ω))‖ ≤ M * (‖a θ₀‖ + 1) :=
          ((K_n n ω).inverse.le_opNorm _).trans
            (mul_le_mul hKn_inv_norm ha_norm (norm_nonneg _) hM_pos.le)
        have hnorm_smul : (n : ℝ) * ‖θ_pen n ω - θ_mle n ω‖ =
            ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn_pos.le]
        have hsec : ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
              (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ ≤
            (1 / 2 : ℝ) * ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ := by
          refine hpost_rem_le.trans ?_
          rw [hnorm_smul]
          exact mul_le_mul_of_nonneg_right hMC_diff (norm_nonneg _)
        dsimp [K_bd]
        linarith
      have hrem_lt : ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
            (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖ < ε := by
        have hnorm_smul : (n : ℝ) * ‖θ_pen n ω - θ_mle n ω‖ =
            ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn_pos.le]
        have hMC_nn : 0 ≤ M * C := mul_nonneg hM_pos.le hC_nn
        have hdiff_eps : ‖θ_pen n ω - θ_mle n ω‖ ≤ ε / C_lip :=
          hdiff_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hle1 : M * C * ‖θ_pen n ω - θ_mle n ω‖ * ((n : ℝ) * ‖θ_pen n ω - θ_mle n ω‖) ≤
            (M * C * K_bd) * (ε / C_lip) := by
          rw [hnorm_smul]
          calc M * C * ‖θ_pen n ω - θ_mle n ω‖ * ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖
              ≤ M * C * (ε / C_lip) * K_bd :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdiff_eps hMC_nn)
                  hscaled_bd (norm_nonneg _) (by positivity)
            _ = (M * C * K_bd) * (ε / C_lip) := by ring
        have hfrac_lt : (M * C * K_bd) / C_lip < 1 := by
          rw [div_lt_one hClip_pos]
          dsimp [C_lip]
          linarith
        calc ‖(n : ℝ) • (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
              (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω))‖
            ≤ M * C * ‖θ_pen n ω - θ_mle n ω‖ * ((n : ℝ) * ‖θ_pen n ω - θ_mle n ω‖) :=
              hpost_rem_le
          _ ≤ (M * C * K_bd) * (ε / C_lip) := hle1
          _ = ε * ((M * C * K_bd) / C_lip) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left hfrac_lt hε
          _ = ε := mul_one ε
      linarith
    refine (measureReal_mono hsub).trans ?_
    calc P.real ((((E1 ∪ E1_half) ∪ E2) ∪ E3) ∪ E4)
        ≤ P.real (((E1 ∪ E1_half) ∪ E2) ∪ E3) + P.real E4 := measureReal_union_le _ _
      _ ≤ (P.real ((E1 ∪ E1_half) ∪ E2) + P.real E3) + P.real E4 :=
          add_le_add_left (measureReal_union_le _ _) _
      _ ≤ ((P.real (E1 ∪ E1_half) + P.real E2) + P.real E3) + P.real E4 :=
          add_le_add_left (add_le_add_left (measureReal_union_le _ _) _) _
      _ ≤ (((P.real E1 + P.real E1_half) + P.real E2) + P.real E3) + P.real E4 :=
          add_le_add_left (add_le_add_left (add_le_add_left (measureReal_union_le _ _) _) _) _
  exact ⟨(tendsto_estimatorDiff_scaled_inMeasure hI₀ ha_cont h_mle_score h_pen_score h_hess_conv
    h_mle_cons h_diff_cons h_rem_conv).1, h_rem_conv⟩

end PenaltyGradientAndScoreDiff

end PaperLib.Statistics

end
