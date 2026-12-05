module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Minimum Rényi Pseudodistance Estimators: Criterion, Equations, and Sandwich Simplification

Parametric estimating-equation and asymptotic variance-covariance theory for minimum Rényi
pseudodistance estimators (MRPDEs) over `EuclideanSpace ℝ ι` (companion to
`PaperLib.InformationTheory.Renyi.Pseudodistance`):

1. **Parametric MRPDE functionals**: `rpdKappa`, `rpdXi`, `rpdBiasVec`, `rpdPsi`, `rpdEstScore`,
   `rpdEmpCriterion`, `rpdJMat`, `rpdSMat`, `rpdKMat`, `rpdSensMat`, and `rpdSandwichCov`.
2. **Gradient, stationarity, and sandwich matrix simplifications**: bias-shift gradient formulas,
   empirical criterion stationarity equivalence, Fisher consistency, symmetry and positive
   semidefiniteness of `rpdSMat`, `rpdKMat`, and `rpdSandwichCov`, sensitivity simplification
   `rpdSensMat_eq_rpdSMat`, score-covariance decomposition `rpdKMat_eq`, and `α = 0` collapse.
3. **Active non-vacuity and sharpness witnesses**: 1D Gaussian location model and 1D exponential
   rate model demonstrating nonzero bias shifts `c_{2α} - c_α ≠ 0`.

## Main declarations

* `ProbabilityTheory.rpdKappa`, `ProbabilityTheory.rpdXi`, `ProbabilityTheory.rpdBiasVec`,
  `ProbabilityTheory.rpdPsi`, `ProbabilityTheory.rpdEstScore`,
  `ProbabilityTheory.rpdEmpCriterion`, `ProbabilityTheory.rpdJMat`, `ProbabilityTheory.rpdSMat`,
  `ProbabilityTheory.rpdKMat`, `ProbabilityTheory.rpdSensMat`,
  `ProbabilityTheory.rpdSandwichCov`.
* `ProbabilityTheory.rpdXi_eq_inv_add_one_smul_grad_rpdKappa`,
  `ProbabilityTheory.rpdBiasVec_eq_grad_log_rpdKappa`,
  `ProbabilityTheory.hasGradientAt_rpdEmpCriterion`,
  `ProbabilityTheory.fderiv_rpdEmpCriterion_eq_zero_iff`,
  `ProbabilityTheory.integral_rpdEstScore_eq_zero`,
  `ProbabilityTheory.rpdSMat_eq_integral_sub`, `ProbabilityTheory.isSymm_rpdSMat`,
  `ProbabilityTheory.posSemidef_rpdSMat`, `ProbabilityTheory.isSymm_rpdKMat`,
  `ProbabilityTheory.posSemidef_rpdKMat`, `ProbabilityTheory.posSemidef_rpdSandwichCov`,
  `ProbabilityTheory.rpdSensMat_eq_rpdSMat`, `ProbabilityTheory.rpdKMat_eq`,
  `ProbabilityTheory.rpdXi_zero_eq_zero`, `ProbabilityTheory.rpdBiasVec_zero_eq_zero`,
  `ProbabilityTheory.rpdSMat_zero_eq_rpdJMat`, `ProbabilityTheory.rpdKMat_zero_eq_rpdJMat`,
  `ProbabilityTheory.rpdSandwichCov_zero_eq`.
* `ProbabilityTheory.exists_mrpde_gaussian_witness`,
  `ProbabilityTheory.exists_rpdBiasVec_exponential_ne_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Parametric MRPDE Definitions and Evaluation API -/

section ParametricDefinitions

section ScalarDefs
variable {ι χ : Type*}

/-- Estimating kernel $\Psi(x; c, \theta) = f_\theta^\alpha(x) (u_\theta(x) - c)$. -/
noncomputable def rpdPsi (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) (x : χ) : EuclideanSpace ℝ ι := (f θ x) ^ α • (u θ x - c)

theorem rpdPsi_def (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) (x : χ) :
    rpdPsi f u c α θ x = (f θ x) ^ α • (u θ x - c) := by
  rw [rpdPsi]

@[simp, grind =] theorem rpdPsi_apply (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) (x : χ) (j : ι) :
    rpdPsi f u c α θ x j = (f θ x) ^ α * (u θ x j - c j) := by
  rw [rpdPsi_def]; rfl

@[simp, grind =] theorem rpdPsi_zero (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (x : χ) : rpdPsi f u c 0 θ x = u θ x - c := by simp [rpdPsi_def]

end ScalarDefs

section MeasureDefs
variable {ι χ : Type*} [MeasurableSpace χ]

/-- Normalization integral $\kappa_\alpha(\theta) = \int f_\theta(x)^{\alpha + 1}\,d\mu(x)$. -/
noncomputable def rpdKappa (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ := ∫ x, (f θ x) ^ (α + 1) ∂μ

theorem rpdKappa_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : rpdKappa μ f α θ = ∫ x, (f θ x) ^ (α + 1) ∂μ := by
  rw [rpdKappa]

@[simp, grind =] theorem rpdKappa_zero (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (θ : EuclideanSpace ℝ ι) : rpdKappa μ f 0 θ = ∫ x, f θ x ∂μ := by simp [rpdKappa_def]

/-- Empirical MRPDE criterion
$\kappa_\alpha(\theta)^{-\alpha/(\alpha+1)} \sum_{i=1}^n f_\theta(X_i)^\alpha$. -/
noncomputable def rpdEmpCriterion (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) {n : ℕ} (X : Fin n → χ) : ℝ :=
  (rpdKappa μ f α θ) ^ (-(α / (α + 1))) * ∑ i : Fin n, (f θ (X i)) ^ α

theorem rpdEmpCriterion_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) {n : ℕ} (X : Fin n → χ) :
    rpdEmpCriterion μ f α θ X =
      (rpdKappa μ f α θ) ^ (-(α / (α + 1))) * ∑ i : Fin n, (f θ (X i)) ^ α := by
  rw [rpdEmpCriterion]

@[simp, grind =] theorem rpdEmpCriterion_zero_sample (μ : Measure χ)
    (f : EuclideanSpace ℝ ι → χ → ℝ) (α : ℝ) (θ : EuclideanSpace ℝ ι) (X : Fin 0 → χ) :
    rpdEmpCriterion μ f α θ X = 0 := by simp [rpdEmpCriterion_def]

@[simp, grind =] theorem rpdEmpCriterion_zero (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (θ : EuclideanSpace ℝ ι) {n : ℕ} (X : Fin n → χ) :
    rpdEmpCriterion μ f 0 θ X = n := by simp [rpdEmpCriterion_def]

/-- Power-weighted Fisher second-moment matrix
$J_\alpha(\theta) = \int f_\theta(x)^{\alpha + 1} u_\theta(x) u_\theta(x)^{\top}\,d\mu(x)$. -/
noncomputable def rpdJMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ x, (f θ x) ^ (α + 1) * u θ x j * u θ x k ∂μ

theorem rpdJMat_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdJMat μ f u α θ = Matrix.of fun j k ↦ ∫ x, (f θ x) ^ (α + 1) * u θ x j * u θ x k ∂μ := by
  rw [rpdJMat]

@[simp, grind =] theorem rpdJMat_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (j k : ι) : rpdJMat μ f u α θ j k = ∫ x, (f θ x) ^ (α + 1) * u θ x j * u θ x k ∂μ := by
  rw [rpdJMat_def]; rfl

end MeasureDefs

section FiniteDimDefs
variable {ι χ : Type*} [MeasurableSpace χ] [Fintype ι]

/-- Weighted score integral
$\xi_\alpha(\theta) = \int f_\theta(x)^{\alpha + 1} u_\theta(x)\,d\mu(x)$. -/
noncomputable def rpdXi (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ∫ x, (f θ x) ^ (α + 1) • u θ x ∂μ

theorem rpdXi_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdXi μ f u α θ = ∫ x, (f θ x) ^ (α + 1) • u θ x ∂μ := by
  rw [rpdXi]

/-- Coordinate evaluation of `ProbabilityTheory.rpdXi` when the integrand is integrable. -/
theorem rpdXi_apply {μ : Measure χ} {f : EuclideanSpace ℝ ι → χ → ℝ}
    {u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι} {α : ℝ} {θ : EuclideanSpace ℝ ι}
    (hξ : Integrable (fun x ↦ (f θ x) ^ (α + 1) • u θ x) μ) (j : ι) :
    rpdXi μ f u α θ j = ∫ x, (f θ x) ^ (α + 1) * u θ x j ∂μ :=
  by rw [rpdXi_def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hξ).symm

/-- Bias-shift vector $c_\alpha(\theta) = \kappa_\alpha(\theta)^{-1} \xi_\alpha(\theta)$. -/
noncomputable def rpdBiasVec (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := (rpdKappa μ f α θ)⁻¹ • rpdXi μ f u α θ

theorem rpdBiasVec_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdBiasVec μ f u α θ = (rpdKappa μ f α θ)⁻¹ • rpdXi μ f u α θ := by
  rw [rpdBiasVec]

@[simp, grind =] theorem rpdBiasVec_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) (j : ι) :
    rpdBiasVec μ f u α θ j = (rpdKappa μ f α θ)⁻¹ * rpdXi μ f u α θ j := by
  rw [rpdBiasVec_def]; rfl

/-- MRPDE estimating function
$\Psi_\alpha(x; \theta) = f_\theta^\alpha(x) (u_\theta(x) - c_\alpha(\theta))$. -/
noncomputable def rpdEstScore (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (x : χ) : EuclideanSpace ℝ ι := rpdPsi f u (rpdBiasVec μ f u α θ) α θ x

theorem rpdEstScore_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (x : χ) : rpdEstScore μ f u α θ x = rpdPsi f u (rpdBiasVec μ f u α θ) α θ x := by
  rw [rpdEstScore]

@[simp, grind =] theorem rpdEstScore_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (x : χ) (j : ι) :
    rpdEstScore μ f u α θ x j = (f θ x) ^ α * (u θ x j - rpdBiasVec μ f u α θ j) := by
  rw [rpdEstScore_def, rpdPsi_apply]

/-- Simplified sensitivity matrix $S_\alpha(\theta) = J_\alpha(\theta) -
\kappa_\alpha(\theta) c_\alpha(\theta) c_\alpha(\theta)^{\top}$. -/
noncomputable def rpdSMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  rpdJMat μ f u α θ -
    rpdKappa μ f α θ • Matrix.of fun j k ↦ rpdBiasVec μ f u α θ j * rpdBiasVec μ f u α θ k

theorem rpdSMat_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdSMat μ f u α θ = rpdJMat μ f u α θ -
      rpdKappa μ f α θ • Matrix.of fun j k ↦ rpdBiasVec μ f u α θ j * rpdBiasVec μ f u α θ k := by
  rw [rpdSMat]

@[simp, grind =] theorem rpdSMat_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (j k : ι) : rpdSMat μ f u α θ j k = rpdJMat μ f u α θ j k -
      rpdKappa μ f α θ * (rpdBiasVec μ f u α θ j * rpdBiasVec μ f u α θ k) := by
  rw [rpdSMat_def]; rfl

/-- Score covariance matrix
$K_\alpha(\theta) = \int f_\theta(x) \Psi_\alpha(x; \theta) \Psi_\alpha(x; \theta)^{\top}\,d\mu(x)$.
-/
noncomputable def rpdKMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ x, f θ x * rpdEstScore μ f u α θ x j * rpdEstScore μ f u α θ x k ∂μ

theorem rpdKMat_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdKMat μ f u α θ = Matrix.of fun j k ↦
      ∫ x, f θ x * rpdEstScore μ f u α θ x j * rpdEstScore μ f u α θ x k ∂μ := by
  rw [rpdKMat]

@[simp, grind =] theorem rpdKMat_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (j k : ι) : rpdKMat μ f u α θ j k =
      ∫ x, f θ x * rpdEstScore μ f u α θ x j * rpdEstScore μ f u α θ x k ∂μ := by
  rw [rpdKMat_def]; rfl

/-- Direct sensitivity matrix
$-\int f_\theta(x) \partial_{\theta_j} \Psi_\alpha(x; \theta)_k\,d\mu(x)$. -/
noncomputable def rpdSensMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ -(∫ x, f θ x * fderiv ℝ (fun t ↦ rpdEstScore μ f u α t x k) θ
    (EuclideanSpace.basisFun ι ℝ j) ∂μ)

theorem rpdSensMat_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdSensMat μ f u α θ = Matrix.of fun j k ↦ -(∫ x, f θ x *
      fderiv ℝ (fun t ↦ rpdEstScore μ f u α t x k) θ (EuclideanSpace.basisFun ι ℝ j) ∂μ) := by
  rw [rpdSensMat]

@[simp, grind =] theorem rpdSensMat_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (j k : ι) : rpdSensMat μ f u α θ j k = -(∫ x, f θ x *
      fderiv ℝ (fun t ↦ rpdEstScore μ f u α t x k) θ (EuclideanSpace.basisFun ι ℝ j) ∂μ) := by
  rw [rpdSensMat_def]; rfl

end FiniteDimDefs

section SandwichDef
variable {ι χ : Type*} [MeasurableSpace χ] [Fintype ι] [DecidableEq ι]

/-- Asymptotic sandwich covariance matrix
$V_\alpha(\theta) = S_\alpha(\theta)^{-1} K_\alpha(\theta) S_\alpha(\theta)^{-1}$. -/
noncomputable def rpdSandwichCov (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (rpdSMat μ f u α θ)⁻¹ * rpdKMat μ f u α θ * (rpdSMat μ f u α θ)⁻¹

theorem rpdSandwichCov_def (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    rpdSandwichCov μ f u α θ =
      (rpdSMat μ f u α θ)⁻¹ * rpdKMat μ f u α θ * (rpdSMat μ f u α θ)⁻¹ := by
  rw [rpdSandwichCov]

@[simp, grind =] theorem rpdSandwichCov_apply (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι)
    (j k : ι) : rpdSandwichCov μ f u α θ j k =
      ((rpdSMat μ f u α θ)⁻¹ * rpdKMat μ f u α θ * (rpdSMat μ f u α θ)⁻¹) j k := by
  rw [rpdSandwichCov_def]

end SandwichDef

end ParametricDefinitions

/-! ### 2. Core MRPDE Identities and Sandwich Matrix Simplification -/

section CoreHelpers

private lemma aestronglyMeasurable_euclideanSpace_of_coords {ι χ : Type*} [MeasurableSpace χ]
    [Finite ι] {μ : Measure χ} {φ : χ → EuclideanSpace ℝ ι}
    (hφ : ∀ j, AEStronglyMeasurable (fun x ↦ φ x j) μ) : AEStronglyMeasurable φ μ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : φ = fun x ↦ ∑ j : ι, φ x j • EuclideanSpace.basisFun ι ℝ j := by
    ext x k; have hrepr := (EuclideanSpace.basisFun ι ℝ).sum_repr' (φ x)
    simp only [EuclideanSpace.basisFun_inner] at hrepr
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) hrepr.symm
  rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hφ j).smul_const _

private lemma posSemidef_of_integral_weight_mul_coord_mul {ι χ : Type*} [MeasurableSpace χ]
    [Finite ι] {μ : Measure χ} {w : χ → ℝ} {a : χ → ι → ℝ}
    (hw_nn : 0 ≤ᵐ[μ] w) (hint : ∀ j k, Integrable (fun x ↦ w x * a x j * a x k) μ) :
    (Matrix.of fun j k ↦ ∫ x, w x * a x j * a x k ∂μ).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext j k; rw [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.of_apply]
    congr 1 with x; ring
  · have hquad : star v ⬝ᵥ Matrix.mulVec (Matrix.of fun j k ↦ ∫ x, w x * a x j * a x k ∂μ) v =
        ∫ x, w x * (∑ j : ι, v j * a x j) ^ 2 ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      simp_rw [← mul_assoc, ← integral_const_mul, mul_assoc, ← integral_mul_const]
      have hsum : ∑ j : ι, ∑ k : ι, ∫ x, v j * (w x * (a x j * a x k)) * v k ∂μ =
          ∫ x, ∑ j : ι, ∑ k : ι, v j * (w x * (a x j * a x k)) * v k ∂μ := by
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ by
            simpa [mul_assoc] using ((hint j k).mul_const (v k)).const_mul (v j)]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum Finset.univ fun k _ ↦ by
          simpa [mul_assoc] using ((hint j k).mul_const (v k)).const_mul (v j)).symm
      rw [hsum]; congr 1 with x; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hquad]; exact integral_nonneg_of_ae (hw_nn.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _))

end CoreHelpers

section CoreMRPDE

variable {ι χ : Type*} [MeasurableSpace χ] [Fintype ι]
variable {μ : Measure χ} {f : EuclideanSpace ℝ ι → χ → ℝ}
  {u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι} {α : ℝ} {θ : EuclideanSpace ℝ ι}

private lemma integrable_euclideanSpace_of_coords {φ : χ → EuclideanSpace ℝ ι}
    (hφ : ∀ j, Integrable (fun x ↦ φ x j) μ) : Integrable φ μ := by
  have hsum : φ = fun x ↦ ∑ j : ι, φ x j • EuclideanSpace.basisFun ι ℝ j := by
    ext x k; have hrepr := (EuclideanSpace.basisFun ι ℝ).sum_repr' (φ x)
    simp only [EuclideanSpace.basisFun_inner] at hrepr
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) hrepr.symm
  rw [hsum]; exact integrable_finsetSum Finset.univ fun j _ ↦ (hφ j).smul_const _

private lemma hasGradientAt_rpow_of_pos {g : EuclideanSpace ℝ ι → ℝ} {g' : EuclideanSpace ℝ ι}
    {t : EuclideanSpace ℝ ι} (p : ℝ) (hg_pos : 0 < g t) (hg : HasGradientAt g g' t) :
    HasGradientAt (fun y ↦ g y ^ p) ((p * g t ^ (p - 1)) • g') t := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')).comp_hasFDerivAt t hg.hasFDerivAt

private lemma hasFDerivAt_density_rpow {g : EuclideanSpace ℝ ι → ℝ} {score : EuclideanSpace ℝ ι}
    {t : EuclideanSpace ℝ ι} (p : ℝ) (hg_pos : 0 < g t) (hg : HasGradientAt g (g t • score) t) :
    HasFDerivAt (fun y ↦ g y ^ p)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) ((p * g t ^ p) • score)) t := by
  have hd := hasGradientAt_rpow_of_pos p hg_pos hg
  have hpow : p * g t ^ (p - 1) * g t = p * g t ^ p := by
    rw [mul_assoc, Real.rpow_sub_one hg_pos.ne' p, div_mul_cancel₀ _ hg_pos.ne']
  rwa [smul_smul, hpow] at hd

private lemma hasGradientAt_rpdKappa {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hu_meas : ∀ j, AEStronglyMeasurable (fun x ↦ u θ x j) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    {b : χ → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ s, |(α + 1) * f t x ^ (α + 1)| * ‖u t x‖ ≤ b x) :
    HasGradientAt (rpdKappa μ f α) ((α + 1) • rpdXi μ f u α θ) θ := by
  let F' : EuclideanSpace ℝ ι → χ → StrongDual ℝ (EuclideanSpace ℝ ι) :=
    fun t x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (((α + 1) * f t x ^ (α + 1)) • u t x)
  have hu_ae := aestronglyMeasurable_euclideanSpace_of_coords hu_meas
  have hF'_meas : AEStronglyMeasurable (F' θ) μ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous.comp_aestronglyMeasurable
      ((hf_int.aestronglyMeasurable.const_mul (α + 1)).smul hu_ae)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (hf_meas.mono fun _ h ↦ (h.aemeasurable.pow_const (α + 1)).aestronglyMeasurable)
    hf_int hF'_meas (hb.mono fun _ hx t ht ↦ by
      simpa [F', LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs] using hx t ht)
    hb_int (hf_pos.mp (hf_grad.mono fun x hgrad hpos t ht ↦
      hasFDerivAt_density_rpow (α + 1) (hpos t ht) (hgrad t ht)))
  have hint_eq : ∫ x, F' θ x ∂μ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) ((α + 1) • rpdXi μ f u α θ) := by
    by_cases hα1 : α + 1 = 0
    · simp [F', hα1]
    · have hξ_int : Integrable (fun x ↦ f θ x ^ (α + 1) • u θ x) μ := by
        refine (hb_int.div_const |α + 1|).mono' (hf_int.aestronglyMeasurable.smul hu_ae) ?_
        filter_upwards [hb] with x hx
        have hxb := hx θ (mem_of_mem_nhds hs)
        rw [norm_smul, Real.norm_eq_abs]; rw [abs_mul, mul_assoc] at hxb
        exact (le_div_iff₀' (abs_pos.mpr hα1)).mpr hxb
      let L : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
        ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toLinearMap,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous⟩
      rw [rpdXi_def, ← integral_smul]
      simpa [F', L, smul_smul] using L.integral_comp_comm (hξ_int.smul (α + 1))
  rw [hasGradientAt_iff_hasFDerivAt, ← hint_eq]; exact hderiv

/-- Gradient relation for `rpdXi`: `rpdXi μ f u α θ = (α + 1)⁻¹ • gradient (rpdKappa μ f α) θ`. -/
theorem rpdXi_eq_inv_add_one_smul_grad_rpdKappa (hα : α + 1 ≠ 0)
    {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hu_meas : ∀ j, AEStronglyMeasurable (fun x ↦ u θ x j) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    {b : χ → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ s, |(α + 1) * f t x ^ (α + 1)| * ‖u t x‖ ≤ b x) :
    rpdXi μ f u α θ = (α + 1)⁻¹ • gradient (rpdKappa μ f α) θ := by
  rw [(hasGradientAt_rpdKappa hs hf_meas hf_int hu_meas hf_pos hf_grad hb_int hb).gradient,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Logarithmic gradient formula for `rpdBiasVec`:
`rpdBiasVec μ f u α θ = (α + 1)⁻¹ • gradient (fun t ↦ Real.log (rpdKappa μ f α t)) θ`. -/
theorem rpdBiasVec_eq_grad_log_rpdKappa (hα : α + 1 ≠ 0) (hκ : rpdKappa μ f α θ ≠ 0)
    {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hu_meas : ∀ j, AEStronglyMeasurable (fun x ↦ u θ x j) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    {b : χ → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ s, |(α + 1) * f t x ^ (α + 1)| * ‖u t x‖ ≤ b x) :
    rpdBiasVec μ f u α θ =
      (α + 1)⁻¹ • gradient (fun t ↦ Real.log (rpdKappa μ f α t)) θ := by
  have hgrad := hasGradientAt_rpdKappa hs hf_meas hf_int hu_meas hf_pos hf_grad hb_int hb
  have hlog : HasGradientAt (fun t ↦ Real.log (rpdKappa μ f α t))
      ((rpdKappa μ f α θ)⁻¹ • ((α + 1) • rpdXi μ f u α θ)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (Real.hasDerivAt_log hκ).comp_hasFDerivAt θ hgrad.hasFDerivAt
  rw [hlog.gradient, smul_smul, smul_smul, mul_comm (α + 1)⁻¹, mul_assoc,
    inv_mul_cancel₀ hα, mul_one, rpdBiasVec_def]

/-- Gradient of the empirical MRPDE criterion at `θ` for `0 < α`. -/
theorem hasGradientAt_rpdEmpCriterion (hα : 0 < α) (hκ_pos : 0 < rpdKappa μ f α θ)
    {n : ℕ} (X : Fin n → χ) (hf_pos : ∀ i, 0 < f θ (X i))
    (hf_grad : ∀ i, HasGradientAt (fun t ↦ f t (X i)) (f θ (X i) • u θ (X i)) θ)
    (hκ_grad : HasGradientAt (rpdKappa μ f α) ((α + 1) • rpdXi μ f u α θ) θ) :
    HasGradientAt (fun t ↦ rpdEmpCriterion μ f α t X)
      ((α * (rpdKappa μ f α θ) ^ (-(α / (α + 1)))) •
        ∑ i : Fin n, rpdEstScore μ f u α θ (X i)) θ := by
  have hα1 : α + 1 ≠ 0 := by positivity
  let q : ℝ := -(α / (α + 1))
  have hw_grad : HasGradientAt (fun t ↦ rpdKappa μ f α t ^ q)
      ((-α * rpdKappa μ f α θ ^ q) • rpdBiasVec μ f u α θ) θ := by
    have hpow := hasGradientAt_rpow_of_pos q hκ_pos hκ_grad
    have hsub : rpdKappa μ f α θ ^ (q - 1) = rpdKappa μ f α θ ^ q * (rpdKappa μ f α θ)⁻¹ := by
      rw [Real.rpow_sub hκ_pos, Real.rpow_one, div_eq_mul_inv]
    have hcoef : (q * rpdKappa μ f α θ ^ (q - 1)) • ((α + 1) • rpdXi μ f u α θ) =
        (-α * rpdKappa μ f α θ ^ q) • rpdBiasVec μ f u α θ := by
      rw [rpdBiasVec_def, smul_smul, smul_smul, hsub]; congr 1; dsimp [q]; field_simp [hα1]
    rwa [hcoef] at hpow
  have hS_grad : HasGradientAt (fun t ↦ ∑ i : Fin n, f t (X i) ^ α)
      (α • ∑ i : Fin n, f θ (X i) ^ α • u θ (X i)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum, Finset.smul_sum]
    convert HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasFDerivAt_density_rpow α (hf_pos i) (hf_grad i) using 2 with i
    rw [← map_smul, smul_smul]
  have hident : rpdKappa μ f α θ ^ q • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        (α • ∑ i : Fin n, f θ (X i) ^ α • u θ (X i)) +
      (∑ i : Fin n, f θ (X i) ^ α) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        ((-α * rpdKappa μ f α θ ^ q) • rpdBiasVec μ f u α θ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        ((α * rpdKappa μ f α θ ^ q) • ∑ i : Fin n, rpdEstScore μ f u α θ (X i)) := by
    have hlhs : rpdKappa μ f α θ ^ q • (α • ∑ i : Fin n, f θ (X i) ^ α • u θ (X i)) =
        ∑ i : Fin n, (α * rpdKappa μ f α θ ^ q * f θ (X i) ^ α) • u θ (X i) := by
      rw [smul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm (rpdKappa μ f α θ ^ q) α]
    have hrhs : (α * rpdKappa μ f α θ ^ q) • ∑ i : Fin n, rpdEstScore μ f u α θ (X i) =
        (∑ i : Fin n, (α * rpdKappa μ f α θ ^ q * f θ (X i) ^ α) • u θ (X i)) -
        (∑ i : Fin n, f θ (X i) ^ α) • ((α * rpdKappa μ f α θ ^ q) • rpdBiasVec μ f u α θ) := by
      simp only [rpdEstScore_def, rpdPsi_def, Finset.smul_sum, smul_smul, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [mul_comm (α * rpdKappa μ f α θ ^ q)]
    rw [← map_smul, ← map_smul, ← map_add]; congr 1
    rw [hlhs, hrhs, sub_eq_add_neg, smul_smul, smul_smul, neg_mul, mul_neg, neg_smul]
  rw [hasGradientAt_iff_hasFDerivAt, ← hident]; exact hw_grad.hasFDerivAt.mul hS_grad.hasFDerivAt

/-- Equivalence between empirical criterion stationarity and the MRPDE estimating equations. -/
theorem fderiv_rpdEmpCriterion_eq_zero_iff (hα : 0 < α) (hκ_pos : 0 < rpdKappa μ f α θ)
    {n : ℕ} (X : Fin n → χ) (hf_pos : ∀ i, 0 < f θ (X i))
    (hf_grad : ∀ i, HasGradientAt (fun t ↦ f t (X i)) (f θ (X i) • u θ (X i)) θ)
    (hκ_grad : HasGradientAt (rpdKappa μ f α) ((α + 1) • rpdXi μ f u α θ) θ) :
    fderiv ℝ (fun t ↦ rpdEmpCriterion μ f α t X) θ = 0 ↔
      ∑ i : Fin n, rpdEstScore μ f u α θ (X i) = 0 := by
  have hgrad := hasGradientAt_rpdEmpCriterion hα hκ_pos X hf_pos hf_grad hκ_grad
  rw [hgrad.hasFDerivAt.fderiv, LinearIsometryEquiv.map_eq_zero_iff, smul_eq_zero]
  simp [(mul_pos hα (Real.rpow_pos_of_pos hκ_pos _)).ne']

/-- **Fisher consistency of the MRPDE estimating equation**:
`∫ x, f θ x • rpdEstScore μ f u α θ x ∂μ = 0`. -/
theorem integral_rpdEstScore_eq_zero (hα : α + 1 ≠ 0) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hκ : rpdKappa μ f α θ ≠ 0) (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (α + 1) • u θ x) μ) :
    ∫ x, f θ x • rpdEstScore μ f u α θ x ∂μ = 0 := by
  have hae : (fun x ↦ f θ x • rpdEstScore μ f u α θ x) =ᵐ[μ]
      fun x ↦ f θ x ^ (α + 1) • u θ x - f θ x ^ (α + 1) • rpdBiasVec μ f u α θ :=
    hf_nn.mono fun x hx ↦ by
      dsimp only
      rw [rpdEstScore_def, rpdPsi_def, smul_sub, smul_sub, smul_smul, smul_smul,
        mul_comm (f θ x), ← Real.rpow_add_one' hx hα]
  rw [integral_congr_ae hae, integral_sub hξ_int (hf_int.smul_const _), integral_smul_const,
    ← rpdKappa_def, ← rpdXi_def, rpdBiasVec_def, smul_smul, mul_inv_cancel₀ hκ, one_smul, sub_self]

private lemma integrable_rpow_mul_sub_mul_sub (p : ℝ) (c : EuclideanSpace ℝ ι)
    (hf_int : Integrable (fun x ↦ f θ x ^ (p + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (p + 1) • u θ x) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (p + 1) * u θ x j * u θ x k) μ) (j k : ι) :
    Integrable (fun x ↦ f θ x ^ (p + 1) * (u θ x j - c j) * (u θ x k - c k)) μ := by
  have hcoord : ∀ m, Integrable (fun x ↦ f θ x ^ (p + 1) * u θ x m) μ := fun m ↦ by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) m).integrable_comp hξ_int
  rw [show (fun x ↦ f θ x ^ (p + 1) * (u θ x j - c j) * (u θ x k - c k)) =
      fun x ↦ f θ x ^ (p + 1) * u θ x j * u θ x k - f θ x ^ (p + 1) * u θ x j * c k -
        c j * (f θ x ^ (p + 1) * u θ x k) + f θ x ^ (p + 1) * (c j * c k) from
      funext fun x ↦ by ring]
  exact (((hJ_int j k).sub ((hcoord j).mul_const (c k))).sub
    ((hcoord k).const_mul (c j))).add (hf_int.mul_const (c j * c k))

private lemma integral_rpow_mul_sub_mul_sub (p : ℝ) (c : EuclideanSpace ℝ ι)
    (hκ : rpdKappa μ f p θ ≠ 0) (hf_int : Integrable (fun x ↦ f θ x ^ (p + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (p + 1) • u θ x) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (p + 1) * u θ x j * u θ x k) μ) (j k : ι) :
    ∫ x, f θ x ^ (p + 1) * (u θ x j - c j) * (u θ x k - c k) ∂μ =
      rpdJMat μ f u p θ j k -
        rpdKappa μ f p θ * (rpdBiasVec μ f u p θ j * rpdBiasVec μ f u p θ k) +
        rpdKappa μ f p θ * ((rpdBiasVec μ f u p θ j - c j) * (rpdBiasVec μ f u p θ k - c k)) := by
  have hcoord : ∀ m, Integrable (fun x ↦ f θ x ^ (p + 1) * u θ x m) μ := fun m ↦ by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) m).integrable_comp hξ_int
  have h1 : Integrable (fun x ↦ f θ x ^ (p + 1) * u θ x j * u θ x k -
      f θ x ^ (p + 1) * u θ x j * c k) μ := (hJ_int j k).sub ((hcoord j).mul_const (c k))
  have h2 : Integrable (fun x ↦ c j * (f θ x ^ (p + 1) * u θ x k) -
      f θ x ^ (p + 1) * (c j * c k)) μ :=
    ((hcoord k).const_mul (c j)).sub (hf_int.mul_const (c j * c k))
  rw [show (fun x ↦ f θ x ^ (p + 1) * (u θ x j - c j) * (u θ x k - c k)) =
      fun x ↦ (f θ x ^ (p + 1) * u θ x j * u θ x k - f θ x ^ (p + 1) * u θ x j * c k) -
        (c j * (f θ x ^ (p + 1) * u θ x k) - f θ x ^ (p + 1) * (c j * c k)) from
      funext fun x ↦ by ring,
    integral_sub h1 h2, integral_sub (hJ_int j k) ((hcoord j).mul_const _),
    integral_sub ((hcoord k).const_mul _) (hf_int.mul_const _),
    integral_mul_const, integral_const_mul, integral_mul_const,
    ← rpdXi_apply hξ_int j, ← rpdXi_apply hξ_int k, ← rpdKappa_def, ← rpdJMat_apply,
    show rpdXi μ f u p θ j = rpdKappa μ f p θ * rpdBiasVec μ f u p θ j from by
      rw [rpdBiasVec_apply, mul_inv_cancel_left₀ hκ],
    show rpdXi μ f u p θ k = rpdKappa μ f p θ * rpdBiasVec μ f u p θ k from by
      rw [rpdBiasVec_apply, mul_inv_cancel_left₀ hκ]]; ring

/-- Centered second-moment representation of `rpdSMat`. -/
theorem rpdSMat_eq_integral_sub (hκ : rpdKappa μ f α θ ≠ 0)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (α + 1) • u θ x) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (α + 1) * u θ x j * u θ x k) μ) :
    rpdSMat μ f u α θ = Matrix.of fun j k ↦
      ∫ x, f θ x ^ (α + 1) * (u θ x j - rpdBiasVec μ f u α θ j) *
        (u θ x k - rpdBiasVec μ f u α θ k) ∂μ := by
  ext j k; simp only [Matrix.of_apply, rpdSMat_apply]
  rw [integral_rpow_mul_sub_mul_sub α (rpdBiasVec μ f u α θ) hκ hf_int hξ_int hJ_int j k]; ring

/-- Symmetry of `rpdSMat`. -/
theorem isSymm_rpdSMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    (rpdSMat μ f u α θ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, rpdSMat_apply, rpdJMat_apply]
  rw [show ∫ x, f θ x ^ (α + 1) * u θ x k * u θ x j ∂μ =
      ∫ x, f θ x ^ (α + 1) * u θ x j * u θ x k ∂μ from integral_congr_ae (ae_of_all _ fun x ↦ by
    ring), mul_comm (rpdBiasVec μ f u α θ k)]

/-- Symmetry of `rpdKMat`. -/
theorem isSymm_rpdKMat (μ : Measure χ) (f : EuclideanSpace ℝ ι → χ → ℝ)
    (u : EuclideanSpace ℝ ι → χ → EuclideanSpace ℝ ι) (α : ℝ) (θ : EuclideanSpace ℝ ι) :
    (rpdKMat μ f u α θ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, rpdKMat_apply]; congr 1 with x; ring

/-- Positive semidefiniteness of `rpdSMat` when `0 ≤ f θ x` a.e. and `rpdKappa μ f α θ ≠ 0`. -/
theorem posSemidef_rpdSMat (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f θ x) (hκ : rpdKappa μ f α θ ≠ 0)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (α + 1) • u θ x) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (α + 1) * u θ x j * u θ x k) μ) :
    (rpdSMat μ f u α θ).PosSemidef := by
  rw [rpdSMat_eq_integral_sub hκ hf_int hξ_int hJ_int]
  exact posSemidef_of_integral_weight_mul_coord_mul (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    (integrable_rpow_mul_sub_mul_sub α (rpdBiasVec μ f u α θ) hf_int hξ_int hJ_int)

/-- Positive semidefiniteness of `rpdKMat` when `0 ≤ f θ x` a.e. -/
theorem posSemidef_rpdKMat (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hK_int : ∀ j k, Integrable
      (fun x ↦ f θ x * rpdEstScore μ f u α θ x j * rpdEstScore μ f u α θ x k) μ) :
    (rpdKMat μ f u α θ).PosSemidef := by
  rw [rpdKMat_def]; exact posSemidef_of_integral_weight_mul_coord_mul hf_nn hK_int

/-- Positive semidefiniteness of `rpdSandwichCov` whenever `rpdKMat` is positive semidefinite. -/
theorem posSemidef_rpdSandwichCov [DecidableEq ι] (hK : (rpdKMat μ f u α θ).PosSemidef) :
    (rpdSandwichCov μ f u α θ).PosSemidef := by
  have hsym : Matrix.conjTranspose (rpdSMat μ f u α θ)⁻¹ = (rpdSMat μ f u α θ)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      (isSymm_rpdSMat μ f u α θ).eq]
  rw [rpdSandwichCov_def, show (rpdSMat μ f u α θ)⁻¹ * rpdKMat μ f u α θ * (rpdSMat μ f u α θ)⁻¹ =
      (rpdSMat μ f u α θ)⁻¹ * rpdKMat μ f u α θ * Matrix.conjTranspose (rpdSMat μ f u α θ)⁻¹ by
    rw [hsym]]
  exact hK.mul_mul_conjTranspose_same _

private lemma hasFDerivAt_rpdXi_apply {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ)
    (hu_meas : ∀ᶠ t in 𝓝 θ, ∀ k, AEStronglyMeasurable (fun x ↦ u t x k) μ)
    (hdu_meas : ∀ k, AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ u y x k) θ) μ)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hξ_int : ∀ k, Integrable (fun x ↦ f θ x ^ (α + 1) * u θ x k) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    (hu_diff : ∀ᵐ x ∂μ, ∀ t ∈ s, ∀ k, DifferentiableAt ℝ (fun y ↦ u y x k) t)
    {b₂ : χ → ℝ} (hb₂_int : Integrable b₂ μ)
    (hb₂ : ∀ᵐ x ∂μ, ∀ t ∈ s, ∀ k, |(α + 1) * f t x ^ (α + 1) * u t x k| * ‖u t x‖ +
      |f t x ^ (α + 1)| * ‖fderiv ℝ (fun y ↦ u y x k) t‖ ≤ b₂ x) (k : ι) :
    HasFDerivAt (fun t ↦ rpdXi μ f u α t k)
      (∫ x, (((α + 1) * f θ x ^ (α + 1) * u θ x k) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (u θ x) +
        f θ x ^ (α + 1) • fderiv ℝ (fun y ↦ u y x k) θ) ∂μ) θ ∧
    Integrable (fun x ↦ ((α + 1) * f θ x ^ (α + 1) * u θ x k) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (u θ x) +
      f θ x ^ (α + 1) • fderiv ℝ (fun y ↦ u y x k) θ) μ ∧
    (∀ j, Integrable (fun x ↦ f θ x ^ (α + 1) *
      fderiv ℝ (fun y ↦ u y x k) θ (EuclideanSpace.basisFun ι ℝ j)) μ) := by
  let G : ι → EuclideanSpace ℝ ι → χ → ℝ := fun m t x ↦ f t x ^ (α + 1) * u t x m
  let G' : ι → EuclideanSpace ℝ ι → χ → StrongDual ℝ (EuclideanSpace ℝ ι) := fun m t x ↦
    ((α + 1) * f t x ^ (α + 1) * u t x m) • InnerProductSpace.toDual ℝ _ (u t x) +
      f t x ^ (α + 1) • fderiv ℝ (fun y ↦ u y x m) t
  have hG'_meas : ∀ m, AEStronglyMeasurable (G' m θ) μ := fun m ↦
    (((hξ_int m).aestronglyMeasurable.const_mul (α + 1)).congr (ae_of_all _ fun x ↦ by
      simp [mul_assoc])).smul ((InnerProductSpace.toDual ℝ _).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_euclideanSpace_of_coords fun j ↦ hu_meas.self_of_nhds j)) |>.add
      (hf_int.aestronglyMeasurable.smul (hdu_meas m))
  have h_bound : ∀ m, ∀ᵐ x ∂μ, ∀ t ∈ s, ‖G' m t x‖ ≤ b₂ x := fun m ↦
    hb₂.mono fun _ hx t ht ↦ (norm_add_le _ _).trans
      (by simpa only [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using hx t ht m)
  have h_diff : ∀ m, ∀ᵐ x ∂μ, ∀ t ∈ s, HasFDerivAt (fun y ↦ G m y x) (G' m t x) t := fun m ↦ by
    filter_upwards [hf_pos, hf_grad, hu_diff] with x hpos hgrad hdu t ht
    have hprod := (hasFDerivAt_density_rpow (α + 1) (hpos t ht) (hgrad t ht)).mul
      ((hdu t ht m).hasFDerivAt)
    convert hprod using 1; ext v
    simp only [G', add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hf_meas.and hu_meas))
  have hev_eq : (fun t ↦ rpdXi μ f u α t k) =ᶠ[𝓝 θ] fun t ↦ ∫ x, G k t x ∂μ := by
    filter_upwards [Metric.ball_mem_nhds θ hδ_pos] with t ht
    refine rpdXi_apply (integrable_euclideanSpace_of_coords fun m ↦ ?_) k
    refine ((hξ_int m).norm.add (hb₂_int.abs.mul_const δ)).mono'
      ((((hδ ht).2.1.aemeasurable.pow_const (α + 1)).aestronglyMeasurable).mul ((hδ ht).2.2 m)) ?_
    filter_upwards [h_diff m, h_bound m] with x hdx hbx
    have hmv := (convex_ball θ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hdx y (hδ hy).1).hasFDerivWithinAt)
      (fun y hy ↦ hbx y (hδ hy).1) (Metric.mem_ball_self hδ_pos) ht
    have hbx0 := (norm_nonneg _).trans (hbx θ (hδ (Metric.mem_ball_self hδ_pos)).1)
    have hsub : ‖G m t x - G m θ x‖ ≤ |b₂ x| * δ := by
      rw [abs_of_nonneg hbx0]
      exact hmv.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp ht).le hbx0)
    calc ‖G m t x‖ = ‖G m θ x + (G m t x - G m θ x)‖ := by ring_nf
      _ ≤ ‖G m θ x‖ + ‖G m t x - G m θ x‖ := norm_add_le _ _
      _ ≤ ‖G m θ x‖ + |b₂ x| * δ := add_le_add_right hsub _
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    ((hf_meas.and hu_meas).mono fun _ ⟨hfm, hum⟩ ↦
      ((hfm.aemeasurable.pow_const (α + 1)).aestronglyMeasurable).mul (hum k))
    (hξ_int k) (hG'_meas k) (h_bound k) hb₂_int (h_diff k)
  have hG'_int : Integrable (G' k θ) μ :=
    hb₂_int.mono' (hG'_meas k) ((h_bound k).mono fun _ hx ↦ hx θ (mem_of_mem_nhds hs))
  have hdu_int : ∀ j, Integrable (fun x ↦ f θ x ^ (α + 1) *
      fderiv ℝ (fun y ↦ u y x k) θ (EuclideanSpace.basisFun ι ℝ j)) μ := fun j ↦ by
    refine hb₂_int.mono' (hf_int.aestronglyMeasurable.mul
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun ι ℝ j)).continuous.comp_aestronglyMeasurable (hdu_meas k))) ?_
    filter_upwards [hb₂] with x hx
    have hle : ‖f θ x ^ (α + 1) * fderiv ℝ (fun y ↦ u y x k) θ
        (EuclideanSpace.basisFun ι ℝ j)‖ ≤ |f θ x ^ (α + 1)| * ‖fderiv ℝ (fun y ↦ u y x k) θ‖ := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa [(EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one j] using
          (fderiv ℝ (fun y ↦ u y x k) θ).le_opNorm (EuclideanSpace.basisFun ι ℝ j)) (abs_nonneg _)
    exact hle.trans (le_add_of_nonneg_left (by positivity) |>.trans (hx θ (mem_of_mem_nhds hs) k))
  exact ⟨hderiv.congr_of_eventuallyEq hev_eq, hG'_int, hdu_int⟩

/-- **Sensitivity Matrix Simplification**:
`rpdSensMat μ f u α θ = rpdSMat μ f u α θ`. -/
theorem rpdSensMat_eq_rpdSMat (hκ : rpdKappa μ f α θ ≠ 0)
    {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ)
    (hu_meas : ∀ᶠ t in 𝓝 θ, ∀ k, AEStronglyMeasurable (fun x ↦ u t x k) μ)
    (hdu_meas : ∀ k, AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ u y x k) θ) μ)
    (hf_int : Integrable (fun x ↦ f θ x ^ (α + 1)) μ)
    (hξ_int : ∀ k, Integrable (fun x ↦ f θ x ^ (α + 1) * u θ x k) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (α + 1) * u θ x j * u θ x k) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    (hu_diff : ∀ᵐ x ∂μ, ∀ t ∈ s, ∀ k, DifferentiableAt ℝ (fun y ↦ u y x k) t)
    {b₁ b₂ : χ → ℝ} (hb₁_int : Integrable b₁ μ) (hb₂_int : Integrable b₂ μ)
    (hb₁ : ∀ᵐ x ∂μ, ∀ t ∈ s, |(α + 1) * f t x ^ (α + 1)| * ‖u t x‖ ≤ b₁ x)
    (hb₂ : ∀ᵐ x ∂μ, ∀ t ∈ s, ∀ k, |(α + 1) * f t x ^ (α + 1) * u t x k| * ‖u t x‖ +
      |f t x ^ (α + 1)| * ‖fderiv ℝ (fun y ↦ u y x k) t‖ ≤ b₂ x) :
    rpdSensMat μ f u α θ = rpdSMat μ f u α θ := by
  have hκ_grad := hasGradientAt_rpdKappa hs hf_meas hf_int
    (fun k ↦ hu_meas.self_of_nhds k) hf_pos hf_grad hb₁_int hb₁
  have hξ_vec_int : Integrable (fun x ↦ f θ x ^ (α + 1) • u θ x) μ :=
    integrable_euclideanSpace_of_coords (φ := fun x ↦ f θ x ^ (α + 1) • u θ x) hξ_int
  ext j k; simp only [rpdSensMat_apply, rpdSMat_apply, rpdJMat_apply]
  obtain ⟨hξ_deriv, hG'_int, hdu_int⟩ := hasFDerivAt_rpdXi_apply hs hf_meas hu_meas hdu_meas
    hf_int hξ_int hf_pos hf_grad hu_diff hb₂_int hb₂ k
  let c_k : EuclideanSpace ℝ ι → ℝ := fun t ↦ rpdBiasVec μ f u α t k
  have hc_deriv : HasFDerivAt c_k (fderiv ℝ c_k θ) θ :=
    (((hasDerivAt_inv hκ).comp_hasFDerivAt θ hκ_grad.hasFDerivAt).mul
      hξ_deriv).differentiableAt.hasFDerivAt
  set c' : StrongDual ℝ (EuclideanSpace ℝ ι) := fderiv ℝ c_k θ
  have hprod_eq : (fun t ↦ rpdXi μ f u α t k) =ᶠ[𝓝 θ] fun t ↦ rpdKappa μ f α t * c_k t := by
    filter_upwards [hκ_grad.continuousAt.eventually_ne hκ] with t ht
    simp [c_k, rpdBiasVec_apply, mul_inv_cancel_left₀ ht]
  have he_j := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
      L (EuclideanSpace.basisFun ι ℝ j))
    (((hκ_grad.hasFDerivAt.mul hc_deriv).congr_of_eventuallyEq hprod_eq).unique hξ_deriv)
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real] at he_j
  have he_rhs : (∫ x, ((α + 1) * f θ x ^ (α + 1) * u θ x k) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (u θ x) +
      f θ x ^ (α + 1) • fderiv ℝ (fun y ↦ u y x k) θ ∂μ) (EuclideanSpace.basisFun ι ℝ j) =
      (α + 1) * (∫ x, f θ x ^ (α + 1) * u θ x j * u θ x k ∂μ) +
        ∫ x, f θ x ^ (α + 1) * fderiv ℝ (fun y ↦ u y x k) θ
          (EuclideanSpace.basisFun ι ℝ j) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hG'_int]
    have heval : (fun x ↦ (((α + 1) * f θ x ^ (α + 1) * u θ x k) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (u θ x) +
        f θ x ^ (α + 1) • fderiv ℝ (fun y ↦ u y x k) θ) (EuclideanSpace.basisFun ι ℝ j)) =
        fun x ↦ (α + 1) * (f θ x ^ (α + 1) * u θ x j * u θ x k) +
          f θ x ^ (α + 1) * fderiv ℝ (fun y ↦ u y x k) θ
            (EuclideanSpace.basisFun ι ℝ j) := by
      ext x; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real]; ring
    rw [heval, integral_add ((hJ_int j k).const_mul (α + 1)) (hdu_int j), integral_const_mul]
  rw [he_rhs] at he_j
  have hΨ_ae : (fun x ↦ f θ x * fderiv ℝ (fun t ↦ rpdEstScore μ f u α t x k) θ
        (EuclideanSpace.basisFun ι ℝ j)) =ᵐ[μ]
      fun x ↦ α * (f θ x ^ (α + 1) * u θ x j * u θ x k) -
        (α * rpdBiasVec μ f u α θ k) * (f θ x ^ (α + 1) * u θ x j) +
        f θ x ^ (α + 1) * fderiv ℝ (fun y ↦ u y x k) θ (EuclideanSpace.basisFun ι ℝ j) -
        c' (EuclideanSpace.basisFun ι ℝ j) * f θ x ^ (α + 1) := by
    filter_upwards [hf_pos, hf_grad, hu_diff] with x hpos hgrad hdu
    have hfx := hpos θ (mem_of_mem_nhds hs)
    have hfa := hasFDerivAt_density_rpow α hfx (hgrad θ (mem_of_mem_nhds hs))
    have hud := (hdu θ (mem_of_mem_nhds hs) k).hasFDerivAt
    have hscore : HasFDerivAt (fun t ↦ rpdEstScore μ f u α t x k)
        (f θ x ^ α • (fderiv ℝ (fun y ↦ u y x k) θ - c') +
          (u θ x k - c_k θ) • InnerProductSpace.toDual ℝ _ ((α * f θ x ^ α) • u θ x)) θ :=
      hfa.mul (hud.sub hc_deriv)
    rw [hscore.fderiv]
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_basisFun_real]
    have hpow1 : f θ x * f θ x ^ α = f θ x ^ (α + 1) := by
      rw [mul_comm, Real.rpow_add_one hfx.ne' α]
    calc
      f θ x * (f θ x ^ α * (fderiv ℝ (fun y ↦ u y x k) θ (EuclideanSpace.basisFun ι ℝ j) -
            c' (EuclideanSpace.basisFun ι ℝ j)) +
          (u θ x k - c_k θ) * (α * f θ x ^ α * u θ x j))
          = α * ((f θ x * f θ x ^ α) * u θ x j * u θ x k) -
              (α * c_k θ) * ((f θ x * f θ x ^ α) * u θ x j) +
              (f θ x * f θ x ^ α) * fderiv ℝ (fun y ↦ u y x k) θ
                (EuclideanSpace.basisFun ι ℝ j) -
              c' (EuclideanSpace.basisFun ι ℝ j) * (f θ x * f θ x ^ α) := by ring
      _ = _ := by rw [hpow1]
  have hI_sub : Integrable (fun x ↦ α * (f θ x ^ (α + 1) * u θ x j * u θ x k) -
      (α * rpdBiasVec μ f u α θ k) * (f θ x ^ (α + 1) * u θ x j)) μ :=
    ((hJ_int j k).const_mul α).sub ((hξ_int j).const_mul _)
  have hI_add : Integrable (fun x ↦ (α * (f θ x ^ (α + 1) * u θ x j * u θ x k) -
        (α * rpdBiasVec μ f u α θ k) * (f θ x ^ (α + 1) * u θ x j)) +
      f θ x ^ (α + 1) * fderiv ℝ (fun y ↦ u y x k) θ (EuclideanSpace.basisFun ι ℝ j)) μ :=
    hI_sub.add (hdu_int j)
  rw [integral_congr_ae hΨ_ae, integral_sub hI_add (hf_int.const_mul _),
    integral_add hI_sub (hdu_int j),
    integral_sub ((hJ_int j k).const_mul α) ((hξ_int j).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← rpdXi_apply hξ_vec_int j, ← rpdKappa_def]
  have hξj : rpdXi μ f u α θ j = rpdKappa μ f α θ * rpdBiasVec μ f u α θ j := by
    rw [rpdBiasVec_apply, mul_inv_cancel_left₀ hκ]
  simp only [PiLp.smul_apply, smul_eq_mul] at he_j
  rw [hξj] at he_j ⊢; linarith

/-- **Score Covariance Matrix Simplification**:
$K_\alpha(\theta) = S_{2\alpha}(\theta) + \kappa_{2\alpha}(\theta)
(c_{2\alpha}(\theta) - c_\alpha(\theta))(c_{2\alpha}(\theta) - c_\alpha(\theta))^{\top}$. -/
theorem rpdKMat_eq (hα : 0 ≤ α) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hκ2 : rpdKappa μ f (2 * α) θ ≠ 0)
    (hf_int : Integrable (fun x ↦ f θ x ^ (2 * α + 1)) μ)
    (hξ_int : Integrable (fun x ↦ f θ x ^ (2 * α + 1) • u θ x) μ)
    (hJ_int : ∀ j k, Integrable (fun x ↦ f θ x ^ (2 * α + 1) * u θ x j * u θ x k) μ) :
    rpdKMat μ f u α θ = rpdSMat μ f u (2 * α) θ + rpdKappa μ f (2 * α) θ • Matrix.of fun j k ↦
      (rpdBiasVec μ f u (2 * α) θ j - rpdBiasVec μ f u α θ j) *
        (rpdBiasVec μ f u (2 * α) θ k - rpdBiasVec μ f u α θ k) := by
  have hae_pow : ∀ᵐ x ∂μ, f θ x * f θ x ^ α * f θ x ^ α = f θ x ^ (2 * α + 1) :=
    hf_nn.mono fun x hx ↦ by
      rcases hx.eq_or_lt with h0 | hxp
      · rw [← h0, zero_mul, zero_mul, Real.zero_rpow (by positivity)]
      · rw [mul_assoc, ← Real.rpow_add hxp, mul_comm (f θ x), ← Real.rpow_add_one hxp.ne' (α + α),
          two_mul]
  ext j k
  simp only [rpdKMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hint_eq : ∫ x, f θ x * rpdEstScore μ f u α θ x j * rpdEstScore μ f u α θ x k ∂μ =
      ∫ x, f θ x ^ (2 * α + 1) * (u θ x j - rpdBiasVec μ f u α θ j) *
        (u θ x k - rpdBiasVec μ f u α θ k) ∂μ := by
    refine integral_congr_ae (hae_pow.mono fun x hx ↦ ?_)
    simp only [rpdEstScore_apply]
    calc
      f θ x * (f θ x ^ α * (u θ x j - rpdBiasVec μ f u α θ j)) *
          (f θ x ^ α * (u θ x k - rpdBiasVec μ f u α θ k))
          = (f θ x * f θ x ^ α * f θ x ^ α) * (u θ x j - rpdBiasVec μ f u α θ j) *
              (u θ x k - rpdBiasVec μ f u α θ k) := by ring
      _ = _ := by rw [hx]
  rw [hint_eq,
    integral_rpow_mul_sub_mul_sub (2 * α) (rpdBiasVec μ f u α θ) hκ2 hf_int hξ_int hJ_int j k]
  rfl

/-! #### Zero-Order (`α = 0`) Specialization -/

/-- At `α = 0`, `rpdXi μ f u 0 θ = 0` when `∫ f(t, x) dμ = 1` near `θ`. -/
theorem rpdXi_zero_eq_zero {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f t x ∂μ = 1)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ) (hf_int : Integrable (f θ) μ)
    (hu_meas : ∀ j, AEStronglyMeasurable (fun x ↦ u θ x j) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    {b : χ → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ s, |f t x| * ‖u t x‖ ≤ b x) :
    rpdXi μ f u 0 θ = 0 := by
  have hgrad := hasGradientAt_rpdKappa (α := (0 : ℝ)) hs hf_meas
    (by simpa using hf_int) hu_meas hf_pos hf_grad hb_int
    (hb.mono fun _ hx t ht ↦ by simpa using hx t ht)
  have hconst : HasGradientAt (rpdKappa μ f 0) 0 θ :=
    (hasGradientAt_const θ (1 : ℝ)).congr_of_eventuallyEq
      (hmass.mono fun t ht ↦ by simpa [rpdKappa_zero] using ht)
  simpa using hgrad.unique hconst

/-- At `α = 0`, `rpdBiasVec μ f u 0 θ = 0` when `∫ f(t, x) dμ = 1` near `θ`. -/
theorem rpdBiasVec_zero_eq_zero {s : Set (EuclideanSpace ℝ ι)} (hs : s ∈ 𝓝 θ)
    (hmass : ∀ᶠ t in 𝓝 θ, ∫ x, f t x ∂μ = 1)
    (hf_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (f t) μ) (hf_int : Integrable (f θ) μ)
    (hu_meas : ∀ j, AEStronglyMeasurable (fun x ↦ u θ x j) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ t ∈ s, 0 < f t x)
    (hf_grad : ∀ᵐ x ∂μ, ∀ t ∈ s, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t)
    {b : χ → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ s, |f t x| * ‖u t x‖ ≤ b x) :
    rpdBiasVec μ f u 0 θ = 0 := by
  rw [rpdBiasVec_def, rpdXi_zero_eq_zero hs hmass hf_meas hf_int hu_meas hf_pos hf_grad hb_int hb,
    smul_zero]

/-- At `α = 0`, `rpdSMat μ f u 0 θ = rpdJMat μ f u 0 θ` when `rpdBiasVec μ f u 0 θ = 0`. -/
theorem rpdSMat_zero_eq_rpdJMat (hc0 : rpdBiasVec μ f u 0 θ = 0) :
    rpdSMat μ f u 0 θ = rpdJMat μ f u 0 θ := by ext j k; simp [rpdSMat_apply, hc0]

/-- At `α = 0`, `rpdKMat μ f u 0 θ = rpdJMat μ f u 0 θ` when `rpdBiasVec μ f u 0 θ = 0`. -/
theorem rpdKMat_zero_eq_rpdJMat (hc0 : rpdBiasVec μ f u 0 θ = 0) :
    rpdKMat μ f u 0 θ = rpdJMat μ f u 0 θ := by
  ext j k; simp [rpdKMat_apply, rpdJMat_apply, rpdEstScore_apply, hc0]

/-- At `α = 0`, `rpdSandwichCov μ f u 0 θ = (rpdJMat μ f u 0 θ)⁻¹`. -/
theorem rpdSandwichCov_zero_eq [DecidableEq ι] (hc0 : rpdBiasVec μ f u 0 θ = 0)
    (hJ : IsUnit (rpdJMat μ f u 0 θ).det) :
    rpdSandwichCov μ f u 0 θ = (rpdJMat μ f u 0 θ)⁻¹ := by
  rw [rpdSandwichCov_def, rpdSMat_zero_eq_rpdJMat hc0, rpdKMat_zero_eq_rpdJMat hc0,
    Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]

end CoreMRPDE

/-! ### 3. Active Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

private lemma gaussianPDFReal_rpow_eq (m : ℝ) {α : ℝ} (hα : -1 < α) (x : ℝ) :
    gaussianPDFReal m 1 x ^ (α + 1) =
      (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) *
        gaussianPDFReal m (Real.toNNReal (α + 1)⁻¹) x := by
  have hα1 : 0 < α + 1 := by linarith
  have h2π : 0 < 2 * Real.pi := by positivity
  have hv : (Real.toNNReal (α + 1)⁻¹ : ℝ) = (α + 1)⁻¹ := Real.coe_toNNReal _ (by positivity)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, hv]
  rw [Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le,
    Real.inv_rpow (Real.sqrt_nonneg _), ← Real.rpow_neg (Real.sqrt_nonneg _),
    ← Real.exp_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul h2π.le]
  have hsq2 : (Real.sqrt (2 * Real.pi * (α + 1)⁻¹))⁻¹ =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (α + 1) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul h2π.le, Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_eq_rpow, mul_inv,
      ← Real.rpow_neg h2π.le, inv_inv]
  have hcoef : (2 * Real.pi) ^ (1 / 2 * -(α + 1)) =
      (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) *
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (α + 1) ^ (1 / 2 : ℝ)) := by
    have ha : (α + 1) ^ (-(1 / 2 : ℝ)) * (α + 1) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hα1]; norm_num
    have hp : (2 * Real.pi) ^ (-α / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi) ^ (1 / 2 * -(α + 1)) := by rw [← Real.rpow_add h2π]; congr 1; ring
    calc (2 * Real.pi) ^ (1 / 2 * -(α + 1))
        = (2 * Real.pi) ^ (-α / 2) * 1 * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by rw [mul_one, hp]
      _ = (2 * Real.pi) ^ (-α / 2) * ((α + 1) ^ (-(1 / 2 : ℝ)) * (α + 1) ^ (1 / 2 : ℝ)) *
            (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by rw [ha]
      _ = _ := by ring
  rw [hsq2, hcoef, show -(x - m) ^ 2 / 2 * (α + 1) = -(x - m) ^ 2 / (2 * (α + 1)⁻¹) by
    field_simp [hα1.ne']]; ring

private lemma integrable_gaussianPDFReal_rpow_mul_poly (m : ℝ) {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal m 1 x ^ (α + 1) * (x - m) ^ k) volume := by
  have hα1 : 0 < α + 1 := by linarith
  let v : ℝ≥0 := Real.toNNReal (α + 1)⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hα1)).ne'
  have hsq : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hle : Integrable (fun x : ℝ ↦
      Real.sqrt (2 * Real.pi * (v : ℝ)) * (gaussianPDFReal m v x * (x - m) ^ k)) volume := by
    have hp : Integrable (fun x : ℝ ↦
        ((Polynomial.X - Polynomial.C m) ^ k).eval x *
          Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)))) volume :=
      TauCeti.integrable_eval_mul_gaussianEnvelope m _ hv
    refine hp.congr (ae_of_all _ fun x ↦ ?_)
    simp only [gaussianPDFReal, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]; field_simp [hsq]
  refine (hle.const_mul (((2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ))) *
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [gaussianPDFReal_rpow_eq m hα x]
  change _ = ((2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ))) * gaussianPDFReal m v x *
    (x - m) ^ k
  field_simp [hsq]

private noncomputable def gaussLocF (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) : ℝ :=
  gaussianPDFReal (θ 0) 1 x

private noncomputable def gaussLocU (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    EuclideanSpace ℝ (Fin 1) := (x - θ 0) • EuclideanSpace.basisFun (Fin 1) ℝ 0

private lemma gaussLoc_hasGradientAt (x : ℝ) (t : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y ↦ gaussLocF y x) (gaussLocF t x • gaussLocU t x) t := by
  have hcoord0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) t := by
    have hlin : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
        fun y ↦ inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) y :=
      funext fun y ↦ (EuclideanSpace.basisFun_inner (Fin 1) ℝ y 0).symm
    rw [hlin, hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin 1) ℝ 0)).hasFDerivAt
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ x - y 0)
      (-InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin 1) ℝ 0)) t := by
    convert (hasFDerivAt_const x t).sub hcoord0.hasFDerivAt using 1; ext v; simp
  have hshift : (fun y : EuclideanSpace ℝ (Fin 1) ↦ gaussLocF y x) =
      gaussianPDFReal 0 1 ∘ fun y ↦ x - y 0 :=
    funext fun y ↦ by simpa [gaussLocF] using (gaussianPDFReal_sub (μ := 0) (v := 1) x (y 0)).symm
  have h1 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x - t 0)).comp_hasFDerivAt t hsub
  rw [hshift, hasGradientAt_iff_hasFDerivAt]; convert h1 using 1; ext v
  have hf_eq : gaussianPDFReal 0 1 (x - t 0) = gaussLocF t x := by
    simpa [gaussLocF] using gaussianPDFReal_sub (μ := 0) (v := 1) x (t 0)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    NNReal.coe_one, div_one, sub_zero, hf_eq, gaussLocU, real_inner_smul_left,
    EuclideanSpace.basisFun_inner, neg_apply]; ring

private lemma gaussLoc_rpdKappa {α : ℝ} (hα : -1 < α) (t : EuclideanSpace ℝ (Fin 1)) :
    rpdKappa volume gaussLocF α t = (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) := by
  have hv : Real.toNNReal (α + 1)⁻¹ ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr (by linarith))).ne'
  rw [rpdKappa_def]
  simp_rw [show ∀ x, gaussLocF t x ^ (α + 1) = (2 * Real.pi) ^ (-α / 2) *
    (α + 1) ^ (-(1 / 2 : ℝ)) * gaussianPDFReal (t 0) (Real.toNNReal (α + 1)⁻¹) x from fun x ↦
    gaussianPDFReal_rpow_eq (t 0) hα x]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one (t 0) hv, mul_one]

private lemma gaussLoc_rpdXi {α : ℝ} (hα : -1 < α) (t : EuclideanSpace ℝ (Fin 1)) :
    rpdXi volume gaussLocF gaussLocU α t = 0 := by
  have hint : Integrable (fun x ↦ gaussLocF t x ^ (α + 1) • gaussLocU t x) volume :=
    integrable_euclideanSpace_of_coords fun j ↦ by
      fin_cases j; simpa [gaussLocF, gaussLocU, EuclideanSpace.basisFun_apply] using
        integrable_gaussianPDFReal_rpow_mul_poly (t 0) hα 1
  ext j; fin_cases j; change (rpdXi volume gaussLocF gaussLocU α t) 0 = 0
  rw [rpdXi_apply hint 0]
  have hev : (fun x : ℝ ↦ gaussLocF t x ^ (α + 1) * gaussLocU t x 0) =
      fun x : ℝ ↦ (fun y : ℝ ↦ gaussianPDFReal 0 1 y ^ (α + 1) * y) (x - t 0) :=
    funext fun x ↦ by simp [gaussLocF, gaussLocU, EuclideanSpace.basisFun_apply, gaussianPDFReal]
  have hneg : ∫ y : ℝ, gaussianPDFReal 0 1 y ^ (α + 1) * y =
      -(∫ y : ℝ, gaussianPDFReal 0 1 y ^ (α + 1) * y) := by
    calc ∫ y : ℝ, gaussianPDFReal 0 1 y ^ (α + 1) * y
        = ∫ y : ℝ, gaussianPDFReal 0 1 (-y) ^ (α + 1) * (-y) :=
          (integral_neg_eq_self (μ := volume)
            (fun y : ℝ ↦ gaussianPDFReal 0 1 y ^ (α + 1) * y)).symm
      _ = -∫ y : ℝ, gaussianPDFReal 0 1 y ^ (α + 1) * y := by
          simp_rw [TauCeti.Probability.gaussianPDFReal_zero_neg, mul_neg, integral_neg]
  rw [hev, integral_sub_right_eq_self (fun y : ℝ ↦ gaussianPDFReal 0 1 y ^ (α + 1) * y) (t 0)]
  linarith

private lemma gaussLoc_rpdJMat {α : ℝ} (hα : -1 < α) (t : EuclideanSpace ℝ (Fin 1)) :
    rpdJMat volume gaussLocF gaussLocU α t 0 0 =
      (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(3 / 2 : ℝ)) := by
  have hα1 : 0 < α + 1 := by linarith
  let v : ℝ≥0 := Real.toNNReal (α + 1)⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hα1)).ne'
  have hv_coe : (v : ℝ) = (α + 1)⁻¹ := Real.coe_toNNReal _ (by positivity)
  rw [rpdJMat_apply,
    show (fun x : ℝ ↦ gaussLocF t x ^ (α + 1) * gaussLocU t x 0 * gaussLocU t x 0) =
      fun x : ℝ ↦ (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) *
        (gaussianPDFReal (t 0) v x • (x - t 0) ^ 2) from funext fun x ↦ by
      rw [show gaussLocF t x ^ (α + 1) = _ from gaussianPDFReal_rpow_eq (t 0) hα x]
      simp [gaussLocU, EuclideanSpace.basisFun_apply, v, smul_eq_mul]; ring,
    integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv (f := fun x ↦ (x - t 0) ^ 2)]
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (t 0) v 1
  simp only [mul_one, pow_one, Nat.reduceSub, Nat.doubleFactorial, Nat.cast_one, hv_coe] at hmom
  rw [hmom, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hα1]; ring_nf

private lemma gaussLoc_coord (t : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    gaussLocU t x 0 = x - t 0 := by
  simp [gaussLocU, EuclideanSpace.basisFun_apply]

private lemma gaussLoc_hasFDerivAt_coord (x : ℝ) (t : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ gaussLocU y x 0)
      (-EuclideanSpace.proj (𝕜 := ℝ) 0) t := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ x - y 0)
      (-EuclideanSpace.proj (𝕜 := ℝ) 0) t := by
    convert (hasGradientAt_const t x).hasFDerivAt.sub
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt using 1
    · rfl
    · rw [map_zero, zero_sub]
  simpa [gaussLoc_coord] using hsub

private lemma gaussLoc_dom_bounds (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ b₁ b₂ : ℝ → ℝ, Integrable b₁ volume ∧ Integrable b₂ volume ∧
      (∀ x, ∀ t ∈ Metric.ball θ₀ 1,
        |((1 : ℝ) + 1) * gaussLocF t x ^ ((1 : ℝ) + 1)| * ‖gaussLocU t x‖ ≤ b₁ x ∧
        |gaussLocF t x| * ‖gaussLocU t x‖ ≤ b₁ x) ∧
      (∀ x, ∀ t ∈ Metric.ball θ₀ 1, ∀ k,
        |((1 : ℝ) + 1) * gaussLocF t x ^ ((1 : ℝ) + 1) * gaussLocU t x k| * ‖gaussLocU t x‖ +
        |gaussLocF t x ^ ((1 : ℝ) + 1)| * ‖fderiv ℝ (fun y ↦ gaussLocU y x k) t‖ ≤ b₂ x) := by
  let env : ℝ → ℝ := fun x ↦ (Real.exp 2 / Real.sqrt (2 * Real.pi)) * gaussLocF θ₀ x
  let env₁ : ℝ → ℝ :=
    fun x ↦ (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi)) * Real.exp (-(x - θ₀ 0) ^ 2 / 4)
  have hb_poly : ∀ m : ℕ, Integrable (fun x : ℝ ↦ env x * |x - θ₀ 0| ^ m) volume := fun m ↦ by
    have hp : Integrable (fun x : ℝ ↦ gaussLocF θ₀ x * (x - θ₀ 0) ^ m) volume := by
      simpa [gaussLocF] using
        integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num : (-1 : ℝ) < 0) m
    refine (hp.abs.const_mul (Real.exp 2 / Real.sqrt (2 * Real.pi))).congr
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ gaussLocF θ₀ x := gaussianPDFReal_nonneg (θ₀ 0) 1 x
    dsimp only; rw [abs_mul, abs_of_nonneg hnn]; simp only [env, abs_pow]; ring
  have hb₁_poly : ∀ m : ℕ, Integrable (fun x : ℝ ↦ env₁ x * |x - θ₀ 0| ^ m) volume := fun m ↦ by
    have hp : Integrable (fun x : ℝ ↦
        ((Polynomial.X - Polynomial.C (θ₀ 0)) ^ m).eval x *
          Real.exp (-(x - θ₀ 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)))) volume :=
      TauCeti.integrable_eval_mul_gaussianEnvelope (θ₀ 0) _ (by norm_num)
    refine (hp.abs.const_mul (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [env₁, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
    norm_num; ring
  have henv_nn : ∀ x, 0 ≤ env x := fun x ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (gaussianPDFReal_nonneg _ 1 x)
  have henv₁_nn : ∀ x, 0 ≤ env₁ x := fun x ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  let b₂ : ℝ → ℝ := fun x ↦ 2 * env x * (|x - θ₀ 0| + 1) ^ 2 + env x
  let b₀ : ℝ → ℝ := fun x ↦ env₁ x * (|x - θ₀ 0| + 1) ^ 2 + env₁ x
  let b₁ : ℝ → ℝ := fun x ↦ b₂ x + b₀ x
  have hb₂_int : Integrable b₂ volume := by
    rw [show b₂ = fun x ↦ 2 * (env x * |x - θ₀ 0| ^ 2) + 4 * (env x * |x - θ₀ 0| ^ 1) +
        3 * (env x * |x - θ₀ 0| ^ 0) from
      funext fun x ↦ by dsimp [b₂]; simp only [pow_zero, pow_one]; ring]
    exact (((hb_poly 2).const_mul 2).add ((hb_poly 1).const_mul 4)).add ((hb_poly 0).const_mul 3)
  have hb₀_int : Integrable b₀ volume := by
    rw [show b₀ = fun x ↦ env₁ x * |x - θ₀ 0| ^ 2 + 2 * (env₁ x * |x - θ₀ 0| ^ 1) +
        2 * (env₁ x * |x - θ₀ 0| ^ 0) from
      funext fun x ↦ by dsimp [b₀]; simp only [pow_zero, pow_one]; ring]
    exact ((hb₁_poly 2).add ((hb₁_poly 1).const_mul 2)).add ((hb₁_poly 0).const_mul 2)
  have hux_bd : ∀ t ∈ Metric.ball θ₀ 1, ∀ x : ℝ, |x - t 0| ≤ |x - θ₀ 0| + 1 := fun t ht x ↦ by
    have hdist : |t 0 - θ₀ 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le (t - θ₀) 0).trans (Metric.mem_ball.mp ht).le
    calc |x - t 0| = |(x - θ₀ 0) - (t 0 - θ₀ 0)| := by ring_nf
      _ ≤ |x - θ₀ 0| + |t 0 - θ₀ 0| := abs_sub _ _
      _ ≤ |x - θ₀ 0| + 1 := add_le_add_right hdist _
  have hdom_sq : ∀ t ∈ Metric.ball θ₀ 1, ∀ x : ℝ, gaussLocF t x ^ ((1 : ℝ) + 1) ≤ env x := by
    intro t ht x
    have hdist : |t 0 - θ₀ 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le (t - θ₀) 0).trans (Metric.mem_ball.mp ht).le
    have htri : (x - θ₀ 0) ^ 2 ≤ 2 * (x - t 0) ^ 2 + 2 * (t 0 - θ₀ 0) ^ 2 := by
      nlinarith [sq_nonneg ((x - t 0) - (t 0 - θ₀ 0))]
    have hb : (t 0 - θ₀ 0) ^ 2 ≤ 1 := by
      rw [← sq_abs, show (1 : ℝ) = 1 ^ 2 by norm_num]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    have hsq : (x - θ₀ 0) ^ 2 / 2 - 2 ≤ (x - t 0) ^ 2 := by linarith
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    simp only [gaussLocF, env, gaussianPDFReal, NNReal.coe_one, mul_one]
    have hsqp : 0 < 2 * Real.pi := by positivity
    rw [mul_pow, inv_pow, Real.sq_sqrt hsqp.le,
      show Real.exp 2 / √(2 * Real.pi) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - θ₀ 0) ^ 2 / 2)) =
        (2 * Real.pi)⁻¹ * (Real.exp 2 * Real.exp (-(x - θ₀ 0) ^ 2 / 2)) from by
        rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (√(2 * Real.pi))⁻¹, ← mul_inv,
          Real.mul_self_sqrt hsqp.le]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hdom_one : ∀ t ∈ Metric.ball θ₀ 1, ∀ x : ℝ, gaussLocF t x ≤ env₁ x := by
    intro t ht x
    have hdist : |t 0 - θ₀ 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le (t - θ₀) 0).trans (Metric.mem_ball.mp ht).le
    have htri : (x - θ₀ 0) ^ 2 ≤ 2 * (x - t 0) ^ 2 + 2 * (t 0 - θ₀ 0) ^ 2 := by
      nlinarith [sq_nonneg ((x - t 0) - (t 0 - θ₀ 0))]
    have hb : (t 0 - θ₀ 0) ^ 2 ≤ 1 := by
      rw [← sq_abs, show (1 : ℝ) = 1 ^ 2 by norm_num]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    simp only [gaussLocF, env₁, gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [show Real.exp (1 / 2) / Real.sqrt (2 * Real.pi) * Real.exp (-(x - θ₀ 0) ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (1 / 2) * Real.exp (-(x - θ₀ 0) ^ 2 / 4)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hunorm : ∀ t x, ‖gaussLocU t x‖ = |x - t 0| := fun t x ↦ by
    dsimp [gaussLocU]; rw [norm_smul,
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, mul_one, Real.norm_eq_abs]
  refine ⟨b₁, b₂, hb₂_int.add hb₀_int, hb₂_int, fun x t ht ↦ ⟨?_, ?_⟩, fun x t ht k ↦ ?_⟩
  · have hf2_nn : 0 ≤ gaussLocF t x ^ ((1 : ℝ) + 1) :=
      Real.rpow_nonneg (gaussianPDFReal_nonneg (t 0) 1 x) _
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1) hf2_nn), hunorm]
    have h1 : |x - t 0| ≤ (|x - θ₀ 0| + 1) ^ 2 := by
      have hx := hux_bd t ht x; nlinarith [abs_nonneg (x - θ₀ 0), sq_nonneg (|x - θ₀ 0| + 1)]
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hdom_sq t ht x)
      (by norm_num : (0 : ℝ) ≤ 1 + 1)) h1 (abs_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1) (henv_nn x))
    have hb0_nn : 0 ≤ b₀ x := by dsimp [b₀]; positivity
    norm_num at h2 ⊢; dsimp [b₁, b₂]; linarith [henv_nn x]
  · have hpos : 0 < gaussLocF t x := gaussianPDFReal_pos (t 0) 1 x one_ne_zero
    rw [abs_of_pos hpos, hunorm]
    have h1 : |x - t 0| ≤ (|x - θ₀ 0| + 1) ^ 2 + 1 := by
      have hx := hux_bd t ht x; nlinarith [sq_nonneg (|x - θ₀ 0| + 1 - 1 / 2)]
    have h2 := mul_le_mul (hdom_one t ht x) h1 (abs_nonneg _) (henv₁_nn x)
    have hb2_nn : 0 ≤ b₂ x := by dsimp [b₂]; have := henv_nn x; positivity
    dsimp [b₁, b₀]; nlinarith [henv₁_nn x]
  · fin_cases k
    have hdu_t : ‖fderiv ℝ (fun y ↦ gaussLocU y x 0) t‖ ≤ 1 := by
      rw [(gaussLoc_hasFDerivAt_coord x t).fderiv, norm_neg]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using PiLp.norm_apply_le v 0
    have hf2_nn : 0 ≤ gaussLocF t x ^ ((1 : ℝ) + 1) :=
      Real.rpow_nonneg (gaussianPDFReal_nonneg (t 0) 1 x) _
    change |((1 : ℝ) + 1) * gaussLocF t x ^ ((1 : ℝ) + 1) * gaussLocU t x 0| *
        ‖gaussLocU t x‖ + |gaussLocF t x ^ ((1 : ℝ) + 1)| *
        ‖fderiv ℝ (fun y ↦ gaussLocU y x 0) t‖ ≤ b₂ x
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1) hf2_nn),
      abs_of_nonneg hf2_nn, hunorm, gaussLoc_coord]
    have hsq : |x - t 0| * |x - t 0| ≤ (|x - θ₀ 0| + 1) ^ 2 := by
      rw [sq]; exact mul_self_le_mul_self (abs_nonneg _) (hux_bd t ht x)
    have h1 : (1 + 1) * gaussLocF t x ^ ((1 : ℝ) + 1) * |x - t 0| * |x - t 0| ≤
        2 * env x * (|x - θ₀ 0| + 1) ^ 2 := by
      nlinarith [hdom_sq t ht x, mul_nonneg zero_le_two (henv_nn x)]
    have h2 : gaussLocF t x ^ ((1 : ℝ) + 1) * ‖fderiv ℝ (fun y ↦ gaussLocU y x 0) t‖ ≤ env x := by
      nlinarith [hdom_sq t ht x]
    dsimp [b₂]; linarith

private lemma gaussLoc_rpdSensMat_eq (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    rpdSensMat volume gaussLocF gaussLocU 1 θ₀ = rpdSMat volume gaussLocF gaussLocU 1 θ₀ := by
  obtain ⟨b₁, b₂, hb₁_int, hb₂_int, hb₁, hb₂⟩ := gaussLoc_dom_bounds θ₀
  refine rpdSensMat_eq_rpdSMat (by rw [gaussLoc_rpdKappa (by norm_num) θ₀]; positivity)
    (Metric.ball_mem_nhds θ₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (measurable_gaussianPDFReal (t 0) 1).aestronglyMeasurable)
    (Eventually.of_forall fun t k ↦ by
      fin_cases k; change AEStronglyMeasurable (fun x ↦ gaussLocU t x 0) volume
      simp_rw [gaussLoc_coord]; exact (measurable_id.sub measurable_const).aestronglyMeasurable)
    (fun k ↦ by
      fin_cases k; change AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ gaussLocU y x 0) θ₀) _
      simp_rw [fun x ↦ (gaussLoc_hasFDerivAt_coord x θ₀).fderiv]
      exact aestronglyMeasurable_const)
    (by simpa [gaussLocF] using integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 0)
    (fun k ↦ by fin_cases k; simpa [gaussLocF, gaussLoc_coord] using
      integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 1)
    (fun j k ↦ by fin_cases j; fin_cases k; simpa [gaussLocF, gaussLoc_coord, mul_assoc, sq] using
      integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 2)
    (ae_of_all _ fun x t _ ↦ gaussianPDFReal_pos (t 0) 1 x one_ne_zero)
    (ae_of_all _ fun x t _ ↦ gaussLoc_hasGradientAt x t)
    (ae_of_all _ fun x t _ k ↦ by
      fin_cases k; exact (gaussLoc_hasFDerivAt_coord x t).differentiableAt)
    hb₁_int hb₂_int (ae_of_all _ fun x t ht ↦ (hb₁ x t ht).1) (ae_of_all _ hb₂)

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` for the MRPDE theory using the
1D Gaussian location model `f θ x = gaussianPDFReal (θ 0) 1 x`, verifying positivity, unit mass,
score consistency `∇_θ f_θ = f_θ u_θ`, dominated regularity on `Metric.ball θ₀ 1`, Fisher
consistency, sandwich simplification, zero-order collapse, and criterion stationarity. -/
theorem exists_mrpde_gaussian_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
        (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
        (θ₀ : EuclideanSpace ℝ (Fin 1)) (X : Fin 1 → ℝ),
        θ₀ ≠ 0 ∧ θ₀ 0 = 1 ∧ X = ![θ₀ 0] ∧
        (∀ t x, f t x = gaussianPDFReal (t 0) 1 x) ∧
        (∀ t x, u t x = (x - t 0) • EuclideanSpace.basisFun (Fin 1) ℝ 0) ∧
        (∀ t x, 0 < f t x) ∧
        (∀ t, ∫ x, f t x = 1) ∧
        (∀ t x, HasGradientAt (fun y ↦ f y x) (f t x • u t x) t) ∧
        (∀ x t k, DifferentiableAt ℝ (fun y ↦ u y x k) t) ∧
        (∀ t, AEStronglyMeasurable (f t) volume) ∧
        (∀ t k, AEStronglyMeasurable (fun x ↦ u t x k) volume) ∧
        (∀ k, AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ u y x k) θ₀) volume) ∧
        Integrable (f θ₀) volume ∧
        Integrable (fun x ↦ f θ₀ x ^ ((1 : ℝ) + 1)) volume ∧
        (∀ k, Integrable (fun x ↦ f θ₀ x ^ ((1 : ℝ) + 1) * u θ₀ x k) volume) ∧
        (∀ j k, Integrable (fun x ↦ f θ₀ x ^ ((1 : ℝ) + 1) * u θ₀ x j * u θ₀ x k) volume) ∧
        Integrable (fun x ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1)) volume ∧
        (∀ k, Integrable (fun x ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x k) volume) ∧
        (∀ j k, Integrable (fun x ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x j * u θ₀ x k) volume) ∧
        (∃ b₁ b₂ : ℝ → ℝ, Integrable b₁ volume ∧ Integrable b₂ volume ∧
          (∀ x, ∀ t ∈ Metric.ball θ₀ 1,
            |((1 : ℝ) + 1) * f t x ^ ((1 : ℝ) + 1)| * ‖u t x‖ ≤ b₁ x ∧
            |f t x| * ‖u t x‖ ≤ b₁ x) ∧
          (∀ x, ∀ t ∈ Metric.ball θ₀ 1, ∀ k,
            |((1 : ℝ) + 1) * f t x ^ ((1 : ℝ) + 1) * u t x k| * ‖u t x‖ +
            |f t x ^ ((1 : ℝ) + 1)| * ‖fderiv ℝ (fun y ↦ u y x k) t‖ ≤ b₂ x)) ∧
        rpdKappa volume f 1 θ₀ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        rpdBiasVec volume f u 1 θ₀ = 0 ∧
        rpdSensMat volume f u 1 θ₀ = rpdSMat volume f u 1 θ₀ ∧
        0 < rpdSMat volume f u 1 θ₀ 0 0 ∧
        rpdKMat volume f u 1 θ₀ = rpdSMat volume f u 2 θ₀ ∧
        rpdSandwichCov volume f u 1 θ₀ 0 0 = 8 / (3 * Real.sqrt 3) ∧
        rpdBiasVec volume f u 0 θ₀ = 0 ∧
        rpdSandwichCov volume f u 0 θ₀ 0 0 = 1 ∧
        ∫ x, f θ₀ x • rpdEstScore volume f u 1 θ₀ x = 0 ∧
        fderiv ℝ (fun t ↦ rpdEmpCriterion volume f 1 t X) θ₀ = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, WithLp.toLp 2 ![1], fun h ↦
      zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let X : Fin 1 → ℝ := ![θ₀ 0]
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)
  have hθ₀_0 : θ₀ 0 = 1 := rfl
  have hf_pos : ∀ t x, 0 < gaussLocF t x := fun t x ↦ gaussianPDFReal_pos (t 0) 1 x one_ne_zero
  have hf_mass : ∀ t, ∫ x, gaussLocF t x = 1 := fun t ↦
    integral_gaussianPDFReal_eq_one (t 0) one_ne_zero
  have hf_grad : ∀ t x, HasGradientAt (fun y ↦ gaussLocF y x) (gaussLocF t x • gaussLocU t x) t :=
    fun t x ↦ gaussLoc_hasGradientAt x t
  have hu_diff : ∀ x t k, DifferentiableAt ℝ (fun y ↦ gaussLocU y x k) t := fun x t k ↦ by
    fin_cases k; exact (gaussLoc_hasFDerivAt_coord x t).differentiableAt
  have hf_meas : ∀ t, AEStronglyMeasurable (gaussLocF t) volume := fun t ↦
    (measurable_gaussianPDFReal (t 0) 1).aestronglyMeasurable
  have hu_meas : ∀ t k, AEStronglyMeasurable (fun x ↦ gaussLocU t x k) volume := fun t k ↦ by
    fin_cases k; change AEStronglyMeasurable (fun x ↦ gaussLocU t x 0) volume
    simp_rw [gaussLoc_coord]; exact (measurable_id.sub measurable_const).aestronglyMeasurable
  have hdu_meas : ∀ k,
      AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ gaussLocU y x k) θ₀) volume := fun k ↦ by
    fin_cases k; change AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦ gaussLocU y x 0) θ₀) _
    simp_rw [fun x ↦ (gaussLoc_hasFDerivAt_coord x θ₀).fderiv]; exact aestronglyMeasurable_const
  have hf0_int : Integrable (gaussLocF θ₀) volume := integrable_gaussianPDFReal (θ₀ 0) 1
  have hf2_int : Integrable (fun x ↦ gaussLocF θ₀ x ^ ((1 : ℝ) + 1)) volume := by
    simpa [gaussLocF] using integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 0
  have hξ1_int : ∀ k,
      Integrable (fun x ↦ gaussLocF θ₀ x ^ ((1 : ℝ) + 1) * gaussLocU θ₀ x k) volume := fun k ↦ by
    fin_cases k; simpa [gaussLocF, gaussLoc_coord] using
      integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 1
  have hJ1_int : ∀ j k, Integrable
      (fun x ↦ gaussLocF θ₀ x ^ ((1 : ℝ) + 1) * gaussLocU θ₀ x j * gaussLocU θ₀ x k) volume :=
    fun j k ↦ by
      fin_cases j; fin_cases k
      simpa [gaussLocF, gaussLoc_coord, mul_assoc, sq] using
        integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num) 2
  have hf3_int : Integrable (fun x ↦ gaussLocF θ₀ x ^ (2 * (1 : ℝ) + 1)) volume := by
    simpa [gaussLocF, show 2 * (1 : ℝ) = 2 by norm_num] using
      integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num : (-1 : ℝ) < 2) 0
  have hξ2_coord : ∀ k, Integrable
      (fun x ↦ gaussLocF θ₀ x ^ (2 * (1 : ℝ) + 1) * gaussLocU θ₀ x k) volume := fun k ↦ by
    fin_cases k; simpa [gaussLocF, gaussLoc_coord, show 2 * (1 : ℝ) = 2 by norm_num] using
      integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num : (-1 : ℝ) < 2) 1
  have hJ2_int : ∀ j k, Integrable
      (fun x ↦ gaussLocF θ₀ x ^ (2 * (1 : ℝ) + 1) * gaussLocU θ₀ x j * gaussLocU θ₀ x k) volume :=
    fun j k ↦ by
      fin_cases j; fin_cases k
      simpa [gaussLocF, gaussLoc_coord, mul_assoc, sq, show 2 * (1 : ℝ) = 2 by norm_num] using
        integrable_gaussianPDFReal_rpow_mul_poly (θ₀ 0) (by norm_num : (-1 : ℝ) < 2) 2
  have hbounds := gaussLoc_dom_bounds θ₀
  have hbias_zero : ∀ (α : ℝ) (t : EuclideanSpace ℝ (Fin 1)), -1 < α →
      rpdBiasVec volume gaussLocF gaussLocU α t = 0 := fun α t hα ↦ by
    rw [rpdBiasVec_def, gaussLoc_rpdXi hα t, smul_zero]
  have hS_pos : 0 < rpdSMat volume gaussLocF gaussLocU 1 θ₀ 0 0 := by
    rw [rpdSMat_apply, gaussLoc_rpdJMat (by norm_num) θ₀, hbias_zero 1 θ₀ (by norm_num)]
    simp only [PiLp.zero_apply, mul_zero, sub_zero]; positivity
  have hK_eq :
      rpdKMat volume gaussLocF gaussLocU 1 θ₀ = rpdSMat volume gaussLocF gaussLocU 2 θ₀ := by
    have hξ2 : Integrable (fun x ↦ gaussLocF θ₀ x ^ (2 * (1 : ℝ) + 1) • gaussLocU θ₀ x) volume :=
      integrable_euclideanSpace_of_coords hξ2_coord
    have hK := rpdKMat_eq (α := (1 : ℝ)) (μ := volume) (f := gaussLocF) (u := gaussLocU)
      (θ := θ₀) zero_le_one (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg (θ₀ 0) 1 x)
      (by rw [show 2 * (1 : ℝ) = 2 by norm_num, gaussLoc_rpdKappa (by norm_num) θ₀]; positivity)
      hf3_int hξ2 hJ2_int
    rw [show 2 * (1 : ℝ) = 2 by norm_num, hbias_zero 2 θ₀ (by norm_num),
      hbias_zero 1 θ₀ (by norm_num)] at hK
    have hz : rpdKappa volume gaussLocF 2 θ₀ • Matrix.of (fun j k : Fin 1 ↦
        ((0 : EuclideanSpace ℝ (Fin 1)) j - (0 : EuclideanSpace ℝ (Fin 1)) j) *
          ((0 : EuclideanSpace ℝ (Fin 1)) k - (0 : EuclideanSpace ℝ (Fin 1)) k)) = 0 := by
      ext i j; simp
    rw [hz, add_zero] at hK; exact hK
  have hS_inv : (rpdSMat volume gaussLocF gaussLocU 1 θ₀)⁻¹ 0 0 =
      (rpdSMat volume gaussLocF gaussLocU 1 θ₀ 0 0)⁻¹ := by
    have hS_unit : IsUnit (rpdSMat volume gaussLocF gaussLocU 1 θ₀).det := by
      rw [Matrix.det_unique, isUnit_iff_ne_zero]; exact hS_pos.ne'
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (Matrix.nonsing_inv_mul (rpdSMat volume gaussLocF gaussLocU 1 θ₀) hS_unit)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hV1 : rpdSandwichCov volume gaussLocF gaussLocU 1 θ₀ 0 0 = 8 / (3 * Real.sqrt 3) := by
    rw [rpdSandwichCov_apply, hK_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_one]; rw [hS_inv]
    have hS1 : rpdSMat volume gaussLocF gaussLocU 1 θ₀ 0 0 =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [rpdSMat_apply, gaussLoc_rpdJMat (by norm_num) θ₀, hbias_zero 1 θ₀ (by norm_num)]
      simp only [PiLp.zero_apply, mul_zero, sub_zero]; norm_num
    have hS2 : rpdSMat volume gaussLocF gaussLocU 2 θ₀ 0 0 =
        (2 * Real.pi) ^ (-(1 : ℝ)) * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [rpdSMat_apply, gaussLoc_rpdJMat (by norm_num) θ₀, hbias_zero 2 θ₀ (by norm_num)]
      simp only [PiLp.zero_apply, mul_zero, sub_zero]; norm_num
    have h2π : 0 < 2 * Real.pi := by positivity
    have hr2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hr3 : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = (3 * Real.sqrt 3)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hp2 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add h2π]; norm_num
    rw [hS1, hS2, hr2, hr3, mul_inv, inv_inv]
    have hsq2 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by nlinarith [Real.sq_sqrt zero_le_two]
    calc ((2 * Real.pi) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 * Real.sqrt 2) *
          ((2 * Real.pi) ^ (-(1 : ℝ)) * (3 * Real.sqrt 3)⁻¹) *
          (((2 * Real.pi) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 * Real.sqrt 2))
        = (((2 * Real.pi) ^ (-(1 / 2 : ℝ)))⁻¹ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)))⁻¹ *
            (2 * Real.pi) ^ (-(1 : ℝ))) *
            ((2 * Real.sqrt 2) * (2 * Real.sqrt 2) * (3 * Real.sqrt 3)⁻¹) := by ring
      _ = 8 / (3 * Real.sqrt 3) := by
          rw [← mul_inv, hp2, inv_mul_cancel₀ (Real.rpow_pos_of_pos h2π _).ne', one_mul, hsq2,
            div_eq_mul_inv]
  have hc0 : rpdBiasVec volume gaussLocF gaussLocU 0 θ₀ = 0 := hbias_zero 0 θ₀ (by norm_num)
  have hV0 : rpdSandwichCov volume gaussLocF gaussLocU 0 θ₀ 0 0 = 1 := by
    have hJ0 : rpdJMat volume gaussLocF gaussLocU 0 θ₀ = 1 := by
      ext i j; fin_cases i; fin_cases j
      simpa using gaussLoc_rpdJMat (α := (0 : ℝ)) (by norm_num) θ₀
    have hJ0_unit : IsUnit (rpdJMat volume gaussLocF gaussLocU 0 θ₀).det := by
      rw [hJ0, Matrix.det_one]; exact isUnit_one
    rw [rpdSandwichCov_zero_eq hc0 hJ0_unit, hJ0]; simp
  have hfisher : ∫ x, gaussLocF θ₀ x • rpdEstScore volume gaussLocF gaussLocU 1 θ₀ x = 0 :=
    integral_rpdEstScore_eq_zero (by norm_num) (ae_of_all _ fun x ↦ (hf_pos θ₀ x).le)
      (by rw [gaussLoc_rpdKappa (by norm_num) θ₀]; positivity) hf2_int
      (integrable_euclideanSpace_of_coords hξ1_int)
  have hemp : fderiv ℝ (fun t ↦ rpdEmpCriterion volume gaussLocF 1 t X) θ₀ = 0 := by
    have hκ_pos : 0 < rpdKappa volume gaussLocF 1 θ₀ := by
      rw [gaussLoc_rpdKappa (by norm_num) θ₀]; positivity
    have hκ_grad : HasGradientAt (rpdKappa volume gaussLocF 1)
        (((1 : ℝ) + 1) • rpdXi volume gaussLocF gaussLocU 1 θ₀) θ₀ := by
      rw [show rpdKappa volume gaussLocF 1 = fun _ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) from funext fun t ↦ gaussLoc_rpdKappa (by norm_num) t,
        gaussLoc_rpdXi (by norm_num) θ₀, smul_zero]; exact hasGradientAt_const θ₀ _
    rw [fderiv_rpdEmpCriterion_eq_zero_iff one_pos hκ_pos X (fun _ ↦ hf_pos θ₀ _)
      (fun _ ↦ hf_grad θ₀ _) hκ_grad]
    ext j; fin_cases j
    simp [X, rpdEstScore_apply, gaussLocU, EuclideanSpace.basisFun_apply,
      hbias_zero 1 θ₀ (by norm_num)]
  have hκ1 : rpdKappa volume gaussLocF 1 θ₀ =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [gaussLoc_rpdKappa (by norm_num) θ₀]; norm_num
  exact ⟨hnt, gaussLocF, gaussLocU, θ₀, X, hθ₀_ne, hθ₀_0, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    hf_pos, hf_mass, hf_grad, hu_diff, hf_meas, hu_meas, hdu_meas, hf0_int, hf2_int, hξ1_int,
    hJ1_int, hf3_int, hξ2_coord, hJ2_int, hbounds, hκ1, hbias_zero 1 θ₀ (by norm_num),
    gaussLoc_rpdSensMat_eq θ₀, hS_pos, hK_eq, hV1, hc0, hV0, hfisher, hemp⟩

/-- Exponential-rate witness on `((0, ∞), dx)` showing `rpdBiasVec` vanishes at `α = 0` but is
nonzero and order-dependent at `α = 1` and `α = 2`, so `rpdKMat ≠ rpdSMat (2 * α)`. -/
theorem exists_rpdBiasVec_exponential_ne_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ (μ : Measure ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
        (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
        (θ₀ : EuclideanSpace ℝ (Fin 1)),
        μ = volume.restrict (Set.Ioi 0) ∧
        0 < θ₀ 0 ∧ θ₀ 0 = 1 ∧
        (∀ t x, f t x = t 0 * Real.exp (-(t 0 * x))) ∧
        (∀ t x, u t x = ((t 0)⁻¹ - x) • EuclideanSpace.basisFun (Fin 1) ℝ 0) ∧
        (∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f t x) ∧
        (∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∫ x, f t x ∂μ = 1) ∧
        (∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∀ x ∈ Set.Ioi (0 : ℝ),
          HasGradientAt (fun y ↦ f y x) (f t x • u t x) t) ∧
        rpdBiasVec μ f u 0 θ₀ 0 = 0 ∧
        rpdBiasVec μ f u 1 θ₀ 0 = 1 / 2 ∧
        rpdBiasVec μ f u 2 θ₀ 0 = 2 / 3 ∧
        rpdBiasVec μ f u 1 θ₀ ≠ 0 ∧
        rpdBiasVec μ f u 2 θ₀ ≠ rpdBiasVec μ f u 1 θ₀ ∧
        rpdKMat μ f u 1 θ₀ 0 0 ≠ rpdSMat μ f u 2 θ₀ 0 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, WithLp.toLp 2 ![1], fun h ↦
      zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun θ x ↦ θ 0 * Real.exp (-(θ 0 * x))
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun θ x ↦ ((θ 0)⁻¹ - x) • EuclideanSpace.basisFun (Fin 1) ℝ 0
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hf_val : ∀ x : ℝ, f θ₀ x = Real.exp (-x) := fun x ↦ by simp [f, θ₀]
  have hu_val : ∀ x : ℝ, u θ₀ x 0 = 1 - x := fun x ↦ by
    simp [u, θ₀, EuclideanSpace.basisFun_apply]
  have hgam2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hint_k : ∀ (k : ℕ) (a : ℝ), 0 < a →
      IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(a * x))) (Set.Ioi 0) volume ∧
        ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(a * x)) =
          (1 / a) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := fun k a ha ↦ by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := a)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos ha
    have hv := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := a) (by positivity) ha
    refine ⟨hi.congr_fun (fun x _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi, ?_⟩
    convert hv using 2 with x; simp [Real.rpow_natCast]
  have hf_pos : ∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f t x :=
    fun t ht x _ ↦ mul_pos ht (Real.exp_pos _)
  have hf_mass : ∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∫ x, f t x ∂μ = 1 := fun t ht ↦ by
    rw [show (fun x ↦ f t x) = fun x ↦ t 0 * (x ^ 0 * Real.exp (-(t 0 * x))) from
      funext fun x ↦ by simp [f], integral_const_mul, (hint_k 0 (t 0) ht).2]
    simp [ht.ne']
  have hf_grad : ∀ t : EuclideanSpace ℝ (Fin 1), 0 < t 0 → ∀ x ∈ Set.Ioi (0 : ℝ),
      HasGradientAt (fun y ↦ f y x) (f t x • u t x) t := fun t ht x _ ↦ by
    have hP0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.basisFun (Fin 1) ℝ 0)) t := by
      have hlin : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
          fun y ↦ inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) y :=
        funext fun y ↦ (EuclideanSpace.basisFun_inner (Fin 1) ℝ y 0).symm
      rw [hlin]
      exact (InnerProductSpace.toDual ℝ _ (EuclideanSpace.basisFun (Fin 1) ℝ 0)).hasFDerivAt
    have hexp := (Real.hasDerivAt_exp (-(t 0 * x))).comp_hasFDerivAt t (hP0.mul_const x).neg
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y x) =
        (fun y ↦ y 0) * Real.exp ∘ (-fun y ↦ y 0 * x) := rfl
    have hderiv_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (f t x • u t x) =
        t 0 • (Real.exp (-(t 0 * x)) • -(x • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.basisFun (Fin 1) ℝ 0))) +
        (Real.exp ∘ (-fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * x)) t •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
      ext v
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, Function.comp_apply,
        Pi.neg_apply, InnerProductSpace.toDual_apply_apply, u, f, real_inner_smul_left,
        EuclideanSpace.basisFun_inner]
      have ht0 : t 0 ≠ 0 := ht.ne'
      field_simp [ht0]; ring
    rw [hasGradientAt_iff_hasFDerivAt, hfun, hderiv_eq]
    exact hP0.mul hexp
  have hf_pow : ∀ (α x : ℝ), f θ₀ x ^ (α + 1) = Real.exp (-((α + 1) * x)) := fun α x ↦ by
    rw [hf_val, ← Real.exp_mul]; ring_nf
  have hkappa_eval : ∀ (α : ℝ), -1 < α → rpdKappa μ f α θ₀ = (α + 1)⁻¹ := fun α hα ↦ by
    rw [rpdKappa_def]; simp_rw [hf_pow α]; simpa using (hint_k 0 (α + 1) (by linarith)).2
  have hxi_eval : ∀ (α : ℝ), -1 < α →
      rpdXi μ f u α θ₀ 0 = α * ((α + 1) ^ 2)⁻¹ := fun α hα ↦ by
    have hα1 : 0 < α + 1 := by linarith
    have heq : (fun x : ℝ ↦ f θ₀ x ^ (α + 1) * u θ₀ x 0) =
        fun x ↦ x ^ 0 * Real.exp (-((α + 1) * x)) - x ^ 1 * Real.exp (-((α + 1) * x)) :=
      funext fun x ↦ by rw [hf_pow α x, hu_val x]; ring
    have hξ_int : Integrable (fun x : ℝ ↦ f θ₀ x ^ (α + 1) • u θ₀ x) μ :=
      integrable_euclideanSpace_of_coords fun j ↦ by
        fin_cases j; change Integrable (fun x ↦ f θ₀ x ^ (α + 1) * u θ₀ x 0) μ
        rw [heq]; exact (hint_k 0 (α + 1) hα1).1.sub (hint_k 1 (α + 1) hα1).1
    rw [rpdXi_apply hξ_int 0, heq,
      integral_sub (hint_k 0 (α + 1) hα1).1 (hint_k 1 (α + 1) hα1).1,
      (hint_k 0 (α + 1) hα1).2, (hint_k 1 (α + 1) hα1).2]
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, mul_one, one_div, Nat.cast_one,
      Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hgam2]; field_simp [hα1.ne']; ring
  have hbias_eval : ∀ (α : ℝ), -1 < α → rpdBiasVec μ f u α θ₀ 0 = α / (α + 1) := fun α hα ↦ by
    rw [rpdBiasVec_apply, hkappa_eval α hα, inv_inv, hxi_eval α hα]
    field_simp [(by linarith : α + 1 ≠ 0)]
  have hc0 : rpdBiasVec μ f u 0 θ₀ 0 = 0 := by simpa using hbias_eval 0 (by norm_num)
  have hc1 : rpdBiasVec μ f u 1 θ₀ 0 = 1 / 2 := by rw [hbias_eval 1 (by norm_num)]; norm_num
  have hc2 : rpdBiasVec μ f u 2 θ₀ 0 = 2 / 3 := by rw [hbias_eval 2 (by norm_num)]; norm_num
  have hne1 : rpdBiasVec μ f u 1 θ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hc1, PiLp.zero_apply] at h0; norm_num at h0
  have hne21 : rpdBiasVec μ f u 2 θ₀ ≠ rpdBiasVec μ f u 1 θ₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hc2, hc1] at h0; norm_num at h0
  have hK_ne : rpdKMat μ f u 1 θ₀ 0 0 ≠ rpdSMat μ f u 2 θ₀ 0 0 := by
    have hξ2_int : Integrable (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) • u θ₀ x) μ :=
      integrable_euclideanSpace_of_coords fun j ↦ by
        fin_cases j; change Integrable (fun x ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x 0) μ
        rw [show (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x 0) =
            fun x ↦ x ^ 0 * Real.exp (-(3 * x)) - x ^ 1 * Real.exp (-(3 * x)) from
          funext fun x ↦ by rw [hf_pow (2 * 1) x, hu_val x]; ring_nf]
        exact (hint_k 0 3 (by norm_num)).1.sub (hint_k 1 3 (by norm_num)).1
    have hJ2_int : ∀ j k, Integrable
        (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x j * u θ₀ x k) μ := fun j k ↦ by
      fin_cases j; fin_cases k
      change Integrable (fun x ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x 0 * u θ₀ x 0) μ
      rw [show (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1) * u θ₀ x 0 * u θ₀ x 0) =
          fun x ↦ x ^ 0 * Real.exp (-(3 * x)) - 2 * (x ^ 1 * Real.exp (-(3 * x))) +
            x ^ 2 * Real.exp (-(3 * x)) from
        funext fun x ↦ by rw [hf_pow (2 * 1) x, hu_val x]; ring_nf]
      exact ((hint_k 0 3 (by norm_num)).1.sub
        ((hint_k 1 3 (by norm_num)).1.const_mul 2)).add (hint_k 2 3 (by norm_num)).1
    have hf3_int : Integrable (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1)) μ := by
      rw [show (fun x : ℝ ↦ f θ₀ x ^ (2 * (1 : ℝ) + 1)) =
          fun x ↦ x ^ 0 * Real.exp (-(3 * x)) from
        funext fun x ↦ by rw [hf_pow (2 * 1) x]; ring_nf]
      exact (hint_k 0 3 (by norm_num)).1
    have hK := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (rpdKMat_eq (α := (1 : ℝ)) (μ := μ) (f := f) (u := u) (θ := θ₀) zero_le_one
        (ae_of_all _ fun x ↦ by rw [hf_val]; exact (Real.exp_pos _).le)
        (by rw [show 2 * (1 : ℝ) = 2 by norm_num, hkappa_eval 2 (by norm_num)]; norm_num)
        hf3_int hξ2_int hJ2_int)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      show 2 * (1 : ℝ) = 2 by norm_num] at hK
    rw [hK, hkappa_eval 2 (by norm_num), hc2, hc1]; norm_num
  exact ⟨hnt, μ, f, u, θ₀, rfl, zero_lt_one, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hf_pos,
    hf_mass, hf_grad, hc0, hc1, hc2, hne1, hne21, hK_ne⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
