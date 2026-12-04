/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.SchwartzPolynomialGrowth
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Overdamped Langevin SDE: Generators, Adjoints, Coupled Operators, and Envelope Bounds

This module develops foundational operators, structural regularity and contractivity conditions,
global strong well-posedness, discrete-time drift envelope bounds, and multidimensional
Ornstein–Uhlenbeck theory for overdamped Langevin diffusions on `EuclideanSpace ℝ (Fin d)`
under standard Lean axioms:

1. **Differential, adjoint, and coupled generators**:
   - Overdamped Langevin generator `PaperLib.ProbabilityTheory.overdampedGenerator`
     ($\mathcal{L}_b^\beta f = \langle b, \nabla f \rangle + \beta^{-1} \Delta f$), directional
     derivative operator `PaperLib.ProbabilityTheory.directionalDerivOp`
     ($\widetilde{\mathcal{L}}_F f = \langle F, \nabla f \rangle$), drift perturbation
     decompositions (`PaperLib.ProbabilityTheory.overdampedGenerator_add_drift`,
     `PaperLib.ProbabilityTheory.overdampedGenerator_add_smul`), and linearity lemmas;
   - Formal $L^2(\rho_0)$ adjoints `PaperLib.ProbabilityTheory.densityDirectionalAdjoint`,
     `PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator`, and symmetry in the reversible
     regime $b = \beta^{-1} \nabla \log \rho_0$
     (`PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator_eq_self_of_reversible`);
   - Synchronous coupled generator `PaperLib.ProbabilityTheory.overdampedCoupledGenerator` for two
     drifts $(b_1, b_2)$ on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` and its action on
     constants and separable sum/difference observables
     (`PaperLib.ProbabilityTheory.overdampedCoupledGenerator_const`,
     `PaperLib.ProbabilityTheory.overdampedCoupledGenerator_productSum`,
     `PaperLib.ProbabilityTheory.overdampedCoupledGenerator_productSub`).
2. **Structural conditions, SDE well-posedness, and discrete drift envelopes**:
   - Contractivity at infinity (`PaperLib.ProbabilityTheory.IsContractiveAtInfDrift`), smooth
     polynomial-growth vector fields (`PaperLib.ProbabilityTheory.IsPolyGrowthVectorField`), and
     smooth reference probability densities (`PaperLib.ProbabilityTheory.IsSmoothRefDensity`);
   - Overdamped noise dispersion `PaperLib.ProbabilityTheory.overdampedNoiseDispersion`,
     diffusivity-matching identities
     (`PaperLib.ProbabilityTheory.norm_sq_overdampedNoiseDispersion`,
     `PaperLib.ProbabilityTheory.sum_norm_sq_overdampedNoiseDispersion`), strong $L^2$ SDE solutions
     `PaperLib.ProbabilityTheory.IsOverdampedSDE` (requiring `0 < β`), and global strong
     well-posedness (`PaperLib.ProbabilityTheory.exists_isOverdampedSDE`,
     `PaperLib.ProbabilityTheory.exists_isOverdampedSDE_add_smul`);
   - Fréchet directional inner-product bounds
     `PaperLib.ProbabilityTheory.inner_fderiv_le_of_lipschitz` and
     `PaperLib.ProbabilityTheory.inner_fderiv_add_smul_le` on real inner product spaces;
   - Piecewise-affine discrete Euler drift envelope
     `PaperLib.ProbabilityTheory.discreteDriftEnvelope` above cutoff
     `PaperLib.ProbabilityTheory.discreteDriftCutoff`, with nonnegativity, measurability,
     monotonicity, and the two-point contraction estimate
     `PaperLib.ProbabilityTheory.norm_add_smul_sub_le_discreteDriftEnvelope`.
3. **Polynomial-growth closure and Ornstein–Uhlenbeck theory**:
   - Closure of `IsPolyGrowthVectorField` under addition, scalar multiplication, and subtraction,
     and closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$
     (`ProbabilityTheory.IsPolyGrowthSmooth`) under all differential and adjoint operators above;
   - Arbitrary-dimension Ornstein–Uhlenbeck lemmas covering contractivity at infinity, Lipschitz
     regularity, smooth polynomial-growth drift and log-density, Gaussian normalization, reversible
     adjoint identity, and global strong SDE well-posedness.

## Main definitions

* `PaperLib.ProbabilityTheory.overdampedGenerator`,
  `PaperLib.ProbabilityTheory.directionalDerivOp`,
  `PaperLib.ProbabilityTheory.densityDirectionalAdjointConst`,
  `PaperLib.ProbabilityTheory.densityDirectionalAdjoint`,
  `PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator`,
  `PaperLib.ProbabilityTheory.productSum`,
  `PaperLib.ProbabilityTheory.overdampedCoupledGenerator`.
* `PaperLib.ProbabilityTheory.IsContractiveAtInfDrift`,
  `PaperLib.ProbabilityTheory.IsPolyGrowthVectorField`,
  `PaperLib.ProbabilityTheory.IsSmoothRefDensity`,
  `PaperLib.ProbabilityTheory.overdampedNoiseDispersion`,
  `PaperLib.ProbabilityTheory.IsOverdampedSDE`.
* `PaperLib.ProbabilityTheory.discreteDriftCutoff`,
  `PaperLib.ProbabilityTheory.discreteDriftEnvelope`.

## Main results

* `PaperLib.ProbabilityTheory.overdampedGenerator_add_drift`,
  `PaperLib.ProbabilityTheory.overdampedGenerator_add_smul`,
  `PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator_eq_self_of_reversible`,
  `PaperLib.ProbabilityTheory.overdampedCoupledGenerator_const`,
  `PaperLib.ProbabilityTheory.overdampedCoupledGenerator_productSum`,
  `PaperLib.ProbabilityTheory.overdampedCoupledGenerator_productSub`.
* `PaperLib.ProbabilityTheory.norm_sq_overdampedNoiseDispersion`,
  `PaperLib.ProbabilityTheory.sum_norm_sq_overdampedNoiseDispersion`,
  `PaperLib.ProbabilityTheory.not_isOverdampedSDE_of_nonpos`,
  `PaperLib.ProbabilityTheory.exists_isOverdampedSDE`,
  `PaperLib.ProbabilityTheory.exists_isOverdampedSDE_add_smul`,
  `PaperLib.ProbabilityTheory.inner_fderiv_le_of_lipschitz`,
  `PaperLib.ProbabilityTheory.inner_fderiv_add_smul_le`,
  `PaperLib.ProbabilityTheory.monotoneOn_discreteDriftEnvelope`,
  `PaperLib.ProbabilityTheory.norm_add_smul_sub_le_discreteDriftEnvelope`.
* `PaperLib.ProbabilityTheory.isPolyGrowthSmooth_directionalDerivOp`,
  `PaperLib.ProbabilityTheory.isPolyGrowthSmooth_overdampedGenerator`,
  `PaperLib.ProbabilityTheory.isPolyGrowthSmooth_overdampedDensityAdjointGenerator`,
  `PaperLib.ProbabilityTheory.isContractiveAtInfDrift_neg_smul_id`,
  `PaperLib.ProbabilityTheory.lipschitzWith_neg_smul_id`,
  `PaperLib.ProbabilityTheory.isPolyGrowthVectorField_neg_smul_id`,
  `PaperLib.ProbabilityTheory.isPolyGrowthSmooth_neg_mul_norm_sq_sub`,
  `PaperLib.ProbabilityTheory.isSmoothRefDensity_gaussian`,
  `PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator_ornsteinUhlenbeck`,
  `PaperLib.ProbabilityTheory.exists_isOverdampedSDE_ornsteinUhlenbeck`.

## References

* [G. A. Pavliotis, *Stochastic Processes and Applications*][pavliotis2014] (2014), Springer,
  doi:10.1007/978-1-4939-1323-7.
* [V. I. Bogachev, N. V. Krylov, M. Röckner, and S. V. Shaposhnikov,
  *Fokker–Planck–Kolmogorov Equations*][bkrs2015] (2015), American Mathematical Society,
  doi:10.1090/surv/207.
* [G. O. Roberts and R. L. Tweedie, *Exponential Convergence of Langevin Distributions and Their
  Discrete Approximations*][roberts1996] (1996), Bernoulli, doi:10.2307/3318418.
* [A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin
  algorithm*][durmus2017] (2017), The Annals of Applied Probability, doi:10.1214/16-aap1238.
* [P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential
  Equations*][kloeden1992] (1992), Springer, doi:10.1007/978-3-662-12616-5.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Differential, Adjoint, and Coupled Operators -/

section Generators

variable {d : ℕ}

/-- Overdamped Langevin generator
$\mathcal{L}_b^\beta f(x) = \langle b(x), \nabla f(x) \rangle + \beta^{-1} \Delta f(x)$. -/
def overdampedGenerator (β : ℝ) (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b x, eucGrad f x⟫_ℝ + β⁻¹ * eucLaplacian f x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.overdampedGenerator`. -/
theorem overdampedGenerator_def (β : ℝ) (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    overdampedGenerator β b f = fun x ↦ ⟪b x, eucGrad f x⟫_ℝ + β⁻¹ * eucLaplacian f x := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.overdampedGenerator`. -/
@[simp, grind =]
theorem overdampedGenerator_apply (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b f x = ⟪b x, eucGrad f x⟫_ℝ + β⁻¹ * eucLaplacian f x := by rfl

/-- First-order directional derivative operator
$\widetilde{\mathcal{L}}_F f(x) = \langle F(x), \nabla f(x) \rangle$. -/
def directionalDerivOp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪F x, eucGrad f x⟫_ℝ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.directionalDerivOp`. -/
theorem directionalDerivOp_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    directionalDerivOp F f = fun x ↦ ⟪F x, eucGrad f x⟫_ℝ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.directionalDerivOp`. -/
@[simp, grind =]
theorem directionalDerivOp_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalDerivOp F f x = ⟪F x, eucGrad f x⟫_ℝ := by rfl

/-- Drift addition identity for `overdampedGenerator`:
$\mathcal{L}_{b_1 + b_2}^\beta f(x) = \mathcal{L}_{b_1}^\beta f(x) +
\widetilde{\mathcal{L}}_{b_2} f(x)$. -/
theorem overdampedGenerator_add_drift (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β (fun z ↦ b₁ z + b₂ z) f x =
      overdampedGenerator β b₁ f x + directionalDerivOp b₂ f x := by
  simp only [overdampedGenerator_apply, directionalDerivOp_apply, inner_add_left]
  ring

/-- Linear drift perturbation identity for `overdampedGenerator`:
$\mathcal{L}_{b + \eta F}^\beta f(x) = \mathcal{L}_b^\beta f(x) +
\eta\,\widetilde{\mathcal{L}}_F f(x)$. -/
theorem overdampedGenerator_add_smul (β : ℝ)
    (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β (fun z ↦ b z + η • F z) f x =
      overdampedGenerator β b f x + η * directionalDerivOp F f x := by
  simp only [overdampedGenerator_apply, directionalDerivOp_apply, inner_add_left,
    real_inner_smul_left]
  ring

/-- `directionalDerivOp` annihilates constant functions. -/
theorem directionalDerivOp_const (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalDerivOp F (fun _ ↦ c) x = 0 := by
  simp [directionalDerivOp_apply, eucGrad_const]

/-- Additivity of `directionalDerivOp` at points of differentiability. -/
theorem directionalDerivOp_add (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directionalDerivOp F (fun y ↦ f y + g y) x =
      directionalDerivOp F f x + directionalDerivOp F g x := by
  simp only [directionalDerivOp_apply, eucGrad_add hf hg, inner_add_right]

/-- Scalar homogeneity of `directionalDerivOp`. -/
theorem directionalDerivOp_const_mul (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalDerivOp F (fun y ↦ c * f y) x = c * directionalDerivOp F f x := by
  simp only [directionalDerivOp_apply, eucGrad_const_mul, real_inner_smul_right]

/-- Negation rule for `directionalDerivOp`. -/
theorem directionalDerivOp_neg (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalDerivOp F (fun y ↦ -f y) x = -directionalDerivOp F f x := by
  simp only [directionalDerivOp_apply, eucGrad_neg, inner_neg_right]

/-- Subtraction rule for `directionalDerivOp` at points of differentiability. -/
theorem directionalDerivOp_sub (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directionalDerivOp F (fun y ↦ f y - g y) x =
      directionalDerivOp F f x - directionalDerivOp F g x := by
  simp only [directionalDerivOp_apply, eucGrad_sub hf hg, inner_sub_right]

/-- `overdampedGenerator` annihilates constant functions. -/
theorem overdampedGenerator_const (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b (fun _ ↦ c) x = 0 := by
  simp [overdampedGenerator_apply, eucGrad_const, eucLaplacian_const]

/-- Additivity of `overdampedGenerator` on $C^2$ observables. -/
theorem overdampedGenerator_add (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b (fun y ↦ f y + g y) x =
      overdampedGenerator β b f x + overdampedGenerator β b g x := by
  have hfx : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)).differentiableAt
  have hgx : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)).differentiableAt
  simp only [overdampedGenerator_apply, eucGrad_add hfx hgx, eucLaplacian_add hf hg,
    inner_add_right]
  ring

/-- Scalar homogeneity of `overdampedGenerator`. -/
theorem overdampedGenerator_const_mul (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b (fun y ↦ c * f y) x = c * overdampedGenerator β b f x := by
  simp only [overdampedGenerator_apply, eucGrad_const_mul, eucLaplacian_const_mul,
    real_inner_smul_right]
  ring

/-- Negation rule for `overdampedGenerator`. -/
theorem overdampedGenerator_neg (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b (fun y ↦ -f y) x = -overdampedGenerator β b f x := by
  simp only [overdampedGenerator_apply, eucGrad_neg, eucLaplacian_neg, inner_neg_right]
  ring

/-- Subtraction rule for `overdampedGenerator` on $C^2$ observables. -/
theorem overdampedGenerator_sub (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    overdampedGenerator β b (fun y ↦ f y - g y) x =
      overdampedGenerator β b f x - overdampedGenerator β b g x := by
  simpa only [sub_eq_add_neg, overdampedGenerator_neg] using overdampedGenerator_add β b hf hg.neg x

/-- Zero-order multiplier $-\nabla \cdot F(x) - \langle F(x), \nabla \log \rho_0(x) \rangle$ in
the $L^2(\rho_0)$-adjoint of $\widetilde{\mathcal{L}}_F$. -/
def densityDirectionalAdjointConst (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eucDiv F x - ⟪F x, eucGrad logRho x⟫_ℝ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityDirectionalAdjointConst`. -/
theorem densityDirectionalAdjointConst_def (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    densityDirectionalAdjointConst logRho F =
      fun x ↦ -eucDiv F x - ⟪F x, eucGrad logRho x⟫_ℝ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.densityDirectionalAdjointConst`. -/
@[simp, grind =]
theorem densityDirectionalAdjointConst_apply (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    densityDirectionalAdjointConst logRho F x = -eucDiv F x - ⟪F x, eucGrad logRho x⟫_ℝ := by rfl

/-- Formal $L^2(\rho_0)$-adjoint $\widetilde{\mathcal{L}}_F^* g =
-\langle F, \nabla g \rangle - (\nabla \cdot F + \langle F, \nabla \log \rho_0 \rangle) g$
for $\rho_0(dx) = e^{\log \rho_0(x)}\,dx$. -/
def densityDirectionalAdjoint (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -directionalDerivOp F g x + densityDirectionalAdjointConst logRho F x * g x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityDirectionalAdjoint`. -/
theorem densityDirectionalAdjoint_def (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityDirectionalAdjoint logRho F g =
      fun x ↦ -directionalDerivOp F g x + densityDirectionalAdjointConst logRho F x * g x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.densityDirectionalAdjoint`. -/
@[simp, grind =]
theorem densityDirectionalAdjoint_apply (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    densityDirectionalAdjoint logRho F g x =
      -directionalDerivOp F g x + densityDirectionalAdjointConst logRho F x * g x := by rfl

/-- Formal $L^2(\rho_0)$-adjoint $\mathcal{L}_{b,\ell}^{\beta,*} g$ of `overdampedGenerator β b`
with respect to $\rho_0(dx) = e^{\log \rho_0(x)}\,dx$. -/
def overdampedDensityAdjointGenerator (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪-b x + (2 * β⁻¹) • eucGrad logRho x, eucGrad g x⟫_ℝ +
    (-eucDiv b x - ⟪b x, eucGrad logRho x⟫_ℝ +
      β⁻¹ * (eucLaplacian logRho x + ‖eucGrad logRho x‖ ^ 2)) * g x +
    β⁻¹ * eucLaplacian g x

/-- Definitional unfolding of
`PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator`. -/
theorem overdampedDensityAdjointGenerator_def (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (logRho g : EuclideanSpace ℝ (Fin d) → ℝ) :
    overdampedDensityAdjointGenerator β b logRho g =
      fun x ↦ ⟪-b x + (2 * β⁻¹) • eucGrad logRho x, eucGrad g x⟫_ℝ +
        (-eucDiv b x - ⟪b x, eucGrad logRho x⟫_ℝ +
          β⁻¹ * (eucLaplacian logRho x + ‖eucGrad logRho x‖ ^ 2)) * g x +
        β⁻¹ * eucLaplacian g x := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.overdampedDensityAdjointGenerator`. -/
@[simp, grind =]
theorem overdampedDensityAdjointGenerator_apply (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (logRho g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedDensityAdjointGenerator β b logRho g x =
      ⟪-b x + (2 * β⁻¹) • eucGrad logRho x, eucGrad g x⟫_ℝ +
        (-eucDiv b x - ⟪b x, eucGrad logRho x⟫_ℝ +
          β⁻¹ * (eucLaplacian logRho x + ‖eucGrad logRho x‖ ^ 2)) * g x +
        β⁻¹ * eucLaplacian g x := by rfl

/-- **Reversible self-adjointness**: when $b = \beta^{-1} \nabla \log \rho_0$, the formal
$L^2(\rho_0)$-adjoint $\mathcal{L}_{b,\ell}^{\beta,*}$ coincides pointwise with
$\mathcal{L}_b^\beta$. -/
theorem overdampedDensityAdjointGenerator_eq_self_of_reversible (β : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (logRho g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : b = fun x ↦ β⁻¹ • eucGrad logRho x) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedDensityAdjointGenerator β b logRho g x = overdampedGenerator β b g x := by
  subst hb
  have hdiv : eucDiv (fun y ↦ β⁻¹ • eucGrad logRho y) x = β⁻¹ * eucLaplacian logRho x := by
    rw [eucDiv_apply, eucLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (fun y ↦ (β⁻¹ • eucGrad logRho y) i) =
        fun y ↦ β⁻¹ * eucPartial i logRho y := by
      ext y; simp [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
    rw [hcoord, eucPartial_const_mul, eucHessian_apply]
  have hdrift : -(β⁻¹ • eucGrad logRho x) + (2 * β⁻¹) • eucGrad logRho x =
      β⁻¹ • eucGrad logRho x := by
    rw [← neg_smul, ← add_smul]
    congr 1
    ring
  have hinner : ⟪β⁻¹ • eucGrad logRho x, eucGrad logRho x⟫_ℝ =
      β⁻¹ * ‖eucGrad logRho x‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [overdampedDensityAdjointGenerator_apply, overdampedGenerator_apply, hdiv, hdrift, hinner]
  ring

/-- Separable sum observable $(f \oplus g)(x, y) = f(x) + g(y)$ on product space. -/
def productSum (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  f p.1 + g p.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.productSum`. -/
theorem productSum_def (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    productSum f g = fun p ↦ f p.1 + g p.2 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.productSum`. -/
@[simp, grind =]
theorem productSum_apply (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    productSum f g p = f p.1 + g p.2 := by rfl

/-- Synchronous coupled generator acting on two-variable observables $\varphi(x, y)$ for a pair of
drifts $(b_1, b_2)$ via $\mathcal{L}_{b_1}^{\beta,(1)} \varphi +
\mathcal{L}_{b_2}^{\beta,(2)} \varphi +
2\beta^{-1} \sum_{i=0}^{d-1} \partial_{x_i} \partial_{y_i} \varphi$. -/
def overdampedCoupledGenerator (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  overdampedGenerator β b₁ (fun x ↦ φ (x, p.2)) p.1 +
    overdampedGenerator β b₂ (fun y ↦ φ (p.1, y)) p.2 +
    (2 * β⁻¹) * ∑ i : Fin d,
      eucPartial i (fun x ↦ eucPartial i (fun y ↦ φ (x, y)) p.2) p.1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.overdampedCoupledGenerator`. -/
theorem overdampedCoupledGenerator_def (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    overdampedCoupledGenerator β b₁ b₂ φ =
      fun p ↦ overdampedGenerator β b₁ (fun x ↦ φ (x, p.2)) p.1 +
        overdampedGenerator β b₂ (fun y ↦ φ (p.1, y)) p.2 +
        (2 * β⁻¹) * ∑ i : Fin d,
          eucPartial i (fun x ↦ eucPartial i (fun y ↦ φ (x, y)) p.2) p.1 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.overdampedCoupledGenerator`. -/
@[simp, grind =]
theorem overdampedCoupledGenerator_apply (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    overdampedCoupledGenerator β b₁ b₂ φ p =
      overdampedGenerator β b₁ (fun x ↦ φ (x, p.2)) p.1 +
        overdampedGenerator β b₂ (fun y ↦ φ (p.1, y)) p.2 +
        (2 * β⁻¹) * ∑ i : Fin d,
          eucPartial i (fun x ↦ eucPartial i (fun y ↦ φ (x, y)) p.2) p.1 := by rfl

/-- `overdampedCoupledGenerator` annihilates constant functions. -/
theorem overdampedCoupledGenerator_const (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    overdampedCoupledGenerator β b₁ b₂ (fun _ ↦ c) p = 0 := by
  have hcross : ∑ i : Fin d,
      eucPartial i (fun _ ↦ eucPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) p.2) p.1 =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [eucPartial_apply, fderiv_const_apply, zero_apply]
  rw [overdampedCoupledGenerator_apply, overdampedGenerator_const, overdampedGenerator_const,
    hcross, mul_zero, add_zero, add_zero]

/-- Action of `overdampedCoupledGenerator` on separable sums `productSum f g`: mixed partials
vanish, leaving $\mathcal{L}_{b_1}^\beta f(x) + \mathcal{L}_{b_2}^\beta g(y)$. -/
theorem overdampedCoupledGenerator_productSum (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    overdampedCoupledGenerator β b₁ b₂ (productSum f g) p =
      overdampedGenerator β b₁ f p.1 + overdampedGenerator β b₂ g p.2 := by
  have h1 : overdampedGenerator β b₁ (fun x ↦ f x + g p.2) p.1 =
      overdampedGenerator β b₁ f p.1 := by
    simp only [overdampedGenerator_apply, eucGrad_add_const, eucLaplacian_add_const]
  have h2 : overdampedGenerator β b₂ (fun y ↦ f p.1 + g y) p.2 =
      overdampedGenerator β b₂ g p.2 := by
    simp only [overdampedGenerator_apply, eucGrad_const_add, eucLaplacian_const_add]
  have hcross : ∑ i : Fin d,
      eucPartial i (fun x ↦ eucPartial i (fun y ↦ f x + g y) p.2) p.1 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hin : (fun x ↦ eucPartial i (fun y ↦ f x + g y) p.2) =
        fun _ ↦ eucPartial i g p.2 := funext fun x ↦ by rw [eucPartial_const_add]
    rw [hin, eucPartial_apply]
    change fderiv ℝ (Function.const _ _) p.1 (EuclideanSpace.single i 1) = 0
    rw [fderiv_const]
    simp
  simp only [overdampedCoupledGenerator_apply, productSum_apply, h1, h2, hcross, mul_zero,
    add_zero]

/-- Action of `overdampedCoupledGenerator` on separable differences `fun p ↦ f p.1 - g p.2`:
mixed partials vanish, leaving $\mathcal{L}_{b_1}^\beta f(x) - \mathcal{L}_{b_2}^\beta g(y)$. -/
theorem overdampedCoupledGenerator_productSub (β : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    overdampedCoupledGenerator β b₁ b₂ (fun q ↦ f q.1 - g q.2) p =
      overdampedGenerator β b₁ f p.1 - overdampedGenerator β b₂ g p.2 := by
  have h1 : overdampedGenerator β b₁ (fun x ↦ f x - g p.2) p.1 =
      overdampedGenerator β b₁ f p.1 := by
    simp only [overdampedGenerator_apply, eucGrad_sub_const, eucLaplacian_sub_const]
  have h2 : overdampedGenerator β b₂ (fun y ↦ f p.1 - g y) p.2 =
      -overdampedGenerator β b₂ g p.2 := by
    simp only [overdampedGenerator_apply, eucGrad_const_sub, eucLaplacian_const_sub,
      inner_neg_right]
    ring
  have hcross : ∑ i : Fin d,
      eucPartial i (fun x ↦ eucPartial i (fun y ↦ f x - g y) p.2) p.1 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hin : (fun x ↦ eucPartial i (fun y ↦ f x - g y) p.2) =
        fun _ ↦ -eucPartial i g p.2 := funext fun x ↦ by rw [eucPartial_const_sub]
    rw [hin, eucPartial_apply]
    change fderiv ℝ (Function.const _ _) p.1 (EuclideanSpace.single i 1) = 0
    rw [fderiv_const]
    simp
  rw [overdampedCoupledGenerator_apply, h1, h2, hcross, mul_zero, add_zero, sub_eq_add_neg]

end Generators

/-! ### 2. Structural Assumptions, SDE Well-Posedness, and Drift Envelope Bounds -/

section AssumptionsAndSDE

variable {d : ℕ}

/-- Contractivity at infinity for a drift field `b`: there exist `m > 0` and `M ≥ 0` such that
$\langle x - y, b(x) - b(y) \rangle \le -m \|x - y\|^2$ whenever $\|x - y\| \ge M$. -/
def IsContractiveAtInfDrift (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m M : ℝ) : Prop :=
  0 < m ∧ 0 ≤ M ∧ ∀ x y : EuclideanSpace ℝ (Fin d), M ≤ ‖x - y‖ →
    ⟪x - y, b x - b y⟫_ℝ ≤ -m * ‖x - y‖ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsContractiveAtInfDrift`. -/
theorem isContractiveAtInfDrift_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m M : ℝ) :
    IsContractiveAtInfDrift b m M = (0 < m ∧ 0 ≤ M ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      M ≤ ‖x - y‖ → ⟪x - y, b x - b y⟫_ℝ ≤ -m * ‖x - y‖ ^ 2) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsContractiveAtInfDrift`. -/
@[grind =]
theorem isContractiveAtInfDrift_iff (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m M : ℝ) :
    IsContractiveAtInfDrift b m M ↔ 0 < m ∧ 0 ≤ M ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      M ≤ ‖x - y‖ → ⟪x - y, b x - b y⟫_ℝ ≤ -m * ‖x - y‖ ^ 2 := by
  rw [isContractiveAtInfDrift_def]

/-- Smooth polynomial-growth vector field: every coordinate component of `v` belongs to
$C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ (`ProbabilityTheory.IsPolyGrowthSmooth`). -/
def IsPolyGrowthVectorField (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, IsPolyGrowthSmooth (fun x ↦ v x i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPolyGrowthVectorField`. -/
theorem isPolyGrowthVectorField_def
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPolyGrowthVectorField v = ∀ i : Fin d, IsPolyGrowthSmooth (fun x ↦ v x i) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPolyGrowthVectorField`. -/
@[grind =]
theorem isPolyGrowthVectorField_iff
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPolyGrowthVectorField v ↔ ∀ i : Fin d, IsPolyGrowthSmooth (fun x ↦ v x i) := by
  rw [isPolyGrowthVectorField_def]

/-- Smooth reference probability density: `logRho ∈ IsPolyGrowthSmooth` and `ρ` is a probability
measure equal to Lebesgue measure weighted by `exp ∘ logRho`. -/
def IsSmoothRefDensity (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsPolyGrowthSmooth logRho ∧ IsProbabilityMeasure ρ ∧
    ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logRho x)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsSmoothRefDensity`. -/
theorem isSmoothRefDensity_def (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSmoothRefDensity logRho ρ = (IsPolyGrowthSmooth logRho ∧ IsProbabilityMeasure ρ ∧
      ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logRho x)))) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsSmoothRefDensity`. -/
@[grind =]
theorem isSmoothRefDensity_iff (logRho : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSmoothRefDensity logRho ρ ↔ IsPolyGrowthSmooth logRho ∧ IsProbabilityMeasure ρ ∧
      ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logRho x))) := by
  rw [isSmoothRefDensity_def]

/-- Constant isotropic dispersion columns $\sigma_j^\beta(x) = \sqrt{2 / \beta}\,e_j$ for the
overdamped Langevin SDE $dX_t = b(X_t)\,dt + \sqrt{2/\beta}\,dW_t$. -/
def overdampedNoiseDispersion (β : ℝ) (j : Fin d)
    (_ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (2 / β) • EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.overdampedNoiseDispersion`. -/
theorem overdampedNoiseDispersion_def (β : ℝ) (j : Fin d) :
    overdampedNoiseDispersion (d := d) β j =
      fun _ ↦ Real.sqrt (2 / β) • EuclideanSpace.single j (1 : ℝ) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.overdampedNoiseDispersion`. -/
@[simp, grind =]
theorem overdampedNoiseDispersion_apply (β : ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    overdampedNoiseDispersion β j x = Real.sqrt (2 / β) • EuclideanSpace.single j (1 : ℝ) := by
  rfl

/-- Column diffusivity matching: for `0 < β`, each dispersion column satisfies
$\|\sigma_j^\beta(x)\|^2 = 2\beta^{-1}$. -/
theorem norm_sq_overdampedNoiseDispersion {β : ℝ} (hβ : 0 < β) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖overdampedNoiseDispersion β j x‖ ^ 2 = 2 * β⁻¹ := by
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, conj_trivial]
    change (1 : ℝ) * (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1
    simp
  rw [overdampedNoiseDispersion_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by positivity), hsingle, mul_one, div_eq_mul_inv]

/-- Total diffusivity matching: for `0 < β`,
$\sum_{j=0}^{d-1} \|\sigma_j^\beta(x)\|^2 = 2 d \beta^{-1}$. -/
theorem sum_norm_sq_overdampedNoiseDispersion {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ‖overdampedNoiseDispersion β j x‖ ^ 2 = 2 * (d : ℝ) * β⁻¹ := by
  simp_rw [norm_sq_overdampedNoiseDispersion hβ _ x, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- Strong $L^2$ solution predicate for the overdamped Langevin SDE
$dX_t = b(X_t)\,dt + \sqrt{2/\beta}\,dW_t$, $X_0 = X_0$, requiring positive inverse
temperature `0 < β`. -/
def IsOverdampedSDE {Ω : Type*} [mΩ : MeasurableSpace Ω] (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < β ∧ IsMultidimItoSDESolution ℱ W P hW b (overdampedNoiseDispersion β) X X₀

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsOverdampedSDE`. -/
theorem isOverdampedSDE_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsOverdampedSDE β b ℱ W P hW X X₀ =
      (0 < β ∧ IsMultidimItoSDESolution ℱ W P hW b (overdampedNoiseDispersion β) X X₀) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsOverdampedSDE`. -/
@[grind =]
theorem isOverdampedSDE_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (β : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsOverdampedSDE β b ℱ W P hW X X₀ ↔
      0 < β ∧ IsMultidimItoSDESolution ℱ W P hW b (overdampedNoiseDispersion β) X X₀ := by
  rw [isOverdampedSDE_def]

/-- Positivity of inverse temperature `0 < β` from `IsOverdampedSDE`. -/
theorem IsOverdampedSDE.pos {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsOverdampedSDE β b ℱ W P hW X X₀) : 0 < β := hX.1

/-- Underlying multivariate Itô SDE solution from `IsOverdampedSDE`. -/
theorem IsOverdampedSDE.isMultidimItoSDESolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsOverdampedSDE β b ℱ W P hW X X₀) :
    IsMultidimItoSDESolution ℱ W P hW b (overdampedNoiseDispersion β) X X₀ := hX.2

/-- Nonpositive inverse temperature `β ≤ 0` rules out `IsOverdampedSDE`. -/
theorem not_isOverdampedSDE_of_nonpos {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ}
    (hβ : β ≤ 0) (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    ¬ IsOverdampedSDE β b ℱ W P hW X X₀ :=
  fun h ↦ not_lt_of_ge hβ h.pos

/-- **Global strong well-posedness** of the overdamped Langevin SDE: whenever `0 < β`, `b` is
globally Lipschitz, `W` has a.s. continuous sample paths, and `X₀ ∈ L²(P, ℱ₀)`, there exists a
unique strong $L^2$ solution up to indistinguishability. -/
theorem exists_isOverdampedSDE {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ} (hβ : 0 < β)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_b : ℝ≥0}
    (hb : LipschitzWith L_b b)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsOverdampedSDE β b ℱ W P hW X X₀ ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ (Fin d)) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          X₀' =ᵐ[P] X₀ → IsOverdampedSDE β b ℱ W P hW X' X₀' → X' ≡ᵐ[P] X := by
  have hdrift_lip : ∀ x y, ‖b x - b y‖ ≤ (L_b : ℝ) * ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm] using hb.dist_le_mul x y
  have hσ_lip : ∀ x y, ∑ j : Fin d,
      ‖overdampedNoiseDispersion β j x - overdampedNoiseDispersion β j y‖ ^ 2 ≤
      (0 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := fun x y ↦ by
    simp [overdampedNoiseDispersion_apply]
  obtain ⟨X, hX, huniq⟩ :=
    exists_isMultidimItoSDESolution hW hW_cont hdrift_lip hσ_lip hX₀_meas hX₀_lp
  exact ⟨X, isOverdampedSDE_iff _ _ _ _ _ _ _ _ |>.mpr ⟨hβ, hX⟩,
    fun X₀' X' hX₀' hX' ↦ huniq X₀' X' hX₀' hX'.isMultidimItoSDESolution⟩

/-- **Global strong well-posedness for linearly perturbed drifts**: if `0 < β` and `b, F` are
globally Lipschitz, then the overdamped SDE with drift `x ↦ b x + η • F x` admits a unique strong
$L^2$ solution up to indistinguishability. -/
theorem exists_isOverdampedSDE_add_smul {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ} (hβ : 0 < β)
    {b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (η : ℝ) {L_b L_F : ℝ≥0}
    (hb : LipschitzWith L_b b) (hF : LipschitzWith L_F F)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsOverdampedSDE β (fun x ↦ b x + η • F x) ℱ W P hW X X₀ ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ (Fin d)) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          X₀' =ᵐ[P] X₀ →
            IsOverdampedSDE β (fun x ↦ b x + η • F x) ℱ W P hW X' X₀' → X' ≡ᵐ[P] X := by
  have hηF : LipschitzWith (‖η‖₊ * L_F) (fun z ↦ η • F z) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm]
      have hF_uv : ‖F u - F v‖ ≤ (L_F : ℝ) * ‖u - v‖ := by
        simpa only [dist_eq_norm] using hF.dist_le_mul u v
      calc ‖η‖ * ‖F u - F v‖
          ≤ ‖η‖ * ((L_F : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hF_uv (norm_nonneg η)
        _ = ‖η‖ * (L_F : ℝ) * ‖u - v‖ := by ring
  exact exists_isOverdampedSDE hβ (hb.add hηF) hW_cont hX₀_meas hX₀_lp

end AssumptionsAndSDE

section LipschitzDirectionalDerivative

/-- Fréchet directional inner-product bound for a Lipschitz map at a point of
differentiability: $\langle Df(x) h, h \rangle \le L \|h\|^2$. -/
theorem inner_fderiv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ≥0} {v : E → E} (hv_lip : LipschitzWith L v) {x : E}
    (hv_diff : DifferentiableAt ℝ v x) (h : E) :
    ⟪fderiv ℝ v x h, h⟫_ℝ ≤ (L : ℝ) * ‖h‖ ^ 2 := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ v (x + t • h)) (fderiv ℝ v x h) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
    have hdiff0 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hv_diff.hasFDerivAt
    exact hdiff0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (v (x + t • h) - v x)‖)
      (𝓝[≠] 0) (𝓝 ‖fderiv ℝ v x h‖) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hderiv).norm
    simpa [slope_def_module, zero_smul, add_zero, sub_zero] using ht
  have hbd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (v (x + t • h) - v x)‖ ≤ (L : ℝ) * ‖h‖ := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hlip : ‖v (x + t • h) - v x‖ ≤ (L : ℝ) * ‖(x + t • h) - x‖ := by
      simpa only [dist_eq_norm] using hv_lip.dist_le_mul (x + t • h) x
    calc ‖t⁻¹ • (v (x + t • h) - v x)‖
        = |t|⁻¹ * ‖v (x + t • h) - v x‖ := by rw [norm_smul, norm_inv, Real.norm_eq_abs]
      _ ≤ |t|⁻¹ * ((L : ℝ) * ‖(x + t • h) - x‖) := by gcongr
      _ = |t|⁻¹ * ((L : ℝ) * (|t| * ‖h‖)) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ = (L : ℝ) * ‖h‖ := by
          have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp [ht0]
  have hnorm : ‖fderiv ℝ v x h‖ ≤ (L : ℝ) * ‖h‖ := le_of_tendsto htend hbd
  calc ⟪fderiv ℝ v x h, h⟫_ℝ
      ≤ ‖fderiv ℝ v x h‖ * ‖h‖ := real_inner_le_norm _ _
    _ ≤ ((L : ℝ) * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg h)
    _ = (L : ℝ) * ‖h‖ ^ 2 := by ring

/-- Fréchet directional inner-product bound for a linearly perturbed Lipschitz vector field
$b + \eta F$ on any real inner product space:
$\langle D(b + \eta F)(x) h, h \rangle \le (L_b + |\eta| L_F) \|h\|^2$. -/
theorem inner_fderiv_add_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b F : E → E} {L_b L_F : ℝ≥0} (η : ℝ)
    (hb_lip : LipschitzWith L_b b) (hF_lip : LipschitzWith L_F F)
    {x : E} (hb_diff : DifferentiableAt ℝ b x) (hF_diff : DifferentiableAt ℝ F x)
    (h : E) :
    ⟪fderiv ℝ (fun z ↦ b z + η • F z) x h, h⟫_ℝ ≤ ((L_b : ℝ) + |η| * (L_F : ℝ)) * ‖h‖ ^ 2 := by
  have hηF : LipschitzWith (‖η‖₊ * L_F) (fun z ↦ η • F z) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm]
      have hF_uv : ‖F u - F v‖ ≤ (L_F : ℝ) * ‖u - v‖ := by
        simpa only [dist_eq_norm] using hF_lip.dist_le_mul u v
      calc ‖η‖ * ‖F u - F v‖
          ≤ ‖η‖ * ((L_F : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hF_uv (norm_nonneg η)
        _ = ‖η‖ * (L_F : ℝ) * ‖u - v‖ := by ring
  have hlip : LipschitzWith (L_b + ‖η‖₊ * L_F) (fun z ↦ b z + η • F z) := hb_lip.add hηF
  have hdiff : DifferentiableAt ℝ (fun z ↦ b z + η • F z) x :=
    hb_diff.add (hF_diff.const_smul η)
  simpa using inner_fderiv_le_of_lipschitz hlip hdiff h

end LipschitzDirectionalDerivative

section DiscreteDriftEnvelope

/-- Spatial cutoff radius $R = \max(M, 4 \eta_* M_F / m)$ above which the Euler drift of the
perturbed overdamped SDE contracts strictly. -/
def discreteDriftCutoff (m M M_F η_star : ℝ) : ℝ :=
  max M (4 * η_star * M_F / m)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteDriftCutoff`. -/
theorem discreteDriftCutoff_def (m M M_F η_star : ℝ) :
    discreteDriftCutoff m M M_F η_star = max M (4 * η_star * M_F / m) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discreteDriftCutoff`. -/
@[simp, grind =]
theorem discreteDriftCutoff_apply (m M M_F η_star : ℝ) :
    discreteDriftCutoff m M M_F η_star = max M (4 * η_star * M_F / m) := by rfl

/-- Continuous piecewise-affine discrete Euler drift envelope on $[0, \infty)$:
$(1 + \Delta t(L_b + \eta_* L_F)) r$ for $r \le R$ and
$(1 + \Delta t(L_b + \eta_* L_F)) R + (1 - \Delta t m / 4)(r - R)$ for $r > R$,
where $R = \mathrm{discreteDriftCutoff}(m, M, M_F, \eta_*)$. -/
def discreteDriftEnvelope (L_b L_F m M M_F η_star Δt r : ℝ) : ℝ :=
  let R := discreteDriftCutoff m M M_F η_star
  if r ≤ R then (1 + Δt * (L_b + η_star * L_F)) * r
  else (1 + Δt * (L_b + η_star * L_F)) * R + (1 - Δt * m / 4) * (r - R)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteDriftEnvelope`. -/
theorem discreteDriftEnvelope_def (L_b L_F m M M_F η_star Δt : ℝ) :
    discreteDriftEnvelope L_b L_F m M M_F η_star Δt = fun r ↦
      let R := discreteDriftCutoff m M M_F η_star
      if r ≤ R then (1 + Δt * (L_b + η_star * L_F)) * r
      else (1 + Δt * (L_b + η_star * L_F)) * R + (1 - Δt * m / 4) * (r - R) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discreteDriftEnvelope`. -/
@[simp, grind =]
theorem discreteDriftEnvelope_apply (L_b L_F m M M_F η_star Δt r : ℝ) :
    discreteDriftEnvelope L_b L_F m M M_F η_star Δt r =
      let R := discreteDriftCutoff m M M_F η_star
      if r ≤ R then (1 + Δt * (L_b + η_star * L_F)) * r
      else (1 + Δt * (L_b + η_star * L_F)) * R + (1 - Δt * m / 4) * (r - R) := by rfl

/-- At `r = 0`, `discreteDriftEnvelope` vanishes whenever `M ≥ 0`. -/
theorem discreteDriftEnvelope_zero (L_b L_F m M M_F η_star Δt : ℝ) (hM : 0 ≤ M) :
    discreteDriftEnvelope L_b L_F m M M_F η_star Δt 0 = 0 := by
  have hR : 0 ≤ discreteDriftCutoff m M M_F η_star := hM.trans (le_max_left _ _)
  rw [discreteDriftEnvelope_apply]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h, mul_zero]

/-- Value of `discreteDriftEnvelope` at the cutoff radius `discreteDriftCutoff m M M_F η_star`. -/
theorem discreteDriftEnvelope_at_cutoff (L_b L_F m M M_F η_star Δt : ℝ) :
    discreteDriftEnvelope L_b L_F m M M_F η_star Δt (discreteDriftCutoff m M M_F η_star) =
      (1 + Δt * (L_b + η_star * L_F)) * discreteDriftCutoff m M M_F η_star := by
  rw [discreteDriftEnvelope_apply]
  simp

/-- Nonnegativity of `discreteDriftEnvelope` for `r ≥ 0` under standard step-size bounds. -/
theorem discreteDriftEnvelope_nonneg {L_b L_F m M M_F η_star Δt r : ℝ}
    (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F) (hm : 0 < m) (hM : 0 ≤ M) (hη : 0 ≤ η_star)
    (hΔt0 : 0 ≤ Δt) (hΔt : Δt ≤ 4 / m) (hr : 0 ≤ r) :
    0 ≤ discreteDriftEnvelope L_b L_F m M M_F η_star Δt r := by
  rw [discreteDriftEnvelope_apply]
  dsimp only
  have hL : 0 ≤ 1 + Δt * (L_b + η_star * L_F) := by positivity
  have hc : 0 ≤ 1 - Δt * m / 4 := by
    have h4 : Δt * m ≤ 4 := (le_div_iff₀ hm).mp hΔt
    linarith
  have hR : 0 ≤ discreteDriftCutoff m M M_F η_star := hM.trans (le_max_left _ _)
  split_ifs with hle
  · exact mul_nonneg hL hr
  · have hlt : discreteDriftCutoff m M M_F η_star < r := lt_of_not_ge hle
    exact add_nonneg (mul_nonneg hL hR) (mul_nonneg hc (sub_nonneg.mpr hlt.le))

/-- Borel measurability of `r ↦ discreteDriftEnvelope ... r`. -/
@[fun_prop]
theorem measurable_discreteDriftEnvelope (L_b L_F m M M_F η_star Δt : ℝ) :
    Measurable (discreteDriftEnvelope L_b L_F m M M_F η_star Δt) := by
  rw [discreteDriftEnvelope_def]
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- Monotonicity of `discreteDriftEnvelope` on `[0, ∞)` when `0 ≤ Δt ≤ 4 / m` and parameters are
nonnegative with `0 < m`. -/
theorem monotoneOn_discreteDriftEnvelope {L_b L_F m M M_F η_star Δt : ℝ}
    (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F) (hm : 0 < m)
    (hη : 0 ≤ η_star) (hΔt0 : 0 ≤ Δt) (hΔt : Δt ≤ 4 / m) :
    MonotoneOn (discreteDriftEnvelope L_b L_F m M M_F η_star Δt) (Set.Ici 0) := by
  intro r₁ _ r₂ _ hr₁₂
  rw [discreteDriftEnvelope_apply, discreteDriftEnvelope_apply]
  dsimp only
  have hL : 0 ≤ 1 + Δt * (L_b + η_star * L_F) := by positivity
  have hc : 0 ≤ 1 - Δt * m / 4 := by
    have h4 : Δt * m ≤ 4 := (le_div_iff₀ hm).mp hΔt
    linarith
  let R := discreteDriftCutoff m M M_F η_star
  split_ifs with h1 h2 h2
  · exact mul_le_mul_of_nonneg_left hr₁₂ hL
  · have h2' : R < r₂ := lt_of_not_ge h2
    calc (1 + Δt * (L_b + η_star * L_F)) * r₁
        ≤ (1 + Δt * (L_b + η_star * L_F)) * R := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ (1 + Δt * (L_b + η_star * L_F)) * R + (1 - Δt * m / 4) * (r₂ - R) :=
          le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr h2'.le))
  · exact absurd (hr₁₂.trans h2) h1
  · gcongr

/-- **Two-point discrete Euler drift envelope bound**: under Lipschitz `b, F`, contractivity at
infinity of `b`, uniform bound `‖F‖ ≤ M_F`, `|η| ≤ η_star`, and admissible step size
$\Delta t \le m / (2 (L_b + \eta_* L_F)^2)$, the Euler step map $x \mapsto x + \Delta t(b(x) +
\eta F(x))$ is bounded in separation by `discreteDriftEnvelope`. -/
theorem norm_add_smul_sub_le_discreteDriftEnvelope {d : ℕ}
    {b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_b L_F : ℝ≥0} {m M M_F η_star η Δt : ℝ}
    (hb_lip : LipschitzWith L_b b) (hF_lip : LipschitzWith L_F F)
    (hcont : IsContractiveAtInfDrift b m M) (hF_bd : ∀ x, ‖F x‖ ≤ M_F)
    (hη : |η| ≤ η_star) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ m / (2 * ((L_b : ℝ) + η_star * (L_F : ℝ)) ^ 2))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(x + Δt • (b x + η • F x)) - (y + Δt • (b y + η • F y))‖ ≤
      discreteDriftEnvelope (L_b : ℝ) (L_F : ℝ) m M M_F η_star Δt ‖x - y‖ := by
  obtain ⟨hm, hM, hcontract⟩ := hcont
  have hη_nn : 0 ≤ η_star := (abs_nonneg η).trans hη
  have hMF_nn : 0 ≤ M_F := (norm_nonneg (F 0)).trans (hF_bd 0)
  let L : ℝ := (L_b : ℝ) + η_star * (L_F : ℝ)
  have hL_nn : 0 ≤ L := by positivity
  let R : ℝ := discreteDriftCutoff m M M_F η_star
  let r : ℝ := ‖x - y‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hdrift_lip : ‖(b x - b y) + η • (F x - F y)‖ ≤ L * r := by
    have hb_xy : ‖b x - b y‖ ≤ (L_b : ℝ) * r := by
      simpa only [dist_eq_norm] using hb_lip.dist_le_mul x y
    have hF_xy : ‖F x - F y‖ ≤ (L_F : ℝ) * r := by
      simpa only [dist_eq_norm] using hF_lip.dist_le_mul x y
    calc ‖(b x - b y) + η • (F x - F y)‖
        ≤ ‖b x - b y‖ + ‖η • (F x - F y)‖ := norm_add_le _ _
      _ = ‖b x - b y‖ + |η| * ‖F x - F y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (L_b : ℝ) * r + η_star * ((L_F : ℝ) * r) := by gcongr
      _ = L * r := by simp only [L]; ring
  have hstep_eq : (x + Δt • (b x + η • F x)) - (y + Δt • (b y + η • F y)) =
      (x - y) + Δt • ((b x - b y) + η • (F x - F y)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [discreteDriftEnvelope_apply]
  change ‖(x + Δt • (b x + η • F x)) - (y + Δt • (b y + η • F y))‖ ≤
    if r ≤ R then (1 + Δt * L) * r else (1 + Δt * L) * R + (1 - Δt * m / 4) * (r - R)
  split_ifs with hrR
  · rw [hstep_eq]
    calc ‖(x - y) + Δt • ((b x - b y) + η • (F x - F y))‖
        ≤ r + ‖Δt • ((b x - b y) + η • (F x - F y))‖ := norm_add_le _ _
      _ = r + Δt * ‖(b x - b y) + η • (F x - F y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hΔt0]
      _ ≤ r + Δt * (L * r) := by gcongr
      _ = (1 + Δt * L) * r := by ring
  · have hR_lt_r : R < r := lt_of_not_ge hrR
    have hR_nn : 0 ≤ R := hM.trans (le_max_left _ _)
    have hr_pos : 0 < r := lt_of_le_of_lt hR_nn hR_lt_r
    have hM_le_r : M ≤ r := (le_max_left M (4 * η_star * M_F / m)).trans hR_lt_r.le
    have hcut_le_r : 4 * η_star * M_F / m ≤ r :=
      (le_max_right M (4 * η_star * M_F / m)).trans hR_lt_r.le
    have hcontract_xy : ⟪x - y, b x - b y⟫_ℝ ≤ -m * r ^ 2 := hcontract x y hM_le_r
    have hm_le_Lb : m ≤ (L_b : ℝ) := by
      have hb_xy : ‖b x - b y‖ ≤ (L_b : ℝ) * r := by
        simpa only [dist_eq_norm] using hb_lip.dist_le_mul x y
      have hsq_le : m * r ^ 2 ≤ (L_b : ℝ) * r ^ 2 := by
        calc m * r ^ 2 ≤ -⟪x - y, b x - b y⟫_ℝ := by linarith
          _ = ⟪x - y, b y - b x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
          _ ≤ r * ‖b y - b x‖ := real_inner_le_norm _ _
          _ = r * ‖b x - b y‖ := by rw [norm_sub_rev]
          _ ≤ r * ((L_b : ℝ) * r) := by gcongr
          _ = (L_b : ℝ) * r ^ 2 := by ring
      exact le_of_mul_le_mul_right hsq_le (sq_pos_of_pos hr_pos)
    have hm_le_L : m ≤ L := hm_le_Lb.trans (le_add_of_nonneg_right (by positivity))
    have hL_pos : 0 < L := lt_of_lt_of_le hm hm_le_L
    have hΔt_L2 : Δt * L ^ 2 ≤ m / 2 := by
      have h2L2 : 0 < 2 * L ^ 2 := by positivity
      calc Δt * L ^ 2 ≤ (m / (2 * L ^ 2)) * L ^ 2 := by gcongr
        _ = m / 2 := by field_simp [hL_pos.ne']
    have hΔt_m : Δt * m ≤ 1 / 2 := by
      calc Δt * m ≤ (m / (2 * L ^ 2)) * m := by gcongr
        _ = (m / L) ^ 2 / 2 := by field_simp
        _ ≤ 1 ^ 2 / 2 := by
            gcongr
            exact (div_le_one hL_pos).mpr hm_le_L
        _ = 1 / 2 := by norm_num
    have hc_nn : 0 ≤ 1 - Δt * m / 4 := by linarith
    have hF_diff : ‖F x - F y‖ ≤ 2 * M_F := by
      calc ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
        _ ≤ M_F + M_F := add_le_add (hF_bd x) (hF_bd y)
        _ = 2 * M_F := by ring
    have hF_inner : η * ⟪x - y, F x - F y⟫_ℝ ≤ 2 * η_star * M_F * r := by
      calc η * ⟪x - y, F x - F y⟫_ℝ
          ≤ |η * ⟪x - y, F x - F y⟫_ℝ| := le_abs_self _
        _ = |η| * |⟪x - y, F x - F y⟫_ℝ| := abs_mul _ _
        _ ≤ η_star * (r * ‖F x - F y‖) := by
            gcongr
            exact abs_real_inner_le_norm _ _
        _ ≤ η_star * (r * (2 * M_F)) := by gcongr
        _ = 2 * η_star * M_F * r := by ring
    have h4F_le : 4 * η_star * M_F * r ≤ m * r ^ 2 := by
      have h4m : 4 * η_star * M_F ≤ m * r :=
        ((div_le_iff₀ hm).mp hcut_le_r).trans_eq (mul_comm r m)
      calc 4 * η_star * M_F * r ≤ (m * r) * r := by gcongr
        _ = m * r ^ 2 := by ring
    let w := (b x - b y) + η • (F x - F y)
    have hsq_step : ‖(x - y) + Δt • w‖ ^ 2 ≤ (1 - Δt * m / 4) ^ 2 * r ^ 2 := by
      have hexp : ‖(x - y) + Δt • w‖ ^ 2 =
          r ^ 2 + 2 * Δt * ⟪x - y, w⟫_ℝ + Δt ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hΔt0, mul_pow]
        ring
      have hinner_w : ⟪x - y, w⟫_ℝ ≤ -m * r ^ 2 + 2 * η_star * M_F * r := by
        dsimp only [w]
        rw [inner_add_right, real_inner_smul_right]
        linarith
      have h2Δw : 2 * Δt * ⟪x - y, w⟫_ℝ ≤ -(Δt * m) * r ^ 2 := by
        have h1 : 2 * Δt * ⟪x - y, w⟫_ℝ ≤
            2 * Δt * (-m * r ^ 2 + 2 * η_star * M_F * r) := by gcongr
        linarith [mul_le_mul_of_nonneg_left h4F_le hΔt0]
      have hw_sq : Δt ^ 2 * ‖w‖ ^ 2 ≤ (Δt * m / 2) * r ^ 2 := by
        have hw_norm : ‖w‖ ^ 2 ≤ (L * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdrift_lip 2
        calc Δt ^ 2 * ‖w‖ ^ 2
            ≤ Δt ^ 2 * (L * r) ^ 2 := by gcongr
          _ = Δt * (Δt * L ^ 2) * r ^ 2 := by ring
          _ ≤ Δt * (m / 2) * r ^ 2 := by gcongr
          _ = (Δt * m / 2) * r ^ 2 := by ring
      have hlin : r ^ 2 - (Δt * m) * r ^ 2 + (Δt * m / 2) * r ^ 2 =
          (1 - Δt * m / 2) * r ^ 2 := by ring
      have hquad : (1 - Δt * m / 2) * r ^ 2 ≤ (1 - Δt * m / 4) ^ 2 * r ^ 2 := by
        have hsq_nonneg : 0 ≤ (Δt * m / 4) ^ 2 := sq_nonneg _
        have hcoef : 1 - Δt * m / 2 ≤ (1 - Δt * m / 4) ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg r)
      linarith
    have hnorm_le : ‖(x - y) + Δt • w‖ ≤ (1 - Δt * m / 4) * r := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (mul_nonneg hc_nn hr_nn), mul_pow]
      exact Real.sqrt_le_sqrt hsq_step
    have hr_env : (1 - Δt * m / 4) * r ≤
        (1 + Δt * L) * R + (1 - Δt * m / 4) * (r - R) := by
      have hcoef_le : 1 - Δt * m / 4 ≤ 1 + Δt * L := by
        linarith [mul_nonneg hΔt0 hm.le, mul_nonneg hΔt0 hL_nn]
      have hR_term : (1 - Δt * m / 4) * R ≤ (1 + Δt * L) * R :=
        mul_le_mul_of_nonneg_right hcoef_le hR_nn
      linarith
    exact (hstep_eq ▸ hnorm_le).trans hr_env

end DiscreteDriftEnvelope

/-! ### 3. Polynomial-Growth Closure and Ornstein–Uhlenbeck Theory -/

section PolyGrowthClosure

variable {d : ℕ}

/-- Closure of `IsPolyGrowthVectorField` under pointwise addition. -/
theorem isPolyGrowthVectorField_add
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsPolyGrowthVectorField v) (hw : IsPolyGrowthVectorField w) :
    IsPolyGrowthVectorField (fun x ↦ v x + w x) := fun i ↦ by
  simpa only [PiLp.add_apply] using (hv i).add (hw i)

/-- Closure of `IsPolyGrowthVectorField` under scalar multiplication. -/
theorem isPolyGrowthVectorField_smul (c : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsPolyGrowthVectorField v) :
    IsPolyGrowthVectorField (fun x ↦ c • v x) := fun i ↦ by
  simpa only [PiLp.smul_apply, smul_eq_mul] using (hv i).const_mul c

/-- Closure of `IsPolyGrowthVectorField` under pointwise subtraction. -/
theorem isPolyGrowthVectorField_sub
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsPolyGrowthVectorField v) (hw : IsPolyGrowthVectorField w) :
    IsPolyGrowthVectorField (fun x ↦ v x - w x) := fun i ↦ by
  simpa only [PiLp.sub_apply] using (hv i).sub (hw i)

/-- Closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ under the directional derivative operator
`directionalDerivOp F`. -/
theorem isPolyGrowthSmooth_directionalDerivOp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsPolyGrowthVectorField F) (hf : IsPolyGrowthSmooth f) :
    IsPolyGrowthSmooth (directionalDerivOp F f) := by
  have heq : directionalDerivOp F f =
      fun x ↦ ∑ i : Fin d, eucPartial i f x * F x i := by
    ext x
    rw [directionalDerivOp_apply, real_inner_comm, inner_eucGrad_eq_sum]
  rw [heq]
  exact IsPolyGrowthSmooth.finsetSum Finset.univ fun i _ ↦ (hf.eucPartial i).mul (hF i)

/-- Closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ under `overdampedGenerator β b`. -/
theorem isPolyGrowthSmooth_overdampedGenerator (β : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : IsPolyGrowthVectorField b) (hf : IsPolyGrowthSmooth f) :
    IsPolyGrowthSmooth (overdampedGenerator β b f) := by
  have heq : overdampedGenerator β b f =
      fun x ↦ directionalDerivOp b f x + β⁻¹ * eucLaplacian f x := by
    ext x
    simp only [overdampedGenerator_apply, directionalDerivOp_apply]
  rw [heq]
  exact (isPolyGrowthSmooth_directionalDerivOp hb hf).add (hf.eucLaplacian.const_mul β⁻¹)

/-- Closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ under
`densityDirectionalAdjointConst logRho F`. -/
theorem isPolyGrowthSmooth_densityDirectionalAdjointConst
    {logRho : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hlog : IsPolyGrowthSmooth logRho) (hF : IsPolyGrowthVectorField F) :
    IsPolyGrowthSmooth (densityDirectionalAdjointConst logRho F) := by
  have heq : densityDirectionalAdjointConst logRho F =
      fun x ↦ -eucDiv F x - directionalDerivOp F logRho x := by
    ext x
    simp only [densityDirectionalAdjointConst_apply, directionalDerivOp_apply]
  rw [heq]
  exact (IsPolyGrowthSmooth.eucDiv hF).neg.sub (isPolyGrowthSmooth_directionalDerivOp hF hlog)

/-- Closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ under
`densityDirectionalAdjoint logRho F`. -/
theorem isPolyGrowthSmooth_densityDirectionalAdjoint
    {logRho : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlog : IsPolyGrowthSmooth logRho) (hF : IsPolyGrowthVectorField F)
    (hg : IsPolyGrowthSmooth g) :
    IsPolyGrowthSmooth (densityDirectionalAdjoint logRho F g) := by
  have heq : densityDirectionalAdjoint logRho F g =
      fun x ↦ -directionalDerivOp F g x + densityDirectionalAdjointConst logRho F x * g x := by
    ext x
    simp only [densityDirectionalAdjoint_apply]
  rw [heq]
  exact (isPolyGrowthSmooth_directionalDerivOp hF hg).neg.add
    ((isPolyGrowthSmooth_densityDirectionalAdjointConst hlog hF).mul hg)

/-- Closure of $C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ under
`overdampedDensityAdjointGenerator β b logRho`. -/
theorem isPolyGrowthSmooth_overdampedDensityAdjointGenerator (β : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {logRho g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : IsPolyGrowthVectorField b) (hlog : IsPolyGrowthSmooth logRho)
    (hg : IsPolyGrowthSmooth g) :
    IsPolyGrowthSmooth (overdampedDensityAdjointGenerator β b logRho g) := by
  have hgrad_vf : IsPolyGrowthVectorField (eucGrad logRho) := fun i ↦ hlog.eucGrad_coord i
  have hdrift_vf : IsPolyGrowthVectorField
      (fun x ↦ -b x + (2 * β⁻¹) • eucGrad logRho x) := by
    have hneg_b : IsPolyGrowthVectorField (fun x ↦ -b x) := by
      simpa only [neg_one_smul] using isPolyGrowthVectorField_smul (-1) hb
    exact isPolyGrowthVectorField_add hneg_b (isPolyGrowthVectorField_smul (2 * β⁻¹) hgrad_vf)
  have hnorm_sq : IsPolyGrowthSmooth (fun x ↦ ‖eucGrad logRho x‖ ^ 2) := by
    simp_rw [norm_sq_eucGrad_eq_sum, sq]
    exact IsPolyGrowthSmooth.finsetSum Finset.univ fun i _ ↦
      (hlog.eucPartial i).mul (hlog.eucPartial i)
  have hmult : IsPolyGrowthSmooth (fun x ↦
      -eucDiv b x - ⟪b x, eucGrad logRho x⟫_ℝ +
        β⁻¹ * (eucLaplacian logRho x + ‖eucGrad logRho x‖ ^ 2)) :=
    ((IsPolyGrowthSmooth.eucDiv hb).neg.sub
      (isPolyGrowthSmooth_directionalDerivOp hb hlog)).add
      ((hlog.eucLaplacian.add hnorm_sq).const_mul β⁻¹)
  have heq : overdampedDensityAdjointGenerator β b logRho g =
      fun x ↦ directionalDerivOp (fun y ↦ -b y + (2 * β⁻¹) • eucGrad logRho y) g x +
        (-eucDiv b x - ⟪b x, eucGrad logRho x⟫_ℝ +
          β⁻¹ * (eucLaplacian logRho x + ‖eucGrad logRho x‖ ^ 2)) * g x +
        β⁻¹ * eucLaplacian g x := by
    ext x
    simp only [overdampedDensityAdjointGenerator_apply, directionalDerivOp_apply]
  rw [heq]
  exact ((isPolyGrowthSmooth_directionalDerivOp hdrift_vf hg).add (hmult.mul hg)).add
    (hg.eucLaplacian.const_mul β⁻¹)

end PolyGrowthClosure

section OrnsteinUhlenbeck

variable {d : ℕ}

/-- Linear Ornstein–Uhlenbeck drift `x ↦ -(γ • x)` is `(γ, 0)`-contractive at infinity whenever
`0 < γ`. -/
theorem isContractiveAtInfDrift_neg_smul_id {γ : ℝ} (hγ : 0 < γ) :
    IsContractiveAtInfDrift (fun x : EuclideanSpace ℝ (Fin d) ↦ -(γ • x)) γ 0 := by
  refine ⟨hγ, le_rfl, fun x y _ ↦ ?_⟩
  have hsub : -(γ • x) - -(γ • y) = -(γ • (x - y)) := by
    rw [neg_sub_neg, smul_sub, neg_sub]
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact le_of_eq (by ring)

/-- Linear Ornstein–Uhlenbeck drift `x ↦ -(γ • x)` is globally `‖γ‖₊`-Lipschitz. -/
theorem lipschitzWith_neg_smul_id (γ : ℝ) :
    LipschitzWith ‖γ‖₊ (fun x : EuclideanSpace ℝ (Fin d) ↦ -(γ • x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, ← smul_sub, norm_smul, norm_sub_rev,
    coe_nnNorm]

/-- Linear Ornstein–Uhlenbeck drift `x ↦ -(γ • x)` belongs to `IsPolyGrowthVectorField`. -/
theorem isPolyGrowthVectorField_neg_smul_id (γ : ℝ) :
    IsPolyGrowthVectorField (fun x : EuclideanSpace ℝ (Fin d) ↦ -(γ • x)) := fun i ↦ by
  have hcoord : (fun x : EuclideanSpace ℝ (Fin d) ↦ (-(γ • x)) i) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (-γ) * x i := by
    ext x
    simp [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcoord]
  exact (isPolyGrowthSmooth_coord i).const_mul (-γ)

/-- Quadratic potential / Gaussian log-density `x ↦ -c * ‖x‖ ^ 2 - a` belongs to
$C^\infty_{\mathrm{poly}}(\mathbb{R}^d)$ (`ProbabilityTheory.IsPolyGrowthSmooth`). -/
theorem isPolyGrowthSmooth_neg_mul_norm_sq_sub (c a : ℝ) :
    IsPolyGrowthSmooth (fun x : EuclideanSpace ℝ (Fin d) ↦ -c * ‖x‖ ^ 2 - a) :=
  ((isPolyGrowthSmooth_norm_sq (d := d)).const_mul (-c)).sub (isPolyGrowthSmooth_const a)

/-- Isotropic Gaussian probability measure
$\rho_c(\mathrm{d}x) = \exp\bigl(-c\|x\|^2 - \frac{d}{2}\log(\pi/c)\bigr)\,\mathrm{d}x$ ($0 < c$)
satisfies `IsSmoothRefDensity` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isSmoothRefDensity_gaussian {c : ℝ} (hc : 0 < c) :
    IsSmoothRefDensity
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        -c * ‖x‖ ^ 2 - ((d : ℝ) / 2) * Real.log (Real.pi / c))
      (volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2 - ((d : ℝ) / 2) * Real.log (Real.pi / c))))) := by
  refine ⟨isPolyGrowthSmooth_neg_mul_norm_sq_sub c (((d : ℝ) / 2) * Real.log (Real.pi / c)),
    ⟨?_⟩, rfl⟩
  let K : ℝ := Real.exp (-((d : ℝ) / 2) * Real.log (Real.pi / c))
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-c * t ^ 2)
  have hsplit (x : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-c * ‖x‖ ^ 2 - ((d : ℝ) / 2) * Real.log (Real.pi / c)) =
        K * Real.exp (-c * ‖x‖ ^ 2) := by
    dsimp only [K]
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod_eq (x : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-c * ‖x‖ ^ 2) =
        ∏ i : Fin d, ψ ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x i) := by
    simp only [ψ, ← Real.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum]
    rfl
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have h1d : Integrable ψ volume := integrable_exp_neg_mul_sq hc
  have hprod_int : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, ψ (y i)) volume :=
    Integrable.fintype_prod fun _ ↦ h1d
  have hbase_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2))
      volume := by
    rw [funext hprod_eq]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := fun y : Fin d → ℝ ↦ ∏ i : Fin d, ψ (y i))).mpr hprod_int
  have hbase_val : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖x‖ ^ 2) =
      Real.sqrt (Real.pi / c) ^ d := by
    rw [funext hprod_eq, hmp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ i : Fin d, ψ (y i)),
      integral_fintype_prod_volume_eq_pow ψ, integral_gaussian c, Fintype.card_fin]
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-c * ‖x‖ ^ 2 - ((d : ℝ) / 2) * Real.log (Real.pi / c))) volume := by
    rw [funext hsplit]
    exact hbase_int.const_mul K
  have hf_val : ∫ x : EuclideanSpace ℝ (Fin d),
      Real.exp (-c * ‖x‖ ^ 2 - ((d : ℝ) / 2) * Real.log (Real.pi / c)) = 1 := by
    rw [funext hsplit, integral_const_mul, hbase_val]
    have hpc : 0 < Real.pi / c := div_pos Real.pi_pos hc
    have hK : K = (Real.sqrt (Real.pi / c) ^ d)⁻¹ := by
      dsimp only [K]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul hpc.le, Real.rpow_def_of_pos hpc]
      congr 1
      ring
    rw [hK, inv_mul_cancel₀ (pow_ne_zero d (Real.sqrt_ne_zero'.mpr hpc))]
  rw [withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
    hf_val, ENNReal.ofReal_one]

private lemma eucGrad_norm_sq (y : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (2 • innerSL ℝ y ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).norm_sq
  ext i
  rw [eucGrad_coord, eucPartial_apply, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, nsmul_eq_mul,
    Nat.cast_ofNat, PiLp.smul_apply, smul_eq_mul]
  change 2 * (1 * y.ofLp i) = 2 * y.ofLp i
  ring

/-- **Ornstein–Uhlenbeck reversibility**: for `β ≠ 0`, linear drift $b(x) = -\gamma x$, and
Gaussian log-density $\ell(x) = -\frac{\beta \gamma}{2}\|x\|^2 - a$, the formal
$L^2(\rho_0)$-adjoint coincides pointwise with `overdampedGenerator`. -/
theorem overdampedDensityAdjointGenerator_ornsteinUhlenbeck {β : ℝ} (hβ : β ≠ 0) (γ a : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedDensityAdjointGenerator β (fun y ↦ -(γ • y))
      (fun y ↦ -(β * γ / 2) * ‖y‖ ^ 2 - a) g x =
      overdampedGenerator β (fun y ↦ -(γ • y)) g x := by
  have hrev : (fun y : EuclideanSpace ℝ (Fin d) ↦ -(γ • y)) =
      fun y ↦ β⁻¹ • eucGrad (fun z ↦ -(β * γ / 2) * ‖z‖ ^ 2 - a) y := funext fun y ↦ by
    rw [eucGrad_sub_const, eucGrad_const_mul, eucGrad_norm_sq, smul_smul, smul_smul]
    have hcoef : β⁻¹ * -(β * γ / 2) * 2 = -γ := by
      field_simp [hβ]
    rw [hcoef, neg_smul]
  exact overdampedDensityAdjointGenerator_eq_self_of_reversible β _ g hrev x

/-- **Global strong well-posedness for the linear Ornstein–Uhlenbeck SDE**: for `0 < β` and
`γ : ℝ`, the SDE $dX_t = -\gamma X_t\,dt + \sqrt{2/\beta}\,dW_t$ admits a unique strong $L^2$
solution up to indistinguishability. -/
theorem exists_isOverdampedSDE_ornsteinUhlenbeck {Ω : Type*} [mΩ : MeasurableSpace Ω] {β : ℝ}
    (hβ : 0 < β) (γ : ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin d, TauCeti.Probability.IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsOverdampedSDE β (fun x ↦ -(γ • x)) ℱ W P hW X X₀ ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ (Fin d)) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          X₀' =ᵐ[P] X₀ →
            IsOverdampedSDE β (fun x ↦ -(γ • x)) ℱ W P hW X' X₀' → X' ≡ᵐ[P] X :=
  exists_isOverdampedSDE hβ (lipschitzWith_neg_smul_id γ) hW_cont hX₀_meas hX₀_lp

end OrnsteinUhlenbeck

example :
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -((1 : ℝ) • x)
    let logRho : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ -((1 : ℝ) * 1 / 2) * ‖x‖ ^ 2 -
        ((1 : ℕ) / 2 : ℝ) * Real.log (Real.pi / ((1 : ℝ) * 1 / 2))
    let ρ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logRho x)))
    let ℱ := multiWienerFiltration (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let hW := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
    IsContractiveAtInfDrift b 1 0 ∧
      LipschitzWith ‖(1 : ℝ)‖₊ b ∧
      IsPolyGrowthVectorField b ∧
      IsSmoothRefDensity logRho ρ ∧
      (∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        overdampedDensityAdjointGenerator (1 : ℝ) b logRho g x =
          overdampedGenerator (1 : ℝ) b g x) ∧
      ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1),
        IsOverdampedSDE (1 : ℝ) b ℱ W P hW X (fun _ ↦ 0) := by
  intro b logRho ρ ℱ W P hW
  have hcont : IsContractiveAtInfDrift b 1 0 :=
    isContractiveAtInfDrift_neg_smul_id (d := 1) zero_lt_one
  have hlip : LipschitzWith ‖(1 : ℝ)‖₊ b := lipschitzWith_neg_smul_id (d := 1) 1
  have hpoly : IsPolyGrowthVectorField b := isPolyGrowthVectorField_neg_smul_id (d := 1) 1
  have hρ : IsSmoothRefDensity logRho ρ :=
    isSmoothRefDensity_gaussian (d := 1) (by norm_num : (0 : ℝ) < (1 : ℝ) * 1 / 2)
  have hadj : ∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      overdampedDensityAdjointGenerator (1 : ℝ) b logRho g x =
        overdampedGenerator (1 : ℝ) b g x := fun g x ↦
    overdampedDensityAdjointGenerator_ornsteinUhlenbeck (d := 1) one_ne_zero 1
      (((1 : ℕ) / 2 : ℝ) * Real.log (Real.pi / ((1 : ℝ) * 1 / 2))) g x
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  obtain ⟨X, hX, _⟩ := exists_isOverdampedSDE_ornsteinUhlenbeck (d := 1) zero_lt_one 1 hW_cont
    (X₀ := fun _ ↦ 0) stronglyMeasurable_const (memLp_const 0)
  exact ⟨hcont, hlip, hpoly, hρ, hadj, X, hX⟩

end PaperLib.ProbabilityTheory

end
end
