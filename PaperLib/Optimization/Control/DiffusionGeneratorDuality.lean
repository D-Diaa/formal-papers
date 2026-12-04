/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Geometry.Euclidean.SignedDistance.Differential
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Euclidean Diffusion Generator Duality and Score-Drift Reversibility

Under standard Lean axioms, this module develops foundational operators and $L^2(\mathbb{R}^d)$
duality identities for second-order elliptic diffusion generators with spatially constant covariance
$\Sigma \in \mathbb{R}^{d \times d}$ on `EuclideanSpace ℝ (Fin d)`:

1. **Second-order diffusion generator, formal adjoint, and score drift**:
   `PaperLib.EuclideanGeometry.diffusionGenerator`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint`, and
   `PaperLib.EuclideanGeometry.scoreDrift`, together with specialization and linearity API
   (`PaperLib.EuclideanGeometry.diffusionGenerator_const`,
   `PaperLib.EuclideanGeometry.diffusionGenerator_zero_drift`,
   `PaperLib.EuclideanGeometry.diffusionGenerator_zero_matrix`,
   `PaperLib.EuclideanGeometry.diffusionGenerator_add`,
   `PaperLib.EuclideanGeometry.diffusionGenerator_const_mul`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_density`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_drift`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_matrix`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_add_density`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_const_mul_density`,
   `PaperLib.EuclideanGeometry.scoreDrift_const`,
   `PaperLib.EuclideanGeometry.scoreDrift_zero_matrix`, and
   `PaperLib.EuclideanGeometry.scoreDrift_const_mul`).
2. **Divergence linearity and divergence-Hessian trace identity**:
   `PaperLib.EuclideanGeometry.euclideanDiv_add`,
   `PaperLib.EuclideanGeometry.euclideanDiv_const_smul`,
   `PaperLib.EuclideanGeometry.euclideanDiv_matVecMul_gradient`, and
   `PaperLib.EuclideanGeometry.euclideanDiv_matVecMul_gradient_of_isSymm` (alongside
   `EuclideanGeometry.euclideanDiv_smul` from
   `PaperLib.Geometry.Euclidean.SignedDistance.Differential`).
3. **Compactly supported integration by parts, $L^2$ adjoint duality, score stationarity, and
   Dirichlet-form reversibility**:
   `PaperLib.EuclideanGeometry.integral_inner_gradient_eq_neg_integral_euclideanDiv`,
   `PaperLib.EuclideanGeometry.integral_mul_diffusionGenerator_eq_integral_mul_fokkerPlanckAdjoint`,
   `PaperLib.EuclideanGeometry.smul_scoreDrift_eq`,
   `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_scoreDrift_eq_zero`,
   `PaperLib.EuclideanGeometry.integral_mul_diffusionGenerator_scoreDrift_eq_zero`,
   `PaperLib.EuclideanGeometry.integral_mul_mul_diffusionGenerator_scoreDrift_eq`, and
   `PaperLib.EuclideanGeometry.integral_mul_mul_diffusionGenerator_scoreDrift_symm`.
4. **Multivariate Gaussian stationarity and sign-reversal sharpness**:
   `PaperLib.EuclideanGeometry.scoreDrift_multivariateGaussianPDFReal` and
   `PaperLib.EuclideanGeometry.gaussian_scoreDrift_stationary_and_sign_sharpness` on
   `TauCeti.Probability.multivariateGaussianPDFReal`.

## Main definitions

- `PaperLib.EuclideanGeometry.diffusionGenerator`: second-order constant-covariance diffusion
  generator $(\mathcal{L}_\beta g)(x) = \langle \beta(x), \nabla g(x) \rangle +
  \frac{1}{2}\mathrm{tr}(\Sigma^\top D^2 g(x))$.
- `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint`: formal $L^2(\mathbb{R}^d)$ adjoint
  $(\mathcal{L}_\beta^\dagger \rho)(x) = -\mathrm{div}(\rho \beta)(x) +
  \frac{1}{2}\mathrm{div}(\Sigma \nabla \rho)(x)$.
- `PaperLib.EuclideanGeometry.scoreDrift`: logarithmic-gradient score drift
  $\beta_{\mathrm{score}}(x) = \frac{1}{2}\Sigma \nabla (\log \circ \rho)(x)$.

## Main results

- `PaperLib.EuclideanGeometry.diffusionGenerator_const`,
  `PaperLib.EuclideanGeometry.diffusionGenerator_zero_drift`,
  `PaperLib.EuclideanGeometry.diffusionGenerator_zero_matrix`,
  `PaperLib.EuclideanGeometry.diffusionGenerator_add`,
  `PaperLib.EuclideanGeometry.diffusionGenerator_const_mul`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_density`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_drift`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_zero_matrix`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_add_density`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_const_mul_density`,
  `PaperLib.EuclideanGeometry.scoreDrift_const`,
  `PaperLib.EuclideanGeometry.scoreDrift_zero_matrix`,
  `PaperLib.EuclideanGeometry.scoreDrift_const_mul`: specialization, linearity, and scaling API
  for the diffusion generator, Fokker-Planck adjoint, and score drift.
- `PaperLib.EuclideanGeometry.euclideanDiv_add`,
  `PaperLib.EuclideanGeometry.euclideanDiv_const_smul`,
  `PaperLib.EuclideanGeometry.euclideanDiv_matVecMul_gradient`,
  `PaperLib.EuclideanGeometry.euclideanDiv_matVecMul_gradient_of_isSymm`: linearity and Hessian
  trace identities for `EuclideanGeometry.euclideanDiv`.
- `PaperLib.EuclideanGeometry.integral_inner_gradient_eq_neg_integral_euclideanDiv`,
  `PaperLib.EuclideanGeometry.integral_mul_diffusionGenerator_eq_integral_mul_fokkerPlanckAdjoint`,
  `PaperLib.EuclideanGeometry.smul_scoreDrift_eq`,
  `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint_scoreDrift_eq_zero`,
  `PaperLib.EuclideanGeometry.integral_mul_diffusionGenerator_scoreDrift_eq_zero`,
  `PaperLib.EuclideanGeometry.integral_mul_mul_diffusionGenerator_scoreDrift_eq`,
  `PaperLib.EuclideanGeometry.integral_mul_mul_diffusionGenerator_scoreDrift_symm`: integration by
  parts, $L^2$ formal adjoint duality, score-drift stationarity, and symmetric Dirichlet form.
- `PaperLib.EuclideanGeometry.scoreDrift_multivariateGaussianPDFReal`,
  `PaperLib.EuclideanGeometry.gaussian_scoreDrift_stationary_and_sign_sharpness`: explicit
  $d$-dimensional Gaussian score-drift formula, stationarity, and sign-reversal sharpness.

## References

- B. D. O. Anderson, *Reverse-time diffusion equation models*, Stochastic Processes and their
  Applications **12** (1982), no. 3, 313–326, `doi:10.1016/0304-4149(82)90051-5`.
- W. H. Fleming and H. M. Soner, *Controlled Markov Processes and Viscosity Solutions*, 2nd ed.,
  Stochastic Modelling and Applied Probability **25**, Springer, 2006,
  `doi:10.1007/0-387-31071-1`.
- G. A. Pavliotis, *Stochastic Processes and Applications*, Texts in Applied Mathematics **60**,
  Springer, 2014, `doi:10.1007/978-1-4939-1323-7`.

## Tags

diffusion generator, Fokker-Planck adjoint, score drift, integration by parts, Dirichlet form
-/

public section

open Filter MeasureTheory Set
open EuclideanGeometry
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace PaperLib.EuclideanGeometry

/-! ### Diffusion generator, formal Fokker-Planck adjoint, and score drift -/

section Operators

variable {d : ℕ}

private lemma contDiffAt_gradient_two {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x (hφ.fderiv_right (m := 1) (by norm_num))

private lemma differentiableAt_gradient_two {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient_two hφ).differentiableAt one_ne_zero

private lemma contDiff_gradient_one {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (gradient φ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_gradient_two hφ.contDiffAt

private lemma gradient_add_at {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  have h1 : HasGradientAt (fun y ↦ f y + g y) (gradient f x + gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf.hasFDerivAt.add hg.hasFDerivAt using 1
    ext v
    simp [toDual_gradient]
  exact h1.gradient

private lemma gradient_const_mul_at (a : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ a * g y) x = a • gradient g x := by
  have h1 : HasGradientAt (fun y ↦ a * g y) (a • gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hg.hasFDerivAt.const_mul a using 1
    ext v
    simp [toDual_gradient]
  exact h1.gradient

private lemma gradient_log_at {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hφ_ne : φ x ≠ 0) :
    gradient (fun y ↦ Real.log (φ y)) x = (φ x)⁻¹ • gradient φ x := by
  have hlog : HasGradientAt (fun y ↦ Real.log (φ y)) ((φ x)⁻¹ • gradient φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y ↦ Real.log (φ y)) ((φ x)⁻¹ • fderiv ℝ φ x) x :=
      (Real.hasDerivAt_log hφ_ne).comp_hasFDerivAt x hφ.hasFDerivAt
    convert h1 using 1
    ext v
    simp [toDual_gradient]
  exact hlog.gradient

private lemma gradient_add_nhds {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    gradient (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ gradient f y + gradient g y := by
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((hf.of_le one_le_two).eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    ((hg.of_le one_le_two).eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  filter_upwards [hf_ev, hg_ev] with y hyf hyg
  exact gradient_add_at hyf hyg

private lemma gradient_const_mul_nhds (a : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    gradient (fun y ↦ a * g y) =ᶠ[𝓝 x] fun y ↦ a • gradient g y := by
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    ((hg.of_le one_le_two).eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  filter_upwards [hg_ev] with y hy
  exact gradient_const_mul_at a hy

/-- Constant-covariance second-order Euclidean diffusion generator
$(\mathcal{L}_\beta g)(x) = \langle \beta(x), \nabla g(x) \rangle +
\frac{1}{2}\mathrm{tr}(\Sigma^\top D^2 g(x))$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def diffusionGenerator (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪β x, gradient g x⟫ + (1 / 2 : ℝ) * (Sᵀ * euclideanHessian g x).trace

/-- Evaluation formula for `PaperLib.EuclideanGeometry.diffusionGenerator`. -/
lemma diffusionGenerator_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenerator S β g x =
      ⟪β x, gradient g x⟫ + (1 / 2 : ℝ) * (Sᵀ * euclideanHessian g x).trace := rfl

/-- Vanishing of `diffusionGenerator` on constant test functions. -/
@[simp]
theorem diffusionGenerator_const (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenerator S β (fun _ ↦ c) x = 0 := by
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
    ext y i
    simp [gradient, fderiv_const_apply]
  have hhess : euclideanHessian (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
    ext i j
    simp [euclideanHessian_apply, hgrad]
  simp [diffusionGenerator, hgrad, hhess]

/-- Specialization of `diffusionGenerator` at zero drift. -/
@[simp]
theorem diffusionGenerator_zero_drift (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenerator S 0 g x = (1 / 2 : ℝ) * (Sᵀ * euclideanHessian g x).trace := by
  simp [diffusionGenerator]

/-- Specialization of `diffusionGenerator` at zero diffusion matrix. -/
@[simp]
theorem diffusionGenerator_zero_matrix
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenerator (0 : Matrix (Fin d) (Fin d) ℝ) β g x = ⟪β x, gradient g x⟫ := by
  simp [diffusionGenerator]

/-- Additivity of `diffusionGenerator` on functions that are $C^2$ at `x`. -/
theorem diffusionGenerator_add (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    diffusionGenerator S β (fun y ↦ g y + h y) x =
      diffusionGenerator S β g x + diffusionGenerator S β h x := by
  have hgrad_ev := gradient_add_nhds hg hh
  have hgrad_x := hgrad_ev.eq_of_nhds
  have hhess : euclideanHessian (fun y ↦ g y + h y) x =
      euclideanHessian g x + euclideanHessian h x := by
    ext i j
    rw [euclideanHessian_apply, Matrix.add_apply, euclideanHessian_apply, euclideanHessian_apply]
    have hi : (fun y ↦ gradient (fun z ↦ g z + h z) y i) =ᶠ[𝓝 x]
        fun y ↦ gradient g y i + gradient h y i :=
      hgrad_ev.mono fun y hy ↦ by simp [hy]
    rw [hi.fderiv_eq]
    have hgi : DifferentiableAt ℝ (fun y ↦ gradient g y i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x
        (differentiableAt_gradient_two hg)
    have hhi : DifferentiableAt ℝ (fun y ↦ gradient h y i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x
        (differentiableAt_gradient_two hh)
    rw [fderiv_fun_add hgi hhi, add_apply]
  rw [diffusionGenerator, diffusionGenerator, diffusionGenerator, hgrad_x, hhess,
    inner_add_right, Matrix.mul_add, Matrix.trace_add]
  ring

/-- Scalar homogeneity of `diffusionGenerator` on functions that are $C^2$ at `x`. -/
theorem diffusionGenerator_const_mul (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ 2 g x) :
    diffusionGenerator S β (fun y ↦ a * g y) x = a * diffusionGenerator S β g x := by
  have hgrad_ev := gradient_const_mul_nhds a hg
  have hgrad_x := hgrad_ev.eq_of_nhds
  have hhess : euclideanHessian (fun y ↦ a * g y) x = a • euclideanHessian g x := by
    ext i j
    rw [euclideanHessian_apply, Matrix.smul_apply, smul_eq_mul, euclideanHessian_apply]
    have hi : (fun y ↦ gradient (fun z ↦ a * g z) y i) =ᶠ[𝓝 x] fun y ↦ a * gradient g y i :=
      hgrad_ev.mono fun y hy ↦ by simp [hy]
    rw [hi.fderiv_eq]
    have hgi : DifferentiableAt ℝ (fun y ↦ gradient g y i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x
        (differentiableAt_gradient_two hg)
    rw [fderiv_const_mul hgi, smul_apply, smul_eq_mul]
  rw [diffusionGenerator, diffusionGenerator, hgrad_x, hhess, real_inner_smul_right,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Formal $L^2(\mathbb{R}^d)$ Fokker-Planck adjoint
$(\mathcal{L}_\beta^\dagger \rho)(x) = -\mathrm{div}(\rho \beta)(x) +
\frac{1}{2}\mathrm{div}(\Sigma \nabla \rho)(x)$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def fokkerPlanckAdjoint (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -euclideanDiv (fun y ↦ ρ y • β y) x +
    (1 / 2 : ℝ) * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x

/-- Evaluation formula for `PaperLib.EuclideanGeometry.fokkerPlanckAdjoint`. -/
lemma fokkerPlanckAdjoint_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint S β ρ x =
      -euclideanDiv (fun y ↦ ρ y • β y) x +
        (1 / 2 : ℝ) * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x := rfl

/-- Vanishing of `fokkerPlanckAdjoint` on the zero density. -/
@[simp]
theorem fokkerPlanckAdjoint_zero_density (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint S β (fun _ ↦ 0) x = 0 := by
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 := by
    ext y i
    simp [gradient, fderiv_const_apply]
  simp [fokkerPlanckAdjoint, hgrad, matVecMul_zero]

/-- Specialization of `fokkerPlanckAdjoint` at zero drift. -/
@[simp]
theorem fokkerPlanckAdjoint_zero_drift (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint S 0 ρ x =
      (1 / 2 : ℝ) * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x := by
  simp [fokkerPlanckAdjoint]

/-- Specialization of `fokkerPlanckAdjoint` at zero diffusion matrix. -/
@[simp]
theorem fokkerPlanckAdjoint_zero_matrix
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint (0 : Matrix (Fin d) (Fin d) ℝ) β ρ x =
      -euclideanDiv (fun y ↦ ρ y • β y) x := by
  simp [fokkerPlanckAdjoint, matVecMul_zero_matrix]

/-- Additivity of `fokkerPlanckAdjoint` in $C^2$ densities for a drift differentiable at `x`. -/
theorem fokkerPlanckAdjoint_add_density (S : Matrix (Fin d) (Fin d) ℝ)
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hβ : DifferentiableAt ℝ β x) (hρ₁ : ContDiffAt ℝ 2 ρ₁ x) (hρ₂ : ContDiffAt ℝ 2 ρ₂ x) :
    fokkerPlanckAdjoint S β (fun y ↦ ρ₁ y + ρ₂ y) x =
      fokkerPlanckAdjoint S β ρ₁ x + fokkerPlanckAdjoint S β ρ₂ x := by
  have hgrad_ev := gradient_add_nhds hρ₁ hρ₂
  have hSgrad_ev : (fun y ↦ matVecMul S (gradient (fun z ↦ ρ₁ z + ρ₂ z) y)) =ᶠ[𝓝 x]
      fun y ↦ matVecMul S (gradient ρ₁ y) + matVecMul S (gradient ρ₂ y) :=
    hgrad_ev.mono fun y hy ↦ by simp [hy, matVecMul_add]
  have hdiv_S : euclideanDiv (fun y ↦ matVecMul S (gradient (fun z ↦ ρ₁ z + ρ₂ z) y)) x =
      euclideanDiv (fun y ↦ matVecMul S (gradient ρ₁ y)) x +
        euclideanDiv (fun y ↦ matVecMul S (gradient ρ₂ y)) x := by
    have hcongr : euclideanDiv (fun y ↦ matVecMul S (gradient (fun z ↦ ρ₁ z + ρ₂ z) y)) x =
        euclideanDiv (fun y ↦ matVecMul S (gradient ρ₁ y) + matVecMul S (gradient ρ₂ y)) x := by
      rw [euclideanDiv_def, euclideanDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (fun y ↦ matVecMul S (gradient (fun z ↦ ρ₁ z + ρ₂ z) y) i) =ᶠ[𝓝 x]
          fun y ↦ (matVecMul S (gradient ρ₁ y) + matVecMul S (gradient ρ₂ y)) i :=
        hSgrad_ev.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
      rw [hi.fderiv_eq]
    have h1 : DifferentiableAt ℝ (fun y ↦ matVecMul S (gradient ρ₁ y)) x :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).differentiableAt.comp x (differentiableAt_gradient_two hρ₁)
    have h2 : DifferentiableAt ℝ (fun y ↦ matVecMul S (gradient ρ₂ y)) x :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).differentiableAt.comp x (differentiableAt_gradient_two hρ₂)
    rw [hcongr, euclideanDiv_eq_sum_inner (h1.fun_add h2), euclideanDiv_eq_sum_inner h1,
      euclideanDiv_eq_sum_inner h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_fun_add h1 h2, add_apply, inner_add_right]
  have hdiv_drift : euclideanDiv (fun y ↦ (ρ₁ y + ρ₂ y) • β y) x =
      euclideanDiv (fun y ↦ ρ₁ y • β y) x + euclideanDiv (fun y ↦ ρ₂ y • β y) x := by
    have hrew : (fun y ↦ (ρ₁ y + ρ₂ y) • β y) = fun y ↦ ρ₁ y • β y + ρ₂ y • β y := by
      ext y; simp [add_smul]
    have h1 : DifferentiableAt ℝ (fun y ↦ ρ₁ y • β y) x :=
      ((hρ₁.of_le one_le_two).differentiableAt one_ne_zero).smul hβ
    have h2 : DifferentiableAt ℝ (fun y ↦ ρ₂ y • β y) x :=
      ((hρ₂.of_le one_le_two).differentiableAt one_ne_zero).smul hβ
    rw [hrew, euclideanDiv_eq_sum_inner (h1.fun_add h2), euclideanDiv_eq_sum_inner h1,
      euclideanDiv_eq_sum_inner h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_fun_add h1 h2, add_apply, inner_add_right]
  rw [fokkerPlanckAdjoint, fokkerPlanckAdjoint, fokkerPlanckAdjoint, hdiv_drift, hdiv_S]
  ring

/-- Scalar homogeneity of `fokkerPlanckAdjoint` in a $C^2$ density for a drift differentiable at
`x`. -/
theorem fokkerPlanckAdjoint_const_mul_density (S : Matrix (Fin d) (Fin d) ℝ) (a : ℝ)
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hβ : DifferentiableAt ℝ β x) (hρ : ContDiffAt ℝ 2 ρ x) :
    fokkerPlanckAdjoint S β (fun y ↦ a * ρ y) x = a * fokkerPlanckAdjoint S β ρ x := by
  have hgrad_ev := gradient_const_mul_nhds a hρ
  have hSgrad_ev : (fun y ↦ matVecMul S (gradient (fun z ↦ a * ρ z) y)) =ᶠ[𝓝 x]
      fun y ↦ a • matVecMul S (gradient ρ y) :=
    hgrad_ev.mono fun y hy ↦ by simp [hy, matVecMul_smul]
  have hdiv_S : euclideanDiv (fun y ↦ matVecMul S (gradient (fun z ↦ a * ρ z) y)) x =
      a * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x := by
    have hcongr : euclideanDiv (fun y ↦ matVecMul S (gradient (fun z ↦ a * ρ z) y)) x =
        euclideanDiv (fun y ↦ a • matVecMul S (gradient ρ y)) x := by
      rw [euclideanDiv_def, euclideanDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (fun y ↦ matVecMul S (gradient (fun z ↦ a * ρ z) y) i) =ᶠ[𝓝 x]
          fun y ↦ (a • matVecMul S (gradient ρ y)) i :=
        hSgrad_ev.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
      rw [hi.fderiv_eq]
    have hSρ : DifferentiableAt ℝ (fun y ↦ matVecMul S (gradient ρ y)) x :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).differentiableAt.comp x (differentiableAt_gradient_two hρ)
    simpa [hcongr] using euclideanDiv_smul (differentiableAt_const a) hSρ
  have hdiv_drift : euclideanDiv (fun y ↦ (a * ρ y) • β y) x =
      a * euclideanDiv (fun y ↦ ρ y • β y) x := by
    have hrew : (fun y ↦ (a * ρ y) • β y) = fun y ↦ a • (ρ y • β y) := by
      ext y; rw [mul_smul]
    have hρβ : DifferentiableAt ℝ (fun y ↦ ρ y • β y) x :=
      ((hρ.of_le one_le_two).differentiableAt one_ne_zero).smul hβ
    simpa [hrew] using euclideanDiv_smul (differentiableAt_const a) hρβ
  rw [fokkerPlanckAdjoint, fokkerPlanckAdjoint, hdiv_drift, hdiv_S]
  ring

/-- Logarithmic-gradient score drift
$\beta_{\mathrm{score}}(x) = \frac{1}{2}\Sigma \nabla (\log \circ \rho)(x)$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def scoreDrift (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • matVecMul S (gradient (fun y ↦ Real.log (ρ y)) x)

/-- Evaluation formula for `PaperLib.EuclideanGeometry.scoreDrift`. -/
lemma scoreDrift_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift S ρ x =
      (1 / 2 : ℝ) • matVecMul S (gradient (fun y ↦ Real.log (ρ y)) x) := rfl

/-- Vanishing of `scoreDrift` on constant scalar fields. -/
@[simp]
theorem scoreDrift_const (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift S (fun _ ↦ c) x = 0 := by
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.log c) x = 0 := by
    ext i
    simp [gradient, fderiv_const_apply]
  simp [scoreDrift, hgrad, matVecMul_zero]

/-- Vanishing of `scoreDrift` at zero diffusion matrix. -/
@[simp]
theorem scoreDrift_zero_matrix (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift (0 : Matrix (Fin d) (Fin d) ℝ) ρ x = 0 := by
  simp [scoreDrift, matVecMul_zero_matrix]

/-- Scale invariance of `scoreDrift` under multiplication of the density by a nonzero constant. -/
theorem scoreDrift_const_mul (S : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : c ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hρ_ne : ρ x ≠ 0) :
    scoreDrift S (fun y ↦ c * ρ y) x = scoreDrift S ρ x := by
  have h1 := gradient_log_at (hρ.const_mul c) (mul_ne_zero hc hρ_ne)
  have h2 := gradient_log_at hρ hρ_ne
  have h3 := gradient_const_mul_at c hρ
  rw [scoreDrift, scoreDrift, h1, h2, h3, smul_smul]
  congr 2
  rw [show (c * ρ x)⁻¹ * c = (ρ x)⁻¹ by field_simp [hc, hρ_ne]]

end Operators

/-! ### Divergence linearity and divergence-Hessian trace identity -/

section DivergenceIdentities

variable {d : ℕ}

private lemma differentiableAt_matVecMul_gradient (S : Matrix (Fin d) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fun y ↦ matVecMul S (gradient φ y)) x :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) S).differentiableAt.comp x
    (differentiableAt_gradient_two hφ)

/-- Additivity of the Euclidean divergence at a joint differentiability point. -/
theorem euclideanDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y + G y) x = euclideanDiv F x + euclideanDiv G x := by
  rw [euclideanDiv_eq_sum_inner (hF.fun_add hG), euclideanDiv_eq_sum_inner hF,
    euclideanDiv_eq_sum_inner hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_fun_add hF hG, add_apply, inner_add_right]

/-- Constant scalar homogeneity of the Euclidean divergence at a differentiability point. -/
theorem euclideanDiv_const_smul (a : ℝ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun y ↦ a • F y) x = a * euclideanDiv F x := by
  simpa using euclideanDiv_smul (differentiableAt_const a) hF

/-- Divergence-Hessian trace identity: for a $C^2$ scalar field $\varphi$ at $x$ and a constant
matrix $\Sigma$, $\mathrm{div}(\Sigma\nabla\varphi)(x) = \mathrm{tr}(\Sigma^\top D^2\varphi(x))$. -/
theorem euclideanDiv_matVecMul_gradient (S : Matrix (Fin d) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    euclideanDiv (fun y ↦ matVecMul S (gradient φ y)) x = (Sᵀ * euclideanHessian φ x).trace := by
  have hg := differentiableAt_gradient_two hφ
  have hclm : (fun y ↦ matVecMul S (gradient φ y)) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S) ∘ gradient φ :=
    funext fun y ↦ matVecMul_def S (gradient φ y)
  have hfd : fderiv ℝ (fun y ↦ matVecMul S (gradient φ y)) x =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).comp (fderiv ℝ (gradient φ) x) := by
    rw [hclm]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [euclideanDiv_eq_sum_inner (differentiableAt_matVecMul_gradient S hφ), hfd]
  have htr : (Sᵀ * euclideanHessian φ x).trace = (S * euclideanHessian φ x).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      (euclideanHessian_isSymm hφ).eq, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Matrix.diag_apply]
  rw [← matVecMul_def, fderiv_gradient_eq_matVecMul_euclideanHessian hg, ← matVecMul_mul,
    inner_stdBasisVec_matVecMul_stdBasisVec]

/-- Symmetric divergence-Hessian trace identity: when $\Sigma^\top = \Sigma$ and $\varphi$ is
$C^2$ at $x$, $\mathrm{div}(\Sigma\nabla\varphi)(x) = \mathrm{tr}(\Sigma D^2\varphi(x))$. -/
theorem euclideanDiv_matVecMul_gradient_of_isSymm {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    euclideanDiv (fun y ↦ matVecMul S (gradient φ y)) x = (S * euclideanHessian φ x).trace := by
  rw [euclideanDiv_matVecMul_gradient S hφ, hS.eq]

end DivergenceIdentities

/-! ### Compactly supported integration by parts, $L^2$ duality, and score reversibility -/

section DualityAndReversibility

variable {d : ℕ}

private lemma fderiv_eq_zero_of_notMem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma tsupport_gradient_subset (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (gradient g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
  by_contra hnx
  have hfd : fderiv ℝ g x = 0 := fderiv_eq_zero_of_notMem_tsupport hnx
  have hg0 : gradient g x = 0 := by simp [gradient, hfd]
  exact hx hg0

private lemma tsupport_matVecMul_gradient_subset (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (fun x ↦ matVecMul S (gradient g x)) ⊆ tsupport g := by
  refine (closure_minimal (fun x hx ↦ subset_tsupport (gradient g) ?_)
    (isClosed_tsupport (gradient g))).trans (tsupport_gradient_subset g)
  intro h0
  exact hx (by simp [h0])

private lemma tsupport_smul_subset_inter {X M : Type*} [TopologicalSpace X] [Zero M]
    [SMulWithZero ℝ M] (η : X → ℝ) (F : X → M) :
    tsupport (fun x ↦ η x • F x) ⊆ tsupport η ∩ tsupport F := by
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport η ?_, subset_tsupport F ?_⟩)
    ((isClosed_tsupport η).inter (isClosed_tsupport F))
  · intro h0
    exact hx (by simp [h0])
  · intro h0
    exact hx (by simp [h0])

private lemma hasCompactSupport_of_tsupport_subset_compact {X Y : Type*} [TopologicalSpace X]
    [Zero Y] {f : X → Y} {K : Set X} (hK : IsCompact K) (hsub : tsupport f ⊆ K) :
    HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport f) hsub

private lemma continuous_euclideanDiv {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) : Continuous (euclideanDiv F) := by
  rw [show euclideanDiv F = fun x ↦
      ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) from
    funext fun x ↦ euclideanDiv_def F x]
  have hsum : ∀ s : Finset (Fin d),
      Continuous fun x ↦ ∑ i ∈ s, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hFi : ContDiff ℝ 1 (fun y ↦ F y a) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) a).contDiff.comp hF
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).continuous.comp
        (hFi.continuous_fderiv one_ne_zero)).add ih
  exact hsum Finset.univ

private lemma integral_fderiv_stdBasisVec_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (i : Fin d) :
    ∫ x, fderiv ℝ h x (stdBasisVec i) = 0 := by
  -- Step 1: Establish continuity, compact support, integrability, and a bounding radius `L`.
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ h x (stdBasisVec i)
  have hφ_cont : Continuous φ :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i)).continuous.comp
      (hh.continuous_fderiv one_ne_zero)
  have hφ_supp : HasCompactSupport φ := by
    refine hasCompactSupport_of_tsupport_subset_compact hsupp ?_
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport h)
    by_contra hnx
    exact hx (by simp [φ, fderiv_eq_zero_of_notMem_tsupport hnx])
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let L : ℝ := max R 0 + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_right R 0]
  have hRL : R < L := by dsimp [L]; linarith [le_max_left R 0]
  have hvanish : ∀ x : EuclideanSpace ℝ (Fin d), L ≤ ‖x‖ → h x = 0 ∧ φ x = 0 := by
    intro x hx
    have hnx : x ∉ tsupport h := fun hmem ↦ by
      have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hnx,
      by simp [φ, fderiv_eq_zero_of_notMem_tsupport hnx]⟩
  -- Step 2: Transfer to `Fin d → ℝ` and split coordinate `i` via `Equiv.piSplitAt` + Fubini.
  let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let splitEquiv := Equiv.piSplitAt i (fun _ : Fin d ↦ ℝ)
  let splitMeas := (Homeomorph.piSplitAt (fun _ : Fin d ↦ ℝ) (i := i)).toMeasurableEquiv
  have hmp_lp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hmp_split : MeasurePreserving splitMeas (volume : Measure (Fin d → ℝ))
      ((volume : Measure ℝ).prod
        (Measure.pi fun _ : {j : Fin d // j ≠ i} ↦ (volume : Measure ℝ))) := by
    rw [MeasureTheory.volume_pi]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : Fin d ↦ (volume : Measure ℝ)) i
  have hint_pi : Integrable (fun w : Fin d → ℝ ↦ φ (eLp w)) volume :=
    (hmp_lp.integrable_comp_emb eLp.measurableEmbedding).mpr hφ_int
  have hint_prod : Integrable (fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) ↦
      φ (eLp (splitEquiv.symm p)))
      ((volume : Measure ℝ).prod
        (Measure.pi fun _ : {j : Fin d // j ≠ i} ↦ (volume : Measure ℝ))) := by
    have hcomp : ((fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) ↦ φ (eLp (splitEquiv.symm p))) ∘
        splitMeas) = fun w : Fin d → ℝ ↦ φ (eLp w) := by
      ext w
      change φ (eLp (splitEquiv.symm (splitEquiv w))) = φ (eLp w)
      rw [Equiv.symm_apply_apply]
    refine (hmp_split.integrable_comp_emb splitMeas.measurableEmbedding).mp ?_
    rwa [hcomp]
  rw [← hmp_lp.integral_comp' φ]
  have hsplit_eq : (∫ w : Fin d → ℝ, φ (eLp w)) =
      ∫ p : ℝ × ({j : Fin d // j ≠ i} → ℝ), φ (eLp (splitEquiv.symm p))
        ∂((volume : Measure ℝ).prod
          (Measure.pi fun _ : {j : Fin d // j ≠ i} ↦ (volume : Measure ℝ))) := by
    rw [← hmp_split.integral_comp' (fun p ↦ φ (eLp (splitEquiv.symm p)))]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    change φ (eLp w) = φ (eLp (splitEquiv.symm (splitEquiv w)))
    rw [Equiv.symm_apply_apply]
  rw [hsplit_eq, MeasureTheory.integral_prod_symm _ hint_prod]
  -- Step 3: Show each 1D slice integral vanishes by FTC on `[-L, L]`.
  have hinner_zero : ∀ y : {j : Fin d // j ≠ i} → ℝ,
      ∫ t : ℝ, φ (eLp (splitEquiv.symm (t, y))) = 0 := by
    intro y
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ eLp (splitEquiv.symm (t, y))
    have hγ_affine : ∀ t : ℝ, γ t = γ 0 + t • stdBasisVec i := by
      intro t
      ext k
      change splitEquiv.symm (t, y) k =
        splitEquiv.symm (0, y) k + (t • stdBasisVec i) k
      by_cases hk : k = i
      · subst hk
        simp [splitEquiv, Equiv.piSplitAt_symm_apply, stdBasisVec_apply]
      · simp [splitEquiv, Equiv.piSplitAt_symm_apply, stdBasisVec_apply, hk]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (stdBasisVec i) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ γ 0 + s • stdBasisVec i) ((1 : ℝ) • stdBasisVec i) t :=
        ((hasDerivAt_id' t).smul_const (stdBasisVec i)).const_add (γ 0)
      rw [one_smul] at h1
      simpa only [← funext hγ_affine] using h1
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ h (γ s)) (φ (γ t)) t := fun t ↦
      (hh.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hvanish_t : ∀ t : ℝ, L ≤ |t| → h (γ t) = 0 ∧ φ (γ t) = 0 := by
      intro t ht
      refine hvanish (γ t) (ht.trans ?_)
      have hcoord : γ t i = t := by
        change splitEquiv.symm (t, y) i = t
        simp [splitEquiv, Equiv.piSplitAt_symm_apply]
      calc |t| = ‖γ t i‖ := by rw [hcoord, Real.norm_eq_abs]
        _ ≤ ‖γ t‖ := PiLp.norm_apply_le (γ t) i
    have hcont_φγ : Continuous (fun t ↦ φ (γ t)) :=
      hφ_cont.comp (continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt)
    calc ∫ t : ℝ, φ (γ t)
        = ∫ t in Ioc (-L) L, φ (γ t) := by
          refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
          intro t ht
          have hge : L ≤ |t| := by
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with hle | hgt
            · exact le_trans (by linarith) (neg_le_abs t)
            · exact le_trans hgt.le (le_abs_self t)
          exact (hvanish_t t hge).2
      _ = ∫ t in (-L)..L, φ (γ t) :=
          (intervalIntegral.integral_of_le (by linarith)).symm
      _ = ∫ t in (-L)..L, deriv (fun s ↦ h (γ s)) t :=
          intervalIntegral.integral_congr fun t _ ↦ (hcomp_deriv t).deriv.symm
      _ = h (γ L) - h (γ (-L)) :=
          intervalIntegral.integral_deriv_eq_sub
            (fun t _ ↦ (hcomp_deriv t).differentiableAt)
            ((hcont_φγ.congr fun t ↦ (hcomp_deriv t).deriv.symm).intervalIntegrable (-L) L)
      _ = 0 := by
          rw [(hvanish_t L (by rw [abs_of_pos hL_pos])).1,
            (hvanish_t (-L) (by rw [abs_neg, abs_of_pos hL_pos])).1, sub_self]
  simp [hinner_zero]

/-- Compactly supported divergence integration by parts on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} \langle \nabla\eta(x), F(x) \rangle\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \eta(x)\,\mathrm{div}\,F(x)\,\mathrm{d}x$. -/
theorem integral_inner_gradient_eq_neg_integral_euclideanDiv
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hη : ContDiff ℝ 1 η) (hF : ContDiff ℝ 1 F)
    (hsupp : IsCompact (tsupport η ∩ tsupport F)) :
    ∫ x, ⟪gradient η x, F x⟫ = -∫ x, η x * euclideanDiv F x := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ η x • F x
  have hH_c1 : ContDiff ℝ 1 H := hη.smul hF
  have hH_supp : HasCompactSupport H :=
    hasCompactSupport_of_tsupport_subset_compact hsupp (tsupport_smul_subset_inter η F)
  have hη_grad_c0 : Continuous (gradient η) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
      |>.toContinuousLinearMap).continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hint1 : Integrable (fun x ↦ ⟪gradient η x, F x⟫) volume := by
    refine (hη_grad_c0.inner hF.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_tsupport_subset_compact hsupp ?_)
    refine closure_minimal (fun x hx ↦ ⟨tsupport_gradient_subset η (subset_tsupport _ ?_),
      subset_tsupport F ?_⟩) ((isClosed_tsupport η).inter (isClosed_tsupport F))
    · intro hg0; exact hx (by simp [hg0])
    · intro hF0; exact hx (by simp [hF0])
  have hint2 : Integrable (fun x ↦ η x * euclideanDiv F x) volume := by
    refine (hη.continuous.mul (continuous_euclideanDiv hF)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_tsupport_subset_compact hsupp ?_)
    refine closure_minimal (fun x hx ↦ ⟨subset_tsupport η ?_, ?_⟩)
      ((isClosed_tsupport η).inter (isClosed_tsupport F))
    · intro hη0; exact hx (by simp [hη0])
    · by_contra hmem
      have hzero : euclideanDiv F x = 0 := by
        have hfd : fderiv ℝ F x = 0 := fderiv_eq_zero_of_notMem_tsupport hmem
        simp [euclideanDiv_eq_sum_inner (hF.differentiable one_ne_zero x), hfd]
      exact hx (by simp [hzero])
  have hsum_zero : ∫ x, euclideanDiv H x = 0 := by
    rw [show (fun x ↦ euclideanDiv H x) = fun x ↦
        ∑ i : Fin d, fderiv ℝ (fun y ↦ H y i) x (stdBasisVec i) from
      funext fun x ↦ by simp [euclideanDiv_def, stdBasisVec_def]]
    rw [MeasureTheory.integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ ↦ integral_fderiv_stdBasisVec_eq_zero
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp hH_c1)
        (hasCompactSupport_of_tsupport_subset_compact hH_supp (by
          refine closure_minimal (fun x hx ↦ subset_tsupport H ?_) (isClosed_tsupport H)
          intro hH0; exact hx (by simp [hH0]))) i
    · intro i _
      have hHi : ContDiff ℝ 1 (fun y ↦ H y i) :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp hH_c1
      exact ((ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i)).continuous.comp
        (hHi.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_tsupport_subset_compact hH_supp (by
          refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport H)
          by_contra hnx
          have hnx' : x ∉ tsupport (fun y ↦ H y i) := fun hm ↦ hnx (by
            refine closure_minimal (fun z hz ↦ subset_tsupport H ?_) (isClosed_tsupport H) hm
            intro hH0; exact hz (by simp [hH0]))
          exact hx (by simp [fderiv_eq_zero_of_notMem_tsupport hnx'])))
  have hprod : ∫ x, euclideanDiv H x =
      (∫ x, ⟪gradient η x, F x⟫) + ∫ x, η x * euclideanDiv F x := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (.of_forall fun x ↦
      euclideanDiv_smul (hη.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x))
  linarith

private lemma integrable_mul_inner_c0 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hU : Continuous U) (hV : Continuous V)
    (hsupp : IsCompact (tsupport f ∩ tsupport V)) :
    Integrable (fun x ↦ f x * ⟪U x, V x⟫) volume := by
  refine (hf.mul (hU.inner hV)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_tsupport_subset_compact hsupp ?_)
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport f ?_, subset_tsupport V ?_⟩)
    ((isClosed_tsupport f).inter (isClosed_tsupport V))
  · intro h0; exact hx (by simp [h0])
  · intro h0; exact hx (by simp [h0])

private lemma integrable_mul_euclideanDiv_c1 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hF : ContDiff ℝ 1 F)
    (hsupp : IsCompact (tsupport f ∩ tsupport F)) :
    Integrable (fun x ↦ f x * euclideanDiv F x) volume := by
  refine (hf.mul (continuous_euclideanDiv hF)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_tsupport_subset_compact hsupp ?_)
  refine closure_minimal (fun x hx ↦ ⟨subset_tsupport f ?_, ?_⟩)
    ((isClosed_tsupport f).inter (isClosed_tsupport F))
  · intro h0; exact hx (by simp [h0])
  · by_contra hnx
    have hfd : fderiv ℝ F x = 0 := fderiv_eq_zero_of_notMem_tsupport hnx
    have h0 : euclideanDiv F x = 0 := by
      simp [euclideanDiv_eq_sum_inner (hF.differentiable one_ne_zero x), hfd]
    exact hx (by simp [h0])

/-- $L^2(\mathbb{R}^d)$ formal adjoint duality between `diffusionGenerator` and
`fokkerPlanckAdjoint` for a constant symmetric covariance $\Sigma$ and $C^2$ scalar fields with
compactly supported overlap. -/
theorem integral_mul_diffusionGenerator_eq_integral_mul_fokkerPlanckAdjoint
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hβ : ContDiff ℝ 1 β)
    {ρ g : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hg : ContDiff ℝ 2 g)
    (hsupp : IsCompact (tsupport ρ ∩ tsupport g)) :
    ∫ x, ρ x * diffusionGenerator S β g x = ∫ x, g x * fokkerPlanckAdjoint S β ρ x := by
  -- Step 1: Establish C^1 regularity and compact overlap supports for each integrand term.
  have hsupp_gr : IsCompact (tsupport g ∩ tsupport ρ) := by rwa [Set.inter_comm]
  have hgrad_ρ_c1 : ContDiff ℝ 1 (gradient ρ) := contDiff_gradient_one hρ
  have hgrad_g_c1 : ContDiff ℝ 1 (gradient g) := contDiff_gradient_one hg
  have hSgrad_ρ_c1 : ContDiff ℝ 1 (fun x ↦ matVecMul S (gradient ρ x)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff.comp hgrad_ρ_c1
  have hSgrad_g_c1 : ContDiff ℝ 1 (fun x ↦ matVecMul S (gradient g x)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff.comp hgrad_g_c1
  have hρβ_c1 : ContDiff ℝ 1 (fun x ↦ ρ x • β x) := (hρ.of_le one_le_two).smul hβ
  have hsupp_ρ_gradg : IsCompact (tsupport ρ ∩ tsupport (gradient g)) :=
    hsupp.of_isClosed_subset
      ((isClosed_tsupport ρ).inter (isClosed_tsupport (gradient g)))
      (Set.inter_subset_inter_right _ (tsupport_gradient_subset g))
  have hsupp_g_ρβ : IsCompact (tsupport g ∩ tsupport (fun x ↦ ρ x • β x)) :=
    hsupp_gr.of_isClosed_subset
      ((isClosed_tsupport g).inter (isClosed_tsupport (fun x ↦ ρ x • β x)))
      (Set.inter_subset_inter_right _ ((tsupport_smul_subset_inter ρ β).trans
        Set.inter_subset_left))
  have hsupp_ρ_Sg : IsCompact (tsupport ρ ∩ tsupport (fun x ↦ matVecMul S (gradient g x))) :=
    hsupp.of_isClosed_subset
      ((isClosed_tsupport ρ).inter (isClosed_tsupport (fun x ↦ matVecMul S (gradient g x))))
      (Set.inter_subset_inter_right _ (tsupport_matVecMul_gradient_subset S g))
  have hsupp_g_Sρ : IsCompact (tsupport g ∩ tsupport (fun x ↦ matVecMul S (gradient ρ x))) :=
    hsupp_gr.of_isClosed_subset
      ((isClosed_tsupport g).inter (isClosed_tsupport (fun x ↦ matVecMul S (gradient ρ x))))
      (Set.inter_subset_inter_right _ (tsupport_matVecMul_gradient_subset S ρ))
  -- Step 2: Apply divergence integration by parts to the drift and both diffusion pieces.
  have hibp1 : ∫ x, ⟪gradient g x, ρ x • β x⟫ =
      -∫ x, g x * euclideanDiv (fun y ↦ ρ y • β y) x :=
    integral_inner_gradient_eq_neg_integral_euclideanDiv (hg.of_le one_le_two) hρβ_c1 hsupp_g_ρβ
  have hibp2 : ∫ x, ⟪gradient ρ x, matVecMul S (gradient g x)⟫ =
      -∫ x, ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x :=
    integral_inner_gradient_eq_neg_integral_euclideanDiv
      (hρ.of_le one_le_two) hSgrad_g_c1 hsupp_ρ_Sg
  have hibp3 : ∫ x, ⟪gradient g x, matVecMul S (gradient ρ x)⟫ =
      -∫ x, g x * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x :=
    integral_inner_gradient_eq_neg_integral_euclideanDiv
      (hg.of_le one_le_two) hSgrad_ρ_c1 hsupp_g_Sρ
  have hsymm_inner : (∫ x, ⟪gradient ρ x, matVecMul S (gradient g x)⟫) =
      ∫ x, ⟪gradient g x, matVecMul S (gradient ρ x)⟫ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← real_inner_comm (gradient ρ x) (matVecMul S (gradient g x)),
      inner_matVecMul_of_isSymm hS (gradient g x) (gradient ρ x)]
  -- Step 3: Split both sides by linearity of integration and combine via the IBP identities.
  have hint_lhs1 : Integrable (fun x ↦ ρ x * ⟪β x, gradient g x⟫) volume :=
    integrable_mul_inner_c0 hρ.continuous hβ.continuous hgrad_g_c1.continuous hsupp_ρ_gradg
  have hint_lhs2 : Integrable (fun x ↦
      (1 / 2 : ℝ) * (ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x)) volume :=
    (integrable_mul_euclideanDiv_c1 hρ.continuous hSgrad_g_c1 hsupp_ρ_Sg).const_mul (1 / 2 : ℝ)
  have hint_rhs1 : Integrable (fun x ↦ -(g x * euclideanDiv (fun y ↦ ρ y • β y) x)) volume :=
    (integrable_mul_euclideanDiv_c1 hg.continuous hρβ_c1 hsupp_g_ρβ).neg
  have hint_rhs2 : Integrable (fun x ↦
      (1 / 2 : ℝ) * (g x * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x)) volume :=
    (integrable_mul_euclideanDiv_c1 hg.continuous hSgrad_ρ_c1 hsupp_g_Sρ).const_mul (1 / 2 : ℝ)
  have hlhs_rw : (∫ x, ρ x * diffusionGenerator S β g x) =
      (∫ x, ρ x * ⟪β x, gradient g x⟫) +
        (1 / 2 : ℝ) * ∫ x, ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x := by
    rw [← integral_const_mul, ← integral_add hint_lhs1 hint_lhs2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [diffusionGenerator_apply S β g x, mul_add, euclideanDiv_matVecMul_gradient S hg.contDiffAt]
    ring
  have hrhs_rw : (∫ x, g x * fokkerPlanckAdjoint S β ρ x) =
      -(∫ x, g x * euclideanDiv (fun y ↦ ρ y • β y) x) +
        (1 / 2 : ℝ) * ∫ x, g x * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add hint_rhs1 hint_rhs2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [fokkerPlanckAdjoint_apply S β ρ x]
    ring
  have hdrift_eq : (∫ x, ρ x * ⟪β x, gradient g x⟫) = ∫ x, ⟪gradient g x, ρ x • β x⟫ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_right (gradient g x) (β x) (ρ x), real_inner_comm (gradient g x)]
  rw [hlhs_rw, hrhs_rw, hdrift_eq, hibp1]
  linarith

/-- Flux identity for the score drift: wherever $\rho$ is differentiable and nonzero,
$\rho(x)\beta_{\mathrm{score}}(x) = \frac{1}{2}\Sigma\nabla\rho(x)$. -/
theorem smul_scoreDrift_eq (S : Matrix (Fin d) (Fin d) ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hρ_ne : ρ x ≠ 0) :
    ρ x • scoreDrift S ρ x = (1 / 2 : ℝ) • matVecMul S (gradient ρ x) := by
  have hlog : HasGradientAt (fun y ↦ Real.log (ρ y)) ((ρ x)⁻¹ • gradient ρ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y ↦ Real.log (ρ y)) ((ρ x)⁻¹ • fderiv ℝ ρ x) x :=
      (Real.hasDerivAt_log hρ_ne).comp_hasFDerivAt x hρ.hasFDerivAt
    convert h1 using 1
    ext v
    simp [toDual_gradient]
  rw [scoreDrift_apply, hlog.gradient, matVecMul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hρ_ne]

/-- Pointwise stationarity of the score drift under the formal Fokker-Planck adjoint: for any
$\rho$ that is $C^2$ at $x$ with $\rho(x) > 0$,
$(\mathcal{L}_{\beta_{\mathrm{score}}}^\dagger \rho)(x) = 0$. -/
theorem fokkerPlanckAdjoint_scoreDrift_eq_zero (S : Matrix (Fin d) (Fin d) ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 2 ρ x) (hρ_pos : 0 < ρ x) :
    fokkerPlanckAdjoint S (scoreDrift S ρ) ρ x = 0 := by
  have hρ_c1 : ContDiffAt ℝ 1 ρ x := hρ.of_le one_le_two
  have hev_pos : ∀ᶠ y in 𝓝 x, 0 < ρ y :=
    hρ_c1.continuousAt.eventually (Ioi_mem_nhds hρ_pos)
  have hev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ρ y :=
    (hρ_c1.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hev_flux : (fun y ↦ ρ y • scoreDrift S ρ y) =ᶠ[𝓝 x]
      fun y ↦ (1 / 2 : ℝ) • matVecMul S (gradient ρ y) := by
    filter_upwards [hev_pos, hev_diff] with y hy_pos hy_diff
    exact smul_scoreDrift_eq S hy_diff hy_pos.ne'
  have hdiv_eq : euclideanDiv (fun y ↦ ρ y • scoreDrift S ρ y) x =
      (1 / 2 : ℝ) * euclideanDiv (fun y ↦ matVecMul S (gradient ρ y)) x := by
    have hcongr : euclideanDiv (fun y ↦ ρ y • scoreDrift S ρ y) x =
        euclideanDiv (fun y ↦ (1 / 2 : ℝ) • matVecMul S (gradient ρ y)) x := by
      rw [euclideanDiv_def, euclideanDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (fun y ↦ (ρ y • scoreDrift S ρ y) i) =ᶠ[𝓝 x]
          fun y ↦ ((1 / 2 : ℝ) • matVecMul S (gradient ρ y)) i :=
        hev_flux.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
      rw [hi.fderiv_eq]
    rw [hcongr, euclideanDiv_const_smul (1 / 2 : ℝ) (differentiableAt_matVecMul_gradient S hρ)]
  rw [fokkerPlanckAdjoint_apply, hdiv_eq]
  ring

/-- Integrated stationarity of a positive $C^2$ density $\rho$ under `diffusionGenerator` with
`scoreDrift` against compactly supported $C^2$ test functions when $\Sigma^\top = \Sigma$. -/
theorem integral_mul_diffusionGenerator_scoreDrift_eq_zero
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ g : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hg : ContDiff ℝ 2 g) (hsupp : IsCompact (tsupport ρ ∩ tsupport g)) :
    ∫ x, ρ x * diffusionGenerator S (scoreDrift S ρ) g x = 0 := by
  have hβ : ContDiff ℝ 1 (scoreDrift S ρ) := by
    have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (ρ y)) :=
      contDiff_iff_contDiffAt.mpr fun x ↦
        (Real.contDiffAt_log.mpr (hρ_pos x).ne').comp x hρ.contDiffAt
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff.comp (contDiff_gradient_one hlog)).const_smul
      (1 / 2 : ℝ)
  rw [integral_mul_diffusionGenerator_eq_integral_mul_fokkerPlanckAdjoint hS hβ hρ hg hsupp]
  refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.zero_apply, fokkerPlanckAdjoint_scoreDrift_eq_zero S hρ.contDiffAt (hρ_pos x), mul_zero]

/-- Symmetric Dirichlet-form identity for the score-drift diffusion generator:
$\int_{\mathbb{R}^d} \rho(x) f(x)\,(\mathcal{L}_{\beta_{\mathrm{score}}} g)(x)\,\mathrm{d}x =
-\frac{1}{2}\int_{\mathbb{R}^d}
\rho(x)\,\langle \nabla f(x), \Sigma \nabla g(x) \rangle\,\mathrm{d}x$. -/
theorem integral_mul_mul_diffusionGenerator_scoreDrift_eq
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ f g : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsupp : IsCompact (tsupport f ∩ tsupport g)) :
    ∫ x, ρ x * f x * diffusionGenerator S (scoreDrift S ρ) g x =
      -(1 / 2 : ℝ) * ∫ x, ρ x * ⟪gradient f x, matVecMul S (gradient g x)⟫ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (1 / 2 : ℝ) • (ρ y • matVecMul S (gradient g y))
  have hgrad_g_c1 : ContDiff ℝ 1 (gradient g) := contDiff_gradient_one hg
  have hSgrad_g_c1 : ContDiff ℝ 1 (fun y ↦ matVecMul S (gradient g y)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff.comp hgrad_g_c1
  have hF_c1 : ContDiff ℝ 1 F := ((hρ.of_le one_le_two).smul hSgrad_g_c1).const_smul (1 / 2 : ℝ)
  have hsupp_fF : IsCompact (tsupport f ∩ tsupport F) :=
    hsupp.of_isClosed_subset
      ((isClosed_tsupport f).inter (isClosed_tsupport F))
      (Set.inter_subset_inter_right _ ((tsupport_smul_subset_inter _ _).trans
        (Set.inter_subset_right.trans ((tsupport_smul_subset_inter _ _).trans
          (Set.inter_subset_right.trans (tsupport_matVecMul_gradient_subset S g))))))
  -- Step 1: Express `ρ * f * L_score g` pointwise as `f * div F` via the score flux identity.
  have hpt : ∀ x, ρ x * f x * diffusionGenerator S (scoreDrift S ρ) g x =
      f x * euclideanDiv F x := by
    intro x
    have hρ_diff : DifferentiableAt ℝ ρ x := (hρ.of_le one_le_two).differentiable one_ne_zero x
    have hSg_diff : DifferentiableAt ℝ (fun y ↦ matVecMul S (gradient g y)) x :=
      differentiableAt_matVecMul_gradient S hg.contDiffAt
    have hdivF : euclideanDiv F x =
        (1 / 2 : ℝ) * (⟪gradient ρ x, matVecMul S (gradient g x)⟫ +
          ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x) := by
      have h1 : euclideanDiv F x =
          (1 / 2 : ℝ) * euclideanDiv (fun y ↦ ρ y • matVecMul S (gradient g y)) x :=
        euclideanDiv_const_smul (1 / 2 : ℝ) (hρ_diff.smul hSg_diff)
      rw [h1, euclideanDiv_smul hρ_diff hSg_diff]
    calc ρ x * f x * diffusionGenerator S (scoreDrift S ρ) g x
        = f x * (⟪ρ x • scoreDrift S ρ x, gradient g x⟫ +
            (1 / 2 : ℝ) * (ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x)) := by
          rw [diffusionGenerator_apply, real_inner_smul_left,
            euclideanDiv_matVecMul_gradient S hg.contDiffAt]
          ring
      _ = f x * (⟪(1 / 2 : ℝ) • matVecMul S (gradient ρ x), gradient g x⟫ +
            (1 / 2 : ℝ) * (ρ x * euclideanDiv (fun y ↦ matVecMul S (gradient g y)) x)) := by
          rw [smul_scoreDrift_eq S hρ_diff (hρ_pos x).ne']
      _ = f x * euclideanDiv F x := by
          rw [hdivF, real_inner_smul_left, inner_matVecMul_of_isSymm hS]
          ring
  -- Step 2: Integrate by parts against `f` to obtain the Dirichlet energy form.
  have hibp := integral_inner_gradient_eq_neg_integral_euclideanDiv
    (hf.of_le one_le_two) hF_c1 hsupp_fF
  have hrhs : (∫ x, ⟪gradient f x, F x⟫) =
      (1 / 2 : ℝ) * ∫ x, ρ x * ⟪gradient f x, matVecMul S (gradient g x)⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp [F]
    rw [real_inner_smul_right, real_inner_smul_right]
  calc ∫ x, ρ x * f x * diffusionGenerator S (scoreDrift S ρ) g x
      = ∫ x, f x * euclideanDiv F x := integral_congr_ae (.of_forall hpt)
    _ = -∫ x, ⟪gradient f x, F x⟫ := by linarith
    _ = -(1 / 2 : ℝ) * ∫ x, ρ x * ⟪gradient f x, matVecMul S (gradient g x)⟫ := by
      rw [hrhs]
      ring

/-- Symmetry of the score-drift diffusion generator in $L^2(\rho\,\mathrm{d}x)$:
$\int_{\mathbb{R}^d} \rho(x) f(x)\,(\mathcal{L}_{\beta_{\mathrm{score}}} g)(x)\,\mathrm{d}x =
\int_{\mathbb{R}^d} \rho(x) g(x)\,(\mathcal{L}_{\beta_{\mathrm{score}}} f)(x)\,\mathrm{d}x$. -/
theorem integral_mul_mul_diffusionGenerator_scoreDrift_symm
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {ρ f g : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsupp : IsCompact (tsupport f ∩ tsupport g)) :
    ∫ x, ρ x * f x * diffusionGenerator S (scoreDrift S ρ) g x =
      ∫ x, ρ x * g x * diffusionGenerator S (scoreDrift S ρ) f x := by
  have hsupp_gf : IsCompact (tsupport g ∩ tsupport f) := by rwa [Set.inter_comm]
  rw [integral_mul_mul_diffusionGenerator_scoreDrift_eq hS hρ hρ_pos hf hg hsupp,
    integral_mul_mul_diffusionGenerator_scoreDrift_eq hS hρ hρ_pos hg hf hsupp_gf]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← real_inner_comm (gradient f x) (matVecMul S (gradient g x)),
    inner_matVecMul_of_isSymm hS (gradient g x) (gradient f x)]

end DualityAndReversibility

/-! ### Explicit $d$-dimensional Gaussian witness and sign-reversal sharpness -/

section GaussianWitness

private lemma isSymm_inv_of_posDef {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) :
    C⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC.isHermitian.isSymm.eq]

private lemma hasGradientAt_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal m C)
      (-(TauCeti.Probability.multivariateGaussianPDFReal m C x) • matVecMul C⁻¹ (x - m)) x := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹
  have hinv_symm : C⁻¹.IsSymm := isSymm_inv_of_posDef hC
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const m
  have hT : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ T (y - m))
      (T.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    T.hasFDerivAt.comp x hsub
  have hquad_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y - m, T (y - m)⟫)
      (2 • innerSL ℝ (T (x - m))) x := by
    convert hsub.inner ℝ hT using 1
    ext w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, T, ← matVecMul_def]
    change 2 * ⟪matVecMul C⁻¹ (x - m), w⟫ =
      ⟪x - m, matVecMul C⁻¹ w⟫ + ⟪w, matVecMul C⁻¹ (x - m)⟫
    rw [← inner_matVecMul_of_isSymm hinv_symm (x - m) w, real_inner_comm w]
    ring
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hlin_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -⟪y - m, T (y - m)⟫ / 2)
      ((-(1 / 2 : ℝ)) • (2 • innerSL ℝ (T (x - m)))) x := by
    have h1 := hquad_fd.const_mul (-(1 / 2 : ℝ))
    convert h1 using 1
    ext w
    simp only [one_div]
    ring
  have hexp_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪y - m, T (y - m)⟫ / 2))
      (Real.exp (-⟪x - m, T (x - m)⟫ / 2) •
        ((-(1 / 2 : ℝ)) • (2 • innerSL ℝ (T (x - m))))) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x hlin_fd
  have hfull_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      c * Real.exp (-⟪y - m, T (y - m)⟫ / 2))
      (c • (Real.exp (-⟪x - m, T (x - m)⟫ / 2) •
        ((-(1 / 2 : ℝ)) • (2 • innerSL ℝ (T (x - m)))))) x :=
    hexp_fd.const_mul c
  have hpdf_eq : TauCeti.Probability.multivariateGaussianPDFReal m C =
      fun y ↦ c * Real.exp (-⟪y - m, T (y - m)⟫ / 2) := by
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp [c, T, Matrix.toEuclideanCLM_apply]
  rw [hpdf_eq, hasGradientAt_iff_hasFDerivAt]
  convert hfull_fd using 1
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, T, ← matVecMul_def]
  dsimp [c]
  ring

private lemma contDiff_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (C : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (TauCeti.Probability.multivariateGaussianPDFReal m C) := by
  have hquad : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦
      ⟪y - m, (Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹) (y - m)⟫) :=
    (contDiff_id.sub contDiff_const).inner ℝ
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹).contDiff.comp (contDiff_id.sub contDiff_const))
  have hfun : TauCeti.Probability.multivariateGaussianPDFReal m C = fun y ↦
      ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-⟪y - m, (Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹) (y - m)⟫ / 2) := by
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  exact contDiff_const.mul ((hquad.neg.div_const 2).exp)

/-- Exact score drift of the nondegenerate multivariate Gaussian density $\rho_{m, C}$ with
covariance $\Sigma = C$: $\beta_{\mathrm{score}}(x) = -\frac{1}{2}(x - m)$. -/
theorem scoreDrift_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift C (TauCeti.Probability.multivariateGaussianPDFReal m C) x =
      -(1 / 2 : ℝ) • (x - m) := by
  let ρ := TauCeti.Probability.multivariateGaussianPDFReal m C
  have hρ_pos : 0 < ρ x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hC.det_pos m x
  have hgrad := hasGradientAt_multivariateGaussianPDFReal m hC x
  have hflux := smul_scoreDrift_eq C hgrad.differentiableAt hρ_pos.ne'
  rw [hgrad.gradient,
    show matVecMul C (-ρ x • matVecMul C⁻¹ (x - m)) =
        -(ρ x • matVecMul C (matVecMul C⁻¹ (x - m))) by
      rw [← neg_smul, matVecMul_smul, neg_smul],
    matVecMul_mul_inv (isUnit_iff_ne_zero.mpr hC.det_pos.ne')] at hflux
  have hcancel : ρ x • scoreDrift C ρ x = ρ x • (-(1 / 2 : ℝ) • (x - m)) := by
    rw [hflux, smul_neg, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hρ_pos.ne' hcancel

/-- Explicit $d$-dimensional Gaussian witness for score-drift stationarity and sign-reversal
sharpness: for $d \ge 1$, $m \in \mathbb{R}^d$, and positive definite
$C \in \mathbb{R}^{d \times d}$, the Gaussian density $\rho = \rho_{m, C}$ satisfies
$\mathcal{L}_{\beta_{\mathrm{score}}}^\dagger \rho = 0$ everywhere with
$\beta_{\mathrm{score}}(x) = -\frac{1}{2}(x - m)$, whereas reversing the drift sign to
$-\beta_{\mathrm{score}}$ yields
$(\mathcal{L}_{-\beta_{\mathrm{score}}}^\dagger \rho)(m) = -d\,\rho(m) < 0$. -/
theorem gaussian_scoreDrift_stationary_and_sign_sharpness {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) :
    let ρ := TauCeti.Probability.multivariateGaussianPDFReal m C
    (∀ x, scoreDrift C ρ x = -(1 / 2 : ℝ) • (x - m)) ∧
      (∀ x, fokkerPlanckAdjoint C (scoreDrift C ρ) ρ x = 0) ∧
      fokkerPlanckAdjoint C (fun x ↦ -scoreDrift C ρ x) ρ m = -(d : ℝ) * ρ m ∧
      fokkerPlanckAdjoint C (fun x ↦ -scoreDrift C ρ x) ρ m < 0 := by
  intro ρ
  have hρ_c2 : ContDiff ℝ 2 ρ := (contDiff_multivariateGaussianPDFReal m C).of_le le_top
  have hρ_pos : ∀ x, 0 < ρ x :=
    fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hC.det_pos m x
  have hscore : ∀ x, scoreDrift C ρ x = -(1 / 2 : ℝ) • (x - m) :=
    scoreDrift_multivariateGaussianPDFReal m hC
  have hstat : ∀ x, fokkerPlanckAdjoint C (scoreDrift C ρ) ρ x = 0 :=
    fun x ↦ fokkerPlanckAdjoint_scoreDrift_eq_zero C hρ_c2.contDiffAt (hρ_pos x)
  have hstat_m : euclideanDiv (fun y ↦ ρ y • scoreDrift C ρ y) m =
      (1 / 2 : ℝ) * euclideanDiv (fun y ↦ matVecMul C (gradient ρ y)) m := by
    have h0 := hstat m
    rw [fokkerPlanckAdjoint_apply] at h0
    linarith
  have hneg_div : euclideanDiv (fun y ↦ ρ y • (-scoreDrift C ρ y)) m =
      -euclideanDiv (fun y ↦ ρ y • scoreDrift C ρ y) m := by
    have hρ_diff : DifferentiableAt ℝ ρ m := (hρ_c2.of_le one_le_two).differentiable one_ne_zero m
    have hscore_diff : DifferentiableAt ℝ (scoreDrift C ρ) m := by
      rw [show scoreDrift C ρ = fun y ↦ -(1 / 2 : ℝ) • (y - m) from funext hscore]
      exact ((differentiableAt_id.sub (differentiableAt_const m)).const_smul (-(1 / 2 : ℝ)))
    have hrew : (fun y ↦ ρ y • (-scoreDrift C ρ y)) =
        fun y ↦ (-1 : ℝ) • (ρ y • scoreDrift C ρ y) := by
      ext y
      simp
    have hsmul := euclideanDiv_const_smul (-1 : ℝ) (hρ_diff.smul hscore_diff)
    change euclideanDiv (fun y ↦ (-1 : ℝ) • (ρ y • scoreDrift C ρ y)) m =
      (-1 : ℝ) * euclideanDiv (fun y ↦ ρ y • scoreDrift C ρ y) m at hsmul
    rw [hrew, hsmul]
    ring
  have hlin_div : euclideanDiv (fun y ↦ -(1 / 2 : ℝ) • (y - m)) m = -(1 / 2 : ℝ) * (d : ℝ) := by
    have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m) m :=
      differentiableAt_id.sub (differentiableAt_const m)
    have hsub_div : euclideanDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m) m = (d : ℝ) := by
      rw [euclideanDiv_def]
      have hfd : ∀ i : Fin d, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - m) i) m =
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) m := fun i ↦ by
        have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - m) i) =
            fun y ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) y - m i := rfl
        rw [hconst, fderiv_sub_const]
        rfl
      simp_rw [hfd]
      exact euclideanDiv_id m
    rw [euclideanDiv_const_smul (-(1 / 2 : ℝ)) hsub_diff, hsub_div]
  have hρ_diff : DifferentiableAt ℝ ρ m := (hρ_c2.of_le one_le_two).differentiable one_ne_zero m
  have hlin_diff :
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ -(1 / 2 : ℝ) • (y - m)) m :=
    (differentiableAt_id.sub (differentiableAt_const m)).const_smul (-(1 / 2 : ℝ))
  have hflux_m : euclideanDiv (fun y ↦ ρ y • scoreDrift C ρ y) m =
      ρ m * (-(1 / 2 : ℝ) * (d : ℝ)) := by
    rw [show (fun y ↦ ρ y • scoreDrift C ρ y) =
        fun y ↦ ρ y • (-(1 / 2 : ℝ) • (y - m)) from funext fun y ↦ by rw [hscore y],
      euclideanDiv_smul hρ_diff hlin_diff, hlin_div]
    simp
  have hadj_neg : fokkerPlanckAdjoint C (fun x ↦ -scoreDrift C ρ x) ρ m = -(d : ℝ) * ρ m := by
    rw [fokkerPlanckAdjoint_apply, hneg_div, ← hstat_m, hflux_m]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hscore, hstat, hadj_neg, ?_⟩
  rw [hadj_neg]
  nlinarith [hρ_pos m]

end GaussianWitness

end PaperLib.EuclideanGeometry
