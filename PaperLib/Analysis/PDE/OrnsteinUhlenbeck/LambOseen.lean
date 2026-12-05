/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import PaperLib.Analysis.PDE.PlanarVorticity.PoissonBracket
public import PaperLib.Analysis.PDE.PlanarVorticity.StreamTransport
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Complementary
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Two-Dimensional Lamb–Oseen Vortex, Gaussian-Weighted Spaces, and Linearized Operators

This module formalizes the self-similar two-dimensional Lamb–Oseen vortex profile, the
inverse-Gaussian weighted Hilbert space $\mathcal{Y}$, the smooth polynomial-growth and
rapid-Gaussian-decay spaces $\mathcal{S}_*(\mathbb{R}^N)$ and $\mathcal{Z}(\mathbb{R}^N)$, the
self-similar Fokker–Planck diffusion and linearized Euler advection operators, and uniform
parameter-dependent asymptotic classes on $\mathbb{R}^N = \mathrm{EuclideanSpace}\;\mathbb{R}\;
(\mathrm{Fin}\;N)$:

1. **Lamb–Oseen vortex profiles**: the vorticity profile
   $G(\xi) = \frac{1}{4\pi} e^{-\|\xi\|^2 / 4}$ (`lambOseenVorticity`), the azimuthal velocity
   field $U_0(\xi) = \frac{1}{2\pi} \frac{\xi^\perp}{\|\xi\|^2}(1 - e^{-\|\xi\|^2 / 4})$
   (`lambOseenVelocity`), the streamfunction
   $\Psi_0(\xi) = \frac{1}{4\pi}(\mathrm{Ein}(\|\xi\|^2 / 4) - \gamma_E)$ (`lambOseenStream`),
   and the radial weight ratio $A(\xi) = \frac{4}{\|\xi\|^2}(e^{\|\xi\|^2 / 4} - 1)$
   (`lambOseenWeight`), together with exact unit mass, vanishing first moments, angular impulse
   $4$, global $C^1$ differentiability of $\Psi_0$, the Biot–Savart relation
   $\nabla^\perp \Psi_0 = U_0$, the global Poisson equation $\Delta \Psi_0 = G$, and the radial
   gradient identity $\nabla \Psi_0(\xi) = -A(\xi) \nabla G(\xi)$.
2. **Inverse-Gaussian Hilbert space $\mathcal{Y}$**: the weight
   $w(\xi) = e^{\|\xi\|^2 / 4}$ (`gaussianInvWeight`), weighted measure `gaussianInvMeasure N`,
   Hilbert space `GaussianInvL2 N := Lp ℝ 2 (gaussianInvMeasure N)`, unitary equivalence
   `gaussianInvL2ToL2 N : GaussianInvL2 N ≃ₗᵢ[ℝ] Lp ℝ 2 volume`, inner-product formula, and
   membership of $G$ in `GaussianInvL2 2`.
3. **Smooth polynomial-growth & rapid-decay spaces and linearized operators**:
   `HasPolyGrowthDeriv N` ($\mathcal{S}_*(\mathbb{R}^N)$), bridged via
   `hasPolyGrowthDeriv_iff_hasTemperateGrowth` to `Function.HasTemperateGrowth`,
   `IsRapidGaussianSchwartz N` ($\mathcal{Z}(\mathbb{R}^N)$), inclusion of
   `IsRapidGaussianSchwartz` into $L^1$ and `GaussianInvL2`, the self-similar Fokker–Planck
   operator `fokkerPlanckDiv N f ξ = Δ f ξ + (1/2) ⟪ξ, ∇ f ξ⟫ + (N/2) f ξ` satisfying
   `fokkerPlanckDiv 2 lambOseenVorticity = 0`, and the linearized Euler advection operator
   `eulerAdvectLambOseen` satisfying `eulerAdvectLambOseen lambOseenVorticity = 0`.
4. **Uniform parameter-dependent asymptotic classes**: `IsUniformOrder`
   ($\mathcal{O}_X(\varepsilon^k)$ on $t \le T_{\mathrm{adv}}(\delta) \delta^{-\sigma}$),
   `IsUniformPolyOrder` ($\mathcal{O}_{\mathcal{S}_*}(\varepsilon^M)$), and
   `IsUniformRapidOrder` ($\mathcal{O}_{\mathcal{Z}}(\varepsilon^M)$), with closure laws and
   nontrivial positive and negative witnesses.

## Main declarations

* `LambOseenVortex.lambOseenVorticity`, `LambOseenVortex.lambOseenVelocity`,
  `LambOseenVortex.lambOseenStream`, `LambOseenVortex.lambOseenWeight`, and their `_def` /
  `@[simp, grind =]` `_apply` / `_zero` API lemmas,
  `LambOseenVortex.angularImpulse_lambOseenVorticity`,
  `LambOseenVortex.perpGrad2D_lambOseenStream_eq`, `LambOseenVortex.laplacian_lambOseenStream`,
  `LambOseenVortex.gradient_lambOseenVorticity`,
  `LambOseenVortex.gradient_lambOseenStream_eq_neg_lambOseenWeight_smul_gradient`.
* `LambOseenVortex.gaussianInvWeight`, `LambOseenVortex.gaussianInvMeasure`,
  `LambOseenVortex.GaussianInvL2`, `LambOseenVortex.gaussianInvL2ToL2`,
  `LambOseenVortex.coeFn_gaussianInvL2ToL2`, `LambOseenVortex.coeFn_gaussianInvL2ToL2_symm`,
  `LambOseenVortex.GaussianInvL2.inner_eq_integral_volume`,
  `LambOseenVortex.lambOseenVorticity_memLp_gaussianInv`.
* `LambOseenVortex.HasPolyGrowthDeriv`, `LambOseenVortex.hasPolyGrowthDeriv_iff_hasTemperateGrowth`,
  `LambOseenVortex.IsRapidGaussianSchwartz`, `LambOseenVortex.fokkerPlanckDiv`,
  `LambOseenVortex.fokkerPlanckDiv_lambOseenVorticity`, `LambOseenVortex.eulerAdvectLambOseen`,
  `LambOseenVortex.eulerAdvectLambOseen_lambOseenVorticity`.
* `LambOseenVortex.IsUniformOrder`, `LambOseenVortex.IsUniformPolyOrder`,
  `LambOseenVortex.IsUniformRapidOrder`, with algebraic closure and positive/negative witnesses.
-/

public section

noncomputable section

namespace LambOseenVortex

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Part 1: Lamb–Oseen Vortex Profiles (`G`, `U₀`, `Ψ₀`, `A`) -/

section Profiles

/-- The self-similar Lamb–Oseen vorticity profile `G(ξ) = (4π)⁻¹ exp(-‖ξ‖² / 4)` on `ℝ²`. -/
def lambOseenVorticity (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.PDE.ouGaussian 2 ξ

/-- Definitional unfolding lemma for `lambOseenVorticity`. -/
theorem lambOseenVorticity_def :
    lambOseenVorticity = fun ξ : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.PDE.ouGaussian 2 ξ := by
  ext ξ; rw [lambOseenVorticity]

/-- Pointwise formula for `lambOseenVorticity`. -/
@[simp, grind =]
theorem lambOseenVorticity_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    lambOseenVorticity ξ = (4 * Real.pi)⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 4) := by
  rw [lambOseenVorticity, TauCeti.PDE.ouGaussian_def]
  norm_num [Real.rpow_neg_one]

/-- `lambOseenVorticity` is strictly positive everywhere on `ℝ²`. -/
theorem lambOseenVorticity_pos (ξ : EuclideanSpace ℝ (Fin 2)) : 0 < lambOseenVorticity ξ :=
  TauCeti.PDE.ouGaussian_pos 2 ξ

/-- `lambOseenVorticity` is smooth of arbitrary order `k`. -/
theorem contDiff_lambOseenVorticity {k : WithTop ℕ∞} : ContDiff ℝ k lambOseenVorticity :=
  TauCeti.PDE.contDiff_ouGaussian 2

/-- `lambOseenVorticity` is integrable on `ℝ²`. -/
theorem integrable_lambOseenVorticity : Integrable lambOseenVorticity :=
  TauCeti.PDE.integrable_ouGaussian 2

/-- The Lamb–Oseen vorticity has total circulation (mass) `1`: `∫ ξ, G(ξ) dξ = 1`. -/
theorem integral_lambOseenVorticity_eq_one :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), lambOseenVorticity ξ = 1 :=
  TauCeti.PDE.integral_ouGaussian_eq_one 2

/-- `lambOseenVorticity` is radial: `‖ξ‖ = ‖η‖ → G(ξ) = G(η)`. -/
theorem lambOseenVorticity_eq_of_norm_eq {ξ η : EuclideanSpace ℝ (Fin 2)} (h : ‖ξ‖ = ‖η‖) :
    lambOseenVorticity ξ = lambOseenVorticity η := by
  simp [h]

/-- The first moments of `lambOseenVorticity` vanish by oddness: `∫ ξ, ξ i * G(ξ) dξ = 0`. -/
theorem integral_mul_lambOseenVorticity_eq_zero (i : Fin 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ξ i * lambOseenVorticity ξ = 0 := by
  have hneg : (∫ ξ : Vec2, ξ i * lambOseenVorticity ξ) =
      ∫ ξ : Vec2, (-ξ) i * lambOseenVorticity (-ξ) :=
    ((Measure.measurePreserving_neg (volume : Measure Vec2)).integral_comp
      (Homeomorph.neg Vec2).measurableEmbedding
      (fun ξ : Vec2 ↦ ξ i * lambOseenVorticity ξ)).symm
  have hodd : (fun ξ : Vec2 ↦ (-ξ) i * lambOseenVorticity (-ξ)) =
      fun ξ : Vec2 ↦ -(ξ i * lambOseenVorticity ξ) := by
    ext ξ; simp [neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

private lemma integral_Ioi_mul_exp_neg_div_four :
    ∫ ρ in Ioi (0 : ℝ), ρ * Real.exp (-ρ / 4) = 16 := by
  have hderiv : ∀ b ∈ Ici (0 : ℝ),
      HasDerivAt (fun ρ : ℝ ↦ -(4 * ρ + 16) * Real.exp (-ρ / 4))
        (b * Real.exp (-b / 4)) b := fun b _ ↦ by
    have hlin : HasDerivAt (fun ρ : ℝ ↦ -(4 * ρ + 16)) (-4) b :=
      (((hasDerivAt_id b).const_mul 4).add_const 16).fun_neg.congr_deriv (by norm_num)
    have harg : HasDerivAt (fun ρ : ℝ ↦ -ρ / 4) (-(1 / 4 : ℝ)) b := by
      simpa [neg_div] using (hasDerivAt_neg b).div_const 4
    have hexp : HasDerivAt (fun ρ : ℝ ↦ Real.exp (-ρ / 4))
        (-(1 / 4 : ℝ) * Real.exp (-b / 4)) b := by
      convert harg.exp using 1; ring
    exact (hlin.mul hexp).congr_deriv (by ring)
  have hlim : Tendsto (fun b : ℝ ↦ -(4 * b + 16) * Real.exp (-b / 4)) atTop (𝓝 0) := by
    have htend : Tendsto (fun b : ℝ ↦ (1 / 4 : ℝ) * b) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_id
    have h1 : Tendsto (fun b : ℝ ↦ b * Real.exp (-(1 / 4 : ℝ) * b)) atTop (𝓝 0) := by
      have h1' := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htend).const_mul (4 : ℝ)
      rw [mul_zero] at h1'
      exact h1'.congr fun b ↦ by dsimp; ring_nf
    have h2 : Tendsto (fun b : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * b)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp htend).congr fun b ↦ by dsimp; ring_nf
    have hcomb := (h1.const_mul (-4 : ℝ)).add (h2.const_mul (-16 : ℝ))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun b ↦ by ring_nf
  have hi : IntegrableOn (fun ρ : ℝ ↦ ρ * Real.exp (-ρ / 4)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun ρ hρ ↦ mul_nonneg (mem_Ioi.mp hρ).le (Real.exp_pos _).le) hlim
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi hlim using 1
  norm_num

/-- The second radial moment (angular impulse) of `lambOseenVorticity` equals `4`:
`∫ ξ, ‖ξ‖² G(ξ) dξ = 4`. -/
theorem angularImpulse_lambOseenVorticity :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * lambOseenVorticity ξ = 4 := by
  have hdim : Module.finrank ℝ Vec2 = 2 := finrank_euclideanSpace_fin
  have heq : (fun ξ : Vec2 ↦ ‖ξ‖ ^ 2 * lambOseenVorticity ξ) =
      fun ξ ↦ (4 * Real.pi)⁻¹ * (Real.exp (-‖ξ‖ ^ 2 / (4 * 1)) * (‖ξ‖ ^ 2)) := by
    ext ξ; simp only [lambOseenVorticity_apply]; ring_nf
  rw [heq, integral_const_mul,
    MeasureTheory.integral_exp_neg_div_mul_radial_eq hdim 1 (fun r : ℝ ↦ r ^ 2)]
  have hsub : (∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ / (4 * 1)) * (√ρ) ^ 2) =
      ∫ ρ in Ioi (0 : ℝ), ρ * Real.exp (-ρ / 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    rw [Real.sq_sqrt (mem_Ioi.mp hρ).le]; ring_nf
  rw [hsub, integral_Ioi_mul_exp_neg_div_four]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- The self-similar Lamb–Oseen velocity profile
`U₀(ξ) = (2π)⁻¹ (1 - exp(-‖ξ‖² / 4)) / ‖ξ‖² • ξ^⊥` on `ℝ²` (taking value `0` at `0`). -/
def lambOseenVelocity (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (2 * Real.pi) * (1 - Real.exp (-‖ξ‖ ^ 2 / 4)) / ‖ξ‖ ^ 2) •
    EuclideanSpace.rotQuarterFinTwoₗᵢ ξ

/-- Definitional unfolding lemma for `lambOseenVelocity`. -/
theorem lambOseenVelocity_def :
    lambOseenVelocity = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (2 * Real.pi) * (1 - Real.exp (-‖ξ‖ ^ 2 / 4)) / ‖ξ‖ ^ 2) •
        EuclideanSpace.rotQuarterFinTwoₗᵢ ξ := by
  ext ξ; rw [lambOseenVelocity]

/-- Pointwise evaluation formula for `lambOseenVelocity`. -/
@[simp, grind =]
theorem lambOseenVelocity_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    lambOseenVelocity ξ =
      (1 / (2 * Real.pi) * (1 - Real.exp (-‖ξ‖ ^ 2 / 4)) / ‖ξ‖ ^ 2) •
        EuclideanSpace.rotQuarterFinTwoₗᵢ ξ := by
  rw [lambOseenVelocity]

/-- `lambOseenVelocity` vanishes at the origin. -/
@[grind =]
theorem lambOseenVelocity_zero : lambOseenVelocity 0 = 0 := by
  simp [lambOseenVelocity_apply]

/-- `lambOseenVelocity` is everywhere orthogonal to the radial vector `ξ`:
`⟪ξ, U₀(ξ)⟫ = 0`. -/
theorem inner_self_lambOseenVelocity (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, lambOseenVelocity ξ⟫_ℝ = 0 := by
  rw [lambOseenVelocity_apply, real_inner_smul_right,
    EuclideanSpace.inner_self_rotQuarterFinTwoₗᵢ, mul_zero]

/-- The self-similar Lamb–Oseen streamfunction
`Ψ₀(ξ) = (4π)⁻¹ (Ein(‖ξ‖² / 4) - γ_E)` on `ℝ²`. -/
def lambOseenStream (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (Real.complementaryExpIntegral (‖ξ‖ ^ 2 / 4) - Real.eulerMascheroniConstant)

/-- Definitional unfolding lemma for `lambOseenStream`. -/
theorem lambOseenStream_def :
    lambOseenStream = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (4 * Real.pi)⁻¹ *
        (Real.complementaryExpIntegral (‖ξ‖ ^ 2 / 4) - Real.eulerMascheroniConstant) := by
  ext ξ; rw [lambOseenStream]

/-- Pointwise evaluation formula for `lambOseenStream`. -/
@[simp, grind =]
theorem lambOseenStream_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    lambOseenStream ξ =
      (4 * Real.pi)⁻¹ *
        (Real.complementaryExpIntegral (‖ξ‖ ^ 2 / 4) - Real.eulerMascheroniConstant) := by
  rw [lambOseenStream]

/-- Value of `lambOseenStream` at the origin: `Ψ₀(0) = -(4π)⁻¹ γ_E`. -/
theorem lambOseenStream_zero :
    lambOseenStream 0 = -(4 * Real.pi)⁻¹ * Real.eulerMascheroniConstant := by
  simp [lambOseenStream_apply]

/-- `lambOseenStream` is radial: `‖ξ‖ = ‖η‖ → Ψ₀(ξ) = Ψ₀(η)`. -/
theorem lambOseenStream_eq_of_norm_eq {ξ η : EuclideanSpace ℝ (Fin 2)} (h : ‖ξ‖ = ‖η‖) :
    lambOseenStream ξ = lambOseenStream η := by
  simp [h]

private noncomputable def einDivProfile (r : ℝ) : ℝ :=
  (Real.complementaryExpIntegral r - Real.eulerMascheroniConstant) / (4 * Real.pi)

private lemma hasDerivAt_einDivProfile (r : ℝ) :
    HasDerivAt einDivProfile
      (if r = 0 then (4 * Real.pi)⁻¹ else (1 - Real.exp (-r)) / (4 * Real.pi * r)) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ((Real.hasDerivAt_complementaryExpIntegral_zero.sub_const
      Real.eulerMascheroniConstant).div_const (4 * Real.pi)).congr_deriv (by simp)
  · refine (((Real.hasDerivAt_complementaryExpIntegral hr).sub_const
      Real.eulerMascheroniConstant).div_const (4 * Real.pi)).congr_deriv ?_
    simp only [hr, ↓reduceIte]; ring

private lemma hasGradientAt_lambOseenStream (ξ : Vec2) :
    HasGradientAt lambOseenStream
      ((1 / (2 * Real.pi) * (1 - Real.exp (-‖ξ‖ ^ 2 / 4)) / ‖ξ‖ ^ 2) • ξ) ξ := by
  have hnorm : HasGradientAt (fun y : Vec2 ↦ ‖y‖ ^ 2 / 4) ((1 / 2 : ℝ) • ξ) ξ := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (1 / 2 : ℝ) 0 ξ using 1; ext y; ring
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : Vec2 ↦ ‖y‖ ^ 2 / 4)
    (hasDerivAt_einDivProfile (‖ξ‖ ^ 2 / 4)) hnorm
  have hfun : (einDivProfile ∘ fun y : Vec2 ↦ ‖y‖ ^ 2 / 4) = lambOseenStream := by
    ext y; simp [einDivProfile, lambOseenStream_apply, div_eq_inv_mul]
  rw [hfun] at hcomp
  convert hcomp using 1
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hr : ‖ξ‖ ^ 2 / 4 ≠ 0 := div_ne_zero hn2 (by norm_num)
    simp only [hr, ↓reduceIte, smul_smul]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hn2, hpi]

/-- `lambOseenStream` is everywhere differentiable on `ℝ²` (including at the origin). -/
theorem differentiable_lambOseenStream : Differentiable ℝ lambOseenStream :=
  fun ξ ↦ (hasGradientAt_lambOseenStream ξ).differentiableAt

/-- Explicit gradient of `lambOseenStream`:
`∇Ψ₀(ξ) = (2π)⁻¹ (1 - exp(-‖ξ‖² / 4)) / ‖ξ‖² • ξ` on all of `ℝ²`. -/
@[simp]
theorem gradient_lambOseenStream (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient lambOseenStream ξ =
      (1 / (2 * Real.pi) * (1 - Real.exp (-‖ξ‖ ^ 2 / 4)) / ‖ξ‖ ^ 2) • ξ :=
  (hasGradientAt_lambOseenStream ξ).gradient

/-- Biot–Savart identity: `∇^⊥ Ψ₀ = U₀` everywhere on `ℝ²`. -/
@[simp]
theorem perpGrad2D_lambOseenStream_eq :
    TauCeti.PDE.perpGrad2D lambOseenStream = lambOseenVelocity := by
  ext ξ i
  rw [TauCeti.PDE.perpGrad2D_def, gradient_lambOseenStream, map_smul, lambOseenVelocity_apply]

/-- Curl-stream velocity identity: `curlStreamVel Ψ₀ = -U₀` everywhere on `ℝ²`. -/
@[simp]
theorem curlStreamVel_lambOseenStream_eq :
    PaperLib.PlanarVorticity.curlStreamVel lambOseenStream = -lambOseenVelocity := by
  ext ξ i
  rw [PaperLib.PlanarVorticity.curlStreamVel_eq_neg_perpGrad2D, perpGrad2D_lambOseenStream_eq]
  rfl

private noncomputable def einAux (r : ℝ) : ℝ :=
  if r = 0 then (4 * Real.pi)⁻¹ else (1 - Real.exp (-r)) / (4 * Real.pi * r)

private lemma hasDerivAt_einAux_zero : HasDerivAt einAux (-(8 * Real.pi)⁻¹) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ r ∈ Metric.ball (0 : ℝ) 1, r ≠ 0 →
      ‖r⁻¹ • (einAux (0 + r) - einAux 0) - (-(8 * Real.pi)⁻¹)‖ ≤
        (4 * Real.pi)⁻¹ * (2 / 9) * ‖r‖ := by
    intro r hr hr0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have hexp := Real.exp_bound (x := -r) (by simpa using hr.le) (n := 3) (by positivity)
    have hsum : ∑ m ∈ Finset.range 3, (-r) ^ m / (m.factorial : ℝ) = 1 - r + r ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hsum, abs_neg] at hexp
    have hdiff : r⁻¹ • (einAux (0 + r) - einAux 0) - (-(8 * Real.pi)⁻¹) =
        (1 - r + r ^ 2 / 2 - Real.exp (-r)) / (4 * Real.pi * r ^ 2) := by
      simp only [einAux, zero_add, hr0, ↓reduceIte, smul_eq_mul]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hr0, hpi]; ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_sub_comm]
    have hden : |4 * Real.pi * r ^ 2| = 4 * Real.pi * |r| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_sq, ← sq_abs]
    have hnum : |Real.exp (-r) - (1 - r + r ^ 2 / 2)| ≤ |r| ^ 3 * (2 / 9) :=
      hexp.trans_eq (by norm_num [Nat.factorial])
    have har : |r| ≠ 0 := abs_ne_zero.mpr hr0
    rw [hden]
    calc |Real.exp (-r) - (1 - r + r ^ 2 / 2)| / (4 * Real.pi * |r| ^ 2)
        ≤ (|r| ^ 3 * (2 / 9)) / (4 * Real.pi * |r| ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (4 * Real.pi)⁻¹ * (2 / 9) * |r| := by field_simp [har]
  have hc : Continuous (fun r : ℝ ↦ (4 * Real.pi)⁻¹ * (2 / 9) * ‖r‖) := by fun_prop
  have hlim0 : Tendsto (fun r : ℝ ↦ (4 * Real.pi)⁻¹ * (2 / 9) * ‖r‖) (𝓝 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hlim : Tendsto (fun r : ℝ ↦ (4 * Real.pi)⁻¹ * (2 / 9) * ‖r‖) (𝓝[≠] 0) (𝓝 0) :=
    hlim0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      ‖r⁻¹ • (einAux (0 + r) - einAux 0) - (-(8 * Real.pi)⁻¹)‖ ≤
        (4 * Real.pi)⁻¹ * (2 / 9) * ‖r‖ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with r hr hr0
    exact hbound r hr hr0
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim

private lemma hasDerivAt_einAux (r : ℝ) :
    HasDerivAt einAux
      (if r = 0 then -(8 * Real.pi)⁻¹
       else (r * Real.exp (-r) - (1 - Real.exp (-r))) / (4 * Real.pi * r ^ 2)) r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hasDerivAt_einAux_zero
  · have hev : einAux =ᶠ[𝓝 r] fun t ↦ (1 - Real.exp (-t)) / (4 * Real.pi * t) :=
      eventually_nhds_iff.mpr
        ⟨{t : ℝ | t ≠ 0}, fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ (ht h).elim, isOpen_ne, hr⟩
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-r)) r := by
      simpa using ((hasDerivAt_neg r).exp.const_sub 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (4 * Real.pi)
    have hdiv := (hnum.div hden (mul_ne_zero (by positivity) hr)).congr_of_eventuallyEq hev
    refine hdiv.congr_deriv ?_
    simp only [hr, ↓reduceIte]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hr, hpi]

/-- Global Poisson equation for the Lamb–Oseen streamfunction: `Δ Ψ₀(ξ) = G(ξ)` everywhere on
`ℝ²` (including at the origin). -/
theorem laplacian_lambOseenStream (ξ : EuclideanSpace ℝ (Fin 2)) :
    Δ lambOseenStream ξ = lambOseenVorticity ξ := by
  let φ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * einAux (r / 4)
  let φ' : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) *
      ((if r / 4 = 0 then -(8 * Real.pi)⁻¹
        else ((r / 4) * Real.exp (-(r / 4)) - (1 - Real.exp (-(r / 4)))) /
          (4 * Real.pi * (r / 4) ^ 2)) * (1 / 4))
  have hφ : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦
    ((hasDerivAt_einAux (r / 4)).comp r ((hasDerivAt_id r).div_const 4)).const_mul (1 / 2 : ℝ)
  let ψ : Vec2 → ℝ := fun y ↦ φ (‖y‖ ^ 2)
  have hψ_grad : ∀ y : Vec2, HasGradientAt ψ ((2 * φ' (‖y‖ ^ 2)) • y) y := fun y ↦ by
    have hsq : HasGradientAt (fun z : Vec2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • y) y := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 y
    have hc := HasDerivAt.comp_hasGradientAt (g := fun z : Vec2 ↦ ‖z‖ ^ 2) (hφ (‖y‖ ^ 2)) hsq
    rwa [smul_smul, mul_comm] at hc
  have hgrad_eq : gradient lambOseenStream = fun y : Vec2 ↦ ψ y • y := by
    ext y i
    rw [gradient_lambOseenStream]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hn2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
      have hr : ‖y‖ ^ 2 / 4 ≠ 0 := div_ne_zero hn2 (by norm_num)
      simp only [ψ, φ, einAux, hr, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hn2, hpi]
  have hψ_fd : HasFDerivAt ψ (toDual ℝ Vec2 ((2 * φ' (‖ξ‖ ^ 2)) • ξ)) ξ :=
    (hasGradientAt_iff_hasFDerivAt).mp (hψ_grad ξ)
  have hgrad_fd :
      HasFDerivAt (gradient lambOseenStream)
        (ψ ξ • ContinuousLinearMap.id ℝ Vec2 +
          (toDual ℝ Vec2 ((2 * φ' (‖ξ‖ ^ 2)) • ξ)).smulRight ξ) ξ := by
    rw [hgrad_eq]
    exact hψ_fd.smul (hasFDerivAt_id ξ)
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ lambOseenStream) ξ := by
    let L : Vec2 →L[ℝ] StrongDual ℝ Vec2 :=
      (toDual ℝ Vec2).toLinearIsometry.toContinuousLinearMap
    have heq : fderiv ℝ lambOseenStream = L ∘ gradient lambOseenStream := by
      ext y v
      rw [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, toDual_gradient]
    rw [heq]
    exact (L.hasFDerivAt.comp ξ hgrad_fd).differentiableAt
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_d2]
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ lambOseenStream y (b i)) ξ (b i) =
        2 * φ' (‖ξ‖ ^ 2) * ⟪ξ, b i⟫_ℝ ^ 2 + ψ ξ := fun i ↦ by
    have hinner_eq : (fun y : Vec2 ↦ fderiv ℝ lambOseenStream y (b i)) =
        fun y : Vec2 ↦ ⟪gradient lambOseenStream y, b i⟫_ℝ := by
      ext y; rw [inner_gradient_left]
    have h1 : HasFDerivAt (fun z : Vec2 ↦ ⟪z, b i⟫_ℝ) (innerSL ℝ (b i))
        (gradient lambOseenStream ξ) := by
      simpa [real_inner_comm] using (innerSL ℝ (b i)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Vec2 ↦ ⟪gradient lambOseenStream y, b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp
          (ψ ξ • ContinuousLinearMap.id ℝ Vec2 +
            (toDual ℝ Vec2 ((2 * φ' (‖ξ‖ ^ 2)) • ξ)).smulRight ξ)) ξ :=
      h1.comp ξ hgrad_fd
    rw [hinner_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, toDual_apply_apply, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_comm (b i) ξ]
    have hbi : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hbi]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left ξ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [ψ, φ, φ', einAux, lambOseenVorticity_apply]
  · have hn2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hr : ‖ξ‖ ^ 2 / 4 ≠ 0 := div_ne_zero hn2 (by norm_num)
    simp only [ψ, φ, φ', einAux, hr, ↓reduceIte, lambOseenVorticity_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hn2, hpi]; ring

/-- The radial weight ratio `A(ξ) = (4 / ‖ξ‖²) (exp(‖ξ‖² / 4) - 1)` on `ℝ²` (taking value `1`
at `ξ = 0`). -/
def lambOseenWeight (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ξ = 0 then 1 else 4 / ‖ξ‖ ^ 2 * (Real.exp (‖ξ‖ ^ 2 / 4) - 1)

/-- Definitional unfolding lemma for `lambOseenWeight`. -/
theorem lambOseenWeight_def :
    lambOseenWeight = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      if ξ = 0 then 1 else 4 / ‖ξ‖ ^ 2 * (Real.exp (‖ξ‖ ^ 2 / 4) - 1) := by
  ext ξ; rw [lambOseenWeight]

/-- Pointwise evaluation formula for `lambOseenWeight`. -/
@[simp, grind =]
theorem lambOseenWeight_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    lambOseenWeight ξ =
      if ξ = 0 then 1 else 4 / ‖ξ‖ ^ 2 * (Real.exp (‖ξ‖ ^ 2 / 4) - 1) := by
  rw [lambOseenWeight]

/-- Value of `lambOseenWeight` at the origin: `A(0) = 1`. -/
theorem lambOseenWeight_zero : lambOseenWeight 0 = 1 := by
  simp [lambOseenWeight_apply]

/-- Lower bound `1 ≤ A(ξ)` everywhere on `ℝ²`. -/
theorem one_le_lambOseenWeight (ξ : EuclideanSpace ℝ (Fin 2)) : 1 ≤ lambOseenWeight ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [lambOseenWeight_apply, ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]
    have hn2 : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hexp : ‖ξ‖ ^ 2 / 4 ≤ Real.exp (‖ξ‖ ^ 2 / 4) - 1 := by
      linarith [Real.add_one_le_exp (‖ξ‖ ^ 2 / 4)]
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 / ‖ξ‖ ^ 2)
    refine le_trans ?_ hmul
    field_simp [hn2.ne']; norm_num

/-- Strict positivity `0 < A(ξ)` everywhere on `ℝ²`. -/
theorem lambOseenWeight_pos (ξ : EuclideanSpace ℝ (Fin 2)) : 0 < lambOseenWeight ξ :=
  zero_lt_one.trans_le (one_le_lambOseenWeight ξ)

/-- Explicit gradient of the Lamb–Oseen vorticity:
`∇G(ξ) = (-(1 / 2) * G(ξ)) • ξ` everywhere on `ℝ²`. -/
theorem gradient_lambOseenVorticity (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient lambOseenVorticity ξ = (-(1 / 2 : ℝ) * lambOseenVorticity ξ) • ξ := by
  have hnorm : HasGradientAt (fun y : Vec2 ↦ -(‖y‖ ^ 2 / 4)) (-(1 / 2 : ℝ) • ξ) ξ := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (-(1 / 2 : ℝ)) 0 ξ using 1; ext y; ring
  have hexp : HasDerivAt (fun r : ℝ ↦ (4 * Real.pi)⁻¹ * Real.exp r)
      ((4 * Real.pi)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / 4))) (-(‖ξ‖ ^ 2 / 4)) :=
    (Real.hasDerivAt_exp _).const_mul _
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : Vec2 ↦ -(‖y‖ ^ 2 / 4)) hexp hnorm
  have hcomp' : HasGradientAt lambOseenVorticity
      (((4 * Real.pi)⁻¹ * Real.exp (-(‖ξ‖ ^ 2 / 4))) • (-(1 / 2 : ℝ) • ξ)) ξ := by
    convert hcomp using 1; ext y; simp [lambOseenVorticity_apply, neg_div]
  rw [hcomp'.gradient, smul_smul, lambOseenVorticity_apply]
  congr 1; ring_nf

/-- Radial gradient relation between streamfunction and vorticity:
`∇Ψ₀(ξ) = -A(ξ) • ∇G(ξ)` everywhere on `ℝ²`. -/
theorem gradient_lambOseenStream_eq_neg_lambOseenWeight_smul_gradient
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient lambOseenStream ξ = -lambOseenWeight ξ • gradient lambOseenVorticity ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [gradient_lambOseenVorticity]
  · rw [gradient_lambOseenStream, gradient_lambOseenVorticity, lambOseenWeight_apply,
      ite_eq_right_iff.mpr fun h ↦ (hξ h).elim, lambOseenVorticity_apply, smul_smul]
    congr 1
    have hn2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp : Real.exp (-(‖ξ‖ ^ 2 / 4)) * Real.exp (‖ξ‖ ^ 2 / 4) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [neg_div]
    field_simp [hn2, hpi]
    rw [mul_sub, hexp, mul_one]

end Profiles

/-! ### Part 2: Inverse-Gaussian Weighted Hilbert Space (`GaussianInvL2`) -/

section GaussianInvL2

/-- The inverse-Gaussian weight `w(ξ) = exp(‖ξ‖² / 4)` on `ℝ^N`. -/
def gaussianInvWeight (N : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (‖ξ‖ ^ 2 / 4)

/-- Definitional unfolding lemma for `gaussianInvWeight`. -/
theorem gaussianInvWeight_def (N : ℕ) :
    gaussianInvWeight N = fun ξ : EuclideanSpace ℝ (Fin N) ↦ Real.exp (‖ξ‖ ^ 2 / 4) := by
  ext ξ; rw [gaussianInvWeight]

/-- Pointwise evaluation formula for `gaussianInvWeight`. -/
@[simp, grind =]
theorem gaussianInvWeight_apply (N : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    gaussianInvWeight N ξ = Real.exp (‖ξ‖ ^ 2 / 4) := by
  rw [gaussianInvWeight]

/-- `gaussianInvWeight` is strictly positive everywhere on `ℝ^N`. -/
theorem gaussianInvWeight_pos (N : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    0 < gaussianInvWeight N ξ :=
  Real.exp_pos _

/-- `gaussianInvWeight N` is continuous on `ℝ^N`. -/
theorem continuous_gaussianInvWeight (N : ℕ) : Continuous (gaussianInvWeight N) := by
  rw [gaussianInvWeight_def]; fun_prop

/-- `gaussianInvWeight N` is Borel measurable on `ℝ^N`. -/
theorem measurable_gaussianInvWeight (N : ℕ) : Measurable (gaussianInvWeight N) :=
  (continuous_gaussianInvWeight N).measurable

/-- The inverse-Gaussian weighted measure `exp(‖ξ‖² / 4) dξ` on `ℝ^N`. -/
def gaussianInvMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal (gaussianInvWeight N ξ)

/-- Definitional unfolding lemma for `gaussianInvMeasure`. -/
theorem gaussianInvMeasure_def (N : ℕ) :
    gaussianInvMeasure N =
      volume.withDensity fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (gaussianInvWeight N ξ) := by
  rw [gaussianInvMeasure]

/-- The inverse-Gaussian weighted Hilbert space `𝒴 = L²(ℝ^N, exp(‖ξ‖² / 4) dξ)`. -/
abbrev GaussianInvL2 (N : ℕ) := Lp ℝ 2 (gaussianInvMeasure N)

/-- Canonical linear isometric equivalence between `GaussianInvL2 N` and `L²(ℝ^N, volume)`,
given by multiplication with `√(gaussianInvWeight N)`. -/
def gaussianInvL2ToL2 (N : ℕ) :
    GaussianInvL2 N ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  TauCeti.weightL2Isometry ℝ volume (gaussianInvWeight N)
    (Filter.Eventually.of_forall (gaussianInvWeight_pos N))
    (measurable_gaussianInvWeight N).aemeasurable

/-- Definitional unfolding lemma for `gaussianInvL2ToL2`. -/
theorem gaussianInvL2ToL2_def (N : ℕ) :
    HEq (gaussianInvL2ToL2 N)
      (TauCeti.weightL2Isometry (E := ℝ) ℝ volume (gaussianInvWeight N)
        (Filter.Eventually.of_forall (gaussianInvWeight_pos N))
        (measurable_gaussianInvWeight N).aemeasurable) :=
  HEq.rfl

/-- The forward isometry `gaussianInvL2ToL2 N` acts almost everywhere by multiplication with
`√(gaussianInvWeight N)`. -/
theorem coeFn_gaussianInvL2ToL2 {N : ℕ} (f : GaussianInvL2 N) :
    gaussianInvL2ToL2 N f =ᵐ[volume] fun ξ ↦ √(gaussianInvWeight N ξ) * f ξ :=
  TauCeti.coeFn_weightL2Isometry ℝ volume (gaussianInvWeight N)
    (Filter.Eventually.of_forall (gaussianInvWeight_pos N))
    (measurable_gaussianInvWeight N).aemeasurable f

/-- The inverse isometry `(gaussianInvL2ToL2 N).symm` acts almost everywhere by multiplication
with `(√(gaussianInvWeight N))⁻¹`. -/
theorem coeFn_gaussianInvL2ToL2_symm {N : ℕ}
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (gaussianInvL2ToL2 N).symm g =ᵐ[volume] fun ξ ↦ (√(gaussianInvWeight N ξ))⁻¹ * g ξ :=
  TauCeti.coeFn_weightL2Isometry_symm ℝ volume (gaussianInvWeight N)
    (Filter.Eventually.of_forall (gaussianInvWeight_pos N))
    (measurable_gaussianInvWeight N).aemeasurable g

/-- Inner product in `GaussianInvL2 N` expressed as a Lebesgue integral against `gaussianInvWeight`:
`⟪f, g⟫_ℝ = ∫ ξ, f(ξ) * g(ξ) * exp(‖ξ‖² / 4) dξ`. -/
theorem GaussianInvL2.inner_eq_integral_volume {N : ℕ} (f g : GaussianInvL2 N) :
    ⟪f, g⟫_ℝ =
      ∫ ξ : EuclideanSpace ℝ (Fin N), f ξ * g ξ * gaussianInvWeight N ξ := by
  rw [← (gaussianInvL2ToL2 N).inner_map_map f g, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianInvL2ToL2 f, coeFn_gaussianInvL2ToL2 g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, conj_trivial]
  have hsq : √(gaussianInvWeight N ξ) * √(gaussianInvWeight N ξ) = gaussianInvWeight N ξ :=
    Real.mul_self_sqrt (gaussianInvWeight_pos N ξ).le
  calc √(gaussianInvWeight N ξ) * g ξ * (√(gaussianInvWeight N ξ) * f ξ)
      = f ξ * g ξ * (√(gaussianInvWeight N ξ) * √(gaussianInvWeight N ξ)) := by ring
    _ = f ξ * g ξ * gaussianInvWeight N ξ := by rw [hsq]

end GaussianInvL2

/-! ### Part 3: Smooth Polynomial-Growth & Rapid-Decay Spaces and Linearized Operators -/

section SpacesAndOperators

/-- The space `𝒮_*(ℝ^N)` of smooth functions `f : ℝ^N → ℝ` whose iterated Fréchet derivatives
grow at most polynomially: for every `α : ℕ`, there exist `C > 0` and `k : ℕ` with
`‖iteratedFDeriv ℝ α f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k` for all `ξ ∈ ℝ^N`. -/
def HasPolyGrowthDeriv (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ α : ℕ, ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ α f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k

/-- Definitional unfolding lemma for `HasPolyGrowthDeriv`. -/
theorem HasPolyGrowthDeriv_def (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasPolyGrowthDeriv N f ↔
      ContDiff ℝ ∞ f ∧
        ∀ α : ℕ, ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin N),
          ‖iteratedFDeriv ℝ α f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k := Iff.rfl

/-- Characterization of `HasPolyGrowthDeriv`. -/
@[simp, grind =]
theorem HasPolyGrowthDeriv_iff (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    HasPolyGrowthDeriv N f ↔
      ContDiff ℝ ∞ f ∧
        ∀ α : ℕ, ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin N),
          ‖iteratedFDeriv ℝ α f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k := Iff.rfl

/-- Equivalence between `HasPolyGrowthDeriv N f` and Mathlib's `Function.HasTemperateGrowth f`. -/
theorem hasPolyGrowthDeriv_iff_hasTemperateGrowth {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} :
    HasPolyGrowthDeriv N f ↔ Function.HasTemperateGrowth f := by
  constructor
  · rintro ⟨hsm, hbd⟩; refine ⟨hsm, fun α ↦ ?_⟩; obtain ⟨C, _, k, hC⟩ := hbd α; exact ⟨k, C, hC⟩
  · rintro ⟨hsm, hbd⟩; refine ⟨hsm, fun α ↦ ?_⟩; obtain ⟨k, C, hC⟩ := hbd α
    exact ⟨max C 1, zero_lt_one.trans_le (le_max_right C 1), k, fun ξ ↦
      (hC ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))⟩

/-- `HasPolyGrowthDeriv N` is closed under pointwise addition. -/
theorem HasPolyGrowthDeriv.add {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : HasPolyGrowthDeriv N f) (hg : HasPolyGrowthDeriv N g) :
    HasPolyGrowthDeriv N (f + g) :=
  hasPolyGrowthDeriv_iff_hasTemperateGrowth.mpr
    ((hasPolyGrowthDeriv_iff_hasTemperateGrowth.mp hf).add
      (hasPolyGrowthDeriv_iff_hasTemperateGrowth.mp hg))

/-- `HasPolyGrowthDeriv N` is closed under scalar multiplication. -/
theorem HasPolyGrowthDeriv.smul {N : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : HasPolyGrowthDeriv N f) :
    HasPolyGrowthDeriv N (c • f) :=
  hasPolyGrowthDeriv_iff_hasTemperateGrowth.mpr
    ((Function.HasTemperateGrowth.const c).smul
      (hasPolyGrowthDeriv_iff_hasTemperateGrowth.mp hf))

/-- `HasPolyGrowthDeriv N` is closed under pointwise multiplication. -/
theorem HasPolyGrowthDeriv.mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : HasPolyGrowthDeriv N f) (hg : HasPolyGrowthDeriv N g) :
    HasPolyGrowthDeriv N (f * g) :=
  hasPolyGrowthDeriv_iff_hasTemperateGrowth.mpr
    ((hasPolyGrowthDeriv_iff_hasTemperateGrowth.mp hf).mul
      (hasPolyGrowthDeriv_iff_hasTemperateGrowth.mp hg))

/-- The rapid-Gaussian-decay space `𝒵(ℝ^N)` of functions `f : ℝ^N → ℝ` such that
`ξ ↦ exp(‖ξ‖² / 4) * f(ξ)` belongs to `HasPolyGrowthDeriv N`. -/
def IsRapidGaussianSchwartz (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  HasPolyGrowthDeriv N (fun ξ ↦ gaussianInvWeight N ξ * f ξ)

/-- Definitional unfolding lemma for `IsRapidGaussianSchwartz`. -/
theorem IsRapidGaussianSchwartz_def (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRapidGaussianSchwartz N f ↔
      HasPolyGrowthDeriv N (fun ξ ↦ gaussianInvWeight N ξ * f ξ) := Iff.rfl

/-- Characterization of `IsRapidGaussianSchwartz`. -/
@[simp, grind =]
theorem IsRapidGaussianSchwartz_iff (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRapidGaussianSchwartz N f ↔
      HasPolyGrowthDeriv N (fun ξ ↦ gaussianInvWeight N ξ * f ξ) := Iff.rfl

/-- The Lamb–Oseen vorticity `G` belongs to `𝒵(ℝ²)` (`IsRapidGaussianSchwartz 2`), since
`exp(‖ξ‖² / 4) * G(ξ) = (4π)⁻¹` is constant. -/
theorem isRapidGaussianSchwartz_lambOseenVorticity :
    IsRapidGaussianSchwartz 2 lambOseenVorticity := by
  rw [IsRapidGaussianSchwartz_iff, hasPolyGrowthDeriv_iff_hasTemperateGrowth]
  have hconst : (fun ξ : Vec2 ↦ gaussianInvWeight 2 ξ * lambOseenVorticity ξ) =
      fun _ ↦ (4 * Real.pi)⁻¹ := by
    ext ξ; rw [gaussianInvWeight_apply, lambOseenVorticity_apply, mul_left_comm, ← Real.exp_add]
    have h0 : ‖ξ‖ ^ 2 / 4 + -‖ξ‖ ^ 2 / 4 = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rw [hconst]
  exact Function.HasTemperateGrowth.const _

private lemma integrable_one_add_norm_pow_mul_exp_neg (N k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Euc N ↦ (1 + ‖ξ‖) ^ k * Real.exp (-a * ‖ξ‖ ^ 2)) := by
  have hdom : Integrable (fun ξ : Euc N ↦
      Real.exp ((k : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * ‖ξ‖ ^ 2)) :=
    (TauCeti.PDE.integrable_exp_neg_mul_norm_sq (by positivity : 0 < a / 2)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h1 : 1 + ‖ξ‖ ≤ Real.exp ‖ξ‖ := by linarith [Real.add_one_le_exp ‖ξ‖]
  have hpow : (1 + ‖ξ‖) ^ k ≤ Real.exp ((k : ℝ) * ‖ξ‖) :=
    (pow_le_pow_left₀ (by positivity) h1 k).trans_eq (Real.exp_nat_mul ‖ξ‖ k).symm
  have hsq : (k : ℝ) * ‖ξ‖ - (a / 2) * ‖ξ‖ ^ 2 ≤ (k : ℝ) ^ 2 / (2 * a) := by
    have hnonneg : 0 ≤ (a / 2) * (‖ξ‖ - (k : ℝ) / a) ^ 2 := by positivity
    have hid : (k : ℝ) ^ 2 / (2 * a) - ((k : ℝ) * ‖ξ‖ - (a / 2) * ‖ξ‖ ^ 2) =
        (a / 2) * (‖ξ‖ - (k : ℝ) / a) ^ 2 := by field_simp [ha.ne']; ring
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_split : Real.exp ((k : ℝ) * ‖ξ‖) * Real.exp (-a * ‖ξ‖ ^ 2) =
      Real.exp ((k : ℝ) * ‖ξ‖ - (a / 2) * ‖ξ‖ ^ 2) * Real.exp (-(a / 2) * ‖ξ‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + ‖ξ‖) ^ k * Real.exp (-a * ‖ξ‖ ^ 2)
      ≤ Real.exp ((k : ℝ) * ‖ξ‖) * Real.exp (-a * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * ‖ξ‖ - (a / 2) * ‖ξ‖ ^ 2) * Real.exp (-(a / 2) * ‖ξ‖ ^ 2) :=
        hexp_split
    _ ≤ Real.exp ((k : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le

private lemma IsRapidGaussianSchwartz.continuous {N : ℕ} {f : Euc N → ℝ}
    (hf : IsRapidGaussianSchwartz N f) : Continuous f := by
  have heq : f = fun ξ ↦ Real.exp (-‖ξ‖ ^ 2 / 4) * (gaussianInvWeight N ξ * f ξ) := by
    ext ξ; rw [gaussianInvWeight_apply, ← mul_assoc, ← Real.exp_add]
    have h0 : -‖ξ‖ ^ 2 / 4 + ‖ξ‖ ^ 2 / 4 = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [heq]
  exact (by fun_prop : Continuous fun ξ : Euc N ↦ Real.exp (-‖ξ‖ ^ 2 / 4)).mul hf.1.continuous

private lemma IsRapidGaussianSchwartz.exists_bound {N : ℕ} {f : Euc N → ℝ}
    (hf : IsRapidGaussianSchwartz N f) :
    ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ ξ : Euc N,
      |f ξ| ≤ C * (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4) := by
  obtain ⟨C, hC, k, hbd⟩ := hf.2 0
  refine ⟨C, hC, k, fun ξ ↦ ?_⟩
  have h0 : ‖iteratedFDeriv ℝ 0 (fun y ↦ gaussianInvWeight N y * f y) ξ‖ =
      Real.exp (‖ξ‖ ^ 2 / 4) * |f ξ| := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, gaussianInvWeight_apply,
      abs_of_pos (Real.exp_pos _)]
  have h1 := hbd ξ
  rw [h0] at h1
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-‖ξ‖ ^ 2 / 4)).le
  have hexp : Real.exp (‖ξ‖ ^ 2 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]; have hzero : ‖ξ‖ ^ 2 / 4 + -‖ξ‖ ^ 2 / 4 = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc |f ξ| = (Real.exp (‖ξ‖ ^ 2 / 4) * |f ξ|) * Real.exp (-‖ξ‖ ^ 2 / 4) := by
        rw [mul_right_comm, hexp, one_mul]
    _ ≤ C * (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4) := hmul

/-- Every function in `IsRapidGaussianSchwartz N` is Lebesgue integrable on `ℝ^N`. -/
theorem IsRapidGaussianSchwartz.integrable {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsRapidGaussianSchwartz N f) : Integrable f := by
  obtain ⟨C, _, k, hbd⟩ := hf.exists_bound
  have hint := (integrable_one_add_norm_pow_mul_exp_neg N k
    (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  refine hint.mono' hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbd ξ).trans_eq (by ring_nf)

/-- Every function in `IsRapidGaussianSchwartz N` belongs to `GaussianInvL2 N` (`L²` with respect
to `gaussianInvMeasure N`). -/
theorem IsRapidGaussianSchwartz.memLp_gaussianInv {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsRapidGaussianSchwartz N f) :
    MemLp f 2 (gaussianInvMeasure N) := by
  obtain ⟨C, _, k, hbd⟩ := hf.exists_bound
  have hmeas_vol : AEStronglyMeasurable f volume := hf.continuous.aestronglyMeasurable
  have hprod_meas : AEStronglyMeasurable (fun ξ : Euc N ↦ √(gaussianInvWeight N ξ) * f ξ)
      volume :=
    (measurable_gaussianInvWeight N).sqrt.aestronglyMeasurable.mul hmeas_vol
  have hmem : MemLp (fun ξ : Euc N ↦ √(gaussianInvWeight N ξ) * f ξ) 2 volume := by
    rw [memLp_two_iff_integrable_sq hprod_meas]
    have hint := (integrable_one_add_norm_pow_mul_exp_neg N (2 * k)
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (C ^ 2)
    refine hint.mono' (hprod_meas.pow 2) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : (√(gaussianInvWeight N ξ) * f ξ) ^ 2 = gaussianInvWeight N ξ * |f ξ| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (gaussianInvWeight_pos N ξ).le, sq_abs]
    rw [hsq, gaussianInvWeight_apply]
    have hbd2 : |f ξ| ^ 2 ≤ (C * (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbd ξ) 2
    have hexp : Real.exp (‖ξ‖ ^ 2 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4) ^ 2 =
        Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2) := by
      rw [sq (Real.exp (-‖ξ‖ ^ 2 / 4)), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (‖ξ‖ ^ 2 / 4) * |f ξ| ^ 2
        ≤ Real.exp (‖ξ‖ ^ 2 / 4) * (C * (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4)) ^ 2 :=
          mul_le_mul_of_nonneg_left hbd2 (Real.exp_pos _).le
      _ = C ^ 2 * (((1 + ‖ξ‖) ^ k) ^ 2 *
            (Real.exp (‖ξ‖ ^ 2 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4) ^ 2)) := by ring
      _ = C ^ 2 * ((1 + ‖ξ‖) ^ (2 * k) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2)) := by
          rw [← pow_mul, mul_comm k 2, hexp]
  let G : Lp ℝ 2 (volume : Measure (Euc N)) := hmem.toLp _
  have hae_vol : (gaussianInvL2ToL2 N).symm G =ᵐ[volume] f := by
    filter_upwards [coeFn_gaussianInvL2ToL2_symm G, hmem.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (gaussianInvWeight_pos N ξ)).ne']
  exact (Lp.memLp ((gaussianInvL2ToL2 N).symm G)).ae_eq
    (hae_vol.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)

/-- The Lamb–Oseen vorticity `G` belongs to `GaussianInvL2 2`. -/
theorem lambOseenVorticity_memLp_gaussianInv :
    MemLp lambOseenVorticity 2 (gaussianInvMeasure 2) :=
  isRapidGaussianSchwartz_lambOseenVorticity.memLp_gaussianInv

/-- `IsRapidGaussianSchwartz N` is closed under pointwise addition. -/
theorem IsRapidGaussianSchwartz.add {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IsRapidGaussianSchwartz N f) (hg : IsRapidGaussianSchwartz N g) :
    IsRapidGaussianSchwartz N (f + g) := by
  rw [IsRapidGaussianSchwartz_iff] at hf hg ⊢
  have hfun : (fun ξ ↦ gaussianInvWeight N ξ * (f + g) ξ) =
      (fun ξ ↦ gaussianInvWeight N ξ * f ξ) + fun ξ ↦ gaussianInvWeight N ξ * g ξ := by
    ext ξ; simp [mul_add]
  rw [hfun]; exact hf.add hg

/-- `IsRapidGaussianSchwartz N` is closed under scalar multiplication. -/
theorem IsRapidGaussianSchwartz.smul {N : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsRapidGaussianSchwartz N f) :
    IsRapidGaussianSchwartz N (c • f) := by
  rw [IsRapidGaussianSchwartz_iff] at hf ⊢
  have hfun : (fun ξ ↦ gaussianInvWeight N ξ * (c • f) ξ) =
      c • fun ξ ↦ gaussianInvWeight N ξ * f ξ := by
    ext ξ; simp [mul_left_comm]
  rw [hfun]; exact hf.smul c

/-- Negative witness for `IsRapidGaussianSchwartz`: for every `N ≥ 1`, the constant function `1`
does not belong to `IsRapidGaussianSchwartz N`. -/
theorem not_isRapidGaussianSchwartz_const_one {N : ℕ} (hN : 0 < N) :
    ¬ IsRapidGaussianSchwartz N (fun _ ↦ 1) := by
  intro h
  obtain ⟨C, hC, k, hbd⟩ := h.2 0
  let e₀ : Euc N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let B : ℝ := 4 ^ (k + 1) * ((k + 1).factorial : ℝ) * C * 2 ^ k
  let t : ℝ := max 1 (B + 1)
  have ht1 : 1 ≤ t := le_max_left 1 (B + 1)
  have htB : B + 1 ≤ t := le_max_right 1 (B + 1)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have h0 := hbd (t • e₀)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, gaussianInvWeight_apply, mul_one,
    abs_of_pos (Real.exp_pos _), norm_smul, he₀, mul_one, Real.norm_of_nonneg ht0.le] at h0
  have hexp : (t ^ 2 / 4) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (t ^ 2 / 4) :=
    Real.pow_div_factorial_le_exp (t ^ 2 / 4) (by positivity) (k + 1)
  have hpoly : C * (1 + t) ^ k ≤ C * 2 ^ k * t ^ k := by
    calc C * (1 + t) ^ k ≤ C * (2 * t) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC.le
      _ = C * 2 ^ k * t ^ k := by rw [mul_pow]; ring
  have hfac : (0 : ℝ) < 4 ^ (k + 1) * ((k + 1).factorial : ℝ) := by positivity
  have hpow : t ^ (2 * (k + 1)) ≤ B * t ^ k := by
    have hmul := mul_le_mul_of_nonneg_left (hexp.trans (h0.trans hpoly)) hfac.le
    have hlhs : 4 ^ (k + 1) * ((k + 1).factorial : ℝ) *
        ((t ^ 2 / 4) ^ (k + 1) / ((k + 1).factorial : ℝ)) = t ^ (2 * (k + 1)) := by
      rw [div_pow, ← pow_mul, mul_comm 2 (k + 1)]; field_simp
    have hrhs : 4 ^ (k + 1) * ((k + 1).factorial : ℝ) * (C * 2 ^ k * t ^ k) = B * t ^ k := by
      dsimp [B]; ring
    linarith
  have hsplit : t ^ (2 * (k + 1)) = (t ^ 2 * t ^ k) * t ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hsplit] at hpow
  have ht2 : t ^ 2 ≤ B := (le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ ht1)).trans
    (le_of_mul_le_mul_right hpow (pow_pos ht0 k))
  have htle : t ≤ t ^ 2 := by nlinarith
  linarith

/-- Self-similar Fokker–Planck divergence operator on `ℝ^N`:
`ℒ f(ξ) = Δ f(ξ) + (1 / 2) ⟪ξ, ∇ f(ξ)⟫ + (N / 2) f(ξ)`. -/
def fokkerPlanckDiv (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Δ f ξ + (1 / 2 : ℝ) * ⟪ξ, ∇ f ξ⟫_ℝ + ((N : ℝ) / 2) * f ξ

/-- Definitional unfolding lemma for `fokkerPlanckDiv`. -/
theorem fokkerPlanckDiv_def (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    fokkerPlanckDiv N f = fun ξ : EuclideanSpace ℝ (Fin N) ↦
      Δ f ξ + (1 / 2 : ℝ) * ⟪ξ, ∇ f ξ⟫_ℝ + ((N : ℝ) / 2) * f ξ := by
  ext ξ; rw [fokkerPlanckDiv]

/-- Pointwise evaluation formula for `fokkerPlanckDiv`. -/
@[simp, grind =]
theorem fokkerPlanckDiv_apply (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    fokkerPlanckDiv N f ξ =
      Δ f ξ + (1 / 2 : ℝ) * ⟪ξ, ∇ f ξ⟫_ℝ + ((N : ℝ) / 2) * f ξ := by
  rw [fokkerPlanckDiv]

/-- The self-similar Lamb–Oseen vorticity `G` is in the kernel of `fokkerPlanckDiv 2`:
`ℒ G(ξ) = 0` everywhere on `ℝ²`. -/
theorem fokkerPlanckDiv_lambOseenVorticity (ξ : EuclideanSpace ℝ (Fin 2)) :
    fokkerPlanckDiv 2 lambOseenVorticity ξ = 0 := by
  let ρ : ℝ → ℝ := fun r ↦ (4 * Real.pi)⁻¹ * Real.exp (-r / 4)
  have hρ : ContDiff ℝ 2 ρ := by fun_prop
  have hd1 : ∀ r : ℝ, deriv ρ r = -(1 / 4 : ℝ) * ρ r := fun r ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ -u / 4) (-(1 / 4 : ℝ)) r := by
      simpa [neg_div] using (hasDerivAt_neg r).div_const 4
    rw [((harg.exp).const_mul (4 * Real.pi)⁻¹).deriv]; dsimp [ρ]; ring
  have hd2 : ∀ r : ℝ, deriv (deriv ρ) r = (1 / 16 : ℝ) * ρ r := fun r ↦ by
    have heq : deriv ρ = fun u ↦ -(1 / 4 : ℝ) * ρ u := funext hd1
    have harg : HasDerivAt (fun u : ℝ ↦ -u / 4) (-(1 / 4 : ℝ)) r := by
      simpa [neg_div] using (hasDerivAt_neg r).div_const 4
    rw [heq, (((harg.exp).const_mul (4 * Real.pi)⁻¹).const_mul (-(1 / 4 : ℝ))).deriv]
    dsimp [ρ]; ring
  have hfun : lambOseenVorticity = fun y : Vec2 ↦ ρ (‖y‖ ^ 2) := by
    ext y; simp [lambOseenVorticity_apply, ρ]
  have hlap : Δ lambOseenVorticity ξ = (‖ξ‖ ^ 2 / 4 - 1) * lambOseenVorticity ξ := by
    rw [hfun, hρ.laplacian_comp_norm_sq ξ, hd1, hd2]
    have hdim : (Module.finrank ℝ Vec2 : ℝ) = 2 := by simp
    rw [hdim]; dsimp [ρ]; ring
  have hgrad : (1 / 2 : ℝ) * ⟪ξ, ∇ lambOseenVorticity ξ⟫_ℝ =
      -(‖ξ‖ ^ 2 / 4) * lambOseenVorticity ξ := by
    rw [gradient_lambOseenVorticity, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [fokkerPlanckDiv_apply, hlap, hgrad]
  norm_num; ring

/-- Linearized two-dimensional Euler advection operator around the Lamb–Oseen vortex:
`Λ f(ξ) = {Ψ₀, f}(ξ) + {Ψ[f], G}(ξ)`, where `Ψ[f] = planarLogPotential f`. -/
def eulerAdvectLambOseen (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  PaperLib.PlanarVorticity.planarPoisson lambOseenStream f ξ +
    PaperLib.PlanarVorticity.planarPoisson (PaperLib.PlanarVorticity.planarLogPotential f)
      lambOseenVorticity ξ

/-- Definitional unfolding lemma for `eulerAdvectLambOseen`. -/
theorem eulerAdvectLambOseen_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    eulerAdvectLambOseen f = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      PaperLib.PlanarVorticity.planarPoisson lambOseenStream f ξ +
        PaperLib.PlanarVorticity.planarPoisson (PaperLib.PlanarVorticity.planarLogPotential f)
          lambOseenVorticity ξ := by
  ext ξ; rw [eulerAdvectLambOseen]

/-- Pointwise evaluation formula for `eulerAdvectLambOseen`. -/
@[simp, grind =]
theorem eulerAdvectLambOseen_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    eulerAdvectLambOseen f ξ =
      PaperLib.PlanarVorticity.planarPoisson lambOseenStream f ξ +
        PaperLib.PlanarVorticity.planarPoisson (PaperLib.PlanarVorticity.planarLogPotential f)
          lambOseenVorticity ξ := by
  rw [eulerAdvectLambOseen]

private lemma exists_reflect_fixing (ξ : Vec2) :
    ∃ Q : Vec2 ≃ₗᵢ[ℝ] Vec2, Q ξ = ξ ∧ TauCeti.PDE.isometryDet2D Q = -1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact ⟨TauCeti.PDE.reflectAxis1ₗᵢ, map_zero _, TauCeti.PDE.isometryDet2D_reflectAxis1ₗᵢ⟩
  · let u : Vec2 := ‖ξ‖⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    set R := TauCeti.PDE.linearIsometryEquivOfUnit u hu
    let Q : Vec2 ≃ₗᵢ[ℝ] Vec2 := (R.symm.trans TauCeti.PDE.reflectAxis1ₗᵢ).trans R
    refine ⟨Q, ?_, ?_⟩
    · have hRu : R.symm u = EuclideanSpace.single (0 : Fin 2) 1 := by
        rw [LinearIsometryEquiv.symm_apply_eq]
        exact (TauCeti.PDE.linearIsometryEquivOfUnit_single_zero u hu).symm
      have href : TauCeti.PDE.reflectAxis1ₗᵢ (EuclideanSpace.single (0 : Fin 2) 1) =
          EuclideanSpace.single (0 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp
      have hQu : Q u = u := by
        simp only [Q, LinearIsometryEquiv.trans_apply, hRu, href]
        exact TauCeti.PDE.linearIsometryEquivOfUnit_single_zero u hu
      have hξu : ‖ξ‖ • u = ξ := smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ) ξ
      calc Q ξ = Q (‖ξ‖ • u) := by rw [hξu]
        _ = ‖ξ‖ • Q u := map_smul Q ‖ξ‖ u
        _ = ‖ξ‖ • u := by rw [hQu]
        _ = ξ := hξu
    · simp only [Q, TauCeti.PDE.isometryDet2D_trans, TauCeti.PDE.isometryDet2D_symm,
        TauCeti.PDE.isometryDet2D_reflectAxis1ₗᵢ]
      rw [TauCeti.PDE.isometryDet2D_linearIsometryEquivOfUnit]
      ring

private lemma planarPoisson_eq_zero_of_isometry_inv {f g : Vec2 → ℝ}
    (hf : ∀ Q : Vec2 ≃ₗᵢ[ℝ] Vec2, f ∘ Q = f)
    (hg : ∀ Q : Vec2 ≃ₗᵢ[ℝ] Vec2, g ∘ Q = g) (ξ : Vec2) :
    PaperLib.PlanarVorticity.planarPoisson f g ξ = 0 := by
  obtain ⟨Q, hQξ, hQdet⟩ := exists_reflect_fixing ξ
  have h := PaperLib.PlanarVorticity.planarPoisson_comp_linearIsometryEquiv Q f g ξ
  rw [hf Q, hg Q, hQξ, hQdet] at h
  linarith

/-- The self-similar Lamb–Oseen vorticity `G` is in the kernel of `eulerAdvectLambOseen`:
`Λ G(ξ) = 0` everywhere on `ℝ²` by radial symmetry. -/
theorem eulerAdvectLambOseen_lambOseenVorticity (ξ : EuclideanSpace ℝ (Fin 2)) :
    eulerAdvectLambOseen lambOseenVorticity ξ = 0 := by
  have hstream : ∀ Q : Vec2 ≃ₗᵢ[ℝ] Vec2, lambOseenStream ∘ Q = lambOseenStream :=
    fun Q ↦ funext fun x ↦ by simp [lambOseenStream_apply, Q.norm_map]
  have hvort : ∀ Q : Vec2 ≃ₗᵢ[ℝ] Vec2, lambOseenVorticity ∘ Q = lambOseenVorticity :=
    fun Q ↦ funext fun x ↦ by simp [lambOseenVorticity_apply, Q.norm_map]
  have hpot : ∀ Q : Vec2 ≃ₗᵢ[ℝ] Vec2,
      PaperLib.PlanarVorticity.planarLogPotential lambOseenVorticity ∘ Q =
        PaperLib.PlanarVorticity.planarLogPotential lambOseenVorticity := fun Q ↦ funext fun x ↦ by
    rw [Function.comp_apply, PaperLib.PlanarVorticity.planarLogPotential_apply,
      PaperLib.PlanarVorticity.planarLogPotential_apply]
    congr 1
    have hcomp := (Q.measurePreserving.integral_comp
      Q.toMeasurableEquiv.measurableEmbedding
      (fun y : Vec2 ↦ Real.log ‖Q x - y‖ * lambOseenVorticity y)).symm
    refine hcomp.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    change Real.log ‖Q x - Q y‖ * lambOseenVorticity (Q y) =
      Real.log ‖x - y‖ * lambOseenVorticity y
    rw [← map_sub Q x y, Q.norm_map, lambOseenVorticity_eq_of_norm_eq (Q.norm_map y)]
  rw [eulerAdvectLambOseen_apply,
    planarPoisson_eq_zero_of_isometry_inv hstream hvort ξ,
    planarPoisson_eq_zero_of_isometry_inv hpot hvort ξ, add_zero]

end SpacesAndOperators

/-! ### Part 4: Uniform Parameter-Dependent Asymptotic Classes -/

section UniformOrder

/-- Uniform asymptotic order class `𝒪_X(ε^k)`: a family `f δ t` satisfies
`‖f δ t‖ ≤ C * (eps δ t) ^ k` for `δ ∈ (0, δ₀)` and `t ∈ (0, Tadv δ * δ ^ (-σ)]`
for every `σ < 1`. -/
def IsUniformOrder {E : Type*} [NormedAddCommGroup E]
    (Tadv : ℝ → ℝ) (eps : ℝ → ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ → E) : Prop :=
  ∀ σ < (1 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Ioc (0 : ℝ) (Tadv δ * δ ^ (-σ)),
      ‖f δ t‖ ≤ C * (eps δ t) ^ k

/-- Definitional unfolding lemma for `IsUniformOrder`. -/
theorem IsUniformOrder_def {E : Type*} [NormedAddCommGroup E]
    (Tadv : ℝ → ℝ) (eps : ℝ → ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ → E) :
    IsUniformOrder Tadv eps k f ↔
      ∀ σ < (1 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Ioc (0 : ℝ) (Tadv δ * δ ^ (-σ)),
          ‖f δ t‖ ≤ C * (eps δ t) ^ k := Iff.rfl

/-- Characterization of `IsUniformOrder`. -/
@[simp, grind =]
theorem IsUniformOrder_iff {E : Type*} [NormedAddCommGroup E]
    (Tadv : ℝ → ℝ) (eps : ℝ → ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ → E) :
    IsUniformOrder Tadv eps k f ↔
      ∀ σ < (1 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ t ∈ Ioc (0 : ℝ) (Tadv δ * δ ^ (-σ)),
          ‖f δ t‖ ≤ C * (eps δ t) ^ k := Iff.rfl

/-- `IsUniformOrder` is closed under pointwise addition. -/
theorem isUniformOrder_add {E : Type*} [NormedAddCommGroup E]
    {Tadv : ℝ → ℝ} {eps : ℝ → ℝ → ℝ} {k : ℕ} {f g : ℝ → ℝ → E}
    (hf : IsUniformOrder Tadv eps k f) (hg : IsUniformOrder Tadv eps k g) :
    IsUniformOrder Tadv eps k (f + g) := by
  intro σ hσ
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hfbd⟩ := hf σ hσ
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hgbd⟩ := hg σ hσ
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ t ht ↦ ?_⟩
  have h1 := hfbd δ ⟨hδ.1, hδ.2.trans_le (min_le_left δ₁ δ₂)⟩ t ht
  have h2 := hgbd δ ⟨hδ.1, hδ.2.trans_le (min_le_right δ₁ δ₂)⟩ t ht
  calc ‖(f + g) δ t‖ = ‖f δ t + g δ t‖ := rfl
    _ ≤ ‖f δ t‖ + ‖g δ t‖ := norm_add_le _ _
    _ ≤ C₁ * (eps δ t) ^ k + C₂ * (eps δ t) ^ k := add_le_add h1 h2
    _ = (C₁ + C₂) * (eps δ t) ^ k := by ring

/-- `IsUniformOrder` is closed under scalar multiplication. -/
theorem isUniformOrder_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {Tadv : ℝ → ℝ} {eps : ℝ → ℝ → ℝ} {k : ℕ} {f : ℝ → ℝ → E}
    (hf : IsUniformOrder Tadv eps k f) :
    IsUniformOrder Tadv eps k (c • f) := by
  intro σ hσ
  obtain ⟨C, hC, δ₀, hδ₀, hfbd⟩ := hf σ hσ
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨C, hC, δ₀, hδ₀,
    fun δ hδ t ht ↦ by simpa using (norm_nonneg (f δ t)).trans (hfbd δ hδ t ht)⟩
  · refine ⟨|c| * C, mul_pos (abs_pos.mpr hc) hC, δ₀, hδ₀, fun δ hδ t ht ↦ ?_⟩
    calc ‖(c • f) δ t‖ = |c| * ‖f δ t‖ := by
          rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * (C * (eps δ t) ^ k) := mul_le_mul_of_nonneg_left (hfbd δ hδ t ht) (abs_nonneg c)
      _ = (|c| * C) * (eps δ t) ^ k := by ring

/-- Positive witness for `IsUniformOrder`: `f δ t = t * δ ^ (k + 1)` belongs to
`IsUniformOrder (fun _ ↦ 1) (fun δ _ ↦ δ) k` for every `k : ℕ`. -/
theorem isUniformOrder_pos_witness (k : ℕ) :
    IsUniformOrder (fun _ ↦ (1 : ℝ)) (fun δ _ ↦ δ) k (fun δ t ↦ t * δ ^ (k + 1)) := by
  intro σ hσ
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun δ hδ t ht ↦ ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have ht_le : t ≤ δ ^ (-σ) := by simpa using ht.2
  rw [Real.norm_of_nonneg (mul_nonneg ht.1.le (pow_nonneg hδ0.le _)), one_mul]
  calc t * δ ^ (k + 1)
      ≤ δ ^ (-σ) * δ ^ (k + 1) := mul_le_mul_of_nonneg_right ht_le (pow_nonneg hδ0.le _)
    _ = δ ^ (1 - σ) * δ ^ k := by
        rw [pow_succ', ← mul_assoc, ← Real.rpow_add_one hδ0.ne']; ring_nf
    _ ≤ 1 * δ ^ k :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_one hδ0.le hδ.2.le (by linarith))
          (pow_nonneg hδ0.le k)
    _ = δ ^ k := one_mul _

/-- Negative witness for `IsUniformOrder`: `f δ t = t * δ ^ k` does not belong to
`IsUniformOrder (fun _ ↦ 1) (fun δ _ ↦ δ) k` for any `k : ℕ`. -/
theorem not_isUniformOrder_neg_witness (k : ℕ) :
    ¬ IsUniformOrder (fun _ ↦ (1 : ℝ)) (fun δ _ ↦ δ) k (fun δ t ↦ t * δ ^ k) := by
  intro h
  obtain ⟨C, hC, δ₀, hδ₀, hbd⟩ := h (1 / 2 : ℝ) (by norm_num)
  let M : ℝ := max 1 (C + 1)
  have hM1 : 1 ≤ M := le_max_left 1 (C + 1)
  have hMC : C + 1 ≤ M := le_max_right 1 (C + 1)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let δ : ℝ := min (δ₀ / 2) (1 / (2 * M ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_le : δ ≤ 1 / (2 * M ^ 2) := min_le_right _ _
  let t : ℝ := δ ^ (-(1 / 2 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hδ_pos _
  have hineq := hbd δ ⟨hδ_pos, hδ_lt_δ₀⟩ t ⟨ht_pos, by simp [t]⟩
  rw [Real.norm_of_nonneg (mul_nonneg ht_pos.le (pow_nonneg hδ_pos.le k))] at hineq
  have ht_le_C : t ≤ C := le_of_mul_le_mul_right hineq (pow_pos hδ_pos k)
  have hinv : M ^ 2 ≤ δ⁻¹ := by
    have hmul := (le_div_iff₀' (by positivity : 0 < 2 * M ^ 2)).mp hδ_le
    have hmul' : M ^ 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith
    simpa [one_div] using hmul'
  have ht_sq : t ^ 2 = δ⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; norm_num
    exact Real.rpow_neg_one δ
  have hM_le_t : M ≤ t := by
    rw [← Real.sqrt_sq hM0.le, ← Real.sqrt_sq ht_pos.le, ht_sq]; exact Real.sqrt_le_sqrt hinv
  linarith

/-- Uniform smooth polynomial-growth asymptotic class `𝒪_{𝒮_*}(ε^M)`:
for each `ε > 0`, `g ε ∈ 𝒮_*(ℝ^N)`, and there exists `ε₀ > 0` such that `(ε, ξ) ↦ g ε ξ` is
smooth on `(0, ε₀) × ℝ^N` with
`‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ‖ ≤ C * (1 + ‖ξ‖)^k * ε^(M - m)`
for all `α : ℕ`, `m ≤ M`, `ε ∈ (0, ε₀)`, and `ξ ∈ ℝ^N`. -/
def IsUniformPolyOrder (N M : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ ε > (0 : ℝ), HasPolyGrowthDeriv N (g ε)) ∧
    ∃ ε₀ > (0 : ℝ),
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g p.1 p.2)
        (Ioo (0 : ℝ) ε₀ ×ˢ univ) ∧
      ∀ α : ℕ, ∀ m ≤ M, ∃ C > (0 : ℝ), ∃ k : ℕ,
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ξ : EuclideanSpace ℝ (Fin N),
          ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ‖ ≤
            C * (1 + ‖ξ‖) ^ k * ε ^ (M - m)

/-- Definitional unfolding lemma for `IsUniformPolyOrder`. -/
theorem IsUniformPolyOrder_def (N M : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsUniformPolyOrder N M g ↔
      (∀ ε > (0 : ℝ), HasPolyGrowthDeriv N (g ε)) ∧
        ∃ ε₀ > (0 : ℝ),
          ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g p.1 p.2)
            (Ioo (0 : ℝ) ε₀ ×ˢ univ) ∧
          ∀ α : ℕ, ∀ m ≤ M, ∃ C > (0 : ℝ), ∃ k : ℕ,
            ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ξ : EuclideanSpace ℝ (Fin N),
              ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ‖ ≤
                C * (1 + ‖ξ‖) ^ k * ε ^ (M - m) := Iff.rfl

/-- Characterization of `IsUniformPolyOrder`. -/
@[simp, grind =]
theorem IsUniformPolyOrder_iff (N M : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsUniformPolyOrder N M g ↔
      (∀ ε > (0 : ℝ), HasPolyGrowthDeriv N (g ε)) ∧
        ∃ ε₀ > (0 : ℝ),
          ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ g p.1 p.2)
            (Ioo (0 : ℝ) ε₀ ×ˢ univ) ∧
          ∀ α : ℕ, ∀ m ≤ M, ∃ C > (0 : ℝ), ∃ k : ℕ,
            ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ ξ : EuclideanSpace ℝ (Fin N),
              ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ‖ ≤
                C * (1 + ‖ξ‖) ^ k * ε ^ (M - m) := Iff.rfl

private noncomputable def timeDerivOp {N : ℕ} (H : ℝ × Euc N → ℝ) : ℝ × Euc N → ℝ :=
  fun p ↦ fderiv ℝ H p ((1 : ℝ), (0 : Euc N))

private lemma contDiffOn_iterate_timeDerivOp {N : ℕ} {U : Set (ℝ × Euc N)} (hU : IsOpen U)
    (m : ℕ) {H : ℝ × Euc N → ℝ} (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (timeDerivOp^[m] H) U := by
  induction m generalizing H with
  | zero => simpa using hH
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Euc N))).contDiff.comp_contDiffOn
      (hH.fderiv_of_isOpen hU le_rfl))

private lemma iteratedDeriv_eq_iterate_timeDerivOp {N : ℕ} {ε₀ : ℝ}
    {G : ℝ × Euc N → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioo (0 : ℝ) ε₀ ×ˢ univ))
    (m : ℕ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) ε₀) (y : Euc N) :
    iteratedDeriv m (fun s ↦ G (s, y)) ε = (timeDerivOp^[m] G) (ε, y) := by
  let U : Set (ℝ × Euc N) := Ioo (0 : ℝ) ε₀ ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  induction m generalizing ε with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : (fun s ↦ iteratedDeriv m (fun u ↦ G (u, y)) s) =ᶠ[𝓝 ε]
        fun s ↦ (timeDerivOp^[m] G) (s, y) :=
      eventually_nhds_iff.mpr ⟨Ioo 0 ε₀, fun _ hs ↦ ih hs, isOpen_Ioo, hε⟩
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (timeDerivOp^[m] G) (ε, y) :=
      ((contDiffOn_iterate_timeDerivOp hU m hG).contDiffAt
        (hU.mem_nhds ⟨hε, mem_univ y⟩)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Euc N)) ε :=
      (hasDerivAt_id ε).prodMk (hasDerivAt_const ε y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt ε hcurve).deriv

private lemma contDiff_slice_iteratedDeriv {N : ℕ} {ε₀ : ℝ}
    {g : ℝ → Euc N → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × Euc N ↦ g p.1 p.2) (Ioo (0 : ℝ) ε₀ ×ˢ univ))
    (m : ℕ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) ε₀) :
    ContDiff ℝ ∞ (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g s y) ε) := by
  have heq : (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g s y) ε) =
      fun y : Euc N ↦ (timeDerivOp^[m] (fun p : ℝ × Euc N ↦ g p.1 p.2)) (ε, y) :=
    funext fun y ↦ iteratedDeriv_eq_iterate_timeDerivOp hg m hε y
  rw [heq]
  refine (contDiffOn_iterate_timeDerivOp (isOpen_Ioo.prod isOpen_univ) m hg).comp_contDiff
    (contDiff_const.prodMk contDiff_id) fun y ↦ ?_
  exact ⟨hε, mem_univ y⟩

private lemma contDiffAt_time_slice {N : ℕ} {ε₀ : ℝ}
    {g : ℝ → Euc N → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × Euc N ↦ g p.1 p.2) (Ioo (0 : ℝ) ε₀ ×ˢ univ))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) ε₀) (y : Euc N) (m : ℕ) :
    ContDiffAt ℝ m (fun s ↦ g s y) ε := by
  have hmem : (ε, y) ∈ Ioo (0 : ℝ) ε₀ ×ˢ (univ : Set (Euc N)) := ⟨hε, mem_univ y⟩
  have hAt := hg.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
  exact (hAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp ε
    (contDiffAt_id.prodMk contDiffAt_const)

/-- `IsUniformPolyOrder N M` is closed under pointwise addition. -/
theorem isUniformPolyOrder_add {N M : ℕ} {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hg₁ : IsUniformPolyOrder N M g₁) (hg₂ : IsUniformPolyOrder N M g₂) :
    IsUniformPolyOrder N M (g₁ + g₂) := by
  refine ⟨fun ε hε ↦ (hg₁.1 ε hε).add (hg₂.1 ε hε), ?_⟩
  obtain ⟨ε₁, hε₁, hsm₁, hbd₁⟩ := hg₁.2
  obtain ⟨ε₂, hε₂, hsm₂, hbd₂⟩ := hg₂.2
  let ε₀ : ℝ := min ε₁ ε₂
  have hsm₁' := hsm₁.mono (prod_mono (Ioo_subset_Ioo_right (min_le_left ε₁ ε₂)) Subset.rfl)
  have hsm₂' := hsm₂.mono (prod_mono (Ioo_subset_Ioo_right (min_le_right ε₁ ε₂)) Subset.rfl)
  refine ⟨ε₀, lt_min hε₁ hε₂, hsm₁'.add hsm₂', fun α m hm ↦ ?_⟩
  obtain ⟨C₁, hC₁, k₁, h1⟩ := hbd₁ α m hm
  obtain ⟨C₂, hC₂, k₂, h2⟩ := hbd₂ α m hm
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max k₁ k₂, fun ε hε ξ ↦ ?_⟩
  have hslice_eq :
      (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ (g₁ + g₂) s y) ε) =
        (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g₁ s y) ε) +
          fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g₂ s y) ε := by
    ext y; exact iteratedDeriv_fun_add
      (contDiffAt_time_slice hsm₁' hε y m) (contDiffAt_time_slice hsm₂' hε y m)
  have hF₁ : ContDiffAt ℝ α (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g₁ s y) ε) ξ :=
    ((contDiff_slice_iteratedDeriv hsm₁' m hε).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hF₂ : ContDiffAt ℝ α (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g₂ s y) ε) ξ :=
    ((contDiff_slice_iteratedDeriv hsm₂' m hε).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [hslice_eq, iteratedFDeriv_add_apply hF₁ hF₂]
  have hnorm_ge : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hk₁ : (1 + ‖ξ‖) ^ k₁ ≤ (1 + ‖ξ‖) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hnorm_ge (le_max_left k₁ k₂)
  have hk₂ : (1 + ‖ξ‖) ^ k₂ ≤ (1 + ‖ξ‖) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hnorm_ge (le_max_right k₁ k₂)
  have hεpow : 0 ≤ ε ^ (M - m) := pow_nonneg hε.1.le _
  calc ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g₁ s y) ε) ξ +
          iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g₂ s y) ε) ξ‖
      ≤ ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g₁ s y) ε) ξ‖ +
          ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g₂ s y) ε) ξ‖ :=
        norm_add_le _ _
    _ ≤ C₁ * (1 + ‖ξ‖) ^ k₁ * ε ^ (M - m) + C₂ * (1 + ‖ξ‖) ^ k₂ * ε ^ (M - m) :=
        add_le_add (h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ ξ)
          (h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ ξ)
    _ ≤ C₁ * (1 + ‖ξ‖) ^ max k₁ k₂ * ε ^ (M - m) +
          C₂ * (1 + ‖ξ‖) ^ max k₁ k₂ * ε ^ (M - m) := by gcongr
    _ = (C₁ + C₂) * (1 + ‖ξ‖) ^ max k₁ k₂ * ε ^ (M - m) := by ring

/-- `IsUniformPolyOrder N M` is closed under scalar multiplication. -/
theorem isUniformPolyOrder_smul {N M : ℕ} (c : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hg : IsUniformPolyOrder N M g) :
    IsUniformPolyOrder N M (c • g) := by
  refine ⟨fun ε hε ↦ (hg.1 ε hε).smul c, ?_⟩
  obtain ⟨ε₀, hε₀, hsm, hbd⟩ := hg.2
  refine ⟨ε₀, hε₀, contDiffOn_const.mul hsm, fun α m hm ↦ ?_⟩
  obtain ⟨C, hC, k, h1⟩ := hbd α m hm
  have hslice_eq : ∀ ε : ℝ,
      (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ (c • g) s y) ε) =
        fun y : Euc N ↦ c * iteratedDeriv m (fun s ↦ g s y) ε := fun ε ↦ by
    ext y; exact iteratedDeriv_const_mul_field c (fun s ↦ g s y)
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, zero_lt_one, 0, fun ε hε ξ ↦ ?_⟩
    have hzero : (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ ((0 : ℝ) • g) s y) ε) = 0 := by
      ext y; rw [congrFun (hslice_eq ε) y]; simp
    rw [hzero]; simp [pow_nonneg hε.1.le]
  · refine ⟨|c| * C, mul_pos (abs_pos.mpr hc) hC, k, fun ε hε ξ ↦ ?_⟩
    have hF : ContDiffAt ℝ α (fun y : Euc N ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ :=
      ((contDiff_slice_iteratedDeriv hsm m hε).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hslice_eq ε]
    have hsmul := iteratedFDeriv_const_smul_apply' (a := c) hF
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖iteratedFDeriv ℝ α (fun y ↦ iteratedDeriv m (fun s ↦ g s y) ε) ξ‖
        ≤ |c| * (C * (1 + ‖ξ‖) ^ k * ε ^ (M - m)) :=
          mul_le_mul_of_nonneg_left (h1 ε hε ξ) (abs_nonneg c)
      _ = (|c| * C) * (1 + ‖ξ‖) ^ k * ε ^ (M - m) := by ring

/-- Positive witness for `IsUniformPolyOrder`: `g ε ξ = ε ^ M * (1 + ‖ξ‖ ^ 2)` belongs to
`IsUniformPolyOrder N M` for all `N, M : ℕ`. -/
theorem isUniformPolyOrder_pos_witness (N M : ℕ) :
    IsUniformPolyOrder N M
      (fun (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) ↦ ε ^ M * (1 + ‖ξ‖ ^ 2)) := by
  have hpoly : Function.HasTemperateGrowth (fun y : Euc N ↦ 1 + ‖y‖ ^ 2) := by fun_prop
  refine ⟨fun ε _ ↦ ?_, 1, zero_lt_one, ?_, fun α m hm ↦ ?_⟩
  · rw [hasPolyGrowthDeriv_iff_hasTemperateGrowth]; fun_prop
  · exact ((contDiff_fst.pow M).mul (contDiff_const.add (contDiff_snd.norm_sq ℝ))).contDiffOn
  · obtain ⟨k, C₀, hC₀⟩ := hpoly.2 α
    let d : ℝ := (M.descFactorial m : ℝ)
    let C : ℝ := (d + 1) * max C₀ 1
    refine ⟨C, by positivity, k, fun ε hε ξ ↦ ?_⟩
    have hslice :
        (fun y : Euc N ↦ iteratedDeriv m (fun s : ℝ ↦ s ^ M * (1 + ‖y‖ ^ 2)) ε) =
          fun y : Euc N ↦ (d * ε ^ (M - m)) • (1 + ‖y‖ ^ 2) := by
      ext y
      rw [iteratedDeriv_mul_const_field (fun s : ℝ ↦ s ^ M) (1 + ‖y‖ ^ 2), iteratedDeriv_pow M m]
      simp [d, smul_eq_mul]
    rw [hslice]
    have hF : ContDiffAt ℝ α (fun y : Euc N ↦ 1 + ‖y‖ ^ 2) ξ :=
      (hpoly.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply' hF, norm_smul, Real.norm_eq_abs]
    have hpow0 : 0 ≤ ε ^ (M - m) := pow_nonneg hε.1.le _
    have hcoef_nonneg : 0 ≤ d * ε ^ (M - m) := mul_nonneg (Nat.cast_nonneg _) hpow0
    rw [abs_of_nonneg hcoef_nonneg]
    have hC₀' : ‖iteratedFDeriv ℝ α (fun y : Euc N ↦ 1 + ‖y‖ ^ 2) ξ‖ ≤
        max C₀ 1 * (1 + ‖ξ‖) ^ k :=
      (hC₀ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity))
    calc d * ε ^ (M - m) * ‖iteratedFDeriv ℝ α (fun y ↦ 1 + ‖y‖ ^ 2) ξ‖
        ≤ d * ε ^ (M - m) * (max C₀ 1 * (1 + ‖ξ‖) ^ k) :=
          mul_le_mul_of_nonneg_left hC₀' hcoef_nonneg
      _ ≤ (d + 1) * ε ^ (M - m) * (max C₀ 1 * (1 + ‖ξ‖) ^ k) := by gcongr; linarith
      _ = C * (1 + ‖ξ‖) ^ k * ε ^ (M - m) := by dsimp [C]; ring

/-- Negative witness for `IsUniformPolyOrder`: `g ε ξ = ε⁻¹` does not belong to
`IsUniformPolyOrder N M` for any `N, M : ℕ`. -/
theorem not_isUniformPolyOrder_neg_witness (N M : ℕ) :
    ¬ IsUniformPolyOrder N M (fun (ε : ℝ) (_ : EuclideanSpace ℝ (Fin N)) ↦ ε⁻¹) := by
  rintro ⟨_, ε₀, hε₀, _, hbd⟩
  obtain ⟨C, hC, _, h1⟩ := hbd 0 0 (Nat.zero_le M)
  let ε : ℝ := min (ε₀ / 2) (1 / (C + 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le : ε ≤ 1 / (C + 2) := min_le_right _ _
  have hε_lt_one : ε < 1 := hε_le.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hineq := h1 ε ⟨hε_pos, hε_lt⟩ 0
  simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero, norm_zero, add_zero, one_pow,
    mul_one, Nat.sub_zero, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at hineq
  have hC1 : C * ε ^ M ≤ C := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le hε_lt_one.le) hC.le
  have hinv : C + 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε_pos]; simpa [one_div] using hε_le
  linarith

/-- Uniform rapid-Gaussian-decay asymptotic class `𝒪_𝒵(ε^M)`: `f ε ξ` belongs to
`IsUniformRapidOrder N M` iff `(ε, ξ) ↦ gaussianInvWeight N ξ * f ε ξ` belongs to
`IsUniformPolyOrder N M`. -/
def IsUniformRapidOrder (N M : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsUniformPolyOrder N M (fun ε ξ ↦ gaussianInvWeight N ξ * f ε ξ)

/-- Definitional unfolding lemma for `IsUniformRapidOrder`. -/
theorem IsUniformRapidOrder_def (N M : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsUniformRapidOrder N M f ↔
      IsUniformPolyOrder N M (fun ε ξ ↦ gaussianInvWeight N ξ * f ε ξ) := Iff.rfl

/-- Characterization of `IsUniformRapidOrder`. -/
@[simp, grind =]
theorem IsUniformRapidOrder_iff (N M : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsUniformRapidOrder N M f ↔
      IsUniformPolyOrder N M (fun ε ξ ↦ gaussianInvWeight N ξ * f ε ξ) := Iff.rfl

/-- `IsUniformRapidOrder N M` is closed under pointwise addition. -/
theorem isUniformRapidOrder_add {N M : ℕ} {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf₁ : IsUniformRapidOrder N M f₁) (hf₂ : IsUniformRapidOrder N M f₂) :
    IsUniformRapidOrder N M (f₁ + f₂) := by
  rw [IsUniformRapidOrder_iff] at hf₁ hf₂ ⊢
  have hfun : (fun ε ξ ↦ gaussianInvWeight N ξ * (f₁ + f₂) ε ξ) =
      (fun ε ξ ↦ gaussianInvWeight N ξ * f₁ ε ξ) +
        fun ε ξ ↦ gaussianInvWeight N ξ * f₂ ε ξ := by ext ε ξ; simp [mul_add]
  rw [hfun]; exact isUniformPolyOrder_add hf₁ hf₂

/-- `IsUniformRapidOrder N M` is closed under scalar multiplication. -/
theorem isUniformRapidOrder_smul {N M : ℕ} (c : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsUniformRapidOrder N M f) :
    IsUniformRapidOrder N M (c • f) := by
  rw [IsUniformRapidOrder_iff] at hf ⊢
  have hfun : (fun ε ξ ↦ gaussianInvWeight N ξ * (c • f) ε ξ) =
      c • fun ε ξ ↦ gaussianInvWeight N ξ * f ε ξ := by ext ε ξ; simp [mul_left_comm]
  rw [hfun]; exact isUniformPolyOrder_smul c hf

private lemma gaussianInvWeight_mul_exp_neg (N : ℕ) (ξ : Euc N) :
    gaussianInvWeight N ξ * Real.exp (-‖ξ‖ ^ 2 / 4) = 1 := by
  rw [gaussianInvWeight_apply, ← Real.exp_add]
  have h0 : ‖ξ‖ ^ 2 / 4 + -‖ξ‖ ^ 2 / 4 = 0 := by ring
  rw [h0, Real.exp_zero]

/-- Positive witness for `IsUniformRapidOrder`:
`f ε ξ = ε ^ M * (1 + ‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2 / 4)` belongs to `IsUniformRapidOrder N M`
for all `N, M : ℕ`. -/
theorem isUniformRapidOrder_pos_witness (N M : ℕ) :
    IsUniformRapidOrder N M
      (fun (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) ↦
        ε ^ M * (1 + ‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2 / 4)) := by
  rw [IsUniformRapidOrder_iff]
  have hfun :
      (fun (ε : ℝ) (ξ : Euc N) ↦
        gaussianInvWeight N ξ * (ε ^ M * (1 + ‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2 / 4))) =
      fun (ε : ℝ) (ξ : Euc N) ↦ ε ^ M * (1 + ‖ξ‖ ^ 2) := by
    ext ε ξ
    calc gaussianInvWeight N ξ * (ε ^ M * (1 + ‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2 / 4))
        = (ε ^ M * (1 + ‖ξ‖ ^ 2)) * (gaussianInvWeight N ξ * Real.exp (-‖ξ‖ ^ 2 / 4)) := by ring
      _ = ε ^ M * (1 + ‖ξ‖ ^ 2) := by rw [gaussianInvWeight_mul_exp_neg, mul_one]
  rw [hfun]; exact isUniformPolyOrder_pos_witness N M

/-- Negative witness for `IsUniformRapidOrder`: `f ε ξ = ε⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 4)` belongs
to `𝒵(ℝ^N)` for each `ε > 0` yet fails `IsUniformRapidOrder N M` for all `N, M : ℕ`. -/
theorem not_isUniformRapidOrder_neg_witness (N M : ℕ) :
    ¬ IsUniformRapidOrder N M
      (fun (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) ↦ ε⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 4)) := by
  rw [IsUniformRapidOrder_iff]
  have hfun :
      (fun (ε : ℝ) (ξ : Euc N) ↦
        gaussianInvWeight N ξ * (ε⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 4))) =
      fun (ε : ℝ) (_ : Euc N) ↦ ε⁻¹ := by
    ext ε ξ
    calc gaussianInvWeight N ξ * (ε⁻¹ * Real.exp (-‖ξ‖ ^ 2 / 4))
        = ε⁻¹ * (gaussianInvWeight N ξ * Real.exp (-‖ξ‖ ^ 2 / 4)) := by ring
      _ = ε⁻¹ := by rw [gaussianInvWeight_mul_exp_neg, mul_one]
  rw [hfun]; exact not_isUniformPolyOrder_neg_witness N M

end UniformOrder

end LambOseenVortex

end
