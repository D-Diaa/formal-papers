/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.SubRiemannian.FrameMetric
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count

/-!
# Score-Function Gradients, Gibbs Expectations, and Pseudoinverse Quadratic Gradients

Score-function (log-derivative) differentiation formulas for parametric Bochner integrals,
Gibbs–Boltzmann exponential families, and Moore–Penrose pseudoinverse quadratic objectives:

- `MeasureTheory.hasFDerivAt_integral_mul_density`,
  `MeasureTheory.hasFDerivAt_integral_mul_density_fderiv`,
  `MeasureTheory.gradient_integral_mul_density`: Fréchet derivative and Hilbert-space gradient of
  `θ ↦ ∫ x, g θ x * ρ θ x ∂μ` via dominated differentiation and Riesz duality commutation.
- `MeasureTheory.hasFDerivAt_gibbsPartition`, `MeasureTheory.hasFDerivAt_log_gibbsDensity`,
  `MeasureTheory.gradient_log_gibbsDensity`, `MeasureTheory.gradient_gibbsExpectation`:
  covariance-form score gradients for Gibbs–Boltzmann densities `exp (-β * V θ x) / Z θ`.
- `MeasureTheory.norm_pinv_mulVec_sq_eq_dotProduct`,
  `MeasureTheory.normSq_toLp_pinv_mulVec_eq_dotProduct`,
  `MeasureTheory.hasFDerivAt_half_sq_norm_pinv_sub`,
  `MeasureTheory.gradient_half_sq_norm_pinv_sub`,
  `MeasureTheory.gradient_half_sq_norm_pinv_sub_apply`: pseudoinverse quadratic identity and
  Euclidean gradient of `θ ↦ (1 / 2) * ‖σ⁺ (b - f θ)‖₂²`.
- `MeasureTheory.exists_scoreFunctionGradient_witness`: non-degenerate finite witness.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Score-Function Differentiation Under the Integral -/

section ScoreFunctionIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Score-function Fréchet differentiation under the integral**: under dominated
differentiation hypotheses for `g` and `ρ` on `s ∈ 𝓝 θ₀` and `μ`-a.e. positivity `0 < ρ θ₀ x`,
`θ ↦ ∫ x, g θ x * ρ θ x ∂μ` has Fréchet derivative
`∫ x, ρ θ₀ x • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ + g' θ₀ x) ∂μ` at `θ₀`. -/
theorem hasFDerivAt_integral_mul_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) {g ρ : E → α → ℝ} {g' ρ' : E → α → E →L[ℝ] ℝ}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * ρ θ x) μ)
    (h_int : Integrable (fun x ↦ g θ₀ x * ρ θ₀ x) μ)
    (h_deriv_meas : AEStronglyMeasurable (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖g θ x • ρ' θ x + ρ θ x • g' θ x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ g t x) (g' θ x) θ ∧ HasFDerivAt (fun t ↦ ρ t x) (ρ' θ x) θ)
    (h_pos : ∀ᵐ x ∂μ, 0 < ρ θ₀ x) :
    HasFDerivAt (fun θ ↦ ∫ x, g θ x * ρ θ x ∂μ)
      (∫ x, (ρ θ₀ x) • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ + g' θ₀ x) ∂μ)
      θ₀ := by
  have h_prod_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ g t x * ρ t x) (g θ x • ρ' θ x + ρ θ x • g' θ x) θ :=
    h_diff.mono fun _ hx θ hθ ↦ (hx θ hθ).1.mul (hx θ hθ).2
  have h_int_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs h_meas h_int h_deriv_meas
    h_bound h_bound_int h_prod_diff
  have h_eq : (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) =ᵐ[μ]
      (fun x ↦ (ρ θ₀ x) • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ + g' θ₀ x)) := by
    have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
    filter_upwards [h_diff, h_pos] with x hx hpos
    rw [((hx θ₀ hθ₀).2.log hpos.ne').fderiv, smul_add, smul_smul, smul_smul, mul_assoc,
      mul_comm (g θ₀ x), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, add_comm]
  rwa [integral_congr_ae h_eq] at h_int_deriv

/-- Variant of `MeasureTheory.hasFDerivAt_integral_mul_density` whose conclusion uses
`fderiv ℝ (fun t ↦ g t x) θ₀` directly in place of `g' θ₀ x`. -/
theorem hasFDerivAt_integral_mul_density_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) {g ρ : E → α → ℝ}
    {g' ρ' : E → α → E →L[ℝ] ℝ}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * ρ θ x) μ)
    (h_int : Integrable (fun x ↦ g θ₀ x * ρ θ₀ x) μ)
    (h_deriv_meas : AEStronglyMeasurable (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖g θ x • ρ' θ x + ρ θ x • g' θ x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ g t x) (g' θ x) θ ∧ HasFDerivAt (fun t ↦ ρ t x) (ρ' θ x) θ)
    (h_pos : ∀ᵐ x ∂μ, 0 < ρ θ₀ x) :
    HasFDerivAt (fun θ ↦ ∫ x, g θ x * ρ θ x ∂μ)
      (∫ x, (ρ θ₀ x) • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ +
        fderiv ℝ (fun t ↦ g t x) θ₀) ∂μ) θ₀ := by
  have h := hasFDerivAt_integral_mul_density hs h_meas h_int h_deriv_meas h_bound_int h_bound
    h_diff h_pos
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have h_eq :
      (fun x ↦ (ρ θ₀ x) • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ + g' θ₀ x)) =ᵐ[μ]
        (fun x ↦ (ρ θ₀ x) • (g θ₀ x • fderiv ℝ (fun t ↦ Real.log (ρ t x)) θ₀ +
          fderiv ℝ (fun t ↦ g t x) θ₀)) :=
    h_diff.mono fun x hx ↦ by dsimp only; rw [(hx θ₀ hθ₀).1.fderiv]
  rwa [integral_congr_ae h_eq] at h

/-- **Score-function gradient identity**: in any real Hilbert space `E` (including
`EuclideanSpace ℝ (Fin d)`), under dominated differentiation of `g` and `ρ` on `s ∈ 𝓝 θ₀` and
`μ`-a.e. positivity `0 < ρ θ₀ x`,
`∇ (fun θ ↦ ∫ x, g θ x * ρ θ x ∂μ) θ₀ =
  ∫ x, ρ θ₀ x • (g θ₀ x • ∇ (fun t ↦ Real.log (ρ t x)) θ₀ + ∇ (fun t ↦ g t x) θ₀) ∂μ`. -/
theorem gradient_integral_mul_density {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    {g ρ : E → α → ℝ} {g' ρ' : E → α → E →L[ℝ] ℝ}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * ρ θ x) μ)
    (h_int : Integrable (fun x ↦ g θ₀ x * ρ θ₀ x) μ)
    (h_deriv_meas : AEStronglyMeasurable (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖g θ x • ρ' θ x + ρ θ x • g' θ x‖ ≤ bound x)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ g t x) (g' θ x) θ ∧ HasFDerivAt (fun t ↦ ρ t x) (ρ' θ x) θ)
    (h_pos : ∀ᵐ x ∂μ, 0 < ρ θ₀ x) :
    gradient (fun θ ↦ ∫ x, g θ x * ρ θ x ∂μ) θ₀ =
      ∫ x, (ρ θ₀ x) • (g θ₀ x • gradient (fun t ↦ Real.log (ρ t x)) θ₀ +
        gradient (fun t ↦ g t x) θ₀) ∂μ := by
  have h_fderiv := hasFDerivAt_integral_mul_density_fderiv hs h_meas h_int h_deriv_meas h_bound_int
    h_bound h_diff h_pos
  rw [h_fderiv.hasGradientAt.gradient]
  let dualInv : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  change dualInv _ = _
  rw [← dualInv.integral_comp_comm (μ := μ)]
  congr 1; ext x
  simp only [dualInv, LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul, map_add]; rfl

end ScoreFunctionIntegral

/-! ### 2. Gibbs–Boltzmann Partition Functions and Log-Density Gradients -/

section GibbsBoltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Differentiation under the integral for the Gibbs–Boltzmann partition function
`Z θ = ∫ y, Real.exp (-β * V θ y) ∂μ`. -/
theorem hasFDerivAt_gibbsPartition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) (β : ℝ) {V : E → α → ℝ}
    {V' : E → α → E →L[ℝ] ℝ}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ)
    (h_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) μ)
    (h_deriv_meas : AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ) :
    HasFDerivAt (fun θ ↦ ∫ y, Real.exp (-β * V θ y) ∂μ)
      (∫ y, (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y ∂μ) θ₀ := by
  have h_exp_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ Real.exp (-β * V t y))
        ((-β * Real.exp (-β * V θ y)) • V' θ y) θ := by
    filter_upwards [h_diff] with y hy θ hθ
    have h1 := ((hy θ hθ).const_mul (-β)).exp
    rwa [smul_smul, mul_comm (Real.exp (-β * V θ y)) (-β)] at h1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs h_meas h_int h_deriv_meas
    h_bound h_bound_int h_exp_diff

private lemma integrable_gibbs_exp_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) (β : ℝ) {V : E → α → ℝ}
    {V' : E → α → E →L[ℝ] ℝ}
    (h_deriv_meas : AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ bound y) :
    Integrable (fun y ↦ (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) μ :=
  h_bound_int.mono' h_deriv_meas (h_bound.mono fun _ hy ↦ hy θ₀ (mem_of_mem_nhds hs))

/-- Fréchet derivative of the log Gibbs–Boltzmann density
`t ↦ Real.log (Real.exp (-β * V t x) / ∫ y, Real.exp (-β * V t y) ∂μ)` at `θ₀`. -/
theorem hasFDerivAt_log_gibbsDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) (β : ℝ) {V : E → α → ℝ}
    {V' : E → α → E →L[ℝ] ℝ} (x : α)
    (hx : HasFDerivAt (fun t ↦ V t x) (V' θ₀ x) θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ)
    (h_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) μ)
    (h_deriv_meas : AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : (∫ y, Real.exp (-β * V θ₀ y) ∂μ) ≠ 0) :
    HasFDerivAt
      (fun t ↦ Real.log (Real.exp (-β * V t x) / ∫ y, Real.exp (-β * V t y) ∂μ))
      ((-β) • (V' θ₀ x -
        ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) • V' θ₀ y ∂μ))
      θ₀ := by
  let Z : E → ℝ := fun θ ↦ ∫ y, Real.exp (-β * V θ y) ∂μ
  let Z' : E →L[ℝ] ℝ := ∫ y, (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y ∂μ
  have hZ : HasFDerivAt Z Z' θ₀ :=
    hasFDerivAt_gibbsPartition hs β h_meas h_int h_deriv_meas h_bound_int h_bound h_diff
  have h_sub : HasFDerivAt (fun t ↦ -β * V t x - Real.log (Z t))
      ((-β) • V' θ₀ x - (Z θ₀)⁻¹ • Z') θ₀ := (hx.const_mul (-β)).sub (hZ.log hZ₀)
  have h_ev : (fun t ↦ Real.log (Real.exp (-β * V t x) / Z t)) =ᶠ[𝓝 θ₀]
      (fun t ↦ -β * V t x - Real.log (Z t)) := by
    filter_upwards [hZ.continuousAt.eventually_ne hZ₀] with t ht
    rw [Real.log_div (Real.exp_ne_zero _) ht, Real.log_exp]
  have h_smul : (Z θ₀)⁻¹ • Z' =
      (-β) • ∫ y, (Real.exp (-β * V θ₀ y) / Z θ₀) • V' θ₀ y ∂μ := by
    dsimp [Z']; rw [← integral_smul, ← integral_smul]; congr 1; funext y
    rw [smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
  rw [h_smul, ← smul_sub] at h_sub
  exact h_sub.congr_of_eventuallyEq h_ev

/-- **Gibbs–Boltzmann log-density gradient**: in any real Hilbert space `E`,
`∇ (fun t ↦ Real.log (Real.exp (-β * V t x) / Z t)) θ₀` equals
`(-β) • (∇ (fun t ↦ V t x) θ₀ - ∫ y, (Real.exp (-β * V θ₀ y) / Z θ₀) • ∇ (fun t ↦ V t y) θ₀)`. -/
theorem gradient_log_gibbsDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) (β : ℝ) {V : E → α → ℝ}
    {V' : E → α → E →L[ℝ] ℝ} (x : α)
    (hx : DifferentiableAt ℝ (fun t ↦ V t x) θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ)
    (h_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) μ)
    (h_deriv_meas : AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) μ)
    {bound : α → ℝ} (h_bound_int : Integrable bound μ)
    (h_bound : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : (∫ y, Real.exp (-β * V θ₀ y) ∂μ) ≠ 0) :
    gradient (fun t ↦ Real.log (Real.exp (-β * V t x) / ∫ y, Real.exp (-β * V t y) ∂μ)) θ₀ =
      (-β) • (gradient (fun t ↦ V t x) θ₀ -
        ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) •
          gradient (fun t ↦ V t y) θ₀ ∂μ) := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have h_log : HasFDerivAt
      (fun t ↦ Real.log (Real.exp (-β * V t x) / ∫ y, Real.exp (-β * V t y) ∂μ))
      ((-β) • (fderiv ℝ (fun t ↦ V t x) θ₀ -
        ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) • V' θ₀ y ∂μ)) θ₀ := by
    let Z : E → ℝ := fun θ ↦ ∫ y, Real.exp (-β * V θ y) ∂μ
    let Z' : E →L[ℝ] ℝ := ∫ y, (-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y ∂μ
    have hZ := hasFDerivAt_gibbsPartition hs β h_meas h_int h_deriv_meas h_bound_int h_bound h_diff
    have h_sub := (hx.hasFDerivAt.const_mul (-β)).sub (hZ.log hZ₀)
    have h_ev : (fun t ↦ Real.log (Real.exp (-β * V t x) / Z t)) =ᶠ[𝓝 θ₀]
        (fun t ↦ -β * V t x - Real.log (Z t)) := by
      filter_upwards [hZ.continuousAt.eventually_ne hZ₀] with t ht
      rw [Real.log_div (Real.exp_ne_zero _) ht, Real.log_exp]
    have h_smul : (Z θ₀)⁻¹ • Z' =
        (-β) • ∫ y, (Real.exp (-β * V θ₀ y) / Z θ₀) • V' θ₀ y ∂μ := by
      dsimp [Z']; rw [← integral_smul, ← integral_smul]; congr 1; funext y
      rw [smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
    rw [h_smul, ← smul_sub] at h_sub
    exact h_sub.congr_of_eventuallyEq h_ev
  rw [h_log.hasGradientAt.gradient]
  let dualInv : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  change dualInv _ = _
  rw [map_smul, map_sub, ← dualInv.integral_comp_comm (μ := μ)]
  congr 2
  refine integral_congr_ae (h_diff.mono fun y hy ↦ ?_)
  dsimp only
  rw [map_smul, ← (hy θ₀ hθ₀).fderiv]; rfl

/-- **Gibbs–Boltzmann expectation gradient**: combining
`MeasureTheory.gradient_integral_mul_density` and `MeasureTheory.gradient_log_gibbsDensity`,
`∇ (fun θ ↦ ∫ x, g θ x * (exp (-β * V θ x) / Z θ) ∂μ) θ₀ =
  ∫ x, (exp (-β * V θ₀ x) / Z θ₀) • (∇ g(θ₀, x) - (β * g θ₀ x) • (∇ V(θ₀, x) - E_ρ[∇ V])) ∂μ`. -/
theorem gradient_gibbsExpectation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀) (β : ℝ) {g V : E → α → ℝ}
    {g' V' : E → α → E →L[ℝ] ℝ}
    (h_g_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * Real.exp (-β * V θ x)) μ)
    (h_g_deriv_meas : AEStronglyMeasurable (fun x ↦
      g θ₀ x • ((-β * Real.exp (-β * V θ₀ x)) • V' θ₀ x) +
        Real.exp (-β * V θ₀ x) • g' θ₀ x) μ)
    {boundG₀ boundG₁ : α → ℝ} (h_boundG₀_int : Integrable boundG₀ μ)
    (h_boundG₁_int : Integrable boundG₁ μ)
    (h_boundG₀ : ∀ᵐ x ∂μ, ∀ θ ∈ s, |g θ x * Real.exp (-β * V θ x)| ≤ boundG₀ x)
    (h_boundG₁ : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      ‖g θ x • ((-β * Real.exp (-β * V θ x)) • V' θ x) +
        Real.exp (-β * V θ x) • g' θ x‖ ≤ boundG₁ x)
    (h_g_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ g t x) (g' θ x) θ)
    (h_V_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ)
    (h_V_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) μ)
    (h_V'_meas : ∀ θ ∈ s, AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) μ)
    {boundV : α → ℝ} (h_boundV_int : Integrable boundV μ)
    (h_boundV : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y)
    (h_V_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : 0 < ∫ y, Real.exp (-β * V θ₀ y) ∂μ) :
    gradient (fun θ ↦ ∫ x, g θ x * (Real.exp (-β * V θ x) /
        ∫ y, Real.exp (-β * V θ y) ∂μ) ∂μ) θ₀ =
      ∫ x, (Real.exp (-β * V θ₀ x) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) •
        (gradient (fun t ↦ g t x) θ₀ - (β * g θ₀ x) •
          (gradient (fun t ↦ V t x) θ₀ -
            ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) •
              gradient (fun t ↦ V t y) θ₀ ∂μ)) ∂μ := by
  let Z : E → ℝ := fun θ ↦ ∫ y, Real.exp (-β * V θ y) ∂μ
  let Z' : E → E →L[ℝ] ℝ := fun θ ↦ ∫ y, (-β * Real.exp (-β * V θ y)) • V' θ y ∂μ
  let ρ : E → α → ℝ := fun θ x ↦ Real.exp (-β * V θ x) / Z θ
  let ρ' : E → α → E →L[ℝ] ℝ := fun θ x ↦
    (Z θ)⁻¹ • ((-β * Real.exp (-β * V θ x)) • V' θ x) -
      (Real.exp (-β * V θ x) / Z θ ^ 2) • Z' θ
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hZ_cont : ContinuousAt Z θ₀ :=
    (hasFDerivAt_gibbsPartition hs β h_V_meas h_V_int (h_V'_meas θ₀ hθ₀)
      h_boundV_int h_boundV h_V_diff).continuousAt
  obtain ⟨r, hr_pos, hr_sub, hr_gmeas, hr_Vmeas, hr_Zpos⟩ :
      ∃ r > 0, ball θ₀ r ⊆ s ∧
        (∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun x ↦ g θ x * Real.exp (-β * V θ x)) μ) ∧
        (∀ θ ∈ ball θ₀ r, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ) ∧
        (∀ θ ∈ ball θ₀ r, Z θ₀ / 2 ≤ Z θ) := by
    have h_all := Filter.inter_mem hs
      (h_g_meas.and (h_V_meas.and (hZ_cont.eventually (Ici_mem_nhds (half_lt_self hZ₀)))))
    rcases Metric.mem_nhds_iff.1 h_all with ⟨r, hr_pos, hr⟩
    exact ⟨r, hr_pos, fun θ hθ ↦ (hr hθ).1, fun θ hθ ↦ (hr hθ).2.1,
      fun θ hθ ↦ (hr hθ).2.2.1, fun θ hθ ↦ (hr hθ).2.2.2⟩
  have h_ball_nhds : ball θ₀ r ∈ 𝓝 θ₀ := ball_mem_nhds θ₀ hr_pos
  have h_Z_int_ball : ∀ θ ∈ ball θ₀ r, Integrable (fun y ↦ Real.exp (-β * V θ y)) μ := by
    intro θ hθ
    have h_lip : ∀ᵐ y ∂μ, LipschitzOnWith (Real.nnabs (boundV y))
        (fun t ↦ Real.exp (-β * V t y)) (ball θ₀ r) := by
      filter_upwards [h_V_diff, h_boundV] with y hy_diff hy_bound
      refine (convex_ball θ₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun t ht ↦ (((hy_diff t (hr_sub ht)).const_mul (-β)).exp).hasFDerivWithinAt)
        fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, smul_smul, mul_comm]
      exact (hy_bound t (hr_sub ht)).trans (le_abs_self _)
    refine (h_V_int.norm.add (h_boundV_int.norm.mul_const ‖θ - θ₀‖)).mono' (hr_Vmeas θ hθ) ?_
    filter_upwards [h_lip] with y hy
    calc ‖Real.exp (-β * V θ y)‖
        ≤ ‖Real.exp (-β * V θ₀ y)‖ + ‖Real.exp (-β * V θ y) - Real.exp (-β * V θ₀ y)‖ :=
          norm_le_insert' _ _
      _ ≤ ‖Real.exp (-β * V θ₀ y)‖ + ‖boundV y‖ * ‖θ - θ₀‖ := by
          gcongr; simpa [Real.norm_eq_abs] using hy.norm_sub_le hθ (mem_ball_self hr_pos)
  have h_Z_diff : ∀ θ ∈ ball θ₀ r, HasFDerivAt Z (Z' θ) θ := fun θ hθ ↦
    hasFDerivAt_gibbsPartition (isOpen_ball.mem_nhds hθ) β
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hθ) hr_Vmeas) (h_Z_int_ball θ hθ)
      (h_V'_meas θ (hr_sub hθ)) h_boundV_int (h_boundV.mono fun _ hy t ht ↦ hy t (hr_sub ht))
      (h_V_diff.mono fun _ hy t ht ↦ hy t (hr_sub ht))
  have h_rho_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * ρ θ x) μ := by
    filter_upwards [h_g_meas] with θ hθ
    have h_eq : (fun x ↦ g θ x * ρ θ x) = fun x ↦ (Z θ)⁻¹ * (g θ x * Real.exp (-β * V θ x)) := by
      ext x; simp [ρ, div_eq_mul_inv, mul_comm, mul_assoc]
    rw [h_eq]; exact hθ.const_mul _
  have h_rho_int : Integrable (fun x ↦ g θ₀ x * ρ θ₀ x) μ := by
    have h_eq : (fun x ↦ g θ₀ x * ρ θ₀ x) =
        fun x ↦ (Z θ₀)⁻¹ * (g θ₀ x * Real.exp (-β * V θ₀ x)) := by
      ext x; simp [ρ, div_eq_mul_inv, mul_comm, mul_assoc]
    rw [h_eq]
    exact (h_boundG₀_int.mono' (hr_gmeas θ₀ (mem_ball_self hr_pos))
      (h_boundG₀.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx θ₀ hθ₀)).const_mul _
  have h_deriv_eq (θ : E) (x : α) :
      g θ x • ρ' θ x + ρ θ x • g' θ x =
        (Z θ)⁻¹ • (g θ x • ((-β * Real.exp (-β * V θ x)) • V' θ x) +
          Real.exp (-β * V θ x) • g' θ x) -
        ((g θ x * Real.exp (-β * V θ x)) / Z θ ^ 2) • Z' θ := by
    dsimp [ρ, ρ']; ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have h_deriv_meas :
      AEStronglyMeasurable (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) μ := by
    have h_eq : (fun x ↦ g θ₀ x • ρ' θ₀ x + ρ θ₀ x • g' θ₀ x) =
        ((Z θ₀)⁻¹ • fun x ↦ g θ₀ x • ((-β * Real.exp (-β * V θ₀ x)) • V' θ₀ x) +
          Real.exp (-β * V θ₀ x) • g' θ₀ x) -
        (fun x ↦ ((g θ₀ x * Real.exp (-β * V θ₀ x)) / Z θ₀ ^ 2) • Z' θ₀) := by
      funext x; exact h_deriv_eq θ₀ x
    rw [h_eq]
    have hg_div : AEStronglyMeasurable
        (fun x ↦ (g θ₀ x * Real.exp (-β * V θ₀ x)) / Z θ₀ ^ 2) μ := by
      simpa only [div_eq_mul_inv, mul_comm] using
        (hr_gmeas θ₀ (mem_ball_self hr_pos)).const_mul (Z θ₀ ^ 2)⁻¹
    exact (h_g_deriv_meas.const_smul (Z θ₀)⁻¹).sub (hg_div.smul_const (Z' θ₀))
  let bound : α → ℝ := fun x ↦
    (Z θ₀ / 2)⁻¹ * boundG₁ x + (boundG₀ x / (Z θ₀ / 2) ^ 2) * ∫ y, ‖boundV y‖ ∂μ
  have h_bound_int : Integrable bound μ :=
    (h_boundG₁_int.const_mul _).add ((h_boundG₀_int.div_const _).mul_const _)
  have h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ ball θ₀ r, ‖g θ x • ρ' θ x + ρ θ x • g' θ x‖ ≤ bound x := by
    have hZ'_le : ∀ θ ∈ ball θ₀ r, ‖Z' θ‖ ≤ ∫ y, ‖boundV y‖ ∂μ := fun θ hθ ↦
      (norm_integral_le_integral_norm _).trans (integral_mono_ae
        ((integrable_gibbs_exp_fderiv (isOpen_ball.mem_nhds hθ) β (h_V'_meas θ (hr_sub hθ))
          h_boundV_int (h_boundV.mono fun _ hy t ht ↦ hy t (hr_sub ht))).norm)
        h_boundV_int.norm (h_boundV.mono fun _ hy ↦ (hy θ (hr_sub hθ)).trans (le_abs_self _)))
    filter_upwards [h_boundG₀, h_boundG₁] with x hx₀ hx₁ θ hθ
    have hZ_half : 0 < Z θ₀ / 2 := half_pos hZ₀
    have hZθ : 0 < Z θ := hZ_half.trans_le (hr_Zpos θ hθ)
    rw [h_deriv_eq θ x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZθ.le),
      Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (Z θ))]
    exact add_le_add
      (mul_le_mul (inv_anti₀ hZ_half (hr_Zpos θ hθ)) (hx₁ θ (hr_sub hθ))
        (norm_nonneg _) (inv_nonneg.mpr hZ_half.le))
      (mul_le_mul (div_le_div₀ ((abs_nonneg _).trans (hx₀ θ (hr_sub hθ)))
        (hx₀ θ (hr_sub hθ)) (sq_pos_of_pos hZ_half) (pow_le_pow_left₀ hZ_half.le (hr_Zpos θ hθ) 2))
        (hZ'_le θ hθ) (norm_nonneg _)
        (div_nonneg ((abs_nonneg _).trans (hx₀ θ (hr_sub hθ))) (sq_nonneg _)))
  have h_pair_diff : ∀ᵐ x ∂μ, ∀ θ ∈ ball θ₀ r,
      HasFDerivAt (fun t ↦ g t x) (g' θ x) θ ∧ HasFDerivAt (fun t ↦ ρ t x) (ρ' θ x) θ := by
    filter_upwards [h_g_diff, h_V_diff] with x hgx hVx θ hθ
    refine ⟨hgx θ (hr_sub hθ), ?_⟩
    have hZθ_ne : Z θ ≠ 0 := (half_pos hZ₀ |>.trans_le (hr_Zpos θ hθ)).ne'
    have h_num : HasFDerivAt (fun t ↦ Real.exp (-β * V t x))
        ((-β * Real.exp (-β * V θ x)) • V' θ x) θ := by
      have h1 := ((hVx θ (hr_sub hθ)).const_mul (-β)).exp
      rwa [smul_smul, mul_comm (Real.exp (-β * V θ x)) (-β)] at h1
    refine (h_num.mul ((hasDerivAt_inv hZθ_ne).comp_hasFDerivAt θ (h_Z_diff θ hθ))).congr_fderiv ?_
    ext v; simp only [ρ', add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]; ring
  rw [gradient_integral_mul_density h_ball_nhds h_rho_meas h_rho_int h_deriv_meas h_bound_int
    h_bound h_pair_diff (ae_of_all μ fun x ↦ div_pos (Real.exp_pos _) hZ₀)]
  refine integral_congr_ae (h_V_diff.mono fun x hx ↦ ?_)
  have h_log := gradient_log_gibbsDensity hs β x (hx θ₀ hθ₀).differentiableAt h_V_meas h_V_int
    (h_V'_meas θ₀ hθ₀) h_boundV_int h_boundV h_V_diff hZ₀.ne'
  dsimp [ρ, Z] at h_log ⊢
  rw [h_log, smul_smul, mul_neg, neg_smul, add_comm, ← sub_eq_add_neg, mul_comm (g θ₀ x) β]

end GibbsBoltzmann

/-! ### 3. Moore–Penrose Pseudoinverse Quadratic Forms and Gradients -/

section PseudoinverseQuadratic

variable {m n d : ℕ}

/-- **Gram pseudoinverse squared-norm identity**: for any matrix `σ : Matrix (Fin m) (Fin n) ℝ` and
vector `v : Fin m → ℝ`, `∑ j : Fin n, (σ.pinv *ᵥ v) j ^ 2 = v ⬝ᵥ ((σ * σᵀ).pinv *ᵥ v)`. -/
theorem norm_pinv_mulVec_sq_eq_dotProduct (σ : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    ∑ j : Fin n, (σ.pinv *ᵥ v) j ^ 2 = v ⬝ᵥ ((σ * σᵀ).pinv *ᵥ v) := by
  calc
    ∑ j : Fin n, (σ.pinv *ᵥ v) j ^ 2
        = (σ.pinv *ᵥ v) ⬝ᵥ (σ.pinv *ᵥ v) := by simp only [dotProduct, sq]
    _ = ((σ.pinv *ᵥ v) ᵥ* σ.pinv) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = ((σ.pinvᵀ * σ.pinv) *ᵥ v) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    _ = ((σ * σᵀ).pinv *ᵥ v) ⬝ᵥ v := by
        simp only [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.pinv_mul_conjTranspose_self σ]
    _ = v ⬝ᵥ ((σ * σᵀ).pinv *ᵥ v) := dotProduct_comm _ _

/-- Euclidean `WithLp.toLp 2` norm-squared version of
`MeasureTheory.norm_pinv_mulVec_sq_eq_dotProduct`. -/
theorem normSq_toLp_pinv_mulVec_eq_dotProduct (σ : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (σ.pinv *ᵥ v)‖ ^ 2 = v ⬝ᵥ ((σ * σᵀ).pinv *ᵥ v) := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
    norm_pinv_mulVec_sq_eq_dotProduct σ v

/-- Fréchet derivative of `θ ↦ (1 / 2) * ∑ j, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2` at `θ₀`
in terms of the Jacobian matrix `J i k = (L (EuclideanSpace.single k 1)).ofLp i`. -/
theorem hasFDerivAt_half_sq_norm_pinv_sub {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hf : HasFDerivAt f L θ₀) (b : EuclideanSpace ℝ (Fin m)) (σ : Matrix (Fin m) (Fin n) ℝ) :
    let J : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k ↦ (L (EuclideanSpace.single k 1)).ofLp i
    HasFDerivAt (fun θ ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp))))) θ₀ := by
  intro J
  let Tₗ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (σ.pinv *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext j; simp [Matrix.mulVec_smul] }
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) := Tₗ.toContinuousLinearMap
  have h_obj : (fun θ ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2) =
      fun θ ↦ (1 / 2 : ℝ) * ‖T (b - f θ)‖ ^ 2 := by
    ext θ; congr 1; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ‖(σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [h_obj]
  have h_sub : HasFDerivAt (fun θ ↦ b - f θ) (-L) θ₀ := hf.const_sub b
  have h_deriv : HasFDerivAt (fun θ ↦ (1 / 2 : ℝ) * ‖T (b - f θ)‖ ^ 2)
      (innerSL ℝ (T (b - f θ₀)) ∘SL (T.comp (-L))) θ₀ := by
    have h1 := ((T.hasFDerivAt.comp θ₀ h_sub).norm_sq).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp [smul_apply]
  refine h_deriv.congr_fderiv
    (ContinuousLinearMap.coe_inj.mp ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun k ↦ ?_))
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change (innerSL ℝ (T (b - f θ₀)) ∘SL (T.comp (-L))) (EuclideanSpace.single k 1) =
    (toDual ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp)))))
      (EuclideanSpace.single k 1)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, innerSL_apply_apply,
    toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial]
  rw [← inner_neg_left, ← map_neg, neg_sub, PiLp.inner_apply]
  have h_dot :
      (∑ j : Fin n, inner ℝ (T (f θ₀ - b) j) (T (L (EuclideanSpace.single k 1)) j)) =
        (σ.pinv *ᵥ (L (EuclideanSpace.single k 1)).ofLp) ⬝ᵥ
          (σ.pinv *ᵥ ((f θ₀).ofLp - b.ofLp)) := by
    simp only [real_inner_eq_re_inner, RCLike.re_to_real, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (σ.pinv *ᵥ (L (EuclideanSpace.single k 1)).ofLp) j *
      (σ.pinv *ᵥ ((f θ₀).ofLp - b.ofLp)) j = _
    rfl
  rw [h_dot]
  calc
    (σ.pinv *ᵥ (L (EuclideanSpace.single k 1)).ofLp) ⬝ᵥ (σ.pinv *ᵥ ((f θ₀).ofLp - b.ofLp))
        = (((σ.pinv *ᵥ (L (EuclideanSpace.single k 1)).ofLp) ᵥ* σ.pinv)) ⬝ᵥ
            ((f θ₀).ofLp - b.ofLp) := Matrix.dotProduct_mulVec _ _ _
    _ = ((σ.pinvᵀ * σ.pinv) *ᵥ (L (EuclideanSpace.single k 1)).ofLp) ⬝ᵥ
          ((f θ₀).ofLp - b.ofLp) := by rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    _ = ((σ * σᵀ).pinv *ᵥ (L (EuclideanSpace.single k 1)).ofLp) ⬝ᵥ
          ((f θ₀).ofLp - b.ofLp) := by
        simp only [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.pinv_mul_conjTranspose_self σ]
    _ = (L (EuclideanSpace.single k 1)).ofLp ⬝ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [← Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [(Matrix.isHermitian_mul_conjTranspose_self σ).pinv.eq]
    _ = (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp))) k := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, J, Matrix.of_apply]

/-- **Pseudoinverse least-squares gradient**: for `f` differentiable at `θ₀` with Jacobian matrix
`J i k = (fderiv ℝ f θ₀ (EuclideanSpace.single k 1)).ofLp i`,
`gradient (fun θ ↦ (1 / 2) * ∑ j, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2) θ₀` equals
`WithLp.toLp 2 (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp)))`. -/
theorem gradient_half_sq_norm_pinv_sub {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ₀)
    (b : EuclideanSpace ℝ (Fin m)) (σ : Matrix (Fin m) (Fin n) ℝ) :
    let J : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun i k ↦ (fderiv ℝ f θ₀ (EuclideanSpace.single k 1)).ofLp i
    gradient (fun θ ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2) θ₀ =
      WithLp.toLp 2 (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp))) := by
  rw [(hasFDerivAt_half_sq_norm_pinv_sub hf.hasFDerivAt b σ).hasGradientAt.gradient,
    LinearIsometryEquiv.symm_apply_apply]

/-- Coordinate form of `MeasureTheory.gradient_half_sq_norm_pinv_sub`. -/
theorem gradient_half_sq_norm_pinv_sub_apply
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ₀)
    (b : EuclideanSpace ℝ (Fin m)) (σ : Matrix (Fin m) (Fin n) ℝ) (k : Fin d) :
    let J : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun i j ↦ (fderiv ℝ f θ₀ (EuclideanSpace.single j 1)).ofLp i
    (gradient (fun θ ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (σ.pinv *ᵥ (b.ofLp - (f θ).ofLp)) j ^ 2) θ₀) k =
      (Jᵀ *ᵥ ((σ * σᵀ).pinv *ᵥ ((f θ₀).ofLp - b.ofLp))) k := by
  rw [gradient_half_sq_norm_pinv_sub hf b σ, PiLp.toLp_apply]

end PseudoinverseQuadratic

/-! ### 4. Non-Degenerate Witness -/

section Witness

/-- Unconditional non-degenerate finite witness certifying the joint hypotheses and conclusion of
`MeasureTheory.gradient_gibbsExpectation` with `β ≠ 0`, `g ≠ 0`, and `V ≠ 0`. -/
theorem exists_scoreFunctionGradient_witness :
    ∃ (μ : Measure (Fin 2)) (θ₀ : ℝ) (s : Set ℝ) (β : ℝ) (g V : ℝ → Fin 2 → ℝ)
      (g' V' : ℝ → Fin 2 → ℝ →L[ℝ] ℝ) (boundG₀ boundG₁ boundV : Fin 2 → ℝ),
      s ∈ 𝓝 θ₀ ∧ β ≠ 0 ∧ g ≠ 0 ∧ V ≠ 0 ∧
      (∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * Real.exp (-β * V θ x)) μ) ∧
      AEStronglyMeasurable (fun x ↦
        g θ₀ x • ((-β * Real.exp (-β * V θ₀ x)) • V' θ₀ x) +
          Real.exp (-β * V θ₀ x) • g' θ₀ x) μ ∧
      Integrable boundG₀ μ ∧ Integrable boundG₁ μ ∧
      (∀ᵐ x ∂μ, ∀ θ ∈ s, |g θ x * Real.exp (-β * V θ x)| ≤ boundG₀ x) ∧
      (∀ᵐ x ∂μ, ∀ θ ∈ s,
        ‖g θ x • ((-β * Real.exp (-β * V θ x)) • V' θ x) +
          Real.exp (-β * V θ x) • g' θ x‖ ≤ boundG₁ x) ∧
      (∀ᵐ x ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ g t x) (g' θ x) θ) ∧
      (∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ) ∧
      Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) μ ∧
      (∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) μ) ∧
      Integrable boundV μ ∧
      (∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y) ∧
      (∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ) ∧
      0 < ∫ y, Real.exp (-β * V θ₀ y) ∂μ ∧
      gradient (fun θ ↦ ∫ x, g θ x * (Real.exp (-β * V θ x) /
          ∫ y, Real.exp (-β * V θ y) ∂μ) ∂μ) θ₀ =
        ∫ x, (Real.exp (-β * V θ₀ x) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) •
          (gradient (fun t ↦ g t x) θ₀ - (β * g θ₀ x) •
            (gradient (fun t ↦ V t x) θ₀ -
              ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂μ) •
                gradient (fun t ↦ V t y) θ₀ ∂μ)) ∂μ := by
  let μ : Measure (Fin 2) := Measure.count
  let θ₀ : ℝ := 0
  let s : Set ℝ := ball 0 1
  let β : ℝ := 1
  let g : ℝ → Fin 2 → ℝ := fun θ x ↦ θ + (x : ℝ) + 1
  let V : ℝ → Fin 2 → ℝ := fun θ x ↦ θ * (x : ℝ)
  let g' : ℝ → Fin 2 → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  let V' : ℝ → Fin 2 → ℝ →L[ℝ] ℝ := fun _ x ↦ (x : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let boundG₀ : Fin 2 → ℝ := fun _ ↦ 3 * Real.exp 1
  let boundG₁ : Fin 2 → ℝ := fun _ ↦ 4 * Real.exp 1
  let boundV : Fin 2 → ℝ := fun _ ↦ Real.exp 1
  have hs : s ∈ 𝓝 θ₀ := ball_mem_nhds 0 one_pos
  have hg_ne : g ≠ 0 := fun h ↦ by simpa [g] using congrFun (congrFun h 0) 0
  have hV_ne : V ≠ 0 := fun h ↦ by simpa [V] using congrFun (congrFun h 1) 1
  have h_fin : IsFiniteMeasure μ := inferInstance
  have hid_norm : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h_exp_le : ∀ θ ∈ s, ∀ x : Fin 2, Real.exp (-β * V θ x) ≤ Real.exp 1 := fun θ hθ x ↦ by
    have hθ_abs : |θ| < 1 := by simpa [s, mem_ball, dist_zero_right, Real.norm_eq_abs] using hθ
    have hx_le : (x : ℝ) ≤ 1 := by fin_cases x <;> norm_num
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
    exact Real.exp_le_exp.mpr (by dsimp [β, V]; nlinarith [neg_abs_le θ, abs_lt.mp hθ_abs])
  have h_g_abs : ∀ θ ∈ s, ∀ x : Fin 2, |g θ x| ≤ 3 := fun θ hθ x ↦ by
    have hθ_abs : |θ| < 1 := by simpa [s, mem_ball, dist_zero_right, Real.norm_eq_abs] using hθ
    have hx_le : (x : ℝ) ≤ 1 := by fin_cases x <;> norm_num
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
    dsimp [g]; rw [abs_le]; constructor <;> linarith [abs_lt.mp hθ_abs]
  have h_g_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ g θ x * Real.exp (-β * V θ x)) μ :=
    Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have h_g_deriv_meas : AEStronglyMeasurable (fun x ↦
      g θ₀ x • ((-β * Real.exp (-β * V θ₀ x)) • V' θ₀ x) +
        Real.exp (-β * V θ₀ x) • g' θ₀ x) μ := by
    have h_eq : (fun x ↦ g θ₀ x • ((-β * Real.exp (-β * V θ₀ x)) • V' θ₀ x) +
        Real.exp (-β * V θ₀ x) • g' θ₀ x) =
        fun x ↦ (Real.exp (-β * V θ₀ x) * (1 - g θ₀ x * (x : ℝ))) •
          ContinuousLinearMap.id ℝ ℝ := by
      funext x; dsimp [β, g', V']; ext
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [h_eq]; exact Measurable.of_discrete.aestronglyMeasurable.smul_const _
  have h_boundG₀ : ∀ᵐ x ∂μ, ∀ θ ∈ s, |g θ x * Real.exp (-β * V θ x)| ≤ boundG₀ x :=
    ae_of_all μ fun x θ hθ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (h_g_abs θ hθ x) (h_exp_le θ hθ x) (Real.exp_pos _).le (by positivity)
  have h_boundG₁ : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      ‖g θ x • ((-β * Real.exp (-β * V θ x)) • V' θ x) +
        Real.exp (-β * V θ x) • g' θ x‖ ≤ boundG₁ x := ae_of_all μ fun x θ hθ ↦ by
    have hx_le : (x : ℝ) ≤ 1 := by fin_cases x <;> norm_num
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
    have h1 : g θ x • ((-β * Real.exp (-β * V θ x)) • V' θ x) + Real.exp (-β * V θ x) • g' θ x =
        (Real.exp (-β * V θ x) * (1 - g θ x * (x : ℝ))) • ContinuousLinearMap.id ℝ ℝ := by
      dsimp [β, g', V']; ext
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    rw [h1, norm_smul, Real.norm_eq_abs]
    have h_fac : |1 - g θ x * (x : ℝ)| ≤ 4 := by
      have hg_le := h_g_abs θ hθ x
      have h_prod : |g θ x * (x : ℝ)| ≤ 3 := by rw [abs_mul, abs_of_nonneg hx_nn]; nlinarith
      linarith [abs_sub (1 : ℝ) (g θ x * (x : ℝ)), abs_one (α := ℝ)]
    have h_coef : |Real.exp (-β * V θ x) * (1 - g θ x * (x : ℝ))| ≤ 4 * Real.exp 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (h_exp_le θ hθ x) h_fac (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul h_coef hid_norm (norm_nonneg _) (by positivity)).trans (by norm_num [boundG₁])
  have h_g_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ g t x) (g' θ x) θ :=
    ae_of_all μ fun x θ _ ↦ by
      simpa [g, g'] using ((hasFDerivAt_id θ).add_const (x : ℝ)).add_const 1
  have h_V_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) μ :=
    Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have h_V'_meas : ∀ θ ∈ s, AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) μ := fun θ _ ↦ by
    have h_eq : (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) =
        fun y ↦ (-β * Real.exp (-β * V θ y) * (y : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
      funext y; dsimp [V']; rw [smul_smul]
    rw [h_eq]; exact Measurable.of_discrete.aestronglyMeasurable.smul_const _
  have h_boundV : ∀ᵐ y ∂μ, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y :=
    ae_of_all μ fun y θ hθ ↦ by
      have hy_le : (y : ℝ) ≤ 1 := by fin_cases y <;> norm_num
      have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg _
      dsimp [β, V', boundV]
      rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_one, one_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hy_nn]
      have h_coef : Real.exp (-1 * V θ y) * (y : ℝ) ≤ Real.exp 1 := by
        have hexp := h_exp_le θ hθ y; dsimp [β] at hexp
        exact (mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le).trans
          (by simpa [mul_one] using hexp)
      exact (mul_le_mul h_coef hid_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h_V_diff : ∀ᵐ y ∂μ, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ :=
    ae_of_all μ fun y θ _ ↦ by simpa [V, V'] using (hasFDerivAt_id θ).mul_const (y : ℝ)
  have hZ₀ : 0 < ∫ y, Real.exp (-β * V θ₀ y) ∂μ := by
    rw [integral_fintype Integrable.of_finite]; norm_num [μ, θ₀, V, β]
  exact ⟨μ, θ₀, s, β, g, V, g', V', boundG₀, boundG₁, boundV, hs, one_ne_zero, hg_ne, hV_ne,
    h_g_meas, h_g_deriv_meas, Integrable.of_finite, Integrable.of_finite, h_boundG₀, h_boundG₁,
    h_g_diff, h_V_meas, Integrable.of_finite, h_V'_meas, Integrable.of_finite, h_boundV, h_V_diff,
    hZ₀, gradient_gibbsExpectation hs β h_g_meas h_g_deriv_meas Integrable.of_finite
      Integrable.of_finite h_boundG₀ h_boundG₁ h_g_diff h_V_meas Integrable.of_finite h_V'_meas
      Integrable.of_finite h_boundV h_V_diff hZ₀⟩

end Witness

end MeasureTheory
