/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.SupConvolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Ishii's Theorem: Linear Elliptic Viscosity Subsolutions Are Distributional Subsolutions

This file proves Ishii's (1995) viscosity-to-distributional subsolution theorem for linear
elliptic operators with radial inward drift `L v = Δ v + α ⟪x, ∇ v⟫ + λ v` (`α ≤ 0`, `λ ∈ ℝ`) on
open subsets of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), together with its Laplacian (`α = 0`) and
Ornstein–Uhlenbeck (`α = -1`, Lebesgue and standard Gaussian measure) specializations:
1. A touching-from-below comparison principle showing that pointwise $C^2$ lower barriers imply the
   viscosity subsolution inequality for all $C^2$ upper test functions.
2. The Alexandrov Laplacian `TauCeti.PDE.alexandrovLaplacian` of a convex function on an open
   convex set $U \subseteq \mathbb{R}^n$, proved nonnegative and bounded above distributionally by
   $\Delta w$ via central differences, Lebesgue translation invariance, dominated convergence, and
   Fatou's lemma.
3. Sup-convolution `supConvOn K v ε` (`PaperLib.Analysis.Viscosity.SupConvolution`), whose
   semijet transfer maps the drift monotonically when `α ≤ 0` (`α ⟪y, p⟫ ≤ α ⟪x, p⟫`), combined
   with Alexandrov's theorem, Lipschitz integration by parts, Green's identity for `‖x‖²`, and
   dominated convergence as `ε → 0⁺`.

## Main declarations

* `TauCeti.PDE.isViscositySubsolution_of_exists_touchesFromBelow`: pointwise $C^2$ lower barriers
  satisfying `0 ≤ Δ ψ + α ⟪x, ∇ ψ⟫ + λ ψ` imply the viscosity subsolution inequality.
* `TauCeti.PDE.alexandrovHessian`, `TauCeti.PDE.alexandrovLaplacian`: Alexandrov Hessian operator
  and its trace (Alexandrov Laplacian), with `_def`, positivity/nonnegativity, and uniqueness APIs.
* `TauCeti.PDE.integrableOn_alexandrovLaplacian_mul_of_convexOn`,
  `TauCeti.PDE.setIntegral_mul_laplacian_ge_of_convexOn`: integrability and distributional bound
  `∫_U alexandrovLaplacian U w x * φ x ≤ ∫_U w x * Δ φ x` for convex `w` and `0 ≤ φ ∈ C_c^∞(U)`.
* `TauCeti.PDE.isDistributionalSubsolution_of_isViscositySubsolution_laplacian_add_drift`:
  Ishii's theorem for `Δ v + α ⟪x, ∇ v⟫ + λ v ≥ 0` with `α ≤ 0`.
* `TauCeti.PDE.isDistributionalSubsolution_laplacian_of_isViscositySubsolution`,
  `TauCeti.PDE.isDistributionalSubsolution_ou_of_isViscositySubsolution`, and
  `TauCeti.PDE.isDistributionalSubsolution_ou_gaussian_of_isViscositySubsolution`: Laplacian
  (`α = 0`) and Ornstein–Uhlenbeck (`α = -1`, Lebesgue and `ProbabilityTheory.stdGaussian`) forms.
* `TauCeti.PDE.isViscositySubsolution_abs_finOne`,
  `TauCeti.PDE.isDistributionalSubsolution_abs_finOne`,
  `TauCeti.PDE.isDistributionalSubsolution_abs_ou_gaussian_finOne`, and
  `TauCeti.PDE.not_isViscositySubsolution_neg_abs_finOne`: positive and negative `ℝ¹` witnesses.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal

namespace TauCeti.PDE

/-! ### Section 1: Trace Helpers and Touching-From-Below Comparison -/

section TouchingComparison

private lemma laplacian_eq_trace_hessianOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    Δ f x = LinearMap.trace ℝ E (hessianOperator f x : E →ₗ[ℝ] E) := by
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, ContinuousLinearMap.coe_coe, real_inner_comm,
    inner_hessianOperator_left]; simp

private lemma trace_eq_sum_inner_basisFun {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ (A : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, ⟪A (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, real_inner_comm]

private lemma trace_le_trace_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X Y : E →L[ℝ] E}
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) ≤ LinearMap.trace ℝ E (Y : E →ₗ[ℝ] E) := by
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    real_inner_comm (X (b i)) (b i), real_inner_comm (Y (b i)) (b i)]
  exact hXY (b i)

private lemma continuous_mul_of_continuousOn_tsupport {E : Type*} [TopologicalSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} (hf : ContinuousOn f Ω) (hg : Continuous g)
    (hsupp : tsupport g ⊆ Ω) : Continuous (fun x ↦ f x * g x) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ tsupport g
  · exact (hf.continuousAt (hΩ.mem_nhds (hsupp hx))).mul hg.continuousAt
  · have h0 : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx)
        fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr h0.symm

/-- **Touching-from-below criterion for linear elliptic viscosity subsolutions**: if on an open
subset `Ω ⊆ ℝⁿ`, every point `x₀ ∈ Ω` admits a `C²` function `ψ` touching `v` from below at `x₀`
with `0 ≤ Δ ψ x₀ + α ⟪x₀, ∇ ψ x₀⟫ + lam * ψ x₀`, then `v` satisfies the viscosity subsolution
inequality `0 ≤ Δ φ x₀ + α ⟪x₀, ∇ φ x₀⟫ + lam * φ x₀` for every `C²` function `φ` touching `v`
from above at `x₀ ∈ Ω`. -/
theorem isViscositySubsolution_of_exists_touchesFromBelow {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω)
    (hbelow : ∀ x₀ ∈ Ω, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 ψ x₀ ∧ TouchesFromBelowOn Ω v ψ x₀ ∧
        0 ≤ Δ ψ x₀ + α * ⟪x₀, ∇ ψ x₀⟫_ℝ + lam * ψ x₀) :
    ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Δ φ x₀ + α * ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀ := by
  intro x₀ hx₀ φ hφ htouch
  obtain ⟨ψ, hψ, hψ_below, hψ_ineq⟩ := hbelow x₀ hx₀
  rw [touchesFromAboveOn_iff] at htouch
  rw [touchesFromBelowOn_iff] at hψ_below
  have hψφ : TouchesFromAboveOn Ω ψ φ x₀ := by
    rw [touchesFromAboveOn_iff]
    refine ⟨hx₀, hψ_below.2.1.symm.trans htouch.2.1, ?_⟩
    filter_upwards [hψ_below.2.2, htouch.2.2] with y hy₁ hy₂ using hy₁.trans hy₂
  obtain ⟨hgrad, hhess⟩ := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hψ
    (mem_upperSemijet_of_touchesFromAboveOn hφ hψφ)
  have hΔ : Δ ψ x₀ ≤ Δ φ x₀ := by
    rw [laplacian_eq_trace_hessianOperator, laplacian_eq_trace_hessianOperator]
    exact trace_le_trace_of_inner_le hhess
  have hval : ψ x₀ = φ x₀ := hψ_below.2.1.symm.trans htouch.2.1
  rw [hgrad, ← hval]
  linarith

end TouchingComparison

/-! ### Section 2: Alexandrov Laplacian and Distributional Inequality for Convex Functions -/

section AlexandrovDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **Alexandrov Hessian operator** of `w` on `U` at `x`: the unique positive semidefinite
operator `A : E →L[ℝ] E` furnishing a second-order Taylor expansion
`w x' = w x + ⟪∇ w x, x' - x⟫ + ⟪A (x' - x), x' - x⟫ / 2 + o(‖x' - x‖²)` when `x ∈ U` and `w`
is differentiable at `x` with such an operator, and `0` otherwise. -/
def alexandrovHessian (U : Set E) (w : E → ℝ) (x : E) : E →L[ℝ] E :=
  let _ := Classical.propDecidable
  if h : x ∈ U ∧ DifferentiableAt ℝ w x ∧
      ∃ A : E →L[ℝ] E, A.IsPositive ∧
        (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
          =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2)
    then h.2.2.choose else 0

/-- Definitional unfolding of `alexandrovHessian`. -/
theorem alexandrovHessian_def (U : Set E) (w : E → ℝ) (x : E) :
    alexandrovHessian U w x =
      let _ := Classical.propDecidable
      if h : x ∈ U ∧ DifferentiableAt ℝ w x ∧
          ∃ A : E →L[ℝ] E, A.IsPositive ∧
            (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
              =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2)
        then h.2.2.choose else 0 := by
  rw [alexandrovHessian]

/-- The Alexandrov Hessian operator is positive semidefinite at every point `x`. -/
theorem isPositive_alexandrovHessian (U : Set E) (w : E → ℝ) (x : E) :
    (alexandrovHessian U w x).IsPositive := by
  classical
  rw [alexandrovHessian_def]
  split_ifs with h
  · exact h.2.2.choose_spec.1
  · rw [ContinuousLinearMap.isPositive_iff]; exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Uniqueness characterization of `alexandrovHessian`: whenever `x ∈ U`, `w` is differentiable
at `x`, and `A` is a positive operator giving the second-order Taylor expansion of `w` at `x`,
`alexandrovHessian U w x = A`. -/
theorem alexandrovHessian_eq_of_isPositive_isLittleO {U : Set E} {w : E → ℝ} {x : E}
    {A : E →L[ℝ] E} (hx : x ∈ U) (hd : DifferentiableAt ℝ w x) (hA : A.IsPositive)
    (hT : (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2)) :
    alexandrovHessian U w x = A := by
  classical
  have hex : x ∈ U ∧ DifferentiableAt ℝ w x ∧
      ∃ B : E →L[ℝ] E, B.IsPositive ∧
        (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ - ⟪B (x' - x), x' - x⟫_ℝ / 2)
          =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2) := ⟨hx, hd, A, hA, hT⟩
  rw [alexandrovHessian_def]; simp only [hex]
  exact TauCeti.eq_of_isSymmetric_of_isLittleO hex.2.2.choose_spec.1.isSymmetric hA.isSymmetric
    hex.2.2.choose_spec.2 hT

end AlexandrovDefs

section AlexandrovLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Alexandrov Laplacian** of `w` on `U` at `x`: the trace of `alexandrovHessian U w x`. -/
def alexandrovLaplacian (U : Set E) (w : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E (alexandrovHessian U w x : E →ₗ[ℝ] E)

/-- Definitional unfolding of `alexandrovLaplacian`. -/
theorem alexandrovLaplacian_def (U : Set E) (w : E → ℝ) (x : E) :
    alexandrovLaplacian U w x =
      LinearMap.trace ℝ E (alexandrovHessian U w x : E →ₗ[ℝ] E) := by
  rw [alexandrovLaplacian]

/-- Evaluation of `alexandrovLaplacian` as the trace of `alexandrovHessian`. -/
@[simp, grind =]
theorem alexandrovLaplacian_apply (U : Set E) (w : E → ℝ) (x : E) :
    alexandrovLaplacian U w x = LinearMap.trace ℝ E (alexandrovHessian U w x : E →ₗ[ℝ] E) :=
  alexandrovLaplacian_def U w x

/-- The Alexandrov Laplacian is nonnegative at every point `x`. -/
theorem alexandrovLaplacian_nonneg (U : Set E) (w : E → ℝ) (x : E) :
    0 ≤ alexandrovLaplacian U w x := by
  rw [alexandrovLaplacian_def, ← show LinearMap.trace ℝ E ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 from
    by simp]
  refine trace_le_trace_of_inner_le fun v ↦ ?_
  simp only [zero_apply, inner_zero_left]
  exact ((ContinuousLinearMap.isPositive_iff _).mp (isPositive_alexandrovHessian U w x)).2 v

/-- At any point `x ∈ U` where `w` is differentiable and admits a second-order Taylor expansion
with positive operator `A`, `alexandrovLaplacian U w x` equals the trace of `A`. -/
theorem alexandrovLaplacian_eq_trace_of_isPositive_isLittleO {U : Set E} {w : E → ℝ} {x : E}
    {A : E →L[ℝ] E} (hx : x ∈ U) (hd : DifferentiableAt ℝ w x) (hA : A.IsPositive)
    (hT : (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2)) :
    alexandrovLaplacian U w x = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
  rw [alexandrovLaplacian_def, alexandrovHessian_eq_of_isPositive_isLittleO hx hd hA hT]

end AlexandrovLaplacian

section ConvexDistributional

private def discreteLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ i) - 2 * f x +
    f (x - h • EuclideanSpace.basisFun (Fin n) ℝ i)) / h ^ 2

private lemma ae_alexandrov_expansion_of_convexOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ConvexOn ℝ U w) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U →
      DifferentiableAt ℝ w x ∧
      (fun x' ↦ w x' - w x - ⟪∇ w x, x' - x⟫_ℝ -
          ⟪alexandrovHessian U w x (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2) := by
  filter_upwards [hw.ae_existsUnique_isPositive_isLittleO
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))] with x hx hxU
  obtain ⟨hd, A, ⟨hApos, hAT⟩, -⟩ := hx hxU
  exact ⟨hd, alexandrovHessian_eq_of_isPositive_isLittleO hxU hd hApos hAT ▸ hAT⟩

private lemma tendsto_secondDiff_of_isLittleO {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p e : EuclideanSpace ℝ (Fin n)} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : (fun x' ↦ w x' - w x - ⟪p, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] (fun x' ↦ ‖x' - x‖ ^ 2))
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ (w (x + h k • e) - 2 * w x + w (x - h k • e)) / (h k) ^ 2)
      atTop (𝓝 ⟪A e, e⟫_ℝ) := by
  rw [Metric.tendsto_nhds]; intro η hη
  by_cases he : e = 0
  · refine .of_forall fun k ↦ ?_
    have h0 : w x - 2 * w x + w x = 0 := by ring
    simp [he, h0, hη]
  have he2 : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hpos_lim : Tendsto (fun k ↦ x + h k • e) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hh_lim.smul_const e)
  have hneg_lim : Tendsto (fun k ↦ x - h k • e) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (hh_lim.smul_const e)
  have hb := hT.bound (show (0 : ℝ) < η / (4 * ‖e‖ ^ 2) by positivity)
  filter_upwards [hpos_lim.eventually hb, hneg_lim.eventually hb] with k hk_pos hk_neg
  have hhk := hh_pos k; have hhk2 : 0 < (h k) ^ 2 := sq_pos_of_pos hhk
  have hpos_le : |w (x + h k • e) - w x - h k * ⟪p, e⟫_ℝ - (h k) ^ 2 * ⟪A e, e⟫_ℝ / 2| ≤
      η / (4 * ‖e‖ ^ 2) * ((h k) ^ 2 * ‖e‖ ^ 2) := by
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_right, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hhk, mul_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (h k) ^ 2 * ‖e‖ ^ 2 by positivity)] at hk_pos
    simpa [sq, mul_assoc] using hk_pos
  have hneg_le : |w (x - h k • e) - w x + h k * ⟪p, e⟫_ℝ - (h k) ^ 2 * ⟪A e, e⟫_ℝ / 2| ≤
      η / (4 * ‖e‖ ^ 2) * ((h k) ^ 2 * ‖e‖ ^ 2) := by
    simp only [sub_sub_cancel_left, map_neg, map_smul, inner_neg_right, inner_neg_left, neg_neg,
      real_inner_smul_right, real_inner_smul_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hhk, mul_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (h k) ^ 2 * ‖e‖ ^ 2 by positivity)] at hk_neg
    simpa [sub_neg_eq_add, sq, mul_assoc] using hk_neg
  have hsum : |(w (x + h k • e) - 2 * w x + w (x - h k • e)) - (h k) ^ 2 * ⟪A e, e⟫_ℝ| ≤
      (η / 2) * (h k) ^ 2 := by
    have hsplit : (w (x + h k • e) - 2 * w x + w (x - h k • e)) - (h k) ^ 2 * ⟪A e, e⟫_ℝ =
        (w (x + h k • e) - w x - h k * ⟪p, e⟫_ℝ - (h k) ^ 2 * ⟪A e, e⟫_ℝ / 2) +
        (w (x - h k • e) - w x + h k * ⟪p, e⟫_ℝ - (h k) ^ 2 * ⟪A e, e⟫_ℝ / 2) := by ring
    have hsimp : 2 * (η / (4 * ‖e‖ ^ 2) * ((h k) ^ 2 * ‖e‖ ^ 2)) = (η / 2) * (h k) ^ 2 := by
      field_simp [he2.ne']; ring
    rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
  rw [Real.dist_eq, show (w (x + h k • e) - 2 * w x + w (x - h k • e)) / (h k) ^ 2 - ⟪A e, e⟫_ℝ =
      ((w (x + h k • e) - 2 * w x + w (x - h k • e)) - (h k) ^ 2 * ⟪A e, e⟫_ℝ) / (h k) ^ 2 by
        field_simp [hhk2.ne'], abs_div, abs_of_pos hhk2]
  linarith [(div_le_iff₀ hhk2).mpr hsum]

private lemma exists_secondFDeriv_eq_secondDiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x e : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Ioo (-h) h,
      (φ (x + h • e) - 2 * φ x + φ (x - h • e)) / h ^ 2 =
        fderiv ℝ (fderiv ℝ φ) (x + ξ • e) e e := by
  let g : ℝ → ℝ := fun t ↦ φ (x + t • e)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x + t • e) e
  let g'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ φ) (x + t • e) e e
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • e) e t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    ((hφ.differentiable (by norm_num) (x + t • e)).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hg2 : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have hD1 : DifferentiableAt ℝ (fderiv ℝ φ) (x + t • e) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x + t • e)
    have hD1e : HasFDerivAt (fun y ↦ fderiv ℝ φ y e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ φ) (x + t • e)))
        (x + t • e) :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp (x + t • e) hD1.hasFDerivAt
    exact hD1e.comp_hasDerivAt t (hline t)
  let F : ℝ → ℝ := fun s ↦ g s + g (-s)
  let F' : ℝ → ℝ := fun s ↦ g' s - g' (-s)
  have hF : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
    have hneg : HasDerivAt (g ∘ Neg.neg) (-g' (-s)) s := by
      simpa only [mul_neg, mul_one] using (hg1 (-s)).comp s (hasDerivAt_neg s)
    change HasDerivAt (fun t : ℝ ↦ g (-t)) (-g' (-s)) s at hneg
    simpa only [F, F', sub_eq_add_neg] using (hg1 s).fun_add hneg
  obtain ⟨c, hc, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hh
    (fun s _ ↦ (hF s).continuousAt.continuousWithinAt) (fun s _ ↦ hF s)
    (fun t : ℝ ↦ t ^ 2) (fun s : ℝ ↦ 2 * s)
    (Continuous.continuousOn (by fun_prop)) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
  have hc_pos : 0 < c := hc.1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g' g'' (by linarith : -c < c)
    (fun t _ ↦ (hg2 t).continuousAt.continuousWithinAt) (fun t _ ↦ hg2 t)
  refine ⟨ξ, ⟨by linarith [hξ.1, hc.2], by linarith [hξ.2, hc.2]⟩, ?_⟩
  have hF0 : F 0 = 2 * φ x := by simp [F, g]; ring
  have hFh : F h = φ (x + h • e) + φ (x - h • e) := by simp [F, g, neg_smul, sub_eq_add_neg]
  have h2c0 : (2 * c) ≠ 0 := by positivity
  have hξ_eq' : g' c - g' (-c) = (2 * c) * g'' ξ := by
    rw [show c - -c = 2 * c by ring] at hξ_eq; linarith [(eq_div_iff h2c0).mp hξ_eq]
  have hnum : F h - F 0 = h ^ 2 * g'' ξ := by
    apply mul_left_cancel₀ h2c0
    have hc_eq' : (h ^ 2 - 0 ^ 2) * (g' c - g' (-c)) = (F h - F 0) * (2 * c) := by
      simpa [F'] using hc_eq
    rw [hξ_eq'] at hc_eq'; linarith
  have hnum' : φ (x + h • e) - 2 * φ x + φ (x - h • e) = h ^ 2 * g'' ξ := by
    linarith [hF0, hFh, hnum]
  rw [hnum', mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

/-- Discrete Laplacian summation by parts via translation invariance of Lebesgue measure. -/
private lemma discreteLaplacian_integral_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ} {δ h : ℝ}
    (hU : IsOpen U) (hw_cont : ContinuousOn w U) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hδU : cthickening δ (tsupport φ) ⊆ U) (hh_pos : 0 < h) (hh_le : h ≤ δ) :
    Continuous (fun x ↦ discreteLaplacian w h x * φ x) ∧
      Continuous (fun x ↦ w x * discreteLaplacian φ h x) ∧
      Integrable (fun x ↦ discreteLaplacian w h x * φ x) volume ∧
      ∫ x in U, discreteLaplacian w h x * φ x = ∫ x in U, w x * discreteLaplacian φ h x := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ; set K := tsupport φ; set L := cthickening δ K
  have hL_comp : IsCompact L := hφc.cthickening
  have hshift_mem : ∀ (i : Fin n) (s : ℝ), |s| ≤ δ → ∀ x ∈ K, x + s • b i ∈ L := fun i s hs x hx ↦
    mem_cthickening_of_dist_le (x + s • b i) x δ K hx (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b.norm_eq_one i, mul_one]
      exact hs)
  have hnot_mem_K : ∀ (i : Fin n) (s : ℝ), |s| ≤ δ → ∀ x ∉ L, x + s • b i ∉ K :=
    fun i s hs x hxL hxK ↦ hxL (by
      rw [show x = (x + s • b i) + (-s) • b i by simp [neg_smul]]
      exact hshift_mem i (-s) (by rwa [abs_neg]) _ hxK)
  have hshift_mul : ∀ (i : Fin n) (s : ℝ), |s| ≤ δ →
      Continuous (fun x ↦ w (x + s • b i) * φ x) ∧
      Integrable (fun x ↦ w (x + s • b i) * φ x) volume := fun i s hs ↦ by
    have hc := continuous_mul_of_continuousOn_tsupport
      (hU.preimage (continuous_id.add continuous_const))
      (hw_cont.comp (continuous_id.add continuous_const).continuousOn (fun _ hy ↦ hy))
      hφ.continuous (fun x hx ↦ hδU (hshift_mem i s hs x hx))
    exact ⟨hc, hc.integrable_of_hasCompactSupport hφc.mul_left⟩
  have hmul_shift : ∀ (i : Fin n) (s : ℝ), |s| ≤ δ →
      Continuous (fun x ↦ w x * φ (x + s • b i)) ∧
      Integrable (fun x ↦ w x * φ (x + s • b i)) volume := fun i s hs ↦ by
    have htsupp : tsupport (fun x ↦ φ (x + s • b i)) ⊆ L :=
      closure_minimal (fun x hx ↦ by_contra fun hxL ↦
        hx (image_eq_zero_of_notMem_tsupport (hnot_mem_K i s hs x hxL))) hL_comp.isClosed
    have hc := continuous_mul_of_continuousOn_tsupport hU hw_cont
      (hφ.continuous.comp (continuous_id.add continuous_const)) (htsupp.trans hδU)
    exact ⟨hc, hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      hL_comp fun x hx ↦ htsupp (subset_tsupport _ (fun h0 ↦ hx (by simp [h0]))))⟩
  have hδ0 : (0 : ℝ) ≤ δ := hh_pos.le.trans hh_le
  have habs_h : |h| ≤ δ := by rwa [abs_of_pos hh_pos]
  have habs_nh : |-h| ≤ δ := by rwa [abs_neg, abs_of_pos hh_pos]
  have hterm_cL : ∀ i : Fin n,
      Continuous (fun x ↦ (w (x + h • b i) - 2 * w x + w (x - h • b i)) / h ^ 2 * φ x) ∧
      Integrable (fun x ↦ (w (x + h • b i) - 2 * w x + w (x - h • b i)) / h ^ 2 * φ x) volume :=
    fun i ↦ by
      have h1 := hshift_mul i h habs_h; have h0 := hshift_mul i 0 (by simpa using hδ0)
      have h2 := hshift_mul i (-h) habs_nh
      simp only [zero_smul, add_zero] at h0; simp only [neg_smul, ← sub_eq_add_neg] at h2
      rw [show (fun x ↦ (w (x + h • b i) - 2 * w x + w (x - h • b i)) / h ^ 2 * φ x) =
        fun x ↦ (h ^ 2)⁻¹ * ((w (x + h • b i) * φ x - 2 * (w x * φ x)) + w (x - h • b i) * φ x)
        from funext fun x ↦ by ring]
      exact ⟨continuous_const.mul ((h1.1.sub (continuous_const.mul h0.1)).add h2.1),
        ((h1.2.sub (h0.2.const_mul 2)).add h2.2).const_mul _⟩
  have hterm_cR : ∀ i : Fin n,
      Continuous (fun x ↦ w x * ((φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2)) ∧
      Integrable (fun x ↦ w x * ((φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2)) volume :=
    fun i ↦ by
      have hp := hmul_shift i h habs_h; have h0 := hshift_mul i 0 (by simpa using hδ0)
      have hm := hmul_shift i (-h) habs_nh
      simp only [zero_smul, add_zero] at h0; simp only [neg_smul, ← sub_eq_add_neg] at hm
      rw [show (fun x ↦ w x * ((φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2)) =
        fun x ↦ (h ^ 2)⁻¹ * ((w x * φ (x + h • b i) - 2 * (w x * φ x)) + w x * φ (x - h • b i))
        from funext fun x ↦ by ring]
      exact ⟨continuous_const.mul ((hp.1.sub (continuous_const.mul h0.1)).add hm.1),
        ((hp.2.sub (h0.2.const_mul 2)).add hm.2).const_mul _⟩
  have hcontL : Continuous (fun x ↦ discreteLaplacian w h x * φ x) := by
    simpa only [discreteLaplacian, Finset.sum_mul] using
      continuous_finsetSum _ fun i _ ↦ (hterm_cL i).1
  have hcontR : Continuous (fun x ↦ w x * discreteLaplacian φ h x) := by
    simpa only [discreteLaplacian, Finset.mul_sum] using
      continuous_finsetSum _ fun i _ ↦ (hterm_cR i).1
  refine ⟨hcontL, hcontR, hcontL.integrable_of_hasCompactSupport hφc.mul_left, ?_⟩
  have hLHS : ∫ x in U, discreteLaplacian w h x * φ x = ∫ x, discreteLaplacian w h x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hxK ↦ hxU (hφs hxK)), mul_zero]
  have hRHS : ∫ x in U, w x * discreteLaplacian φ h x = ∫ x, w x * discreteLaplacian φ h x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
      have hxL : x ∉ L := fun hL ↦ hxU (hδU hL)
      have h0 : discreteLaplacian φ h x = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hp := image_eq_zero_of_notMem_tsupport (hnot_mem_K i h habs_h x hxL)
        have hm : φ (x - h • b i) = 0 := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact image_eq_zero_of_notMem_tsupport (hnot_mem_K i (-h) habs_nh x hxL)
        have h0' := image_eq_zero_of_notMem_tsupport (fun hxK ↦ hxU (hφs hxK))
        change (φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2 = 0
        rw [hp, hm, h0']; ring
      rw [h0, mul_zero]
  rw [hLHS, hRHS]; simp only [discreteLaplacian, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ (hterm_cL i).2),
    integral_finsetSum _ (fun i _ ↦ (hterm_cR i).2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := (hshift_mul i h habs_h).2; have hp := (hmul_shift i h habs_h).2
  have h0 : Integrable (fun x ↦ w x * φ x) volume := by
    simpa only [zero_smul, add_zero] using (hshift_mul i 0 (by simpa using hδ0)).2
  have h2 : Integrable (fun x ↦ w (x - h • b i) * φ x) volume := by
    simpa only [neg_smul, ← sub_eq_add_neg] using (hshift_mul i (-h) habs_nh).2
  have hm : Integrable (fun x ↦ w x * φ (x - h • b i)) volume := by
    simpa only [neg_smul, ← sub_eq_add_neg] using (hmul_shift i (-h) habs_nh).2
  have h10 : Integrable (fun x ↦ w (x + h • b i) * φ x - 2 * (w x * φ x)) volume :=
    h1.sub (h0.const_mul 2)
  have hp0 : Integrable (fun x ↦ w x * φ (x + h • b i) - 2 * (w x * φ x)) volume :=
    hp.sub (h0.const_mul 2)
  have hshift1 : ∫ x, w (x + h • b i) * φ x = ∫ x, w x * φ (x - h • b i) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun x ↦ w x * φ (x - h • b i)) (h • b i)
  have hshift2 : ∫ x, w (x - h • b i) * φ x = ∫ x, w x * φ (x + h • b i) := by
    simpa only [sub_add_cancel] using
      integral_sub_right_eq_self (fun x ↦ w x * φ (x + h • b i)) (h • b i)
  change ∫ x, (w (x + h • b i) - 2 * w x + w (x - h • b i)) / h ^ 2 * φ x =
    ∫ x, w x * ((φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2)
  rw [show (fun x ↦ (w (x + h • b i) - 2 * w x + w (x - h • b i)) / h ^ 2 * φ x) =
        fun x ↦ (h ^ 2)⁻¹ * ((w (x + h • b i) * φ x - 2 * (w x * φ x)) + w (x - h • b i) * φ x)
        from funext fun x ↦ by ring,
      show (fun x ↦ w x * ((φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2)) =
        fun x ↦ (h ^ 2)⁻¹ * ((w x * φ (x + h • b i) - 2 * (w x * φ x)) + w x * φ (x - h • b i))
        from funext fun x ↦ by ring,
      integral_const_mul, integral_const_mul, integral_add h10 h2, integral_sub h1 (h0.const_mul 2),
      integral_add hp0 hm, integral_sub hp (h0.const_mul 2), hshift1, hshift2]
  ring

/-- Pointwise convergence of the discrete Laplacian of a `C²` function to its Laplacian. -/
private lemma tendsto_discreteLaplacian_of_contDiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : ℕ → ℝ} (hφ2 : ContDiff ℝ 2 φ) (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ discreteLaplacian φ (h k) x) atTop (𝓝 (Δ φ x)) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  have hterm : ∀ i : Fin n,
      Tendsto (fun k ↦ (φ (x + h k • b i) - 2 * φ x + φ (x - h k • b i)) / (h k) ^ 2)
        atTop (𝓝 (fderiv ℝ (fderiv ℝ φ) x (b i) (b i))) := fun i ↦ by
    rw [Metric.tendsto_nhds]; intro η hη
    have hc : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (b i) (b i)) x :=
      ((hD2_cont.clm_apply continuous_const).clm_apply continuous_const).continuousAt
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hc η hη
    filter_upwards [hh_lim.eventually (Metric.ball_mem_nhds 0 hρ)] with k hk
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_secondFDeriv_eq_secondDiff hφ2 x (b i) (hh_pos k)
    rw [hξ_eq]; refine hρ_ball ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b.norm_eq_one i, mul_one]
    have hlt : h k < ρ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hh_pos k)] using hk
    exact (abs_lt.mpr ⟨hξ.1, hξ.2⟩).trans hlt
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hterm i
  have hgoal : (∑ i : Fin n, iteratedFDeriv ℝ 2 φ x ![b i, b i]) =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (b i) (b i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [iteratedFDeriv_two_apply]; rfl
  dsimp only; rw [hgoal]; exact hsum

private lemma discreteLaplacian_abs_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ h C₂ : ℝ} (hφ2 : ContDiff ℝ 2 φ)
    (hC₂ : ∀ y ∈ cthickening (2 * δ) (tsupport φ), ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂)
    (hh_pos : 0 < h) (hh_le : h ≤ δ) (x : EuclideanSpace ℝ (Fin n)) :
    |discreteLaplacian φ h x| ≤ (n : ℝ) * max C₂ 0 ∧
      (x ∉ cthickening δ (tsupport φ) → discreteLaplacian φ h x = 0) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hnotK : ∀ i : Fin n, ∀ s : ℝ, |s| ≤ δ →
      x ∉ cthickening δ (tsupport φ) → x + s • b i ∉ tsupport φ := fun i s hs hxL hmem ↦
    hxL (mem_cthickening_of_dist_le x (x + s • b i) δ (tsupport φ) hmem (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        b.norm_eq_one i, mul_one]; exact hs))
  have hzero : x ∉ cthickening δ (tsupport φ) → discreteLaplacian φ h x = 0 := fun hxL ↦
    Finset.sum_eq_zero fun i _ ↦ by
      have hp := image_eq_zero_of_notMem_tsupport
        (hnotK i h (by rw [abs_of_pos hh_pos]; exact hh_le) hxL)
      have hm : φ (x - h • b i) = 0 := by
        rw [sub_eq_add_neg, ← neg_smul]
        exact image_eq_zero_of_notMem_tsupport
          (hnotK i (-h) (by rw [abs_neg, abs_of_pos hh_pos]; exact hh_le) hxL)
      have h0' := image_eq_zero_of_notMem_tsupport (fun hxK ↦ hxL (self_subset_cthickening _ hxK))
      rw [hp, hm, h0']; ring
  refine ⟨?_, hzero⟩
  by_cases hxL : x ∈ cthickening δ (tsupport φ)
  · calc |discreteLaplacian φ h x|
        ≤ ∑ i : Fin n, |(φ (x + h • b i) - 2 * φ x + φ (x - h • b i)) / h ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, max C₂ 0 := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_secondFDeriv_eq_secondDiff hφ2 x (b i) hh_pos
          rw [hξ_eq, ← Real.norm_eq_abs]
          have h1 := ContinuousLinearMap.le_opNorm
            (fderiv ℝ (fderiv ℝ φ) (x + ξ • b i) (b i)) (b i)
          have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ φ) (x + ξ • b i)) (b i)
          rw [b.norm_eq_one i, mul_one] at h1 h2
          have hmem2 : x + ξ • b i ∈ cthickening (2 * δ) (tsupport φ) := by
            have hd1 : infEDist x (tsupport φ) ≤ ENNReal.ofReal δ := by
              simpa [cthickening, mem_ofPred_eq] using hxL
            have hξ_le : dist (x + ξ • b i) x ≤ δ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, b.norm_eq_one i,
                mul_one]; exact (abs_lt.mpr ⟨hξ.1, hξ.2⟩).le.trans hh_le
            have hd2 : infEDist (x + ξ • b i) (tsupport φ) ≤ ENNReal.ofReal (2 * δ) := by
              have hδ0 : 0 ≤ δ := hh_pos.le.trans hh_le
              calc infEDist (x + ξ • b i) (tsupport φ)
                  ≤ edist (x + ξ • b i) x + infEDist x (tsupport φ) :=
                    infEDist_le_edist_add_infEDist
                _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ :=
                    add_le_add (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hξ_le) hd1
                _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ0 hδ0, two_mul]
            simpa [cthickening, mem_ofPred_eq] using hd2
          exact h1.trans (h2.trans ((hC₂ _ hmem2).trans (le_max_left _ _)))
      _ = (n : ℝ) * max C₂ 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [hzero hxL, abs_zero]; exact mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)

private lemma tendsto_setIntegral_mul_discreteLaplacian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ} {δ C₂ M_w : ℝ}
    {h : ℕ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hC₂ : ∀ y ∈ cthickening (2 * δ) (tsupport φ), ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂)
    (hM_w : ∀ x ∈ cthickening δ (tsupport φ), |w x| ≤ M_w)
    (hh_pos : ∀ k, 0 < h k) (hh_le : ∀ k, h k ≤ δ) (hh_lim : Tendsto h atTop (𝓝 0))
    (hcontR : ∀ k, Continuous (fun x ↦ w x * discreteLaplacian φ (h k) x)) :
    Tendsto (fun k ↦ ∫ x in U, w x * discreteLaplacian φ (h k) x) atTop
      (𝓝 (∫ x in U, w x * Δ φ x)) := by
  have hL_comp : IsCompact (cthickening δ (tsupport φ)) := hφc.cthickening
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hB_int : Integrable
      ((cthickening δ (tsupport φ)).indicator
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ max M_w 0 * ((n : ℝ) * max C₂ 0)))
      (volume.restrict U) :=
    ((continuousOn_const.integrableOn_compact hL_comp).integrable_indicator
      hL_comp.measurableSet).restrict
  have hbound : ∀ k, ∀ᵐ x ∂(volume.restrict U),
      ‖w x * discreteLaplacian φ (h k) x‖ ≤
        (cthickening δ (tsupport φ)).indicator
          (fun _ ↦ max M_w 0 * ((n : ℝ) * max C₂ 0)) x := fun k ↦ .of_forall fun x ↦ by
    obtain ⟨hle, h0⟩ := discreteLaplacian_abs_le hφ2 hC₂ (hh_pos k) (hh_le k) x
    by_cases hxL : x ∈ cthickening δ (tsupport φ)
    · rw [Set.indicator_of_mem hxL, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hM_w x hxL).trans (le_max_left _ _)) hle (abs_nonneg _)
        (le_max_right _ _)
    · rw [h0 hxL, mul_zero, norm_zero, Set.indicator_of_notMem hxL]
  have hpt : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k ↦ w x * discreteLaplacian φ (h k) x) atTop (𝓝 (w x * Δ φ x)) :=
    .of_forall fun x ↦
      tendsto_const_nhds.mul (tendsto_discreteLaplacian_of_contDiff hφ2 hh_pos hh_lim x)
  exact tendsto_integral_of_dominated_convergence
    ((cthickening δ (tsupport φ)).indicator fun _ ↦ max M_w 0 * ((n : ℝ) * max C₂ 0))
    (fun k ↦ (hcontR k).aestronglyMeasurable) hB_int hbound hpt

private lemma integrableOn_and_setIntegral_le_of_tendsto_ae_nonneg {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hF_cont : ∀ k, Continuous (F k)) (hF_int : ∀ k, Integrable (F k) volume)
    (hF_nonneg : ∀ k x, 0 ≤ F k x) (hG_nonneg : ∀ x, 0 ≤ G x)
    (hG_ae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)))
    (hlim : Tendsto (fun k ↦ ∫ x in U, F k x) atTop (𝓝 L)) :
    IntegrableOn G U volume ∧ ∫ x in U, G x ≤ L := by
  have hmeas : AEStronglyMeasurable G (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hF_cont k).aestronglyMeasurable) hG_ae
  have hL0 : 0 ≤ L := ge_of_tendsto hlim (.of_forall fun k ↦ integral_nonneg (hF_nonneg k))
  have hfatou : ∫⁻ x in U, ENNReal.ofReal (G x) ≤ ENNReal.ofReal L := by
    have heq : (fun k ↦ ∫⁻ x in U, ENNReal.ofReal (F k x)) =
        fun k ↦ ENNReal.ofReal (∫ x in U, F k x) := funext fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hF_int k).integrableOn
        (.of_forall (hF_nonneg k))).symm
    have hlim_lint : Tendsto (fun k ↦ ∫⁻ x in U, ENNReal.ofReal (F k x)) atTop
        (𝓝 (ENNReal.ofReal L)) := by
      rw [heq]; exact (ENNReal.continuous_ofReal.tendsto L).comp hlim
    calc ∫⁻ x in U, ENNReal.ofReal (G x)
        = ∫⁻ x in U, liminf (fun k ↦ ENNReal.ofReal (F k x)) atTop :=
          lintegral_congr_ae (hG_ae.mono fun x hx ↦
            ((ENNReal.continuous_ofReal.tendsto (G x)).comp hx).liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ x in U, ENNReal.ofReal (F k x)) atTop :=
          lintegral_liminf_le fun k ↦ (hF_cont k).measurable.ennreal_ofReal
      _ = ENNReal.ofReal L := hlim_lint.liminf_eq
  have hint : IntegrableOn G U volume := ⟨hmeas, by
    rw [HasFiniteIntegral]; simp_rw [fun x ↦ Real.eNorm_eq_ofReal (hG_nonneg x)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hL0,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hG_nonneg)]; exact hfatou

private lemma discreteLaplacian_mul_nonneg_of_convexOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ} {δ h : ℝ}
    (hw : ConvexOn ℝ U w) (hδU : cthickening δ (tsupport φ) ⊆ U) (hφ0 : ∀ x, 0 ≤ φ x)
    (hh_pos : 0 < h) (hh_le : h ≤ δ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ discreteLaplacian w h x * φ x := by
  by_cases hxK : x ∈ tsupport φ
  · refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ div_nonneg ?_ (sq_nonneg _)) (hφ0 x)
    have hp : x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ U := hδU (mem_cthickening_of_dist_le
      (x + h • EuclideanSpace.basisFun (Fin n) ℝ i) x δ (tsupport φ) hxK (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos,
          (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one]; exact hh_le))
    have hm : x - h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ U := hδU (mem_cthickening_of_dist_le
      (x - h • EuclideanSpace.basisFun (Fin n) ℝ i) x δ (tsupport φ) hxK (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hh_pos, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, mul_one]
        exact hh_le))
    have hmid := hw.2 hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hpt : (1 / 2 : ℝ) • (x + h • EuclideanSpace.basisFun (Fin n) ℝ i) +
        (1 / 2 : ℝ) • (x - h • EuclideanSpace.basisFun (Fin n) ℝ i) = x := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hmid; linarith only [hmid]
  · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]

private lemma integrableOn_and_setIntegral_mul_laplacian_ge_of_convexOn_aux {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ} {δ C₂ M_w : ℝ}
    (hU : IsOpen U) (hw : ConvexOn ℝ U w) (hw_cont : ContinuousOn w U)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hδ_pos : 0 < δ) (hδU : cthickening δ (tsupport φ) ⊆ U)
    (hC₂ : ∀ y ∈ cthickening (2 * δ) (tsupport φ), ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂)
    (hM_w : ∀ x ∈ cthickening δ (tsupport φ), |w x| ≤ M_w) :
    IntegrableOn (fun x ↦ alexandrovLaplacian U w x * φ x) U volume ∧
      ∫ x in U, alexandrovLaplacian U w x * φ x ≤ ∫ x in U, w x * Δ φ x := by
  let h : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
  have hh_pos : ∀ k, 0 < h k := fun k ↦ by positivity
  have hh_le : ∀ k, h k ≤ δ := fun k ↦
    div_le_self hδ_pos.le (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ k, Continuous (fun x ↦ discreteLaplacian w (h k) x * φ x) ∧
      Continuous (fun x ↦ w x * discreteLaplacian φ (h k) x) ∧
      Integrable (fun x ↦ discreteLaplacian w (h k) x * φ x) volume ∧
      ∫ x in U, discreteLaplacian w (h k) x * φ x =
        ∫ x in U, w x * discreteLaplacian φ (h k) x :=
    fun k ↦ discreteLaplacian_integral_eq hU hw_cont hφ hφc hφs hδU (hh_pos k) (hh_le k)
  have hRHS_tendsto := tendsto_setIntegral_mul_discreteLaplacian (U := U) hφ hφc hC₂ hM_w
    hh_pos hh_le hh_lim (fun k ↦ (hstep k).2.1)
  have hLHS_eq : (fun k ↦ ∫ x in U, discreteLaplacian w (h k) x * φ x) =
      fun k ↦ ∫ x in U, w x * discreteLaplacian φ (h k) x := funext fun k ↦ (hstep k).2.2.2
  have hLHS_tendsto : Tendsto (fun k ↦ ∫ x in U, discreteLaplacian w (h k) x * φ x) atTop
      (𝓝 (∫ x in U, w x * Δ φ x)) := by rw [hLHS_eq]; exact hRHS_tendsto
  have hΔw_ae : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k ↦ discreteLaplacian w (h k) x * φ x) atTop
        (𝓝 (alexandrovLaplacian U w x * φ x)) := by
    filter_upwards [ae_restrict_of_ae (ae_alexandrov_expansion_of_convexOn hw),
      ae_restrict_mem hU.measurableSet] with x hx hxU
    have hlim : Tendsto (fun k ↦ discreteLaplacian w (h k) x) atTop
        (𝓝 (alexandrovLaplacian U w x)) := by
      rw [alexandrovLaplacian_def, trace_eq_sum_inner_basisFun]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_secondDiff_of_isLittleO (hx hxU).2 hh_pos hh_lim
    exact hlim.mul tendsto_const_nhds
  exact integrableOn_and_setIntegral_le_of_tendsto_ae_nonneg (fun k ↦ (hstep k).1)
    (fun k ↦ (hstep k).2.2.1)
    (fun k x ↦ discreteLaplacian_mul_nonneg_of_convexOn hw hδU hφ0 (hh_pos k) (hh_le k) x)
    (fun x ↦ mul_nonneg (alexandrovLaplacian_nonneg U w x) (hφ0 x)) hΔw_ae hLHS_tendsto

private lemma integrableOn_and_setIntegral_mul_laplacian_ge_of_convexOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hw : ConvexOn ℝ U w) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hφ0 : ∀ x, 0 ≤ φ x) :
    IntegrableOn (fun x ↦ alexandrovLaplacian U w x * φ x) U volume ∧
      ∫ x in U, alexandrovLaplacian U w x * φ x ≤ ∫ x in U, w x * Δ φ x := by
  have hw_cont : ContinuousOn w U := by
    have h := hw.locallyLipschitzOn_interior.continuousOn; rwa [hU.interior_eq] at h
  obtain ⟨δ, hδ_pos, hδU⟩ := hφc.exists_cthickening_subset_open hU hφs
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((hφ.of_le (by simp) : ContDiff ℝ 2 φ).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero
  obtain ⟨C₂, hC₂⟩ :=
    (hφc.cthickening (r := 2 * δ)).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ))
      hD2.continuousOn
  obtain ⟨M_w, hM_w⟩ := (hφc.cthickening (r := δ)).exists_bound_of_continuousOn (hw_cont.mono hδU)
  exact integrableOn_and_setIntegral_mul_laplacian_ge_of_convexOn_aux hU hw hw_cont hφ hφc hφs
    hφ0 hδ_pos hδU hC₂ (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM_w x hx)

/-- For a convex function `w` on an open convex subset `U ⊆ ℝⁿ` and a nonnegative smooth
compactly supported test function `φ` with `tsupport φ ⊆ U`, the product
`alexandrovLaplacian U w * φ` is integrable on `U`. -/
theorem integrableOn_alexandrovLaplacian_mul_of_convexOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hw : ConvexOn ℝ U w) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hφ0 : ∀ x, 0 ≤ φ x) :
    IntegrableOn (fun x ↦ alexandrovLaplacian U w x * φ x) U volume :=
  (integrableOn_and_setIntegral_mul_laplacian_ge_of_convexOn hU hw hφ hφc hφs hφ0).1

/-- **Distributional Laplacian lower bound for convex functions**: for a convex function `w` on an
open convex subset `U ⊆ ℝⁿ` and a nonnegative smooth compactly supported test function `φ` with
`tsupport φ ⊆ U`, the Alexandrov Laplacian is bounded above by the distributional Laplacian:
`∫ x in U, alexandrovLaplacian U w x * φ x ≤ ∫ x in U, w x * Δ φ x`. -/
theorem setIntegral_mul_laplacian_ge_of_convexOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hw : ConvexOn ℝ U w) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x in U, alexandrovLaplacian U w x * φ x ≤ ∫ x in U, w x * Δ φ x :=
  (integrableOn_and_setIntegral_mul_laplacian_ge_of_convexOn hU hw hφ hφc hφs hφ0).2

end ConvexDistributional

/-! ### Section 3: Ishii's Viscosity-to-Distributional Theorem -/

section IshiiTheorem

private lemma integrable_and_integral_inner_gradient_mul_of_locallyLipschitzOn {n : ℕ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) u)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ⟪x, ∇ u x⟫_ℝ * φ x) volume ∧
      ∫ x, ⟪x, ∇ u x⟫_ℝ * φ x = -∫ x, u x * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hweak : TauCeti.HasWeakFDerivOn volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) u (fderiv ℝ u) :=
    hu.hasWeakFDerivOn_fderiv
  have hcoord : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ⟪x, ∇ f x⟫_ℝ = ∑ i : Fin n, x i * fderiv ℝ f x (b i) := fun f x ↦ by
    rw [real_inner_comm, inner_gradient_left]
    have hx : x = ∑ i : Fin n, x i • b i := by
      ext j; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hx]
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  let ψ : Fin n → 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun i ↦
    ⟨fun x ↦ x i * φ x, (EuclideanSpace.proj i).contDiff.mul hφ, hφc.mul_left, Set.subset_univ _⟩
  have hline_ψ : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      lineDeriv ℝ (ψ i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) =
        φ x + x i * fderiv ℝ φ x (b i) := fun i x ↦ by
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).fun_mul
      ((hφ.differentiable (by simp) x).hasFDerivAt)
    have hψ_coe : (ψ i : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) y * φ y := rfl
    rw [hψ_coe, (hd.hasLineDerivAt (b i)).lineDeriv]
    simp [b, EuclideanSpace.basisFun_apply, add_comm]
  have hint_i : ∀ i : Fin n, Integrable (fun x ↦ (x i * φ x) * fderiv ℝ u x (b i)) volume :=
    fun i ↦ by
      change Integrable (fun x ↦ (ψ i : EuclideanSpace ℝ (Fin n) → ℝ) x • fderiv ℝ u x (b i))
        volume
      exact (ψ i).integrable_smul (hweak.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
  have hint_rhs_i : ∀ i : Fin n,
      Integrable (fun x ↦ (φ x + x i * fderiv ℝ φ x (b i)) * u x) volume := fun i ↦
    ((hφ.continuous.add ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))).mul
      (continuousOn_univ.mp hu.continuousOn)).integrable_of_hasCompactSupport
        ((hφc.add ((hφc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left)).mul_right)
  have hibp_i : ∀ i : Fin n,
      ∫ x, (x i * φ x) * fderiv ℝ u x (b i) =
        -∫ x, (φ x + x i * fderiv ℝ φ x (b i)) * u x := fun i ↦ by
    have h := (hweak.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    simp only [hline_ψ i, smul_eq_mul] at h
    change _ = -∫ x, (x i * φ x) * fderiv ℝ u x (b i) at h; linarith
  have hsum_lhs : (fun x ↦ ⟪x, ∇ u x⟫_ℝ * φ x) =
      fun x ↦ ∑ i : Fin n, (x i * φ x) * fderiv ℝ u x (b i) :=
    funext fun x ↦ by rw [hcoord u x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_rhs : (fun x ↦ u x * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ)) =
      fun x ↦ ∑ i : Fin n, (φ x + x i * fderiv ℝ φ x (b i)) * u x :=
    funext fun x ↦ by rw [hcoord φ x, ← Finset.sum_mul, Finset.sum_add_distrib]; simp [mul_comm]
  refine ⟨hsum_lhs ▸ integrable_finsetSum _ fun i _ ↦ hint_i i, ?_⟩
  rw [hsum_lhs, hsum_rhs, integral_finsetSum _ (fun i _ ↦ hint_i i),
    integral_finsetSum _ (fun i _ ↦ hint_rhs_i i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hibp_i i

private lemma upperSemijet_ineq_of_isViscositySubsolution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Δ φ x₀ + α * ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀) :
    ∀ y ∈ Ω, ∀ (p : EuclideanSpace ℝ (Fin n))
      (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (p, X) ∈ upperSemijet Ω v y →
        0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) + α * ⟪y, p⟫_ℝ + lam * v y := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun x r p X ↦ -(LinearMap.trace ℝ _ (X : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
      α * ⟪x, p⟫_ℝ + lam * r)
  have hF_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have htr : Continuous (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        LinearMap.trace ℝ _ (X : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
      rw [show (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
          LinearMap.trace ℝ _ (X : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
          fun X ↦ ∑ i : Fin n, ⟪X (EuclideanSpace.basisFun (Fin n) ℝ i),
            EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ from funext trace_eq_sum_inner_basisFun]
      exact continuous_finsetSum _ fun i _ ↦
        ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.basisFun (Fin n) ℝ i)).continuous).inner
          continuous_const
    exact (((htr.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).add
      (continuous_const.mul (continuous_fst.inner
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).neg
  have h1 : ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x → TouchesFromAboveOn Ω v φ x →
        F x (v x) (∇ φ x) (hessianOperator φ x) ≤ 0 := fun x hx φ hφ ht ↦ by
    have h0 := hvisc x hx φ hφ ht; rw [touchesFromAboveOn_iff] at ht
    simp only [F, ← laplacian_eq_trace_hessianOperator, ht.2.1]; linarith
  have h3 := ((tfae_viscositySubsolution hF_cont).out 1 3).mp h1
  intro y hy p X hjet; have hle := h3 y hy p X hjet
  simp only [F, neg_nonpos] at hle; exact hle

private lemma ae_ineq_of_supConvOn {n : ℕ}
    {Ω K U V : Set (EuclideanSpace ℝ (Fin n))} {α lam M ε η : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hα : α ≤ 0) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 ψ x₀ → TouchesFromAboveOn Ω v ψ x₀ →
        0 ≤ Δ ψ x₀ + α * ⟪x₀, ∇ ψ x₀⟫_ℝ + lam * ψ x₀)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKΩ : K ⊆ Ω)
    (hV_open : IsOpen V) (hVK : V ⊆ K) (hUV : U ⊆ V)
    (hM : ∀ z ∈ K, |v z| ≤ M) (hε : 0 < ε)
    (hdisp : ∀ x ∈ U, ∀ y ∈ K, ‖x - y‖ ≤ Real.sqrt (4 * ε * M) → y ∈ V ∧ |v y - v x| ≤ η) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U →
      0 ≤ alexandrovLaplacian Set.univ (fun z ↦ supConvOn K v ε z + ‖z‖ ^ 2 / (2 * ε)) x -
        (n : ℝ) / ε + α * ⟪x, ∇ (supConvOn K v ε) x⟫_ℝ + lam * v x + |lam| * η := by
  set vε := supConvOn K v ε
  set wε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ vε x + ‖x‖ ^ 2 / (2 * ε)
  have hM_up : ∀ z ∈ K, v z ≤ M := fun z hz ↦ (abs_le.mp (hM z hz)).2
  have hwε_conv : ConvexOn ℝ Set.univ wε := convexOn_supConvOn_add_sq hK_ne hε hM_up
  have hjet_visc := upperSemijet_ineq_of_isViscositySubsolution hvisc
  filter_upwards [ae_alexandrov_expansion_of_convexOn hwε_conv] with x hx hxU
  obtain ⟨hdw, hTw⟩ := hx (mem_univ x); set A := alexandrovHessian Set.univ wε x
  have hApos := isPositive_alexandrovHessian Set.univ wε x
  have hq_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 / (2 * ε))
      ((1 / ε) • x) x := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 / (2 * ε)) =
      fun z ↦ (2 * ε)⁻¹ * ‖z‖ ^ 2 from funext fun z ↦ by ring]
    refine (((hasFDerivAt_id x).norm_sq).const_mul (2 * ε)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hε.ne']
  have hdvε : DifferentiableAt ℝ vε x := by
    have h := hdw.sub hq_grad.differentiableAt
    rwa [show (wε - fun z ↦ ‖z‖ ^ 2 / (2 * ε)) = vε by funext z; simp [wε]] at h
  set p := ∇ vε x
  have hgrad_w : ∇ wε x = p + (1 / ε) • x := by
    have hsum : HasFDerivAt wε (InnerProductSpace.toDual ℝ _ (p + (1 / ε) • x)) x :=
      ((hasGradientAt_iff_hasFDerivAt.mp hdvε.hasGradientAt).add
        (hasGradientAt_iff_hasFDerivAt.mp hq_grad)).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp [InnerProductSpace.toDual_apply_apply, p])
    exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient
  set X := A - (1 / ε) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hXsymm : X.IsSymmetric := by
    have hCid : ((1 / ε) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).IsSymmetric :=
      fun v₁ v₂ ↦ by
        simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using hApos.isSymmetric.sub hCid
  have hrem_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      vε z - vε x - ⟪p, z - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ =
        wε z - wε x - ⟪∇ wε x, z - x⟫_ℝ - ⟪A (z - x), z - x⟫_ℝ / 2 := fun z ↦ by
    have hnorm : ‖z‖ ^ 2 / (2 * ε) - ‖x‖ ^ 2 / (2 * ε) =
        (1 / ε) * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 / (2 * ε) := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
        conv_lhs => rw [show z = x + (z - x) by abel]; rw [norm_add_sq_real]
      rw [hsq]; field_simp [hε.ne']; ring
    have hXeval : ⟪X (z - x), z - x⟫_ℝ = ⟪A (z - x), z - x⟫_ℝ - (1 / ε) * ‖z - x‖ ^ 2 := by
      rw [show X (z - x) = A (z - x) - (1 / ε) • (z - x) by simp [X], inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hweval : ⟪∇ wε x, z - x⟫_ℝ = ⟪p, z - x⟫_ℝ + (1 / ε) * ⟪x, z - x⟫_ℝ := by
      rw [hgrad_w, inner_add_left, real_inner_smul_left]
    simp only [wε, hXeval, hweval]
    linarith [show (1 / 2 : ℝ) * ((1 / ε) * ‖z - x‖ ^ 2) = ‖z - x‖ ^ 2 / (2 * ε) by ring]
  have hjet_vε : (p, X) ∈ upperSemijet V vε x := by
    rw [mem_upperSemijet_iff]; refine ⟨hUV hxU, hXsymm, fun τ hτ ↦ ?_⟩
    rw [hV_open.nhdsWithin_eq (hUV hxU)]; filter_upwards [hTw.bound hτ] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z - x‖), ← hrem_eq z] at hz
    linarith [(abs_le.mp hz).2]
  obtain ⟨y, hyK, hy_eq⟩ := exists_mem_eq_supConvOn hK_comp hK_ne (hv.mono hKΩ) ε x
  obtain ⟨hyV, hvy_close⟩ :=
    hdisp x hxU y hyK (norm_sub_le_sqrt_of_eq_supConvOn hε hM (hVK (hUV hxU)) hyK hy_eq)
  obtain ⟨hy_form, hjet_V, -⟩ :=
    mem_upperSemijet_of_supConvOn hV_open hVK hε hM_up hyV hy_eq hjet_vε
  have hjet_Ω : (p, X) ∈ upperSemijet Ω v y := by
    rw [mem_upperSemijet_iff] at hjet_V ⊢
    refine ⟨hKΩ hyK, hjet_V.2.1, fun τ hτ ↦ ?_⟩
    have h := hjet_V.2.2 τ hτ; rwa [hV_open.nhdsWithin_eq hyV, ← hΩ.nhdsWithin_eq (hKΩ hyK)] at h
  have hsub_y := hjet_visc y (hKΩ hyK) p X hjet_Ω
  have htrX : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) = alexandrovLaplacian Set.univ wε x - (n : ℝ) / ε := by
    rw [alexandrovLaplacian_def, trace_eq_sum_inner_basisFun, trace_eq_sum_inner_basisFun]
    have hterm : ∀ i : Fin n,
        ⟪X (EuclideanSpace.basisFun (Fin n) ℝ i), EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ =
          ⟪A (EuclideanSpace.basisFun (Fin n) ℝ i), EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ -
            1 / ε := fun i ↦ by
      simp only [X, _root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]; rfl
  have hdrift : α * ⟪y, p⟫_ℝ ≤ α * ⟪x, p⟫_ℝ := by
    rw [hy_form, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_add]
    have hneg : α * (ε * ‖p‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hα (mul_nonneg hε.le (sq_nonneg _))
    linarith only [hneg]
  have hlam : lam * v y ≤ lam * v x + |lam| * η := by
    have h1 : lam * (v y - v x) ≤ |lam| * |v y - v x| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |lam| * |v y - v x| ≤ |lam| * η :=
      mul_le_mul_of_nonneg_left hvy_close (abs_nonneg lam)
    linarith only [h1, h2]
  rw [htrX] at hsub_y; linarith only [hsub_y, hdrift, hlam]

private lemma supConvOn_integral_ineq {n : ℕ}
    {Ω K U V : Set (EuclideanSpace ℝ (Fin n))} {α lam M ε η : ℝ}
    {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hα : α ≤ 0) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 ψ x₀ → TouchesFromAboveOn Ω v ψ x₀ →
        0 ≤ Δ ψ x₀ + α * ⟪x₀, ∇ ψ x₀⟫_ℝ + lam * ψ x₀)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKΩ : K ⊆ Ω)
    (hV_open : IsOpen V) (hVK : V ⊆ K) (hUV : U ⊆ V) (hφU : tsupport φ ⊆ U)
    (hM : ∀ z ∈ K, |v z| ≤ M) (hε : 0 < ε)
    (hdisp : ∀ x ∈ U, ∀ y ∈ K, ‖x - y‖ ≤ Real.sqrt (4 * ε * M) → y ∈ V ∧ |v y - v x| ≤ η) :
    0 ≤ (∫ x, supConvOn K v ε x * (Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ))) +
        lam * (∫ x, v x * φ x) + |lam| * η * (∫ x, φ x) := by
  set vε := supConvOn K v ε
  set wε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ vε x + ‖x‖ ^ 2 / (2 * ε)
  have hM_up : ∀ z ∈ K, v z ≤ M := fun z hz ↦ (abs_le.mp (hM z hz)).2
  have hwε_conv : ConvexOn ℝ Set.univ wε := convexOn_supConvOn_add_sq hK_ne hε hM_up
  have hlocLip : LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) vε := by
    intro x₀ _
    obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall x₀
    refine ⟨((max r 0 + 1) / ε).toNNReal, ball x₀ 1,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
      lipschitzOnWith_supConvOn hK_ne hε hM_up (by positivity) fun x hx y hy ↦ ?_⟩
    have h1 : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have h2 : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hr hy
    have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - x₀) (y - x₀)
    linarith [le_max_left r 0]
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (alexandrovLaplacian Set.univ wε x * φ x - ((n : ℝ) / ε) * φ x) +
        α * (⟪x, ∇ vε x⟫_ℝ * φ x) + lam * (v x * φ x) + |lam| * η * φ x := by
    filter_upwards [ae_ineq_of_supConvOn hΩ hα hv hvisc hK_comp hK_ne hKΩ hV_open hVK hUV hM hε
      hdisp] with x hx
    by_cases hxU : x ∈ U
    · linarith [mul_nonneg (hx hxU) (hφ0 x)]
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hxU (hφU h))]
  have h1_int : Integrable (fun x ↦ alexandrovLaplacian Set.univ wε x * φ x) volume := by
    simpa only [integrableOn_univ] using integrableOn_alexandrovLaplacian_mul_of_convexOn
      isOpen_univ hwε_conv hφ hφc (Set.subset_univ _) hφ0
  have h5_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
  have h2_int : Integrable (fun x ↦ ((n : ℝ) / ε) * φ x) volume := h5_int.const_mul _
  obtain ⟨h3_int, h3_ibp⟩ :=
    integrable_and_integral_inner_gradient_mul_of_locallyLipschitzOn hlocLip hφ hφc
  have h4_int : Integrable (fun x ↦ v x * φ x) volume :=
    (continuous_mul_of_continuousOn_tsupport hΩ hv hφ.continuous
      (hφU.trans (hUV.trans (hVK.trans hKΩ)))).integrable_of_hasCompactSupport hφc.mul_left
  have hint_all : 0 ≤ (∫ x, alexandrovLaplacian Set.univ wε x * φ x) -
      ((n : ℝ) / ε) * (∫ x, φ x) + α * (∫ x, ⟪x, ∇ vε x⟫_ℝ * φ x) +
      lam * (∫ x, v x * φ x) + |lam| * η * (∫ x, φ x) := by
    have h0 := integral_nonneg_of_ae hae
    have h12 : Integrable (fun x ↦ alexandrovLaplacian Set.univ wε x * φ x - ((n : ℝ) / ε) * φ x)
        volume := h1_int.sub h2_int
    have h123 : Integrable (fun x ↦
        (alexandrovLaplacian Set.univ wε x * φ x - ((n : ℝ) / ε) * φ x) +
          α * (⟪x, ∇ vε x⟫_ℝ * φ x)) volume := h12.add (h3_int.const_mul α)
    have h1234 : Integrable (fun x ↦
        (alexandrovLaplacian Set.univ wε x * φ x - ((n : ℝ) / ε) * φ x) +
          α * (⟪x, ∇ vε x⟫_ℝ * φ x) + lam * (v x * φ x)) volume := h123.add (h4_int.const_mul lam)
    rw [integral_add h1234 (h5_int.const_mul (|lam| * η)),
      integral_add h123 (h4_int.const_mul lam), integral_add h12 (h3_int.const_mul α),
      integral_sub h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul] at h0
    exact h0
  have hΔ_ineq : ∫ x, alexandrovLaplacian Set.univ wε x * φ x ≤ ∫ x, wε x * Δ φ x := by
    simpa only [setIntegral_univ] using
      setIntegral_mul_laplacian_ge_of_convexOn isOpen_univ hwε_conv hφ hφc (Set.subset_univ _) hφ0
  have hvε_cont : Continuous vε := continuous_supConvOn hK_ne hK_comp.isBounded hε hM_up
  have hvεΔ_int : Integrable (fun x ↦ vε x * Δ φ x) volume :=
    (hvε_cont.mul (hφ.of_le (by simp)).continuous_laplacian).integrable_of_hasCompactSupport
      hφc.laplacian.mul_left
  have hsqΔ_int : Integrable (fun x ↦ ‖x‖ ^ 2 / (2 * ε) * Δ φ x) volume :=
    (((continuous_norm.pow 2).div_const (2 * ε)).mul
      (hφ.of_le (by simp)).continuous_laplacian).integrable_of_hasCompactSupport
      hφc.laplacian.mul_left
  have hwε_split : ∫ x, wε x * Δ φ x = (∫ x, vε x * Δ φ x) + ((n : ℝ) / ε) * ∫ x, φ x := by
    rw [show (fun x ↦ wε x * Δ φ x) = fun x ↦ vε x * Δ φ x + ‖x‖ ^ 2 / (2 * ε) * Δ φ x from
      funext fun x ↦ by simp [wε, add_mul], integral_add hvεΔ_int hsqΔ_int]
    congr 1
    let ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨φ, hφ, hφc, Set.subset_univ _⟩
    have hsq : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set _) :=
      (contDiff_id.norm_sq ℝ).contDiffOn
    have hgreen := hsq.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    have hΔsq : ∀ x : EuclideanSpace ℝ (Fin n), Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x =
        2 * (n : ℝ) := fun x ↦ by
      simpa only [finrank_euclideanSpace_fin] using
        TauCeti.laplacian_norm_sq (E := EuclideanSpace ℝ (Fin n)) x
    simp only [smul_eq_mul, hΔsq] at hgreen
    change (∫ x, Δ φ x * ‖x‖ ^ 2) = ∫ x, φ x * (2 * (n : ℝ)) at hgreen
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 / (2 * ε) * Δ φ x) =
        fun x ↦ (2 * ε)⁻¹ * (Δ φ x * ‖x‖ ^ 2) from funext fun x ↦ by ring,
      integral_const_mul, hgreen, show (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * (2 * (n : ℝ))) =
        fun x ↦ (2 * (n : ℝ)) * φ x from funext fun x ↦ by ring, integral_const_mul]
    field_simp [hε.ne']
  have hvε_drift_int : Integrable (fun x ↦ vε x * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ)) volume :=
    (hvε_cont.mul ((continuous_const.mul hφ.continuous).add
      (continuous_id.inner (hφ.continuous_gradient (by simp))))).integrable_of_hasCompactSupport
      (hφc.mono' fun x hx ↦ by_contra fun hxK ↦ by
        have h1 := image_eq_zero_of_notMem_tsupport hxK
        have hfd : fderiv ℝ φ x = 0 := by
          simpa using (notMem_tsupport_iff_eventuallyEq.mp hxK).fderiv_eq
        exact hx (by simp [h1, hfd]))
  have hcombine : ∫ x, vε x * (Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ)) =
      (∫ x, vε x * Δ φ x) - α * ∫ x, vε x * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ) := by
    rw [show (fun x ↦ vε x * (Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ))) =
        fun x ↦ vε x * Δ φ x - α * (vε x * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ)) from
        funext fun x ↦ by ring,
      integral_sub hvεΔ_int (hvε_drift_int.const_mul α), integral_const_mul]
  change 0 ≤ (∫ x, vε x * (Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ))) +
    lam * (∫ x, v x * φ x) + |lam| * η * (∫ x, φ x)
  rw [hcombine]; rw [h3_ibp] at hint_all; linarith only [hint_all, hΔ_ineq, hwε_split]

/-- **Ishii's theorem for linear elliptic operators with inward radial drift**: if `v` is continuous
on an open set `Ω ⊆ ℝⁿ`, `α ≤ 0`, `lam ∈ ℝ`, and `v` is a viscosity subsolution of
`Δ v + α ⟪x, ∇ v⟫ + lam * v ≥ 0` on `Ω`, then `v` is also a distributional subsolution:
for every nonnegative smooth compactly supported test function `φ` with `tsupport φ ⊆ Ω`,
`0 ≤ ∫ x in Ω, v x * (Δ φ x - α * (n * φ x + ⟪x, ∇ φ x⟫) + lam * φ x)`. -/
theorem isDistributionalSubsolution_of_isViscositySubsolution_laplacian_add_drift {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hα : α ≤ 0) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Δ φ x₀ + α * ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, v x * (Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ) + lam * φ x) := by
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Δ φ x - α * ((n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ)
  have hΨ_zero : ∀ x ∉ tsupport φ, Ψ x = 0 := fun x hx ↦ by
    have h1 := image_eq_zero_of_notMem_tsupport hx
    have hfd : fderiv ℝ φ x = 0 := by simpa using (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq
    have h3 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (TauCeti.tsupport_laplacian_subset φ h))
    simp [Ψ, h1, h3, hfd]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hxΩ ↦ by
    have hxK : x ∉ tsupport φ := fun h ↦ hxΩ (hφs h)
    change v x * (Ψ x + lam * φ x) = 0
    rw [hΨ_zero x hxK, image_eq_zero_of_notMem_tsupport hxK]; ring)]
  by_cases hne : (tsupport φ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ x, v x * (Ψ x + lam * φ x) = 0 := fun x ↦ by
      have hx : x ∉ tsupport φ := by simp [hne]
      simp [hΨ_zero x hx, image_eq_zero_of_notMem_tsupport hx]
    simpa [Ψ] using (show (0 : ℝ) ≤ ∫ x, v x * (Ψ x + lam * φ x) by simp [h0])
  obtain ⟨δ₀, hδ₀_pos, hδ₀Ω⟩ := hφc.exists_cthickening_subset_open hΩ hφs
  set δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  set K : Set (EuclideanSpace ℝ (Fin n)) := cthickening (2 * δ) (tsupport φ)
  set V : Set (EuclideanSpace ℝ (Fin n)) := thickening (2 * δ) (tsupport φ)
  set U : Set (EuclideanSpace ℝ (Fin n)) := thickening δ (tsupport φ)
  have hKΩ : K ⊆ Ω := by
    have h2 : 2 * δ = δ₀ := by simp only [δ]; ring
    simpa only [K, h2] using hδ₀Ω
  have hK_comp : IsCompact K := hφc.cthickening
  have hK_ne : K.Nonempty := hne.mono (self_subset_cthickening _)
  have hV_open : IsOpen V := isOpen_thickening
  have hVK : V ⊆ K := thickening_subset_cthickening _ _
  have hUV : U ⊆ V := thickening_mono (by linarith only [hδ_pos] : δ ≤ 2 * δ) (tsupport φ)
  have hφU : tsupport φ ⊆ U := self_subset_thickening hδ_pos _
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hv.mono hKΩ)
  set M : ℝ := max M₀ 0
  have hM : ∀ z ∈ K, |v z| ≤ M := fun z hz ↦ by
    have h1 : |v z| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ z hz
    exact h1.trans (le_max_left _ _)
  have hΨ_cont : Continuous Ψ :=
    ((hφ.of_le (by simp)).continuous_laplacian).sub (continuous_const.mul
      ((continuous_const.mul hφ.continuous).add
        (continuous_id.inner (hφ.continuous_gradient (by simp)))))
  have hΨ_supp : HasCompactSupport Ψ :=
    hφc.mono' fun x hx ↦ by_contra fun hxK ↦ hx (hΨ_zero x hxK)
  have hΨ_tsupp : tsupport Ψ ⊆ Ω :=
    (closure_minimal (fun x hx ↦ by_contra fun hxK ↦
      (Function.mem_support.mp hx) (hΨ_zero x hxK)) (isClosed_tsupport φ)).trans hφs
  have hvΨ_int : Integrable (fun x ↦ v x * Ψ x) volume :=
    (continuous_mul_of_continuousOn_tsupport hΩ hv hΨ_cont hΨ_tsupp).integrable_of_hasCompactSupport
      hΨ_supp.mul_left
  have hvφ_int : Integrable (fun x ↦ v x * φ x) volume :=
    (continuous_mul_of_continuousOn_tsupport hΩ hv hφ.continuous
      hφs).integrable_of_hasCompactSupport hφc.mul_left
  have hsplit : ∫ x, v x * (Ψ x + lam * φ x) = (∫ x, v x * Ψ x) + lam * ∫ x, v x * φ x := by
    rw [show (fun x ↦ v x * (Ψ x + lam * φ x)) = fun x ↦ v x * Ψ x + lam * (v x * φ x) from
      funext fun x ↦ by ring, integral_add hvΨ_int (hvφ_int.const_mul lam), integral_const_mul]
  change 0 ≤ ∫ x, v x * (Ψ x + lam * φ x); rw [hsplit]
  have hfor_eta : ∀ η > 0,
      0 ≤ (∫ x, v x * Ψ x) + lam * (∫ x, v x * φ x) + |lam| * η * (∫ x, φ x) := by
    intro η hη
    obtain ⟨ρ, hρ_pos, hρ_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous (hv.mono hKΩ)) η hη
    set r : ℝ := min δ ρ; have hr_pos : 0 < r := lt_min hδ_pos hρ_pos
    set ε₁ : ℝ := r ^ 2 / (4 * (M + 1)); have hε₁_pos : 0 < ε₁ := by positivity
    let ε : ℕ → ℝ := fun k ↦ ε₁ / ((k : ℝ) + 2)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
    have hε_lim : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨(by
      simpa [ε] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)), .of_forall hε_pos⟩
    have hsqrt_lt : ∀ k, Real.sqrt (4 * ε k * M) < r := fun k ↦ by
      have hεk_lt : ε k < ε₁ := div_lt_self hε₁_pos (by linarith only [Nat.cast_nonneg (α := ℝ) k])
      have h4 : 4 * ε₁ * (M + 1) = r ^ 2 := by
        have hM1 : (0 : ℝ) < M + 1 := by positivity
        simp only [ε₁]; field_simp [hM1.ne']
      have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
      have h1 : 4 * ε k * M ≤ 4 * ε k * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      have h2 : 4 * ε k * (M + 1) < 4 * ε₁ * (M + 1) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hεk_lt (by norm_num)) (by positivity)
      exact (Real.sqrt_lt' hr_pos).mpr (by linarith only [h1, h2, h4])
    have hstep : ∀ k, 0 ≤ (∫ x, supConvOn K v (ε k) x * Ψ x) +
        lam * (∫ x, v x * φ x) + |lam| * η * (∫ x, φ x) := fun k ↦
      supConvOn_integral_ineq hΩ hα hv hvisc hφ hφc hφ0 hK_comp hK_ne hKΩ hV_open hVK hUV hφU
        hM (hε_pos k) fun x hxU y hyK hxy ↦ by
          have hxy_lt := hxy.trans_lt (hsqrt_lt k); refine ⟨?_, ?_⟩
          · rw [mem_thickening_iff] at hxU ⊢; obtain ⟨z, hz, hxz⟩ := hxU
            have hxy_δ : dist y x < δ := by
              rw [dist_comm, dist_eq_norm]; exact hxy_lt.trans_le (min_le_left _ _)
            exact ⟨z, hz, by linarith only [dist_triangle y x z, hxz, hxy_δ]⟩
          · have hdist_ρ : dist y x < ρ := by
              rw [dist_comm, dist_eq_norm]; exact hxy_lt.trans_le (min_le_right _ _)
            exact (by simpa [Real.dist_eq] using hρ_unif y hyK x (hVK (hUV hxU)) hdist_ρ :
              |v y - v x| < η).le
    have hlim : Tendsto (fun k ↦ ∫ x, supConvOn K v (ε k) x * Ψ x) atTop (𝓝 (∫ x, v x * Ψ x)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ M * |Ψ x|)
        (fun k ↦ ((continuous_supConvOn hK_ne hK_comp.isBounded (hε_pos k)
          (fun z hz ↦ (abs_le.mp (hM z hz)).2)).mul hΨ_cont).aestronglyMeasurable)
        ((hΨ_cont.abs.integrable_of_hasCompactSupport hΨ_supp.abs).const_mul M)
        (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · by_cases hxK : x ∈ tsupport φ
        · have hxK' := hVK (hUV (hφU hxK))
          have hlo : -M ≤ supConvOn K v (ε k) x :=
            (abs_le.mp (hM x hxK')).1.trans
              (le_supConvOn (hε_pos k) (fun z hz ↦ (abs_le.mp (hM z hz)).2) hxK')
          have hhi := supConvOn_le_of_bdd hK_ne (hε_pos k) (fun z hz ↦ (abs_le.mp (hM z hz)).2) x
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
        · simp [hΨ_zero x hxK]
      · by_cases hxK : x ∈ tsupport φ
        · have hxK' := hVK (hUV (hφU hxK))
          exact ((tendsto_supConvOn hM hxK' ((hv.mono hKΩ) x hxK')).comp hε_lim).mul
            tendsto_const_nhds
        · simp [hΨ_zero x hxK]
    exact ge_of_tendsto ((hlim.add tendsto_const_nhds).add tendsto_const_nhds) (.of_forall hstep)
  set I := (∫ x, v x * Ψ x) + lam * (∫ x, v x * φ x); set C := |lam| * ∫ x, φ x
  have hC_nonneg : 0 ≤ C := mul_nonneg (abs_nonneg _) (integral_nonneg hφ0)
  by_contra hlt; push Not at hlt; set η := (-I) / (2 * (C + 1))
  have hη_pos : 0 < η := div_pos (by linarith only [hlt]) (by positivity)
  have hbad : 0 ≤ I + C * η := by
    have h0 := hfor_eta η hη_pos
    rw [show |lam| * η * ∫ x, φ x = C * η by simp only [C]; ring] at h0; exact h0
  have hC_le : C * η ≤ (C + 1) * η := mul_le_mul_of_nonneg_right (by linarith only) hη_pos.le
  have hval : (C + 1) * η = -I / 2 := by
    simp only [η]; field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  linarith only [hbad, hC_le, hval, hlt]

end IshiiTheorem

/-! ### Section 4: Laplacian and Ornstein–Uhlenbeck Corollaries -/

section Corollaries

/-- **Ishii's theorem for the Laplacian (`α = 0`)**: every continuous viscosity subsolution of
`Δ v + lam * v ≥ 0` on an open subset `Ω ⊆ ℝⁿ` is a distributional subsolution. -/
theorem isDistributionalSubsolution_laplacian_of_isViscositySubsolution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ → 0 ≤ Δ φ x₀ + lam * φ x₀)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, v x * (Δ φ x + lam * φ x) := by
  simpa using isDistributionalSubsolution_of_isViscositySubsolution_laplacian_add_drift
    (α := 0) (lam := lam) hΩ le_rfl hv
    (fun x₀ hx₀ ψ hψ ht ↦ by simpa using hvisc x₀ hx₀ ψ hψ ht) hφ hφc hφs hφ0

/-- **Ishii's theorem for the Ornstein–Uhlenbeck operator (Lebesgue form, `α = -1`)**: every
continuous viscosity subsolution of `Δ v - ⟪x, ∇ v⟫ + lam * v ≥ 0` on an open subset `Ω ⊆ ℝⁿ`
satisfies `0 ≤ ∫ x in Ω, v x * (Δ φ x + n * φ x + ⟪x, ∇ φ x⟫ + lam * φ x)` for every nonnegative
`φ ∈ C_c^∞(Ω)`. -/
theorem isDistributionalSubsolution_ou_of_isViscositySubsolution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Δ φ x₀ - ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in Ω, v x * (Δ φ x + (n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ + lam * φ x) :=
  (isDistributionalSubsolution_of_isViscositySubsolution_laplacian_add_drift
    (α := -1) (lam := lam) hΩ (by norm_num) hv
    (fun x₀ hx₀ ψ hψ ht ↦ by linarith [hvisc x₀ hx₀ ψ hψ ht]) hφ hφc hφs hφ0).trans_eq
      (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring)

private lemma gradient_stdGaussianDensity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) x =
      (-((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) • x := by
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2 / 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-x)) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2 / 2) =
      fun y ↦ (-(1 / 2 : ℝ)) * ‖y‖ ^ 2 from funext fun y ↦ by ring]
    refine (((hasFDerivAt_id x).norm_sq).const_mul (-(1 / 2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * Real.exp (-‖y‖ ^ 2 / 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((-(c * Real.exp (-‖x‖ ^ 2 / 2))) • x)) x := by
    refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt x hq).const_mul c).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
      real_inner_smul_left, smul_eq_mul]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hexp).gradient

private lemma laplacian_stdGaussianDensity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) x =
      (‖x‖ ^ 2 - (n : ℝ)) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let F : ℝ → ℝ := fun t ↦ c * Real.exp (-t / 2)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hF_cd : ContDiff ℝ ∞ F :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))
  have hF1 : ∀ t, HasDerivAt F (-(1 / 2 : ℝ) * F t) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) t := by
      have h := (hasDerivAt_id t).neg.div_const 2
      rwa [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring] at h
    have h1 := ((Real.hasDerivAt_exp (-t / 2)).comp t h0).const_mul c
    change HasDerivAt F (c * (Real.exp (-t / 2) * -(1 / 2 : ℝ))) t at h1
    rwa [show c * (Real.exp (-t / 2) * -(1 / 2 : ℝ)) = -(1 / 2 : ℝ) * F t by simp only [F]; ring]
      at h1
  have hF2 : ∀ t, HasDerivAt (deriv F) ((1 / 4 : ℝ) * F t) t := fun t ↦ by
    rw [show deriv F = fun s ↦ -(1 / 2 : ℝ) * F s from funext fun s ↦ (hF1 s).deriv]
    have h1 := (hF1 t).const_mul (-(1 / 2 : ℝ))
    rwa [show -(1 / 2 : ℝ) * (-(1 / 2 : ℝ) * F t) = (1 / 4 : ℝ) * F t by ring] at h1
  have hgrad_q : ∇ q x = (2 : ℝ) • x := by
    have h1 : HasFDerivAt q (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • x))
        x := ((hasFDerivAt_id x).norm_sq).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by
      simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul])
    exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
  have hΔq : Δ q x = 2 * (n : ℝ) := by
    simpa only [q, finrank_euclideanSpace_fin] using
      TauCeti.laplacian_norm_sq (E := EuclideanSpace ℝ (Fin n)) x
  have hq_cd : ContDiff ℝ ∞ q := contDiff_id.norm_sq ℝ
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ c * Real.exp (-‖y‖ ^ 2 / 2)) = F ∘ q from rfl,
    (hF_cd.of_le (by simp)).contDiffAt.laplacian_comp ((hq_cd.of_le (by simp)).contDiffAt),
    (hF1 (q x)).deriv, (hF2 (q x)).deriv, hgrad_q, hΔq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  simp only [F, q]; ring

/-- **Ishii's theorem for the Ornstein–Uhlenbeck operator (standard Gaussian measure form)**:
every continuous viscosity subsolution of `Δ v - ⟪x, ∇ v⟫ + lam * v ≥ 0` on an open subset
`Ω ⊆ ℝⁿ` satisfies
`0 ≤ ∫ x in Ω, v x * (Δ ψ x - ⟪∇ ψ x, x⟫ + lam * ψ x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))`
for every nonnegative smooth compactly supported test function `ψ` with `tsupport ψ ⊆ Ω`. -/
theorem isDistributionalSubsolution_ou_gaussian_of_isViscositySubsolution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω)
    (hvisc : ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω v φ x₀ →
        0 ≤ Δ φ x₀ - ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    0 ≤ ∫ x in Ω, v x * (Δ ψ x - ⟪∇ ψ x, x⟫_ℝ + lam * ψ x)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let γ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hγ_pos : ∀ x, 0 < γ x := fun x ↦ by dsimp only [γ]; positivity
  have hγ_cd : ContDiff ℝ ∞ γ :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.norm_sq ℝ).neg.div_const 2))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ψ x * γ x
  have hleb := isDistributionalSubsolution_ou_of_isViscositySubsolution hΩ hv hvisc
    (hψ.mul hγ_cd) hψc.mul_right ((tsupport_mul_subset_left (f := ψ) (g := γ)).trans hψs)
    (fun x ↦ mul_nonneg (hψ0 x) (hγ_pos x).le)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      Δ φ x + (n : ℝ) * φ x + ⟪x, ∇ φ x⟫_ℝ + lam * φ x =
        γ x * (Δ ψ x - ⟪∇ ψ x, x⟫_ℝ + lam * ψ x) := fun x ↦ by
    have hΔφ : Δ φ x = ψ x * Δ γ x + 2 * ⟪∇ ψ x, ∇ γ x⟫_ℝ + γ x * Δ ψ x :=
      (hψ.of_le (by simp)).contDiffAt.laplacian_fun_mul (hγ_cd.of_le (by simp)).contDiffAt
    have hgrad_φ : ∇ φ x = γ x • ∇ ψ x + ψ x • ∇ γ x := by
      have hd : HasFDerivAt φ
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (γ x • ∇ ψ x + ψ x • ∇ γ x))
          x :=
        (((hψ.differentiable (by simp) x).hasFDerivAt).fun_mul
          ((hγ_cd.differentiable (by simp) x).hasFDerivAt)).congr_fderiv
            (ContinuousLinearMap.ext fun z ↦ by
              simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
                inner_add_left, real_inner_smul_left, inner_gradient_left, smul_eq_mul]; ring)
      exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
    rw [hΔφ, hgrad_φ, laplacian_stdGaussianDensity, gradient_stdGaussianDensity]
    simp only [φ, γ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x (∇ ψ x)]; ring
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]; simp only [Fintype.card_fin]
  change 0 ≤ ∫ x in Ω, v x * (Δ ψ x - ⟪∇ ψ x, x⟫_ℝ + lam * ψ x)
    ∂(volume.withDensity fun x ↦ ENNReal.ofReal (γ x))
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    hγ_cd.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    hΩ.measurableSet]
  refine hleb.trans_eq (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_)
  rw [ENNReal.toReal_ofReal (hγ_pos x).le, smul_eq_mul, hpt x]; ring

end Corollaries

/-! ### Section 5: Concrete Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma laplacian_proj_finOne (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    iteratedFDeriv_two_apply]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv
  rw [hfd]; simp

private lemma isViscositySubsolution_abs_finOne_aux (α lam : ℝ) (hle : 0 ≤ α + lam) :
    ∀ x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TouchesFromAboveOn Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) φ x₀ →
        0 ≤ Δ φ x₀ + α * ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀ := by
  refine isViscositySubsolution_of_exists_touchesFromBelow isOpen_univ fun y _ ↦ ?_
  have hcd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
  by_cases hy : 0 ≤ y 0
  · refine ⟨fun x ↦ x 0, hcd, ?_, ?_⟩
    · rw [touchesFromBelowOn_iff]
      exact ⟨mem_univ _, abs_of_nonneg hy, .of_forall fun z ↦ le_abs_self (z 0)⟩
    · have hinner : ⟪y, ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) y⟫_ℝ = y 0 := by
        rw [real_inner_comm, inner_gradient_left]
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y y = y 0
        rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv]; rfl
      rw [laplacian_proj_finOne, hinner]; nlinarith only [hy, hle]
  · push Not at hy
    refine ⟨fun x ↦ -(x 0), hcd.neg, ?_, ?_⟩
    · rw [touchesFromBelowOn_iff]
      exact ⟨mem_univ _, abs_of_neg hy, .of_forall fun z ↦ neg_le_abs (z 0)⟩
    · have hΔneg : Δ (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0)) y = 0 := by
        change Δ (-(fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)) y = 0
        rw [laplacian_neg, Pi.neg_apply, laplacian_proj_finOne, neg_zero]
      have hinner : ⟪y, ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(x 0)) y⟫_ℝ = -(y 0) := by
        rw [real_inner_comm, inner_gradient_left]
        change fderiv ℝ (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : _ → ℝ)) y y = -(y 0)
        rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.fderiv]; simp
      rw [hΔneg, hinner]; nlinarith only [hy, hle]

/-- **Positive viscosity witness on `ℝ¹`**: `x ↦ |x 0|` is a viscosity subsolution of `Δ v ≥ 0`
on all of `EuclideanSpace ℝ (Fin 1)`, proved via touching from below by `± x 0`. -/
theorem isViscositySubsolution_abs_finOne :
    ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (φ : EuclideanSpace ℝ (Fin 1) → ℝ),
      ContDiffAt ℝ 2 φ x₀ →
      TouchesFromAboveOn Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) φ x₀ →
      0 ≤ Δ φ x₀ := fun x₀ φ hφ ht ↦ by
  simpa using isViscositySubsolution_abs_finOne_aux 0 0 (by norm_num) x₀ (mem_univ x₀) φ hφ ht

/-- **Positive distributional witness on `ℝ¹`**: `x ↦ |x 0|` satisfies `0 ≤ ∫ |x 0| * Δ φ x` for
every nonnegative `φ ∈ C_c^∞(ℝ¹)`. -/
theorem isDistributionalSubsolution_abs_finOne :
    ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin 1), |x 0| * Δ φ x := fun φ hφ hφc hφ0 ↦ by
  simpa only [zero_mul, add_zero, setIntegral_univ] using
    isDistributionalSubsolution_laplacian_of_isViscositySubsolution (n := 1)
      (Ω := Set.univ) (lam := 0) (v := fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|)
      isOpen_univ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs).continuousOn)
      (fun x₀ _ ψ hψ ht ↦ by simpa using isViscositySubsolution_abs_finOne x₀ ψ hψ ht)
      hφ hφc (Set.subset_univ _) hφ0

/-- **Positive Ornstein–Uhlenbeck Gaussian witness on `ℝ¹`**: `x ↦ |x 0|` is a viscosity
subsolution of `Δ v - ⟪x, ∇ v⟫ + v ≥ 0` on `ℝ¹`, and hence satisfies
`0 ≤ ∫ |x 0| * (Δ ψ x - ⟪∇ ψ x, x⟫ + ψ x) ∂(stdGaussian (EuclideanSpace ℝ (Fin 1)))` for every
nonnegative `ψ ∈ C_c^∞(ℝ¹)`. -/
theorem isDistributionalSubsolution_abs_ou_gaussian_finOne :
    ∀ ψ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin 1), |x 0| * (Δ ψ x - ⟪∇ ψ x, x⟫_ℝ + ψ x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := fun ψ hψ hψc hψ0 ↦ by
  simpa only [one_mul, setIntegral_univ] using
    isDistributionalSubsolution_ou_gaussian_of_isViscositySubsolution (n := 1)
      (Ω := Set.univ) (lam := 1) (v := fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|)
      isOpen_univ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs).continuousOn)
      (fun x₀ hx₀ φ hφ ht ↦ by
        simpa [neg_one_mul, sub_eq_add_neg] using
          isViscositySubsolution_abs_finOne_aux (-1) 1 (by norm_num) x₀ hx₀ φ hφ ht)
      hψ hψc (Set.subset_univ _) hψ0

/-- **Negative sharpness witness on `ℝ¹`**: `x ↦ -|x 0|` is NOT a viscosity subsolution of
`Δ v + α ⟪x, ∇ v⟫ + lam * v ≥ 0` on `EuclideanSpace ℝ (Fin 1)` for any `α, lam : ℝ`
(the smooth quadratic `φ x = -‖x‖²` touches `-|x 0|` from above at `0` with `Δ φ 0 = -2 < 0`). -/
theorem not_isViscositySubsolution_neg_abs_finOne (α lam : ℝ) :
    ¬ (∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (φ : EuclideanSpace ℝ (Fin 1) → ℝ),
        ContDiffAt ℝ 2 φ x₀ →
        TouchesFromAboveOn Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) φ x₀ →
        0 ≤ Δ φ x₀ + α * ⟪x₀, ∇ φ x₀⟫_ℝ + lam * φ x₀) := by
  intro hvisc
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -‖x‖ ^ 2
  have hφ : ContDiffAt ℝ 2 φ 0 := (contDiff_id.norm_sq ℝ).neg.contDiffAt
  have htouch : TouchesFromAboveOn Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -|x 0|) φ 0 := by
    rw [touchesFromAboveOn_iff]
    refine ⟨mem_univ _, by simp [φ], ?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with y hy
    have hnorm : ‖y‖ ^ 2 = |y 0| ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq_abs]
    have hlt : |y 0| < 1 := by
      have h1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      have h2 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 1)
      linarith
    have hsq_le : |y 0| ^ 2 ≤ |y 0| := by nlinarith only [abs_nonneg (y 0), hlt]
    change -|y 0| ≤ -‖y‖ ^ 2
    rw [hnorm]
    linarith only [hsq_le]
  have hΔ : Δ φ 0 = -2 := by
    have h1 : φ = -(fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := rfl
    rw [h1, laplacian_neg, Pi.neg_apply]
    have h2 := TauCeti.laplacian_norm_sq (E := EuclideanSpace ℝ (Fin 1)) 0
    simp only [finrank_euclideanSpace_fin, Nat.cast_one, mul_one] at h2; linarith
  have hineq := hvisc 0 φ hφ htouch
  simp only [hΔ, inner_zero_left, mul_zero, add_zero, φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero] at hineq
  norm_num at hineq

end Witnesses

end TauCeti.PDE
