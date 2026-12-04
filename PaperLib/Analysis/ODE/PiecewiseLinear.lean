/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.ODE.Inhomogeneous

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Piecewise-Constant Inhomogeneous Linear ODEs, Modal Diagonalization, and Second-Order Systems

This file develops Banach-space, finite-dimensional matrix, and second-order block-system theory
for piecewise-constant inhomogeneous linear ordinary differential equations.

## Main declarations

* **Affine Duhamel propagator (`ODE`)**: `ODE.affineLinearSol`, `_def`, `_self`,
  `hasDerivAt_affineLinearSol`, `continuous_affineLinearSol`, `eq_affineLinearSol_of_hasDerivAt`,
  `affineLinearSol_eq_duhamel`, `affineLinearSol_zero_forcing`, `affineLinearSol_eq_sub_steady`.
* **Two-stage switched ODE (`ODE`)**: `ODE.twoStageLinearSol`, `_def`, `_of_le`, `_of_gt`, `_of_ge`,
  `_zero`, `_at`, `continuous_twoStageLinearSol`, `hasDerivWithinAt_twoStageLinearSol_Iic`,
  `hasDerivWithinAt_twoStageLinearSol_Ici`, `hasDerivAt_twoStageLinearSol_of_lt`,
  `hasDerivAt_twoStageLinearSol_of_gt`, `eq_twoStageLinearSol_of_piecewise_hasDerivWithinAt`.
* **Propagator perturbation stability (`ODE`)**: `ODE.norm_exp_smul_sub_exp_smul_le`,
  `ODE.norm_affineLinearSol_sub_init_le`, `ODE.norm_affineLinearSol_sub_le`,
  `ODE.norm_twoStageLinearSol_sub_le`, `ODE.norm_twoStageLinearSol_sub_le_of_le`.
* **Matrix diagonalization and modal ODE equivalence (`Matrix`)**: `Matrix.exp_smul_conj_diagonal`,
  `Matrix.exp_real_smul_conj_diagonal`, `Matrix.exp_map_algebraMap_real_complex`,
  `Matrix.exp_smul_real_map_conj_diagonal`, `Matrix.affineLinearSol_toEuclideanCLM_eq_modal`,
  `Matrix.affineLinearSol_real_eq_complex_modal`, `Matrix.affineLinearSol_real_eq_re_complex_modal`.
* **Second-order matrix ODE block reduction (`Matrix`)**: `Matrix.secondOrderStateMatrix`,
  `Matrix.secondOrderForcingVec`, `Matrix.secondOrderStateMatrix_mulVec_sumElim`,
  `Matrix.secondOrderStateMatrix_mulVec_add_forcing`, `Matrix.secondOrder_accel_eq_iff`,
  `Matrix.hasDerivAt_secondOrderState_iff`, `Matrix.secondOrderState_equilibrium_iff`,
  `Matrix.secondOrderState_full_equilibrium_iff`, `Matrix.secondOrderState_eq_affineLinearSol`.
* **Witnesses**: `Matrix.coupledDampedOscillator_witness`,
  `Matrix.harmonicOscillator_complex_modal_witness`,
  `ODE.twoStageLinearSol_corner_not_differentiable_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory NormedSpace Set Topology

namespace ODE

/-! ### 1. Affine Constant-Coefficient Duhamel Propagator -/

section AffineLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit Duhamel / integrating-factor solution of the constant-coefficient affine linear ODE
`x'(t) = B (x t) + f₀` with initial condition `x(t₀) = x₀` in a real Banach space `X`. -/
def affineLinearSol (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ t : ℝ) : X :=
  NormedSpace.exp (t • B)
    (NormedSpace.exp ((-t₀) • B) x₀ + ∫ s in t₀..t, NormedSpace.exp ((-s) • B) f₀)

/-- Definitional unfolding lemma for `ODE.affineLinearSol`. -/
theorem affineLinearSol_def (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ t : ℝ) :
    affineLinearSol B f₀ x₀ t₀ t =
      NormedSpace.exp (t • B)
        (NormedSpace.exp ((-t₀) • B) x₀ + ∫ s in t₀..t, NormedSpace.exp ((-s) • B) f₀) :=
  rfl

variable [CompleteSpace X]

/-- At the initial time `t₀`, `ODE.affineLinearSol` equals the prescribed initial value `x₀`. -/
@[simp, grind =]
theorem affineLinearSol_self (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ : ℝ) :
    affineLinearSol B f₀ x₀ t₀ t₀ = x₀ := by
  simp only [affineLinearSol, intervalIntegral.integral_same, add_zero,
    ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, exp_zero,
    one_apply_eq_self]

/-- `ODE.affineLinearSol` satisfies `x'(t) = B (x t) + f₀` at every `t : ℝ`. -/
theorem hasDerivAt_affineLinearSol (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ t : ℝ) :
    HasDerivAt (affineLinearSol B f₀ x₀ t₀) (B (affineLinearSol B f₀ x₀ t₀ t) + f₀) t := by
  let g : ℝ → X := fun s ↦ NormedSpace.exp ((-s) • B) f₀
  have hg : Continuous g :=
    ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply continuous_const
  have hinv : NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) f₀) = f₀ := by
    rw [← ContinuousLinearMap.exp_add_smul_apply]
    simp
  have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h := (hasDerivAt_exp_smul_const' B t).clm_apply
    ((hasDerivAt_const t (NormedSpace.exp ((-t₀) • B) x₀)).add hi)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [affineLinearSol, g, Pi.add_apply, zero_add, mul_apply_eq_comp, hinv]

/-- The affine linear ODE solution `ODE.affineLinearSol B f₀ x₀ t₀` is globally continuous. -/
theorem continuous_affineLinearSol (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ : ℝ) :
    Continuous (affineLinearSol B f₀ x₀ t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_affineLinearSol B f₀ x₀ t₀ t).continuousAt

/-- Global uniqueness: any curve `u : ℝ → X` with `u t₀ = x₀` and `u'(t) = B (u t) + f₀` for all
`t : ℝ` coincides with `ODE.affineLinearSol B f₀ x₀ t₀`. -/
theorem eq_affineLinearSol_of_hasDerivAt {B : X →L[ℝ] X} {f₀ x₀ : X} {t₀ : ℝ} {u : ℝ → X}
    (hu₀ : u t₀ = x₀) (hu : ∀ t, HasDerivAt u (B (u t) + f₀) t) :
    u = affineLinearSol B f₀ x₀ t₀ := by
  obtain ⟨v, _, hv_uniq⟩ := B.existsUnique_hasDerivAt_add continuous_const x₀ t₀
  have huv : u = v := hv_uniq u ⟨hu₀, hu⟩
  have hsol : affineLinearSol B f₀ x₀ t₀ = v :=
    hv_uniq (affineLinearSol B f₀ x₀ t₀)
      ⟨affineLinearSol_self B f₀ x₀ t₀, hasDerivAt_affineLinearSol B f₀ x₀ t₀⟩
  exact huv.trans hsol.symm

/-- Duhamel shift identity: pushing `exp (t • B)` inside the sum and Bochner integral gives
`affineLinearSol B f₀ x₀ t₀ t = exp ((t - t₀) • B) x₀ + ∫ s in t₀..t, exp ((t - s) • B) f₀`. -/
theorem affineLinearSol_eq_duhamel (B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ t : ℝ) :
    affineLinearSol B f₀ x₀ t₀ t =
      NormedSpace.exp ((t - t₀) • B) x₀ + ∫ s in t₀..t, NormedSpace.exp ((t - s) • B) f₀ := by
  have hg : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • B) f₀ :=
    ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply continuous_const
  rw [affineLinearSol, map_add, ← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (NormedSpace.exp (t • B))
      (hg.intervalIntegrable t₀ t)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]

/-- Zero-forcing specialization of `ODE.affineLinearSol`. -/
@[simp, grind =]
theorem affineLinearSol_zero_forcing (B : X →L[ℝ] X) (x₀ : X) (t₀ t : ℝ) :
    affineLinearSol B 0 x₀ t₀ t = NormedSpace.exp ((t - t₀) • B) x₀ := by
  rw [affineLinearSol_eq_duhamel]; simp

/-- Steady-state reduction: if `B x_eq + f₀ = 0`, then the affine linear solution is the equilibrium
plus the homogeneous evolution of the displacement `x₀ - x_eq`. -/
theorem affineLinearSol_eq_sub_steady {B : X →L[ℝ] X} {f₀ x₀ x_eq : X}
    (heq : B x_eq + f₀ = 0) (t₀ t : ℝ) :
    affineLinearSol B f₀ x₀ t₀ t = x_eq + NormedSpace.exp ((t - t₀) • B) (x₀ - x_eq) := by
  let u : ℝ → X := fun s ↦ x_eq + NormedSpace.exp ((s - t₀) • B) (x₀ - x_eq)
  have hu : ∀ s, HasDerivAt u (B (u s) + f₀) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t₀) • B))
        (B * NormedSpace.exp ((s - t₀) • B)) s := by
      simpa using (hasDerivAt_exp_smul_const' B (s - t₀)).comp_sub_const s t₀
    have h2 := (hasDerivAt_const s x_eq).add (h1.clm_apply (hasDerivAt_const s (x₀ - x_eq)))
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [u, zero_add, mul_apply_eq_comp, map_zero, add_zero,
      eq_neg_of_add_eq_zero_right heq, map_add, map_sub]
    abel
  exact congrFun (eq_affineLinearSol_of_hasDerivAt (by simp [u]) hu).symm t

end AffineLinear

/-! ### 2. Two-Stage Switched Piecewise-Constant Linear ODE -/

section TwoStage

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Solution of the two-stage switched piecewise-constant linear ODE:
`x'(t) = B₁ (x t) + f₁` for `t ≤ τ`, `x'(t) = B₀ (x t) + f₀` for `t > τ`,
initialized at `x(0) = x₀` (when `0 ≤ τ`) and glued continuously at `t = τ`. -/
def twoStageLinearSol (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) (τ t : ℝ) : X :=
  if t ≤ τ then affineLinearSol B₁ f₁ x₀ 0 t
  else affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ t

/-- Definitional unfolding lemma for `ODE.twoStageLinearSol`. -/
theorem twoStageLinearSol_def (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) (τ t : ℝ) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t =
      if t ≤ τ then affineLinearSol B₁ f₁ x₀ 0 t
      else affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ t :=
  rfl

/-- Evaluation of `ODE.twoStageLinearSol` on the first stage `t ≤ τ`. -/
@[simp, grind =]
theorem twoStageLinearSol_of_le (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ} (ht : t ≤ τ) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t = affineLinearSol B₁ f₁ x₀ 0 t := by
  simp [twoStageLinearSol, ht]

/-- Evaluation of `ODE.twoStageLinearSol` on the second stage `τ < t`. -/
@[simp, grind =]
theorem twoStageLinearSol_of_gt (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ} (ht : τ < t) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t =
      affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ t := by
  simp [twoStageLinearSol, not_le.mpr ht]

/-- At the switching time `t = τ`, `ODE.twoStageLinearSol` equals the end state of stage 1. -/
theorem twoStageLinearSol_at (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) (τ : ℝ) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ τ = affineLinearSol B₁ f₁ x₀ 0 τ :=
  twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ le_rfl

variable [CompleteSpace X]

/-- When `0 ≤ τ`, `ODE.twoStageLinearSol` evaluates to the initial state `x₀` at `t = 0`. -/
theorem twoStageLinearSol_zero (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ : ℝ} (hτ : 0 ≤ τ) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ 0 = x₀ := by
  rw [twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ hτ, affineLinearSol_self]

/-- `ODE.twoStageLinearSol` agrees with stage 2 on the closed right half-line `[τ, ∞)`. -/
theorem twoStageLinearSol_of_ge (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ} (ht : τ ≤ t) :
    twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t =
      affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [twoStageLinearSol_at, affineLinearSol_self]
  · exact twoStageLinearSol_of_gt B₁ B₀ f₁ f₀ x₀ hlt

/-- The two-stage switched linear ODE solution is globally continuous across the switching time
`τ`. -/
theorem continuous_twoStageLinearSol (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) (τ : ℝ) :
    Continuous (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ) := by
  have h1 : ContinuousOn (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ) (Iic τ) :=
    (continuous_affineLinearSol B₁ f₁ x₀ 0).continuousOn.congr fun t ht ↦
      twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ ht
  have h2 : ContinuousOn (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ) (Ici τ) :=
    (continuous_affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ).continuousOn.congr
      fun t ht ↦ twoStageLinearSol_of_ge B₁ B₀ f₁ f₀ x₀ ht
  have hunion : ContinuousOn (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ) (Iic τ ∪ Ici τ) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at hunion

/-- On the left half-line `(-∞, τ]`, `ODE.twoStageLinearSol` has within-set derivative
`B₁ (x t) + f₁`. -/
theorem hasDerivWithinAt_twoStageLinearSol_Iic (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ}
    (ht : t ≤ τ) :
    HasDerivWithinAt (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ)
      (B₁ (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t) + f₁) (Iic τ) t := by
  rw [twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ ht]
  exact (hasDerivAt_affineLinearSol B₁ f₁ x₀ 0 t).hasDerivWithinAt.congr
    (fun s hs ↦ twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ hs)
    (twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ ht)

/-- On the right half-line `[τ, ∞)`, `ODE.twoStageLinearSol` has within-set derivative
`B₀ (x t) + f₀`. -/
theorem hasDerivWithinAt_twoStageLinearSol_Ici (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ}
    (ht : τ ≤ t) :
    HasDerivWithinAt (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ)
      (B₀ (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t) + f₀) (Ici τ) t := by
  rw [twoStageLinearSol_of_ge B₁ B₀ f₁ f₀ x₀ ht]
  exact (hasDerivAt_affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ t).hasDerivWithinAt.congr
    (fun s hs ↦ twoStageLinearSol_of_ge B₁ B₀ f₁ f₀ x₀ hs)
    (twoStageLinearSol_of_ge B₁ B₀ f₁ f₀ x₀ ht)

/-- For `t < τ`, `ODE.twoStageLinearSol` is Fréchet-differentiable with derivative
`B₁ (x t) + f₁`. -/
theorem hasDerivAt_twoStageLinearSol_of_lt (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ}
    (ht : t < τ) :
    HasDerivAt (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ)
      (B₁ (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t) + f₁) t :=
  (hasDerivWithinAt_twoStageLinearSol_Iic B₁ B₀ f₁ f₀ x₀ ht.le).hasDerivAt (Iic_mem_nhds ht)

/-- For `τ < t`, `ODE.twoStageLinearSol` is Fréchet-differentiable with derivative
`B₀ (x t) + f₀`. -/
theorem hasDerivAt_twoStageLinearSol_of_gt (B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ t : ℝ}
    (ht : τ < t) :
    HasDerivAt (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ)
      (B₀ (twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t) + f₀) t :=
  (hasDerivWithinAt_twoStageLinearSol_Ici B₁ B₀ f₁ f₀ x₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Uniqueness of the two-stage switched linear ODE solution on `[0, ∞)` when `0 ≤ τ`:
any continuous curve `u` on `[0, ∞)` with `u 0 = x₀`, right derivative `B₁ (u t) + f₁` on
`[0, τ)`, and right derivative `B₀ (u t) + f₀` on `[τ, ∞)` agrees with
`ODE.twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ` for all `t ≥ 0`. -/
theorem eq_twoStageLinearSol_of_piecewise_hasDerivWithinAt {B₁ B₀ : X →L[ℝ] X}
    {f₁ f₀ x₀ : X} {τ : ℝ} (hτ : 0 ≤ τ) {u : ℝ → X}
    (hu_cont : ContinuousOn u (Ici 0)) (hu₀ : u 0 = x₀)
    (hu₁ : ∀ t ∈ Ico 0 τ, HasDerivWithinAt u (B₁ (u t) + f₁) (Ici t) t)
    (hu₂ : ∀ t ∈ Ici τ, HasDerivWithinAt u (B₀ (u t) + f₀) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t := by
  have hstage1 : ∀ s ∈ Icc 0 τ, u s = affineLinearSol B₁ f₁ x₀ 0 s := by
    intro s hs
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ B₁ z + f₁) (s := fun _ ↦ univ)
      (K := ‖B₁‖₊)
      (fun _ _ ↦ lipschitzOnWith_iff_dist_le_mul.2 fun z _ w _ ↦ by
        simpa only [dist_add_right] using B₁.lipschitzWith.dist_le_mul z w)
      (hu_cont.mono Icc_subset_Ici_self) hu₁ (fun _ _ ↦ mem_univ _)
      (continuous_affineLinearSol B₁ f₁ x₀ 0).continuousOn
      (fun r _ ↦ (hasDerivAt_affineLinearSol B₁ f₁ x₀ 0 r).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hu₀.trans (affineLinearSol_self B₁ f₁ x₀ 0).symm) hs
  by_cases hle : t ≤ τ
  · rw [twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ hle]
    exact hstage1 t ⟨ht, hle⟩
  · have hgt : τ < t := not_le.mp hle
    rw [twoStageLinearSol_of_gt B₁ B₀ f₁ f₀ x₀ hgt]
    have huτ : u τ = affineLinearSol B₁ f₁ x₀ 0 τ := hstage1 τ ⟨hτ, le_rfl⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ B₀ z + f₀) (s := fun _ ↦ univ)
      (K := ‖B₀‖₊)
      (fun _ _ ↦ lipschitzOnWith_iff_dist_le_mul.2 fun z _ w _ ↦ by
        simpa only [dist_add_right] using B₀.lipschitzWith.dist_le_mul z w)
      (hu_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))
      (fun r hr ↦ hu₂ r hr.1) (fun _ _ ↦ mem_univ _)
      (continuous_affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ).continuousOn
      (fun r _ ↦
        (hasDerivAt_affineLinearSol B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ r).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (huτ.trans (affineLinearSol_self B₀ f₀ (affineLinearSol B₁ f₁ x₀ 0 τ) τ).symm)
      ⟨hgt.le, le_rfl⟩

end TwoStage

/-! ### 3. Propagator Perturbation Bounds -/

section Perturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_one_clm_le : ‖(1 : X →L[ℝ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

variable [CompleteSpace X]

/-- Exponential propagator perturbation bound in a real Banach space:
`‖exp (t • B') - exp (t • B)‖ ≤ |t| * exp (|t| * max ‖B‖ ‖B'‖) * ‖B' - B‖`. -/
theorem norm_exp_smul_sub_exp_smul_le (B' B : X →L[ℝ] X) (t : ℝ) :
    ‖NormedSpace.exp (t • B') - NormedSpace.exp (t • B)‖ ≤
      |t| * Real.exp (|t| * max ‖B‖ ‖B'‖) * ‖B' - B‖ := by
  have hd := TauCeti.exp_add_sub_exp_eq_integral (t • B) (t • (B' - B))
  rw [show t • B + t • (B' - B) = t • B' by rw [← smul_add, add_sub_cancel]] at hd
  rw [hd]
  set M : ℝ := max ‖B‖ ‖B'‖
  have hbound : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - s) • (t • B')) * (t • (B' - B)) *
          NormedSpace.exp (s • (t • B))‖ ≤ |t| * Real.exp (|t| * M) * ‖B' - B‖ := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hmul : ‖NormedSpace.exp ((1 - s) • (t • B')) * (t • (B' - B)) *
          NormedSpace.exp (s • (t • B))‖ ≤
        ‖NormedSpace.exp ((1 - s) • (t • B'))‖ * ‖t • (B' - B)‖ *
          ‖NormedSpace.exp (s • (t • B))‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have he1 : ‖NormedSpace.exp ((1 - s) • (t • B'))‖ ≤ Real.exp ((1 - s) * |t| * M) := by
      rw [smul_smul]
      refine (TauCeti.norm_exp_smul_le norm_one_clm_le B' ((1 - s) * t)).trans ?_
      rw [Real.exp_le_exp, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs1,
        mul_comm ‖B'‖ ((1 - s) * |t|)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hs1 (abs_nonneg t))
    have he2 : ‖NormedSpace.exp (s • (t • B))‖ ≤ Real.exp (s * |t| * M) := by
      rw [smul_smul]
      refine (TauCeti.norm_exp_smul_le norm_one_clm_le B (s * t)).trans ?_
      rw [Real.exp_le_exp, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0, mul_comm ‖B‖ (s * |t|)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hs0 (abs_nonneg t))
    calc ‖NormedSpace.exp ((1 - s) • (t • B')) * (t • (B' - B)) *
            NormedSpace.exp (s • (t • B))‖
        ≤ Real.exp ((1 - s) * |t| * M) * (|t| * ‖B' - B‖) * Real.exp (s * |t| * M) := by
          refine hmul.trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right he1 (mul_nonneg (abs_nonneg t) (norm_nonneg _)))
            he2 (norm_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (abs_nonneg t) (norm_nonneg _)))
      _ = |t| * Real.exp (|t| * M) * ‖B' - B‖ := by
          rw [show Real.exp ((1 - s) * |t| * M) * (|t| * ‖B' - B‖) * Real.exp (s * |t| * M) =
              |t| * (Real.exp ((1 - s) * |t| * M) * Real.exp (s * |t| * M)) * ‖B' - B‖ by ring,
            ← Real.exp_add, show (1 - s) * |t| * M + s * |t| * M = |t| * M by ring]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Sensitivity of `ODE.affineLinearSol` to the initial state. -/
theorem norm_affineLinearSol_sub_init_le (B : X →L[ℝ] X) (f₀ x₁ x₂ : X) (t₀ t : ℝ) :
    ‖affineLinearSol B f₀ x₁ t₀ t - affineLinearSol B f₀ x₂ t₀ t‖ ≤
      Real.exp (|t - t₀| * ‖B‖) * ‖x₁ - x₂‖ := by
  rw [affineLinearSol_eq_duhamel, affineLinearSol_eq_duhamel, add_sub_add_right_eq_sub,
    ← map_sub]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simpa only [Real.norm_eq_abs, mul_comm] using
    TauCeti.norm_exp_smul_le norm_one_clm_le B (t - t₀)

/-- Sensitivity of `ODE.affineLinearSol` to perturbations of the generator `B`. -/
theorem norm_affineLinearSol_sub_le (B' B : X →L[ℝ] X) (f₀ x₀ : X) (t₀ t : ℝ) :
    ‖affineLinearSol B' f₀ x₀ t₀ t - affineLinearSol B f₀ x₀ t₀ t‖ ≤
      |t - t₀| * Real.exp (|t - t₀| * max ‖B‖ ‖B'‖) * (‖x₀‖ + |t - t₀| * ‖f₀‖) * ‖B' - B‖ := by
  rw [affineLinearSol_eq_duhamel, affineLinearSol_eq_duhamel]
  have hc (A : X →L[ℝ] X) : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) f₀ :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id))
      |>.clm_apply continuous_const
  have hsplit :
      (NormedSpace.exp ((t - t₀) • B') x₀ + ∫ s in t₀..t, NormedSpace.exp ((t - s) • B') f₀) -
      (NormedSpace.exp ((t - t₀) • B) x₀ + ∫ s in t₀..t, NormedSpace.exp ((t - s) • B) f₀) =
      (NormedSpace.exp ((t - t₀) • B') - NormedSpace.exp ((t - t₀) • B)) x₀ +
        ∫ s in t₀..t, (NormedSpace.exp ((t - s) • B') - NormedSpace.exp ((t - s) • B)) f₀ := by
    rw [sub_apply]; simp_rw [sub_apply]
    rw [intervalIntegral.integral_sub ((hc B').intervalIntegrable t₀ t)
      ((hc B).intervalIntegrable t₀ t)]
    abel
  rw [hsplit]
  set M : ℝ := max ‖B‖ ‖B'‖
  have hM : 0 ≤ M := le_trans (norm_nonneg B) (le_max_left _ _)
  have hterm1 : ‖(NormedSpace.exp ((t - t₀) • B') - NormedSpace.exp ((t - t₀) • B)) x₀‖ ≤
      |t - t₀| * Real.exp (|t - t₀| * M) * ‖B' - B‖ * ‖x₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_exp_smul_sub_exp_smul_le B' B (t - t₀)) (norm_nonneg _))
  have hint : ∀ s ∈ uIoc t₀ t,
      ‖(NormedSpace.exp ((t - s) • B') - NormedSpace.exp ((t - s) • B)) f₀‖ ≤
        |t - t₀| * Real.exp (|t - t₀| * M) * ‖B' - B‖ * ‖f₀‖ := fun s hs ↦ by
    have hts : |t - s| ≤ |t - t₀| := by
      have hs' := Set.uIoc_subset_uIcc hs
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hs'
        rw [abs_of_nonneg (sub_nonneg.mpr hs'.2), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs'.1]
      · rw [uIcc_of_ge hle] at hs'
        rw [abs_of_nonpos (sub_nonpos.mpr hs'.1), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hs'.2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_exp_smul_sub_exp_smul_le B' B (t - s)) (norm_nonneg f₀)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hts (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hts hM))
        (Real.exp_nonneg _) (abs_nonneg _)) (norm_nonneg _)) (norm_nonneg f₀)
  exact (norm_add_le _ _).trans ((add_le_add hterm1
    (intervalIntegral.norm_integral_le_of_norm_le_const hint)).trans_eq (by ring))

/-- Uniform stability of the two-stage switched linear ODE solution on `[0, T]` under first-stage
generator perturbations `B₁' ≈ B₁`. -/
theorem norm_twoStageLinearSol_sub_le (B₁' B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ T t : ℝ}
    (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 T) :
    ‖twoStageLinearSol B₁' B₀ f₁ f₀ x₀ τ t - twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t‖ ≤
      Real.exp (T * ‖B₀‖) * (T * Real.exp (T * max ‖B₁‖ ‖B₁'‖) * (‖x₀‖ + T * ‖f₁‖)) *
        ‖B₁' - B₁‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set M₁ : ℝ := max ‖B₁‖ ‖B₁'‖
  have hM₁ : 0 ≤ M₁ := le_trans (norm_nonneg B₁) (le_max_left _ _)
  have hmono : ∀ r : ℝ, 0 ≤ r → r ≤ T →
      r * Real.exp (r * M₁) * (‖x₀‖ + r * ‖f₁‖) ≤ T * Real.exp (T * M₁) * (‖x₀‖ + T * ‖f₁‖) :=
    fun r hr hrT ↦ mul_le_mul
      (mul_le_mul hrT (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrT hM₁))
        (Real.exp_nonneg _) hT)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrT (norm_nonneg _)))
      (add_nonneg (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)))
      (mul_nonneg hT (Real.exp_nonneg _))
  by_cases hle : t ≤ τ
  · rw [twoStageLinearSol_of_le B₁' B₀ f₁ f₀ x₀ hle, twoStageLinearSol_of_le B₁ B₀ f₁ f₀ x₀ hle]
    have h1 := norm_affineLinearSol_sub_le B₁' B₁ f₁ x₀ 0 t
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    have h2 := mul_le_mul_of_nonneg_right (hmono t ht.1 ht.2) (norm_nonneg (B₁' - B₁))
    have hexp0 : 1 ≤ Real.exp (T * ‖B₀‖) := Real.one_le_exp (mul_nonneg hT (norm_nonneg B₀))
    have hC0 : 0 ≤ T * Real.exp (T * M₁) * (‖x₀‖ + T * ‖f₁‖) * ‖B₁' - B₁‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg hT (Real.exp_nonneg _))
        (add_nonneg (norm_nonneg _) (mul_nonneg hT (norm_nonneg _)))) (norm_nonneg _)
    exact (h1.trans h2).trans ((one_mul _).symm.le.trans
      ((mul_le_mul_of_nonneg_right hexp0 hC0).trans_eq (by ring)))
  · have hgt : τ < t := not_le.mp hle
    rw [twoStageLinearSol_of_gt B₁' B₀ f₁ f₀ x₀ hgt, twoStageLinearSol_of_gt B₁ B₀ f₁ f₀ x₀ hgt]
    have hstep2 := norm_affineLinearSol_sub_init_le B₀ f₀
      (affineLinearSol B₁' f₁ x₀ 0 τ) (affineLinearSol B₁ f₁ x₀ 0 τ) τ t
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hstep2
    have hstep1 := norm_affineLinearSol_sub_le B₁' B₁ f₁ x₀ 0 τ
    rw [sub_zero, abs_of_nonneg hτ] at hstep1
    have hexp : Real.exp ((t - τ) * ‖B₀‖) ≤ Real.exp (T * ‖B₀‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg B₀))
    exact (hstep2.trans (mul_le_mul hexp hstep1 (norm_nonneg _) (Real.exp_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hmono τ hτ (hgt.le.trans ht.2)) (norm_nonneg _))
        (Real.exp_nonneg _)).trans_eq (by ring))

/-- Uniform `C * ε` corollary of `ODE.norm_twoStageLinearSol_sub_le` when `‖B₁' - B₁‖ ≤ ε`. -/
theorem norm_twoStageLinearSol_sub_le_of_le (B₁' B₁ B₀ : X →L[ℝ] X) (f₁ f₀ x₀ : X) {τ T t ε : ℝ}
    (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 T) (hε : ‖B₁' - B₁‖ ≤ ε) :
    ‖twoStageLinearSol B₁' B₀ f₁ f₀ x₀ τ t - twoStageLinearSol B₁ B₀ f₁ f₀ x₀ τ t‖ ≤
      (Real.exp (T * ‖B₀‖) * (T * Real.exp (T * max ‖B₁‖ ‖B₁'‖) * (‖x₀‖ + T * ‖f₁‖))) * ε := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  refine (norm_twoStageLinearSol_sub_le B₁' B₁ B₀ f₁ f₀ x₀ hτ ht).trans
    (mul_le_mul_of_nonneg_left hε (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg hT (Real.exp_nonneg _))
        (add_nonneg (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))))))

end Perturbation

end ODE

/-! ### 4. Matrix Exponential Diagonalization and Modal ODE Equivalence -/

namespace Matrix

section ModalDiagonalization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix exponential of a diagonalizable matrix over `ℝ` or `ℂ`:
if `A = U * diagonal lam * Uinv` with `U * Uinv = 1` and `Uinv * U = 1`, then
`exp (t • A) = U * diagonal (fun i ↦ exp (t • lam i)) * Uinv`. -/
theorem exp_smul_conj_diagonal {A U Uinv : Matrix n n 𝕜} {lam : n → 𝕜}
    (hdiag : A = U * diagonal lam * Uinv) (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1) (t : 𝕜) :
    NormedSpace.exp (t • A) = U * diagonal (fun i ↦ NormedSpace.exp (t • lam i)) * Uinv := by
  let +nondep : NormedAlgebra ℚ 𝕜 := .restrictScalars ℚ ℝ 𝕜
  let u : (Matrix n n 𝕜)ˣ := ⟨U, Uinv, hUU, hUU'⟩
  have hsmul :
      t • A = (u : Matrix n n 𝕜) * diagonal (fun i ↦ t • lam i) * (↑u⁻¹ : Matrix n n 𝕜) := by
    change t • A = U * diagonal (fun i ↦ t • lam i) * Uinv
    rw [hdiag, ← Matrix.smul_mul t (U * diagonal lam) Uinv, ← Matrix.mul_smul U t (diagonal lam),
      ← Matrix.diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_units_conj u (diagonal fun i ↦ t • lam i), Matrix.exp_diagonal]
  simp only [Pi.exp_def, u, Units.inv_mk]

/-- Real-time specialization of `Matrix.exp_smul_conj_diagonal` over `ℝ` or `ℂ`. -/
theorem exp_real_smul_conj_diagonal {A U Uinv : Matrix n n 𝕜} {lam : n → 𝕜}
    (hdiag : A = U * diagonal lam * Uinv) (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1) (t : ℝ) :
    NormedSpace.exp (t • A) =
      U * diagonal (fun i ↦ NormedSpace.exp ((t : 𝕜) • lam i)) * Uinv := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t A]
  exact exp_smul_conj_diagonal hdiag hUU hUU' (t : 𝕜)

end ModalDiagonalization

section ComplexifiedModal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complexifying a real matrix commutes with taking the matrix exponential. -/
theorem exp_map_algebraMap_real_complex (A : Matrix n n ℝ) :
    (NormedSpace.exp A).map (algebraMap ℝ ℂ) = NormedSpace.exp (A.map (algebraMap ℝ ℂ)) := by
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let f : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hcont : Continuous f := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp f hcont A

/-- Complexified exponential formula for a real matrix `A` diagonalized over `ℂ`:
if `A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv`, then
`(exp (t • A)).map (algebraMap ℝ ℂ) = U * diagonal (fun i ↦ Complex.exp (t * lam i)) * Uinv`. -/
theorem exp_smul_real_map_conj_diagonal {A : Matrix n n ℝ} {U Uinv : Matrix n n ℂ} {lam : n → ℂ}
    (hdiag : A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv)
    (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1) (t : ℝ) :
    (NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ) =
      U * diagonal (fun i ↦ Complex.exp ((t : ℂ) * lam i)) * Uinv := by
  rw [exp_map_algebraMap_real_complex,
    show (t • A).map (algebraMap ℝ ℂ) = (t : ℂ) • A.map (algebraMap ℝ ℂ) by ext i j; simp,
    exp_smul_conj_diagonal hdiag hUU hUU' (t : ℂ),
    show (fun i : n ↦ NormedSpace.exp ((t : ℂ) • lam i)) =
        (fun i : n ↦ Complex.exp ((t : ℂ) * lam i)) by
      funext i; rw [smul_eq_mul, Complex.exp_eq_exp_ℂ]]

/-- Real modal ODE equivalence: if `A = U * diagonal lam * Uinv` over `ℝ` and `ξ : ℝ → (n → ℝ)`
solves the decoupled modal system `ξ'(t) = diagonal lam *ᵥ ξ t + Uinv *ᵥ P` with
`ξ t₀ = Uinv *ᵥ x₀`, then `U *ᵥ ξ t` is the Euclidean-space solution
`ODE.affineLinearSol (toEuclideanCLM A) (toLp 2 P) (toLp 2 x₀) t₀ t`. -/
theorem affineLinearSol_toEuclideanCLM_eq_modal {A U Uinv : Matrix n n ℝ} {lam P x₀ : n → ℝ}
    (hdiag : A = U * diagonal lam * Uinv) (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1)
    {ξ : ℝ → (n → ℝ)} {t₀ : ℝ}
    (hξ₀ : ξ t₀ = Uinv *ᵥ x₀)
    (hξ : ∀ t, HasDerivAt ξ (diagonal lam *ᵥ ξ t + Uinv *ᵥ P) t) (t : ℝ) :
    WithLp.toLp 2 (U *ᵥ ξ t) =
      ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
        (WithLp.toLp 2 P) (WithLp.toLp 2 x₀) t₀ t := by
  let L : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    ((EuclideanSpace.equiv n ℝ).symm.toLinearMap.comp (Matrix.mulVecLin U)).toContinuousLinearMap
  let u : ℝ → EuclideanSpace ℝ n := fun s ↦ L (ξ s)
  have hu₀ : u t₀ = WithLp.toLp 2 x₀ := by
    rw [show u t₀ = WithLp.toLp 2 (U *ᵥ ξ t₀) from rfl, hξ₀, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec]
  have hu : ∀ s, HasDerivAt u (toEuclideanCLM (𝕜 := ℝ) A (u s) + WithLp.toLp 2 P) s := fun s ↦ by
    refine (L.hasFDerivAt.comp_hasDerivAt s (hξ s)).congr_deriv ?_
    rw [show L (diagonal lam *ᵥ ξ s + Uinv *ᵥ P) =
          WithLp.toLp 2 (U *ᵥ (diagonal lam *ᵥ ξ s + Uinv *ᵥ P)) from rfl,
      show u s = WithLp.toLp 2 (U *ᵥ ξ s) from rfl, Matrix.toEuclideanCLM_toLp]
    have hAU : A * U = U * diagonal lam := by rw [hdiag, Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hAU]; rfl
  exact congrFun (ODE.eq_affineLinearSol_of_hasDerivAt hu₀ hu) t

/-- Complexified modal ODE equivalence for a real matrix `A : Matrix n n ℝ` diagonalized over `ℂ`:
if `A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv` and `ξ : ℝ → (n → ℂ)` solves the decoupled
complex modal system `ξ'(t) = diagonal lam *ᵥ ξ t + Uinv *ᵥ (P : n → ℂ)` with
`ξ t₀ = Uinv *ᵥ (x₀ : n → ℂ)`, then the real solution `ODE.affineLinearSol (toEuclideanCLM A)`
satisfies `(x t) i = (U *ᵥ ξ t) i` in `ℂ` (and hence `(x t) i = ((U *ᵥ ξ t) i).re`). -/
theorem affineLinearSol_real_eq_complex_modal {A : Matrix n n ℝ} {P x₀ : n → ℝ}
    {U Uinv : Matrix n n ℂ} {lam : n → ℂ}
    (hdiag : A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv)
    (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1)
    {ξ : ℝ → (n → ℂ)} {t₀ : ℝ}
    (hξ₀ : ξ t₀ = Uinv *ᵥ fun i ↦ (x₀ i : ℂ))
    (hξ : ∀ t, HasDerivAt ξ (diagonal lam *ᵥ ξ t + Uinv *ᵥ fun i ↦ (P i : ℂ)) t)
    (t : ℝ) (i : n) :
    ((ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
        (WithLp.toLp 2 P) (WithLp.toLp 2 x₀) t₀ t).ofLp i : ℂ) = (U *ᵥ ξ t) i := by
  let B_C : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
    (toEuclideanCLM (𝕜 := ℂ) (A.map (algebraMap ℝ ℂ))).restrictScalars ℝ
  let embed : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℂ n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v.ofLp j : ℂ)
        map_add' := fun v w ↦ by ext j; simp
        map_smul' := fun c v ↦ by ext j; simp }
  have hembed_comm (v : EuclideanSpace ℝ n) :
      embed (toEuclideanCLM (𝕜 := ℝ) A v) = B_C (embed v) := by
    ext j; simp [embed, B_C, Matrix.mulVec, dotProduct]
  let u₁ : ℝ → EuclideanSpace ℂ n := fun s ↦
    embed (ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
      (WithLp.toLp 2 P) (WithLp.toLp 2 x₀) t₀ s)
  have hu₁ : ∀ s, HasDerivAt u₁ (B_C (u₁ s) + embed (WithLp.toLp 2 P)) s := fun s ↦ by
    refine (embed.hasFDerivAt.comp_hasDerivAt s
      (ODE.hasDerivAt_affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
        (WithLp.toLp 2 P) (WithLp.toLp 2 x₀) t₀ s)).congr_deriv ?_
    rw [map_add, hembed_comm]
  let L : (n → ℂ) →L[ℝ] EuclideanSpace ℂ n :=
    (((EuclideanSpace.equiv n ℂ).symm.toLinearMap.comp
      (Matrix.mulVecLin U)).restrictScalars ℝ).toContinuousLinearMap
  have hL : ∀ v : n → ℂ, L v = WithLp.toLp 2 (U *ᵥ v) := fun _ ↦ rfl
  let u₂ : ℝ → EuclideanSpace ℂ n := fun s ↦ L (ξ s)
  have hu₂₀ : u₂ t₀ = embed (WithLp.toLp 2 x₀) := by
    ext j; simp only [u₂, hL, hξ₀, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, embed]; rfl
  have hu₂ : ∀ s, HasDerivAt u₂ (B_C (u₂ s) + embed (WithLp.toLp 2 P)) s := fun s ↦ by
    refine (L.hasFDerivAt.comp_hasDerivAt s (hξ s)).congr_deriv ?_
    have hAU : A.map (algebraMap ℝ ℂ) * U = U * diagonal lam := by
      rw [hdiag, Matrix.mul_assoc, hUU', Matrix.mul_one]
    have hvec : U *ᵥ (diagonal lam *ᵥ ξ s + Uinv *ᵥ fun k ↦ (P k : ℂ)) =
        A.map (algebraMap ℝ ℂ) *ᵥ (U *ᵥ ξ s) + fun k ↦ (P k : ℂ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hAU]
    ext j; exact congrFun hvec j
  have heq : u₁ = u₂ :=
    (ODE.eq_affineLinearSol_of_hasDerivAt (by simp [u₁]) hu₁).trans
      (ODE.eq_affineLinearSol_of_hasDerivAt hu₂₀ hu₂).symm
  exact congrArg (fun v : EuclideanSpace ℂ n ↦ v.ofLp i) (congrFun heq t)

/-- Real-part corollary of `Matrix.affineLinearSol_real_eq_complex_modal`. -/
theorem affineLinearSol_real_eq_re_complex_modal {A : Matrix n n ℝ} {P x₀ : n → ℝ}
    {U Uinv : Matrix n n ℂ} {lam : n → ℂ}
    (hdiag : A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv)
    (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1)
    {ξ : ℝ → (n → ℂ)} {t₀ : ℝ}
    (hξ₀ : ξ t₀ = Uinv *ᵥ fun i ↦ (x₀ i : ℂ))
    (hξ : ∀ t, HasDerivAt ξ (diagonal lam *ᵥ ξ t + Uinv *ᵥ fun i ↦ (P i : ℂ)) t)
    (t : ℝ) (i : n) :
    (ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
        (WithLp.toLp 2 P) (WithLp.toLp 2 x₀) t₀ t).ofLp i = ((U *ᵥ ξ t) i).re := by
  have h := affineLinearSol_real_eq_complex_modal hdiag hUU hUU' hξ₀ hξ t i
  exact (congrArg Complex.re h).trans rfl

end ComplexifiedModal

/-! ### 5. Second-Order Matrix ODE `M θ'' + D θ' + L θ = p` to First-Order Block Form -/

section SecondOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order companion state matrix on `(n ⊕ n)` for the second-order linear matrix ODE
`M θ'' + D θ' + L θ = p`, acting on `x = (θ', θ)`. -/
def secondOrderStateMatrix (M D L : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-(M⁻¹ * D)) (-(M⁻¹ * L)) 1 0

/-- First-order forcing vector on `(n ⊕ n)` for `M θ'' + D θ' + L θ = p`. -/
def secondOrderForcingVec (M : Matrix n n ℝ) (p : n → ℝ) : (n ⊕ n) → ℝ :=
  Sum.elim (M⁻¹ *ᵥ p) 0

/-- Definitional unfolding of `Matrix.secondOrderStateMatrix`. -/
theorem secondOrderStateMatrix_def (M D L : Matrix n n ℝ) :
    secondOrderStateMatrix M D L = Matrix.fromBlocks (-(M⁻¹ * D)) (-(M⁻¹ * L)) 1 0 :=
  rfl

/-- Definitional unfolding of `Matrix.secondOrderForcingVec`. -/
theorem secondOrderForcingVec_def (M : Matrix n n ℝ) (p : n → ℝ) :
    secondOrderForcingVec M p = Sum.elim (M⁻¹ *ᵥ p) 0 :=
  rfl

/-- Action of `Matrix.secondOrderStateMatrix` on a block vector `Sum.elim v u`. -/
@[simp]
theorem secondOrderStateMatrix_mulVec_sumElim (M D L : Matrix n n ℝ) (v u : n → ℝ) :
    secondOrderStateMatrix M D L *ᵥ Sum.elim v u =
      Sum.elim (-(M⁻¹ * D) *ᵥ v + -(M⁻¹ * L) *ᵥ u) v := by
  rw [secondOrderStateMatrix, Matrix.fromBlocks_mulVec]
  simp

/-- Combined drift + forcing action of the first-order companion system on `Sum.elim v u`. -/
theorem secondOrderStateMatrix_mulVec_add_forcing (M D L : Matrix n n ℝ) (p v u : n → ℝ) :
    secondOrderStateMatrix M D L *ᵥ Sum.elim v u + secondOrderForcingVec M p =
      Sum.elim (M⁻¹ *ᵥ (p - D *ᵥ v - L *ᵥ u)) v := by
  ext (i | i) <;>
    simp [secondOrderStateMatrix_mulVec_sumElim, secondOrderForcingVec, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  ring

/-- When `M` is invertible, `M *ᵥ a + D *ᵥ v + L *ᵥ u = p` is equivalent to
`a = M⁻¹ *ᵥ (p - D *ᵥ v - L *ᵥ u)`. -/
theorem secondOrder_accel_eq_iff {M : Matrix n n ℝ} (hM : IsUnit M)
    (D L : Matrix n n ℝ) (p a v u : n → ℝ) :
    M *ᵥ a + D *ᵥ v + L *ᵥ u = p ↔ a = M⁻¹ *ᵥ (p - D *ᵥ v - L *ᵥ u) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor
  · intro h
    have hMa : M *ᵥ a = p - D *ᵥ v - L *ᵥ u := by
      ext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi; simp only [Pi.sub_apply]
      linarith
    rw [← hMa, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Equivalence between the second-order matrix ODE `θ' = v`, `v' = M⁻¹ (p - D v - L θ)` and the
first-order block ODE
`(v, θ)' = secondOrderStateMatrix M D L *ᵥ (v, θ) + secondOrderForcingVec M p`. -/
theorem hasDerivAt_secondOrderState_iff (M D L : Matrix n n ℝ) (p : n → ℝ)
    (θ θ' : ℝ → (n → ℝ)) :
    ((∀ t, HasDerivAt θ (θ' t) t) ∧
      (∀ t, HasDerivAt θ' (M⁻¹ *ᵥ (p - D *ᵥ θ' t - L *ᵥ θ t)) t)) ↔
    ∀ t, HasDerivAt (fun s ↦ Sum.elim (θ' s) (θ s))
      (secondOrderStateMatrix M D L *ᵥ Sum.elim (θ' t) (θ t) + secondOrderForcingVec M p) t := by
  constructor
  · rintro ⟨hθ, hθ'⟩ t
    rw [secondOrderStateMatrix_mulVec_add_forcing, hasDerivAt_pi]
    rintro (i | i)
    · exact (hasDerivAt_pi.mp (hθ' t)) i
    · exact (hasDerivAt_pi.mp (hθ t)) i
  · intro h
    refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · simpa only [secondOrderStateMatrix_mulVec_add_forcing, Sum.elim_inr] using
        hasDerivAt_pi.mp (h t) (Sum.inr i)
    · simpa only [secondOrderStateMatrix_mulVec_add_forcing, Sum.elim_inl] using
        hasDerivAt_pi.mp (h t) (Sum.inl i)

/-- Equilibrium characterization for zero-velocity states: when `M` is invertible,
`(0, θ₀)` is an equilibrium of the first-order block system if and only if `L *ᵥ θ₀ = p`. -/
theorem secondOrderState_equilibrium_iff {M : Matrix n n ℝ} (hM : IsUnit M)
    (D L : Matrix n n ℝ) (p θ₀ : n → ℝ) :
    secondOrderStateMatrix M D L *ᵥ Sum.elim 0 θ₀ + secondOrderForcingVec M p = 0 ↔
      L *ᵥ θ₀ = p := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [secondOrderStateMatrix_mulVec_add_forcing, Matrix.mulVec_zero, sub_zero]
  constructor
  · intro h
    have h1 : M⁻¹ *ᵥ (p - L *ᵥ θ₀) = 0 := funext fun i ↦ by simpa using congrFun h (Sum.inl i)
    have h2 : p - L *ᵥ θ₀ = 0 := by
      have := congrArg (M *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    exact (sub_eq_zero.mp h2).symm
  · intro h
    ext (i | i) <;> simp [h]

/-- Full equilibrium characterization for the first-order block system: when `M` is invertible,
`(v, θ₀)` is an equilibrium if and only if `v = 0` and `L *ᵥ θ₀ = p`. -/
theorem secondOrderState_full_equilibrium_iff {M : Matrix n n ℝ} (hM : IsUnit M)
    (D L : Matrix n n ℝ) (p v θ₀ : n → ℝ) :
    secondOrderStateMatrix M D L *ᵥ Sum.elim v θ₀ + secondOrderForcingVec M p = 0 ↔
      v = 0 ∧ L *ᵥ θ₀ = p := by
  constructor
  · intro h
    have hv : v = 0 := funext fun i ↦ by
      simpa [secondOrderStateMatrix_mulVec_add_forcing, secondOrderForcingVec] using
        congrFun h (Sum.inr i)
    subst hv
    exact ⟨rfl, (secondOrderState_equilibrium_iff hM D L p θ₀).mp h⟩
  · rintro ⟨rfl, hL⟩
    exact (secondOrderState_equilibrium_iff hM D L p θ₀).mpr hL

/-- Any solution `(θ, θ')` of the second-order linear matrix ODE with initial state `(v₀, θ₀)` at
`t₀` coincides in `EuclideanSpace ℝ (n ⊕ n)` with `ODE.affineLinearSol` of the first-order
companion system. -/
theorem secondOrderState_eq_affineLinearSol {M D L : Matrix n n ℝ} {p v₀ θ₀ : n → ℝ}
    {θ θ' : ℝ → (n → ℝ)} {t₀ : ℝ}
    (hθ₀ : θ t₀ = θ₀) (hθ'₀ : θ' t₀ = v₀)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hθ' : ∀ t, HasDerivAt θ' (M⁻¹ *ᵥ (p - D *ᵥ θ' t - L *ᵥ θ t)) t) (t : ℝ) :
    WithLp.toLp 2 (Sum.elim (θ' t) (θ t)) =
      ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) (secondOrderStateMatrix M D L))
        (WithLp.toLp 2 (secondOrderForcingVec M p))
        (WithLp.toLp 2 (Sum.elim v₀ θ₀)) t₀ t := by
  let e : ((n ⊕ n) → ℝ) →L[ℝ] EuclideanSpace ℝ (n ⊕ n) :=
    (EuclideanSpace.equiv (n ⊕ n) ℝ).symm.toLinearMap.toContinuousLinearMap
  have hstate := (hasDerivAt_secondOrderState_iff M D L p θ θ').mp ⟨hθ, hθ'⟩
  have hu₀ : e (Sum.elim (θ' t₀) (θ t₀)) = WithLp.toLp 2 (Sum.elim v₀ θ₀) := by
    rw [hθ₀, hθ'₀]; rfl
  have hu : ∀ s, HasDerivAt (fun r ↦ e (Sum.elim (θ' r) (θ r)))
      (toEuclideanCLM (𝕜 := ℝ) (secondOrderStateMatrix M D L) (e (Sum.elim (θ' s) (θ s))) +
        WithLp.toLp 2 (secondOrderForcingVec M p)) s := by
    intro s
    exact (e.hasFDerivAt.comp_hasDerivAt s (hstate s)).congr_deriv rfl
  exact congrFun (ODE.eq_affineLinearSol_of_hasDerivAt hu₀ hu) t

end SecondOrder

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete `2 × 2` damped coupled oscillator witness:
with `M = diag(2, 2)`, `D = diag(2, 2)`, `L = [[1, -1], [-1, 1]]`, `p = ![1, -1]`, and
`θ₀ = ![1, 0]`, we verify invertibility of `M`, the equilibrium condition `L *ᵥ θ₀ = p`, the
first-order block ODE equivalence, and continuity of a two-stage stiffness switch at `τ = 1`. -/
theorem coupledDampedOscillator_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let p : Fin 2 → ℝ := ![1, -1]
    let θ₀ : Fin 2 → ℝ := ![1, 0]
    let B₁ := toEuclideanCLM (𝕜 := ℝ) (secondOrderStateMatrix M D L)
    let B₀ := toEuclideanCLM (𝕜 := ℝ) (secondOrderStateMatrix M D ((2 : ℝ) • L))
    let f := WithLp.toLp 2 (secondOrderForcingVec M p)
    let x₀ := WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) θ₀)
    IsUnit M ∧
    L *ᵥ θ₀ = p ∧
    secondOrderStateMatrix M D L *ᵥ Sum.elim 0 θ₀ + secondOrderForcingVec M p = 0 ∧
    (∀ t, HasDerivAt (fun _ : ℝ ↦ Sum.elim (0 : Fin 2 → ℝ) θ₀)
      (secondOrderStateMatrix M D L *ᵥ Sum.elim 0 θ₀ + secondOrderForcingVec M p) t) ∧
    Continuous (ODE.twoStageLinearSol B₁ B₀ f f x₀ 1) ∧
    ODE.twoStageLinearSol B₁ B₀ f f x₀ 1 1 = x₀ := by
  intro M D L p θ₀ B₁ B₀ f x₀
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det,
      show M.det = 4 by simp [M, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hL : L *ᵥ θ₀ = p := by
    ext i; fin_cases i <;> simp [L, θ₀, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heq : secondOrderStateMatrix M D L *ᵥ Sum.elim 0 θ₀ + secondOrderForcingVec M p = 0 :=
    (secondOrderState_equilibrium_iff hM D L p θ₀).mpr hL
  have hderiv : ∀ t, HasDerivAt (fun _ : ℝ ↦ Sum.elim (0 : Fin 2 → ℝ) θ₀)
      (secondOrderStateMatrix M D L *ᵥ Sum.elim 0 θ₀ + secondOrderForcingVec M p) t := fun t ↦ by
    rw [heq]; exact hasDerivAt_const t _
  have hBx : B₁ x₀ + f = 0 := by ext j; simpa [B₁, x₀, f] using congrFun heq j
  refine ⟨hM, hL, heq, hderiv, ODE.continuous_twoStageLinearSol B₁ B₀ f f x₀ 1, ?_⟩
  rw [ODE.twoStageLinearSol_at, ODE.affineLinearSol_eq_sub_steady hBx 0 1, sub_self, map_zero,
    add_zero]

/-- Concrete `2 × 2` harmonic oscillator witness illustrating complexified diagonalization of a
real skew-symmetric matrix `A = [[0, -1], [1, 0]]` with complex conjugate eigenvalues `±i` and
recovering the real cosine/sine trajectory `t ↦ (cos t, sin t)`. -/
theorem harmonicOscillator_complex_modal_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then -Complex.I else Complex.I
    let Uinv : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • Matrix.of fun i j ↦
      if j = 0 then 1 else if i = 0 then Complex.I else -Complex.I
    let lam : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv ∧
    U * Uinv = 1 ∧
    Uinv * U = 1 ∧
    ∀ t : ℝ,
      (ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
          (WithLp.toLp 2 (0 : Fin 2 → ℝ)) (WithLp.toLp 2 x₀) 0 t).ofLp 0 = Real.cos t ∧
      (ODE.affineLinearSol (toEuclideanCLM (𝕜 := ℝ) A)
          (WithLp.toLp 2 (0 : Fin 2 → ℝ)) (WithLp.toLp 2 x₀) 0 t).ofLp 1 = Real.sin t := by
  intro A U Uinv lam x₀
  have hUU : U * Uinv = 1 := by
    ext i j : 2
    apply Complex.ext <;>
      (fin_cases i <;> fin_cases j <;> simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]);
      norm_num
  have hUU' : Uinv * U = 1 := by
    ext i j : 2
    apply Complex.ext <;>
      (fin_cases i <;> fin_cases j <;> simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two]) <;>
      norm_num
  have hdiag : A.map (algebraMap ℝ ℂ) = U * diagonal lam * Uinv := by
    have hUD : U * diagonal lam = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Complex.I else -Complex.I) else 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, lam, Matrix.mul_apply, Matrix.diagonal]
    rw [hUD]
    ext i j : 2
    apply Complex.ext <;>
      (fin_cases i <;> fin_cases j <;> simp [A, Uinv, Matrix.mul_apply, Fin.sum_univ_two]);
      norm_num
  refine ⟨hdiag, hUU, hUU', fun t ↦ ?_⟩
  let ξ : ℝ → (Fin 2 → ℂ) := fun s ↦ ![(2⁻¹ : ℂ) * Complex.exp ((s : ℂ) * Complex.I),
      (2⁻¹ : ℂ) * Complex.exp (-((s : ℂ) * Complex.I))]
  have hξ₀ : ξ 0 = Uinv *ᵥ fun i ↦ (x₀ i : ℂ) := by
    ext i; fin_cases i <;> simp [ξ, Uinv, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hξ : ∀ s, HasDerivAt ξ
      (diagonal lam *ᵥ ξ s + Uinv *ᵥ fun i ↦ (((0 : Fin 2 → ℝ) i : ℝ) : ℂ)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have h0 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    fin_cases i
    · have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) Complex.I s := by
        simpa using h0.mul_const Complex.I
      refine (h1.cexp.const_mul (2⁻¹ : ℂ)).congr_deriv ?_
      simp [ξ, lam, Uinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · have h1 : HasDerivAt (fun r : ℝ ↦ -((r : ℂ) * Complex.I)) (-Complex.I) s :=
        ((h0.mul_const Complex.I).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      refine (h1.cexp.const_mul (2⁻¹ : ℂ)).congr_deriv ?_
      simp [ξ, lam, Uinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h0 := affineLinearSol_real_eq_re_complex_modal (P := 0) hdiag hUU hUU' hξ₀ hξ t 0
  have h1 := affineLinearSol_real_eq_re_complex_modal (P := 0) hdiag hUU hUU' hξ₀ hξ t 1
  constructor
  · rw [h0]
    have hcalc : (U *ᵥ ξ t) 0 = (Real.cos t : ℂ) := by
      simp only [U, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      rw [Complex.ofReal_cos, Complex.cos,
        show -((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I by ring]
      ring
    rw [hcalc, Complex.ofReal_re]
  · rw [h1]
    have hcalc : (U *ᵥ ξ t) 1 = (Real.sin t : ℂ) := by
      simp only [U, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Complex.ofReal_sin, Complex.sin,
        show -((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I by ring]
      have hI : (Complex.I : ℂ) * 2 ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; norm_num at this
      field_simp [hI]; ring
    rw [hcalc, Complex.ofReal_re]

end Witnesses

end Matrix

namespace ODE

/-- Sharpness witness for `ODE.twoStageLinearSol`: switching the constant forcing from `1` to `0`
at `τ = 1` produces a globally continuous piecewise-affine curve (`t` for `t ≤ 1`, `1` for `t > 1`)
that is not differentiable at the switching time `t = 1`, showing that one-sided within-set
derivatives at `τ` cannot in general be upgraded to a two-sided `HasDerivAt`. -/
theorem twoStageLinearSol_corner_not_differentiable_witness :
    let u := twoStageLinearSol (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) 0 0 1
    Continuous u ∧ (∀ t ≤ 1, u t = t) ∧ (∀ t ≥ 1, u t = 1) ∧ ¬ DifferentiableAt ℝ u 1 := by
  intro u
  have hleft : ∀ t ≤ 1, u t = t := fun t ht ↦ by
    simp [u, twoStageLinearSol_of_le _ _ _ _ _ ht, affineLinearSol_eq_duhamel]
  have hright : ∀ t ≥ 1, u t = 1 := fun t ht ↦ by
    change twoStageLinearSol (0 : ℝ →L[ℝ] ℝ) 0 1 0 0 1 t = 1
    rw [twoStageLinearSol_of_ge _ _ _ _ _ ht]; simp [affineLinearSol_eq_duhamel]
  refine ⟨continuous_twoStageLinearSol _ _ _ _ _ _, hleft, hright, fun hdiff ↦ ?_⟩
  have hL : HasDerivWithinAt u 1 (Iic 1) 1 := by
    simpa [u] using hasDerivWithinAt_twoStageLinearSol_Iic (0 : ℝ →L[ℝ] ℝ) 0 1 0 0 (le_refl (1 : ℝ))
  have hR : HasDerivWithinAt u 0 (Ici 1) 1 := by
    simpa [u] using hasDerivWithinAt_twoStageLinearSol_Ici (0 : ℝ →L[ℝ] ℝ) 0 1 0 0 (le_refl (1 : ℝ))
  have h1 : deriv u 1 = 1 := by
    rw [← (hdiff.hasDerivAt.hasDerivWithinAt (s := Iic 1)).derivWithin (uniqueDiffWithinAt_Iic 1),
      hL.derivWithin (uniqueDiffWithinAt_Iic 1)]
  have h0 : deriv u 1 = 0 := by
    rw [← (hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 1)).derivWithin (uniqueDiffWithinAt_Ici 1),
      hR.derivWithin (uniqueDiffWithinAt_Ici 1)]
  linarith

end ODE

end
