/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.TwoScaleStability
public import PaperLib.Optimization.Control.EllipticLagrangian

/-!
# A Posteriori Error Estimation for Two-Scale Linear-Quadratic Optimization

This module develops a Hilbert-space framework for a posteriori primal, dual, and output-functional
error estimation for linear-quadratic PDE-constrained optimization problems discretized by two-scale
Petrov–Galerkin localized orthogonal decomposition (PG–LOD) and its reduced-order approximations:

1. **Coarse-scale objective functional invariance**
   (`PaperLib.Optimization.Control.IsCoarseFunctional`,
   `PaperLib.Optimization.Control.linearQuadratic_coarse_vanish_fine`,
   `PaperLib.Optimization.Control.isCoarseFunctional_sub`): vanishing of linear and bilinear
   fine-scale components for coarse-scale-invariant linear-quadratic functionals.
2. **Two-scale dual problem, estimators, and multiscale reconstruction**
   (`PaperLib.Optimization.Control.twoScaleDualRhs`,
   `PaperLib.Optimization.Control.norm_twoScaleDualRhs_sub_le`,
   `PaperLib.Optimization.Control.twoScaleDualEnergyIndicator`,
   `PaperLib.Optimization.Control.twoScaleMultiscaleReconstruct`): Lipschitz continuity of the
   state-dependent dual right-hand side, residual-based dual energy indicator, and continuous linear
   multiscale state reconstruction operator.
3. **Coarse-scale and multiscale error extraction**
   (`PaperLib.Optimization.Control.coarse_norm_le_twoScaleANorm`,
   `PaperLib.Optimization.Control.multiscale_energyNorm_le_twoScaleANorm`,
   `PaperLib.Optimization.Control.sum_corrector_diff_energyNorm_le_twoScaleANorm`,
   `PaperLib.Optimization.Control.sum_corrector_diff_twoScaleLift_sub_le`): extraction of coarse
   norm, multiscale energy norm, and localized corrector discrepancy from
   `FiniteElement.twoScaleANorm`.
4. **Perturbed dual a posteriori error bounds**
   (`PaperLib.Optimization.Control.twoScale_dual_aPosteriori_of_infSup`,
   `PaperLib.Optimization.Control.twoScale_dual_aPosteriori`): reliability bounds for the two-scale
   adjoint error accounting for inexact primal state input.
5. **Linear-quadratic functional error identity and bounds**
   (`PaperLib.Optimization.Control.twoScaleTruncationTerm`,
   `PaperLib.Optimization.Control.linearQuadratic_twoScale_error_identity`,
   `PaperLib.Optimization.Control.coarse_primal_residual_eq_zero_of_coarseEq`,
   `PaperLib.Optimization.Control.idealMultiscale_orthogonal_idealCorrector`,
   `PaperLib.Optimization.Control.abs_twoScaleTruncationTerm_le`,
   `PaperLib.Optimization.Control.abs_linearQuadratic_twoScale_sub_le_of_truncation`,
   `PaperLib.Optimization.Control.abs_linearQuadratic_twoScale_sub_le`,
   `PaperLib.Optimization.Control.abs_linearQuadratic_twoScale_sub_le_of_coarseEq`): exact
   dual-weighted residual decomposition, ideal-multiscale orthogonality, localization-truncation
   estimates parameterized by an abstract localization error constant `ε_loc ≥ 0`, and output error
   bounds.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace PaperLib.Optimization.Control

open FiniteElement
open _root_.Optimization (linearQuadraticStateGrad linearQuadraticStateGrad_apply)
open scoped InnerProductSpace BigOperators

universe u w

/-! ### Coarse-Scale Objective Functional Invariance -/

section CoarseFunctional

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A functional `J : V → ℝ` is coarse-scale invariant with respect to a coarse subspace `V_H`
and a fine subspace `V_f` if `J (u_H + u_f) = J u_H` for all `u_H ∈ V_H` and `u_f ∈ V_f`. -/
def IsCoarseFunctional (J : V → ℝ) (V_H V_f : Submodule ℝ V) : Prop :=
  ∀ u_H ∈ V_H, ∀ u_f ∈ V_f, J (u_H + u_f) = J u_H

/-- Definitional unfolding of `PaperLib.Optimization.Control.IsCoarseFunctional`. -/
theorem isCoarseFunctional_def (J : V → ℝ) (V_H V_f : Submodule ℝ V) :
    IsCoarseFunctional J V_H V_f ↔ ∀ u_H ∈ V_H, ∀ u_f ∈ V_f, J (u_H + u_f) = J u_H := by rfl

/-- If a symmetric linear-quadratic functional `J v = Θ + j v + k v v` satisfies
`PaperLib.Optimization.Control.IsCoarseFunctional J V_H V_f`, then `j` vanishes on `V_f`, `k`
vanishes on `V_f × V_f`, and `k` vanishes on all cross pairs `V_H × V_f` and `V_f × V_H`. -/
theorem linearQuadratic_coarse_vanish_fine {J : V → ℝ} {Θ : ℝ} {j : StrongDual ℝ V}
    {k : V →L[ℝ] V →L[ℝ] ℝ} {V_H V_f : Submodule ℝ V}
    (hcoarse : IsCoarseFunctional J V_H V_f) (hJ : ∀ v : V, J v = Θ + j v + k v v)
    (hk : ∀ v w : V, k v w = k w v) {u_f : V} (hu_f : u_f ∈ V_f) :
    j u_f = 0 ∧ k u_f u_f = 0 ∧ ∀ u_H ∈ V_H, k u_H u_f = 0 ∧ k u_f u_H = 0 := by
  have hpos : Θ + j u_f + k u_f u_f = Θ := by
    have h1 := hcoarse 0 V_H.zero_mem u_f hu_f
    simpa only [hJ, zero_add, map_zero, add_zero] using h1
  have hneg : Θ - j u_f + k u_f u_f = Θ := by
    have h2 := hcoarse 0 V_H.zero_mem (-u_f) (V_f.neg_mem hu_f)
    simp only [hJ, zero_add, map_neg, neg_apply, neg_neg, map_zero, add_zero] at h2; linarith
  have hj0 : j u_f = 0 := by linarith
  have hkff0 : k u_f u_f = 0 := by linarith
  refine ⟨hj0, hkff0, fun u_H hu_H ↦ ?_⟩
  have hcross := hcoarse u_H hu_H u_f hu_f
  simp only [hJ, map_add, add_apply, hj0, hkff0, hk u_f u_H] at hcross
  have hkHf0 : k u_H u_f = 0 := by linarith
  exact ⟨hkHf0, (hk u_H u_f).symm.trans hkHf0⟩

/-- Under `PaperLib.Optimization.Control.IsCoarseFunctional`, subtracting a fine-scale component
`u_f ∈ V_f` from a coarse state `u_H ∈ V_H` leaves `J` unchanged. -/
theorem isCoarseFunctional_sub {J : V → ℝ} {V_H V_f : Submodule ℝ V}
    (hcoarse : IsCoarseFunctional J V_H V_f)
    {u_H : V} (hu_H : u_H ∈ V_H) {u_f : V} (hu_f : u_f ∈ V_f) :
    J (u_H - u_f) = J u_H := by
  rw [sub_eq_add_neg]; exact hcoarse u_H hu_H (-u_f) (V_f.neg_mem hu_f)

end CoarseFunctional

/-! ### Two-Scale Dual Problem, Error Indicator, and Multiscale Reconstruction -/

section TwoScaleDual

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w}

/-- The two-scale dual right-hand side `v ↦ j v_H + 2 * k v_H u_H` induced by the state
derivative of a linear-quadratic functional at coarse state `u_H`. -/
def twoScaleDualRhs (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (u_H : V) :
    StrongDual ℝ (TwoScaleSpace V_H W_loc) :=
  twoScaleRhs (linearQuadraticStateGrad j k u_H) V_H W_loc

/-- Definitional unfolding of `PaperLib.Optimization.Control.twoScaleDualRhs`. -/
theorem twoScaleDualRhs_def (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (u_H : V) :
    twoScaleDualRhs j k V_H W_loc u_H =
      twoScaleRhs (linearQuadraticStateGrad j k u_H) V_H W_loc := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Control.twoScaleDualRhs`. -/
@[simp]
theorem twoScaleDualRhs_apply (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (u_H : V)
    (v : TwoScaleSpace V_H W_loc) :
    twoScaleDualRhs j k V_H W_loc u_H v =
      j ((WithLp.ofLp v).1 : V) + 2 * k ((WithLp.ofLp v).1 : V) u_H := by
  rw [twoScaleDualRhs_def, twoScaleRhs_apply, linearQuadraticStateGrad_apply]

variable [Fintype ι_T]

/-- Lipschitz bound `‖twoScaleDualRhs ... u₁ - twoScaleDualRhs ... u₂‖ ≤ 2 * ‖k‖ * ‖u₁ - u₂‖`. -/
theorem norm_twoScaleDualRhs_sub_le (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (u₁ u₂ : V) :
    ‖twoScaleDualRhs j k V_H W_loc u₁ - twoScaleDualRhs j k V_H W_loc u₂‖ ≤
      2 * ‖k‖ * ‖u₁ - u₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, twoScaleDualRhs_apply, twoScaleDualRhs_apply]
  set vH : V := ((WithLp.ofLp v).1 : V)
  have hdiff : (j vH + 2 * k vH u₁) - (j vH + 2 * k vH u₂) = 2 * k vH (u₁ - u₂) := by
    rw [map_sub]; ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hvH_le : ‖vH‖ ≤ ‖v‖ := by
    have hsq : ‖vH‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_twoScaleSpace]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  calc 2 * |k vH (u₁ - u₂)|
      ≤ 2 * (‖k‖ * ‖vH‖ * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left (k.le_opNorm₂ vH (u₁ - u₂)) (by norm_num)
    _ ≤ 2 * (‖k‖ * ‖v‖ * ‖u₁ - u₂‖) := by gcongr
    _ = 2 * ‖k‖ * ‖u₁ - u₂‖ * ‖v‖ := by ring

/-- Residual-based two-scale dual energy error indicator evaluated at an approximate primal
coarse state `u_approx` and dual two-scale state `p`. -/
def twoScaleDualEnergyIndicator (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (γ_pg : ℝ)
    (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (u_approx : V) (p : TwoScaleSpace V_H W_loc) : ℝ :=
  twoScaleEnergyErrorIndicator γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
    (twoScaleDualRhs j k V_H W_loc u_approx) p

/-- Definitional unfolding of `PaperLib.Optimization.Control.twoScaleDualEnergyIndicator`. -/
theorem twoScaleDualEnergyIndicator_def (a : V →L[ℝ] V →L[ℝ] ℝ)
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (V_H : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) (γ_pg : ℝ) (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (u_approx : V) (p : TwoScaleSpace V_H W_loc) :
    twoScaleDualEnergyIndicator a a_loc ρ V_H W_loc γ_pg j k u_approx p =
      twoScaleEnergyErrorIndicator γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleDualRhs j k V_H W_loc u_approx) p := by
  rfl

/-- Continuous linear multiscale reconstruction operator `u ↦ u_H - ∑ t, u_t` from
`TwoScaleSpace V_H W_loc` into `V`. -/
def twoScaleMultiscaleReconstruct (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] V :=
  V_H.subtypeL.comp (twoScaleCoarse V_H W_loc) -
    ∑ t : ι_T, (W_loc t).subtypeL.comp
      ((PiLp.proj (2 : ENNReal) (fun t : ι_T ↦ ↥(W_loc t)) t).comp (twoScaleFine V_H W_loc))

/-- Definitional unfolding of `PaperLib.Optimization.Control.twoScaleMultiscaleReconstruct`. -/
theorem twoScaleMultiscaleReconstruct_def (V_H : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) :
    twoScaleMultiscaleReconstruct V_H W_loc =
      V_H.subtypeL.comp (twoScaleCoarse V_H W_loc) -
        ∑ t : ι_T, (W_loc t).subtypeL.comp
          ((PiLp.proj (2 : ENNReal) (fun t : ι_T ↦ ↥(W_loc t)) t).comp
            (twoScaleFine V_H W_loc)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.Control.twoScaleMultiscaleReconstruct`. -/
@[simp]
theorem twoScaleMultiscaleReconstruct_apply (V_H : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) (u : TwoScaleSpace V_H W_loc) :
    twoScaleMultiscaleReconstruct V_H W_loc u =
      ((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V) := by
  simp only [twoScaleMultiscaleReconstruct_def, sub_apply, ContinuousLinearMap.comp_apply,
    sum_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, twoScaleCoarse_apply,
    twoScaleFine_apply, PiLp.proj_apply]

end TwoScaleDual

/-! ### Coarse-Scale and Multiscale Error Extraction -/

section NormExtraction

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

/-- Coercivity `IsCoercive a` deduced from `α * ‖v‖ ^ 2 ≤ a v v` with `0 < α`. -/
theorem isCoercive_of_sq_le {a : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) : IsCoercive a :=
  ⟨α, hα, fun v ↦ by rw [mul_assoc, ← sq]; exact hcoer v⟩

/-- Coarse-component norm bound `‖u_H‖ ≤ C_I * (√α)⁻¹ * twoScaleANorm u`. -/
theorem coarse_norm_le_twoScaleANorm {a : V →L[ℝ] V →L[ℝ] ℝ}
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ α C_I : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hCI : 0 ≤ C_I)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (V_H : Submodule ℝ V)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (u : TwoScaleSpace V_H W_loc) :
    ‖((WithLp.ofLp u).1 : V)‖ ≤
      C_I * (Real.sqrt α)⁻¹ *
        twoScaleANorm (isCoercive_of_sq_le hα hcoer) W_loc a_loc ρ V_H u := by
  set h_a : IsCoercive a := isCoercive_of_sq_le hα hcoer
  set uH : V := ((WithLp.ofLp u).1 : V)
  set uf : ι_T → V := fun t ↦ ((WithLp.ofLp u).2.ofLp t : V)
  have hs := hstab (WithLp.ofLp u).1 uf (fun t ↦ ((WithLp.ofLp u).2.ofLp t).2)
  have hcoer_e := sqrt_mul_norm_le_energyNorm hα.le hcoer (uH - ∑ t : ι_T, uf t)
  have hnorm_le_e : ‖uH - ∑ t : ι_T, uf t‖ ≤
      (Real.sqrt α)⁻¹ * energyNorm a (uH - ∑ t : ι_T, uf t) := by
    have hm := mul_le_mul_of_nonneg_left hcoer_e (show 0 ≤ (Real.sqrt α)⁻¹ by positivity)
    rwa [show (Real.sqrt α)⁻¹ * (Real.sqrt α * ‖uH - ∑ t : ι_T, uf t‖) =
      ‖uH - ∑ t : ι_T, uf t‖ by field_simp [(Real.sqrt_pos.mpr hα).ne']] at hm
  have he_le_A : energyNorm a (uH - ∑ t : ι_T, uf t) ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u := by
    have hsq : energyNorm a (uH - ∑ t : ι_T, uf t) ^ 2 ≤
        twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 := by
      rw [sq_twoScaleANorm h_a W_loc a_loc hρ]
      exact le_add_of_nonneg_right (mul_nonneg hρ (Finset.sum_nonneg fun t _ ↦ sq_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (energyNorm_nonneg _ _),
      Real.sqrt_sq (twoScaleANorm_nonneg _ _ _ _ _ _)] at hsqrt
  exact (hs.trans (mul_le_mul_of_nonneg_left
    (hnorm_le_e.trans (mul_le_mul_of_nonneg_left he_le_A (by positivity))) hCI)).trans_eq
    (by ring)

/-- Multiscale reconstruction energy norm bound
`energyNorm a (twoScaleMultiscaleReconstruct V_H W_loc u) ≤ twoScaleANorm u`. -/
theorem multiscale_energyNorm_le_twoScaleANorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (V_H : Submodule ℝ V) (u : TwoScaleSpace V_H W_loc) :
    energyNorm a (twoScaleMultiscaleReconstruct V_H W_loc u) ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u := by
  have hsq : energyNorm a (twoScaleMultiscaleReconstruct V_H W_loc u) ^ 2 ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 := by
    rw [twoScaleMultiscaleReconstruct_apply, sq_twoScaleANorm h_a W_loc a_loc hρ]
    exact le_add_of_nonneg_right (mul_nonneg hρ (Finset.sum_nonneg fun t _ ↦ sq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (energyNorm_nonneg _ _),
    Real.sqrt_sq (twoScaleANorm_nonneg _ _ _ _ _ _)] at hsqrt

/-- Patch-corrector discrepancy bound for arbitrary `ρ > 0` and `v : TwoScaleSpace V_H W_loc`:
`energyNorm a (sumLocalCorrector v_H - ∑ t, v_t) ≤ √(C_ovl / ρ) * twoScaleANorm v`. -/
theorem sum_corrector_diff_energyNorm_le_twoScaleANorm {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ C_ovl : ℝ}
    (hρ : 0 < ρ) (hCovl : 0 ≤ C_ovl)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (V_H : Submodule ℝ V) (v : TwoScaleSpace V_H W_loc) :
    energyNorm a (sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp v).1 : V) -
        ∑ t : ι_T, ((WithLp.ofLp v).2.ofLp t : V)) ≤
      Real.sqrt (C_ovl / ρ) * twoScaleANorm h_a W_loc a_loc ρ V_H v := by
  set vH : V := ((WithLp.ofLp v).1 : V)
  set vf : ι_T → V := fun t ↦ ((WithLp.ofLp v).2.ofLp t : V)
  set Q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t vH : V)
  have hdiff_eq : sumLocalCorrector h_a W_loc a_loc vH - ∑ t : ι_T, vf t =
      ∑ t : ι_T, (Q t - vf t) := by
    rw [sumLocalCorrector_apply, Finset.sum_sub_distrib]
  have hovl_d := h_ovl (fun t ↦ Q t - vf t) fun t ↦
    Submodule.sub_mem (W_loc t) (localCorrector h_a W_loc a_loc t vH).2
      ((WithLp.ofLp v).2.ofLp t).2
  have hsum_le_A : ρ * ∑ t : ι_T, energyNorm a (Q t - vf t) ^ 2 ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H v ^ 2 := by
    rw [sq_twoScaleANorm h_a W_loc a_loc hρ.le]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hcoef : C_ovl = Real.sqrt (C_ovl / ρ) ^ 2 * ρ := by
    rw [Real.sq_sqrt (div_nonneg hCovl hρ.le), div_mul_cancel₀ _ hρ.ne']
  have hsq : energyNorm a (sumLocalCorrector h_a W_loc a_loc vH - ∑ t : ι_T, vf t) ^ 2 ≤
      (Real.sqrt (C_ovl / ρ) * twoScaleANorm h_a W_loc a_loc ρ V_H v) ^ 2 := by
    rw [hdiff_eq, mul_pow]
    calc energyNorm a (∑ t : ι_T, (Q t - vf t)) ^ 2
        ≤ C_ovl * ∑ t : ι_T, energyNorm a (Q t - vf t) ^ 2 := hovl_d
      _ = Real.sqrt (C_ovl / ρ) ^ 2 * (ρ * ∑ t : ι_T, energyNorm a (Q t - vf t) ^ 2) := by
          rw [← mul_assoc, ← hcoef]
      _ ≤ Real.sqrt (C_ovl / ρ) ^ 2 * twoScaleANorm h_a W_loc a_loc ρ V_H v ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le_A (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (energyNorm_nonneg _ _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (twoScaleANorm_nonneg _ _ _ _ _ _))] at hsqrt

/-- Corollary of `PaperLib.Optimization.Control.sum_corrector_diff_energyNorm_le_twoScaleANorm` for
`v = twoScaleLift h_a h_pg ℓ - u_rb`: the fine-scale discrepancy of `u_rb` is controlled by
`√(C_ovl / ρ) * twoScaleANorm (twoScaleLift h_a h_pg ℓ - u_rb)`. -/
theorem sum_corrector_diff_twoScaleLift_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {ρ C_ovl : ℝ} (hρ : 0 < ρ) (hCovl : 0 ≤ C_ovl)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (ℓ : StrongDual ℝ V) (u_rb : TwoScaleSpace V_H W_loc) :
    energyNorm a (sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp u_rb).1 : V) -
        ∑ t : ι_T, ((WithLp.ofLp u_rb).2.ofLp t : V)) ≤
      Real.sqrt (C_ovl / ρ) *
        twoScaleANorm h_a W_loc a_loc ρ V_H (twoScaleLift h_a h_pg ℓ - u_rb) := by
  set u_exact := twoScaleLift h_a h_pg ℓ
  have hgen := sum_corrector_diff_energyNorm_le_twoScaleANorm h_a W_loc a_loc hρ hCovl
    h_ovl V_H (u_exact - u_rb)
  have hfine_exact : ∑ t : ι_T, ((WithLp.ofLp u_exact).2.ofLp t : V) =
      sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp u_exact).1 : V) := by
    rw [sumLocalCorrector_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← twoScaleFine_apply V_H W_loc, twoScaleFine_ofLp_twoScaleLift,
      ← twoScaleCoarse_apply V_H W_loc, twoScaleCoarse_twoScaleLift]
  have hvec :
      sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp (u_exact - u_rb)).1 : V) -
          ∑ t : ι_T, ((WithLp.ofLp (u_exact - u_rb)).2.ofLp t : V) =
        -(sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp u_rb).1 : V) -
          ∑ t : ι_T, ((WithLp.ofLp u_rb).2.ofLp t : V)) := by
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, Submodule.coe_sub, PiLp.sub_apply,
      Finset.sum_sub_distrib, map_sub, hfine_exact]
    abel
  rwa [hvec, energyNorm_neg] at hgen

end NormExtraction

/-! ### Perturbed Two-Scale Dual A Posteriori Error Bounds -/

section DualAPosteriori

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

private theorem twoScaleANorm_twoScaleLift_sub_le_of_infSup {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {ρ γ_is : ℝ} (hγ_pos : 0 < γ_is)
    (h_is : ∀ v : TwoScaleSpace V_H W_loc,
      γ_is * twoScaleANorm h_a W_loc a_loc ρ V_H v ≤
        ‖twoScaleBilin a a_loc ρ V_H W_loc v‖)
    (ℓ : StrongDual ℝ V) (u : TwoScaleSpace V_H W_loc) :
    twoScaleANorm h_a W_loc a_loc ρ V_H (twoScaleLift h_a h_pg ℓ - u) ≤
      γ_is⁻¹ * ‖twoScaleRhs ℓ V_H W_loc - twoScaleBilin a a_loc ρ V_H W_loc u‖ := by
  set uStar := twoScaleLift h_a h_pg ℓ
  have hres : twoScaleRhs ℓ V_H W_loc - twoScaleBilin a a_loc ρ V_H W_loc u =
      twoScaleBilin a a_loc ρ V_H W_loc (uStar - u) := by
    ext v
    have hsol := (isTwoScaleSolution_def a a_loc ρ V_H W_loc ℓ uStar).mp
      (twoScaleLift_isTwoScaleSolution h_a h_pg ρ ℓ) v
    simp only [sub_apply, map_sub, hsol]
  rw [hres]
  have hm := mul_le_mul_of_nonneg_left (h_is (uStar - u)) (inv_nonneg.mpr hγ_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul] at hm

private theorem twoScaleANorm_twoScaleLift_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (ℓ : StrongDual ℝ V) (u : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let ρ := C_ovl * (β / α)
    twoScaleANorm h_a W_loc a_loc ρ V_H (twoScaleLift h_a h_pg ℓ - u) ≤
      twoScaleEnergyErrorIndicator γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) u := by
  intro h_a ρ
  have hγ_is_pos : 0 < γ_pg / Real.sqrt 5 :=
    div_pos hγ_pos (Real.sqrt_pos.mpr (by norm_num))
  have hbound := twoScaleANorm_twoScaleLift_sub_le_of_infSup h_a V_H W_loc a_loc h_pg hγ_is_pos
    (twoScaleBilin_infSup h_a hsym V_H W_loc a_loc hα hαβ hCovl hγ_pos hγ_le
      hcoer hbdd h_ovl hpg_is) ℓ u
  rw [twoScaleEnergyErrorIndicator_def]
  exact hbound.trans_eq (by rw [inv_div, div_eq_mul_inv])

/-- **Abstract perturbed two-scale dual a posteriori error bound**:
for arbitrary stabilization weight `ρ ≥ 0` and two-scale inf-sup stability constant `γ_is > 0`,
bounds `twoScaleANorm (p_exact - p_rb)` in terms of the primal and dual residual indicators. -/
theorem twoScale_dual_aPosteriori_of_infSup {a : V →L[ℝ] V →L[ℝ] ℝ}
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {ρ α C_I γ_is : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < α) (hCI : 0 ≤ C_I) (hγ_pos : 0 < γ_is)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_is : ∀ v : TwoScaleSpace V_H W_loc,
      γ_is * twoScaleANorm (isCoercive_of_sq_le hα hcoer) W_loc a_loc ρ V_H v ≤
        ‖twoScaleBilin a a_loc ρ V_H W_loc v‖)
    (l : StrongDual ℝ V) (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let p_exact := twoScaleLift h_a h_pg
      (linearQuadraticStateGrad j k ((WithLp.ofLp u_exact).1 : V))
    let Δ_pr := γ_is⁻¹ * ‖twoScaleRhs l V_H W_loc - B u_rb‖
    let η_du_rb := γ_is⁻¹ *
      ‖twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V) - B p_rb‖
    twoScaleANorm h_a W_loc a_loc ρ V_H (p_exact - p_rb) ≤
      γ_is⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb := by
  intro h_a B u_exact p_exact Δ_pr η_du_rb
  set u_exact_H : V := ((WithLp.ofLp u_exact).1 : V)
  set u_rb_H : V := ((WithLp.ofLp u_rb).1 : V)
  have hp_sol : B p_exact = twoScaleDualRhs j k V_H W_loc u_exact_H := by
    ext v; rw [twoScaleDualRhs_def]
    exact (isTwoScaleSolution_def a a_loc ρ V_H W_loc
      (linearQuadraticStateGrad j k u_exact_H) p_exact).mp
      (twoScaleLift_isTwoScaleSolution h_a h_pg ρ (linearQuadraticStateGrad j k u_exact_H)) v
  have hB_norm : ‖B (p_exact - p_rb)‖ ≤
      2 * ‖k‖ * ‖u_exact_H - u_rb_H‖ + ‖twoScaleDualRhs j k V_H W_loc u_rb_H - B p_rb‖ := by
    have hsplit : B (p_exact - p_rb) =
        (twoScaleDualRhs j k V_H W_loc u_exact_H - twoScaleDualRhs j k V_H W_loc u_rb_H) +
        (twoScaleDualRhs j k V_H W_loc u_rb_H - B p_rb) := by
      rw [map_sub, hp_sol]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_twoScaleDualRhs_sub_le j k V_H W_loc u_exact_H u_rb_H) le_rfl)
  have hu_coarse : ‖u_exact_H - u_rb_H‖ ≤ C_I * (Real.sqrt α)⁻¹ * Δ_pr := by
    rw [show u_exact_H - u_rb_H = ((WithLp.ofLp (u_exact - u_rb)).1 : V) by
      simp [u_exact_H, u_rb_H, WithLp.ofLp_sub]]
    exact (coarse_norm_le_twoScaleANorm W_loc a_loc hρ hα hCI hcoer V_H hstab
      (u_exact - u_rb)).trans (mul_le_mul_of_nonneg_left
      (twoScaleANorm_twoScaleLift_sub_le_of_infSup h_a V_H W_loc a_loc h_pg hγ_pos h_is l u_rb)
      (by positivity))
  have hm := mul_le_mul_of_nonneg_left (h_is (p_exact - p_rb)) (inv_nonneg.mpr hγ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul] at hm
  have hm2 := hm.trans (mul_le_mul_of_nonneg_left (hB_norm.trans
    (add_le_add (mul_le_mul_of_nonneg_left hu_coarse (by positivity)) le_rfl))
    (inv_nonneg.mpr hγ_pos.le))
  rwa [mul_add] at hm2

/-- **Two-scale PG–LOD perturbed dual a posteriori error bound**:
for exact primal solution `u_exact = twoScaleLift h_a h_pg l`, exact dual solution
`p_exact = twoScaleLift h_a h_pg (linearQuadraticStateGrad j k u_exact_H)`, and arbitrary
approximations `u_rb, p_rb : TwoScaleSpace V_H W_loc`,
`twoScaleANorm (p_exact - p_rb) ≤ √5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (√α)⁻¹ * Δ_pr)) + η_du_rb`. -/
theorem twoScale_dual_aPosteriori {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (l : StrongDual ℝ V) (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let p_exact := twoScaleLift h_a h_pg
      (linearQuadraticStateGrad j k ((WithLp.ofLp u_exact).1 : V))
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc ρ V_H W_loc γ_pg j k
      ((WithLp.ofLp u_rb).1 : V) p_rb
    twoScaleANorm h_a W_loc a_loc ρ V_H (p_exact - p_rb) ≤
      Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb := by
  intro h_a ρ B u_exact p_exact Δ_pr η_du_rb
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hρ_nn : 0 ≤ ρ := by positivity
  have hγ_is_pos : 0 < γ_pg / Real.sqrt 5 :=
    div_pos hγ_pos (Real.sqrt_pos.mpr (by norm_num))
  have hgen := twoScale_dual_aPosteriori_of_infSup V_H W_loc a_loc hρ_nn hα hCI hγ_is_pos hcoer
    h_pg hstab (twoScaleBilin_infSup h_a hsym V_H W_loc a_loc hα hαβ hCovl hγ_pos hγ_le
      hcoer hbdd h_ovl hpg_is) l j k u_rb p_rb
  have hinv : (γ_pg / Real.sqrt 5)⁻¹ = Real.sqrt 5 * γ_pg⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  dsimp only at hgen
  dsimp only [Δ_pr, η_du_rb, B]
  rw [twoScaleDualEnergyIndicator_def, twoScaleEnergyErrorIndicator_def,
    twoScaleEnergyErrorIndicator_def]
  simpa only [hinv] using hgen

end DualAPosteriori

/-! ### Output Functional Error Identity, Truncation Term, and A Posteriori Bounds -/

section FunctionalErrorBounds

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

/-- The fine-scale truncation/homogenization pairing
`a (twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb)) (∑ t, p_rb_t)` in the two-scale
dual-weighted residual identity. -/
def twoScaleTruncationTerm (a : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_exact u_rb p_rb : TwoScaleSpace V_H W_loc) : ℝ :=
  a (twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb))
    (∑ t : ι_T, ((WithLp.ofLp p_rb).2.ofLp t : V))

/-- Definitional unfolding of `PaperLib.Optimization.Control.twoScaleTruncationTerm`. -/
theorem twoScaleTruncationTerm_def (a : V →L[ℝ] V →L[ℝ] ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_exact u_rb p_rb : TwoScaleSpace V_H W_loc) :
    twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb =
      a (twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb))
        (∑ t : ι_T, ((WithLp.ofLp p_rb).2.ofLp t : V)) := by rfl

private theorem twoScaleBilin_twoScaleInl (a : V →L[ℝ] V →L[ℝ] ℝ)
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) (w_H : V_H) :
    twoScaleBilin a a_loc ρ V_H W_loc u (twoScaleInl V_H W_loc w_H) =
      a (twoScaleMultiscaleReconstruct V_H W_loc u) (w_H : V) := by
  rw [twoScaleBilin_apply, twoScaleMultiscaleReconstruct_apply]
  have h1 : ((WithLp.ofLp (twoScaleInl V_H W_loc w_H)).1 : V) = (w_H : V) := by
    rw [← twoScaleCoarse_apply V_H W_loc, twoScaleCoarse_twoScaleInl]
  have h2 : ∀ t : ι_T, ((WithLp.ofLp (twoScaleInl V_H W_loc w_H)).2.ofLp t : V) = 0 := fun t ↦ by
    rw [← twoScaleFine_apply V_H W_loc, twoScaleFine_twoScaleInl, PiLp.zero_apply,
      Submodule.coe_zero]
  rw [h1]; simp only [h2, map_zero, sub_self, Finset.sum_const_zero, mul_zero, add_zero]

omit [Fintype ι_T] in
private theorem twoScaleDualRhs_twoScaleInl (j : StrongDual ℝ V)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_H : V) (w_H : V_H) :
    twoScaleDualRhs j k V_H W_loc u_H (twoScaleInl V_H W_loc w_H) =
      j (w_H : V) + 2 * k (w_H : V) u_H := by
  rw [twoScaleDualRhs_apply, ← twoScaleCoarse_apply V_H W_loc, twoScaleCoarse_twoScaleInl]

omit [Fintype ι_T] in
private theorem twoScaleRhs_twoScaleInl (ℓ : StrongDual ℝ V)
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (w_H : V_H) :
    twoScaleRhs ℓ V_H W_loc (twoScaleInl V_H W_loc w_H) = ℓ (w_H : V) := by
  rw [twoScaleRhs_apply, ← twoScaleCoarse_apply V_H W_loc, twoScaleCoarse_twoScaleInl]

omit [InnerProductSpace ℝ V] [Fintype ι_T] in
private theorem linearQuadratic_sub_eq [NormedSpace ℝ V] (Θ : ℝ) (j : StrongDual ℝ V)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (hk : ∀ v w : V, k v w = k w v) (u₁ u₂ : V) :
    (Θ + j u₁ + k u₁ u₁) - (Θ + j u₂ + k u₂ u₂) =
      j (u₁ - u₂) + 2 * k (u₁ - u₂) u₂ + k (u₁ - u₂) (u₁ - u₂) := by
  have h1 : u₁ = (u₁ - u₂) + u₂ := by abel
  conv_lhs => rw [h1]
  simp only [map_add, add_apply, hk u₂ (u₁ - u₂)]
  ring

/-- **Exact algebraic error identity** for a linear-quadratic output functional
`J v = Θ + j v + k v v` evaluated at the coarse components of the exact two-scale solution
`u_exact` and an arbitrary two-scale approximation `(u_rb, p_rb)`. -/
theorem linearQuadratic_twoScale_error_identity
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ)
    (ha : ∀ x y : V, a x y = a y x) (hk : ∀ v w : V, k v w = k w v)
    {u_exact : TwoScaleSpace V_H W_loc}
    (hu_exact : IsTwoScaleSolution a a_loc ρ V_H W_loc l u_exact)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let e_H_sub : V_H := (WithLp.ofLp u_exact).1 - (WithLp.ofLp u_rb).1
    let e_H : V := ((WithLp.ofLp u_exact).1 : V) - ((WithLp.ofLp u_rb).1 : V)
    let e_f : V := ∑ t : ι_T, ((WithLp.ofLp u_exact).2.ofLp t : V) -
      ∑ t : ι_T, ((WithLp.ofLp u_rb).2.ofLp t : V)
    let p_rb_H_sub : V_H := (WithLp.ofLp p_rb).1
    let p_rb_ms : V := twoScaleMultiscaleReconstruct V_H W_loc p_rb
    J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V) =
      (twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V)
          (twoScaleInl V_H W_loc e_H_sub) -
        B p_rb (twoScaleInl V_H W_loc e_H_sub)) +
      k e_H e_H +
      (twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc p_rb_H_sub) -
        B u_rb (twoScaleInl V_H W_loc p_rb_H_sub)) -
      twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb +
      a e_f p_rb_ms := by
  intro J B e_H_sub e_H e_f p_rb_H_sub p_rb_ms
  set u_exact_H : V := ((WithLp.ofLp u_exact).1 : V)
  set u_rb_H : V := ((WithLp.ofLp u_rb).1 : V)
  set p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
  set p_rb_f : V := ∑ t : ι_T, ((WithLp.ofLp p_rb).2.ofLp t : V)
  set e_ms : V := twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb)
  have he_H_coe : (e_H_sub : V) = e_H := rfl
  have he_split : e_H = e_ms + e_f := by
    have hms : e_ms = e_H - e_f := by
      simp only [e_ms, twoScaleMultiscaleReconstruct_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, Submodule.coe_sub, PiLp.sub_apply, Finset.sum_sub_distrib]
      rfl
    rw [hms]; abel
  have hquad : J u_exact_H - J u_rb_H =
      twoScaleDualRhs j k V_H W_loc u_rb_H (twoScaleInl V_H W_loc e_H_sub) +
        k e_H e_H := by
    rw [twoScaleDualRhs_twoScaleInl, he_H_coe]
    exact linearQuadratic_sub_eq Θ j k hk u_exact_H u_rb_H
  have hBp : B p_rb (twoScaleInl V_H W_loc e_H_sub) = a p_rb_ms e_H := by
    rw [twoScaleBilin_twoScaleInl, he_H_coe]
  have hBu : B u_rb (twoScaleInl V_H W_loc p_rb_H_sub) =
      a (twoScaleMultiscaleReconstruct V_H W_loc u_rb) p_rb_H :=
    twoScaleBilin_twoScaleInl a a_loc ρ V_H W_loc u_rb p_rb_H_sub
  have hex : a (twoScaleMultiscaleReconstruct V_H W_loc u_exact) p_rb_H = l p_rb_H := by
    have hsol := (isTwoScaleSolution_def a a_loc ρ V_H W_loc l u_exact).mp hu_exact
      (twoScaleInl V_H W_loc p_rb_H_sub)
    rwa [twoScaleBilin_twoScaleInl, twoScaleRhs_twoScaleInl] at hsol
  have ha_ems_pH : a e_ms p_rb_H =
      twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc p_rb_H_sub) -
        B u_rb (twoScaleInl V_H W_loc p_rb_H_sub) := by
    rw [twoScaleRhs_twoScaleInl, hBu, ← hex]
    simp only [e_ms, map_sub, sub_apply]
  have ha_chain : a p_rb_ms e_H =
      (twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc p_rb_H_sub) -
          B u_rb (twoScaleInl V_H W_loc p_rb_H_sub)) -
        twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb + a e_f p_rb_ms := by
    rw [ha p_rb_ms e_H]
    conv_lhs => rw [he_split]
    rw [map_add, add_apply]
    conv_lhs =>
      arg 1
      rw [show p_rb_ms = p_rb_H - p_rb_f from twoScaleMultiscaleReconstruct_apply V_H W_loc p_rb,
        map_sub]
    rw [ha_ems_pH]; rfl
  linarith [hquad, hBp, ha_chain]

/-- When `u_rb` satisfies the coarse Petrov–Galerkin equation
`a (twoScaleMultiscaleReconstruct V_H W_loc u_rb) v_H = ℓ v_H` for all `v_H : V_H`, the coarse
primal residual term in `PaperLib.Optimization.Control.linearQuadratic_twoScale_error_identity`
vanishes identically. -/
theorem coarse_primal_residual_eq_zero_of_coarseEq
    (a : V →L[ℝ] V →L[ℝ] ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (ρ : ℝ) (ℓ : StrongDual ℝ V)
    {u_rb : TwoScaleSpace V_H W_loc}
    (hu_rb : ∀ v_H : V_H, a (twoScaleMultiscaleReconstruct V_H W_loc u_rb) (v_H : V) = ℓ (v_H : V))
    (w_H : V_H) :
    twoScaleRhs ℓ V_H W_loc (twoScaleInl V_H W_loc w_H) -
      twoScaleBilin a a_loc ρ V_H W_loc u_rb (twoScaleInl V_H W_loc w_H) = 0 := by
  rw [twoScaleRhs_twoScaleInl, twoScaleBilin_twoScaleInl, hu_rb w_H, sub_self]

/-- **Ideal-multiscale orthogonality**: for any `u_H, p_H : V`, the ideal multiscale function
`u_H - idealCorrector h_a V_f u_H` is `a`-orthogonal to `idealCorrector h_a V_f p_H`. -/
theorem idealMultiscale_orthogonal_idealCorrector {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (V_f : Submodule ℝ V) [CompleteSpace V_f] (u_H p_H : V) :
    a (u_H - (idealCorrector h_a V_f u_H : V)) (idealCorrector h_a V_f p_H : V) = 0 :=
  apply_sub_idealCorrector_eq_zero h_a V_f u_H (idealCorrector h_a V_f p_H).2

/-- **A posteriori bound on the fine-scale truncation term**:
under abstract corrector localization error bound `ε_loc ≥ 0`, bounds
`|twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb|` explicitly in terms of `Δ_pr`,
`twoScaleANorm (p_exact - p_rb)`, `ε_loc`, and `‖p_rb_H‖`. -/
theorem abs_twoScaleTruncationTerm_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (l_pr l_du : StrongDual ℝ V) (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l_pr
    let p_exact := twoScaleLift h_a h_pg l_du
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l_pr V_H W_loc) u_rb
    let p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
    |twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb| ≤
      Δ_pr * (ε_loc * Real.sqrt β * (1 + C_I * Real.sqrt (β / α)) * ‖p_rb_H‖ +
        (Real.sqrt (β / α))⁻¹ * twoScaleANorm h_a W_loc a_loc ρ V_H (p_exact - p_rb)) +
      Real.sqrt α * ‖p_rb_H‖ * Δ_pr := by
  intro h_a ρ B u_exact p_exact Δ_pr p_rb_H
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hCovl_pos : 0 < C_ovl := lt_of_lt_of_le zero_lt_one hCovl
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  have hρ_pos : 0 < ρ := mul_pos hCovl_pos (div_pos hβ hα)
  have hsqrt_rho : Real.sqrt (C_ovl / ρ) = (Real.sqrt (β / α))⁻¹ := by
    rw [show C_ovl / ρ = (β / α)⁻¹ by dsimp [ρ]; field_simp [hCovl_pos.ne', hα.ne', hβ.ne'],
      Real.sqrt_inv]
  set u_exact_H : V := ((WithLp.ofLp u_exact).1 : V)
  set u_rb_H : V := ((WithLp.ofLp u_rb).1 : V)
  have hfine_ex : ∑ t : ι_T, ((WithLp.ofLp u_exact).2.ofLp t : V) =
      sumLocalCorrector h_a W_loc a_loc u_exact_H := by
    rw [sumLocalCorrector_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ((WithLp.ofLp u_exact).2.ofLp t : V) =
      (localCorrector h_a W_loc a_loc t ((WithLp.ofLp u_exact).1 : V) : V)
    rw [← twoScaleFine_apply V_H W_loc, twoScaleFine_ofLp_twoScaleLift,
      ← twoScaleCoarse_apply V_H W_loc, twoScaleCoarse_twoScaleLift]
  set e_H : V := u_exact_H - u_rb_H
  set e_ms : V := twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb)
  set p_rb_f : V := ∑ t : ι_T, ((WithLp.ofLp p_rb).2.ofLp t : V)
  set u_rb_f : V := ∑ t : ι_T, ((WithLp.ofLp u_rb).2.ofLp t : V)
  set Q_loc := sumLocalCorrector h_a W_loc a_loc
  set Q_id : V → V := fun v ↦ (idealCorrector h_a V_f v : V)
  have hpr_norm := twoScaleANorm_twoScaleLift_sub_le hsym V_H W_loc a_loc hα hαβ
    hCovl hγ_pos hγ_le hcoer hbdd h_pg h_ovl hpg_is l_pr u_rb
  have hΔ_nn : 0 ≤ Δ_pr := (twoScaleANorm_nonneg _ _ _ _ _ _).trans hpr_norm
  have hems_le := (multiscale_energyNorm_le_twoScaleANorm h_a W_loc a_loc hρ_pos.le V_H
    (u_exact - u_rb)).trans hpr_norm
  have heH_le : ‖e_H‖ ≤ C_I * (Real.sqrt α)⁻¹ * Δ_pr := by
    rw [show e_H = ((WithLp.ofLp (u_exact - u_rb)).1 : V) by
      simp [e_H, u_exact_H, u_rb_H, WithLp.ofLp_sub]]
    exact (coarse_norm_le_twoScaleANorm W_loc a_loc hρ_pos.le hα hCI hcoer
      V_H hstab (u_exact - u_rb)).trans (mul_le_mul_of_nonneg_left hpr_norm (by positivity))
  have hp_diff : energyNorm a (p_rb_f - Q_loc p_rb_H) ≤
      (Real.sqrt (β / α))⁻¹ * twoScaleANorm h_a W_loc a_loc ρ V_H (p_exact - p_rb) := by
    rw [energyNorm_sub_comm, ← hsqrt_rho]
    exact sum_corrector_diff_twoScaleLift_sub_le h_a h_pg hρ_pos hCovl_pos.le h_ovl l_du p_rb
  have hu_diff : energyNorm a (u_rb_f - Q_loc u_rb_H) ≤ (Real.sqrt (β / α))⁻¹ * Δ_pr := by
    rw [energyNorm_sub_comm, ← hsqrt_rho]
    exact (sum_corrector_diff_twoScaleLift_sub_le h_a h_pg hρ_pos hCovl_pos.le h_ovl
      l_pr u_rb).trans (mul_le_mul_of_nonneg_left hpr_norm (Real.sqrt_nonneg _))
  have hp_id_le : energyNorm a (Q_id p_rb_H) ≤ Real.sqrt β * ‖p_rb_H‖ :=
    (energyNorm_idealCorrector_le h_a hsym V_f p_rb_H).trans
      (energyNorm_le_sqrt_mul_norm hβ.le hbdd p_rb_H)
  have hems_split : e_ms = (e_H - Q_id e_H) + (Q_id e_H - Q_loc e_H) +
      (u_rb_f - Q_loc u_rb_H) := by
    have hems_val : e_ms = (u_exact_H - Q_loc u_exact_H) - (u_rb_H - u_rb_f) := by
      simp only [e_ms, twoScaleMultiscaleReconstruct_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub, Submodule.coe_sub, PiLp.sub_apply, Finset.sum_sub_distrib,
        u_exact_H, u_rb_H, u_rb_f]
      rw [hfine_ex]; abel
    rw [hems_val, map_sub Q_loc u_exact_H u_rb_H]
    dsimp [e_H]; abel
  have htrunc_split : twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb =
      a e_ms (p_rb_f - Q_loc p_rb_H) + a e_ms (Q_loc p_rb_H - Q_id p_rb_H) +
      a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H) + a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H) := by
    rw [twoScaleTruncationTerm_def]
    change a e_ms p_rb_f = _
    conv_lhs => arg 2; rw [show p_rb_f = (p_rb_f - Q_loc p_rb_H) + (Q_loc p_rb_H - Q_id p_rb_H) +
      Q_id p_rb_H by abel]
    simp only [map_add]
    have horth := idealMultiscale_orthogonal_idealCorrector h_a V_f e_H p_rb_H
    have ha3 : a e_ms (Q_id p_rb_H) =
        a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H) + a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H) := by
      conv_lhs => arg 1; rw [hems_split]
      rw [map_add, map_add, add_apply, add_apply, horth, zero_add]
    linarith
  have ht1 := (abs_apply_le_energyNorm_mul hsym hapsd e_ms (p_rb_f - Q_loc p_rb_H)).trans
    (mul_le_mul hems_le hp_diff (energyNorm_nonneg _ _) hΔ_nn)
  have ht2 : |a e_ms (Q_loc p_rb_H - Q_id p_rb_H)| ≤
      Δ_pr * (ε_loc * Real.sqrt β * 1 * ‖p_rb_H‖) := by
    have hloc_p : energyNorm a (Q_loc p_rb_H - Q_id p_rb_H) ≤
        ε_loc * (Real.sqrt β * ‖p_rb_H‖) := by
      rw [energyNorm_sub_comm]
      exact (hdec p_rb_H).trans (mul_le_mul_of_nonneg_left
        (energyNorm_le_sqrt_mul_norm hβ.le hbdd p_rb_H) hε_loc)
    exact (abs_apply_le_energyNorm_mul hsym hapsd _ _).trans
      ((mul_le_mul hems_le hloc_p (energyNorm_nonneg _ _) hΔ_nn).trans_eq (by ring))
  have ht3 : |a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H)| ≤
      Δ_pr * (ε_loc * Real.sqrt β * (C_I * Real.sqrt (β / α)) * ‖p_rb_H‖) := by
    have hloc_e : energyNorm a (Q_id e_H - Q_loc e_H) ≤
        ε_loc * (Real.sqrt β * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) :=
      (hdec e_H).trans (mul_le_mul_of_nonneg_left
        ((energyNorm_le_sqrt_mul_norm hβ.le hbdd e_H).trans
          (mul_le_mul_of_nonneg_left heH_le (Real.sqrt_nonneg β))) hε_loc)
    have hmul := (abs_apply_le_energyNorm_mul hsym hapsd _ _).trans
      (mul_le_mul hloc_e hp_id_le (energyNorm_nonneg _ _) (mul_nonneg hε_loc (by positivity)))
    rw [← show Real.sqrt β * (Real.sqrt α)⁻¹ = Real.sqrt (β / α) by
      rw [Real.sqrt_div hβ.le, div_eq_mul_inv]]
    exact hmul.trans_eq (by ring)
  have ht4 : |a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H)| ≤ Real.sqrt α * ‖p_rb_H‖ * Δ_pr := by
    have hmul := (abs_apply_le_energyNorm_mul hsym hapsd _ _).trans
      (mul_le_mul hu_diff hp_id_le (energyNorm_nonneg _ _) (by positivity))
    have hcancel : (Real.sqrt (β / α))⁻¹ * Real.sqrt β = Real.sqrt α := by
      rw [Real.sqrt_div hβ.le, inv_div]; field_simp [(Real.sqrt_pos.mpr hβ).ne']
    exact hmul.trans_eq (by rw [← hcancel]; ring)
  rw [htrunc_split]
  have habs_sum :
      |a e_ms (p_rb_f - Q_loc p_rb_H) + a e_ms (Q_loc p_rb_H - Q_id p_rb_H) +
          a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H) + a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H)| ≤
        |a e_ms (p_rb_f - Q_loc p_rb_H)| + |a e_ms (Q_loc p_rb_H - Q_id p_rb_H)| +
          |a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H)| +
          |a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H)| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl)) le_rfl)
  have hstep :
      |a e_ms (p_rb_f - Q_loc p_rb_H) + a e_ms (Q_loc p_rb_H - Q_id p_rb_H) +
          a (Q_id e_H - Q_loc e_H) (Q_id p_rb_H) + a (u_rb_f - Q_loc u_rb_H) (Q_id p_rb_H)| ≤
        Δ_pr * ((Real.sqrt (β / α))⁻¹ * twoScaleANorm h_a W_loc a_loc ρ V_H (p_exact - p_rb)) +
        Δ_pr * (ε_loc * Real.sqrt β * 1 * ‖p_rb_H‖) +
        Δ_pr * (ε_loc * Real.sqrt β * (C_I * Real.sqrt (β / α)) * ‖p_rb_H‖) +
        Real.sqrt α * ‖p_rb_H‖ * Δ_pr := by
    linarith [habs_sum, ht1, ht2, ht3, ht4]
  exact hstep.trans_eq (by ring)

private theorem abs_linearQuadratic_twoScale_sub_trunc_of_coarseRes
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t : ι_T, W_loc t ≤ V_f) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (hk : ∀ v w : V, k v w = k w v)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) (R_pr : ℝ)
    (hR : |twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1) -
        twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc u_rb
          (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1)| ≤ R_pr) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let u_exact := twoScaleLift h_a h_pg l
    let B := twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc (C_ovl * (β / α)) V_H W_loc γ_pg
      j k ((WithLp.ofLp u_rb).1 : V) p_rb
    let Δ_du_bound :=
      Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb
    |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
      ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 + R_pr +
      |twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb| +
      (1 + C_I * Real.sqrt (β / α)) * Δ_pr *
        (ε_loc * Real.sqrt β * ‖((WithLp.ofLp p_rb).1 : V)‖ +
          (Real.sqrt (β / α))⁻¹ * Δ_du_bound) := by
  intro h_a J u_exact B Δ_pr η_du_rb Δ_du_bound
  set p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
  set ρ := C_ovl * (β / α)
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hCovl_pos : 0 < C_ovl := lt_of_lt_of_le zero_lt_one hCovl
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  have hρ_pos : 0 < ρ := mul_pos hCovl_pos (div_pos hβ hα)
  have hsqrt_rho : Real.sqrt (C_ovl / ρ) = (Real.sqrt (β / α))⁻¹ := by
    rw [show C_ovl / ρ = (β / α)⁻¹ by dsimp [ρ]; field_simp [hCovl_pos.ne', hα.ne', hβ.ne'],
      Real.sqrt_inv]
  set e_H_sub : V_H := (WithLp.ofLp u_exact).1 - (WithLp.ofLp u_rb).1
  set e_H : V := ((WithLp.ofLp u_exact).1 : V) - ((WithLp.ofLp u_rb).1 : V)
  set e_f : V := ∑ t : ι_T, ((WithLp.ofLp u_exact).2.ofLp t : V) -
    ∑ t : ι_T, ((WithLp.ofLp u_rb).2.ofLp t : V)
  set p_rb_H_sub : V_H := (WithLp.ofLp p_rb).1
  set p_rb_ms : V := twoScaleMultiscaleReconstruct V_H W_loc p_rb
  set p_rb_f : V := ∑ t : ι_T, ((WithLp.ofLp p_rb).2.ofLp t : V)
  set Q_loc := sumLocalCorrector h_a W_loc a_loc
  set Q_id : V → V := fun v ↦ (idealCorrector h_a V_f v : V)
  have hu_sol := twoScaleLift_isTwoScaleSolution h_a h_pg ρ l
  have hid := linearQuadratic_twoScale_error_identity (Θ := Θ) (j := j) (k := k)
    V_H W_loc a_loc ρ hsym hk hu_sol u_rb p_rb
  have hpr_norm := twoScaleANorm_twoScaleLift_sub_le hsym V_H W_loc a_loc hα hαβ
    hCovl hγ_pos hγ_le hcoer hbdd h_pg h_ovl hpg_is l u_rb
  have hΔ_nn : 0 ≤ Δ_pr := (twoScaleANorm_nonneg _ _ _ _ _ _).trans hpr_norm
  have hdu_norm := twoScale_dual_aPosteriori hsym V_H W_loc a_loc hα hαβ hCI hCovl
    hγ_pos hγ_le hcoer hbdd h_pg hstab h_ovl hpg_is l j k u_rb p_rb
  dsimp only at hdu_norm
  have heH_le : ‖e_H‖ ≤ C_I * (Real.sqrt α)⁻¹ * Δ_pr := by
    rw [show e_H = ((WithLp.ofLp (u_exact - u_rb)).1 : V) by simp [e_H, WithLp.ofLp_sub]]
    exact (coarse_norm_le_twoScaleANorm W_loc a_loc hρ_pos.le hα hCI hcoer
      V_H hstab (u_exact - u_rb)).trans (mul_le_mul_of_nonneg_left hpr_norm (by positivity))
  have hres_du : ‖twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V) - B p_rb‖ =
      (γ_pg / Real.sqrt 5) * η_du_rb := by
    dsimp only [η_du_rb, B]
    rw [twoScaleDualEnergyIndicator_def, twoScaleEnergyErrorIndicator_def]
    field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  have hterm1 :
      |twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V)
          (twoScaleInl V_H W_loc e_H_sub) -
        B p_rb (twoScaleInl V_H W_loc e_H_sub)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr := by
    have h1 := (twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V) - B p_rb).le_opNorm
      (twoScaleInl V_H W_loc e_H_sub)
    simp only [sub_apply, Real.norm_eq_abs, norm_twoScaleInl] at h1
    rw [hres_du] at h1
    change _ ≤ (γ_pg / Real.sqrt 5) * η_du_rb * ‖(e_H_sub : V)‖ at h1
    rw [Submodule.norm_coe] at h1
    have hη_nn : 0 ≤ η_du_rb := by
      dsimp only [η_du_rb]
      rw [twoScaleDualEnergyIndicator_def, twoScaleEnergyErrorIndicator_def]
      positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left heH_le
      (mul_nonneg (by positivity) hη_nn)).trans_eq (by ring))
  have hterm2 : |k e_H e_H| ≤ ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 := by
    have h1 : |k e_H e_H| ≤ ‖k‖ * ‖e_H‖ * ‖e_H‖ := k.le_opNorm₂ e_H e_H
    have h2 := pow_le_pow_left₀ (norm_nonneg _) heH_le 2
    calc |k e_H e_H| ≤ ‖k‖ * ‖e_H‖ ^ 2 := by linarith [sq ‖e_H‖]
      _ ≤ ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have hterm5 : |a e_f p_rb_ms| ≤
      (1 + C_I * Real.sqrt (β / α)) * Δ_pr *
        (ε_loc * Real.sqrt β * ‖p_rb_H‖ + (Real.sqrt (β / α))⁻¹ * Δ_du_bound) := by
    have hef_mem : e_f ∈ V_f := Submodule.sub_mem V_f
      (Submodule.sum_mem V_f fun t _ ↦ hsub t ((WithLp.ofLp u_exact).2.ofLp t).2)
      (Submodule.sum_mem V_f fun t _ ↦ hsub t ((WithLp.ofLp u_rb).2.ofLp t).2)
    have horth_ef : a e_f (p_rb_H - Q_id p_rb_H) = 0 := by
      rw [hsym]; exact apply_sub_idealCorrector_eq_zero h_a V_f p_rb_H hef_mem
    have ha_ef_split : a e_f p_rb_ms =
        a e_f (Q_id p_rb_H - Q_loc p_rb_H) + a e_f (Q_loc p_rb_H - p_rb_f) := by
      have hp_ms_eq : p_rb_ms = p_rb_H - p_rb_f :=
        twoScaleMultiscaleReconstruct_apply V_H W_loc p_rb
      conv_lhs =>
        arg 2
        rw [show p_rb_ms = (p_rb_H - Q_id p_rb_H) + (Q_id p_rb_H - Q_loc p_rb_H) +
            (Q_loc p_rb_H - p_rb_f) by rw [hp_ms_eq]; abel]
      simp only [map_add, horth_ef, zero_add]
    have hef_en : energyNorm a e_f ≤ (1 + C_I * Real.sqrt (β / α)) * Δ_pr := by
      have hef_eq : e_f = e_H - twoScaleMultiscaleReconstruct V_H W_loc (u_exact - u_rb) := by
        simp only [e_f, e_H, twoScaleMultiscaleReconstruct_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, Submodule.coe_sub, PiLp.sub_apply, Finset.sum_sub_distrib]
        abel
      have hems_en := (multiscale_energyNorm_le_twoScaleANorm h_a W_loc a_loc hρ_pos.le V_H
        (u_exact - u_rb)).trans hpr_norm
      have heH_en := (energyNorm_le_sqrt_mul_norm hβ.le hbdd e_H).trans
        (mul_le_mul_of_nonneg_left heH_le (Real.sqrt_nonneg β))
      have htri := (hef_eq ▸ energyNorm_sub_le hsym hapsd _ _).trans (add_le_add heH_en hems_en)
      rw [← show Real.sqrt β * (Real.sqrt α)⁻¹ = Real.sqrt (β / α) by
        rw [Real.sqrt_div hβ.le, div_eq_mul_inv]]
      exact htri.trans_eq (by ring)
    have hloc_p : energyNorm a (Q_id p_rb_H - Q_loc p_rb_H) ≤
        ε_loc * Real.sqrt β * ‖p_rb_H‖ :=
      (hdec p_rb_H).trans ((mul_le_mul_of_nonneg_left
        (energyNorm_le_sqrt_mul_norm hβ.le hbdd p_rb_H) hε_loc).trans_eq (by ring))
    have hp_diff : energyNorm a (Q_loc p_rb_H - p_rb_f) ≤
        (Real.sqrt (β / α))⁻¹ * Δ_du_bound := by
      rw [← hsqrt_rho]
      exact (sum_corrector_diff_twoScaleLift_sub_le h_a h_pg hρ_pos hCovl_pos.le h_ovl
        (linearQuadraticStateGrad j k ((WithLp.ofLp u_exact).1 : V)) p_rb).trans
        (mul_le_mul_of_nonneg_left hdu_norm (Real.sqrt_nonneg _))
    have hcoef_nn : 0 ≤ (1 + C_I * Real.sqrt (β / α)) * Δ_pr :=
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg hCI (Real.sqrt_nonneg _))) hΔ_nn
    rw [ha_ef_split]
    have ha1 := (abs_apply_le_energyNorm_mul hsym hapsd _ _).trans
      (mul_le_mul hef_en hloc_p (energyNorm_nonneg _ _) hcoef_nn)
    have ha2 := (abs_apply_le_energyNorm_mul hsym hapsd _ _).trans
      (mul_le_mul hef_en hp_diff (energyNorm_nonneg _ _) hcoef_nn)
    linarith [abs_add_le (a e_f (Q_id p_rb_H - Q_loc p_rb_H)) (a e_f (Q_loc p_rb_H - p_rb_f))]
  rw [hid]
  have habs_all :
      |(twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V)
            (twoScaleInl V_H W_loc e_H_sub) -
          B p_rb (twoScaleInl V_H W_loc e_H_sub)) +
        k e_H e_H +
        (twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc p_rb_H_sub) -
          B u_rb (twoScaleInl V_H W_loc p_rb_H_sub)) -
        twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb +
        a e_f p_rb_ms| ≤
      |twoScaleDualRhs j k V_H W_loc ((WithLp.ofLp u_rb).1 : V)
          (twoScaleInl V_H W_loc e_H_sub) -
        B p_rb (twoScaleInl V_H W_loc e_H_sub)| +
      |k e_H e_H| +
      |twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc p_rb_H_sub) -
        B u_rb (twoScaleInl V_H W_loc p_rb_H_sub)| +
      |twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb| +
      |a e_f p_rb_ms| :=
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  linarith [habs_all, hterm1, hterm2, hR, hterm5]

private theorem abs_linearQuadratic_twoScale_sub_le_of_coarseRes
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t : ι_T, W_loc t ≤ V_f) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (hk : ∀ v w : V, k v w = k w v)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) (R_pr : ℝ)
    (hR : |twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1) -
        twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc u_rb
          (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1)| ≤ R_pr) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc (C_ovl * (β / α)) V_H W_loc γ_pg
      j k ((WithLp.ofLp u_rb).1 : V) p_rb
    let B := twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let Δ_du_bound :=
      Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb
    |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
      ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 + R_pr +
      2 * (ε_loc * Real.sqrt β * (1 + C_I * Real.sqrt (β / α)) *
          ‖((WithLp.ofLp p_rb).1 : V)‖ * Δ_pr) +
      (2 + C_I * Real.sqrt (β / α)) * (Real.sqrt (β / α))⁻¹ * Δ_du_bound * Δ_pr +
      Real.sqrt α * ‖((WithLp.ofLp p_rb).1 : V)‖ * Δ_pr := by
  intro h_a J η_du_rb B u_exact Δ_pr Δ_du_bound
  set p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hΔ_nn : 0 ≤ Δ_pr := (twoScaleANorm_nonneg _ _ _ _ _ _).trans
    (twoScaleANorm_twoScaleLift_sub_le hsym V_H W_loc a_loc hα hαβ
      hCovl hγ_pos hγ_le hcoer hbdd h_pg h_ovl hpg_is l u_rb)
  have hmain := abs_linearQuadratic_twoScale_sub_trunc_of_coarseRes (Θ := Θ) (j := j) (k := k)
    (l := l) hsym V_H V_f W_loc hsub a_loc hα hαβ hCI hCovl hγ_pos hγ_le hε_loc
    hcoer hbdd h_pg hstab h_ovl hpg_is hdec hk u_rb p_rb R_pr hR
  have htrunc := abs_twoScaleTruncationTerm_le hsym V_H V_f W_loc a_loc hα hαβ
    hCI hCovl hγ_pos hγ_le hε_loc hcoer hbdd h_pg hstab h_ovl hpg_is hdec
    l (linearQuadraticStateGrad j k ((WithLp.ofLp u_exact).1 : V)) u_rb p_rb
  have hdu := twoScale_dual_aPosteriori hsym V_H W_loc a_loc hα hαβ hCI hCovl
    hγ_pos hγ_le hcoer hbdd h_pg hstab h_ovl hpg_is l j k u_rb p_rb
  have htrunc2 := htrunc.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdu (by positivity))) hΔ_nn) le_rfl)
  have hcomb :
      |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
        (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
        ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 + R_pr +
        (Δ_pr * (ε_loc * Real.sqrt β * (1 + C_I * Real.sqrt (β / α)) * ‖p_rb_H‖ +
          (Real.sqrt (β / α))⁻¹ * Δ_du_bound) +
        Real.sqrt α * ‖p_rb_H‖ * Δ_pr) +
        (1 + C_I * Real.sqrt (β / α)) * Δ_pr *
          (ε_loc * Real.sqrt β * ‖p_rb_H‖ + (Real.sqrt (β / α))⁻¹ * Δ_du_bound) := by
    linarith [hmain, htrunc2]
  exact hcomb.trans_eq (by ring)

private lemma coarse_primal_residual_le_opNorm
    {a : V →L[ℝ] V →L[ℝ] ℝ} {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    {C_ovl β α γ_pg : ℝ} (hγ_pos : 0 < γ_pg)
    (l : StrongDual ℝ V) (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    |twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1) -
        B u_rb (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1)| ≤
      (γ_pg / Real.sqrt 5) * Δ_pr * ‖((WithLp.ofLp p_rb).1 : V)‖ := by
  intro ρ B Δ_pr
  have hres_pr : ‖twoScaleRhs l V_H W_loc - B u_rb‖ = (γ_pg / Real.sqrt 5) * Δ_pr := by
    dsimp only [Δ_pr, B]; rw [twoScaleEnergyErrorIndicator_def]
    field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  have h1 := (twoScaleRhs l V_H W_loc - B u_rb).le_opNorm
    (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1)
  simp only [sub_apply, Real.norm_eq_abs, norm_twoScaleInl] at h1
  rwa [hres_pr] at h1

/-- **A posteriori output functional error bound (with explicit truncation term)**:
for `J v = Θ + j v + k v v`, bounds `|J u_exact_H - J u_rb_H|` in terms of `Δ_pr`, `η_du_rb`,
`‖k‖`, `|twoScaleTruncationTerm|`, `‖p_rb_H‖`, stability constants, and the abstract localization
error constant `ε_loc ≥ 0`. -/
theorem abs_linearQuadratic_twoScale_sub_le_of_truncation
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t : ι_T, W_loc t ≤ V_f) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (hk : ∀ v w : V, k v w = k w v)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc ρ V_H W_loc γ_pg j k
      ((WithLp.ofLp u_rb).1 : V) p_rb
    let p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
    let Δ_du_bound :=
      Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb
    |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
      ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 +
      (γ_pg / Real.sqrt 5) * Δ_pr * ‖p_rb_H‖ +
      |twoScaleTruncationTerm a V_H W_loc u_exact u_rb p_rb| +
      (1 + C_I * Real.sqrt (β / α)) * Δ_pr *
        (ε_loc * Real.sqrt β * ‖p_rb_H‖ + (Real.sqrt (β / α))⁻¹ * Δ_du_bound) := by
  intro h_a J ρ B u_exact Δ_pr η_du_rb p_rb_H Δ_du_bound
  exact abs_linearQuadratic_twoScale_sub_trunc_of_coarseRes hsym V_H V_f W_loc hsub a_loc
    hα hαβ hCI hCovl hγ_pos hγ_le hε_loc hcoer hbdd h_pg hstab h_ovl hpg_is hdec hk u_rb p_rb
    ((γ_pg / Real.sqrt 5) * Δ_pr * ‖p_rb_H‖)
    (coarse_primal_residual_le_opNorm hγ_pos l u_rb p_rb)

/-- **Fully computable a posteriori output functional error bound** eliminating
`twoScaleTruncationTerm` via `PaperLib.Optimization.Control.abs_twoScaleTruncationTerm_le` and
`PaperLib.Optimization.Control.twoScale_dual_aPosteriori`. -/
theorem abs_linearQuadratic_twoScale_sub_le
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t : ι_T, W_loc t ≤ V_f) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (hk : ∀ v w : V, k v w = k w v)
    (u_rb p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc ρ V_H W_loc γ_pg j k
      ((WithLp.ofLp u_rb).1 : V) p_rb
    let p_rb_H : V := ((WithLp.ofLp p_rb).1 : V)
    let Δ_du_bound :=
      Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb
    |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
      ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 +
      (γ_pg / Real.sqrt 5) * Δ_pr * ‖p_rb_H‖ +
      2 * (ε_loc * Real.sqrt β * (1 + C_I * Real.sqrt (β / α)) * ‖p_rb_H‖ * Δ_pr) +
      (2 + C_I * Real.sqrt (β / α)) * (Real.sqrt (β / α))⁻¹ * Δ_du_bound * Δ_pr +
      Real.sqrt α * ‖p_rb_H‖ * Δ_pr := by
  intro h_a J ρ B u_exact Δ_pr η_du_rb p_rb_H Δ_du_bound
  exact abs_linearQuadratic_twoScale_sub_le_of_coarseRes hsym V_H V_f W_loc hsub a_loc
    hα hαβ hCI hCovl hγ_pos hγ_le hε_loc hcoer hbdd h_pg hstab h_ovl hpg_is hdec hk u_rb p_rb
    ((γ_pg / Real.sqrt 5) * Δ_pr * ‖p_rb_H‖)
    (coarse_primal_residual_le_opNorm hγ_pos l u_rb p_rb)

/-- **Coarse-residual-free corollary**: when `u_rb` satisfies the coarse Petrov–Galerkin equation
`a (twoScaleMultiscaleReconstruct V_H W_loc u_rb) v_H = l v_H` for all `v_H : V_H`, the coarse
primal residual term `(γ_pg / √5) * Δ_pr * ‖p_rb_H‖` vanishes identically. -/
theorem abs_linearQuadratic_twoScale_sub_le_of_coarseEq
    {Θ : ℝ} {j : StrongDual ℝ V} {k : V →L[ℝ] V →L[ℝ] ℝ}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (V_f : Submodule ℝ V) [CompleteSpace V_f]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (hsub : ∀ t : ι_T, W_loc t ≤ V_f) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_I C_ovl γ_pg ε_loc : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 0 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hε_loc : 0 ≤ ε_loc)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_pg : IsCoercive
      (pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H))
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a
          ((w_H : V) - sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc) V_H w_H‖)
    (hdec : ∀ v : V,
      energyNorm a ((idealCorrector (isCoercive_of_sq_le hα hcoer) V_f v : V) -
          sumLocalCorrector (isCoercive_of_sq_le hα hcoer) W_loc a_loc v) ≤
        ε_loc * energyNorm a v)
    (hk : ∀ v w : V, k v w = k w v)
    {u_rb : TwoScaleSpace V_H W_loc}
    (hu_rb : ∀ v_H : V_H,
      a (twoScaleMultiscaleReconstruct V_H W_loc u_rb) (v_H : V) = l (v_H : V))
    (p_rb : TwoScaleSpace V_H W_loc) :
    let h_a := isCoercive_of_sq_le hα hcoer
    let J : V → ℝ := fun v ↦ Θ + j v + k v v
    let B := twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc
    let u_exact := twoScaleLift h_a h_pg l
    let Δ_pr := twoScaleEnergyErrorIndicator γ_pg B (twoScaleRhs l V_H W_loc) u_rb
    let η_du_rb := twoScaleDualEnergyIndicator a a_loc (C_ovl * (β / α)) V_H W_loc γ_pg
      j k ((WithLp.ofLp u_rb).1 : V) p_rb
    |J ((WithLp.ofLp u_exact).1 : V) - J ((WithLp.ofLp u_rb).1 : V)| ≤
      (γ_pg / Real.sqrt 5) * C_I * (Real.sqrt α)⁻¹ * η_du_rb * Δ_pr +
      ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr) ^ 2 +
      2 * (ε_loc * Real.sqrt β * (1 + C_I * Real.sqrt (β / α)) *
          ‖((WithLp.ofLp p_rb).1 : V)‖ * Δ_pr) +
      (2 + C_I * Real.sqrt (β / α)) * (Real.sqrt (β / α))⁻¹ *
        (Real.sqrt 5 * γ_pg⁻¹ * (2 * ‖k‖ * (C_I * (Real.sqrt α)⁻¹ * Δ_pr)) + η_du_rb) *
        Δ_pr +
      Real.sqrt α * ‖((WithLp.ofLp p_rb).1 : V)‖ * Δ_pr := by
  intro h_a J B u_exact Δ_pr η_du_rb
  have hR : |twoScaleRhs l V_H W_loc (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1) -
      B u_rb (twoScaleInl V_H W_loc (WithLp.ofLp p_rb).1)| ≤ 0 := by
    rw [coarse_primal_residual_eq_zero_of_coarseEq a V_H W_loc a_loc (C_ovl * (β / α))
      l hu_rb, abs_zero]
  exact (abs_linearQuadratic_twoScale_sub_le_of_coarseRes hsym V_H V_f W_loc hsub a_loc
    hα hαβ hCI hCovl hγ_pos hγ_le hε_loc hcoer hbdd h_pg hstab h_ovl hpg_is hdec hk u_rb p_rb
    0 hR).trans_eq (by ring)

end FunctionalErrorBounds

/-! ### Private Joint Non-Vacuity Verification -/

section NonVacuityWitness

private def witnessCoordLinear (c₀ c₁ : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  c₀ • EuclideanSpace.proj (0 : Fin 2) + c₁ • EuclideanSpace.proj (1 : Fin 2)

@[simp]
private theorem witnessCoordLinear_apply (c₀ c₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    witnessCoordLinear c₀ c₁ v = c₀ * v 0 + c₁ * v 1 := by simp [witnessCoordLinear]

private def witnessDiagBilin (d₀ d₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (witnessCoordLinear d₀ 0) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (witnessCoordLinear 0 d₁)

@[simp]
private theorem witnessDiagBilin_apply (d₀ d₁ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    witnessDiagBilin d₀ d₁ u v = d₀ * u 0 * v 0 + d₁ * u 1 * v 1 := by
  simp only [witnessDiagBilin, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, FunLike.coe_smul, Pi.smul_apply, witnessCoordLinear_apply, smul_eq_mul]
  ring

private def witnessVH : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ !₂[(1 : ℝ), 0]

private def witnessVf : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ !₂[(0 : ℝ), 1]

private def witnessWloc (_ : Unit) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := witnessVf

/-- Non-degenerate two-dimensional joint non-vacuity check for the main two-scale dual and
linear-quadratic output a posteriori error bounds. -/
example :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (hcoer : ∀ v : EuclideanSpace ℝ (Fin 2), (2 : ℝ) * ‖v‖ ^ 2 ≤ a v v)
      (V_H V_f : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace V_H) (_ : CompleteSpace V_f)
      (W_loc : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ t, CompleteSpace (W_loc t))
      (a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_pg : IsCoercive (pgLodForm a
        (sumLocalCorrector (isCoercive_of_sq_le (by norm_num : (0 : ℝ) < 2) hcoer) W_loc a_loc)
        V_H))
      (Θ : ℝ) (j l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (k : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (u_rb p_rb : TwoScaleSpace V_H W_loc),
      V_H ≠ ⊥ ∧ V_f ≠ ⊥ ∧ W_loc () = V_f ∧ a ≠ 0 ∧ l ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
      IsCoarseFunctional (fun v ↦ Θ + j v + k v v) V_H V_f ∧
      let h_a := isCoercive_of_sq_le (by norm_num : (0 : ℝ) < 2) hcoer
      let u_exact := twoScaleLift h_a h_pg l
      let p_exact := twoScaleLift h_a h_pg
        (linearQuadraticStateGrad j k ((WithLp.ofLp u_exact).1 : EuclideanSpace ℝ (Fin 2)))
      u_exact ≠ u_rb ∧ p_exact ≠ p_rb := by
  let a := witnessDiagBilin 2 3
  have ha_symm : ∀ x y, a x y = a y x := fun x y ↦ by simp only [a, witnessDiagBilin_apply]; ring
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp only [star_trivial]; ring
  have hcoer : ∀ v : EuclideanSpace ℝ (Fin 2), (2 : ℝ) * ‖v‖ ^ 2 ≤ a v v := fun v ↦ by
    rw [hnorm_sq v, witnessDiagBilin_apply]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hbdd : ∀ v : EuclideanSpace ℝ (Fin 2), a v v ≤ (3 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [hnorm_sq v, witnessDiagBilin_apply]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h_a : IsCoercive a := isCoercive_of_sq_le (by norm_num : (0 : ℝ) < 2) hcoer
  let a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun _ ↦ a
  have hQ_eq : ∀ v : EuclideanSpace ℝ (Fin 2),
      sumLocalCorrector h_a witnessWloc a_loc v =
        (idealCorrector h_a witnessVf v : EuclideanSpace ℝ (Fin 2)) := fun v ↦ by
    rw [sumLocalCorrector_apply, Finset.sum_eq_single ()]
    · rw [(eq_localCorrector h_a witnessWloc a_loc () fun z hz ↦
        apply_idealCorrector_eq h_a witnessVf v hz).symm]
    · intro b _ hb; exact absurd (Subsingleton.elim b ()) hb
    · intro hmem; exact absurd (Finset.mem_univ ()) hmem
  have hQ0 : ∀ w_H : witnessVH,
      sumLocalCorrector h_a witnessWloc a_loc (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := fun w_H ↦ by
    rw [hQ_eq]
    have hid0 : idealCorrector h_a witnessVf (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
      refine (eq_idealCorrector h_a witnessVf fun z hz ↦ ?_).symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w_H.2
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz
      rw [Submodule.coe_zero, map_zero, ← hc, ← hd, witnessDiagBilin_apply]; simp
    rw [hid0, Submodule.coe_zero]
  have h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a witnessWloc a_loc) witnessVH) :=
    ⟨2, by norm_num, fun w_H ↦ by
      rw [pgLodForm_apply, hQ0 w_H, sub_zero, mul_assoc, ← sq, ← Submodule.norm_coe w_H]
      exact hcoer (w_H : EuclideanSpace ℝ (Fin 2))⟩
  have hstab : ∀ (wH : witnessVH) (wf : Unit → EuclideanSpace ℝ (Fin 2)),
      (∀ t, wf t ∈ witnessWloc t) →
        ‖(wH : EuclideanSpace ℝ (Fin 2))‖ ≤
          (1 : ℝ) * ‖(wH : EuclideanSpace ℝ (Fin 2)) - ∑ t : Unit, wf t‖ := by
    intro wH wf hwf
    rw [one_mul, Finset.univ_unique, Finset.sum_singleton]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp wH.2
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hwf ())
    have hip : ⟪(wH : EuclideanSpace ℝ (Fin 2)), wf ()⟫_ℝ = 0 := by
      rw [← hc, ← hd, inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]; simp
    have hsq : ‖(wH : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        ‖(wH : EuclideanSpace ℝ (Fin 2)) - wf ()‖ ^ 2 := by
      rw [norm_sub_sq_real, hip, mul_zero, sub_zero]; linarith [sq_nonneg ‖wf ()‖]
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hovl : ∀ v : Unit → EuclideanSpace ℝ (Fin 2), (∀ t, v t ∈ witnessWloc t) →
      energyNorm a (∑ t : Unit, v t) ^ 2 ≤ (1 : ℝ) * ∑ t : Unit, energyNorm a (v t) ^ 2 :=
    fun v _ ↦ by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, le_refl]
  have hpg_is : ∀ w_H : witnessVH,
      (1 : ℝ) * energyNorm a ((w_H : EuclideanSpace ℝ (Fin 2)) -
          sumLocalCorrector h_a witnessWloc a_loc (w_H : EuclideanSpace ℝ (Fin 2))) ≤
        ‖pgLodForm a (sumLocalCorrector h_a witnessWloc a_loc) witnessVH w_H‖ := by
    intro w_H; rw [hQ0 w_H, sub_zero, one_mul]
    by_cases hw0 : ‖w_H‖ = 0
    · have hw_coe0 : (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
        rwa [← Submodule.norm_coe, norm_eq_zero] at hw0
      rw [hw_coe0, energyNorm_zero]; exact norm_nonneg _
    · have hw_pos : 0 < ‖w_H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hge := (pgLodForm a (sumLocalCorrector h_a witnessWloc a_loc) witnessVH w_H).le_opNorm
        w_H
      have hval : pgLodForm a (sumLocalCorrector h_a witnessWloc a_loc) witnessVH w_H w_H =
          energyNorm a (w_H : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
        rw [pgLodForm_apply, hQ0 w_H, sub_zero, sq_energyNorm (fun x ↦ h_a.apply_self_nonneg x)]
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hge
      have hle_e : ‖w_H‖ ≤ energyNorm a (w_H : EuclideanSpace ℝ (Fin 2)) := by
        have h1 : ‖w_H‖ ≤ Real.sqrt 2 * ‖w_H‖ :=
          le_mul_of_one_le_left (norm_nonneg _)
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
        exact h1.trans (by
          rw [← Submodule.norm_coe w_H]
          exact sqrt_mul_norm_le_energyNorm (by norm_num) hcoer _)
      have he_le : energyNorm a (w_H : EuclideanSpace ℝ (Fin 2)) *
          energyNorm a (w_H : EuclideanSpace ℝ (Fin 2)) ≤
          ‖pgLodForm a (sumLocalCorrector h_a witnessWloc a_loc) witnessVH w_H‖ *
            energyNorm a (w_H : EuclideanSpace ℝ (Fin 2)) := by
        rw [← sq]
        exact hge.trans (mul_le_mul_of_nonneg_left hle_e (norm_nonneg _))
      exact le_of_mul_le_mul_right he_le (lt_of_lt_of_le hw_pos hle_e)
  have hdec : ∀ v : EuclideanSpace ℝ (Fin 2),
      energyNorm a ((idealCorrector h_a witnessVf v : EuclideanSpace ℝ (Fin 2)) -
          sumLocalCorrector h_a witnessWloc a_loc v) ≤ (1 / 2 : ℝ) * energyNorm a v := fun v ↦ by
    rw [hQ_eq v, sub_self, energyNorm_zero]; exact mul_nonneg (by norm_num) (energyNorm_nonneg _ _)
  let Θ : ℝ := 5
  let j : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := witnessCoordLinear (-6) 0
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := witnessCoordLinear 4 3
  let k : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := witnessDiagBilin 1 0
  have hk_symm : ∀ v w, k v w = k w v := fun x y ↦ by simp only [k, witnessDiagBilin_apply]; ring
  have hcoarse : IsCoarseFunctional (fun v ↦ Θ + j v + k v v) witnessVH witnessVf := by
    intro u_H hu_H u_f hu_f
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_H
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hu_f
    simp [Θ, j, k, ← hc, ← hd]; ring
  let uH_rb : witnessVH := ⟨!₂[(1 : ℝ), 0], Submodule.subset_span (Set.mem_singleton _)⟩
  let u_rb : TwoScaleSpace witnessVH witnessWloc := twoScaleInl witnessVH witnessWloc uH_rb
  let p_rb : TwoScaleSpace witnessVH witnessWloc := 0
  have hγ_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have _ := twoScale_dual_aPosteriori ha_symm witnessVH witnessWloc a_loc (by norm_num)
    (by norm_num) zero_le_one (le_refl 1) zero_lt_one hγ_le hcoer hbdd h_pg hstab hovl hpg_is
    l j k u_rb p_rb
  have _ := abs_twoScaleTruncationTerm_le ha_symm witnessVH witnessVf witnessWloc a_loc
    (by norm_num) (by norm_num) zero_le_one (le_refl 1) zero_lt_one hγ_le (by norm_num) hcoer
    hbdd h_pg hstab hovl hpg_is hdec l (linearQuadraticStateGrad j k
      ((WithLp.ofLp (twoScaleLift h_a h_pg l)).1 : EuclideanSpace ℝ (Fin 2))) u_rb p_rb
  have _ := abs_linearQuadratic_twoScale_sub_le (Θ := Θ) (j := j) (k := k) (l := l) ha_symm
    witnessVH witnessVf witnessWloc (fun _ ↦ le_rfl) a_loc (by norm_num) (by norm_num) zero_le_one
    (le_refl 1) zero_lt_one hγ_le (by norm_num) hcoer hbdd h_pg hstab hovl hpg_is hdec hk_symm
    u_rb p_rb
  have hu_ne : twoScaleLift h_a h_pg l ≠ u_rb := fun heq ↦ by
    have hsol := apply_pgLodCoarseSol_eq h_pg l uH_rb
    have hce : pgLodCoarseSol h_pg l = uH_rb := by
      simpa [u_rb, twoScaleCoarse_twoScaleLift, twoScaleCoarse_twoScaleInl] using
        congrArg (twoScaleCoarse witnessVH witnessWloc) heq
    rw [hce, hQ0 uH_rb, sub_zero] at hsol
    change a (uH_rb : EuclideanSpace ℝ (Fin 2)) (uH_rb : EuclideanSpace ℝ (Fin 2)) =
      l (uH_rb : EuclideanSpace ℝ (Fin 2)) at hsol
    simp [a, l, uH_rb] at hsol
  have hp_ne : twoScaleLift h_a h_pg (linearQuadraticStateGrad j k
      ((WithLp.ofLp (twoScaleLift h_a h_pg l)).1 : EuclideanSpace ℝ (Fin 2))) ≠ p_rb := fun heq ↦ by
    set u_ex_H : EuclideanSpace ℝ (Fin 2) :=
      ((WithLp.ofLp (twoScaleLift h_a h_pg l)).1 : EuclideanSpace ℝ (Fin 2))
    have hu_ex_val : u_ex_H 0 = 2 := by
      have hsol := apply_pgLodCoarseSol_eq h_pg l uH_rb
      rw [hQ0 (pgLodCoarseSol h_pg l), sub_zero] at hsol
      change a (pgLodCoarseSol h_pg l : EuclideanSpace ℝ (Fin 2))
        (uH_rb : EuclideanSpace ℝ (Fin 2)) = l (uH_rb : EuclideanSpace ℝ (Fin 2)) at hsol
      have hex_eq : (pgLodCoarseSol h_pg l : EuclideanSpace ℝ (Fin 2)) = u_ex_H := by
        change (pgLodCoarseSol h_pg l : EuclideanSpace ℝ (Fin 2)) =
          ((WithLp.ofLp (twoScaleLift h_a h_pg l)).1 : EuclideanSpace ℝ (Fin 2))
        rw [← twoScaleCoarse_apply witnessVH witnessWloc, twoScaleCoarse_twoScaleLift]
      rw [hex_eq] at hsol; simp [a, l, uH_rb] at hsol; linarith
    have hsolp := apply_pgLodCoarseSol_eq h_pg (linearQuadraticStateGrad j k u_ex_H) uH_rb
    have hp_eq : pgLodCoarseSol h_pg (linearQuadraticStateGrad j k u_ex_H) = 0 := by
      simpa [p_rb, twoScaleCoarse_twoScaleLift] using
        congrArg (twoScaleCoarse witnessVH witnessWloc) heq
    rw [hp_eq, Submodule.coe_zero, map_zero, sub_zero, map_zero, zero_apply,
      linearQuadraticStateGrad_apply] at hsolp
    simp [j, k, uH_rb, hu_ex_val] at hsolp; norm_num at hsolp
  refine ⟨a, hcoer, witnessVH, witnessVf, inferInstance, inferInstance, witnessWloc,
    fun _ ↦ inferInstance, a_loc, h_pg, Θ, j, l, k, u_rb, p_rb, ?_, ?_, rfl, ?_, ?_, ?_, ?_,
    hcoarse, hu_ne, hp_ne⟩
  · intro h; have hm : !₂[(1 : ℝ), 0] ∈ witnessVH := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hm; simpa using congrArg (fun v : _ ↦ v.ofLp 0) hm
  · intro h; have hm : !₂[(0 : ℝ), 1] ∈ witnessVf := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hm; simpa using congrArg (fun v : _ ↦ v.ofLp 1) hm
  · intro h; simpa [a] using congrArg (fun B : _ →L[ℝ] _ →L[ℝ] ℝ ↦ B !₂[1, 0] !₂[1, 0]) h
  · intro h; simpa [l] using congrArg (fun φ : StrongDual ℝ _ ↦ φ !₂[1, 0]) h
  · intro h; simpa [j] using congrArg (fun φ : StrongDual ℝ _ ↦ φ !₂[1, 0]) h
  · intro h; simpa [k] using congrArg (fun B : _ →L[ℝ] _ →L[ℝ] ℝ ↦ B !₂[1, 0] !₂[1, 0]) h

end NonVacuityWitness

end PaperLib.Optimization.Control

end
