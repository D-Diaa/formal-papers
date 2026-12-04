/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.Optimization.Control.SingularPerturbation.AntiStabilizing

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.ODE.Gronwall

/-!
# Time-Rescaled TPBVP, Boundary-Layer Regulators, and Fast-Propagator Decay

This module develops the time-rescaled two-point boundary-value problem, initial and terminal
boundary-layer regulator asymptotics, and uniform fast-scale propagator decay and perturbation
estimates on a long horizon $T = \varepsilon^{-1} > 0$:

1. **Time-rescaled singular perturbation TPBVP**:
   - `Matrix.IsSingularPerturbationTPBVPSolOn` (with `_def` and `@[simp, grind =] _iff` APIs) and
     exact rescaling equivalence `t = T * τ, ε = T⁻¹` between `[0, T]` and `[0, 1]`
     (`Matrix.isSingularPerturbationTPBVPSolOn_iff_rescaled`).
   - Hamiltonian elimination equivalence `Matrix.isSingularPerturbationTPBVPSolOn_iff_hamiltonian`.
2. **Initial and terminal boundary-layer regulators**:
   - Boundary-layer trajectories `Matrix.initialBoundaryLayerState`,
     `Matrix.initialBoundaryLayerCostate`, `Matrix.initialBoundaryLayerControl`,
     `Matrix.terminalBoundaryLayerState`, `Matrix.terminalBoundaryLayerCostate`,
     `Matrix.terminalBoundaryLayerControl`, their ODEs, exponential decay bounds
     (`Matrix.exists_exp_decay_initialBoundaryLayerState`,
     `Matrix.exists_exp_decay_terminalBoundaryLayerState`), and infinite-horizon LQR
     completion-of-squares optimality (`Matrix.integral_stageCost_ge_of_isStabilizingCARE`).
3. **Uniform fast-propagator exponential decay and perturbation bounds**:
   - Time-dependent Lyapunov Gramian construction proving uniform exponential decay
     `‖Φ_ε(τ, σ)‖ ≤ K * exp (-α * (τ - σ) / ε)` for `0 ≤ σ ≤ τ ≤ 1` and `0 < ε ≤ ε₀` when
     `M : ℝ → Matrix n n ℝ` is `C¹` and pointwise Hurwitz stable on `[0, 1]`
     (`Matrix.exists_fastPropagator_exp_decay`).
   - Duhamel–Grönwall stability under `O(1)` generator perturbations
     (`Matrix.fastPropagator_perturbed_exp_decay`) and `O(ε)` frozen-endpoint exponential
     approximation (`Matrix.norm_fastPropagator_sub_exp_zero_le`,
     `Matrix.norm_fastPropagator_sub_exp_one_le`).

## Main declarations

- `Matrix.IsSingularPerturbationTPBVPSolOn`, `Matrix.isSingularPerturbationTPBVPSolOn_def`,
  `Matrix.isSingularPerturbationTPBVPSolOn_iff`,
  `Matrix.isSingularPerturbationTPBVPSolOn_iff_rescaled`,
  `Matrix.isSingularPerturbationTPBVPSolOn_iff_hamiltonian`.
- `Matrix.initialBoundaryLayerState`, `Matrix.initialBoundaryLayerCostate`,
  `Matrix.initialBoundaryLayerCostate_def`, `Matrix.initialBoundaryLayerCostate_apply`,
  `Matrix.initialBoundaryLayerControl`, `Matrix.initialBoundaryLayerControl_def`,
  `Matrix.initialBoundaryLayerControl_apply`, `Matrix.terminalBoundaryLayerState`,
  `Matrix.terminalBoundaryLayerCostate`, `Matrix.terminalBoundaryLayerCostate_def`,
  `Matrix.terminalBoundaryLayerCostate_apply`, `Matrix.terminalBoundaryLayerControl`,
  `Matrix.terminalBoundaryLayerControl_def`, `Matrix.terminalBoundaryLayerControl_apply`,
  `Matrix.hasDerivAt_initialBoundaryLayerState`, `Matrix.hasDerivAt_terminalBoundaryLayerState`,
  `Matrix.exists_exp_decay_initialBoundaryLayerState`,
  `Matrix.exists_exp_decay_terminalBoundaryLayerState`,
  `Matrix.integral_stageCost_ge_of_isStabilizingCARE`.
- `Matrix.exists_fastPropagator_exp_decay`, `Matrix.fastPropagator_perturbed_exp_decay`,
  `Matrix.norm_fastPropagator_sub_exp_zero_le`, `Matrix.norm_fastPropagator_sub_exp_one_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator MatrixOrder

namespace Matrix

/-! ### 1. Time-Rescaled Singular Perturbation TPBVP -/

section RescaledTPBVP

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Solution predicate on `S : Set ℝ` for the `ε`-scaled Hamiltonian two-point boundary-value
optimal control equations `ε x' = A(τ) x + B(τ) u`, `ε p' = -Q(τ) x - A(τ)ᵀ p`, and
`u(τ) = -R(τ)⁻¹ B(τ)ᵀ p(τ)`. -/
def IsSingularPerturbationTPBVPSolOn (A Q : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (ε : ℝ) (x p : ℝ → n → ℝ) (u : ℝ → m → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    HasDerivWithinAt x (ε⁻¹ • (A τ *ᵥ x τ + B τ *ᵥ u τ)) S τ ∧
    HasDerivWithinAt p (ε⁻¹ • (-Q τ *ᵥ x τ - (A τ)ᵀ *ᵥ p τ)) S τ ∧
    u τ = -((R τ)⁻¹ *ᵥ ((B τ)ᵀ *ᵥ p τ))

/-- Definitional expansion of `Matrix.IsSingularPerturbationTPBVPSolOn`. -/
theorem isSingularPerturbationTPBVPSolOn_def (A Q : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R : ℝ → Matrix m m ℝ) (ε : ℝ) (x p : ℝ → n → ℝ) (u : ℝ → m → ℝ) (S : Set ℝ) :
    IsSingularPerturbationTPBVPSolOn A Q B R ε x p u S =
      (∀ τ ∈ S,
        HasDerivWithinAt x (ε⁻¹ • (A τ *ᵥ x τ + B τ *ᵥ u τ)) S τ ∧
        HasDerivWithinAt p (ε⁻¹ • (-Q τ *ᵥ x τ - (A τ)ᵀ *ᵥ p τ)) S τ ∧
        u τ = -((R τ)⁻¹ *ᵥ ((B τ)ᵀ *ᵥ p τ))) := rfl

/-- Unfolding characterization of `Matrix.IsSingularPerturbationTPBVPSolOn`. -/
@[simp, grind =]
theorem isSingularPerturbationTPBVPSolOn_iff {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {ε : ℝ} {x p : ℝ → n → ℝ} {u : ℝ → m → ℝ} {S : Set ℝ} :
    IsSingularPerturbationTPBVPSolOn A Q B R ε x p u S ↔
      ∀ τ ∈ S,
        HasDerivWithinAt x (ε⁻¹ • (A τ *ᵥ x τ + B τ *ᵥ u τ)) S τ ∧
        HasDerivWithinAt p (ε⁻¹ • (-Q τ *ᵥ x τ - (A τ)ᵀ *ᵥ p τ)) S τ ∧
        u τ = -((R τ)⁻¹ *ᵥ ((B τ)ᵀ *ᵥ p τ)) := Iff.rfl

private lemma hasDerivWithinAt_comp_mul_left_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {f : ℝ → E} {f' : E} {τ : ℝ}
    (hf : HasDerivWithinAt f f' (Icc 0 T) (T * τ)) :
    HasDerivWithinAt (fun s ↦ f (T * s)) (T • f') (Icc 0 1) τ := by
  have hmap : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hT.le hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hT.le⟩
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ T * s) T (Icc 0 1) τ := by
    simpa using ((hasDerivAt_id τ).const_mul T).hasDerivWithinAt
  exact hf.scomp τ hlin hmap

private lemma hasDerivWithinAt_comp_inv_mul_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {g : ℝ → E} {g' : E} {t : ℝ}
    (hg : HasDerivWithinAt g g' (Icc 0 1) (T⁻¹ * t)) :
    HasDerivWithinAt (fun r ↦ g (T⁻¹ * r)) (T⁻¹ • g') (Icc 0 T) t := by
  have hmap : MapsTo (fun r : ℝ ↦ T⁻¹ * r) (Icc 0 T) (Icc 0 1) := fun r hr ↦
    ⟨mul_nonneg (inv_nonneg.mpr hT.le) hr.1,
      (mul_le_mul_of_nonneg_left hr.2 (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel₀ hT.ne')⟩
  have hlin : HasDerivWithinAt (fun r : ℝ ↦ T⁻¹ * r) T⁻¹ (Icc 0 T) t := by
    simpa using ((hasDerivAt_id t).const_mul T⁻¹).hasDerivWithinAt
  exact hg.scomp t hlin hmap

/-- **Exact time-rescaling equivalence** `t = T * τ, ε = T⁻¹` (`T > 0`): `(x, p, u)` solves the
unscaled LTV LQR two-point boundary-value equations on `[0, T]` if and only if
`τ ↦ (x (T * τ), p (T * τ), u (T * τ))` satisfies `IsSingularPerturbationTPBVPSolOn` with
`ε = T⁻¹` on `[0, 1]`. -/
theorem isSingularPerturbationTPBVPSolOn_iff_rescaled {T : ℝ} (hT : 0 < T)
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {x p : ℝ → n → ℝ} {u : ℝ → m → ℝ} :
    (∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) (Icc 0 T) t ∧
      HasDerivWithinAt p (-Q t *ᵥ x t - (A t)ᵀ *ᵥ p t) (Icc 0 T) t ∧
      u t = -((R t)⁻¹ *ᵥ ((B t)ᵀ *ᵥ p t))) ↔
    IsSingularPerturbationTPBVPSolOn (fun τ ↦ A (T * τ)) (fun τ ↦ Q (T * τ))
      (fun τ ↦ B (T * τ)) (fun τ ↦ R (T * τ)) T⁻¹
      (fun τ ↦ x (T * τ)) (fun τ ↦ p (T * τ)) (fun τ ↦ u (T * τ)) (Icc 0 1) := by
  refine ⟨fun h τ hτ ↦ ?_, fun h t ht ↦ ?_⟩
  · have ht : T * τ ∈ Icc 0 T :=
      ⟨mul_nonneg hT.le hτ.1, by simpa using mul_le_mul_of_nonneg_left hτ.2 hT.le⟩
    obtain ⟨hx, hp, hu⟩ := h (T * τ) ht
    refine ⟨?_, ?_, hu⟩
    · simpa only [inv_inv] using hasDerivWithinAt_comp_mul_left_Icc hT hx
    · simpa only [inv_inv] using hasDerivWithinAt_comp_mul_left_Icc hT hp
  · have hτ : T⁻¹ * t ∈ Icc 0 1 :=
      ⟨mul_nonneg (inv_nonneg.mpr hT.le) ht.1,
        (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel₀ hT.ne')⟩
    obtain ⟨hx, hp, hu⟩ := h (T⁻¹ * t) hτ
    have hx_id : (fun r ↦ x (T * (T⁻¹ * r))) = x :=
      funext fun r ↦ by rw [mul_inv_cancel_left₀ hT.ne']
    have hp_id : (fun r ↦ p (T * (T⁻¹ * r))) = p :=
      funext fun r ↦ by rw [mul_inv_cancel_left₀ hT.ne']
    have hx' := hasDerivWithinAt_comp_inv_mul_Icc hT hx
    have hp' := hasDerivWithinAt_comp_inv_mul_Icc hT hp
    rw [hx_id] at hx'
    rw [hp_id] at hp'
    dsimp only at hx' hp' hu
    rw [mul_inv_cancel_left₀ hT.ne', inv_inv, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
      at hx' hp'
    rw [mul_inv_cancel_left₀ hT.ne'] at hu
    exact ⟨hx', hp', hu⟩

/-- **Hamiltonian elimination equivalence**: eliminating `u(τ) = -R(τ)⁻¹ B(τ)ᵀ p(τ)` turns
`IsSingularPerturbationTPBVPSolOn` into the closed `2n × 2n` Hamiltonian ODE. -/
theorem isSingularPerturbationTPBVPSolOn_iff_hamiltonian
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {ε : ℝ} {x p : ℝ → n → ℝ} {u : ℝ → m → ℝ} {S : Set ℝ} :
    IsSingularPerturbationTPBVPSolOn A Q B R ε x p u S ↔
      (∀ τ ∈ S,
        HasDerivWithinAt x
          (ε⁻¹ • (A τ *ᵥ x τ - (B τ * (R τ)⁻¹ * (B τ)ᵀ) *ᵥ p τ)) S τ ∧
        HasDerivWithinAt p (ε⁻¹ • (-Q τ *ᵥ x τ - (A τ)ᵀ *ᵥ p τ)) S τ) ∧
      (∀ τ ∈ S, u τ = -((R τ)⁻¹ *ᵥ ((B τ)ᵀ *ᵥ p τ))) := by
  refine ⟨fun h ↦ ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ (h τ hτ).2.2⟩, fun ⟨hham, hu⟩ τ hτ ↦ ?_⟩
  · obtain ⟨hx, hp, hu⟩ := h τ hτ
    refine ⟨?_, hp⟩
    convert hx using 2
    rw [hu, Matrix.mulVec_neg, sub_eq_add_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · obtain ⟨hx, hp⟩ := hham τ hτ
    refine ⟨?_, hp, hu τ hτ⟩
    convert hx using 2
    rw [hu τ hτ, Matrix.mulVec_neg, sub_eq_add_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end RescaledTPBVP

/-! ### 2. Initial and Terminal Boundary-Layer Regulators -/

section BoundaryLayerRegulators

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Initial boundary-layer state trajectory** `x_a(γ) = exp(γ (A₀ - B₀ R₀⁻¹ B₀ᵀ P_a)) x₀`
solving `dx_a/dγ = A₀ x_a + B₀ u_a`, `x_a(0) = x₀`. -/
def initialBoundaryLayerState (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ)
    (P_a : Matrix n n ℝ) (x₀ : n → ℝ) (γ : ℝ) : n → ℝ :=
  NormedSpace.exp (γ • careClosedLoop A₀ B₀ R₀ P_a) *ᵥ x₀

/-- Definitional expansion of `Matrix.initialBoundaryLayerState`. -/
theorem initialBoundaryLayerState_def (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ)
    (P_a : Matrix n n ℝ) (x₀ : n → ℝ) (γ : ℝ) :
    initialBoundaryLayerState A₀ B₀ R₀ P_a x₀ γ =
      NormedSpace.exp (γ • careClosedLoop A₀ B₀ R₀ P_a) *ᵥ x₀ := rfl

/-- At `γ = 0`, `Matrix.initialBoundaryLayerState` equals `x₀`. -/
@[simp, grind =]
theorem initialBoundaryLayerState_zero (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ)
    (P_a : Matrix n n ℝ) (x₀ : n → ℝ) :
    initialBoundaryLayerState A₀ B₀ R₀ P_a x₀ 0 = x₀ := by
  simp [initialBoundaryLayerState_def]

/-- **Initial boundary-layer costate** `p_a(γ) = P_a x_a(γ)`. -/
def initialBoundaryLayerCostate (P_a : Matrix n n ℝ) (x_a : ℝ → n → ℝ) (γ : ℝ) : n → ℝ :=
  P_a *ᵥ x_a γ

omit [DecidableEq n] in
/-- Definitional expansion of `Matrix.initialBoundaryLayerCostate`. -/
theorem initialBoundaryLayerCostate_def (P_a : Matrix n n ℝ) (x_a : ℝ → n → ℝ) (γ : ℝ) :
    initialBoundaryLayerCostate P_a x_a γ = P_a *ᵥ x_a γ := rfl

omit [DecidableEq n] in
/-- Evaluation lemma for `Matrix.initialBoundaryLayerCostate`. -/
@[simp, grind =]
theorem initialBoundaryLayerCostate_apply (P_a : Matrix n n ℝ) (x_a : ℝ → n → ℝ) (γ : ℝ) :
    initialBoundaryLayerCostate P_a x_a γ = P_a *ᵥ x_a γ := rfl

/-- **Initial boundary-layer control** `u_a(γ) = -R₀⁻¹ B₀ᵀ P_a x_a(γ) = -K_a x_a(γ)`. -/
def initialBoundaryLayerControl (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ) (P_a : Matrix n n ℝ)
    (x_a : ℝ → n → ℝ) (γ : ℝ) : m → ℝ :=
  -(careGain B₀ R₀ P_a *ᵥ x_a γ)

omit [DecidableEq n] in
/-- Definitional expansion of `Matrix.initialBoundaryLayerControl`. -/
theorem initialBoundaryLayerControl_def (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ)
    (P_a : Matrix n n ℝ) (x_a : ℝ → n → ℝ) (γ : ℝ) :
    initialBoundaryLayerControl B₀ R₀ P_a x_a γ = -(careGain B₀ R₀ P_a *ᵥ x_a γ) := rfl

omit [DecidableEq n] in
/-- Evaluation lemma for `Matrix.initialBoundaryLayerControl`. -/
@[simp, grind =]
theorem initialBoundaryLayerControl_apply (B₀ : Matrix n m ℝ) (R₀ : Matrix m m ℝ)
    (P_a : Matrix n n ℝ) (x_a : ℝ → n → ℝ) (γ : ℝ) :
    initialBoundaryLayerControl B₀ R₀ P_a x_a γ = -(careGain B₀ R₀ P_a *ᵥ x_a γ) := rfl

/-- **Terminal boundary-layer state trajectory** `x_b(β) = exp(-β (A₁ - B₁ R₁⁻¹ B₁ᵀ P_b)) x_T`
solving `dx_b/dβ = -A₁ x_b - B₁ u_b`, `x_b(0) = x_T`. -/
def terminalBoundaryLayerState (A₁ : Matrix n n ℝ) (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (P_b : Matrix n n ℝ) (x_T : n → ℝ) (β : ℝ) : n → ℝ :=
  NormedSpace.exp ((-β) • careClosedLoop A₁ B₁ R₁ P_b) *ᵥ x_T

/-- Definitional expansion of `Matrix.terminalBoundaryLayerState`. -/
theorem terminalBoundaryLayerState_def (A₁ : Matrix n n ℝ) (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (P_b : Matrix n n ℝ) (x_T : n → ℝ) (β : ℝ) :
    terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T β =
      NormedSpace.exp ((-β) • careClosedLoop A₁ B₁ R₁ P_b) *ᵥ x_T := rfl

/-- At `β = 0`, `Matrix.terminalBoundaryLayerState` equals `x_T`. -/
@[simp, grind =]
theorem terminalBoundaryLayerState_zero (A₁ : Matrix n n ℝ) (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (P_b : Matrix n n ℝ) (x_T : n → ℝ) :
    terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T 0 = x_T := by
  simp [terminalBoundaryLayerState_def]

/-- **Terminal boundary-layer costate** `p_b(β) = P_b x_b(β)`. -/
def terminalBoundaryLayerCostate (P_b : Matrix n n ℝ) (x_b : ℝ → n → ℝ) (β : ℝ) : n → ℝ :=
  P_b *ᵥ x_b β

omit [DecidableEq n] in
/-- Definitional expansion of `Matrix.terminalBoundaryLayerCostate`. -/
theorem terminalBoundaryLayerCostate_def (P_b : Matrix n n ℝ) (x_b : ℝ → n → ℝ) (β : ℝ) :
    terminalBoundaryLayerCostate P_b x_b β = P_b *ᵥ x_b β := rfl

omit [DecidableEq n] in
/-- Evaluation lemma for `Matrix.terminalBoundaryLayerCostate`. -/
@[simp, grind =]
theorem terminalBoundaryLayerCostate_apply (P_b : Matrix n n ℝ) (x_b : ℝ → n → ℝ) (β : ℝ) :
    terminalBoundaryLayerCostate P_b x_b β = P_b *ᵥ x_b β := rfl

/-- **Terminal boundary-layer control** `u_b(β) = -R₁⁻¹ B₁ᵀ P_b x_b(β) = -K_b x_b(β)`. -/
def terminalBoundaryLayerControl (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ) (P_b : Matrix n n ℝ)
    (x_b : ℝ → n → ℝ) (β : ℝ) : m → ℝ :=
  -(careGain B₁ R₁ P_b *ᵥ x_b β)

omit [DecidableEq n] in
/-- Definitional expansion of `Matrix.terminalBoundaryLayerControl`. -/
theorem terminalBoundaryLayerControl_def (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (P_b : Matrix n n ℝ) (x_b : ℝ → n → ℝ) (β : ℝ) :
    terminalBoundaryLayerControl B₁ R₁ P_b x_b β = -(careGain B₁ R₁ P_b *ᵥ x_b β) := rfl

omit [DecidableEq n] in
/-- Evaluation lemma for `Matrix.terminalBoundaryLayerControl`. -/
@[simp, grind =]
theorem terminalBoundaryLayerControl_apply (B₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (P_b : Matrix n n ℝ) (x_b : ℝ → n → ℝ) (β : ℝ) :
    terminalBoundaryLayerControl B₁ R₁ P_b x_b β = -(careGain B₁ R₁ P_b *ᵥ x_b β) := rfl

private lemma hasDerivAt_exp_smul_mulVec (M : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) t := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A *ᵥ v
        map_add' := fun A B ↦ Matrix.add_mulVec A B v
        map_smul' := fun r A ↦ Matrix.smul_mulVec r A v }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' M t
  refine (L.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
  change (M * NormedSpace.exp (t • M)) *ᵥ v = M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)
  rw [Matrix.mulVec_mulVec]

/-- The initial boundary-layer trajectory solves `dx_a/dγ = A₀ x_a + B₀ u_a`. -/
theorem hasDerivAt_initialBoundaryLayerState (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ)
    (R₀ : Matrix m m ℝ) (P_a : Matrix n n ℝ) (x₀ : n → ℝ) (γ : ℝ) :
    HasDerivAt (initialBoundaryLayerState A₀ B₀ R₀ P_a x₀)
      (A₀ *ᵥ initialBoundaryLayerState A₀ B₀ R₀ P_a x₀ γ +
        B₀ *ᵥ initialBoundaryLayerControl B₀ R₀ P_a
          (initialBoundaryLayerState A₀ B₀ R₀ P_a x₀) γ) γ := by
  refine (hasDerivAt_exp_smul_mulVec (careClosedLoop A₀ B₀ R₀ P_a) x₀ γ).congr_deriv ?_
  simp only [initialBoundaryLayerState_def, initialBoundaryLayerControl_apply, careClosedLoop_def,
    careGain_def, Matrix.add_mul, Matrix.neg_mul, add_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec,
    Matrix.mul_assoc, sub_eq_add_neg]

/-- The terminal boundary-layer trajectory solves `dx_b/dβ = -A₁ x_b - B₁ u_b`. -/
theorem hasDerivAt_terminalBoundaryLayerState (A₁ : Matrix n n ℝ) (B₁ : Matrix n m ℝ)
    (R₁ : Matrix m m ℝ) (P_b : Matrix n n ℝ) (x_T : n → ℝ) (β : ℝ) :
    HasDerivAt (terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T)
      (-A₁ *ᵥ terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T β -
        B₁ *ᵥ terminalBoundaryLayerControl B₁ R₁ P_b
          (terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T) β) β := by
  have heq : terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T =
      fun s ↦ NormedSpace.exp (s • (-careClosedLoop A₁ B₁ R₁ P_b)) *ᵥ x_T := by
    ext s; simp only [terminalBoundaryLayerState_def, smul_neg, neg_smul]
  rw [heq]
  refine (hasDerivAt_exp_smul_mulVec (-careClosedLoop A₁ B₁ R₁ P_b) x_T β).congr_deriv ?_
  simp only [terminalBoundaryLayerControl_apply, careClosedLoop_def, careGain_def,
    Matrix.add_mul, Matrix.neg_mul, add_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec,
    Matrix.mul_assoc, sub_eq_add_neg]
  abel

/-- **Exponential decay of the initial boundary-layer regulator** when `P_a` is a stabilizing CARE
solution for `(A₀, B₀, R₀, Q₀)`. -/
theorem exists_exp_decay_initialBoundaryLayerState {A₀ Q₀ P_a : Matrix n n ℝ}
    {B₀ : Matrix n m ℝ} {R₀ : Matrix m m ℝ}
    (hPa : IsStabilizingCARE A₀ B₀ R₀ Q₀ P_a) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ (x₀ : n → ℝ) (γ : ℝ), 0 ≤ γ →
      ‖initialBoundaryLayerState A₀ B₀ R₀ P_a x₀ γ‖ ≤ K * Real.exp (-α * γ) * ‖x₀‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hPa.2.exists_exp_decay
  exact ⟨K, α, hK, hα, fun x₀ γ hγ ↦ by
    simpa [initialBoundaryLayerState_def] using
      hdecay γ hγ _ (hasDerivAt_exp_smul_mulVec (careClosedLoop A₀ B₀ R₀ P_a) x₀)⟩

/-- **Exponential decay of the terminal boundary-layer regulator** when `P_b` is an
anti-stabilizing CARE solution for `(A₁, B₁, R₁, Q₁)`. -/
theorem exists_exp_decay_terminalBoundaryLayerState {A₁ Q₁ P_b : Matrix n n ℝ}
    {B₁ : Matrix n m ℝ} {R₁ : Matrix m m ℝ}
    (hPb : IsAntiStabilizingCARE A₁ B₁ R₁ Q₁ P_b) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ (x_T : n → ℝ) (β : ℝ), 0 ≤ β →
      ‖terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T β‖ ≤ K * Real.exp (-α * β) * ‖x_T‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hPb.2.exists_exp_decay
  refine ⟨K, α, hK, hα, fun x_T β hβ ↦ ?_⟩
  have heq : terminalBoundaryLayerState A₁ B₁ R₁ P_b x_T =
      fun s ↦ NormedSpace.exp (s • (-careClosedLoop A₁ B₁ R₁ P_b)) *ᵥ x_T := by
    ext s; simp only [terminalBoundaryLayerState_def, smul_neg, neg_smul]
  rw [heq]
  simpa using hdecay β hβ _ (hasDerivAt_exp_smul_mulVec (-careClosedLoop A₁ B₁ R₁ P_b) x_T)

/-- **Infinite-horizon LQR optimality of the boundary-layer feedback law** `u = -R⁻¹ Bᵀ P x`:
for any stabilizing CARE solution `P` with `R.PosDef`, every admissible trajectory `(x, u)` with
`x 0 = x₀` and `Tendsto x atTop (𝓝 0)` has improper quadratic cost at least `x₀ ⬝ᵥ (P *ᵥ x₀)`,
with equality achieved by `x_a(γ) = initialBoundaryLayerState A B R P x₀ γ` and
`u_a(γ) = initialBoundaryLayerControl B R P x_a γ`. -/
theorem integral_stageCost_ge_of_isStabilizingCARE {A Q P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hP : IsStabilizingCARE A B R Q P) (hR : R.PosDef)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hu_cont : Continuous u)
    (hlim : Tendsto x atTop (𝓝 0)) :
    (∀ T : ℝ, 0 ≤ T →
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) ≤
        ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ∧
    Tendsto (fun T : ℝ ↦ x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T)) atTop
      (𝓝 (x 0 ⬝ᵥ (P *ᵥ x 0))) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · have hint_stage : IntervalIntegrable
        (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact (hx_cont.dotProduct (continuous_const.matrix_mulVec hx_cont)).add
        (hu_cont.dotProduct (continuous_const.matrix_mulVec hu_cont))
    have hint_res : IntervalIntegrable
        (fun t ↦ (u t + careGain B R P *ᵥ x t) ⬝ᵥ
          (R *ᵥ (u t + careGain B R P *ᵥ x t))) volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      have hres_cont : Continuous (fun t ↦ u t + careGain B R P *ᵥ x t) :=
        hu_cont.add (continuous_const.matrix_mulVec hx_cont)
      exact hres_cont.dotProduct (continuous_const.matrix_mulVec hres_cont)
    rw [integral_stageCost_eq_of_isContinuousARE hP.1 hR (fun t _ ↦ hx t) hint_stage hint_res]
    refine le_add_of_nonneg_right ?_
    refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
  · have hquad : Tendsto (fun T : ℝ ↦ x T ⬝ᵥ (P *ᵥ x T)) atTop (𝓝 (0 ⬝ᵥ (P *ᵥ 0))) := by
      have hc : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ (P *ᵥ v)) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      exact hc.continuousAt.tendsto.comp hlim
    simpa [sub_zero] using tendsto_const_nhds.sub hquad

end BoundaryLayerRegulators

/-! ### 3. Uniform Fast-Propagator Exponential Decay and Perturbations -/

section FastPropagatorDecay

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isControllable_one (A : Matrix n n ℝ) : A.IsControllable (1 : Matrix n n ℝ) := by
  rw [isControllable_iff, eq_top_iff]
  intro x _
  exact Submodule.mem_iSup_of_mem 0 ⟨x, by simp⟩

private lemma linfty_opNorm_le_card_mul_of_mulVec_le {A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℝ, ‖A *ᵥ v‖ ≤ C * ‖v‖) :
    ‖A‖ ≤ (Fintype.card n : ℝ) * C := by
  rw [linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖A i j‖₊) ≤
      ((Fintype.card n : ℝ) * C).toNNReal := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j : n, ‖A i j‖
        ≤ ∑ _j : n, C := Finset.sum_le_sum fun j _ ↦ by
          have hej : ‖(Pi.single j (1 : ℝ) : n → ℝ)‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro k; by_cases hk : k = j <;> simp [hk]
          have h1 := h (Pi.single j (1 : ℝ))
          have hcol : (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          have h2 : ‖A i j‖ ≤ ‖A *ᵥ Pi.single j (1 : ℝ)‖ := by
            rw [← hcol]
            exact norm_le_pi_norm (A *ᵥ Pi.single j (1 : ℝ)) i
          exact h2.trans (h1.trans (by nlinarith))
      _ = (Fintype.card n : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (by positivity))

private lemma contDiffOn_infiniteControllabilityGramian_lyap
    {M : ℝ → Matrix n n ℝ} (hM : ContDiffOn ℝ 1 M (Icc (0 : ℝ) 1))
    (hHur : ∀ s ∈ Icc (0 : ℝ) 1, (M s).IsHurwitzStable) :
    ContDiffOn ℝ 1 (fun s ↦ infiniteControllabilityGramian (M s)ᵀ (1 : Matrix n n ℝ))
      (Icc (0 : ℝ) 1) := by
  let L_mat : ℝ → Matrix (n × n) (n × n) ℝ := fun s p q ↦
    (if p.2 = q.2 then M s q.1 p.1 else 0) + (if p.1 = q.1 then M s q.2 p.2 else 0)
  have hL_cd : ContDiffOn ℝ 1 L_mat (Icc 0 1) := by
    rw [contDiffOn_matrix_iff_entries]
    intro p q
    have h1 : ContDiffOn ℝ 1 (fun s ↦ if p.2 = q.2 then M s q.1 p.1 else 0) (Icc 0 1) := by
      by_cases h : p.2 = q.2
      · simp only [h, ↓reduceIte]
        exact contDiffOn_matrix_iff_entries.mp hM q.1 p.1
      · simp only [h, ↓reduceIte]
        exact contDiffOn_const
    have h2 : ContDiffOn ℝ 1 (fun s ↦ if p.1 = q.1 then M s q.2 p.2 else 0) (Icc 0 1) := by
      by_cases h : p.1 = q.1
      · simp only [h, ↓reduceIte]
        exact contDiffOn_matrix_iff_entries.mp hM q.2 p.2
      · simp only [h, ↓reduceIte]
        exact contDiffOn_const
    exact h1.add h2
  have hL_mulVec : ∀ (s : ℝ) (X : Matrix n n ℝ) (i j : n),
      (L_mat s *ᵥ (fun q : n × n ↦ X q.1 q.2)) (i, j) =
        ((M s)ᵀ * X + X * M s) i j := by
    intro s X i j
    simp only [L_mat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
      Matrix.mul_apply, transpose_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_eq_single j (fun j₂ _ hj₂ ↦ by simp [hj₂.symm]) (by simp)]
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.sum_eq_single i (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp)]
      simp [mul_comm]
  have hL_unit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (L_mat s) := by
    intro s hs
    have hinj : Function.Injective (Matrix.mulVecLin (L_mat s)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      let X : Matrix n n ℝ := Matrix.of fun i j ↦ v (i, j)
      have hmat : (M s)ᵀ * X + X * (M s)ᵀᵀ = 0 := by
        rw [transpose_transpose]
        ext i j
        rw [← hL_mulVec s X i j]
        exact congr_fun hv (i, j)
      have hzero := (hHur s hs).transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hmat
      ext ⟨i, j⟩
      exact congr_fun (congr_fun hzero i) j
    have hbij : Function.Bijective (Matrix.mulVecLin (L_mat s)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let g : Matrix (n × n) (n × n) ℝ :=
      Matrix.of fun p q ↦ (LinearEquiv.ofBijective _ hbij).symm (Pi.single q 1) p
    have hmul : L_mat s * g = 1 := by
      ext p q
      have hcol : L_mat s *ᵥ (fun r ↦ g r q) = Pi.single q 1 := by
        change Matrix.mulVecLin (L_mat s)
          ((LinearEquiv.ofBijective _ hbij).symm (Pi.single q 1)) = Pi.single q 1
        exact (LinearEquiv.ofBijective _ hbij).apply_symm_apply (Pi.single q 1)
      have hp := congr_fun hcol p
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, g, Matrix.of_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hp
    have hdet : (L_mat s).det * g.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      ⟨⟨(L_mat s).det, g.det, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
  have hprod_cd : ∀ {s : Finset (n × n)} {g : n × n → ℝ → ℝ},
      (∀ k ∈ s, ContDiffOn ℝ 1 (g k) (Icc 0 1)) →
      ContDiffOn ℝ 1 (fun t ↦ ∏ k ∈ s, g k t) (Icc 0 1) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [contDiffOn_const]
    | @insert a s ha ih =>
      have heq : (fun t ↦ ∏ k ∈ insert a s, g k t) = fun t ↦ g a t * ∏ k ∈ s, g k t := by
        funext t; exact Finset.prod_insert ha
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).mul
        (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
  have hdet_cd : ∀ {A : ℝ → Matrix (n × n) (n × n) ℝ},
      ContDiffOn ℝ 1 A (Icc 0 1) → ContDiffOn ℝ 1 (fun s ↦ (A s).det) (Icc 0 1) := by
    intro A hA
    have heq : (fun s ↦ (A s).det) =
        fun s ↦ ∑ σ : Equiv.Perm (n × n), Equiv.Perm.sign σ • ∏ k : n × n, A s (σ k) k := by
      funext s; exact Matrix.det_apply (A s)
    rw [heq]
    refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.const_smul _ (hprod_cd fun k _ ↦ ?_)
    exact contDiffOn_matrix_iff_entries.mp hA (σ k) k
  have hinv_cd : ContDiffOn ℝ 1 (fun s ↦ (L_mat s)⁻¹) (Icc 0 1) := by
    have hdet_inv : ContDiffOn ℝ 1 (fun s ↦ ((L_mat s).det)⁻¹) (Icc 0 1) :=
      (hdet_cd hL_cd).inv fun s hs ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hL_unit s hs)).ne_zero
    have hadj_cd : ContDiffOn ℝ 1 (fun s ↦ (L_mat s).adjugate) (Icc 0 1) := by
      rw [contDiffOn_matrix_iff_entries]
      intro a b
      have heq : (fun s ↦ (L_mat s).adjugate a b) =
          fun s ↦ ((L_mat s).updateRow b (Pi.single a 1)).det := by
        funext s; exact Matrix.adjugate_apply (L_mat s) a b
      rw [heq]
      refine hdet_cd ?_
      rw [contDiffOn_matrix_iff_entries]
      intro r c
      by_cases hrb : r = b
      · subst hrb
        have hconst : (fun s ↦ (L_mat s).updateRow r (Pi.single a (1 : ℝ)) r c) =
            fun _ : ℝ ↦ (Pi.single a (1 : ℝ) : n × n → ℝ) c := by
          funext s; simp [Matrix.updateRow_self]
        rw [hconst]
        exact contDiffOn_const
      · have hne : ∀ s : ℝ, (L_mat s).updateRow b (Pi.single a 1) r c = L_mat s r c := fun s ↦ by
          simp [Matrix.updateRow_ne hrb]
        simp_rw [hne]
        exact contDiffOn_matrix_iff_entries.mp hL_cd r c
    have hinv_eq : (fun s ↦ (L_mat s)⁻¹) = fun s ↦ ((L_mat s).det)⁻¹ • (L_mat s).adjugate := by
      funext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hinv_eq]
    exact hdet_inv.smul hadj_cd
  let rhs : n × n → ℝ := fun q ↦ (-1 : Matrix n n ℝ) q.1 q.2
  have hS_eq : EqOn
      (fun s ↦ Matrix.of fun i j ↦ ((L_mat s)⁻¹ *ᵥ rhs) (i, j))
      (fun s ↦ infiniteControllabilityGramian (M s)ᵀ (1 : Matrix n n ℝ)) (Icc 0 1) := by
    intro s hs
    let S_s := infiniteControllabilityGramian (M s)ᵀ (1 : Matrix n n ℝ)
    have hlyap : L_mat s *ᵥ (fun q : n × n ↦ S_s q.1 q.2) = rhs := by
      have h := (hHur s hs).transpose.mul_infiniteControllabilityGramian_add_mul_transpose
        (1 : Matrix n n ℝ)
      have h' : (M s)ᵀ * S_s + S_s * M s = -1 := by
        simpa only [S_s, transpose_transpose, transpose_one, Matrix.mul_one] using h
      ext ⟨i, j⟩
      rw [hL_mulVec s S_s i j, h']
    have hmul := congrArg ((L_mat s)⁻¹ *ᵥ ·) hlyap
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hL_unit s hs)),
      Matrix.one_mulVec] at hmul
    ext i j
    exact (congr_fun hmul (i, j)).symm
  refine ContDiffOn.congr ?_ hS_eq.symm
  rw [contDiffOn_matrix_iff_entries]
  intro i j
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun q _ ↦
    (contDiffOn_matrix_iff_entries.mp hinv_cd (i, j) q).mul contDiffOn_const

private lemma monotoneOn_of_hasDerivWithinAt_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (derivWithin f (Icc a b) s) (Icc a b) s)
    (hnonpos : ∀ s ∈ Ioo a b, derivWithin f (Icc a b) s ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun s hs ↦ (hf s hs).neg.continuousWithinAt)
    (fun s hs ↦ ((hf s (interior_subset hs)).neg.mono interior_subset).differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd_at : HasDerivAt (fun t ↦ -f t) (-derivWithin f (Icc a b) s) s :=
        ((hf s (Ioo_subset_Icc_self hs)).neg.mono Ioo_subset_Icc_self).hasDerivAt
          (isOpen_Ioo.mem_nhds hs)
      rw [show deriv (-f) s = deriv (fun t ↦ -f t) s from rfl, hd_at.deriv]
      linarith [hnonpos s hs])
  exact fun s hs t ht hst ↦ neg_le_neg_iff.mp (hmono hs ht hst)

omit [DecidableEq n] in
private lemma hasDerivWithinAt_quadForm_curve {M S S' : ℝ → Matrix n n ℝ}
    {w : ℝ → n → ℝ} {t : ℝ} (hSsymm : (S t).IsSymm)
    (hw : HasDerivWithinAt w (M t *ᵥ w t) (Icc 0 1) t)
    (hS : HasDerivWithinAt S (S' t) (Icc 0 1) t) :
    HasDerivWithinAt (fun s ↦ w s ⬝ᵥ (S s *ᵥ w s))
      (2 * ((M t *ᵥ w t) ⬝ᵥ (S t *ᵥ w t)) + w t ⬝ᵥ (S' t *ᵥ w t)) (Icc 0 1) t := by
  have hSw : HasDerivWithinAt (fun s ↦ S s *ᵥ w s) (S' t *ᵥ w t + S t *ᵥ (M t *ᵥ w t))
      (Icc 0 1) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    let rowCLM (j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hsum : HasDerivWithinAt (fun s ↦ ∑ j : n, S s i j * w s j)
        (∑ j : n, (S' t i j * w t j + S t i j * (M t *ᵥ w t) j)) (Icc 0 1) t :=
      HasDerivWithinAt.fun_sum fun j _ ↦
        ((rowCLM j).hasFDerivAt.comp_hasDerivWithinAt t hS).mul (hasDerivWithinAt_pi.mp hw j)
    simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum
  have hdot : HasDerivWithinAt (fun s ↦ w s ⬝ᵥ (S s *ᵥ w s))
      ((M t *ᵥ w t) ⬝ᵥ (S t *ᵥ w t) + w t ⬝ᵥ (S' t *ᵥ w t + S t *ᵥ (M t *ᵥ w t)))
      (Icc 0 1) t := by
    simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum fun i _ ↦
        (hasDerivWithinAt_pi.mp hw i).mul (hasDerivWithinAt_pi.mp hSw i)
  refine hdot.congr_deriv ?_
  have hsymm : w t ⬝ᵥ (S t *ᵥ (M t *ᵥ w t)) = (M t *ᵥ w t) ⬝ᵥ (S t *ᵥ w t) := by
    rw [dotProduct_mulVec, ← hSsymm.eq, vecMul_transpose, dotProduct_comm, hSsymm.eq]
  rw [dotProduct_add, hsymm]
  ring

/-- **Uniform fast-propagator exponential decay**: if `M : ℝ → Matrix n n ℝ` is `C¹` and
pointwise Hurwitz stable on `[0, 1]`, there exist `ε₀ > 0`, `K ≥ 1`, and `α > 0` such that for
all `ε ∈ (0, ε₀]` and all `0 ≤ σ ≤ τ ≤ 1`, the fast propagator
`Φ_ε(τ, σ) = linearPropagator (fun s ↦ ε⁻¹ • extendIcc 0 1 zero_le_one M s) τ σ` satisfies
`‖Φ_ε(τ, σ)‖ ≤ K * Real.exp (-α * (τ - σ) / ε)`. -/
theorem exists_fastPropagator_exp_decay {M : ℝ → Matrix n n ℝ}
    (hM_diff : ContDiffOn ℝ 1 M (Icc (0 : ℝ) 1))
    (hM_hur : ∀ s ∈ Icc (0 : ℝ) 1, (M s).IsHurwitzStable) :
    ∃ ε₀ K α : ℝ, 0 < ε₀ ∧ 1 ≤ K ∧ 0 < α ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → τ ≤ 1 →
        ‖TauCeti.linearPropagator (fun s ↦ ε⁻¹ • TauCeti.extendIcc 0 1 zero_le_one M s) τ σ‖ ≤
          K * Real.exp (-α * (τ - σ) / ε) := by
  by_cases hn : Nonempty n
  swap
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, fun ε _ σ τ _ _ _ ↦ ?_⟩
    have hzero : TauCeti.linearPropagator
        (fun s ↦ ε⁻¹ • TauCeti.extendIcc 0 1 zero_le_one M s) τ σ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  let : Nonempty n := hn
  have hcard_pos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  let S : ℝ → Matrix n n ℝ := fun s ↦ infiniteControllabilityGramian (M s)ᵀ (1 : Matrix n n ℝ)
  have hS_cont : ContDiffOn ℝ 1 S (Icc 0 1) :=
    contDiffOn_infiniteControllabilityGramian_lyap hM_diff hM_hur
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hS_diff, hS'_cont⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hS_cont
  let S' : ℝ → Matrix n n ℝ := derivWithin S (Icc 0 1)
  obtain ⟨Cd0, hCd0⟩ := isCompact_Icc.exists_bound_of_continuousOn hS'_cont
  let Cd : ℝ := max Cd0 0
  have hCd_nn : 0 ≤ Cd := le_max_right Cd0 0
  have hS'_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖S' s‖ ≤ Cd :=
    fun s hs ↦ (hCd0 s hs).trans (le_max_left Cd0 0)
  let S_sub : Icc (0 : ℝ) 1 → Matrix n n ℝ := fun x ↦ S x.1
  have hS_sub_cont : Continuous S_sub :=
    continuousOn_iff_continuous_domRestrict.mp hS_cont.continuousOn
  have hS_sub_pd : ∀ x : Icc (0 : ℝ) 1, (S_sub x).PosDef := fun x ↦
    (hM_hur x.1 x.2).transpose.posDef_infiniteControllabilityGramian (isControllable_one _)
  obtain ⟨a, b, ha, hb, hquad⟩ :=
    TauCeti.exists_uniform_quadratic_bounds S_sub hS_sub_cont hS_sub_pd
  have hquad_vec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : n → ℝ,
      a * ‖u‖ ^ 2 ≤ u ⬝ᵥ (S s *ᵥ u) ∧ u ⬝ᵥ (S s *ᵥ u) ≤ b * (Fintype.card n : ℝ) * ‖u‖ ^ 2 := by
    intro s hs u
    let ξ : EuclideanSpace ℝ n := WithLp.toLp 2 u
    have hq := hquad ⟨s, hs⟩ ξ
    have hq_eq : (S_sub ⟨s, hs⟩).toQuadraticForm' ξ = u ⬝ᵥ (S s *ᵥ u) := by
      simp [S_sub, Matrix.toQuadraticForm'_apply, ξ]
    have hnorm_lo : ‖u‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖u i‖₊)
      have hpi : ‖u‖ = ‖u i‖ := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi, coe_nnNorm]
      rw [hpi]
      refine (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq' ?_
      simp [ξ, Real.norm_eq_abs, sq_abs]
    have hnorm_hi : ‖ξ‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : n, ‖ξ i‖ ^ 2
          ≤ ∑ _i : n, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
        _ = (Fintype.card n : ℝ) * ‖u‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hq_eq] at hq
    exact ⟨(mul_le_mul_of_nonneg_left hnorm_lo ha.le).trans hq.1, hq.2.trans (by nlinarith)⟩
  let M_ext : ℝ → Matrix n n ℝ := TauCeti.extendIcc 0 1 zero_le_one M
  have hM_ext_cont : Continuous M_ext :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_diff.continuousOn
  let ε₀ : ℝ := 1 / (2 * ((Fintype.card n : ℝ) * Cd + 1))
  have hε₀ : 0 < ε₀ := by positivity
  let rate : ℝ := 1 / (4 * (Fintype.card n : ℝ) * b)
  have hrate : 0 < rate := by positivity
  let K_raw : ℝ := (Fintype.card n : ℝ) * Real.sqrt (b * (Fintype.card n : ℝ) / a)
  let K : ℝ := max K_raw 1
  refine ⟨ε₀, K, rate, hε₀, le_max_right K_raw 1, hrate, fun ε hε σ τ hσ0 hστ hτ1 ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let gen : ℝ → Matrix n n ℝ := fun s ↦ ε⁻¹ • M_ext s
  have hgen_cont : Continuous gen := hM_ext_cont.const_smul ε⁻¹
  have hvec_bound : ∀ v : n → ℝ,
      ‖TauCeti.linearPropagator gen τ σ *ᵥ v‖ ≤
        Real.sqrt (b * (Fintype.card n : ℝ) / a) * Real.exp (-rate * (τ - σ) / ε) * ‖v‖ := by
    intro v
    let w : ℝ → n → ℝ := fun s ↦ TauCeti.linearPropagator gen s σ *ᵥ v
    have hw_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt w ((ε⁻¹ • M s) *ᵥ w s) (Icc 0 1) s := by
      intro s hs
      let evalCLM : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A ↦ A *ᵥ v
            map_add' := fun A B ↦ Matrix.add_mulVec A B v
            map_smul' := fun r A ↦ Matrix.smul_mulVec r A v }
      have hprop := TauCeti.hasDerivAt_linearPropagator_left hgen_cont s σ
      have heval := (evalCLM.hasFDerivAt.comp_hasDerivAt s hprop).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      refine heval.congr_deriv ?_
      change (ε⁻¹ • M_ext s * TauCeti.linearPropagator (fun s ↦ ε⁻¹ • M_ext s) s σ) *ᵥ v =
        (ε⁻¹ • M s) *ᵥ (TauCeti.linearPropagator (fun s ↦ ε⁻¹ • M_ext s) s σ *ᵥ v)
      dsimp only [M_ext]
      rw [TauCeti.extendIcc_of_mem zero_le_one M hs, Matrix.mulVec_mulVec]
    let V : ℝ → ℝ := fun s ↦ w s ⬝ᵥ (S s *ᵥ w s)
    have hV_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt V
          (-(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s)) (Icc 0 1) s := by
      intro s hs
      have hd := hasDerivWithinAt_quadForm_curve (M := fun r ↦ ε⁻¹ • M r)
        (isSymm_infiniteControllabilityGramian (M s)ᵀ 1)
        (hw_deriv s hs) (hS_diff s hs).hasDerivWithinAt
      refine hd.congr_deriv ?_
      have hlyap : (M s)ᵀ * S s + S s * M s = -1 := by
        have h := (hM_hur s hs).transpose.mul_infiniteControllabilityGramian_add_mul_transpose
          (1 : Matrix n n ℝ)
        simpa [S, transpose_transpose, Matrix.mul_one] using h
      have hsymm_term :
          2 * (((ε⁻¹ • M s) *ᵥ w s) ⬝ᵥ (S s *ᵥ w s)) =
            ε⁻¹ * (w s ⬝ᵥ (((M s)ᵀ * S s + S s * M s) *ᵥ w s)) := by
        have hdot_symm : ∀ (A : Matrix n n ℝ) (u v : n → ℝ), (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
          intro A u v
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, transpose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have h1 : ((ε⁻¹ • M s) *ᵥ w s) ⬝ᵥ (S s *ᵥ w s) =
            ε⁻¹ * (w s ⬝ᵥ (((M s)ᵀ * S s) *ᵥ w s)) := by
          calc ((ε⁻¹ • M s) *ᵥ w s) ⬝ᵥ (S s *ᵥ w s)
              = ε⁻¹ * ((M s *ᵥ w s) ⬝ᵥ (S s *ᵥ w s)) := by
                rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
            _ = ε⁻¹ * (w s ⬝ᵥ ((M s)ᵀ *ᵥ (S s *ᵥ w s))) := by
                rw [hdot_symm]
            _ = ε⁻¹ * (w s ⬝ᵥ (((M s)ᵀ * S s) *ᵥ w s)) := by
                rw [Matrix.mulVec_mulVec]
        have h2 : w s ⬝ᵥ ((S s * M s) *ᵥ w s) = w s ⬝ᵥ (((M s)ᵀ * S s) *ᵥ w s) := by
          have hSsymm : (S s)ᵀ = S s := (isSymm_infiniteControllabilityGramian (M s)ᵀ 1).eq
          calc w s ⬝ᵥ ((S s * M s) *ᵥ w s)
              = w s ⬝ᵥ (S s *ᵥ (M s *ᵥ w s)) := by rw [← Matrix.mulVec_mulVec]
            _ = (S s *ᵥ (M s *ᵥ w s)) ⬝ᵥ w s := dotProduct_comm _ _
            _ = (M s *ᵥ w s) ⬝ᵥ ((S s)ᵀ *ᵥ w s) := hdot_symm _ _ _
            _ = (M s *ᵥ w s) ⬝ᵥ (S s *ᵥ w s) := by rw [hSsymm]
            _ = w s ⬝ᵥ ((M s)ᵀ *ᵥ (S s *ᵥ w s)) := hdot_symm _ _ _
            _ = w s ⬝ᵥ (((M s)ᵀ * S s) *ᵥ w s) := by rw [Matrix.mulVec_mulVec]
        rw [h1, Matrix.add_mulVec, dotProduct_add, h2]
        ring
      change 2 * (((ε⁻¹ • M s) *ᵥ w s) ⬝ᵥ (S s *ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s) =
        -(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s)
      rw [hsymm_term, hlyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, mul_neg]
    have hV_ineq : ∀ s ∈ Icc (0 : ℝ) 1,
        -(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s) ≤ -(2 * rate) / ε * V s := by
      intro s hs
      have hdot_nn : ‖w s‖ ^ 2 ≤ w s ⬝ᵥ w s := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : n ↦ ‖w s i‖₊)
        have hpi : ‖w s‖ = ‖w s i‖ := by
          rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi, coe_nnNorm]
        rw [hpi, dotProduct]
        refine (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w s j))
          (Finset.mem_univ i)).trans_eq' ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hS'_quad : w s ⬝ᵥ (S' s *ᵥ w s) ≤ (Fintype.card n : ℝ) * Cd * ‖w s‖ ^ 2 := by
        calc w s ⬝ᵥ (S' s *ᵥ w s)
            = ∑ i : n, w s i * (S' s *ᵥ w s) i := rfl
          _ ≤ ∑ _i : n, ‖w s‖ * (Cd * ‖w s‖) := Finset.sum_le_sum fun i _ ↦ by
              have hwi : |w s i| ≤ ‖w s‖ := norm_le_pi_norm (w s) i
              have hSwi : |(S' s *ᵥ w s) i| ≤ Cd * ‖w s‖ :=
                (norm_le_pi_norm (S' s *ᵥ w s) i).trans
                  ((Matrix.linfty_opNorm_mulVec (S' s) (w s)).trans
                    (mul_le_mul_of_nonneg_right (hS'_bound s hs) (norm_nonneg _)))
              calc w s i * (S' s *ᵥ w s) i
                  ≤ |w s i| * |(S' s *ᵥ w s) i| := by
                    rw [← abs_mul]; exact le_abs_self _
                _ ≤ ‖w s‖ * (Cd * ‖w s‖) :=
                    mul_le_mul hwi hSwi (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card n : ℝ) * Cd * ‖w s‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hε_bound : (Fintype.card n : ℝ) * Cd ≤ (2 * ε)⁻¹ := by
        have hpos_denom : 0 < 2 * ((Fintype.card n : ℝ) * Cd + 1) := by positivity
        have hε_le : ε ≤ (2 * ((Fintype.card n : ℝ) * Cd + 1))⁻¹ := by
          simpa [ε₀, one_div] using hε.2
        have hinv : 2 * ((Fintype.card n : ℝ) * Cd + 1) ≤ ε⁻¹ :=
          (le_inv_comm₀ hε_pos hpos_denom).mp hε_le
        have hinv2 : (Fintype.card n : ℝ) * Cd + 1 ≤ (2 * ε)⁻¹ := by
          rw [mul_inv]; linarith
        linarith
      have hstep1 : -(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s) ≤
          -(2 * ε)⁻¹ * (w s ⬝ᵥ w s) := by
        have h1 : w s ⬝ᵥ (S' s *ᵥ w s) ≤ (2 * ε)⁻¹ * (w s ⬝ᵥ w s) :=
          hS'_quad.trans ((mul_le_mul_of_nonneg_right hε_bound (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hdot_nn (by positivity)))
        have h2 : ε⁻¹ = (2 * ε)⁻¹ + (2 * ε)⁻¹ := by field_simp; ring
        calc -(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s)
            ≤ -(ε⁻¹ * (w s ⬝ᵥ w s)) + (2 * ε)⁻¹ * (w s ⬝ᵥ w s) :=
              add_le_add_right h1 (-(ε⁻¹ * (w s ⬝ᵥ w s)))
          _ = -(2 * ε)⁻¹ * (w s ⬝ᵥ w s) := by
              rw [h2]; ring
      have hV_hi : V s ≤ b * (Fintype.card n : ℝ) * ‖w s‖ ^ 2 := (hquad_vec s hs (w s)).2
      have hV_le_dot : V s ≤ b * (Fintype.card n : ℝ) * (w s ⬝ᵥ w s) :=
        hV_hi.trans (mul_le_mul_of_nonneg_left hdot_nn (by positivity))
      have hrate_eq : -(2 * rate) / ε = -((2 * ε)⁻¹ * (b * (Fintype.card n : ℝ))⁻¹) := by
        simp only [rate]; field_simp; ring
      rw [hrate_eq]
      have hdiv : (b * (Fintype.card n : ℝ))⁻¹ * V s ≤ w s ⬝ᵥ w s := by
        rw [inv_mul_le_iff₀ (by positivity)]
        exact hV_le_dot
      nlinarith [show 0 ≤ (2 * ε)⁻¹ by positivity]
    let μ : ℝ := (2 * rate) / ε
    have hμ : 0 < μ := by positivity
    have hVτ_le : V τ ≤ V σ * Real.exp (-μ * (τ - σ)) := by
      by_cases hlt : σ < τ
      · let φ : ℝ → ℝ := fun s ↦ Real.exp (μ * (s - σ)) * V s
        have hφ_deriv : ∀ s ∈ Icc σ τ,
            HasDerivWithinAt φ
              (Real.exp (μ * (s - σ)) *
                (μ * V s + (-(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s))))
              (Icc σ τ) s := by
          intro s hs
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hσ0.trans hs.1, hs.2.trans hτ1⟩
          have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (μ * (r - σ)))
              (Real.exp (μ * (s - σ)) * μ) (Icc σ τ) s := by
            have hlin : HasDerivWithinAt (fun r : ℝ ↦ μ * (r - σ)) μ (Icc σ τ) s := by
              simpa using (((hasDerivAt_id s).sub_const σ).const_mul μ).hasDerivWithinAt
            exact hlin.exp
          exact (hexp.mul ((hV_deriv s hs01).mono (Icc_subset_Icc hσ0 hτ1))).congr_deriv
            (by ring)
        have hφ_anti : AntitoneOn φ (Icc σ τ) := by
          refine monotoneOn_of_hasDerivWithinAt_nonpos
            (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · have hd := hφ_deriv s hs
            rwa [hd.derivWithin (uniqueDiffOn_Icc hlt s hs)]
          · have hs_cc : s ∈ Icc σ τ := Ioo_subset_Icc_self hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hσ0.trans hs_cc.1, hs_cc.2.trans hτ1⟩
            have hd := hφ_deriv s hs_cc
            rw [hd.derivWithin (uniqueDiffOn_Icc (hs.1.trans hs.2) s hs_cc)]
            have hnonpos : μ * V s + (-(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s)) ≤ 0 := by
              calc μ * V s + (-(ε⁻¹ * (w s ⬝ᵥ w s)) + w s ⬝ᵥ (S' s *ᵥ w s))
                  ≤ μ * V s + -(2 * rate) / ε * V s :=
                    add_le_add_right (hV_ineq s hs01) (μ * V s)
                _ = 0 := by dsimp only [μ]; ring
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hnonpos
        have hφ_le : φ τ ≤ φ σ := hφ_anti ⟨le_rfl, hστ⟩ ⟨hστ, le_rfl⟩ hστ
        have h1 : Real.exp (μ * (τ - σ)) * V τ ≤ V σ := by simpa [φ] using hφ_le
        calc V τ = Real.exp (-μ * (τ - σ)) * (Real.exp (μ * (τ - σ)) * V τ) := by
              rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
          _ ≤ Real.exp (-μ * (τ - σ)) * V σ :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
          _ = V σ * Real.exp (-μ * (τ - σ)) := mul_comm _ _
      · have heq : σ = τ := le_antisymm hστ (not_lt.mp hlt)
        subst heq
        simp
    have hVσ_le : V σ ≤ b * (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by
      have hwσ : w σ = v := by simp [w, TauCeti.linearPropagator_self hgen_cont σ]
      simpa only [V, hwσ] using (hquad_vec σ ⟨hσ0, hστ.trans hτ1⟩ v).2
    have hVτ_ge : a * ‖w τ‖ ^ 2 ≤ V τ := (hquad_vec τ ⟨hσ0.trans hστ, hτ1⟩ (w τ)).1
    have hsq_le : ‖w τ‖ ^ 2 ≤
        (b * (Fintype.card n : ℝ) / a) * Real.exp (-μ * (τ - σ)) * ‖v‖ ^ 2 := by
      have hnum : a * ‖w τ‖ ^ 2 ≤
          b * (Fintype.card n : ℝ) * Real.exp (-μ * (τ - σ)) * ‖v‖ ^ 2 := by
        calc a * ‖w τ‖ ^ 2 ≤ V τ := hVτ_ge
          _ ≤ V σ * Real.exp (-μ * (τ - σ)) := hVτ_le
          _ ≤ (b * (Fintype.card n : ℝ) * ‖v‖ ^ 2) * Real.exp (-μ * (τ - σ)) :=
              mul_le_mul_of_nonneg_right hVσ_le (Real.exp_nonneg _)
          _ = b * (Fintype.card n : ℝ) * Real.exp (-μ * (τ - σ)) * ‖v‖ ^ 2 := by ring
      have hrhs : (b * (Fintype.card n : ℝ) / a) * Real.exp (-μ * (τ - σ)) * ‖v‖ ^ 2 =
          (b * (Fintype.card n : ℝ) * Real.exp (-μ * (τ - σ)) * ‖v‖ ^ 2) / a := by ring
      rw [hrhs, le_div_iff₀' ha]
      exact hnum
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
      ← Real.exp_half] at hsqrt
    have hexp_eq : (-μ * (τ - σ)) / 2 = -rate * (τ - σ) / ε := by simp only [μ]; ring
    rwa [hexp_eq] at hsqrt
  calc ‖TauCeti.linearPropagator gen τ σ‖
      ≤ (Fintype.card n : ℝ) *
          (Real.sqrt (b * (Fintype.card n : ℝ) / a) * Real.exp (-rate * (τ - σ) / ε)) :=
        linfty_opNorm_le_card_mul_of_mulVec_le (by positivity) hvec_bound
    _ = K_raw * Real.exp (-rate * (τ - σ) / ε) := by simp only [K_raw]; ring
    _ ≤ K * Real.exp (-rate * (τ - σ) / ε) :=
        mul_le_mul_of_nonneg_right (le_max_left K_raw 1) (Real.exp_nonneg _)

/-- **Duhamel–Grönwall perturbation stability for fast propagators**: if the unperturbed fast
propagator of `ε⁻¹ • M_ext` decays as `K * exp (-α * (τ - σ) / ε)` and `‖E s‖ ≤ η` on `[0, 1]`
with `K * η ≤ α / 2`, then the perturbed fast propagator of `ε⁻¹ • (M_ext + E)` decays as
`K * exp (-(α / 2) * (τ - σ) / ε)`. -/
theorem fastPropagator_perturbed_exp_decay {M E : ℝ → Matrix n n ℝ}
    (hM_cont : ContinuousOn M (Icc (0 : ℝ) 1)) (hE_cont : Continuous E)
    {ε K α η : ℝ} (hε : 0 < ε) (hK : 0 < K) (hη : 0 ≤ η)
    (hdecay : ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → τ ≤ 1 →
      ‖TauCeti.linearPropagator (fun s ↦ ε⁻¹ • TauCeti.extendIcc 0 1 zero_le_one M s) τ σ‖ ≤
        K * Real.exp (-α * (τ - σ) / ε))
    (hE_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖E s‖ ≤ η) (hsmall : K * η ≤ α / 2) :
    ∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → τ ≤ 1 →
      ‖TauCeti.linearPropagator
          (fun s ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M s + E s)) τ σ‖ ≤
        K * Real.exp (-(α / 2) * (τ - σ) / ε) := by
  intro σ τ hσ0 hστ hτ1
  let M_ext := TauCeti.extendIcc 0 1 zero_le_one M
  have hM_ext : Continuous M_ext := TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_cont
  let p : ℝ → Matrix n n ℝ := fun s ↦ ε⁻¹ • M_ext s
  let q : ℝ → Matrix n n ℝ := fun s ↦ ε⁻¹ • (M_ext s + E s)
  have hp : Continuous p := hM_ext.const_smul ε⁻¹
  have hq : Continuous q := (hM_ext.add hE_cont).const_smul ε⁻¹
  have hq_cont : Continuous (fun s ↦ TauCeti.linearPropagator q s σ) :=
    (TauCeti.continuous_linearPropagator hq).comp (continuous_id.prodMk continuous_const)
  let φ : ℝ → ℝ := fun r ↦ Real.exp (α * (r - σ) / ε) * ‖TauCeti.linearPropagator q r σ‖
  have hφ_cont : ContinuousOn φ (Icc σ 1) := by
    refine Continuous.continuousOn ?_
    refine (Real.continuous_exp.comp ?_).mul (continuous_norm.comp hq_cont)
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div_const ε
  have hφ_ineq : ∀ r ∈ Icc σ 1, φ r ≤ K + (K * η / ε) * ∫ s in σ..r, φ s := by
    intro r hr
    have hduh := TauCeti.linearPropagator_sub_linearPropagator hp hq r σ
    have hpr_cont : Continuous (fun s ↦ TauCeti.linearPropagator p r s) :=
      (TauCeti.continuous_linearPropagator hp).comp (continuous_const.prodMk continuous_id)
    have hint_norm : IntervalIntegrable
        (fun s ↦ ‖TauCeti.linearPropagator p r s * (q s - p s) * TauCeti.linearPropagator q s σ‖)
        volume σ r :=
      (continuous_norm.comp ((hpr_cont.mul (hq.sub hp)).mul hq_cont)).intervalIntegrable σ r
    have hnorm_duh : ‖TauCeti.linearPropagator q r σ‖ ≤
        ‖TauCeti.linearPropagator p r σ‖ +
          ∫ s in σ..r, ‖TauCeti.linearPropagator p r s * (q s - p s) *
            TauCeti.linearPropagator q s σ‖ := by
      have h1 : ‖TauCeti.linearPropagator q r σ‖ ≤
          ‖TauCeti.linearPropagator p r σ‖ +
            ‖TauCeti.linearPropagator q r σ - TauCeti.linearPropagator p r σ‖ :=
        norm_le_insert' _ _
      rw [hduh] at h1
      exact h1.trans (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hr.1) _)
    have hint_φ : IntervalIntegrable φ volume σ r :=
      (uIcc_of_le hr.1 ▸ hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable
    have hint_le :
        Real.exp (α * (r - σ) / ε) *
          (∫ s in σ..r, ‖TauCeti.linearPropagator p r s * (q s - p s) *
            TauCeti.linearPropagator q s σ‖) ≤
          (K * η / ε) * ∫ s in σ..r, φ s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr.1 (hint_norm.const_mul _)
        (hint_φ.const_mul _) fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hσ0.trans hs.1, hs.2.trans hr.2⟩
      have hqp : q s - p s = ε⁻¹ • E s := by simp [p, q, smul_add]
      have hqp_norm : ‖q s - p s‖ ≤ ε⁻¹ * η := by
        rw [hqp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        exact mul_le_mul_of_nonneg_left (hE_bound s hs01) (inv_nonneg.mpr hε.le)
      have hprs : ‖TauCeti.linearPropagator p r s‖ ≤ K * Real.exp (-α * (r - s) / ε) :=
        hdecay s r (hσ0.trans hs.1) hs.2 hr.2
      have hmul : ‖TauCeti.linearPropagator p r s * (q s - p s) * TauCeti.linearPropagator q s σ‖ ≤
          (K * Real.exp (-α * (r - s) / ε)) * (ε⁻¹ * η) * ‖TauCeti.linearPropagator q s σ‖ := by
        calc ‖TauCeti.linearPropagator p r s * (q s - p s) * TauCeti.linearPropagator q s σ‖
            ≤ ‖TauCeti.linearPropagator p r s * (q s - p s)‖ *
                ‖TauCeti.linearPropagator q s σ‖ := linfty_opNorm_mul _ _
          _ ≤ (‖TauCeti.linearPropagator p r s‖ * ‖q s - p s‖) *
                ‖TauCeti.linearPropagator q s σ‖ :=
              mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (K * Real.exp (-α * (r - s) / ε)) * (ε⁻¹ * η) *
                ‖TauCeti.linearPropagator q s σ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hprs hqp_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
      calc Real.exp (α * (r - σ) / ε) *
            ‖TauCeti.linearPropagator p r s * (q s - p s) * TauCeti.linearPropagator q s σ‖
          ≤ Real.exp (α * (r - σ) / ε) *
              ((K * Real.exp (-α * (r - s) / ε)) * (ε⁻¹ * η) * ‖TauCeti.linearPropagator q s σ‖) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
        _ = (K * η / ε) *
              ((Real.exp (α * (r - σ) / ε) * Real.exp (-α * (r - s) / ε)) *
                ‖TauCeti.linearPropagator q s σ‖) := by ring
        _ = (K * η / ε) * φ s := by
            rw [← Real.exp_add]
            have hexp : α * (r - σ) / ε + -α * (r - s) / ε = α * (s - σ) / ε := by ring
            rw [hexp]
    have hlead : Real.exp (α * (r - σ) / ε) * ‖TauCeti.linearPropagator p r σ‖ ≤ K := by
      calc Real.exp (α * (r - σ) / ε) * ‖TauCeti.linearPropagator p r σ‖
          ≤ Real.exp (α * (r - σ) / ε) * (K * Real.exp (-α * (r - σ) / ε)) :=
            mul_le_mul_of_nonneg_left (hdecay σ r hσ0 hr.1 hr.2) (Real.exp_nonneg _)
        _ = K * (Real.exp (α * (r - σ) / ε) * Real.exp (-α * (r - σ) / ε)) := by ring
        _ = K := by
            rw [← Real.exp_add]
            have : α * (r - σ) / ε + -α * (r - σ) / ε = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
    calc φ r ≤ Real.exp (α * (r - σ) / ε) *
          (‖TauCeti.linearPropagator p r σ‖ +
            ∫ s in σ..r, ‖TauCeti.linearPropagator p r s * (q s - p s) *
              TauCeti.linearPropagator q s σ‖) :=
          mul_le_mul_of_nonneg_left hnorm_duh (Real.exp_nonneg _)
      _ = Real.exp (α * (r - σ) / ε) * ‖TauCeti.linearPropagator p r σ‖ +
            Real.exp (α * (r - σ) / ε) *
              (∫ s in σ..r, ‖TauCeti.linearPropagator p r s * (q s - p s) *
                TauCeti.linearPropagator q s σ‖) := by ring
      _ ≤ K + (K * η / ε) * ∫ s in σ..r, φ s := add_le_add hlead hint_le
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hφ_ineq
    τ ⟨hστ, hτ1⟩
  have hτ_diff : 0 ≤ τ - σ := sub_nonneg.mpr hστ
  calc ‖TauCeti.linearPropagator q τ σ‖
      = Real.exp (-α * (τ - σ) / ε) * φ τ := by
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add]
        have hexp : -α * (τ - σ) / ε + α * (τ - σ) / ε = 0 := by ring
        rw [hexp, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-α * (τ - σ) / ε) * (K * Real.exp ((K * η / ε) * (τ - σ))) :=
        mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg _)
    _ = K * Real.exp ((K * η - α) * (τ - σ) / ε) := by
        rw [mul_left_comm, ← Real.exp_add]
        have hexp : -α * (τ - σ) / ε + (K * η / ε) * (τ - σ) =
            (K * η - α) * (τ - σ) / ε := by ring
        rw [hexp]
    _ ≤ K * Real.exp (-(α / 2) * (τ - σ) / ε) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hτ_diff) hε.le

private lemma mul_exp_neg_le_inv {u α : ℝ} (hα : 0 < α) :
    u * Real.exp (-α * u) ≤ α⁻¹ := by
  have h1 : α * u ≤ Real.exp (α * u) := by linarith [Real.add_one_le_exp (α * u)]
  have h2 : (α * u) * Real.exp (-(α * u)) ≤ 1 := by
    calc (α * u) * Real.exp (-(α * u))
        ≤ Real.exp (α * u) * Real.exp (-(α * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc u * Real.exp (-α * u)
      = α⁻¹ * ((α * u) * Real.exp (-(α * u))) := by rw [neg_mul]; field_simp
    _ ≤ α⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)
    _ = α⁻¹ := mul_one _

private lemma sq_mul_exp_neg_le {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    u ^ 2 * Real.exp (-α * u) ≤ 4 / α ^ 2 := by
  have h1 := mul_exp_neg_le_inv (u := u) (half_pos hα)
  have hsq : (u * Real.exp (-(α / 2) * u)) ^ 2 ≤ (α / 2)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hexp : (u * Real.exp (-(α / 2) * u)) ^ 2 = u ^ 2 * Real.exp (-α * u) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hexp] at hsq
  exact hsq.trans_eq (by field_simp; ring)

/-- **Frozen-endpoint exponential approximation at `τ = 0`**: when `M` is `L`-Lipschitz on
`[0, 1]`, `M 0` is Hurwitz stable, and `‖E s‖ ≤ CE * ε` on `[0, 1]` with perturbed propagator
decay `K * exp (-α_p * (τ - σ) / ε)`, the perturbed propagator `Φ_{M+E, ε}(τ, 0)` approximates
`exp ((τ / ε) • M 0)` within `O(ε)` uniformly on `[0, 1]`. -/
theorem norm_fastPropagator_sub_exp_zero_le {M E : ℝ → Matrix n n ℝ}
    (hM_cont : ContinuousOn M (Icc (0 : ℝ) 1)) (hE_cont : Continuous E)
    (hM0_hur : (M 0).IsHurwitzStable)
    {L CE K α_p : ℝ} (hL : 0 ≤ L) (hCE : 0 ≤ CE) (hK : 0 < K) (hα_p : 0 < α_p)
    (hM_lip : ∀ s ∈ Icc (0 : ℝ) 1, ‖M s - M 0‖ ≤ L * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖E s‖ ≤ CE * ε) →
      (∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → τ ≤ 1 →
        ‖TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) τ σ‖ ≤
          K * Real.exp (-α_p * (τ - σ) / ε)) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) τ 0 -
          NormedSpace.exp ((τ / ε) • M 0)‖ ≤ C * ε := by
  obtain ⟨K₀, α₀, hK₀, hα₀, hdecay₀⟩ := hM0_hur.exists_exp_decay
  let β : ℝ := min α₀ α_p
  have hβ : 0 < β := lt_min hα₀ hα_p
  let C : ℝ := K₀ * K * (L * (2 / β ^ 2) + CE * β⁻¹)
  refine ⟨C, by positivity, fun {ε} hε hE_bound hq_decay τ hτ ↦ ?_⟩
  let M_ext := TauCeti.extendIcc 0 1 zero_le_one M
  have hM_ext : Continuous M_ext := TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_cont
  let p₀ : ℝ → Matrix n n ℝ := fun _ ↦ ε⁻¹ • M 0
  let q : ℝ → Matrix n n ℝ := fun r ↦ ε⁻¹ • (M_ext r + E r)
  have hp₀ : Continuous p₀ := continuous_const
  have hq : Continuous q := (hM_ext.add hE_cont).const_smul ε⁻¹
  have hexp_eq : NormedSpace.exp ((τ / ε) • M 0) = TauCeti.linearPropagator p₀ τ 0 := by
    let Y : ℝ → Matrix n n ℝ := fun r ↦ NormedSpace.exp ((r / ε) • M 0)
    have hY_deriv : ∀ r : ℝ, HasDerivAt Y (p₀ r * Y r) r := fun r ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M 0))
          (M 0 * NormedSpace.exp ((r / ε) • M 0)) (r / ε) := by
        let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
        exact hasDerivAt_exp_smul_const' (M 0) (r / ε)
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / ε) ε⁻¹ r := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const ε⁻¹
      refine (hexp.scomp r hdiv).congr_deriv ?_
      change ε⁻¹ • (M 0 * NormedSpace.exp ((r / ε) • M 0)) =
        (ε⁻¹ • M 0) * NormedSpace.exp ((r / ε) • M 0)
      rw [smul_mul_assoc]
    have hY_eq := TauCeti.eq_dysonSeriesLeft_mul hp₀ hY_deriv τ
    have hY0 : Y 0 = 1 := by simp [Y]
    simpa [Y, hY0, TauCeti.linearPropagator_zero_right] using hY_eq
  rw [hexp_eq, TauCeti.linearPropagator_sub_linearPropagator hp₀ hq τ 0]
  have hint_norm : IntervalIntegrable
      (fun s ↦ ‖TauCeti.linearPropagator p₀ τ s * (q s - p₀ s) * TauCeti.linearPropagator q s 0‖)
      volume 0 τ := by
    have h1 : Continuous (fun s ↦ TauCeti.linearPropagator p₀ τ s) :=
      (TauCeti.continuous_linearPropagator hp₀).comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun s ↦ TauCeti.linearPropagator q s 0) :=
      (TauCeti.continuous_linearPropagator hq).comp (continuous_id.prodMk continuous_const)
    exact (continuous_norm.comp ((h1.mul (hq.sub hp₀)).mul h2)).intervalIntegrable 0 τ
  have hint_rhs : IntervalIntegrable
      (fun s ↦ K₀ * K * Real.exp (-β * τ / ε) * (ε⁻¹ * L * s + CE)) volume 0 τ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)
  have hstep :
      ‖∫ s in (0 : ℝ)..τ,
          TauCeti.linearPropagator p₀ τ s * (q s - p₀ s) * TauCeti.linearPropagator q s 0‖ ≤
        ∫ s in (0 : ℝ)..τ, K₀ * K * Real.exp (-β * τ / ε) * (ε⁻¹ * L * s + CE) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans ?_
    refine intervalIntegral.integral_mono_on hτ.1 hint_norm hint_rhs fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
    have hp₀_ts : ‖TauCeti.linearPropagator p₀ τ s‖ ≤ K₀ * Real.exp (-α₀ * (τ - s) / ε) := by
      rw [TauCeti.linearPropagator_const, smul_smul]
      have hts_nn : 0 ≤ (τ - s) * ε⁻¹ := mul_nonneg (sub_nonneg.mpr hs.2) (inv_nonneg.mpr hε.le)
      have hmulvec : ∀ v : n → ℝ,
          ‖NormedSpace.exp (((τ - s) * ε⁻¹) • M 0) *ᵥ v‖ ≤
            K₀ * Real.exp (-α₀ * ((τ - s) * ε⁻¹)) * ‖v‖ := fun v ↦ by
        simpa using hdecay₀ ((τ - s) * ε⁻¹) hts_nn _ (hasDerivAt_exp_smul_mulVec (M 0) v)
      rw [linfty_opNorm_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖NormedSpace.exp (((τ - s) * ε⁻¹) • M 0) *ᵥ v‖ ≤ _
      have hexp : -(α₀ * ((τ - s) * ε⁻¹)) = -α₀ * (τ - s) / ε := by ring
      rw [← hexp]
      simpa only [neg_mul] using hmulvec v
    have hq_s0 : ‖TauCeti.linearPropagator q s 0‖ ≤ K * Real.exp (-α_p * s / ε) := by
      have h := hq_decay 0 s le_rfl hs.1 hs01.2
      simpa only [sub_zero] using h
    have hdiff : ‖q s - p₀ s‖ ≤ ε⁻¹ * (L * s + CE * ε) := by
      have hdiff_eq : q s - p₀ s = ε⁻¹ • ((M s - M 0) + E s) := by
        dsimp only [q, p₀, M_ext]
        rw [TauCeti.extendIcc_of_mem zero_le_one M hs01]
        module
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (hM_lip s hs01) (hE_bound s hs01)))
        (inv_nonneg.mpr hε.le)
    have hexp_comb :
        Real.exp (-α₀ * (τ - s) / ε) * Real.exp (-α_p * s / ε) ≤ Real.exp (-β * τ / ε) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : β ≤ α₀ := min_le_left _ _
      have h2 : β ≤ α_p := min_le_right _ _
      have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2
      have hnum : -α₀ * (τ - s) + -α_p * s ≤ -β * τ := by
        have : -β * τ = -β * (τ - s) + -β * s := by ring
        rw [this]
        nlinarith [hs.1]
      calc -α₀ * (τ - s) / ε + -α_p * s / ε
          = (-α₀ * (τ - s) + -α_p * s) / ε := by ring
        _ ≤ (-β * τ) / ε := div_le_div_of_nonneg_right hnum hε.le
    calc ‖TauCeti.linearPropagator p₀ τ s * (q s - p₀ s) * TauCeti.linearPropagator q s 0‖
        ≤ ‖TauCeti.linearPropagator p₀ τ s * (q s - p₀ s)‖ *
            ‖TauCeti.linearPropagator q s 0‖ := linfty_opNorm_mul _ _
      _ ≤ (‖TauCeti.linearPropagator p₀ τ s‖ * ‖q s - p₀ s‖) *
            ‖TauCeti.linearPropagator q s 0‖ :=
          mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((K₀ * Real.exp (-α₀ * (τ - s) / ε)) * (ε⁻¹ * (L * s + CE * ε))) *
            (K * Real.exp (-α_p * s / ε)) :=
          mul_le_mul (mul_le_mul hp₀_ts hdiff (norm_nonneg _) (by positivity)) hq_s0
            (norm_nonneg _) (by positivity)
      _ = K₀ * K * (Real.exp (-α₀ * (τ - s) / ε) * Real.exp (-α_p * s / ε)) *
            (ε⁻¹ * L * s + CE) := by field_simp
      _ ≤ K₀ * K * Real.exp (-β * τ / ε) * (ε⁻¹ * L * s + CE) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_comb (by positivity)) (by positivity)
  have hint_eval :
      (∫ s in (0 : ℝ)..τ, (ε⁻¹ * L * s + CE)) = ε⁻¹ * L * (τ ^ 2 / 2) + CE * τ := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun r : ℝ ↦ ε⁻¹ * L * (r ^ 2 / 2) + CE * r) (ε⁻¹ * L * s + CE) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
      exact ((h1.const_mul (ε⁻¹ * L)).add ((hasDerivAt_id s).const_mul CE)).congr_deriv
        (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)
    simpa using hftc
  have hu_nn : 0 ≤ τ / ε := div_nonneg hτ.1 hε.le
  have hterm1 : (τ / ε) ^ 2 * Real.exp (-β * (τ / ε)) ≤ 4 / β ^ 2 := sq_mul_exp_neg_le hu_nn hβ
  have hterm2 : (τ / ε) * Real.exp (-β * (τ / ε)) ≤ β⁻¹ := mul_exp_neg_le_inv (u := τ / ε) hβ
  refine hstep.trans ?_
  rw [intervalIntegral.integral_const_mul, hint_eval]
  calc K₀ * K * Real.exp (-β * τ / ε) * (ε⁻¹ * L * (τ ^ 2 / 2) + CE * τ)
      = K₀ * K * (L * (((τ / ε) ^ 2 * Real.exp (-β * (τ / ε))) / 2) +
          CE * ((τ / ε) * Real.exp (-β * (τ / ε)))) * ε := by
        have hexp_eq' : -β * τ / ε = -β * (τ / ε) := by ring
        rw [hexp_eq']; field_simp
    _ ≤ K₀ * K * (L * ((4 / β ^ 2) / 2) + CE * β⁻¹) * ε := by gcongr
    _ = C * ε := by simp only [C]; ring

private lemma linearPropagator_time_reversal {p : ℝ → Matrix n n ℝ} (hp : Continuous p) (τ : ℝ) :
    TauCeti.linearPropagator p τ 1 =
      TauCeti.linearPropagator (fun u ↦ -p (1 - u)) (1 - τ) 0 := by
  let q : ℝ → Matrix n n ℝ := fun u ↦ -p (1 - u)
  have hq : Continuous q := (hp.comp (continuous_const.sub continuous_id)).neg
  let Y : ℝ → Matrix n n ℝ := fun r ↦ TauCeti.linearPropagator p (1 - r) 1
  have hY_deriv : ∀ r : ℝ, HasDerivAt Y (q r * Y r) r := fun r ↦ by
    have h1 := TauCeti.hasDerivAt_linearPropagator_left hp (1 - r) 1
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (zero_sub 1)
    refine (h1.scomp r hsub).congr_deriv ?_
    simp [Y, q]
  have hY_eq := TauCeti.eq_dysonSeriesLeft_mul hq hY_deriv (1 - τ)
  have hY0 : Y 0 = 1 := by simp [Y, TauCeti.linearPropagator_self hp 1]
  simpa [Y, hY0, TauCeti.linearPropagator_zero_right] using hY_eq

/-- **Frozen-endpoint exponential approximation at `τ = 1`**: dual time-reversed counterpart of
`Matrix.norm_fastPropagator_sub_exp_zero_le` comparing `Φ_{M+E, ε}(τ, 1)` with
`exp (((τ - 1) / ε) • M 1)` when `-(M 1)` is Hurwitz stable. -/
theorem norm_fastPropagator_sub_exp_one_le {M E : ℝ → Matrix n n ℝ}
    (hM_cont : ContinuousOn M (Icc (0 : ℝ) 1)) (hE_cont : Continuous E)
    (hM1_hur : (-(M 1)).IsHurwitzStable)
    {L CE K α_p : ℝ} (hL : 0 ≤ L) (hCE : 0 ≤ CE) (hK : 0 < K) (hα_p : 0 < α_p)
    (hM_lip : ∀ s ∈ Icc (0 : ℝ) 1, ‖M s - M 1‖ ≤ L * (1 - s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖E s‖ ≤ CE * ε) →
      (∀ σ τ : ℝ, 0 ≤ σ → σ ≤ τ → τ ≤ 1 →
        ‖TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) σ τ‖ ≤
          K * Real.exp (-α_p * (τ - σ) / ε)) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) τ 1 -
          NormedSpace.exp (((τ - 1) / ε) • M 1)‖ ≤ C * ε := by
  let M_rev : ℝ → Matrix n n ℝ := fun u ↦ -M (1 - u)
  let E_rev : ℝ → Matrix n n ℝ := fun u ↦ -E (1 - u)
  have hM_rev_cont : ContinuousOn M_rev (Icc 0 1) :=
    (hM_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun u (hu : u ∈ Icc (0 : ℝ) 1) ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩)).neg
  have hE_rev_cont : Continuous E_rev :=
    (hE_cont.comp (continuous_const.sub continuous_id)).neg
  have hM_rev0 : (M_rev 0).IsHurwitzStable := by simpa [M_rev] using hM1_hur
  have hM_rev_lip : ∀ u ∈ Icc (0 : ℝ) 1, ‖M_rev u - M_rev 0‖ ≤ L * u := by
    intro u hu
    have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
    have heq : M_rev u - M_rev 0 = -(M (1 - u) - M 1) := by simp [M_rev]; abel
    rw [heq, norm_neg]
    simpa using hM_lip (1 - u) h1u
  obtain ⟨C, hC, hbound⟩ := norm_fastPropagator_sub_exp_zero_le hM_rev_cont hE_rev_cont
    hM_rev0 hL hCE hK hα_p hM_rev_lip
  refine ⟨C, hC, fun {ε} hε hE_bound hq_decay τ hτ ↦ ?_⟩
  have hM_ext : Continuous (TauCeti.extendIcc 0 1 zero_le_one M) :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_cont
  have hp_cont : Continuous (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) :=
    (hM_ext.add hE_cont).const_smul ε⁻¹
  have hrev_prop : ∀ u : ℝ,
      -(ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M (1 - u) + E (1 - u))) =
        ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u) := by
    intro u
    have hproj : (Set.projIcc 0 1 zero_le_one (1 - u) : ℝ) =
        1 - (Set.projIcc 0 1 zero_le_one u : ℝ) := by
      rcases le_total u 0 with hu0 | hu0
      · rw [Set.projIcc_of_le_left zero_le_one hu0,
          Set.projIcc_of_right_le zero_le_one (by linarith)]
        norm_num
      · rcases le_total u 1 with hu1 | hu1
        · rw [Set.projIcc_of_mem zero_le_one ⟨hu0, hu1⟩,
            Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr hu1, sub_le_self 1 hu0⟩]
        · rw [Set.projIcc_of_right_le zero_le_one hu1,
            Set.projIcc_of_le_left zero_le_one (by linarith)]
          norm_num
    dsimp only [M_rev, E_rev]
    rw [TauCeti.extendIcc_apply, TauCeti.extendIcc_apply, hproj]
    module
  have hrev_eq :
      TauCeti.linearPropagator
          (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) τ 1 =
        TauCeti.linearPropagator
          (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) (1 - τ) 0 := by
    rw [linearPropagator_time_reversal hp_cont τ]
    congr 1; funext u; exact hrev_prop u
  have hexp_rev : NormedSpace.exp (((τ - 1) / ε) • M 1) =
      NormedSpace.exp (((1 - τ) / ε) • M_rev 0) := by
    simp only [M_rev, sub_zero, smul_neg, ← neg_smul]; congr 2; ring
  rw [hrev_eq, hexp_rev]
  refine hbound hε (fun u hu ↦ ?_) (fun σ' τ' hσ' hστ' hτ'1 ↦ ?_) (1 - τ)
    ⟨sub_nonneg.mpr hτ.2, sub_le_self 1 hτ.1⟩
  · simpa [E_rev] using hE_bound (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  · have hq_rev : Continuous
        (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) :=
      ((TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hM_rev_cont).add
        hE_rev_cont).const_smul ε⁻¹
    have hrev_prop2 :
        TauCeti.linearPropagator
            (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) τ' σ' =
          TauCeti.linearPropagator
            (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) (1 - τ') (1 - σ') := by
      have heq_t :
          TauCeti.linearPropagator
              (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) τ' 0 =
            TauCeti.linearPropagator
              (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) (1 - τ') 1 := by
        rw [linearPropagator_time_reversal hp_cont (1 - τ')]; congr 1
        · funext u; exact (hrev_prop u).symm
        · ring
      have heq_s :
          TauCeti.linearPropagator
              (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) 0 σ' =
            TauCeti.linearPropagator
              (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) 1 (1 - σ') := by
        have h1 := linearPropagator_time_reversal hp_cont (1 - σ')
        have h2 : TauCeti.linearPropagator
            (fun u ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M_rev u + E_rev u)) σ' 0 =
            TauCeti.linearPropagator
              (fun r ↦ ε⁻¹ • (TauCeti.extendIcc 0 1 zero_le_one M r + E r)) (1 - σ') 1 := by
          rw [h1]; congr 1
          · funext u; exact (hrev_prop u).symm
          · ring
        have hinv1 := TauCeti.linearPropagator_mul_linearPropagator hq_rev 0 σ' 0
        have hinv2 := TauCeti.linearPropagator_mul_linearPropagator hp_cont 1 (1 - σ') 1
        rw [TauCeti.linearPropagator_self hq_rev 0, h2] at hinv1
        rw [TauCeti.linearPropagator_self hp_cont 1] at hinv2
        exact ((TauCeti.isUnit_linearPropagator hp_cont (1 - σ') 1).mul_left_inj).mp
          (hinv1.trans hinv2.symm)
      rw [← TauCeti.linearPropagator_mul_linearPropagator hq_rev τ' 0 σ', heq_t, heq_s,
        TauCeti.linearPropagator_mul_linearPropagator hp_cont (1 - τ') 1 (1 - σ')]
    rw [hrev_prop2]
    have hbound' := hq_decay (1 - τ') (1 - σ') (sub_nonneg.mpr hτ'1)
      (sub_le_sub_left hστ' 1) (sub_le_self 1 hσ')
    simpa [sub_sub_sub_cancel_left] using hbound'

end FastPropagatorDecay

end Matrix
