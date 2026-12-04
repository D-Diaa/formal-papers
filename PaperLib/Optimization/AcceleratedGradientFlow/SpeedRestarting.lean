/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.PhaseTransitionRate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Speed-Restarted Accelerated Gradient Flow and Linear Convergence

This module develops the continuous-time speed-restarting scheme for the singular damped ODE
`X''(t) + (3 / t) • X'(t) + ∇f(X(t)) = 0` on complete real Hilbert spaces under `μ`-strong
convexity and `L`-smoothness (`0 < μ ≤ L`):

1. **Speed-restarting time `speedRestartTime` and mechanical energy dissipation**:
   `speedRestartTime X' = sSup {t > 0 | ∀ u ∈ (0, t), 0 < ⟪X' u, deriv X' u⟫}` marks the first
   instant at which the speed `‖X'(t)‖` stops strictly increasing. Along any solution of the
   `r = 3` damped equation, `f(X(t)) + ‖X'(t)‖^2 / 2` is nonincreasing on `[0, ∞)` and `f(X(t))`
   decreases monotonically before `speedRestartTime`.
2. **Short-time velocity sandwich and restart time bounds**:
   for `x₀ ≠ xStar` (`g(x₀) ≠ 0`), on `(0, 4 / (5 * √L)]` the velocity satisfies
   `t / 5 * ‖g(x₀)‖ ≤ ‖X'(t)‖` and `0 < ⟪X'(t), X''(t)⟫`, while any active restart horizon is
   bounded above by `4 * exp(speedUpperConst * L / μ) / (5 * √L)`, giving
   `4 / (5 * √L) ≤ speedRestartTime X' ≤ 4 * exp(speedUpperConst * L / μ) / (5 * √L)` and the
   constant-factor suboptimality contraction
   `f(X(T)) - f(xStar) ≤ (1 - speedDecayConst * μ / L) * (f(x₀) - f(xStar))`.
   At `x₀ = xStar`, `speedRestartTime = 0 < 4 / (5 * √L)`.
3. **Piecewise restarted trajectory `speedRestartedFlow` and global linear convergence**:
   gluing canonical `r = 3` epochs across cumulative restart times yields a continuous trajectory on
   `[0, ∞)` satisfying the restarted ODE on each active epoch and achieving global exponential decay
   `f(X^{sr}(t)) - f(xStar) ≤
   speedLinearPrefactor (L / μ) * L * ‖x₀ - xStar‖^2 / 2 *
   exp(-speedLinearRate (L / μ) * t * √L)`.

## Main declarations

- `Optimization.speedRestartTime`, `Optimization.speedDecayConst`,
  `Optimization.speedUpperConst`, `Optimization.speedLinearPrefactor`,
  `Optimization.speedLinearRate`.
- `Optimization.speedRestartTime_bounds`, `Optimization.sub_min_speedRestartTime_le`,
  `Optimization.speedRestartedFlow`, `Optimization.continuousOn_speedRestartedFlow`,
  `Optimization.sub_min_speedRestartedFlow_le`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Active speed-growth horizon set `{t > 0 | ∀ u ∈ (0, t), 0 < ⟪X' u, deriv X' u⟫}`. -/
def speedRestartSet (X' : ℝ → H) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∀ u ∈ Ioo 0 t, 0 < ⟪X' u, deriv X' u⟫}

/-- Defining formula for `Optimization.speedRestartSet`. -/
theorem speedRestartSet_def (X' : ℝ → H) :
    speedRestartSet X' = {t : ℝ | 0 < t ∧ ∀ u ∈ Ioo 0 t, 0 < ⟪X' u, deriv X' u⟫} := rfl

/-- Continuous-time speed-restarting time
`T = sup {t > 0 | ∀ u ∈ (0, t), 0 < ⟪X' u, deriv X' u⟫}`. -/
def speedRestartTime (X' : ℝ → H) : ℝ :=
  sSup (speedRestartSet X')

/-- Defining formula for `Optimization.speedRestartTime`. -/
theorem speedRestartTime_def (X' : ℝ → H) :
    speedRestartTime X' = sSup (speedRestartSet X') := rfl

/-- For the identically zero velocity profile, `speedRestartTime 0 = 0`. -/
@[simp]
theorem speedRestartTime_zero : speedRestartTime (0 : ℝ → H) = 0 := by
  have hempty : speedRestartSet (0 : ℝ → H) = ∅ := by
    ext t
    simp only [speedRestartSet, mem_empty_iff_false, iff_false]
    rintro ⟨ht, hpos⟩
    have hmid : t / 2 ∈ Ioo 0 t := ⟨half_pos ht, half_lt_self ht⟩
    have h := hpos (t / 2) hmid
    simp at h
  rw [speedRestartTime_def, hempty, Real.sSup_empty]

/-- Universal single-epoch decay constant `C = 48 / 625` in Lemma `sub_min_speedRestartTime_le`. -/
def speedDecayConst : ℝ := 48 / 625

/-- Defining formula for `Optimization.speedDecayConst`. -/
theorem speedDecayConst_def : speedDecayConst = 48 / 625 := rfl

/-- Universal restart-duration exponent constant `C_tilde = 625 / 96` in `speedRestartTime_le`. -/
def speedUpperConst : ℝ := 625 / 96

/-- Defining formula for `Optimization.speedUpperConst`. -/
theorem speedUpperConst_def : speedUpperConst = 625 / 96 := rfl

/-- Condition-number prefactor `c_1(κ) = exp(speedDecayConst / κ)` in linear convergence. -/
def speedLinearPrefactor (κ : ℝ) : ℝ :=
  Real.exp (speedDecayConst / κ)

/-- Defining formula for `Optimization.speedLinearPrefactor`. -/
theorem speedLinearPrefactor_def (κ : ℝ) :
    speedLinearPrefactor κ = Real.exp (speedDecayConst / κ) := rfl

/-- Condition-number exponential rate
`c_2(κ) = 5 * speedDecayConst * exp(-speedUpperConst * κ) / (4 * κ)` where `κ = L / μ`. -/
def speedLinearRate (κ : ℝ) : ℝ :=
  5 * speedDecayConst * Real.exp (-speedUpperConst * κ) / (4 * κ)

/-- Defining formula for `Optimization.speedLinearRate`. -/
theorem speedLinearRate_def (κ : ℝ) :
    speedLinearRate κ = 5 * speedDecayConst * Real.exp (-speedUpperConst * κ) / (4 * κ) := rfl

/-- Positivity of `speedDecayConst`, `speedUpperConst`, `speedLinearPrefactor κ`, and
`speedLinearRate κ` (`κ > 0`). -/
theorem speedConstants_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < speedDecayConst ∧ 0 < speedUpperConst ∧
      0 < speedLinearPrefactor κ ∧ 0 < speedLinearRate κ := by
  refine ⟨by norm_num [speedDecayConst], by norm_num [speedUpperConst],
    Real.exp_pos _, ?_⟩
  rw [speedLinearRate_def, speedDecayConst_def]
  positivity

/-- Sequence of restart anchor points `x_0, x_1, x_2, ...` generated by speed restarting. -/
def speedRestartState (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | m + 1 =>
    let xm := speedRestartState g x₀ m
    singularDampedFlow 3 g xm (speedRestartTime (singularDampedVel 3 g xm))

/-- Defining formula for `Optimization.speedRestartState`. -/
theorem speedRestartState_def (g : H → H) (x₀ : H) (m : ℕ) :
    speedRestartState g x₀ m =
      Nat.casesOn m x₀ (fun k ↦
        singularDampedFlow 3 g (speedRestartState g x₀ k)
          (speedRestartTime (singularDampedVel 3 g (speedRestartState g x₀ k)))) := by
  cases m <;> rfl

/-- Initial restart state `speedRestartState g x₀ 0 = x₀`. -/
@[simp]
theorem speedRestartState_zero (g : H → H) (x₀ : H) :
    speedRestartState g x₀ 0 = x₀ := rfl

/-- Duration `T_{m+1}` of the `m`-th restart epoch (`0`-indexed). -/
def speedRestartDuration (g : H → H) (x₀ : H) (m : ℕ) : ℝ :=
  speedRestartTime (singularDampedVel 3 g (speedRestartState g x₀ m))

/-- Defining formula for `Optimization.speedRestartDuration`. -/
theorem speedRestartDuration_def (g : H → H) (x₀ : H) (m : ℕ) :
    speedRestartDuration g x₀ m =
      speedRestartTime (singularDampedVel 3 g (speedRestartState g x₀ m)) := rfl

/-- Cumulative restart time `τ_m = ∑_{j < m} speedRestartDuration g x₀ j`. -/
def speedRestartCumTime (g : H → H) (x₀ : H) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, speedRestartDuration g x₀ j

/-- Defining formula for `Optimization.speedRestartCumTime`. -/
theorem speedRestartCumTime_def (g : H → H) (x₀ : H) (m : ℕ) :
    speedRestartCumTime g x₀ m = ∑ j ∈ Finset.range m, speedRestartDuration g x₀ j := rfl

/-- Initial cumulative restart time `speedRestartCumTime g x₀ 0 = 0`. -/
@[simp]
theorem speedRestartCumTime_zero (g : H → H) (x₀ : H) :
    speedRestartCumTime g x₀ 0 = 0 := by
  simp [speedRestartCumTime]

/-- Step identity
`speedRestartCumTime g x₀ (m + 1) = speedRestartCumTime g x₀ m + speedRestartDuration g x₀ m`. -/
theorem speedRestartCumTime_succ (g : H → H) (x₀ : H) (m : ℕ) :
    speedRestartCumTime g x₀ (m + 1) =
      speedRestartCumTime g x₀ m + speedRestartDuration g x₀ m :=
  Finset.sum_range_succ _ m

/-- Piecewise continuous-time speed-restarted trajectory `X^{sr}(t)` (`t ≥ 0`). -/
def speedRestartedFlow (g : H → H) (x₀ : H) (t : ℝ) : H :=
  if t ≤ 0 then x₀
  else @ite _ (∃ m : ℕ, t < speedRestartCumTime g x₀ (m + 1)) (Classical.propDecidable _)
    (let m := sInf {k : ℕ | t < speedRestartCumTime g x₀ (k + 1)};
      singularDampedFlow 3 g (speedRestartState g x₀ m) (t - speedRestartCumTime g x₀ m))
    (@ite _ (∃ m : ℕ, g (speedRestartState g x₀ m) = 0) (Classical.propDecidable _)
      (speedRestartState g x₀ (sInf {k : ℕ | g (speedRestartState g x₀ k) = 0}))
      x₀)

/-- Defining formula for `Optimization.speedRestartedFlow`. -/
theorem speedRestartedFlow_def (g : H → H) (x₀ : H) (t : ℝ) :
    speedRestartedFlow g x₀ t =
      if t ≤ 0 then x₀
      else @ite _ (∃ m : ℕ, t < speedRestartCumTime g x₀ (m + 1)) (Classical.propDecidable _)
        (let m := sInf {k : ℕ | t < speedRestartCumTime g x₀ (k + 1)};
          singularDampedFlow 3 g (speedRestartState g x₀ m) (t - speedRestartCumTime g x₀ m))
        (@ite _ (∃ m : ℕ, g (speedRestartState g x₀ m) = 0) (Classical.propDecidable _)
          (speedRestartState g x₀ (sInf {k : ℕ | g (speedRestartState g x₀ k) = 0}))
          x₀) := rfl

/-- Initial value `speedRestartedFlow g x₀ 0 = x₀`. -/
@[simp]
theorem speedRestartedFlow_zero (g : H → H) (x₀ : H) :
    speedRestartedFlow g x₀ 0 = x₀ := by
  simp [speedRestartedFlow]

end Definitions

section SingleEpochEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polyak-Łojasiewicz gradient lower bound `2 * μ * (f x - f y) ≤ ‖g x‖^2` for any
differentiable `μ`-strongly convex objective (`μ > 0`) and any reference point `y : H`. -/
theorem two_mul_sub_min_le_norm_grad_sq {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) (y x : H) :
    2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2 := by
  have hsc := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_diff x) y
  have hcs : ⟪g x, x - y⟫ ≤ ‖g x‖ * ‖x - y‖ := real_inner_le_norm _ _
  have hneg : ⟪g x, y - x⟫ = -⟪g x, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]
  rw [hneg, norm_sub_rev] at hsc
  have h1 : f x - f y ≤ ‖g x‖ * ‖x - y‖ - μ / 2 * ‖x - y‖ ^ 2 := by linarith
  have hsq : 0 ≤ (‖g x‖ - μ * ‖x - y‖) ^ 2 := sq_nonneg _
  nlinarith

/-- For `μ`-strongly convex `L`-smooth `f` (`μ > 0`) with global minimizer `xStar`,
`g x = 0 ↔ x = xStar`. -/
theorem grad_eq_zero_iff_eq_isMin {μ L : ℝ} (hμ : 0 < μ) {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) {g : H → H} (hsm : TauCeti.HasLipschitzGrad L f g)
    {xStar : H} (hmin : IsMinOn f univ xStar) (x : H) :
    g x = 0 ↔ x = xStar := by
  refine ⟨fun hg0 ↦ ?_, fun hx ↦ hx ▸ hsm.grad_eq_zero_of_isMin hmin⟩
  have hpl := two_mul_sub_min_le_norm_grad_sq hμ hf_sc hsm.hasFDerivAt xStar x
  have hquad := hf_sc.half_mul_norm_sub_sq_le_of_isMin hmin x
  rw [hg0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hpl
  by_contra hne
  have hf_le : f x - f xStar ≤ 0 := by nlinarith
  have hp : 0 < μ * ‖x - xStar‖ ^ 2 :=
    mul_pos hμ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  linarith

/-- Mechanical energy `f(X(t)) + ‖X'(t)‖^2 / 2` is nonincreasing on `[0, ∞)` along any solution of
`IsSingularDampedGradSol 3 g x₀ X X'`, so `f(X(t)) ≤ f(x₀)` for all `t ≥ 0`. -/
theorem antitoneOn_add_half_norm_vel_sq {f : H → ℝ} {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) {x₀ : H} {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol 3 g x₀ X X') :
    AntitoneOn (fun t : ℝ ↦ f (X t) + ‖X' t‖ ^ 2 / 2) (Ici 0) ∧
      ∀ t ≥ 0, f (X t) ≤ f x₀ := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  let E : ℝ → ℝ := fun t ↦ f (X t) + ‖X' t‖ ^ 2 / 2
  have hcont : ContinuousOn E (Ici 0) :=
    (hf_cont.comp_continuousOn hsol.continuousOn_pos).add
      ((hsol.continuousOn_vel.norm.pow 2).div_const 2)
  have hderiv : ∀ t > 0, HasDerivAt E (-(3 / t) * ‖X' t‖ ^ 2) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ f (X s)) ⟪g (X t), X' t⟫ t := by
      simpa [Function.comp_def] using (hf_diff (X t)).comp_hasDerivAt t (hsol.hasDerivAt_pos ht)
    have hd2 := ((hsol.hasDerivAt_vel ht).norm_sq).div_const 2
    refine (hd1.add hd2).congr_deriv ?_
    rw [inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (X' t) (g (X t))]
    ring
  have hant : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hderiv t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (div_nonneg (by norm_num) (le_of_lt ht))) (sq_nonneg _)
  refine ⟨hant, fun t ht ↦ ?_⟩
  have hle := hant (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp [E] at hle
  rw [hsol.init_pos, hsol.init_vel, norm_zero] at hle
  linarith [sq_nonneg ‖X' t‖]

/-- If `0 ≤ ⟪X' u, deriv X' u⟫` on `(0, b)`, then `u ↦ ‖X' u‖^2` is `MonotoneOn` on `[0, b]`
and `u ↦ f(X(u))` is `AntitoneOn` on `[0, b]`. -/
theorem monotoneOn_vel_sq_and_antitoneOn_obj {f : H → ℝ} {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) {x₀ : H} {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol 3 g x₀ X X') {b : ℝ}
    (hpos : ∀ u ∈ Ioo 0 b, 0 ≤ ⟪X' u, deriv X' u⟫) :
    MonotoneOn (fun u : ℝ ↦ ‖X' u‖ ^ 2) (Icc 0 b) ∧
      AntitoneOn (fun u : ℝ ↦ f (X u)) (Icc 0 b) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  have hv_cont : ContinuousOn (fun u : ℝ ↦ ‖X' u‖ ^ 2) (Icc 0 b) :=
    ((hsol.continuousOn_vel.mono Icc_subset_Ici_self).norm).pow 2
  have hv_deriv : ∀ u > 0, HasDerivAt (fun s : ℝ ↦ ‖X' s‖ ^ 2) (2 * ⟪X' u, deriv X' u⟫) u :=
    fun u hu ↦ ((hsol.hasDerivAt_vel hu).congr_deriv (hsol.deriv_vel_eq_neg hu).symm).norm_sq
  have hmono : MonotoneOn (fun u : ℝ ↦ ‖X' u‖ ^ 2) (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hv_cont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hv_deriv u hu.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hv_deriv u hu.1).deriv]
      exact mul_nonneg zero_le_two (hpos u hu)
  have hfX_cont : ContinuousOn (fun u : ℝ ↦ f (X u)) (Icc 0 b) :=
    hf_cont.comp_continuousOn (hsol.continuousOn_pos.mono Icc_subset_Ici_self)
  have hfX_deriv : ∀ u > 0,
      HasDerivAt (fun s : ℝ ↦ f (X s)) (-(3 / u) * ‖X' u‖ ^ 2 - ⟪X' u, deriv X' u⟫) u :=
    fun u hu ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ f (X s)) ⟪g (X u), X' u⟫ u := by
        simpa [Function.comp_def] using (hf_diff (X u)).comp_hasDerivAt u (hsol.hasDerivAt_pos hu)
      refine hd.congr_deriv ?_
      have heq := hsol.deriv_vel_eq_neg hu
      have hgx : g (X u) = -(3 / u) • X' u - deriv X' u := by
        rw [heq]; abel
      rw [hgx, inner_sub_left, neg_smul, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (deriv X' u) (X' u)]
      ring
  have hant : AntitoneOn (fun u : ℝ ↦ f (X u)) (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hfX_cont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hfX_deriv u hu.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hfX_deriv u hu.1).deriv]
      have h1 : 0 ≤ (3 / u) * ‖X' u‖ ^ 2 :=
        mul_nonneg (div_nonneg (by norm_num) hu.1.le) (sq_nonneg _)
      linarith [hpos u hu]
  exact ⟨hmono, hant⟩

/-- Short-time velocity approximation for `r = 3` (`0 ≤ t`, `L * t^2 < 12`):
`‖X'(t) + (t / 4) • g(x₀)‖ ≤ L * ‖g(x₀)‖ * t^3 / (48 * (1 - L * t^2 / 12))`, and for
`t ∈ [0, 4 / (5 * √L)]` (`L > 0`), `t / 5 * ‖g(x₀)‖ ≤ ‖X'(t)‖`. -/
theorem norm_vel_sub_quarter_grad_and_lower [CompleteSpace H] {L : ℝ} (hL : 0 < L) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol 3 g x₀ X X') :
    (∀ t ≥ 0, L * t ^ 2 < 12 →
      ‖X' t + (t / 4) • g x₀‖ ≤ L * ‖g x₀‖ * t ^ 3 / (48 * (1 - L * t ^ 2 / 12))) ∧
    (∀ t ∈ Icc 0 (4 / (5 * Real.sqrt L)), t / 5 * ‖g x₀‖ ≤ ‖X' t‖) := by
  have hg_cont := continuous_of_lipschitz_bound hL.le hg_lip
  have h1 : ∀ t ≥ 0, L * t ^ 2 < 12 →
      ‖X' t + (t / 4) • g x₀‖ ≤ L * ‖g x₀‖ * t ^ 3 / (48 * (1 - L * t ^ 2 / 12)) := by
    intro t ht hlt
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hsol.init_vel]
    · obtain ⟨C, _, hbd⟩ := hsol.exists_linear_vel_bound (by norm_num) hg_cont t
      have hid := hsol.vel_eq_sub_integral_sub (by norm_num) hg_cont ht_pos
      have hrew : X' t + (t / 4) • g x₀ =
          -(t ^ (-3 : ℝ) • ∫ u in 0..t, u ^ (3 : ℝ) • (g (X u) - g x₀)) := by
        rw [hid]; norm_num; abel
      rw [hrew, norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      have hint := norm_integral_rpow_grad_sub_le_of_Icc (r := 3) (by norm_num) hL.le le_rfl
        ht_pos.le hg_lip hsol.init_pos (hsol.continuousOn_pos.mono Icc_subset_Ici_self)
        (hsol.continuousOn_vel.mono Icc_subset_Ici_self)
        (fun s hs ↦ hsol.hasDerivAt_pos hs.1) hbd
      have hM := hsol.velSlopeSup_le_of_lt_two_mul_add_three (by norm_num) hL.le hg_lip
        (by linarith : L * t ^ 2 < 2 * (3 + 3))
      have ht_pow : t ^ (-3 : ℝ) * t ^ ((3 : ℝ) + 3) = t ^ 3 := by
        rw [← Real.rpow_add ht_pos, show (-3 : ℝ) + (3 + 3) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]
      have hden : 0 < 1 - L * t ^ 2 / 12 := by linarith
      calc t ^ (-3 : ℝ) * ‖∫ u in 0..t, u ^ (3 : ℝ) • (g (X u) - g x₀)‖
          ≤ t ^ (-3 : ℝ) * (L * velSlopeSup X' t * t ^ ((3 : ℝ) + 3) / (2 * (3 + 3))) :=
            mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg ht_pos.le _)
        _ = L * velSlopeSup X' t * (t ^ (-3 : ℝ) * t ^ ((3 : ℝ) + 3)) / 12 := by ring
        _ = L * velSlopeSup X' t * t ^ 3 / 12 := by rw [ht_pow]
        _ ≤ L * (‖g x₀‖ / ((3 + 1) * (1 - L * t ^ 2 / (2 * (3 + 3))))) * t ^ 3 / 12 := by
            gcongr
        _ = L * ‖g x₀‖ * t ^ 3 / (48 * (1 - L * t ^ 2 / 12)) := by
            norm_num; field_simp [hden.ne']; ring
  refine ⟨h1, fun t ht ↦ ?_⟩
  have hLt2 : L * t ^ 2 ≤ 16 / 25 := by
    have hsq : t ^ 2 ≤ (4 / (5 * Real.sqrt L)) ^ 2 :=
      pow_le_pow_left₀ ht.1 ht.2 2
    have hrhs : (4 / (5 * Real.sqrt L)) ^ 2 = 16 / (25 * L) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL.le]; norm_num
    rw [hrhs] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq hL.le
    have hcancel : L * (16 / (25 * L)) = 16 / 25 := by field_simp [hL.ne']
    linarith
  have hbd := h1 t ht.1 (by linarith)
  have htri : t / 4 * ‖g x₀‖ - ‖X' t + (t / 4) • g x₀‖ ≤ ‖X' t‖ := by
    have heq : -((t / 4) • g x₀) = -(X' t + (t / 4) • g x₀) + X' t := by abel
    have hn := (congrArg (‖·‖) heq).trans_le (norm_add_le _ _)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1 (by norm_num)),
      norm_neg] at hn
    linarith
  have hden : 0 < 48 * (1 - L * t ^ 2 / 12) := by linarith
  have hfrac : L * ‖g x₀‖ * t ^ 3 / (48 * (1 - L * t ^ 2 / 12)) ≤ t / 20 * ‖g x₀‖ := by
    rw [div_le_iff₀ hden]
    have hcoeff : 20 * (L * t ^ 2) ≤ 48 * (1 - L * t ^ 2 / 12) := by linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht.1 (norm_nonneg (g x₀)))
    linarith [show 20 * (L * t ^ 2) * (t * ‖g x₀‖) = 20 * (L * ‖g x₀‖ * t ^ 3) by ring,
      show 48 * (1 - L * t ^ 2 / 12) * (t * ‖g x₀‖) =
        t / 20 * ‖g x₀‖ * (48 * (1 - L * t ^ 2 / 12)) * 20 by ring]
  linarith

/-- Strict positivity `0 < ⟪X' t, deriv X' t⟫` on `(0, 4 / (5 * √L)]` whenever `g x₀ ≠ 0`. -/
theorem inner_vel_deriv_vel_pos_of_le [CompleteSpace H] {L : ℝ} (hL : 0 < L) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} (hg₀ : g x₀ ≠ 0) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol 3 g x₀ X X') {t : ℝ}
    (ht : t ∈ Ioc 0 (4 / (5 * Real.sqrt L))) :
    0 < ⟪X' t, deriv X' t⟫ := by
  have hg_cont := continuous_of_lipschitz_bound hL.le hg_lip
  have ht_pos : 0 < t := ht.1
  have hLt2 : L * t ^ 2 ≤ 16 / 25 := by
    have hsq : t ^ 2 ≤ (4 / (5 * Real.sqrt L)) ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
    have hrhs : (4 / (5 * Real.sqrt L)) ^ 2 = 16 / (25 * L) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL.le]; norm_num
    rw [hrhs] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq hL.le
    have hcancel : L * (16 / (25 * L)) = 16 / 25 := by field_simp [hL.ne']
    linarith
  obtain ⟨C, _, hbd⟩ := hsol.exists_linear_vel_bound (by norm_num) hg_cont t
  set R : H := (t ^ 3)⁻¹ • ∫ u in 0..t, u ^ (3 : ℝ) • (g (X u) - g x₀) with hR_def
  set Δ : H := g (X t) - g x₀ with hΔ_def
  have hvel : X' t = -(t / 4) • g x₀ - R := by
    rw [hsol.vel_eq_sub_integral_sub (by norm_num) hg_cont ht_pos, hR_def]
    have hp : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
    norm_num [hp]
  have hacc : deriv X' t = -(1 / 4 : ℝ) • g x₀ - Δ + (3 / t) • R := by
    rw [hsol.deriv_vel_eq_integral_sub (by norm_num) hg_cont ht_pos, hR_def, hΔ_def]
    have hp : (3 : ℝ) * t ^ (-((3 : ℝ) + 1)) = (3 / t) * (t ^ 3)⁻¹ := by
      have h4 : t ^ (-((3 : ℝ) + 1)) = (t ^ 4)⁻¹ := by
        rw [show -((3 : ℝ) + 1) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
          Real.rpow_natCast]
      rw [h4]; field_simp [ht_pos.ne']
    rw [hp, ← smul_smul]
    have hlin : -g (X t) + (3 / (3 + 1 : ℝ)) • g x₀ = -(1 / 4 : ℝ) • g x₀ - (g (X t) - g x₀) := by
      rw [show -(1 / 4 : ℝ) • g x₀ - (g (X t) - g x₀) =
        -g (X t) + ((-1 / 4 : ℝ) + 1) • g x₀ by rw [add_smul, one_smul, neg_div, neg_smul]; abel]
      norm_num
    rw [hlin]
  let q : ℝ := L * t ^ 2 / (12 * (1 - L * t ^ 2 / 12))
  have hden : 0 < 1 - L * t ^ 2 / 12 := by linarith
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg hL.le (sq_nonneg t)) (by linarith)
  have hq_le : q ≤ 4 / 71 := by
    dsimp [q]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hM := hsol.velSlopeSup_le_of_lt_two_mul_add_three (by norm_num) hL.le hg_lip
    (by linarith : L * t ^ 2 < 2 * (3 + 3))
  have hΔ_le : ‖Δ‖ ≤ (3 / 2 : ℝ) * q * ‖g x₀‖ := by
    have hd := norm_grad_sub_init_le_half_velSlopeSup hL.le hg_lip ht_pos hsol.init_pos
      (hsol.continuousOn_pos.mono Icc_subset_Ici_self)
      (hsol.continuousOn_vel.mono Icc_subset_Ici_self)
      (fun s hs ↦ hsol.hasDerivAt_pos hs.1) hbd
    calc ‖Δ‖ ≤ L * velSlopeSup X' t * t ^ 2 / 2 := by rwa [← hΔ_def] at hd
      _ ≤ L * (‖g x₀‖ / ((3 + 1) * (1 - L * t ^ 2 / (2 * (3 + 3))))) * t ^ 2 / 2 := by gcongr
      _ = (3 / 2 : ℝ) * q * ‖g x₀‖ := by
          dsimp [q]; norm_num; field_simp [hden.ne']; ring
  have hR_le : ‖R‖ ≤ q * t / 4 * ‖g x₀‖ := by
    rw [hR_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg ht_pos.le 3))]
    have hint := norm_integral_rpow_grad_sub_le_of_Icc (r := 3) (by norm_num) hL.le le_rfl
      ht_pos.le hg_lip hsol.init_pos (hsol.continuousOn_pos.mono Icc_subset_Ici_self)
      (hsol.continuousOn_vel.mono Icc_subset_Ici_self)
      (fun s hs ↦ hsol.hasDerivAt_pos hs.1) hbd
    have hp6 : t ^ ((3 : ℝ) + 3) = t ^ 6 := by
      rw [show (3 : ℝ) + 3 = (6 : ℕ) by norm_num, Real.rpow_natCast]
    calc (t ^ 3)⁻¹ * ‖∫ u in 0..t, u ^ (3 : ℝ) • (g (X u) - g x₀)‖
        ≤ (t ^ 3)⁻¹ * (L * velSlopeSup X' t * t ^ ((3 : ℝ) + 3) / (2 * (3 + 3))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = L * velSlopeSup X' t * t ^ 3 / 12 := by rw [hp6]; field_simp [ht_pos.ne']; ring
      _ ≤ L * (‖g x₀‖ / ((3 + 1) * (1 - L * t ^ 2 / (2 * (3 + 3))))) * t ^ 3 / 12 := by gcongr
      _ = q * t / 4 * ‖g x₀‖ := by
          dsimp [q]; norm_num; field_simp [hden.ne']
  have hexp : ⟪X' t, deriv X' t⟫ =
      t / 16 * ‖g x₀‖ ^ 2 + t / 4 * ⟪g x₀, Δ⟫ - 1 / 2 * ⟪g x₀, R⟫ +
        ⟪R, Δ⟫ - 3 / t * ‖R‖ ^ 2 := by
    rw [hvel, hacc, neg_smul, neg_smul]
    simp only [inner_sub_left, inner_sub_right, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm R (g x₀)]
    field_simp [ht_pos.ne']; ring
  have hcs1 : -(‖g x₀‖ * ‖Δ‖) ≤ ⟪g x₀, Δ⟫ := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have hcs2 : ⟪g x₀, R⟫ ≤ ‖g x₀‖ * ‖R‖ := real_inner_le_norm _ _
  have hcs3 : -(‖R‖ * ‖Δ‖) ≤ ⟪R, Δ⟫ := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h1 : -(3 / 8 * q * t * ‖g x₀‖ ^ 2) ≤ t / 4 * ⟪g x₀, Δ⟫ := by
    have ha := mul_le_mul_of_nonneg_left hcs1 (div_nonneg ht_pos.le (by norm_num) : 0 ≤ t / 4)
    have hb := mul_le_mul_of_nonneg_left hΔ_le
      (mul_nonneg (by positivity : 0 ≤ t / 4) (norm_nonneg (g x₀)))
    linarith [show t / 4 * ‖g x₀‖ * ((3 / 2 : ℝ) * q * ‖g x₀‖) = 3 / 8 * q * t * ‖g x₀‖ ^ 2 by ring,
      show t / 4 * -(‖g x₀‖ * ‖Δ‖) = -(t / 4 * ‖g x₀‖ * ‖Δ‖) by ring]
  have h2 : -(1 / 8 * q * t * ‖g x₀‖ ^ 2) ≤ -(1 / 2 * ⟪g x₀, R⟫) := by
    have ha := mul_le_mul_of_nonneg_left hR_le (norm_nonneg (g x₀))
    linarith [show ‖g x₀‖ * (q * t / 4 * ‖g x₀‖) = 1 / 4 * q * t * ‖g x₀‖ ^ 2 by ring]
  have h3 : -(3 / 8 * q ^ 2 * t * ‖g x₀‖ ^ 2) ≤ ⟪R, Δ⟫ := by
    have ha : ‖R‖ * ‖Δ‖ ≤ (q * t / 4 * ‖g x₀‖) * ((3 / 2 : ℝ) * q * ‖g x₀‖) :=
      mul_le_mul hR_le hΔ_le (norm_nonneg _) (by positivity)
    linarith [show (q * t / 4 * ‖g x₀‖) * ((3 / 2 : ℝ) * q * ‖g x₀‖) =
      3 / 8 * q ^ 2 * t * ‖g x₀‖ ^ 2 by ring]
  have h4 : 3 / t * ‖R‖ ^ 2 ≤ 3 / 16 * q ^ 2 * t * ‖g x₀‖ ^ 2 := by
    have hsq : ‖R‖ ^ 2 ≤ (q * t / 4 * ‖g x₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR_le 2
    have hm := mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) ht_pos.le : 0 ≤ 3 / t)
    refine hm.trans_eq ?_
    field_simp [ht_pos.ne']; ring
  have hg_pos : 0 < ‖g x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg₀)
  have hpoly : 0 < 1 / 16 - 1 / 2 * q - 9 / 16 * q ^ 2 := by nlinarith
  have hprod : 0 < (1 / 16 - 1 / 2 * q - 9 / 16 * q ^ 2) * (t * ‖g x₀‖ ^ 2) :=
    mul_pos hpoly (mul_pos ht_pos hg_pos)
  rw [hexp]
  linarith

/-- At a stationary initial point `g x₀ = 0`, the canonical `r = 3` velocity vanishes on `[0, ∞)`
and `speedRestartTime (singularDampedVel 3 g x₀) = 0`. -/
theorem speedRestartTime_eq_zero_of_grad_eq_zero [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} (hg₀ : g x₀ = 0) :
    (∀ t ≥ 0, singularDampedFlow 3 g x₀ t = x₀ ∧ singularDampedVel 3 g x₀ t = 0) ∧
      speedRestartTime (singularDampedVel 3 g x₀) = 0 := by
  have hconst : IsSingularDampedGradSol 3 g x₀ (fun _ ↦ x₀) (fun _ ↦ 0) :=
    ⟨rfl, rfl, continuousOn_const, continuousOn_const,
      fun t _ ↦ (hasDerivAt_const t x₀).hasDerivWithinAt,
      fun t _ ↦ ⟨differentiableAt_const 0, by simp [deriv_const, hg₀]⟩⟩
  have heq := eqOn_singularDampedFlow_of_isSingularDampedGradSol (by norm_num) hL hg_lip hconst
  have hpt : ∀ t ≥ 0, singularDampedFlow 3 g x₀ t = x₀ ∧ singularDampedVel 3 g x₀ t = 0 :=
    fun t ht ↦ ⟨(heq.1 ht).symm, (heq.2 ht).symm⟩
  refine ⟨hpt, ?_⟩
  have hempty : speedRestartSet (singularDampedVel 3 g x₀) = ∅ := by
    ext t
    simp only [speedRestartSet, mem_empty_iff_false, iff_false]
    rintro ⟨ht, hpos⟩
    have hmid : t / 2 ∈ Ioo 0 t := ⟨half_pos ht, half_lt_self ht⟩
    have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hL hg_lip x₀
    have hd := hsol.deriv_vel_eq_neg hmid.1
    rw [(hpt (t / 2) hmid.1.le).1, (hpt (t / 2) hmid.1.le).2, hg₀, smul_zero, sub_zero] at hd
    have h := hpos (t / 2) hmid
    rw [(hpt (t / 2) hmid.1.le).2, hd, inner_zero_left] at h
    exact lt_irrefl 0 h
  rw [speedRestartTime_def, hempty, Real.sSup_empty]

/-- Every active restart horizon `b ∈ speedRestartSet X'` satisfies
`b ≤ 4 * exp(speedUpperConst * L / μ) / (5 * √L)` whenever `x₀ ≠ xStar`. -/
theorem le_exp_of_mem_speedRestartSet [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {x₀ xStar : H} (hmin : IsMinOn f univ xStar)
    (hx₀ : x₀ ≠ xStar) {X X' : ℝ → H} (hsol : IsSingularDampedGradSol 3 g x₀ X X')
    {b : ℝ} (hb : b ∈ speedRestartSet X') :
    b ≤ 4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L) := by
  let t₀ : ℝ := 4 / (5 * Real.sqrt L)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hexp_ge1 : 1 ≤ Real.exp (speedUpperConst * L / μ) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num [speedUpperConst]) hL.le) hμ.le)
  rcases le_or_gt b t₀ with hle | hgt
  · calc b ≤ t₀ * 1 := by linarith
      _ ≤ t₀ * Real.exp (speedUpperConst * L / μ) := mul_le_mul_of_nonneg_left hexp_ge1 ht₀_pos.le
      _ = 4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L) := by dsimp [t₀]; ring
  · have hg₀_ne : g x₀ ≠ 0 :=
      (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin x₀).not.2 hx₀
    obtain ⟨hmono_v, _⟩ := monotoneOn_vel_sq_and_antitoneOn_obj hsm.hasFDerivAt hsol
      fun u hu ↦ (hb.2 u hu).le
    have hv_t₀_ge : t₀ / 5 * ‖g x₀‖ ≤ ‖X' t₀‖ :=
      (norm_vel_sub_quarter_grad_and_lower hL hsm.lipschitz hsol).2 t₀ ⟨ht₀_pos.le, le_rfl⟩
    have hv_pos : 0 < ‖X' t₀‖ :=
      lt_of_lt_of_le (mul_pos (div_pos ht₀_pos (by norm_num)) (norm_pos_iff.2 hg₀_ne)) hv_t₀_ge
    let Φ : ℝ → ℝ := fun u ↦ f (X u) + 3 * ‖X' t₀‖ ^ 2 * Real.log (u / t₀)
    have hΦ_cont : ContinuousOn Φ (Icc t₀ b) := by
      have hfX : ContinuousOn (fun u ↦ f (X u)) (Icc t₀ b) :=
        hsm.continuous.comp_continuousOn
          (hsol.continuousOn_pos.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₀_pos.le)))
      have hlog : ContinuousOn (fun u ↦ Real.log (u / t₀)) (Icc t₀ b) :=
        (continuousOn_id.div_const t₀).log fun u hu ↦ (div_pos (ht₀_pos.trans_le hu.1) ht₀_pos).ne'
      exact hfX.add (continuousOn_const.mul hlog)
    have hΦ_deriv : ∀ u ∈ Ioo t₀ b, HasDerivAt Φ
        (⟪g (X u), X' u⟫ + 3 * ‖X' t₀‖ ^ 2 / u) u := fun u hu ↦ by
      have hu_pos : 0 < u := ht₀_pos.trans hu.1
      have hd1 : HasDerivAt (fun s ↦ f (X s)) ⟪g (X u), X' u⟫ u := by
        simpa [Function.comp_def] using
          (hsm.hasFDerivAt (X u)).comp_hasDerivAt u (hsol.hasDerivAt_pos hu_pos)
      have hd_log : HasDerivAt (fun s ↦ Real.log (s / t₀)) (1 / u) u := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s / t₀) (1 / t₀) u := by
          simpa using (hasDerivAt_id' u).div_const t₀
        refine (hlin.log (div_pos hu_pos ht₀_pos).ne').congr_deriv ?_
        field_simp [hu_pos.ne', ht₀_pos.ne']
      refine (hd1.add (hd_log.const_mul (3 * ‖X' t₀‖ ^ 2))).congr_deriv ?_
      ring
    have hΦ_ant : AntitoneOn Φ (Icc t₀ b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ b) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        exact fun u hu ↦ (hΦ_deriv u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        have hu_pos : 0 < u := ht₀_pos.trans hu.1
        rw [(hΦ_deriv u hu).deriv]
        have heq := hsol.deriv_vel_eq_neg hu_pos
        have hgx : g (X u) = -(3 / u) • X' u - deriv X' u := by rw [heq]; abel
        have hin : ⟪g (X u), X' u⟫ = -(3 / u) * ‖X' u‖ ^ 2 - ⟪X' u, deriv X' u⟫ := by
          rw [hgx, inner_sub_left, neg_smul, inner_neg_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, real_inner_comm (deriv X' u) (X' u)]
          ring
        have hv_mono := hmono_v ⟨ht₀_pos.le, hgt.le⟩ ⟨hu_pos.le, hu.2.le⟩ hu.1.le
        have hpos_u := hb.2 u ⟨hu_pos, hu.2⟩
        have hdiv_le : 3 * ‖X' t₀‖ ^ 2 / u ≤ (3 / u) * ‖X' u‖ ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          exact mul_le_mul_of_nonneg_left hv_mono (by positivity)
        linarith
    have hle_Φ := hΦ_ant ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    dsimp [Φ] at hle_Φ
    rw [div_self ht₀_pos.ne', Real.log_one, mul_zero, add_zero] at hle_Φ
    have hf_t₀ : f (X t₀) ≤ f x₀ :=
      (antitoneOn_add_half_norm_vel_sq hsm.hasFDerivAt hsol).2 t₀ ht₀_pos.le
    have hf_b : f xStar ≤ f (X b) := hmin (mem_univ (X b))
    have hlog_ineq : 3 * ‖X' t₀‖ ^ 2 * Real.log (b / t₀) ≤ f x₀ - f xStar := by linarith
    have hv_sq : (16 / (625 * L)) * ‖g x₀‖ ^ 2 ≤ ‖X' t₀‖ ^ 2 := by
      have hsq : (t₀ / 5 * ‖g x₀‖) ^ 2 ≤ ‖X' t₀‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hv_t₀_ge 2
      have hlhs : (t₀ / 5 * ‖g x₀‖) ^ 2 = (16 / (625 * L)) * ‖g x₀‖ ^ 2 := by
        dsimp [t₀]; rw [mul_pow, div_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le]; ring
      rwa [hlhs] at hsq
    have hpl := two_mul_sub_min_le_norm_grad_sq hμ hf_sc hsm.hasFDerivAt xStar x₀
    have hgap_pos : 0 < f x₀ - f xStar :=
      lt_of_lt_of_le (mul_pos (half_pos hμ) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx₀))))
        (hf_sc.half_mul_norm_sub_sq_le_of_isMin hmin x₀)
    have h3v : (96 * μ / (625 * L)) * (f x₀ - f xStar) ≤ 3 * ‖X' t₀‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpl (div_nonneg (by norm_num) (by positivity) :
        0 ≤ 48 / (625 * L))
      have h2 := mul_le_mul_of_nonneg_left hv_sq (by norm_num : (0 : ℝ) ≤ 3)
      linarith [show 48 / (625 * L) * (2 * μ * (f x₀ - f xStar)) =
        (96 * μ / (625 * L)) * (f x₀ - f xStar) by ring,
        show 3 * ((16 / (625 * L)) * ‖g x₀‖ ^ 2) = 48 / (625 * L) * ‖g x₀‖ ^ 2 by ring]
    have hlog_le : Real.log (b / t₀) ≤ speedUpperConst * L / μ := by
      by_contra hgt_log
      push Not at hgt_log
      have hm1 := mul_lt_mul_of_pos_left hgt_log
        (mul_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hv_pos))
      have hm2 := mul_le_mul_of_nonneg_right h3v
        (div_nonneg (mul_nonneg (by rw [speedUpperConst_def]; norm_num) hL.le) hμ.le :
          0 ≤ speedUpperConst * L / μ)
      have hprod : (96 * μ / (625 * L)) * (f x₀ - f xStar) * (speedUpperConst * L / μ) =
          f x₀ - f xStar := by
        rw [speedUpperConst_def]; field_simp [hμ.ne', hL.ne']
      linarith
    have hexp_le : b / t₀ ≤ Real.exp (speedUpperConst * L / μ) := by
      rw [← Real.exp_log (div_pos (ht₀_pos.trans hgt) ht₀_pos)]
      exact Real.exp_le_exp.2 hlog_le
    calc b = (b / t₀) * t₀ := by field_simp [ht₀_pos.ne']
      _ ≤ Real.exp (speedUpperConst * L / μ) * t₀ :=
          mul_le_mul_of_nonneg_right hexp_le ht₀_pos.le
      _ = 4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L) := by dsimp [t₀]; ring

/-- Lower and upper bounds on `speedRestartTime X'`
(`4 / (5 * √L) ≤ T ≤ 4 * exp(C_tilde * L / μ) / (5 * √L)`) for `f ∈ S_{μ, L}` (`0 < μ`, `0 < L`)
and `x₀ ≠ xStar`. -/
theorem speedRestartTime_bounds [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {x₀ xStar : H} (hmin : IsMinOn f univ xStar)
    (hx₀ : x₀ ≠ xStar) {X X' : ℝ → H} (hsol : IsSingularDampedGradSol 3 g x₀ X X') :
    4 / (5 * Real.sqrt L) ≤ speedRestartTime X' ∧
      speedRestartTime X' ≤ 4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L) := by
  have hg₀_ne : g x₀ ≠ 0 := (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin x₀).not.2 hx₀
  let t₀ : ℝ := 4 / (5 * Real.sqrt L)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀_mem : t₀ ∈ speedRestartSet X' := ⟨ht₀_pos, fun u hu ↦
    inner_vel_deriv_vel_pos_of_le hL hsm.lipschitz hg₀_ne hsol ⟨hu.1, hu.2.le⟩⟩
  have hbdd : BddAbove (speedRestartSet X') :=
    ⟨4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L),
      fun b hb ↦ le_exp_of_mem_speedRestartSet hμ hL hf_sc hsm hmin hx₀ hsol hb⟩
  exact ⟨le_csSup hbdd ht₀_mem, csSup_le ⟨t₀, ht₀_mem⟩
    fun b hb ↦ le_exp_of_mem_speedRestartSet hμ hL hf_sc hsm hmin hx₀ hsol hb⟩

/-- Single-restart constant-factor suboptimality contraction (`x₀ ≠ xStar`):
`f(X(speedRestartTime X')) - f(xStar) ≤ (1 - speedDecayConst * μ / L) * (f(x₀) - f(xStar))`. -/
theorem sub_min_speedRestartTime_le [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {x₀ xStar : H} (hmin : IsMinOn f univ xStar)
    (hx₀ : x₀ ≠ xStar) {X X' : ℝ → H} (hsol : IsSingularDampedGradSol 3 g x₀ X X') :
    f (X (speedRestartTime X')) - f xStar ≤
      (1 - speedDecayConst * μ / L) * (f x₀ - f xStar) := by
  have hg₀_ne : g x₀ ≠ 0 := (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin x₀).not.2 hx₀
  let t₀ : ℝ := 4 / (5 * Real.sqrt L)
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  let Ψ : ℝ → ℝ := fun u ↦ f (X u) + 3 / 50 * u ^ 2 * ‖g x₀‖ ^ 2
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t₀) :=
    (hsm.continuous.comp_continuousOn (hsol.continuousOn_pos.mono Icc_subset_Ici_self)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const)
  have hΨ_deriv : ∀ u ∈ Ioo 0 t₀, HasDerivAt Ψ
      (⟪g (X u), X' u⟫ + 3 / 25 * u * ‖g x₀‖ ^ 2) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun s ↦ f (X s)) ⟪g (X u), X' u⟫ u := by
      simpa [Function.comp_def] using
        (hsm.hasFDerivAt (X u)).comp_hasDerivAt u (hsol.hasDerivAt_pos hu.1)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 3 / 50 * s ^ 2 * ‖g x₀‖ ^ 2)
        (3 / 25 * u * ‖g x₀‖ ^ 2) u := by
      refine (((hasDerivAt_pow 2 u).const_mul (3 / 50)).mul_const (‖g x₀‖ ^ 2)).congr_deriv ?_
      ring
    exact hd1.add hd2
  have hΨ_ant : AntitoneOn Ψ (Icc 0 t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hΨ_cont ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hΨ_deriv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hΨ_deriv u hu).deriv]
      have heq := hsol.deriv_vel_eq_neg hu.1
      have hgx : g (X u) = -(3 / u) • X' u - deriv X' u := by rw [heq]; abel
      have hin : ⟪g (X u), X' u⟫ = -(3 / u) * ‖X' u‖ ^ 2 - ⟪X' u, deriv X' u⟫ := by
        rw [hgx, inner_sub_left, neg_smul, inner_neg_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm (deriv X' u) (X' u)]
        ring
      have hpos_u := inner_vel_deriv_vel_pos_of_le hL hsm.lipschitz hg₀_ne hsol ⟨hu.1, hu.2.le⟩
      have hv_ge := (norm_vel_sub_quarter_grad_and_lower hL hsm.lipschitz hsol).2 u
        ⟨hu.1.le, hu.2.le⟩
      have hv_sq : (u / 5 * ‖g x₀‖) ^ 2 ≤ ‖X' u‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg hu.1.le (by norm_num)) (norm_nonneg _)) hv_ge 2
      have hmul := mul_le_mul_of_nonneg_left hv_sq (div_nonneg (by norm_num) hu.1.le : 0 ≤ 3 / u)
      have hlhs : (3 / u) * (u / 5 * ‖g x₀‖) ^ 2 = 3 / 25 * u * ‖g x₀‖ ^ 2 := by
        field_simp [hu.1.ne']; ring
      linarith
  have hΨ_le := hΨ_ant ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
  dsimp [Ψ] at hΨ_le
  rw [hsol.init_pos] at hΨ_le
  have ht₀_sq : 3 / 50 * t₀ ^ 2 = 24 / (625 * L) := by
    dsimp [t₀]; rw [div_pow, mul_pow, Real.sq_sqrt hL.le]; ring
  have hpl := two_mul_sub_min_le_norm_grad_sq hμ hf_sc hsm.hasFDerivAt xStar x₀
  have hft₀ : f (X t₀) - f xStar ≤ (1 - speedDecayConst * μ / L) * (f x₀ - f xStar) := by
    have hm := mul_le_mul_of_nonneg_left hpl (div_nonneg (by norm_num) (by positivity) :
      0 ≤ 24 / (625 * L))
    rw [ht₀_sq] at hΨ_le
    rw [speedDecayConst_def]
    linarith [show 24 / (625 * L) * (2 * μ * (f x₀ - f xStar)) =
      (48 / 625 * μ / L) * (f x₀ - f xStar) by ring]
  let T := speedRestartTime X'
  obtain ⟨ht₀_T, hT_ub⟩ := speedRestartTime_bounds hμ hL hf_sc hsm hmin hx₀ hsol
  suffices f (X T) ≤ f (X t₀) by linarith
  rcases ht₀_T.eq_or_lt with heq | hlt
  · dsimp [T, t₀]; rw [← heq]
  · have hbdd : BddAbove (speedRestartSet X') :=
      ⟨4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L),
        fun b hb ↦ le_exp_of_mem_speedRestartSet hμ hL hf_sc hsm hmin hx₀ hsol hb⟩
    have ht₀_mem : t₀ ∈ speedRestartSet X' := ⟨ht₀_pos, fun u hu ↦
      inner_vel_deriv_vel_pos_of_le hL hsm.lipschitz hg₀_ne hsol ⟨hu.1, hu.2.le⟩⟩
    have hs_le : ∀ s ∈ Ioo t₀ T, f (X s) ≤ f (X t₀) := fun s hs ↦ by
      obtain ⟨b, hb_mem, hsb⟩ := (lt_csSup_iff hbdd ⟨t₀, ht₀_mem⟩).1 hs.2
      have hant := (monotoneOn_vel_sq_and_antitoneOn_obj hsm.hasFDerivAt hsol
        fun u hu ↦ (hb_mem.2 u hu).le).2
      exact hant ⟨ht₀_pos.le, hs.1.le.trans hsb.le⟩ ⟨(ht₀_pos.trans hs.1).le, hsb.le⟩ hs.1.le
    let seq : ℕ → ℝ := fun n ↦ t₀ + ((n + 1 : ℝ) / (n + 2 : ℝ)) * (T - t₀)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo t₀ T := fun n ↦ by
      have hd_pos : 0 < T - t₀ := sub_pos.2 hlt
      have hfrac_pos : 0 < (n + 1 : ℝ) / (n + 2 : ℝ) := by positivity
      have hfrac_lt : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      refine ⟨by dsimp [seq]; linarith [mul_pos hfrac_pos hd_pos], ?_⟩
      dsimp [seq]
      nlinarith
    have hseq_tend : Tendsto seq atTop (𝓝 T) := by
      have hrat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at hsub
        refine hsub.congr' (Eventually.of_forall fun n ↦ ?_)
        have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
        field_simp [h2]; ring
      have hlin := (tendsto_const_nhds (x := t₀)).add (hrat.mul_const (T - t₀))
      simpa [seq] using hlin
    have hfX_cont_T : ContinuousAt (fun s ↦ f (X s)) T := by
      have hT_pos : 0 < T := ht₀_pos.trans hlt
      exact hsm.continuous.continuousAt.comp
        ((hsol.continuousOn_pos T hT_pos.le).continuousAt (Ici_mem_nhds hT_pos))
    exact le_of_tendsto (hfX_cont_T.tendsto.comp hseq_tend)
      (Eventually.of_forall fun n ↦ hs_le (seq n) (hseq_mem n))

end SingleEpochEstimates

section RestartedFlowConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonnegativity of `speedRestartDuration g x₀ m` and monotonicity of `speedRestartCumTime g x₀`
for `f ∈ S_{μ, L}` (`0 < μ`, `0 < L`). -/
theorem speedRestartDuration_nonneg_and_le [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar)
    (x₀ : H) (m : ℕ) :
    0 ≤ speedRestartDuration g x₀ m ∧
      speedRestartDuration g x₀ m ≤
        4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L) := by
  let xm := speedRestartState g x₀ m
  by_cases hxm : xm = xStar
  · have hg0 : g xm = 0 := hxm ▸ hsm.grad_eq_zero_of_isMin hmin
    have hz := (speedRestartTime_eq_zero_of_grad_eq_zero hL.le hsm.lipschitz hg0).2
    rw [speedRestartDuration_def, show speedRestartState g x₀ m = xm from rfl, hz]
    exact ⟨le_rfl, div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (Real.sqrt_nonneg L))⟩
  · have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
      hL.le hsm.lipschitz xm
    obtain ⟨hge, hle⟩ := speedRestartTime_bounds hμ hL hf_sc hsm hmin hxm hsol
    exact ⟨le_trans (by positivity) hge, hle⟩

private lemma absorb_speedRestartState [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L) {f : H → ℝ}
    {g : H → H} (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar)
    (x₀ : H) {j : ℕ} (hj : speedRestartState g x₀ j = xStar) {k : ℕ} (hjk : j ≤ k) :
    speedRestartState g x₀ k = xStar ∧ speedRestartDuration g x₀ k = 0 := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    have hg0 : g (speedRestartState g x₀ 0) = 0 := hj ▸ hsm.grad_eq_zero_of_isMin hmin
    exact ⟨hj, (speedRestartTime_eq_zero_of_grad_eq_zero hL hsm.lipschitz hg0).2⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · have hg0 : g (speedRestartState g x₀ (m + 1)) = 0 := hj ▸ hsm.grad_eq_zero_of_isMin hmin
      exact ⟨hj, (speedRestartTime_eq_zero_of_grad_eq_zero hL hsm.lipschitz hg0).2⟩
    · obtain ⟨hxm, hTm⟩ := ih (Nat.le_of_lt_succ hlt)
      have hsucc : speedRestartState g x₀ (m + 1) = xStar := by
        change singularDampedFlow 3 g (speedRestartState g x₀ m) (speedRestartDuration g x₀ m) =
          xStar
        rw [hTm, singularDampedFlow_zero, hxm]
      have hg0 : g (speedRestartState g x₀ (m + 1)) = 0 := hsucc ▸ hsm.grad_eq_zero_of_isMin hmin
      exact ⟨hsucc, (speedRestartTime_eq_zero_of_grad_eq_zero hL hsm.lipschitz hg0).2⟩

/-- Monotonicity of `speedRestartCumTime g x₀` for `f ∈ S_{μ, L}` (`0 < μ`, `0 < L`). -/
theorem monotone_speedRestartCumTime [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar) (x₀ : H) :
    Monotone (speedRestartCumTime g x₀) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [speedRestartCumTime_succ]
    linarith [(speedRestartDuration_nonneg_and_le hμ hL hf_sc hsm hmin x₀ ‹_›).1]

/-- On each active epoch `s ∈ [0, speedRestartDuration g x₀ m)`, the shifted trajectory
`s ↦ speedRestartedFlow g x₀ (speedRestartCumTime g x₀ m + s)` coincides with
`singularDampedFlow 3 g (speedRestartState g x₀ m) s`. -/
theorem speedRestartedFlow_epoch_eq [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar) (x₀ : H)
    (m : ℕ) {s : ℝ} (hs : s ∈ Ico 0 (speedRestartDuration g x₀ m)) :
    speedRestartedFlow g x₀ (speedRestartCumTime g x₀ m + s) =
      singularDampedFlow 3 g (speedRestartState g x₀ m) s := by
  have hdur_nn : ∀ j : ℕ, 0 ≤ speedRestartDuration g x₀ j :=
    fun j ↦ (speedRestartDuration_nonneg_and_le hμ hL hf_sc hsm hmin x₀ j).1
  have hτ_mono := monotone_speedRestartCumTime hμ hL hf_sc hsm hmin x₀
  have hτm_nn : 0 ≤ speedRestartCumTime g x₀ m := by simpa using hτ_mono (Nat.zero_le m)
  rcases (add_nonneg hτm_nn hs.1).eq_or_lt with hzero | hpos
  · have hs0 : s = 0 := le_antisymm (by linarith [hτm_nn]) hs.1
    have hτ0 : speedRestartCumTime g x₀ m = 0 := by linarith [hs.1]
    have hm0 : speedRestartState g x₀ m = x₀ := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rfl
      · have hT0 : speedRestartDuration g x₀ 0 = 0 := by
          have h1 := hτ_mono (Nat.succ_le_of_lt hm_pos)
          rw [speedRestartCumTime_succ, speedRestartCumTime_zero, zero_add] at h1
          linarith [hdur_nn 0]
        have hx0_star : speedRestartState g x₀ 0 = xStar := by
          change x₀ = xStar
          by_contra hne
          have hsol0 := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
            hL.le hsm.lipschitz x₀
          have hge := (speedRestartTime_bounds hμ hL hf_sc hsm hmin hne hsol0).1
          change 4 / (5 * Real.sqrt L) ≤ speedRestartDuration g x₀ 0 at hge
          linarith [show 0 < 4 / (5 * Real.sqrt L) by positivity]
        exact (absorb_speedRestartState hL.le hsm hmin x₀ hx0_star (Nat.zero_le m)).1.trans
          hx0_star.symm
    rw [← hzero, speedRestartedFlow_zero, hs0, singularDampedFlow_zero, hm0]
  · have hex : ∃ k : ℕ, speedRestartCumTime g x₀ m + s < speedRestartCumTime g x₀ (k + 1) :=
      ⟨m, by rw [speedRestartCumTime_succ]; linarith [hs.2]⟩
    rw [speedRestartedFlow_def]
    simp only [not_le.2 hpos, eq_true hex, ↓reduceIte]
    set S : Set ℕ := {k : ℕ | speedRestartCumTime g x₀ m + s < speedRestartCumTime g x₀ (k + 1)}
    set k := sInf S
    have hS_ne : S.Nonempty := let ⟨w, hw⟩ := hex; ⟨w, hw⟩
    have hlt_k : speedRestartCumTime g x₀ m + s < speedRestartCumTime g x₀ (k + 1) :=
      Nat.sInf_mem hS_ne
    have hkm : k ≤ m := Nat.sInf_le (by
      change speedRestartCumTime g x₀ m + s < speedRestartCumTime g x₀ (m + 1)
      rw [speedRestartCumTime_succ]; linarith [hs.2])
    have hmk : m ≤ k := by
      by_contra hlt_mk
      push Not at hlt_mk
      linarith [hτ_mono (Nat.succ_le_of_lt hlt_mk), hs.1]
    simp [k, S, le_antisymm hkm hmk]

/-- Value of `speedRestartedFlow g x₀` at every cumulative restart instant
`speedRestartCumTime g x₀ m`: `speedRestartedFlow g x₀ (speedRestartCumTime g x₀ m) =
speedRestartState g x₀ m`. -/
theorem speedRestartedFlow_cumTime [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar) (x₀ : H)
    (m : ℕ) :
    speedRestartedFlow g x₀ (speedRestartCumTime g x₀ m) = speedRestartState g x₀ m := by
  have hτ_mono := monotone_speedRestartCumTime hμ hL hf_sc hsm hmin x₀
  by_cases hxm : speedRestartState g x₀ m = xStar
  · have hgm0 : g (speedRestartState g x₀ m) = 0 := by
      rw [hxm]; exact hsm.grad_eq_zero_of_isMin hmin
    have hz : ∃ j : ℕ, g (speedRestartState g x₀ j) = 0 := ⟨m, hgm0⟩
    set Z : Set ℕ := {k : ℕ | g (speedRestartState g x₀ k) = 0}
    set m₀ := sInf Z
    have hZ_ne : Z.Nonempty := ⟨m, hgm0⟩
    have hm₀_le : m₀ ≤ m := Nat.sInf_le hgm0
    have hxm₀ : speedRestartState g x₀ m₀ = xStar :=
      (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin _).1 (Nat.sInf_mem hZ_ne)
    have hτ_const : ∀ k ≥ m₀, speedRestartCumTime g x₀ k = speedRestartCumTime g x₀ m₀ := by
      intro k hk
      induction hk with
      | refl => rfl
      | step hle ih =>
        rw [speedRestartCumTime_succ, ih,
          (absorb_speedRestartState hL.le hsm hmin x₀ hxm₀ hle).2, add_zero]
    rw [hxm, hτ_const m hm₀_le]
    rcases le_or_gt (speedRestartCumTime g x₀ m₀) 0 with hle0 | hgt0
    · have hτ0 : speedRestartCumTime g x₀ m₀ = 0 :=
        le_antisymm hle0 (by simpa using hτ_mono (Nat.zero_le m₀))
      have hm₀0 : m₀ = 0 := by
        by_contra hne
        have hm₀_pos := Nat.pos_of_ne_zero hne
        have h0_not : 0 ∉ Z := fun h0Z ↦ not_le_of_gt hm₀_pos (Nat.sInf_le h0Z)
        have hx₀_ne : x₀ ≠ xStar :=
          (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin x₀).not.1 h0_not
        have hge := (speedRestartTime_bounds hμ hL hf_sc hsm hmin hx₀_ne
          (isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
            hL.le hsm.lipschitz x₀)).1
        have h1 := hτ_mono (Nat.succ_le_of_lt hm₀_pos)
        rw [speedRestartCumTime_succ, speedRestartCumTime_zero, zero_add, hτ0] at h1
        change 4 / (5 * Real.sqrt L) ≤ speedRestartDuration g x₀ 0 at hge
        linarith [show 0 < 4 / (5 * Real.sqrt L) by positivity]
      rw [hτ0, speedRestartedFlow_zero]
      rw [hm₀0, speedRestartState_zero] at hxm₀
      exact hxm₀
    · have hno : ¬ ∃ k : ℕ, speedRestartCumTime g x₀ m₀ < speedRestartCumTime g x₀ (k + 1) := by
        rintro ⟨k, hk⟩
        rcases le_or_gt (k + 1) m₀ with hle | hgt
        · linarith [hτ_mono hle]
        · rw [hτ_const (k + 1) hgt.le] at hk; linarith
      rw [speedRestartedFlow_def]
      simp only [not_le.2 hgt0, eq_false hno, eq_true hz, ↓reduceIte]
      exact hxm₀
  · have hge := (speedRestartTime_bounds hμ hL hf_sc hsm hmin hxm
      (isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hL.le hsm.lipschitz _)).1
    have hTm_pos : 0 < speedRestartDuration g x₀ m := lt_of_lt_of_le (by positivity) hge
    have heq := speedRestartedFlow_epoch_eq hμ hL hf_sc hsm hmin x₀ m ⟨le_rfl, hTm_pos⟩
    simpa only [add_zero, singularDampedFlow_zero] using heq

/-- Continuity of `speedRestartedFlow g x₀` on `[0, ∞)` for `f ∈ S_{μ, L}` (`0 < μ`, `0 < L`). -/
theorem continuousOn_speedRestartedFlow [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar) (x₀ : H) :
    ContinuousOn (speedRestartedFlow g x₀) (Ici 0) := by
  have hτ_mono := monotone_speedRestartCumTime hμ hL hf_sc hsm hmin x₀
  have hpaste : ∀ N : ℕ,
      ContinuousOn (speedRestartedFlow g x₀) (Icc 0 (speedRestartCumTime g x₀ N)) := by
    intro N
    induction N with
    | zero =>
      rw [speedRestartCumTime_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hpiece : ContinuousOn (speedRestartedFlow g x₀)
          (Icc (speedRestartCumTime g x₀ m) (speedRestartCumTime g x₀ (m + 1))) := by
        have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
          hL.le hsm.lipschitz (speedRestartState g x₀ m)
        have hmodel : ContinuousOn
            (fun u ↦ singularDampedFlow 3 g (speedRestartState g x₀ m)
              (u - speedRestartCumTime g x₀ m))
            (Icc (speedRestartCumTime g x₀ m) (speedRestartCumTime g x₀ (m + 1))) :=
          hsol.continuousOn_pos.comp (continuousOn_id.sub continuousOn_const)
            fun u hu ↦ sub_nonneg.2 hu.1
        refine hmodel.congr fun u hu ↦ ?_
        rcases eq_or_lt_of_le hu.2 with rfl | hlt_u
        · dsimp only
          rw [speedRestartedFlow_cumTime hμ hL hf_sc hsm hmin x₀ (m + 1),
            speedRestartCumTime_succ, add_sub_cancel_left]
          rfl
        · have hs_mem : u - speedRestartCumTime g x₀ m ∈ Ico 0 (speedRestartDuration g x₀ m) := by
            refine ⟨sub_nonneg.2 hu.1, ?_⟩
            rw [speedRestartCumTime_succ] at hlt_u; linarith
          simpa only [add_sub_cancel] using
            speedRestartedFlow_epoch_eq hμ hL hf_sc hsm hmin x₀ m hs_mem
      have hunion : Icc 0 (speedRestartCumTime g x₀ (m + 1)) =
          Icc 0 (speedRestartCumTime g x₀ m) ∪
            Icc (speedRestartCumTime g x₀ m) (speedRestartCumTime g x₀ (m + 1)) :=
        (Icc_union_Icc_eq_Icc (by simpa using hτ_mono (Nat.zero_le m))
          (hτ_mono (Nat.le_succ m))).symm
      rw [hunion]
      exact ih.union_of_isClosed hpiece isClosed_Icc isClosed_Icc
  by_cases hall : ∀ j : ℕ, speedRestartState g x₀ j ≠ xStar
  · intro t ht
    let δ := 4 / (5 * Real.sqrt L)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let N := Nat.ceil ((t + 1) / δ) + 1
    have hN : t + 1 < speedRestartCumTime g x₀ N := by
      have hδ : ∀ j : ℕ, δ ≤ speedRestartDuration g x₀ j := fun j ↦
        (speedRestartTime_bounds hμ hL hf_sc hsm hmin (hall j)
          (isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
            hL.le hsm.lipschitz _)).1
      have hsum : (N : ℝ) * δ ≤ speedRestartCumTime g x₀ N := by
        rw [speedRestartCumTime_def]
        calc (N : ℝ) * δ = ∑ _j ∈ Finset.range N, δ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range N, speedRestartDuration g x₀ j :=
              Finset.sum_le_sum fun j _ ↦ hδ j
      have hc : t + 1 ≤ Nat.ceil ((t + 1) / δ) * δ := (div_le_iff₀ hδ_pos).1 (Nat.le_ceil _)
      dsimp [N] at hsum ⊢; push_cast at hsum ⊢; linarith
    exact (hpaste N t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (speedRestartCumTime g x₀ N), isOpen_Iio,
        mem_Iio.2 (by linarith), fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩)
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hgj₀ : g (speedRestartState g x₀ j₀) = 0 := by
      rw [hj₀]; exact hsm.grad_eq_zero_of_isMin hmin
    have hz : ∃ j : ℕ, g (speedRestartState g x₀ j) = 0 := ⟨j₀, hgj₀⟩
    set Z : Set ℕ := {k : ℕ | g (speedRestartState g x₀ k) = 0}
    set m₀ := sInf Z
    have hZ_ne : Z.Nonempty := ⟨j₀, hgj₀⟩
    have hxm₀ : speedRestartState g x₀ m₀ = xStar :=
      (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin _).1 (Nat.sInf_mem hZ_ne)
    have hτ_const : ∀ k ≥ m₀, speedRestartCumTime g x₀ k = speedRestartCumTime g x₀ m₀ := by
      intro k hk
      induction hk with
      | refl => rfl
      | step hle ih =>
        rw [speedRestartCumTime_succ, ih,
          (absorb_speedRestartState hL.le hsm hmin x₀ hxm₀ hle).2, add_zero]
    have htail : ContinuousOn (speedRestartedFlow g x₀) (Ici (speedRestartCumTime g x₀ m₀)) := by
      refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ xStar) _).congr
        fun u (hu : speedRestartCumTime g x₀ m₀ ≤ u) ↦ ?_
      rcases hu.eq_or_lt with rfl | hlt_u
      · rw [speedRestartedFlow_cumTime hμ hL hf_sc hsm hmin x₀ m₀, hxm₀]
      · have hu_pos : 0 < u := lt_of_le_of_lt (by simpa using hτ_mono (Nat.zero_le m₀)) hlt_u
        have hno : ¬ ∃ k : ℕ, u < speedRestartCumTime g x₀ (k + 1) := by
          rintro ⟨k, hk⟩
          rcases le_or_gt (k + 1) m₀ with hle | hgt
          · linarith [hτ_mono hle]
          · rw [hτ_const (k + 1) hgt.le] at hk; linarith
        rw [speedRestartedFlow_def]
        simp only [not_le.2 hu_pos, eq_false hno, eq_true hz, ↓reduceIte]
        exact hxm₀
    have hunion : Ici (0 : ℝ) =
        Icc 0 (speedRestartCumTime g x₀ m₀) ∪ Ici (speedRestartCumTime g x₀ m₀) := by
      ext u
      simp only [mem_Ici, mem_Icc, mem_union]
      have h0 : 0 ≤ speedRestartCumTime g x₀ m₀ := by simpa using hτ_mono (Nat.zero_le m₀)
      constructor
      · intro hu; rcases le_total u (speedRestartCumTime g x₀ m₀) with h1 | h1
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr h1
      · rintro (⟨hu, _⟩ | hu)
        · exact hu
        · exact h0.trans hu
    rw [hunion]
    exact (hpaste m₀).union_of_isClosed htail isClosed_Icc isClosed_Ici

/-- Global linear convergence of continuous-time speed restarting:
for any `f ∈ S_{μ, L}(H)` (`0 < μ ≤ L`) with global minimizer `xStar`, any `x₀ : H`, and `t ≥ 0`,
`f(speedRestartedFlow g x₀ t) - f(xStar) ≤
speedLinearPrefactor (L / μ) * L * ‖x₀ - xStar‖^2 / 2 *
exp(-speedLinearRate (L / μ) * t * √L)`. -/
theorem sub_min_speedRestartedFlow_le [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hsm : TauCeti.HasLipschitzGrad L f g) {xStar : H} (hmin : IsMinOn f univ xStar)
    (x₀ : H) {t : ℝ} (ht : 0 ≤ t) :
    f (speedRestartedFlow g x₀ t) - f xStar ≤
      speedLinearPrefactor (L / μ) * L * ‖x₀ - xStar‖ ^ 2 / 2 *
        Real.exp (-speedLinearRate (L / μ) * t * Real.sqrt L) := by
  have hL : 0 < L := hμ.trans_le hμL
  let q : ℝ := speedDecayConst * μ / L
  have hq_pos : 0 < q := by dsimp [q]; rw [speedDecayConst_def]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [speedDecayConst_def, div_lt_one hL]; linarith
  have hstep : ∀ j : ℕ,
      f (speedRestartState g x₀ (j + 1)) - f xStar ≤
        (1 - q) * (f (speedRestartState g x₀ j) - f xStar) := fun j ↦ by
    by_cases hxj : speedRestartState g x₀ j = xStar
    · obtain ⟨hx_next, _⟩ := absorb_speedRestartState hL.le hsm hmin x₀ hxj (Nat.le_succ j)
      rw [hxj, hx_next, sub_self, mul_zero]
    · exact sub_min_speedRestartTime_le hμ hL hf_sc hsm hmin hxj
        (isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hL.le hsm.lipschitz _)
  have hiter : ∀ k : ℕ,
      f (speedRestartState g x₀ k) - f xStar ≤ (1 - q) ^ k * (f x₀ - f xStar) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      calc f (speedRestartState g x₀ (j + 1)) - f xStar
          ≤ (1 - q) * (f (speedRestartState g x₀ j) - f xStar) := hstep j
        _ ≤ (1 - q) * ((1 - q) ^ j * (f x₀ - f xStar)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - q) ^ (j + 1) * (f x₀ - f xStar) := by rw [pow_succ', mul_assoc]
  have hf_state_ant : Antitone (fun k : ℕ ↦ f (speedRestartState g x₀ k)) := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    have hs := hstep j
    have hgap : 0 ≤ f (speedRestartState g x₀ j) - f xStar :=
      sub_nonneg.2 (hmin (mem_univ _))
    nlinarith
  let B : ℝ := 4 * Real.exp (speedUpperConst * L / μ) / (5 * Real.sqrt L)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let m : ℕ := Nat.floor (t / B)
  have hmB_le : (m : ℝ) * B ≤ t :=
    (le_div_iff₀ hB_pos).1 (Nat.floor_le (div_nonneg ht hB_pos.le))
  have hτ_mono := monotone_speedRestartCumTime hμ hL hf_sc hsm hmin x₀
  have hτm_le : speedRestartCumTime g x₀ m ≤ t := by
    have hsum : speedRestartCumTime g x₀ m ≤ (m : ℝ) * B := by
      rw [speedRestartCumTime_def]
      calc ∑ j ∈ Finset.range m, speedRestartDuration g x₀ j
          ≤ ∑ _j ∈ Finset.range m, B := Finset.sum_le_sum fun j _ ↦
              (speedRestartDuration_nonneg_and_le hμ hL hf_sc hsm hmin x₀ j).2
        _ = (m : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    exact hsum.trans hmB_le
  have hf_le_xm : f (speedRestartedFlow g x₀ t) ≤ f (speedRestartState g x₀ m) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hm0 : m = 0 := by simp [m]
      rw [hm0, speedRestartedFlow_zero, speedRestartState_zero]
    · by_cases hex : ∃ k : ℕ, t < speedRestartCumTime g x₀ (k + 1)
      · rw [speedRestartedFlow_def]
        simp only [not_le.2 ht_pos, eq_true hex, ↓reduceIte]
        set S : Set ℕ := {k : ℕ | t < speedRestartCumTime g x₀ (k + 1)}
        set k := sInf S
        have hS_ne : S.Nonempty := let ⟨w, hw⟩ := hex; ⟨w, hw⟩
        have hlt_k : t < speedRestartCumTime g x₀ (k + 1) := Nat.sInf_mem hS_ne
        have hmk : m ≤ k := by
          by_contra hlt_km
          push Not at hlt_km
          linarith [hτ_mono (Nat.succ_le_of_lt hlt_km)]
        have hτk_le : speedRestartCumTime g x₀ k ≤ t := by
          rcases Nat.eq_zero_or_pos k with h0 | hk_pos
          · rw [h0, speedRestartCumTime_zero]; exact ht_pos.le
          · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
            have hlt_succ : k' < k := hk' ▸ Nat.lt_succ_self k'
            have hnot : k' ∉ S := fun hk'S ↦ not_le_of_gt hlt_succ (Nat.sInf_le hk'S)
            exact le_of_not_gt (hk' ▸ hnot)
        have hsol_k := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
          hL.le hsm.lipschitz (speedRestartState g x₀ k)
        have hdec := (antitoneOn_add_half_norm_vel_sq hsm.hasFDerivAt hsol_k).2
          (t - speedRestartCumTime g x₀ k) (sub_nonneg.2 hτk_le)
        exact hdec.trans (hf_state_ant hmk)
      · have hz : ∃ j : ℕ, g (speedRestartState g x₀ j) = 0 := by
          by_contra hnoz
          push Not at hnoz
          have hall : ∀ j : ℕ, speedRestartState g x₀ j ≠ xStar := fun j ↦
            (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin _).not.1 (hnoz j)
          let δ := 4 / (5 * Real.sqrt L)
          have hδ_pos : 0 < δ := by dsimp [δ]; positivity
          let N := Nat.ceil (t / δ) + 1
          have hδ : ∀ j : ℕ, δ ≤ speedRestartDuration g x₀ j := fun j ↦
            (speedRestartTime_bounds hμ hL hf_sc hsm hmin (hall j)
              (isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
                hL.le hsm.lipschitz _)).1
          have hsum : (N : ℝ) * δ ≤ speedRestartCumTime g x₀ N := by
            rw [speedRestartCumTime_def]
            calc (N : ℝ) * δ = ∑ _j ∈ Finset.range N, δ := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Finset.range N, speedRestartDuration g x₀ j :=
                  Finset.sum_le_sum fun j _ ↦ hδ j
          have hc : t ≤ Nat.ceil (t / δ) * δ := (div_le_iff₀ hδ_pos).1 (Nat.le_ceil _)
          have hgt_N : t < speedRestartCumTime g x₀ (N + 1) := by
            have hle_succ := hτ_mono (Nat.le_succ N)
            dsimp [N] at hsum; push_cast at hsum; linarith
          exact hex ⟨N, hgt_N⟩
        rw [speedRestartedFlow_def]
        simp only [not_le.2 ht_pos, eq_false hex, eq_true hz, ↓reduceIte]
        set Z : Set ℕ := {k : ℕ | g (speedRestartState g x₀ k) = 0}
        have hZ_ne : Z.Nonempty := let ⟨w, hw⟩ := hz; ⟨w, hw⟩
        have hx_star : speedRestartState g x₀ (sInf Z) = xStar :=
          (grad_eq_zero_iff_eq_isMin hμ hf_sc hsm hmin _).1 (Nat.sInf_mem hZ_ne)
        rw [hx_star]
        exact hmin (mem_univ _)
  have hpow_exp : (1 - q) ^ m ≤
      speedLinearPrefactor (L / μ) * Real.exp (-speedLinearRate (L / μ) * t * Real.sqrt L) := by
    have h1q : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    have hp1 : (1 - q) ^ m ≤ (Real.exp (-q)) ^ m := pow_le_pow_left₀ (by linarith) h1q m
    rw [← Real.exp_nat_mul] at hp1
    have hfloor_gt : t / B - 1 < (m : ℝ) := Nat.sub_one_lt_floor (t / B)
    have hexp_arg : (m : ℝ) * (-q) ≤
        speedDecayConst / (L / μ) + (-speedLinearRate (L / μ) * t * Real.sqrt L) := by
      have hm_q := mul_lt_mul_of_pos_right hfloor_gt hq_pos
      have hq_eq : q = speedDecayConst / (L / μ) := by
        dsimp [q]; field_simp [hμ.ne', hL.ne']
      have hrate_eq : q * (t / B) = speedLinearRate (L / μ) * t * Real.sqrt L := by
        dsimp [q, B]
        rw [speedLinearRate_def,
          show -speedUpperConst * (L / μ) = -(speedUpperConst * L / μ) by ring, Real.exp_neg]
        have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
        have hexp_pos : 0 < Real.exp (speedUpperConst * L / μ) := Real.exp_pos _
        field_simp [hμ.ne', hL.ne', hsqrt_pos.ne', hexp_pos.ne']
      linarith
    calc (1 - q) ^ m ≤ Real.exp ((m : ℝ) * (-q)) := hp1
      _ ≤ Real.exp (speedDecayConst / (L / μ) + (-speedLinearRate (L / μ) * t * Real.sqrt L)) :=
          Real.exp_le_exp.2 hexp_arg
      _ = speedLinearPrefactor (L / μ) *
            Real.exp (-speedLinearRate (L / μ) * t * Real.sqrt L) := by
          rw [Real.exp_add, speedLinearPrefactor_def]
  have hquad_init := hsm.sub_le_half_mul_norm_sub_sq_of_isMin hmin x₀
  calc f (speedRestartedFlow g x₀ t) - f xStar
      ≤ f (speedRestartState g x₀ m) - f xStar := sub_le_sub_right hf_le_xm _
    _ ≤ (1 - q) ^ m * (f x₀ - f xStar) := hiter m
    _ ≤ (speedLinearPrefactor (L / μ) * Real.exp (-speedLinearRate (L / μ) * t * Real.sqrt L)) *
          (L / 2 * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul hpow_exp hquad_init (sub_nonneg.2 (hmin (mem_univ x₀)))
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = speedLinearPrefactor (L / μ) * L * ‖x₀ - xStar‖ ^ 2 / 2 *
          Real.exp (-speedLinearRate (L / μ) * t * Real.sqrt L) := by ring

/-- Concrete non-vacuity witness on any nontrivial complete real Hilbert space `H`: for
`f(x) = ‖x‖^2 / 2` (`μ = L = 1`, `g = id`) and nonzero `x₀ : H`, `speedRestartTime` lies in
`[4 / 5, 4 * exp(speedUpperConst) / 5]` and `speedRestartedFlow` achieves global exponential
decay on `[0, ∞)`. -/
theorem exists_nontrivial_speedRestartedFlow_witness [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (x₀ : H),
      x₀ ≠ 0 ∧ StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
        4 / 5 ≤ speedRestartDuration g x₀ 0 ∧
        ∀ t ≥ 0, f (speedRestartedFlow g x₀ t) - f 0 ≤
          speedLinearPrefactor 1 * ‖x₀‖ ^ 2 / 2 * Real.exp (-speedLinearRate 1 * t) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : H → H := id
  have hsm : TauCeti.HasLipschitzGrad 1 f g := TauCeti.hasLipschitzGrad_half_norm_sq
  have hsc : StrongConvexOn univ 1 f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    have hpar : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      have ha2 : a ^ 2 + a * b = a * (a + b) := by ring
      have hb2 : b ^ 2 + a * b = b * (a + b) := by ring
      calc (a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫)) + (b * ‖y‖) ^ 2 +
            a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2)
          = (a ^ 2 + a * b) * ‖x‖ ^ 2 + (b ^ 2 + a * b) * ‖y‖ ^ 2 := by ring
        _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by rw [ha2, hb2, hab, mul_one, mul_one]
    linarith
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change ‖(0 : H)‖ ^ 2 / 2 ≤ ‖x‖ ^ 2 / 2
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
    positivity
  refine ⟨f, g, x₀, hx₀, hsc, hsm, hmin, ?_, fun t ht ↦ ?_⟩
  · have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num)
      hsm.nonneg hsm.lipschitz x₀
    have hge := (speedRestartTime_bounds zero_lt_one zero_lt_one hsc hsm hmin hx₀ hsol).1
    simpa [speedRestartDuration, Real.sqrt_one] using hge
  · have h := sub_min_speedRestartedFlow_le zero_lt_one le_rfl hsc hsm hmin x₀ ht
    simpa [div_one, sub_zero, one_mul, mul_one, Real.sqrt_one] using h

end RestartedFlowConvergence

end Optimization

end
