/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Singular Damped Gradient Equations: Integral Identities, Slope Bounds, and Uniqueness

This module develops the solution predicate, weighted Volterra integral representations, exact
initial curvature asymptotics, velocity-slope supremum estimates, smoothed first-order vector
fields, global uniqueness, and symmetry group for the singular second-order damped equation
$$\ddot{X}(t) + \frac{r}{t}\dot{X}(t) + g(X(t)) = 0 \quad (t > 0), \qquad
  X(0) = x_0,\quad \dot{X}(0) = 0.$$

## Main declarations

* `Optimization.IsSingularDampedGradSol`: global `C^1([0, ∞))` solution predicate with
  differentiable velocity on `(0, ∞)` (yielding `C^2((0, ∞))` when `g` is continuous),
  weighted integral equations (`rpow_smul_vel_eq_neg_integral`, `vel_eq_sub_integral_sub`,
  `deriv_vel_eq_integral_sub`), and `t → 0⁺` curvature/displacement limits
  (`tendsto_deriv_vel_nhdsGT_zero`, `tendsto_inv_sq_smul_sub_init_nhdsGT_zero`).
* `Optimization.velSlopeSup`: velocity-slope supremum `M(t) = sup_{u ∈ (0, t]} ‖X'(u)‖ / u`,
  short-time slope estimates (`velSlopeSup_le_of_lt_two_mul_add_three`, `velSlopeSup_le_of_three`),
  and contraction uniqueness (`velSlopeSup_sub_le_mul`, `eqOn_Ici_of_isSingularDampedGradSol`).
* `Optimization.smoothedDampedField`, `Optimization.smoothedDampedFlow`,
  `Optimization.smoothedDampedVel`: globally Lipschitz smoothed trajectories `X_δ`.
* `Optimization.IsSingularDampedGradSol.comp_div_const`,
  `Optimization.scaleInvariant_damping_iff`,
  `Optimization.IsSingularDampedGradSol.map_linearIsometryEquiv`,
  `Optimization.isSingularDampedGradSol_const`: time-scaling invariance, characterization of
  `c / t` as the unique scale-invariant damping schedule, orthogonal equivariance, and parabolic
  constant-force solutions.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology

namespace Optimization

/-! ### 1. Solution Predicate, Weighted Integral Identities, and Initial Asymptotics -/

section SolutionPredicate

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Global solution predicate `(X, X')` for the singular damped evolution equation
`X''(t) + (r / t) • X'(t) + g(X(t)) = 0` (`t > 0`) with `X(0) = x₀` and `X'(0) = 0`, requiring
`X` to be `C^1` on `[0, ∞)` with velocity `X'` differentiable on `(0, ∞)`. When `g` is continuous,
`C^2((0, ∞); H)` regularity follows from `IsSingularDampedGradSol.continuousOn_deriv_vel`. -/
@[expose]
def IsSingularDampedGradSol (r : ℝ) (g : H → H) (x₀ : H) (X X' : ℝ → H) : Prop :=
  X 0 = x₀ ∧ X' 0 = 0 ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn X' (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (X' t) (Ici 0) t) ∧
    ∀ t : ℝ, 0 < t → DifferentiableAt ℝ X' t ∧ deriv X' t + (r / t) • X' t + g (X t) = 0

/-- Defining formula for `Optimization.IsSingularDampedGradSol`. -/
theorem isSingularDampedGradSol_def (r : ℝ) (g : H → H) (x₀ : H) (X X' : ℝ → H) :
    IsSingularDampedGradSol r g x₀ X X' =
      (X 0 = x₀ ∧ X' 0 = 0 ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn X' (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (X' t) (Ici 0) t) ∧
        ∀ t : ℝ, 0 < t → DifferentiableAt ℝ X' t ∧ deriv X' t + (r / t) • X' t + g (X t) = 0) :=
  rfl

/-- Unfolding characterization for `Optimization.IsSingularDampedGradSol`. -/
theorem isSingularDampedGradSol_iff {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H} :
    IsSingularDampedGradSol r g x₀ X X' ↔
      X 0 = x₀ ∧ X' 0 = 0 ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn X' (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (X' t) (Ici 0) t) ∧
        ∀ t : ℝ, 0 < t → DifferentiableAt ℝ X' t ∧ deriv X' t + (r / t) • X' t + g (X t) = 0 :=
  Iff.rfl

namespace IsSingularDampedGradSol

/-- Initial position `X 0 = x₀`. -/
theorem init_pos {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') : X 0 = x₀ := h.1

/-- Vanishing initial velocity `X' 0 = 0`. -/
theorem init_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') : X' 0 = 0 := h.2.1

/-- Continuity of `X` on `[0, ∞)`. -/
theorem continuousOn_pos {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') : ContinuousOn X (Ici 0) := h.2.2.1

/-- Continuity of `X'` on `[0, ∞)`. -/
theorem continuousOn_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') : ContinuousOn X' (Ici 0) := h.2.2.2.1

/-- Right-sided derivative `HasDerivWithinAt X (X' t) (Ici 0) t` for `t ≥ 0`. -/
theorem hasDerivWithinAt_pos {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (X' t) (Ici 0) t := h.2.2.2.2.1 t ht

/-- Interior derivative `HasDerivAt X (X' t) t` for `t > 0`. -/
theorem hasDerivAt_pos {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    HasDerivAt X (X' t) t :=
  (h.hasDerivWithinAt_pos ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Pointwise derivative `deriv X t = X' t` for `t > 0`. -/
theorem deriv_pos {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    deriv X t = X' t := (h.hasDerivAt_pos ht).deriv

/-- Differentiability of `X'` at every `t > 0`. -/
theorem differentiableAt_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ X' t := (h.2.2.2.2.2 t ht).1

/-- Singular damped second-order ODE identity for `t > 0`. -/
theorem ode_eq {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    deriv X' t + (r / t) • X' t + g (X t) = 0 := (h.2.2.2.2.2 t ht).2

/-- Explicit expression for `deriv X' t` at `t > 0`. -/
theorem deriv_vel_eq_neg {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    deriv X' t = -(r / t) • X' t - g (X t) := by
  have hode := h.ode_eq ht
  calc deriv X' t = (deriv X' t + (r / t) • X' t + g (X t)) - (r / t) • X' t - g (X t) := by
        abel
    _ = -(r / t) • X' t - g (X t) := by rw [hode, zero_sub, neg_smul]

/-- Explicit `HasDerivAt` for the velocity `X'` at `t > 0`. -/
theorem hasDerivAt_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    HasDerivAt X' (-(r / t) • X' t - g (X t)) t := by
  rw [← h.deriv_vel_eq_neg ht]
  exact (h.differentiableAt_vel ht).hasDerivAt

/-- Continuity of `deriv X'` on `(0, ∞)` whenever `g` is continuous. -/
theorem continuousOn_deriv_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') (hg : Continuous g) :
    ContinuousOn (deriv X') (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun t ht ↦ h.deriv_vel_eq_neg ht)
  have hdiv : ContinuousOn (fun t : ℝ ↦ -(r / t)) (Ioi 0) :=
    (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht).neg
  exact (hdiv.smul (h.continuousOn_vel.mono Ioi_subset_Ici_self)).sub
    (hg.comp_continuousOn (h.continuousOn_pos.mono Ioi_subset_Ici_self))

/-- Integrating factor derivative `(t^r • X'(t))' = -t^r • g(X(t))` on `(0, ∞)`. -/
theorem hasDerivAt_rpow_smul_vel {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ r • X' u) (-(t ^ r • g (X t))) t := by
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine (hrpow.smul (h.hasDerivAt_vel ht)).congr_deriv ?_
  have hpow : t ^ r * -(r / t) = -(r * t ^ (r - 1)) := by
    rw [Real.rpow_sub ht, Real.rpow_one]
    ring
  rw [smul_sub, smul_smul, hpow, neg_smul]
  abel

/-- Fundamental theorem of calculus for `X`: `X t - x₀ = ∫ u in 0..t, X' u` for `t ≥ 0`
in a complete space. -/
theorem sub_init_eq_integral [CompleteSpace H] {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    X t - x₀ = ∫ u in 0..t, X' u := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [h.init_pos]
  · rw [← h.init_pos]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      (h.continuousOn_pos.mono Icc_subset_Ici_self)
      (fun _ hu ↦ h.hasDerivAt_pos hu.1)
      ((h.continuousOn_vel.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le)).symm

/-- Equivalent weighted integral equation `t^r • X'(t) = -∫_0^t u^r • g(X(u)) du` for `r > 0`
and `t ≥ 0`. -/
theorem rpow_smul_vel_eq_neg_integral [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    t ^ r • X' t = -∫ u in 0..t, u ^ r • g (X u) := by
  let Φ : ℝ → H := fun u ↦ u ^ r • X' u
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hr.ne', h.init_vel]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [Φ] using hΦ0
  · have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
        (h.continuousOn_vel.mono Icc_subset_Ici_self)
    have hint_cont : ContinuousOn (fun u : ℝ ↦ -(u ^ r • g (X u))) (Icc 0 t) :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
        (hg.comp_continuousOn (h.continuousOn_pos.mono Icc_subset_Ici_self))).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hΦ_cont
      (fun _ hu ↦ h.hasDerivAt_rpow_smul_vel hu.1)
      (hint_cont.intervalIntegrable_of_Icc ht_pos.le)
    rw [hΦ0, sub_zero, intervalIntegral.integral_neg] at hftc
    exact hftc.symm

/-- Integral decomposition
`t^r • X'(t) = -(t^{r+1}/(r+1)) • g(x₀) - ∫_0^t u^r • (g(X(u)) - g(x₀))`. -/
theorem rpow_smul_vel_eq_sub_integral_sub [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    t ^ r • X' t =
      -(t ^ (r + 1) / (r + 1)) • g x₀ - ∫ u in 0..t, u ^ r • (g (X u) - g x₀) := by
  rw [h.rpow_smul_vel_eq_neg_integral hr hg ht]
  have hrp : ContinuousOn (fun u : ℝ ↦ u ^ r) (uIcc 0 t) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ r • g (X u)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
      (hg.comp_continuousOn (h.continuousOn_pos.mono Icc_subset_Ici_self))
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ r • g x₀) volume 0 t :=
    (hrp.smul continuousOn_const).intervalIntegrable
  have hsub : (∫ u in 0..t, u ^ r • (g (X u) - g x₀)) =
      (∫ u in 0..t, u ^ r • g (X u)) - ∫ u in 0..t, u ^ r • g x₀ := by
    simp only [smul_sub]
    exact intervalIntegral.integral_sub hint1 hint2
  have hconst : (∫ u in 0..t, u ^ r • g x₀) = (t ^ (r + 1) / (r + 1)) • g x₀ := by
    rw [intervalIntegral.integral_smul_const, integral_rpow (Or.inl (by linarith : -1 < r)),
      Real.zero_rpow (by linarith), sub_zero]
  rw [hsub, hconst, neg_smul]
  abel

/-- Explicit velocity representation
`X'(t) = -(t/(r+1)) • g(x₀) - t^{-r} • ∫_0^t u^r(g(X(u))-g(x₀))`
for `t > 0`. -/
theorem vel_eq_sub_integral_sub [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    X' t = -(t / (r + 1)) • g x₀ - t ^ (-r) • ∫ u in 0..t, u ^ r • (g (X u) - g x₀) := by
  have hid := congrArg (t ^ (-r) • ·) (h.rpow_smul_vel_eq_sub_integral_sub hr hg ht.le)
  change t ^ (-r) • (t ^ r • X' t) =
    t ^ (-r) • (-(t ^ (r + 1) / (r + 1)) • g x₀ - ∫ u in 0..t, u ^ r • (g (X u) - g x₀)) at hid
  have hcancel : t ^ (-r) * t ^ r = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hpow1 : t ^ (-r) * -(t ^ (r + 1) / (r + 1)) = -(t / (r + 1)) := by
    have hmul : t ^ (-r) * t ^ (r + 1) = t := by
      rw [← Real.rpow_add ht, show -r + (r + 1) = 1 by ring, Real.rpow_one]
    calc t ^ (-r) * -(t ^ (r + 1) / (r + 1))
        = -(t ^ (-r) * t ^ (r + 1)) / (r + 1) := by ring
      _ = -(t / (r + 1)) := by rw [hmul]; ring
  rw [smul_smul, hcancel, one_smul, smul_sub, smul_smul, hpow1] at hid
  exact hid

/-- Explicit acceleration representation for `t > 0`:
`X''(t) = -g(X(t)) + (r/(r+1)) • g(x₀) + (r * t^{-(r+1)}) • ∫_0^t u^r(g(X(u)) - g(x₀)) du`. -/
theorem deriv_vel_eq_integral_sub [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    deriv X' t = -g (X t) + (r / (r + 1)) • g x₀ +
      (r * t ^ (-(r + 1))) • ∫ u in 0..t, u ^ r • (g (X u) - g x₀) := by
  rw [h.deriv_vel_eq_neg ht, h.vel_eq_sub_integral_sub hr hg ht]
  have hc1 : -(r / t) * -(t / (r + 1)) = r / (r + 1) := by field_simp [ht.ne']
  have hc2 : -(r / t) * t ^ (-r) = -(r * t ^ (-(r + 1))) := by
    have htp : t⁻¹ * t ^ (-r) = t ^ (-(r + 1)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
      congr 1; ring
    calc -(r / t) * t ^ (-r) = -(r * (t⁻¹ * t ^ (-r))) := by ring
      _ = -(r * t ^ (-(r + 1))) := by rw [htp]
  rw [smul_sub, smul_smul, hc1, smul_smul, hc2, neg_smul, sub_neg_eq_add]
  abel

private lemma tendsto_scaled_residual_integral_zero {r : ℝ} (hr : 0 < r)
    {g : H → H} (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') :
    Tendsto (fun t : ℝ ↦ t ^ (-(r + 1)) • ∫ u in 0..t, u ^ r • (g (X u) - g x₀))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousWithinAt (fun u ↦ ‖g (X u) - g x₀‖) (Ici 0) 0 :=
    ((hg.continuousAt.comp_continuousWithinAt (h.continuousOn_pos 0 (le_rfl : (0 : ℝ) ∈ Ici 0))
      ).sub continuousWithinAt_const).norm
  have hlim : Tendsto (fun u ↦ ‖g (X u) - g x₀‖) (𝓝[≥] 0) (𝓝 0) := by
    simpa [h.init_pos] using hcont.tendsto
  have hev := hlim.eventually (gt_mem_nhds (mul_pos (half_pos hε) (by linarith : 0 < r + 1)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hbd⟩ := hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht_dist ht_pos ↦ ?_⟩
  change 0 < t at ht_pos
  rw [Real.dist_0_eq_abs, abs_of_pos ht_pos] at ht_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  have hint_norm : ‖∫ u in 0..t, u ^ r • (g (X u) - g x₀)‖ ≤
      ∫ u in 0..t, u ^ r * (ε / 2 * (r + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
      (Eventually.of_forall fun u hu ↦ ?_)
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).intervalIntegrable).mul_const _)
    have hu0 : 0 ≤ u := hu.1.le
    have hudist : dist u 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg hu0]
      exact hu.2.trans_lt ht_dist
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
    exact mul_le_mul_of_nonneg_left (hbd hudist hu0).le (Real.rpow_nonneg hu0 _)
  have heval : (∫ u in 0..t, u ^ r * (ε / 2 * (r + 1))) = t ^ (r + 1) * (ε / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r)),
      Real.zero_rpow (by linarith), sub_zero]
    field_simp [show r + 1 ≠ 0 by linarith]
  have hprod : t ^ (-(r + 1)) * (t ^ (r + 1) * (ε / 2)) = ε / 2 := by
    rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc t ^ (-(r + 1)) * ‖∫ u in 0..t, u ^ r • (g (X u) - g x₀)‖
      ≤ t ^ (-(r + 1)) * (t ^ (r + 1) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans_eq heval) (Real.rpow_nonneg ht_pos.le _)
    _ = ε / 2 := hprod
    _ < ε := half_lt_self hε

/-- Exact initial curvature limit `lim_{t → 0⁺} X''(t) = -(1 / (r + 1)) • g(x₀)` for every solution
of the singular damped equation (`-(1 / 4) • g(x₀)` when `r = 3`). -/
theorem tendsto_deriv_vel_nhdsGT_zero [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') :
    Tendsto (deriv X') (𝓝[>] 0) (𝓝 (-(1 / (r + 1)) • g x₀)) := by
  have hgX : Tendsto (fun t ↦ -g (X t) + (r / (r + 1)) • g x₀) (𝓝[>] 0)
      (𝓝 (-g x₀ + (r / (r + 1)) • g x₀)) := by
    have hcont : ContinuousWithinAt (fun t ↦ g (X t)) (Ici 0) 0 :=
      hg.continuousAt.comp_continuousWithinAt (h.continuousOn_pos 0 (le_rfl : (0 : ℝ) ∈ Ici 0))
    have h1 : Tendsto (fun t ↦ g (X t)) (𝓝[>] 0) (𝓝 (g x₀)) := by
      simpa only [h.init_pos] using (hcont.mono Ioi_subset_Ici_self).tendsto
    exact h1.neg.add tendsto_const_nhds
  have hrem := (tendsto_scaled_residual_integral_zero hr hg h).const_smul r
  rw [smul_zero] at hrem
  have hsum := hgX.add hrem
  have htarget : -g x₀ + (r / (r + 1)) • g x₀ + 0 = -(1 / (r + 1)) • g x₀ := by
    rw [add_zero, show -g x₀ = (-1 : ℝ) • g x₀ by simp, ← add_smul]
    congr 1
    field_simp [show r + 1 ≠ 0 by linarith]
    ring
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h.deriv_vel_eq_integral_sub hr hg ht, smul_smul]

/-- Exact initial velocity-slope limit `lim_{t → 0⁺} t⁻¹ • X'(t) = -(1 / (r + 1)) • g(x₀)`. -/
theorem tendsto_inv_smul_vel_nhdsGT_zero [CompleteSpace H] {r : ℝ} (hr : 0 < r) {g : H → H}
    (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') :
    Tendsto (fun t : ℝ ↦ t⁻¹ • X' t) (𝓝[>] 0) (𝓝 (-(1 / (r + 1)) • g x₀)) := by
  have hrem := tendsto_scaled_residual_integral_zero hr hg h
  have hlim : Tendsto (fun t : ℝ ↦ -(1 / (r + 1)) • g x₀ -
      t ^ (-(r + 1)) • ∫ u in 0..t, u ^ r • (g (X u) - g x₀))
      (𝓝[>] 0) (𝓝 (-(1 / (r + 1)) • g x₀)) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [h.vel_eq_sub_integral_sub hr hg ht, smul_sub, smul_smul, smul_smul]
  have hc1 : t⁻¹ * -(t / (r + 1)) = -(1 / (r + 1)) := by field_simp [ht.ne']
  have hc2 : t⁻¹ * t ^ (-r) = t ^ (-(r + 1)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  rw [hc1, hc2]

/-- Exact initial quadratic displacement limit
`lim_{t → 0⁺} t⁻² • (X(t) - x₀) = -(1 / (2 * (r + 1))) • g(x₀)`
(`-(1 / 8) • g(x₀)` when `r = 3`). -/
theorem tendsto_inv_sq_smul_sub_init_nhdsGT_zero [CompleteSpace H] {r : ℝ} (hr : 0 < r)
    {g : H → H} (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (X t - x₀)) (𝓝[>] 0)
      (𝓝 (-(1 / (2 * (r + 1))) • g x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv := h.tendsto_inv_smul_vel_nhdsGT_zero hr hg
  rw [Metric.tendsto_nhds] at hv
  have hev := hv ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
  obtain ⟨δ, hδ, hbd⟩ := hev
  refine ⟨δ, hδ, fun t ht_dist ht_pos ↦ ?_⟩
  change 0 < t at ht_pos
  rw [Real.dist_0_eq_abs, abs_of_pos ht_pos] at ht_dist
  let v₀ : H := -(1 / (r + 1)) • g x₀
  have htarget : -(1 / (2 * (r + 1))) • g x₀ = (t ^ 2)⁻¹ • ∫ u in 0..t, u • v₀ := by
    rw [intervalIntegral.integral_smul_const, integral_id, smul_smul, smul_smul]
    congr 1
    field_simp [ht_pos.ne', show r + 1 ≠ 0 by linarith]
    ring
  rw [dist_eq_norm, h.sub_init_eq_integral ht_pos.le, htarget, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg t))]
  have hint_sub : (∫ u in 0..t, X' u) - (∫ u in 0..t, u • v₀) =
      ∫ u in 0..t, (X' u - u • v₀) :=
    (intervalIntegral.integral_sub
      ((h.continuousOn_vel.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le)
      ((continuous_id.smul continuous_const).intervalIntegrable 0 t)).symm
  rw [hint_sub]
  have hnorm : ‖∫ u in 0..t, (X' u - u • v₀)‖ ≤ ∫ u in 0..t, u * ε := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
      (Eventually.of_forall fun u hu ↦ ?_)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
    have hudist : dist u 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hu.1]
      exact hu.2.trans_lt ht_dist
    have hstep := hbd hudist hu.1
    rw [dist_eq_norm] at hstep
    have heq : X' u - u • v₀ = u • (u⁻¹ • X' u - v₀) := by
      have hu1 : u • (u⁻¹ • X' u) = X' u := by rw [smul_smul, mul_inv_cancel₀ hu.1.ne', one_smul]
      rw [smul_sub, hu1]
    rw [heq, norm_smul, Real.norm_of_nonneg hu.1.le]
    exact mul_le_mul_of_nonneg_left hstep.le hu.1.le
  have heval : (∫ u in 0..t, u * ε) = t ^ 2 / 2 * ε := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  calc (t ^ 2)⁻¹ * ‖∫ u in 0..t, (X' u - u • v₀)‖
      ≤ (t ^ 2)⁻¹ * (t ^ 2 / 2 * ε) :=
        mul_le_mul_of_nonneg_left (hnorm.trans_eq heval) (inv_nonneg.2 (sq_nonneg t))
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

end IsSingularDampedGradSol

end SolutionPredicate

/-! ### 2. Velocity-Slope Supremum `M(t)` and Local Estimates -/

section VelocitySlope

section NormedGroupOnly

variable {H : Type*} [NormedAddCommGroup H]

/-- Continuity of an operator satisfying `‖g x - g y‖ ≤ L * ‖x - y‖` with `0 ≤ L`. -/
theorem continuous_of_lipschitz_bound {E : Type*} [NormedAddCommGroup E] {g : H → E} {L : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hg_lip x y).continuous

/-- Supremum `M(t) = sup_{u ∈ (0, t]} ‖X'(u)‖ / u` measuring the maximal velocity-to-time ratio
over `(0, t]`. -/
@[expose]
def velSlopeSup (X' : ℝ → H) (t : ℝ) : ℝ :=
  sSup ((fun u : ℝ ↦ ‖X' u‖ / u) '' Ioc 0 t)

/-- Defining formula for `Optimization.velSlopeSup`. -/
theorem velSlopeSup_def (X' : ℝ → H) (t : ℝ) :
    velSlopeSup X' t = sSup ((fun u : ℝ ↦ ‖X' u‖ / u) '' Ioc 0 t) := rfl

/-- For `t ≤ 0`, the interval `(0, t]` is empty so `velSlopeSup X' t = 0`. -/
@[simp]
theorem velSlopeSup_of_nonpos (X' : ℝ → H) {t : ℝ} (ht : t ≤ 0) :
    velSlopeSup X' t = 0 := by
  rw [velSlopeSup_def, Ioc_eq_empty (not_lt.2 ht), image_empty, Real.sSup_empty]

/-- If `‖X'(u)‖ ≤ C * u` on `(0, t]`, then the velocity-slope image set on `(0, t]` is bounded
above by `C`. -/
theorem bddAbove_velSlopeImage {X' : ℝ → H} {t C : ℝ}
    (hbd : ∀ u ∈ Ioc 0 t, ‖X' u‖ ≤ C * u) :
    BddAbove ((fun u : ℝ ↦ ‖X' u‖ / u) '' Ioc 0 t) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (div_le_iff₀ hu.1).2 (hbd u hu)

/-- Nonnegativity of `velSlopeSup X' t` whenever `(0, t]` is bounded above in slope. -/
theorem velSlopeSup_nonneg {X' : ℝ → H} {t C : ℝ}
    (hbd : ∀ u ∈ Ioc 0 t, ‖X' u‖ ≤ C * u) :
    0 ≤ velSlopeSup X' t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · refine le_trans (div_nonneg (norm_nonneg (X' t)) ht.le) ?_
    exact le_csSup (bddAbove_velSlopeImage hbd) ⟨t, ⟨ht, le_rfl⟩, rfl⟩

/-- Pointwise velocity bound `‖X'(u)‖ ≤ velSlopeSup X' t * u` for `u ∈ (0, t]`. -/
theorem norm_le_velSlopeSup_mul {X' : ℝ → H} {t u C : ℝ} (hu : u ∈ Ioc 0 t)
    (hbd : ∀ s ∈ Ioc 0 t, ‖X' s‖ ≤ C * s) :
    ‖X' u‖ ≤ velSlopeSup X' t * u :=
  (div_le_iff₀ hu.1).1 (le_csSup (bddAbove_velSlopeImage hbd) ⟨u, hu, rfl⟩)

/-- Monotonicity of `velSlopeSup` on `(0, ∞)` under slope boundedness. -/
theorem velSlopeSup_mono {X' : ℝ → H} {s t C : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hbd : ∀ u ∈ Ioc 0 t, ‖X' u‖ ≤ C * u) :
    velSlopeSup X' s ≤ velSlopeSup X' t := by
  refine csSup_le_csSup (bddAbove_velSlopeImage hbd) ((nonempty_Ioc.2 hs).image _) ?_
  exact image_mono (Ioc_subset_Ioc_right hst)

/-- Least-upper-bound inequality for `velSlopeSup X' t` (`t > 0`). -/
theorem velSlopeSup_le_iff {X' : ℝ → H} {t B C : ℝ} (ht : 0 < t)
    (hbd : ∀ u ∈ Ioc 0 t, ‖X' u‖ ≤ C * u) :
    velSlopeSup X' t ≤ B ↔ ∀ u ∈ Ioc 0 t, ‖X' u‖ / u ≤ B := by
  rw [velSlopeSup_def, csSup_le_iff (bddAbove_velSlopeImage hbd) ((nonempty_Ioc.2 ht).image _)]
  exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

end NormedGroupOnly

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Linear velocity bound `‖X'(u)‖ ≤ (sup_{[0, t]} ‖g(X(s))‖ / (r + 1)) * u` along any
solution of `IsSingularDampedGradSol`. -/
theorem IsSingularDampedGradSol.exists_linear_vel_bound [CompleteSpace H] {r : ℝ} (hr : 0 < r)
    {g : H → H} (hg : Continuous g) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc 0 t, ‖X' u‖ ≤ C * u := by
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨0, le_rfl, fun _ hu ↦ False.elim (not_lt.2 ht (hu.1.trans_le hu.2))⟩
  · obtain ⟨sₘ, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht.le⟩
      ((hg.comp_continuousOn (h.continuousOn_pos.mono Icc_subset_Ici_self)).norm)
    let M₀ : ℝ := ‖g (X sₘ)‖
    refine ⟨M₀ / (r + 1), by positivity, fun u hu ↦ ?_⟩
    have hid := congrArg (‖·‖) (h.rpow_smul_vel_eq_neg_integral hr hg hu.1.le)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), norm_neg] at hid
    have hint : ‖∫ s in 0..u, s ^ r • g (X s)‖ ≤ ∫ s in 0..u, s ^ r * M₀ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu.1.le
        (Eventually.of_forall fun s hs ↦ ?_)
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).intervalIntegrable).mul_const _)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact mul_le_mul_of_nonneg_left (hmax ⟨hs.1.le, hs.2.trans hu.2⟩)
        (Real.rpow_nonneg hs.1.le _)
    have heval : (∫ s in 0..u, s ^ r * M₀) = u ^ (r + 1) * (M₀ / (r + 1)) := by
      rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r)),
        Real.zero_rpow (by linarith), sub_zero]
      ring
    have hrp_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu.1 r
    have hmul : u ^ r * ‖X' u‖ ≤ u ^ r * (M₀ / (r + 1) * u) := by
      calc u ^ r * ‖X' u‖ ≤ u ^ (r + 1) * (M₀ / (r + 1)) := hid.le.trans (hint.trans_eq heval)
        _ = u ^ r * (M₀ / (r + 1) * u) := by rw [Real.rpow_add_one hu.1.ne']; ring
    exact le_of_mul_le_mul_left hmul hrp_pos

/-- Displacement bound `‖X(u) - x₀‖ ≤ velSlopeSup X' u * u^2 / 2` for any `C^1([0, u])` curve with
bounded velocity slope. -/
theorem norm_sub_init_le_half_velSlopeSup [CompleteSpace H] {X X' : ℝ → H} {x₀ : H} {u C : ℝ}
    (hu : 0 < u) (hX0 : X 0 = x₀) (hX_cont : ContinuousOn X (Icc 0 u))
    (hX'_cont : ContinuousOn X' (Icc 0 u)) (hderiv : ∀ s ∈ Ioo 0 u, HasDerivAt X (X' s) s)
    (hbd : ∀ s ∈ Ioc 0 u, ‖X' s‖ ≤ C * s) :
    ‖X u - x₀‖ ≤ velSlopeSup X' u * u ^ 2 / 2 := by
  have hftc : X u - x₀ = ∫ s in 0..u, X' s := by
    rw [← hX0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hX_cont
      (fun s hs ↦ hderiv s hs) (hX'_cont.intervalIntegrable_of_Icc hu.le)).symm
  rw [hftc]
  have hint : ‖∫ s in 0..u, X' s‖ ≤ ∫ s in 0..u, velSlopeSup X' u * s :=
    intervalIntegral.norm_integral_le_of_norm_le hu.le
      (Eventually.of_forall fun _ hs ↦ norm_le_velSlopeSup_mul hs hbd)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
  have heval : (∫ s in 0..u, velSlopeSup X' u * s) = velSlopeSup X' u * u ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hint.trans_eq heval

/-- Lipschitz operator deviation bound `‖g(X(u)) - g(x₀)‖ ≤ L * velSlopeSup X' u * u^2 / 2`. -/
theorem norm_grad_sub_init_le_half_velSlopeSup [CompleteSpace H] {g : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {X X' : ℝ → H} {x₀ : H} {u C : ℝ}
    (hu : 0 < u) (hX0 : X 0 = x₀) (hX_cont : ContinuousOn X (Icc 0 u))
    (hX'_cont : ContinuousOn X' (Icc 0 u)) (hderiv : ∀ s ∈ Ioo 0 u, HasDerivAt X (X' s) s)
    (hbd : ∀ s ∈ Ioc 0 u, ‖X' s‖ ≤ C * s) :
    ‖g (X u) - g x₀‖ ≤ L * velSlopeSup X' u * u ^ 2 / 2 := by
  calc ‖g (X u) - g x₀‖ ≤ L * ‖X u - x₀‖ := hg_lip (X u) x₀
    _ ≤ L * (velSlopeSup X' u * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (norm_sub_init_le_half_velSlopeSup hu hX0 hX_cont hX'_cont hderiv hbd) hL
    _ = L * velSlopeSup X' u * u ^ 2 / 2 := by ring

/-- Weighted residual integral bound on any interval `(a, t]` (`0 ≤ a ≤ t`):
`‖∫_a^t u^r • (g(X(u)) - g(x₀)) du‖ ≤ L * velSlopeSup X' t * t^{r+3} / (2 * (r + 3))`. -/
theorem norm_integral_rpow_grad_sub_le_of_Icc [CompleteSpace H] {r L a t C : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hat : a ≤ t) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {X X' : ℝ → H} {x₀ : H}
    (hX0 : X 0 = x₀) (hX_cont : ContinuousOn X (Icc 0 t))
    (hX'_cont : ContinuousOn X' (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt X (X' s) s)
    (hbd : ∀ s ∈ Ioc 0 t, ‖X' s‖ ≤ C * s) :
    ‖∫ u in a..t, u ^ r • (g (X u) - g x₀)‖ ≤
      L * velSlopeSup X' t * t ^ (r + 3) / (2 * (r + 3)) := by
  have hM_nn : 0 ≤ velSlopeSup X' t := velSlopeSup_nonneg hbd
  have hint : ‖∫ u in a..t, u ^ r • (g (X u) - g x₀)‖ ≤
      ∫ u in a..t, u ^ (r + 2) * (L * velSlopeSup X' t / 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hat
      (Eventually.of_forall fun u hu ↦ ?_)
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable).mul_const _)
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have hgrad := norm_grad_sub_init_le_half_velSlopeSup hL hg_lip hu_pos hX0
      (hX_cont.mono (Icc_subset_Icc_right hu.2)) (hX'_cont.mono (Icc_subset_Icc_right hu.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le hu.2⟩)
      (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans hu.2⟩)
    have hmono := velSlopeSup_mono hu_pos hu.2 hbd
    have hstep : ‖g (X u) - g x₀‖ ≤ L * velSlopeSup X' t * u ^ 2 / 2 :=
      hgrad.trans (by gcongr)
    calc u ^ r * ‖g (X u) - g x₀‖
        ≤ u ^ r * (L * velSlopeSup X' t * u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hu_pos.le _)
      _ = (u ^ r * u ^ (2 : ℝ)) * (L * velSlopeSup X' t / 2) := by rw [Real.rpow_two]; ring
      _ = u ^ (r + 2) * (L * velSlopeSup X' t / 2) := by rw [← Real.rpow_add hu_pos]
  have heval : (∫ u in a..t, u ^ (r + 2) * (L * velSlopeSup X' t / 2)) ≤
      L * velSlopeSup X' t * t ^ (r + 3) / (2 * (r + 3)) := by
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r + 2)),
      show r + 2 + 1 = r + 3 by ring]
    have ha_nn : 0 ≤ a ^ (r + 3) := Real.rpow_nonneg ha _
    have hsub : (t ^ (r + 3) - a ^ (r + 3)) / (r + 3) ≤ t ^ (r + 3) / (r + 3) := by
      gcongr; linarith
    calc (t ^ (r + 3) - a ^ (r + 3)) / (r + 3) * (L * velSlopeSup X' t / 2)
        ≤ (t ^ (r + 3) / (r + 3)) * (L * velSlopeSup X' t / 2) :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = L * velSlopeSup X' t * t ^ (r + 3) / (2 * (r + 3)) := by
          field_simp [show r + 3 ≠ 0 by linarith]
  exact hint.trans heval

/-- General short-time velocity-slope bound along `IsSingularDampedGradSol`:
for `L * t^2 < 2 * (r + 3)`,
`velSlopeSup X' t ≤ ‖g x₀‖ / ((r + 1) * (1 - L * t^2 / (2 * (r + 3))))`. -/
theorem IsSingularDampedGradSol.velSlopeSup_le_of_lt_two_mul_add_three [CompleteSpace H]
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') {t : ℝ}
    (hlt : L * t ^ 2 < 2 * (r + 3)) :
    velSlopeSup X' t ≤ ‖g x₀‖ / ((r + 1) * (1 - L * t ^ 2 / (2 * (r + 3)))) := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  have hden_pos : 0 < 1 - L * t ^ 2 / (2 * (r + 3)) := by
    have hdiv : L * t ^ 2 / (2 * (r + 3)) < 1 := (div_lt_one (by linarith)).2 hlt
    linarith
  rcases le_or_gt t 0 with ht | ht
  · rw [velSlopeSup_of_nonpos X' ht]; positivity
  · obtain ⟨C, _, hbd⟩ := h.exists_linear_vel_bound hr hg_cont t
    have hM_nn : 0 ≤ velSlopeSup X' t := velSlopeSup_nonneg hbd
    have hself : velSlopeSup X' t ≤
        ‖g x₀‖ / (r + 1) + L * t ^ 2 / (2 * (r + 3)) * velSlopeSup X' t := by
      rw [velSlopeSup_le_iff ht hbd]
      intro u hu
      have hu_pos : 0 < u := hu.1
      have htri : ‖X' u‖ ≤ u / (r + 1) * ‖g x₀‖ +
          u ^ (-r) * ‖∫ s in 0..u, s ^ r • (g (X s) - g x₀)‖ := by
        rw [h.vel_eq_sub_integral_sub hr hg_cont hu_pos]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _),
          Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hu_pos (by linarith))]
      have hint := norm_integral_rpow_grad_sub_le_of_Icc hr hL le_rfl hu_pos.le hg_lip
        h.init_pos (h.continuousOn_pos.mono Icc_subset_Ici_self)
        (h.continuousOn_vel.mono Icc_subset_Ici_self)
        (fun s hs ↦ h.hasDerivAt_pos hs.1) (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans hu.2⟩)
      have hpow : u ^ (-r) * (L * velSlopeSup X' u * u ^ (r + 3) / (2 * (r + 3))) =
          L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' u := by
        have hmul : u ^ (-r) * u ^ (r + 3) = u ^ 3 := by
          rw [← Real.rpow_add hu_pos, show -r + (r + 3) = (3 : ℕ) by push_cast; ring,
            Real.rpow_natCast]
        calc u ^ (-r) * (L * velSlopeSup X' u * u ^ (r + 3) / (2 * (r + 3)))
            = L * velSlopeSup X' u * (u ^ (-r) * u ^ (r + 3)) / (2 * (r + 3)) := by ring
          _ = L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' u := by rw [hmul]; ring
      have hmono := velSlopeSup_mono hu_pos hu.2 hbd
      rw [div_le_iff₀ hu_pos]
      have hu2 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu_pos.le hu.2 2
      have hterm : L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' t ≤
          L * t ^ 2 / (2 * (r + 3)) * velSlopeSup X' t * u := by
        calc L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' t
            = (L * u ^ 2) * (velSlopeSup X' t * u / (2 * (r + 3))) := by ring
          _ ≤ (L * t ^ 2) * (velSlopeSup X' t * u / (2 * (r + 3))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hL) (by positivity)
          _ = L * t ^ 2 / (2 * (r + 3)) * velSlopeSup X' t * u := by ring
      have hstep1 : ‖X' u‖ ≤ u / (r + 1) * ‖g x₀‖ +
          L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' u :=
        htri.trans (add_le_add le_rfl
          ((mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hu_pos.le _)).trans_eq hpow))
      have hstep2 : L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' u ≤
          L * u ^ 3 / (2 * (r + 3)) * velSlopeSup X' t :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      linarith [show u / (r + 1) * ‖g x₀‖ = ‖g x₀‖ / (r + 1) * u by ring]
    rw [le_div_iff₀ (mul_pos (by linarith) hden_pos)]
    have hmul := mul_le_mul_of_nonneg_left hself (by linarith : 0 ≤ r + 1)
    have hsimp : (r + 1) * (‖g x₀‖ / (r + 1) + L * t ^ 2 / (2 * (r + 3)) * velSlopeSup X' t) =
        ‖g x₀‖ + (r + 1) * (L * t ^ 2 / (2 * (r + 3))) * velSlopeSup X' t := by
      field_simp [show r + 1 ≠ 0 by linarith]
    linarith

/-- Canonical `r = 3` velocity-slope bound: for `L * t^2 < 12`,
`velSlopeSup X' t ≤ ‖g x₀‖ / (4 * (1 - L * t^2 / 12))`. -/
theorem IsSingularDampedGradSol.velSlopeSup_le_of_three [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol 3 g x₀ X X') {t : ℝ} (hlt : L * t ^ 2 < 12) :
    velSlopeSup X' t ≤ ‖g x₀‖ / (4 * (1 - L * t ^ 2 / 12)) := by
  simpa only [show (3 : ℝ) + 1 = 4 by norm_num, show (2 : ℝ) * (3 + 3) = 12 by norm_num] using
    h.velSlopeSup_le_of_lt_two_mul_add_three (by norm_num) hL hg_lip
      (by simpa only [show (2 : ℝ) * (3 + 3) = 12 by norm_num] using hlt)

/-- Pairwise Lipschitz deviation bound between two singular damped solutions:
`‖g(X(u)) - g(Y(u))‖ ≤ L * velSlopeSup (X' - Y') u * u^2 / 2` for `u > 0`. -/
theorem norm_grad_sub_grad_le_half_velSlopeSup_sub [CompleteSpace H] {r L : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x₀ : H} {X X' Y Y' : ℝ → H} (hX : IsSingularDampedGradSol r g x₀ X X')
    (hY : IsSingularDampedGradSol r g x₀ Y Y') {u : ℝ} (hu : 0 < u) :
    ‖g (X u) - g (Y u)‖ ≤ L * velSlopeSup (fun s ↦ X' s - Y' s) u * u ^ 2 / 2 := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  obtain ⟨CX, _, hbdX⟩ := hX.exists_linear_vel_bound hr hg_cont u
  obtain ⟨CY, _, hbdY⟩ := hY.exists_linear_vel_bound hr hg_cont u
  have hbd : ∀ s ∈ Ioc 0 u, ‖X' s - Y' s‖ ≤ (CX + CY) * s := fun s hs ↦
    (norm_sub_le _ _).trans ((add_le_add (hbdX s hs) (hbdY s hs)).trans_eq (by ring))
  have hdisp := norm_sub_init_le_half_velSlopeSup (X := fun s ↦ X s - Y s)
    (X' := fun s ↦ X' s - Y' s) (x₀ := 0) hu (by simp [hX.init_pos, hY.init_pos])
    ((hX.continuousOn_pos.sub hY.continuousOn_pos).mono Icc_subset_Ici_self)
    ((hX.continuousOn_vel.sub hY.continuousOn_vel).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hX.hasDerivAt_pos hs.1).sub (hY.hasDerivAt_pos hs.1)) hbd
  rw [sub_zero] at hdisp
  calc ‖g (X u) - g (Y u)‖ ≤ L * ‖X u - Y u‖ := hg_lip (X u) (Y u)
    _ ≤ L * (velSlopeSup (fun s ↦ X' s - Y' s) u * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hdisp hL
    _ = L * velSlopeSup (fun s ↦ X' s - Y' s) u * u ^ 2 / 2 := by ring

/-- Local velocity-slope contraction inequality for the difference of two singular damped solutions:
`velSlopeSup (X' - Y') t ≤ (L * t^2 / (2 * (r + 3))) * velSlopeSup (X' - Y') t`. -/
theorem velSlopeSup_sub_le_mul [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x₀ : H} {X X' Y Y' : ℝ → H} (hX : IsSingularDampedGradSol r g x₀ X X')
    (hY : IsSingularDampedGradSol r g x₀ Y Y') (t : ℝ) :
    velSlopeSup (fun s ↦ X' s - Y' s) t ≤
      L * t ^ 2 / (2 * (r + 3)) * velSlopeSup (fun s ↦ X' s - Y' s) t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · have hg_cont := continuous_of_lipschitz_bound hL hg_lip
    obtain ⟨CX, _, hbdX⟩ := hX.exists_linear_vel_bound hr hg_cont t
    obtain ⟨CY, _, hbdY⟩ := hY.exists_linear_vel_bound hr hg_cont t
    have hbd : ∀ s ∈ Ioc 0 t, ‖X' s - Y' s‖ ≤ (CX + CY) * s := fun s hs ↦
      (norm_sub_le _ _).trans ((add_le_add (hbdX s hs) (hbdY s hs)).trans_eq (by ring))
    rw [velSlopeSup_le_iff ht hbd]
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hidX := hX.rpow_smul_vel_eq_neg_integral hr hg_cont hu_pos.le
    have hidY := hY.rpow_smul_vel_eq_neg_integral hr hg_cont hu_pos.le
    have hdiff : u ^ r • (X' u - Y' u) = -∫ s in 0..u, s ^ r • (g (X s) - g (Y s)) := by
      have hintX : IntervalIntegrable (fun s : ℝ ↦ s ^ r • g (X s)) volume 0 u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu_pos.le]
        exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
          (hg_cont.comp_continuousOn (hX.continuousOn_pos.mono Icc_subset_Ici_self))
      have hintY : IntervalIntegrable (fun s : ℝ ↦ s ^ r • g (Y s)) volume 0 u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu_pos.le]
        exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
          (hg_cont.comp_continuousOn (hY.continuousOn_pos.mono Icc_subset_Ici_self))
      rw [smul_sub, hidX, hidY, neg_sub_neg, ← intervalIntegral.integral_sub hintY hintX,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [smul_sub]
    let Mtil : ℝ := velSlopeSup (fun s ↦ X' s - Y' s) t
    have hMtil_nn : 0 ≤ Mtil := velSlopeSup_nonneg hbd
    have hint_le : ‖∫ s in 0..u, s ^ r • (g (X s) - g (Y s))‖ ≤
        ∫ s in 0..u, s ^ (r + 2) * (L * Mtil / 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu_pos.le
        (Eventually.of_forall fun s hs ↦ ?_)
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable
          ).mul_const _)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      have hg_s := norm_grad_sub_grad_le_half_velSlopeSup_sub hr hL hg_lip hX hY hs.1
      have hmono : velSlopeSup (fun w ↦ X' w - Y' w) s ≤ Mtil :=
        velSlopeSup_mono hs.1 (hs.2.trans hu.2) hbd
      calc s ^ r * ‖g (X s) - g (Y s)‖
          ≤ s ^ r * (L * Mtil * s ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hg_s.trans (by gcongr)) (Real.rpow_nonneg hs.1.le _)
        _ = (s ^ r * s ^ (2 : ℝ)) * (L * Mtil / 2) := by rw [Real.rpow_two]; ring
        _ = s ^ (r + 2) * (L * Mtil / 2) := by rw [← Real.rpow_add hs.1]
    have heval : (∫ s in 0..u, s ^ (r + 2) * (L * Mtil / 2)) =
        u ^ r * (L * u ^ 2 / (2 * (r + 3)) * Mtil * u) := by
      rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r + 2)),
        Real.zero_rpow (by linarith), sub_zero, show r + 2 + 1 = r + (3 : ℕ) by push_cast; ring,
        Real.rpow_add hu_pos, Real.rpow_natCast]
      field_simp [show r + 3 ≠ 0 by linarith]; ring
    have hnorm_eq := congrArg (‖·‖) hdiff
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), norm_neg] at hnorm_eq
    have hu_le : ‖X' u - Y' u‖ ≤ L * u ^ 2 / (2 * (r + 3)) * Mtil * u :=
      le_of_mul_le_mul_left (hnorm_eq.le.trans (hint_le.trans_eq heval))
        (Real.rpow_pos_of_pos hu_pos r)
    rw [div_le_iff₀ hu_pos]
    have hu2 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu_pos.le hu.2 2
    exact hu_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hL) (by linarith)) hMtil_nn)
      hu_pos.le)

end VelocitySlope

/-! ### 3. Smoothed First-Order Flow `X_δ` and Global Uniqueness -/

section SmoothedFlow

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- First-order vector field `(x, v) ↦ (v, -(r / max t δ) • v - g x)` on `H × H` regularizing the
singular damping `r / t` by `r / max t δ` (`δ > 0`). -/
@[expose]
def smoothedDampedField (r δ : ℝ) (g : H → H) (t : ℝ) (p : H × H) : H × H :=
  (p.2, -(r / max t δ) • p.2 - g p.1)

/-- Defining formula for `Optimization.smoothedDampedField`. -/
theorem smoothedDampedField_def (r δ : ℝ) (g : H → H) (t : ℝ) (p : H × H) :
    smoothedDampedField r δ g t p = (p.2, -(r / max t δ) • p.2 - g p.1) := rfl

/-- First coordinate of `smoothedDampedField`. -/
@[simp]
theorem smoothedDampedField_fst (r δ : ℝ) (g : H → H) (t : ℝ) (p : H × H) :
    (smoothedDampedField r δ g t p).1 = p.2 := rfl

/-- Second coordinate of `smoothedDampedField`. -/
@[simp]
theorem smoothedDampedField_snd (r δ : ℝ) (g : H → H) (t : ℝ) (p : H × H) :
    (smoothedDampedField r δ g t p).2 = -(r / max t δ) • p.2 - g p.1 := rfl

/-- Joint continuity of `uncurry (smoothedDampedField r δ g)` for `δ > 0` and continuous `g`. -/
theorem continuous_uncurry_smoothedDampedField {r δ : ℝ} (hδ : 0 < δ) {g : H → H}
    (hg : Continuous g) : Continuous (uncurry (smoothedDampedField r δ g)) := by
  have hmax_ne : ∀ q : ℝ × (H × H), max q.1 δ ≠ 0 := fun q ↦
    (lt_of_lt_of_le hδ (le_max_right q.1 δ)).ne'
  have hcoef : Continuous (fun q : ℝ × (H × H) ↦ -(r / max q.1 δ)) :=
    (continuous_const.div (continuous_fst.max continuous_const) hmax_ne).neg
  exact (continuous_snd.snd).prodMk
    ((hcoef.smul continuous_snd.snd).sub (hg.comp continuous_snd.fst))

/-- Uniform Lipschitz bound on `H × H` for `smoothedDampedField r δ g` (`δ > 0`). -/
theorem norm_smoothedDampedField_sub_le {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (t : ℝ) (p q : H × H) :
    ‖smoothedDampedField r δ g t p - smoothedDampedField r δ g t q‖ ≤
      max 1 (|r| / δ + L) * ‖p - q‖ := by
  have hfst : ‖p.2 - q.2‖ ≤ max 1 (|r| / δ + L) * ‖p - q‖ := by
    calc ‖p.2 - q.2‖ = 1 * ‖(p - q).2‖ := by simp
      _ ≤ max 1 (|r| / δ + L) * ‖p - q‖ :=
        mul_le_mul (le_max_left _ _) (norm_snd_le (p - q)) (norm_nonneg _) (by positivity)
  have hsnd : ‖(-(r / max t δ) • p.2 - g p.1) - (-(r / max t δ) • q.2 - g q.1)‖ ≤
      max 1 (|r| / δ + L) * ‖p - q‖ := by
    have hrew : (-(r / max t δ) • p.2 - g p.1) - (-(r / max t δ) • q.2 - g q.1) =
        -(r / max t δ) • (p.2 - q.2) - (g p.1 - g q.1) := by
      rw [smul_sub]; abel
    have hcoef : |-(r / max t δ)| ≤ |r| / δ := by
      rw [abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le hδ (le_max_right t δ))]
      exact div_le_div_of_nonneg_left (abs_nonneg r) hδ (le_max_right t δ)
    rw [hrew]
    calc ‖-(r / max t δ) • (p.2 - q.2) - (g p.1 - g q.1)‖
        ≤ ‖-(r / max t δ) • (p.2 - q.2)‖ + ‖g p.1 - g q.1‖ := norm_sub_le _ _
      _ ≤ (|r| / δ) * ‖p.2 - q.2‖ + L * ‖p.1 - q.1‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (hg_lip p.1 q.1)
      _ ≤ (|r| / δ) * ‖p - q‖ + L * ‖p - q‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) (by positivity))
            (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) hL)
      _ = (|r| / δ + L) * ‖p - q‖ := by ring
      _ ≤ max 1 (|r| / δ + L) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact max_le hfst hsnd

/-- Coupled global state `(X_δ(t), X_δ'(t))` of the smoothed damped ODE starting from `(x₀, 0)` at
`t = 0`. -/
@[expose]
def smoothedDampedState (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) : H × H :=
  ODE.nonautFlowGlobal (smoothedDampedField r δ g) 0 (x₀, 0) t

/-- Defining formula for `Optimization.smoothedDampedState`. -/
theorem smoothedDampedState_def (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) :
    smoothedDampedState r δ g x₀ t =
      ODE.nonautFlowGlobal (smoothedDampedField r δ g) 0 (x₀, 0) t := rfl

/-- Smoothed trajectory `X_δ(t)` solving `X_δ''(t) + (r / max t δ) • X_δ'(t) + g(X_δ(t)) = 0` with
`X_δ(0) = x₀` and `X_δ'(0) = 0`. -/
@[expose]
def smoothedDampedFlow (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) : H :=
  (smoothedDampedState r δ g x₀ t).1

/-- Defining formula for `Optimization.smoothedDampedFlow`. -/
theorem smoothedDampedFlow_def (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) :
    smoothedDampedFlow r δ g x₀ t = (smoothedDampedState r δ g x₀ t).1 := rfl

/-- Smoothed velocity `X_δ'(t)` of `Optimization.smoothedDampedFlow`. -/
@[expose]
def smoothedDampedVel (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) : H :=
  (smoothedDampedState r δ g x₀ t).2

/-- Defining formula for `Optimization.smoothedDampedVel`. -/
theorem smoothedDampedVel_def (r δ : ℝ) (g : H → H) (x₀ : H) (t : ℝ) :
    smoothedDampedVel r δ g x₀ t = (smoothedDampedState r δ g x₀ t).2 := rfl

/-- Initial value `smoothedDampedFlow r δ g x₀ 0 = x₀`. -/
@[simp]
theorem smoothedDampedFlow_zero (r δ : ℝ) (g : H → H) (x₀ : H) :
    smoothedDampedFlow r δ g x₀ 0 = x₀ := by
  simp [smoothedDampedFlow_def, smoothedDampedState_def]

/-- Initial velocity `smoothedDampedVel r δ g x₀ 0 = 0`. -/
@[simp]
theorem smoothedDampedVel_zero (r δ : ℝ) (g : H → H) (x₀ : H) :
    smoothedDampedVel r δ g x₀ 0 = 0 := by
  simp [smoothedDampedVel_def, smoothedDampedState_def]

/-- Global `HasDerivAt` for `smoothedDampedState` (`δ > 0`). -/
theorem hasDerivAt_smoothedDampedState [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (t : ℝ) :
    HasDerivAt (smoothedDampedState r δ g x₀)
      (smoothedDampedField r δ g t (smoothedDampedState r δ g x₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal
    (continuous_uncurry_smoothedDampedField hδ (continuous_of_lipschitz_bound hL hg_lip))
    (norm_smoothedDampedField_sub_le hδ hL hg_lip) 0 (x₀, 0) t

/-- Pointwise derivative
`HasDerivAt (smoothedDampedFlow r δ g x₀) (smoothedDampedVel r δ g x₀ t) t`. -/
theorem hasDerivAt_smoothedDampedFlow [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (t : ℝ) :
    HasDerivAt (smoothedDampedFlow r δ g x₀) (smoothedDampedVel r δ g x₀ t) t :=
  (hasDerivAt_smoothedDampedState hδ hL hg_lip x₀ t).fst

/-- Pointwise acceleration `HasDerivAt` for `smoothedDampedVel r δ g x₀`. -/
theorem hasDerivAt_smoothedDampedVel [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (t : ℝ) :
    HasDerivAt (smoothedDampedVel r δ g x₀)
      (-(r / max t δ) • smoothedDampedVel r δ g x₀ t - g (smoothedDampedFlow r δ g x₀ t)) t :=
  (hasDerivAt_smoothedDampedState hδ hL hg_lip x₀ t).snd

/-- Continuity of `smoothedDampedFlow r δ g x₀` (`δ > 0`). -/
theorem continuous_smoothedDampedFlow [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    Continuous (smoothedDampedFlow r δ g x₀) :=
  Differentiable.continuous fun t ↦
    (hasDerivAt_smoothedDampedFlow hδ hL hg_lip x₀ t).differentiableAt

/-- Continuity of `smoothedDampedVel r δ g x₀` (`δ > 0`). -/
theorem continuous_smoothedDampedVel [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    Continuous (smoothedDampedVel r δ g x₀) :=
  Differentiable.continuous fun t ↦
    (hasDerivAt_smoothedDampedVel hδ hL hg_lip x₀ t).differentiableAt

/-- Nonautonomous flow identification on `[η, B]` (`η > 0`) for any curve `(X, X')` solving the
unsmoothed damped system on `(η, B)`. -/
theorem eq_nonautFlow_on_Icc_of_damped_ode [CompleteSpace H] {r L η B : ℝ} (hη : 0 < η)
    (hηB : η ≤ B) (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {X X' : ℝ → H} (hX_cont : ContinuousOn X (Icc η B)) (hX'_cont : ContinuousOn X' (Icc η B))
    (hX_deriv : ∀ s ∈ Ioo η B, HasDerivAt X (X' s) s)
    (hX'_deriv : ∀ s ∈ Ioo η B, HasDerivAt X' (-(r / s) • X' s - g (X s)) s) :
    EqOn (fun s ↦ (X s, X' s))
      (ODE.nonautFlow (smoothedDampedField r η g) η B η (X η, X' η)) (Icc η B) :=
  ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hηB⟩
    (continuous_uncurry_smoothedDampedField hη
      (continuous_of_lipschitz_bound hL hg_lip)).continuousOn
    (fun τ _ ↦ norm_smoothedDampedField_sub_le hη hL hg_lip τ)
    (hX_cont.prodMk hX'_cont) rfl fun s hs ↦
      HasDerivAt.prodMk (hX_deriv s hs) (by
        simpa only [smoothedDampedField_snd, max_eq_left hs.1.le] using hX'_deriv s hs)

/-- Global uniqueness of `IsSingularDampedGradSol`: any two global solutions `(X, X')` and `(Y, Y')`
starting from `x₀` coincide identically on `[0, ∞)`. -/
theorem eqOn_Ici_of_isSingularDampedGradSol [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x₀ : H} {X X' Y Y' : ℝ → H} (hX : IsSingularDampedGradSol r g x₀ X X')
    (hY : IsSingularDampedGradSol r g x₀ Y Y') :
    EqOn X Y (Ici 0) ∧ EqOn X' Y' (Ici 0) := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  let η : ℝ := Real.sqrt ((r + 3) / max L 1)
  have hη_pos : 0 < η :=
    Real.sqrt_pos.2 (div_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_right L 1)))
  have hLη : L * η ^ 2 < 2 * (r + 3) := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
    have hle : L * ((r + 3) / max L 1) ≤ r + 3 := by
      rcases le_or_gt L 0 with hL0 | hLpos
      · linarith [mul_nonpos_of_nonpos_of_nonneg hL0
          (div_nonneg (by linarith : 0 ≤ r + 3) (by positivity : 0 ≤ max L 1))]
      · calc L * ((r + 3) / max L 1) ≤ max L 1 * ((r + 3) / max L 1) :=
              mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity)
          _ = r + 3 := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨CX, _, hbdX⟩ := hX.exists_linear_vel_bound hr hg_cont η
  obtain ⟨CY, _, hbdY⟩ := hY.exists_linear_vel_bound hr hg_cont η
  have hbd : ∀ s ∈ Ioc 0 η, ‖X' s - Y' s‖ ≤ (CX + CY) * s := fun s hs ↦
    (norm_sub_le _ _).trans ((add_le_add (hbdX s hs) (hbdY s hs)).trans_eq (by ring))
  have hM0 : velSlopeSup (fun s ↦ X' s - Y' s) η = 0 := by
    have hnn := velSlopeSup_nonneg hbd
    have hcontr := velSlopeSup_sub_le_mul hr hL hg_lip hX hY η
    have hlt1 : L * η ^ 2 / (2 * (r + 3)) < 1 := (div_lt_one (by linarith)).2 hLη
    nlinarith
  have hloc_vel : ∀ u ∈ Icc 0 η, X' u = Y' u := fun u hu ↦ by
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · rw [hX.init_vel, hY.init_vel]
    · have hle := norm_le_velSlopeSup_mul ⟨hu_pos, hu.2⟩ hbd
      rw [hM0, zero_mul] at hle
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  have hloc_pos : ∀ u ∈ Icc 0 η, X u = Y u := fun u hu ↦ by
    have heq : ∫ s in 0..u, X' s = ∫ s in 0..u, Y' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs
        exact hloc_vel s ⟨hs.1, hs.2.trans hu.2⟩
    calc X u = x₀ + ∫ s in 0..u, X' s := eq_add_of_sub_eq' (hX.sub_init_eq_integral hu.1)
      _ = x₀ + ∫ s in 0..u, Y' s := by rw [heq]
      _ = Y u := (eq_add_of_sub_eq' (hY.sub_init_eq_integral hu.1)).symm
  have hpair : ∀ t ∈ Ici (0 : ℝ), (X t, X' t) = (Y t, Y' t) := fun t ht ↦ by
    rcases le_or_gt t η with htη | htη
    · exact Prod.ext (hloc_pos t ⟨ht, htη⟩) (hloc_vel t ⟨ht, htη⟩)
    · have hsub : Icc η (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hη_pos.le)
      have hXf := eq_nonautFlow_on_Icc_of_damped_ode hη_pos (by linarith) hL hg_lip
        (hX.continuousOn_pos.mono hsub) (hX.continuousOn_vel.mono hsub)
        (fun s hs ↦ hX.hasDerivAt_pos (hη_pos.trans hs.1))
        (fun s hs ↦ hX.hasDerivAt_vel (hη_pos.trans hs.1)) ⟨htη.le, by linarith⟩
      have hYf := eq_nonautFlow_on_Icc_of_damped_ode hη_pos (by linarith) hL hg_lip
        (hY.continuousOn_pos.mono hsub) (hY.continuousOn_vel.mono hsub)
        (fun s hs ↦ hY.hasDerivAt_pos (hη_pos.trans hs.1))
        (fun s hs ↦ hY.hasDerivAt_vel (hη_pos.trans hs.1)) ⟨htη.le, by linarith⟩
      have hinit : (X η, X' η) = (Y η, Y' η) :=
        Prod.ext (hloc_pos η ⟨hη_pos.le, le_rfl⟩) (hloc_vel η ⟨hη_pos.le, le_rfl⟩)
      rw [hinit] at hXf
      exact hXf.trans hYf.symm
  exact ⟨fun t ht ↦ congrArg Prod.fst (hpair t ht), fun t ht ↦ congrArg Prod.snd (hpair t ht)⟩

end SmoothedFlow

/-! ### 4. Symmetries, Scale-Invariant Damping Characterization, and Explicit Solutions -/

section SymmetriesAndWitnesses

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Time-scaling invariance**: if `(X, X')` solves `IsSingularDampedGradSol r g x₀`, then for any
`c > 0`, `t ↦ X(t / c)` solves `IsSingularDampedGradSol r (c⁻² • g) x₀` with velocity
`t ↦ c⁻¹ • X'(t / c)`. -/
theorem IsSingularDampedGradSol.comp_div_const {r c : ℝ} (hc : 0 < c) {g : H → H} {x₀ : H}
    {X X' : ℝ → H} (h : IsSingularDampedGradSol r g x₀ X X') :
    IsSingularDampedGradSol r (fun x ↦ (c ^ 2)⁻¹ • g x) x₀
      (fun t ↦ X (t / c)) (fun t ↦ c⁻¹ • X' (t / c)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / c) (Ici 0) (Ici 0) := fun t ht ↦ div_nonneg ht hc.le
  refine ⟨by simp [h.init_pos], by simp [h.init_vel],
    h.continuousOn_pos.comp (continuous_id.div_const c).continuousOn hmaps,
    continuousOn_const.smul
      (h.continuousOn_vel.comp (continuous_id.div_const c).continuousOn hmaps),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (h.hasDerivWithinAt_pos (div_nonneg ht hc.le)).scomp t
      (((hasDerivAt_id' t).div_const c).hasDerivWithinAt) hmaps
    simpa only [Function.comp_def, one_div, smul_comm] using hd
  · have htc : 0 < t / c := div_pos ht hc
    have hd : HasDerivAt (fun s ↦ c⁻¹ • X' (s / c))
        (c⁻¹ • (c⁻¹ • deriv X' (t / c))) t := by
      have h1 := ((h.differentiableAt_vel htc).hasDerivAt).scomp t ((hasDerivAt_id' t).div_const c)
      simpa only [Function.comp_def, Pi.smul_def, one_div] using h1.const_smul c⁻¹
    refine ⟨hd.differentiableAt, ?_⟩
    dsimp only
    rw [hd.deriv, smul_smul]
    have hode := congrArg ((c ^ 2)⁻¹ • ·) (h.ode_eq htc)
    change (c ^ 2)⁻¹ • (deriv X' (t / c) + (r / (t / c)) • X' (t / c) + g (X (t / c))) =
      (c ^ 2)⁻¹ • 0 at hode
    rw [smul_add, smul_add, smul_zero, smul_smul] at hode
    have h1 : c⁻¹ * c⁻¹ = (c ^ 2)⁻¹ := by field_simp [hc.ne']
    have h2 : (c ^ 2)⁻¹ * (r / (t / c)) = (r / t) * c⁻¹ := by field_simp [hc.ne', ht.ne']
    rw [h2, ← smul_smul] at hode
    rw [h1]
    exact hode

/-- **Characterization of scale-invariant damping**: a positive-time damping schedule `a : ℝ → ℝ`
satisfies `a(c * t) = c⁻¹ * a(t)` for all `c > 0` and `t > 0` if and only if
`∀ t > 0, a(t) = a(1) / t`. -/
theorem scaleInvariant_damping_iff {a : ℝ → ℝ} :
    (∀ c > 0, ∀ t > 0, a (c * t) = c⁻¹ * a t) ↔ ∀ t > 0, a t = a 1 / t := by
  refine ⟨fun h t ht ↦ ?_, fun h c hc t ht ↦ ?_⟩
  · have h1 := h t ht 1 zero_lt_one
    rw [mul_one, inv_mul_eq_div] at h1
    exact h1
  · rw [h (c * t) (mul_pos hc ht), h t ht]
    field_simp [hc.ne', ht.ne']

/-- **Orthogonal / linear-isometry equivariance**: if `(X, X')` solves
`IsSingularDampedGradSol r g x₀` and `Q : H ≃ₗᵢ[ℝ] E` is a linear isometry equivalence, then
`(Q ∘ X, Q ∘ X')` solves `IsSingularDampedGradSol r (Q ∘ g ∘ Q.symm) (Q x₀)`. -/
theorem IsSingularDampedGradSol.map_linearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : H ≃ₗᵢ[ℝ] E) {r : ℝ} {g : H → H} {x₀ : H} {X X' : ℝ → H}
    (h : IsSingularDampedGradSol r g x₀ X X') :
    IsSingularDampedGradSol r (fun y ↦ Q (g (Q.symm y))) (Q x₀)
      (fun t ↦ Q (X t)) (fun t ↦ Q (X' t)) := by
  let QL : H →L[ℝ] E := Q.toLinearIsometry.toContinuousLinearMap
  refine ⟨by simp [h.init_pos], by simp [h.init_vel],
    Q.continuous.comp_continuousOn h.continuousOn_pos,
    Q.continuous.comp_continuousOn h.continuousOn_vel,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact QL.hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt_pos ht)
  · have hd : HasDerivAt (fun s ↦ Q (X' s)) (Q (deriv X' t)) t :=
      QL.hasFDerivAt.comp_hasDerivAt t (h.differentiableAt_vel ht).hasDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    dsimp only
    rw [hd.deriv, Q.symm_apply_apply, ← map_smul, ← map_add, ← map_add, h.ode_eq ht, map_zero]

/-- Exact parabolic closed-form trajectory for a constant force `g = const v₀`:
`X(t) = x₀ - (t^2 / (2 * (r + 1))) • v₀` solves `IsSingularDampedGradSol r (fun _ ↦ v₀) x₀` for any
`r + 1 ≠ 0`. -/
theorem isSingularDampedGradSol_const {r : ℝ} (hr : r + 1 ≠ 0) (x₀ v₀ : H) :
    IsSingularDampedGradSol r (fun _ ↦ v₀) x₀
      (fun t ↦ x₀ - (t ^ 2 / (2 * (r + 1))) • v₀)
      (fun t ↦ -(t / (r + 1)) • v₀) := by
  have hpos_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ x₀ - (s ^ 2 / (2 * (r + 1))) • v₀) (-(t / (r + 1)) • v₀) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (r + 1))) (t / (r + 1)) t := by
      refine ((hasDerivAt_pow 2 t).div_const (2 * (r + 1))).congr_deriv ?_
      field_simp [hr]; ring
    simpa [sub_eq_add_neg, neg_smul] using (hsq.smul_const v₀).const_sub x₀
  have hvel_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ -(s / (r + 1)) • v₀) (-(1 / (r + 1)) • v₀) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s / (r + 1))) (-(1 / (r + 1))) t := by
      refine (((hasDerivAt_id t).div_const (r + 1)).neg).congr_deriv ?_
      ring
    exact hlin.smul_const v₀
  refine ⟨by simp, by simp,
    Differentiable.continuous (fun t ↦ (hpos_deriv t).differentiableAt) |>.continuousOn,
    Differentiable.continuous (fun t ↦ (hvel_deriv t).differentiableAt) |>.continuousOn,
    fun t _ ↦ (hpos_deriv t).hasDerivWithinAt, fun t ht ↦ ?_⟩
  refine ⟨(hvel_deriv t).differentiableAt, ?_⟩
  dsimp only
  rw [(hvel_deriv t).deriv, smul_smul]
  have hcomb : -(1 / (r + 1)) • v₀ + ((r / t) * -(t / (r + 1))) • v₀ + v₀ =
      (-(1 / (r + 1)) + (r / t) * -(t / (r + 1)) + 1) • v₀ := by
    rw [add_smul, add_smul, one_smul]
  rw [hcomb]
  have h0 : -(1 / (r + 1)) + (r / t) * -(t / (r + 1)) + 1 = 0 := by
    field_simp [hr, ht.ne']; ring
  rw [h0, zero_smul]

/-- Concrete non-vacuity witness on any nontrivial real normed space `H`: for `r = 3` and a nonzero
vector `v₀ : H`, the explicit parabolic trajectory `X(t) = -(t^2 / 8) • v₀` solves
`IsSingularDampedGradSol 3 (fun _ ↦ v₀) 0` and moves strictly away from `0`. -/
theorem exists_nontrivial_isSingularDampedGradSol_const [Nontrivial H] :
    ∃ (v₀ : H) (X X' : ℝ → H),
      v₀ ≠ 0 ∧ IsSingularDampedGradSol 3 (fun _ ↦ v₀) 0 X X' ∧ X 2 ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  refine ⟨v₀, fun t ↦ 0 - (t ^ 2 / (2 * (3 + 1))) • v₀, fun t ↦ -(t / (3 + 1)) • v₀, hv₀,
    isSingularDampedGradSol_const (by norm_num) 0 v₀, ?_⟩
  simp only [zero_sub, ne_eq, neg_eq_zero, smul_eq_zero, not_or]
  exact ⟨by norm_num, hv₀⟩

end SymmetriesAndWitnesses

end Optimization

end
