/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedEquation
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Singular Damped Gradient Flows: Global Existence and Smoothed Convergence

Building on `PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedEquation`, this module
establishes smoothed Arzelà–Ascoli velocity/displacement envelopes, global existence and uniqueness
of solutions to `X''(t) + (r / t) • X'(t) + g(X(t)) = 0` (`X(0) = x₀`, `X'(0) = 0`) for any `r > 0`
and `L`-Lipschitz `g : H → H` on a complete real normed space `H`, and quantitative uniform
convergence `sup_{t ∈ [0, T]} ‖X_δ(t) - X(t)‖ → 0` as `δ → 0⁺`.

## Main declarations

* `Optimization.velSlopeSup_smoothedDampedVel_delta_le`,
  `Optimization.velSlopeSup_smoothedDampedVel_le`,
  `Optimization.norm_smoothedDampedVel_and_flow_le_on_Icc`: smoothed velocity-slope and uniform
  equicontinuity/boundedness envelopes on `[0, √(6 / L)]`.
* `Optimization.localSingularHorizon`, `Optimization.exists_isSingularDampedGradSol`,
  `Optimization.singularDampedFlow`, `Optimization.singularDampedVel`,
  `Optimization.isSingularDampedGradSol_singularDampedFlow`,
  `Optimization.eqOn_singularDampedFlow_of_isSingularDampedGradSol`,
  `Optimization.existsUnique_isSingularDampedGradSol_Ici`: global existence and uniqueness via
  Banach contraction of the desingularized Volterra operator on `C([0, T₀], H)` glued across
  overlap with `ODE.nonautFlowGlobal`.
* `Optimization.tendsto_sSup_smoothedDampedFlow_sub`: uniform convergence of `smoothedDampedFlow`
  to `singularDampedFlow` on `[0, T]` as `δ → 0⁺`.
* `Optimization.exists_nontrivial_singularDampedFlow`: concrete `[Nontrivial H]` witness.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology

namespace Optimization

/-! ### 1. Smoothed Velocity-Slope and Equicontinuity Envelopes -/

section SmoothedEnvelopes

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_linear_smoothedDampedVel_bound [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x₀ : H) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc 0 t, ‖smoothedDampedVel r δ g x₀ u‖ ≤ C * u := by
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨0, le_rfl, fun _ hu ↦ False.elim (not_lt.2 ht (hu.1.trans_le hu.2))⟩
  · have hg_cont := continuous_of_lipschitz_bound hL hg_lip
    let acc : ℝ → H := fun s ↦
      -(r / max s δ) • smoothedDampedVel r δ g x₀ s - g (smoothedDampedFlow r δ g x₀ s)
    have hacc_cont : Continuous acc := by
      have hcoef : Continuous (fun s : ℝ ↦ -(r / max s δ)) :=
        (continuous_const.div (continuous_id.max continuous_const)
          fun s ↦ (lt_of_lt_of_le hδ (le_max_right s δ)).ne').neg
      exact (hcoef.smul (continuous_smoothedDampedVel hδ hL hg_lip x₀)).sub
        (hg_cont.comp (continuous_smoothedDampedFlow hδ hL hg_lip x₀))
    obtain ⟨sₘ, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht.le⟩
      hacc_cont.norm.continuousOn
    let M₀ : ℝ := ‖acc sₘ‖
    refine ⟨M₀, norm_nonneg _, fun u hu ↦ ?_⟩
    have hftc : smoothedDampedVel r δ g x₀ u = ∫ s in 0..u, acc s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
        (continuous_smoothedDampedVel hδ hL hg_lip x₀).continuousOn
        (fun s _ ↦ hasDerivAt_smoothedDampedVel hδ hL hg_lip x₀ s)
        (hacc_cont.intervalIntegrable 0 u)
      rw [smoothedDampedVel_zero, sub_zero] at h
      exact h.symm
    rw [hftc]
    have hint : ‖∫ s in 0..u, acc s‖ ≤ ∫ s in 0..u, M₀ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu.1.le
        (Eventually.of_forall fun s hs ↦ ?_)
        (continuous_const.intervalIntegrable 0 u)
      exact hmax ⟨hs.1.le, hs.2.trans hu.2⟩
    simpa [mul_comm] using hint

/-- Smoothed Lipschitz gradient deviation bound:
`‖g(X_δ(u)) - g(x₀)‖ ≤ L * velSlopeSup (smoothedDampedVel r δ g x₀) u * u^2 / 2` (`u > 0`). -/
theorem norm_grad_smoothedDampedFlow_sub_le [CompleteSpace H] {r δ L : ℝ} (hδ : 0 < δ)
    (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x₀ : H) {u : ℝ} (hu : 0 < u) :
    ‖g (smoothedDampedFlow r δ g x₀ u) - g x₀‖ ≤
      L * velSlopeSup (smoothedDampedVel r δ g x₀) u * u ^ 2 / 2 := by
  obtain ⟨C, _, hbd⟩ := exists_linear_smoothedDampedVel_bound hδ hL hg_lip x₀ u
  exact norm_grad_sub_init_le_half_velSlopeSup hL hg_lip hu
    (smoothedDampedFlow_zero r δ g x₀)
    (continuous_smoothedDampedFlow hδ hL hg_lip x₀).continuousOn
    (continuous_smoothedDampedVel hδ hL hg_lip x₀).continuousOn
    (fun s _ ↦ hasDerivAt_smoothedDampedFlow hδ hL hg_lip x₀ s) hbd

/-- Smoothed velocity-slope estimate at the regularization scale `u ≤ δ`:
for `r > 0`, `δ > 0`, and `L * δ^2 < 6`,
`velSlopeSup (smoothedDampedVel r δ g x₀) δ ≤ ‖g x₀‖ / (1 - L * δ^2 / 6)`. -/
theorem velSlopeSup_smoothedDampedVel_delta_le [CompleteSpace H] {r δ L : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hL : 0 ≤ L) (hLδ : L * δ ^ 2 < 6) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    velSlopeSup (smoothedDampedVel r δ g x₀) δ ≤ ‖g x₀‖ / (1 - L * δ ^ 2 / 6) := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  let X := smoothedDampedFlow r δ g x₀
  let V := smoothedDampedVel r δ g x₀
  obtain ⟨C, _, hbd⟩ := exists_linear_smoothedDampedVel_bound hδ hL hg_lip x₀ δ
  have hM_nn : 0 ≤ velSlopeSup V δ := velSlopeSup_nonneg hbd
  have hself : velSlopeSup V δ ≤ ‖g x₀‖ + L * δ ^ 2 / 6 * velSlopeSup V δ := by
    rw [velSlopeSup_le_iff hδ hbd]
    intro u hu
    let Φ : ℝ → H := fun s ↦ Real.exp (r * s / δ) • V s
    have hΦ_deriv : ∀ s ∈ Ioo 0 u, HasDerivAt Φ (-(Real.exp (r * s / δ) • g (X s))) s := by
      intro s hs
      have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (r * w / δ))
          (Real.exp (r * s / δ) * (r / δ)) s := by
        have hlin : HasDerivAt (fun w : ℝ ↦ r * w / δ) (r / δ) s := by
          simpa [one_mul] using ((hasDerivAt_id' s).const_mul r).div_const δ
        simpa [mul_comm] using hlin.exp
      refine (hexp.smul (hasDerivAt_smoothedDampedVel hδ hL hg_lip x₀ s)).congr_deriv ?_
      have hmul : Real.exp (r * s / δ) * -(r / δ) = -(Real.exp (r * s / δ) * (r / δ)) :=
        mul_neg _ _
      rw [max_eq_right (hs.2.le.trans hu.2), smul_sub, smul_smul, hmul, neg_smul]
      abel
    have hΦ_cont : Continuous Φ :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const δ)).smul
        (continuous_smoothedDampedVel hδ hL hg_lip x₀)
    have hint_cont : Continuous (fun s : ℝ ↦ -(Real.exp (r * s / δ) • g (X s))) :=
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const δ)).smul
        (hg_cont.comp (continuous_smoothedDampedFlow hδ hL hg_lip x₀))).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
      hΦ_cont.continuousOn hΦ_deriv (hint_cont.intervalIntegrable 0 u)
    have hΦ0 : Φ 0 = 0 := by simp [Φ, V]
    rw [hΦ0, sub_zero, intervalIntegral.integral_neg] at hftc
    have hV_eq : V u =
        -(Real.exp (-(r * u / δ)) • ∫ s in 0..u, Real.exp (r * s / δ) • g (X s)) := by
      have hid := congrArg (Real.exp (-(r * u / δ)) • ·) hftc.symm
      dsimp [Φ] at hid
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_neg] at hid
      exact hid
    let poly : ℝ → ℝ := fun s ↦ ‖g x₀‖ + L * velSlopeSup V δ * s ^ 2 / 2
    have hpoly_cont : Continuous poly :=
      continuous_const.add ((continuous_const.mul (continuous_id.pow 2)).div_const 2)
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (r * s / δ)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const δ)
    have hnorm_V : ‖V u‖ ≤ ∫ s in 0..u, poly s := by
      rw [hV_eq, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-(r * u / δ)) * ‖∫ s in 0..u, Real.exp (r * s / δ) • g (X s)‖
          ≤ Real.exp (-(r * u / δ)) * ∫ s in 0..u, Real.exp (r * s / δ) * poly s := by
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.norm_integral_le_of_norm_le hu.1.le
        (Eventually.of_forall fun s hs ↦ ?_)
                ((hexp_cont.mul hpoly_cont).intervalIntegrable 0 u)) (Real.exp_pos _).le
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hgs : ‖g (X s)‖ ≤ ‖g x₀‖ + ‖g (X s) - g x₀‖ := by
              simpa using norm_add_le (g x₀) (g (X s) - g x₀)
            have hgrad := norm_grad_smoothedDampedFlow_sub_le (r := r) hδ hL hg_lip x₀ hs.1
            have hmono := velSlopeSup_mono hs.1 (hs.2.trans hu.2) hbd
            exact mul_le_mul_of_nonneg_left
              (hgs.trans (add_le_add le_rfl (hgrad.trans (by gcongr)))) (Real.exp_pos _).le
        _ = ∫ s in 0..u, Real.exp (-(r * u / δ)) * (Real.exp (r * s / δ) * poly s) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ s in 0..u, poly s := by
            refine intervalIntegral.integral_mono_on hu.1.le
              ((continuous_const.mul (hexp_cont.mul hpoly_cont)).intervalIntegrable 0 u)
              (hpoly_cont.intervalIntegrable 0 u) fun s hs ↦ ?_
            rw [← mul_assoc, ← Real.exp_add]
            have hexp_le : Real.exp (-(r * u / δ) + r * s / δ) ≤ 1 := by
              rw [Real.exp_le_one_iff, show -(r * u / δ) + r * s / δ = -(r * (u - s) / δ) by ring]
              linarith [div_nonneg (mul_nonneg hr.le (sub_nonneg.2 hs.2)) hδ.le]
            have hp_nn : 0 ≤ poly s := by dsimp [poly]; positivity
            simpa using mul_le_mul_of_nonneg_right hexp_le hp_nn
    have heval : (∫ s in 0..u, poly s) = ‖g x₀‖ * u + L * velSlopeSup V δ * u ^ 3 / 6 := by
      change (∫ s in 0..u, ‖g x₀‖ + L * velSlopeSup V δ * s ^ 2 / 2) = _
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 u)
        ((Continuous.intervalIntegrable (by fun_prop) 0 u)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hsq : (∫ s in 0..u, L * velSlopeSup V δ * s ^ 2 / 2) =
          (L * velSlopeSup V δ / 2) * ∫ s in 0..u, s ^ 2 := by
        simp_rw [show ∀ s : ℝ, L * velSlopeSup V δ * s ^ 2 / 2 =
          (L * velSlopeSup V δ / 2) * s ^ 2 by intro _; ring]
        exact intervalIntegral.integral_const_mul _ _
      rw [hsq, integral_pow, zero_pow (by norm_num)]
      ring
    rw [div_le_iff₀ hu.1]
    have hu2 : u ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hu.1.le hu.2 2
    have hterm : L * velSlopeSup V δ * u ^ 3 / 6 ≤ L * δ ^ 2 / 6 * velSlopeSup V δ * u := by
      calc L * velSlopeSup V δ * u ^ 3 / 6
          = (L * u ^ 2) * (velSlopeSup V δ * u / 6) := by ring
        _ ≤ (L * δ ^ 2) * (velSlopeSup V δ * u / 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hL)
            (div_nonneg (mul_nonneg hM_nn hu.1.le) (by norm_num))
        _ = L * δ ^ 2 / 6 * velSlopeSup V δ * u := by ring
    linarith [hnorm_V.trans_eq heval]
  have hden_pos : 0 < 1 - L * δ ^ 2 / 6 := by linarith
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- Weighted integral identity for `smoothedDampedVel r δ g x₀` on `[δ, u]` (`0 < δ ≤ u`):
`u^r • X_δ'(u) = δ^r • X_δ'(δ) - ∫ s in δ..u, s^r • g(X_δ(s))`. -/
theorem rpow_smul_smoothedDampedVel_eq [CompleteSpace H] {r δ u L : ℝ} (hδ : 0 < δ)
    (hδu : δ ≤ u) (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x₀ : H) :
    u ^ r • smoothedDampedVel r δ g x₀ u =
      δ ^ r • smoothedDampedVel r δ g x₀ δ -
        ∫ s in δ..u, s ^ r • g (smoothedDampedFlow r δ g x₀ s) := by
  rcases hδu.eq_or_lt with rfl | hlt
  · simp
  · have hg_cont := continuous_of_lipschitz_bound hL hg_lip
    let Φ : ℝ → H := fun s ↦ s ^ r • smoothedDampedVel r δ g x₀ s
    have hrp_cont : ContinuousOn (fun s : ℝ ↦ s ^ r) (Icc δ u) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hδ hs.1).ne'
    have hΦ_cont : ContinuousOn Φ (Icc δ u) :=
      hrp_cont.smul (continuous_smoothedDampedVel hδ hL hg_lip x₀).continuousOn
    have hint_cont : ContinuousOn (fun s : ℝ ↦ -(s ^ r • g (smoothedDampedFlow r δ g x₀ s)))
        (Icc δ u) :=
      (hrp_cont.smul (hg_cont.comp (continuous_smoothedDampedFlow hδ hL hg_lip x₀)).continuousOn
        ).neg
    have hderiv : ∀ s ∈ Ioo δ u,
        HasDerivAt Φ (-(s ^ r • g (smoothedDampedFlow r δ g x₀ s))) s := fun s hs ↦ by
      have hs_pos : 0 < s := hδ.trans hs.1
      have hrp : HasDerivAt (fun w : ℝ ↦ w ^ r) (r * s ^ (r - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      refine (hrp.smul (hasDerivAt_smoothedDampedVel hδ hL hg_lip x₀ s)).congr_deriv ?_
      have hpow : s ^ r * -(r / s) = -(r * s ^ (r - 1)) := by
        rw [Real.rpow_sub hs_pos, Real.rpow_one]; ring
      rw [max_eq_left hs.1.le, smul_sub, smul_smul, hpow, neg_smul]
      abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hΦ_cont hderiv
      (hint_cont.intervalIntegrable_of_Icc hlt.le)
    dsimp [Φ] at hftc
    rw [intervalIntegral.integral_neg] at hftc
    have h2 := congrArg (- ·) hftc
    simp only [neg_neg, neg_sub] at h2
    rw [h2]; abel

private lemma norm_smoothedDampedVel_div_le_of_gt_delta [CompleteSpace H] {δ t u L C : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hLδ : L * δ ^ 2 < 6) {g : H → H}
    (hg_cont : Continuous g) (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H)
    (hbd : ∀ s ∈ Ioc 0 t, ‖smoothedDampedVel 3 δ g x₀ s‖ ≤ C * s)
    (hMδ : velSlopeSup (smoothedDampedVel 3 δ g x₀) δ ≤ ‖g x₀‖ / (1 - L * δ ^ 2 / 6))
    (hδu : δ < u) (hut : u ≤ t) :
    ‖smoothedDampedVel 3 δ g x₀ u‖ / u ≤
      (5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) +
        L * t ^ 2 / 12 * velSlopeSup (smoothedDampedVel 3 δ g x₀) t := by
  let X := smoothedDampedFlow 3 δ g x₀
  let V := smoothedDampedVel 3 δ g x₀
  have hu_pos : 0 < u := hδ.trans hδu
  have hden1 : 0 < 1 - L * δ ^ 2 / 6 := by linarith
  have hM_nn : 0 ≤ velSlopeSup V t := velSlopeSup_nonneg hbd
  have hid := rpow_smul_smoothedDampedVel_eq (r := 3) hδ hδu.le hL hg_lip x₀
  have hsplit : (∫ s in δ..u, s ^ (3 : ℝ) • g (X s)) =
      ((u ^ 4 - δ ^ 4) / 4) • g x₀ + ∫ s in δ..u, s ^ (3 : ℝ) • (g (X s) - g x₀) := by
    have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (3 : ℝ)) (uIcc δ u) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (3 : ℝ) • g (X s)) volume δ u :=
      (hrp.smul (hg_cont.comp (continuous_smoothedDampedFlow hδ hL hg_lip x₀)).continuousOn
        ).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (3 : ℝ) • g x₀) volume δ u :=
      (hrp.smul continuousOn_const).intervalIntegrable
    have hsub : (∫ s in δ..u, s ^ (3 : ℝ) • (g (X s) - g x₀)) =
        (∫ s in δ..u, s ^ (3 : ℝ) • g (X s)) - ∫ s in δ..u, s ^ (3 : ℝ) • g x₀ := by
      simp only [smul_sub]
      exact intervalIntegral.integral_sub hint1 hint2
    have hconst : (∫ s in δ..u, s ^ (3 : ℝ) • g x₀) = ((u ^ 4 - δ ^ 4) / 4) • g x₀ := by
      rw [intervalIntegral.integral_smul_const, integral_rpow (Or.inl (by norm_num)),
        show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      rfl
    rw [hsub, hconst]; abel
  rw [hsplit, Real.rpow_ofNat, Real.rpow_ofNat] at hid
  have hint_res := norm_integral_rpow_grad_sub_le_of_Icc (r := 3) (by norm_num) hL hδ.le
    hδu.le hg_lip (smoothedDampedFlow_zero 3 δ g x₀)
    (continuous_smoothedDampedFlow hδ hL hg_lip x₀).continuousOn
    (continuous_smoothedDampedVel hδ hL hg_lip x₀).continuousOn
    (fun s _ ↦ hasDerivAt_smoothedDampedFlow hδ hL hg_lip x₀ s)
    (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans hut⟩)
  rw [show (3 : ℝ) + 3 = (6 : ℕ) by norm_num, Real.rpow_natCast,
    show (2 : ℝ) * (6 : ℕ) = 12 by norm_num] at hint_res
  have hVδ : ‖V δ‖ ≤ (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) * δ :=
    (norm_le_velSlopeSup_mul ⟨hδ, le_rfl⟩ fun s hs ↦ hbd s ⟨hs.1, hs.2.trans (hδu.le.trans hut)⟩
      ).trans (mul_le_mul_of_nonneg_right hMδ hδ.le)
  have hnorm_u3 : u ^ 3 * ‖V u‖ ≤ δ ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) +
      (u ^ 4 - δ ^ 4) / 4 * ‖g x₀‖ + L * velSlopeSup V t * u ^ 6 / 12 := by
    have hn := congrArg (‖·‖) hid
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hu_pos.le 3)] at hn
    have hd4 : 0 ≤ (u ^ 4 - δ ^ 4) / 4 :=
      div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hδ.le hδu.le 4)) (by norm_num)
    have htri : ‖δ ^ 3 • V δ - (((u ^ 4 - δ ^ 4) / 4) • g x₀ +
        ∫ s in δ..u, s ^ (3 : ℝ) • (g (X s) - g x₀))‖ ≤
        δ ^ 3 * ‖V δ‖ + (u ^ 4 - δ ^ 4) / 4 * ‖g x₀‖ +
          ‖∫ s in δ..u, s ^ (3 : ℝ) • (g (X s) - g x₀)‖ := by
      calc _ ≤ ‖δ ^ 3 • V δ‖ + (‖((u ^ 4 - δ ^ 4) / 4) • g x₀‖ +
            ‖∫ s in δ..u, s ^ (3 : ℝ) • (g (X s) - g x₀)‖) :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hδ.le 3),
            Real.norm_of_nonneg hd4]; ring
    have h1 : δ ^ 3 * ‖V δ‖ ≤ δ ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) := by
      calc δ ^ 3 * ‖V δ‖ ≤ δ ^ 3 * ((‖g x₀‖ / (1 - L * δ ^ 2 / 6)) * δ) :=
            mul_le_mul_of_nonneg_left hVδ (pow_nonneg hδ.le 3)
        _ = δ ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) := by ring
    have hmono := velSlopeSup_mono hu_pos hut hbd
    have h2 : L * velSlopeSup V u * u ^ 6 / 12 ≤ L * velSlopeSup V t * u ^ 6 / 12 := by gcongr
    dsimp [X, V] at hn htri h1 h2 ⊢
    linarith
  rw [div_le_iff₀ hu_pos]
  have hu4_pos : 0 < u ^ 4 := pow_pos hu_pos 4
  have hd_le1 : δ ^ 4 / u ^ 4 ≤ 1 := (div_le_one hu4_pos).2 (pow_le_pow_left₀ hδ.le hδu.le 4)
  have hc_le : (u ^ 4 - δ ^ 4) / (4 * u ^ 4) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow_nonneg hδ.le 4]
  have hsum_coef : δ ^ 4 / u ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) +
      (u ^ 4 - δ ^ 4) / (4 * u ^ 4) * ‖g x₀‖ ≤
      (5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) := by
    have ha := mul_le_mul_of_nonneg_right hd_le1
      (show 0 ≤ ‖g x₀‖ / (1 - L * δ ^ 2 / 6) by positivity)
    have hb := mul_le_mul_of_nonneg_right hc_le (norm_nonneg (g x₀))
    have hid_alg : 1 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) + 1 / 4 * ‖g x₀‖ =
        (5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) := by
      field_simp [hden1.ne']; ring
    linarith
  have hu2 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu_pos.le hut 2
  have hterm2 : L * velSlopeSup V t * u ^ 2 / 12 ≤ L * t ^ 2 / 12 * velSlopeSup V t := by
    calc L * velSlopeSup V t * u ^ 2 / 12 = (L * u ^ 2) * (velSlopeSup V t / 12) := by ring
      _ ≤ (L * t ^ 2) * (velSlopeSup V t / 12) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hL) (by positivity)
      _ = L * t ^ 2 / 12 * velSlopeSup V t := by ring
  have hdiv_u3 : ‖V u‖ ≤ (δ ^ 4 / u ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) +
      (u ^ 4 - δ ^ 4) / (4 * u ^ 4) * ‖g x₀‖ + L * velSlopeSup V t * u ^ 2 / 12) * u := by
    have hmul : u ^ 3 * ‖V u‖ ≤ u ^ 3 * ((δ ^ 4 / u ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) +
        (u ^ 4 - δ ^ 4) / (4 * u ^ 4) * ‖g x₀‖ + L * velSlopeSup V t * u ^ 2 / 12) * u) := by
      have hrhs : u ^ 3 * ((δ ^ 4 / u ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) +
          (u ^ 4 - δ ^ 4) / (4 * u ^ 4) * ‖g x₀‖ + L * velSlopeSup V t * u ^ 2 / 12) * u) =
          δ ^ 4 * (‖g x₀‖ / (1 - L * δ ^ 2 / 6)) + (u ^ 4 - δ ^ 4) / 4 * ‖g x₀‖ +
            L * velSlopeSup V t * u ^ 6 / 12 := by
        field_simp [hu_pos.ne']
      rw [hrhs]; exact hnorm_u3
    exact le_of_mul_le_mul_left hmul (pow_pos hu_pos 3)
  exact hdiv_u3.trans (mul_le_mul_of_nonneg_right (add_le_add hsum_coef hterm2) hu_pos.le)

/-- Smoothed velocity-slope bound across `(0, t]` (`0 < δ < t`, `L * δ^2 < 6`, `L * t^2 < 12`,
`r = 3`):
`velSlopeSup (smoothedDampedVel 3 δ g x₀) t ≤
  (5 - L * δ^2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ^2 / 6) * (1 - L * t^2 / 12))`. -/
theorem velSlopeSup_smoothedDampedVel_le [CompleteSpace H] {δ t L : ℝ} (hδ : 0 < δ)
    (hδt : δ < t) (hL : 0 ≤ L) (hLδ : L * δ ^ 2 < 6) (hLt : L * t ^ 2 < 12) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    velSlopeSup (smoothedDampedVel 3 δ g x₀) t ≤
      (5 - L * δ ^ 2 / 6) * ‖g x₀‖ /
        (4 * (1 - L * δ ^ 2 / 6) * (1 - L * t ^ 2 / 12)) := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  let V := smoothedDampedVel 3 δ g x₀
  have ht : 0 < t := hδ.trans hδt
  obtain ⟨C, _, hbd⟩ := exists_linear_smoothedDampedVel_bound hδ hL hg_lip x₀ t
  have hbd_δ : ∀ s ∈ Ioc 0 δ, ‖V s‖ ≤ C * s := fun s hs ↦ hbd s ⟨hs.1, hs.2.trans hδt.le⟩
  have hMδ := velSlopeSup_smoothedDampedVel_delta_le (r := 3) (by norm_num) hδ hL hLδ hg_lip x₀
  have hden1 : 0 < 1 - L * δ ^ 2 / 6 := by linarith
  have hden2 : 0 < 1 - L * t ^ 2 / 12 := by linarith
  have hM_nn : 0 ≤ velSlopeSup V t := velSlopeSup_nonneg hbd
  have hself : velSlopeSup V t ≤
      (5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) +
        L * t ^ 2 / 12 * velSlopeSup V t := by
    rw [velSlopeSup_le_iff ht hbd]
    intro u hu
    rcases le_or_gt u δ with huδ | hδu
    · have h1 : ‖V u‖ / u ≤ velSlopeSup V δ :=
        le_csSup (bddAbove_velSlopeImage hbd_δ) ⟨u, ⟨hu.1, huδ⟩, rfl⟩
      have h2 : ‖g x₀‖ / (1 - L * δ ^ 2 / 6) ≤
          (5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) := by
        rw [div_le_div_iff₀ hden1 (by positivity)]
        nlinarith [show 0 ≤ (1 - L * δ ^ 2 / 6) * ‖g x₀‖ by positivity]
      exact (h1.trans hMδ).trans (h2.trans (le_add_of_nonneg_right (by positivity)))
    · exact norm_smoothedDampedVel_div_le_of_gt_delta hδ hL hLδ hg_cont hg_lip x₀ hbd hMδ hδu hu.2
  rw [show 4 * (1 - L * δ ^ 2 / 6) * (1 - L * t ^ 2 / 12) =
    (4 * (1 - L * δ ^ 2 / 6)) * (1 - L * t ^ 2 / 12) by ring,
    le_div_iff₀ (mul_pos (by positivity) hden2)]
  have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ 4 * (1 - L * δ ^ 2 / 6))
  have hsimp : 4 * (1 - L * δ ^ 2 / 6) *
      ((5 - L * δ ^ 2 / 6) * ‖g x₀‖ / (4 * (1 - L * δ ^ 2 / 6)) +
        L * t ^ 2 / 12 * velSlopeSup V t) =
      (5 - L * δ ^ 2 / 6) * ‖g x₀‖ +
        4 * (1 - L * δ ^ 2 / 6) * (L * t ^ 2 / 12) * velSlopeSup V t := by
    field_simp [hden1.ne']
  nlinarith

/-- Uniform velocity and displacement bounds (Arzelà–Ascoli equicontinuity and uniform boundedness)
for `{smoothedDampedFlow 3 δ g x₀ | 0 < δ ≤ √(3 / L)}` on `[0, √(6 / L)]` (`L > 0`). -/
theorem norm_smoothedDampedVel_and_flow_le_on_Icc [CompleteSpace H] {δ L : ℝ} (hL : 0 < L)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.sqrt (3 / L)) {g : H → H}
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H)
    {t : ℝ} (ht : t ∈ Icc 0 (Real.sqrt (6 / L))) :
    ‖smoothedDampedVel 3 δ g x₀ t‖ ≤ 5 * Real.sqrt (6 / L) * ‖g x₀‖ ∧
      ‖smoothedDampedFlow 3 δ g x₀ t‖ ≤ ‖x₀‖ + 30 * ‖g x₀‖ / L := by
  let T₆ : ℝ := Real.sqrt (6 / L)
  have hT₆_pos : 0 < T₆ := Real.sqrt_pos.2 (div_pos (by norm_num) hL)
  have hδ2 : L * δ ^ 2 ≤ 3 := by
    have hsq : δ ^ 2 ≤ (Real.sqrt (3 / L)) ^ 2 := pow_le_pow_left₀ hδ0.le hδ 2
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hL.le)] at hsq
    calc L * δ ^ 2 ≤ L * (3 / L) := mul_le_mul_of_nonneg_left hsq hL.le
      _ = 3 := mul_div_cancel₀ 3 hL.ne'
  have hδ_lt_T₆ : δ < T₆ := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ hL]
    linarith
  have hLT₆ : L * T₆ ^ 2 = 6 := by
    dsimp [T₆]
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hL.le), mul_div_cancel₀ 6 hL.ne']
  have hMT₆ : velSlopeSup (smoothedDampedVel 3 δ g x₀) T₆ ≤ 5 * ‖g x₀‖ := by
    have hle := velSlopeSup_smoothedDampedVel_le hδ0 hδ_lt_T₆ hL.le (by linarith) (by linarith)
      hg_lip x₀
    rw [hLT₆] at hle
    refine hle.trans ?_
    have hden : 0 < 4 * (1 - L * δ ^ 2 / 6) * (1 - 6 / 12) := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [norm_nonneg (g x₀)]
  obtain ⟨C, _, hbd⟩ := exists_linear_smoothedDampedVel_bound (r := 3) hδ0 hL.le hg_lip x₀ T₆
  have hvel_le : ∀ s ∈ Icc 0 T₆, ‖smoothedDampedVel 3 δ g x₀ s‖ ≤ 5 * T₆ * ‖g x₀‖ := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp only [smoothedDampedVel_zero, norm_zero]; positivity
    · calc ‖smoothedDampedVel 3 δ g x₀ s‖
          ≤ velSlopeSup (smoothedDampedVel 3 δ g x₀) T₆ * s :=
            norm_le_velSlopeSup_mul ⟨hs_pos, hs.2⟩ hbd
        _ ≤ (5 * ‖g x₀‖) * T₆ :=
            mul_le_mul hMT₆ hs.2 hs_pos.le (by positivity)
        _ = 5 * T₆ * ‖g x₀‖ := by ring
  refine ⟨hvel_le t ht, ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [smoothedDampedFlow_zero, le_add_iff_nonneg_right]; positivity
  · have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      (continuous_smoothedDampedFlow (r := 3) hδ0 hL.le hg_lip x₀).continuousOn
      (fun s _ ↦ hasDerivAt_smoothedDampedFlow (r := 3) hδ0 hL.le hg_lip x₀ s)
      ((continuous_smoothedDampedVel (r := 3) hδ0 hL.le hg_lip x₀).intervalIntegrable 0 t)).symm
    rw [smoothedDampedFlow_zero] at hftc
    have hpos_eq : smoothedDampedFlow 3 δ g x₀ t =
        x₀ + ∫ s in 0..t, smoothedDampedVel 3 δ g x₀ s := eq_add_of_sub_eq' hftc
    rw [hpos_eq]
    have hint : ‖∫ s in 0..t, smoothedDampedVel 3 δ g x₀ s‖ ≤ ∫ s in 0..t, 5 * T₆ * ‖g x₀‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
        (Eventually.of_forall fun s hs ↦ ?_)
        (continuous_const.intervalIntegrable 0 t)
      exact hvel_le s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have htT : t * (5 * T₆ * ‖g x₀‖) ≤ T₆ * (5 * T₆ * ‖g x₀‖) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hT2 : T₆ * (5 * T₆ * ‖g x₀‖) = 30 * ‖g x₀‖ / L := by
      have hsq : T₆ ^ 2 = 6 / L := Real.sq_sqrt (div_nonneg (by norm_num) hL.le)
      calc T₆ * (5 * T₆ * ‖g x₀‖) = 5 * T₆ ^ 2 * ‖g x₀‖ := by ring
        _ = 30 * ‖g x₀‖ / L := by rw [hsq]; ring
    calc ‖x₀ + ∫ s in 0..t, smoothedDampedVel 3 δ g x₀ s‖
        ≤ ‖x₀‖ + ‖∫ s in 0..t, smoothedDampedVel 3 δ g x₀ s‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 30 * ‖g x₀‖ / L := add_le_add le_rfl (hint.trans (htT.trans_eq hT2))

end SmoothedEnvelopes

/-! ### 4. Global Existence, Uniqueness, and Quantitative Uniform Convergence `X_δ → X` -/

section GlobalExistence

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Characteristic short-time contraction horizon `T₀(r, L) = √((r + 1) / max L 1)`. -/
def localSingularHorizon (r L : ℝ) : ℝ :=
  Real.sqrt ((r + 1) / max L 1)

/-- Defining formula for `Optimization.localSingularHorizon`. -/
theorem localSingularHorizon_def (r L : ℝ) :
    localSingularHorizon r L = Real.sqrt ((r + 1) / max L 1) := rfl

private lemma localSingularHorizon_pos {r : ℝ} (hr : 0 < r) (L : ℝ) :
    0 < localSingularHorizon r L :=
  Real.sqrt_pos.2 (div_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_right L 1)))

private lemma mul_localSingularHorizon_sq_le {r : ℝ} (hr : 0 < r) (L : ℝ) :
    L * (localSingularHorizon r L) ^ 2 ≤ r + 1 := by
  rw [localSingularHorizon_def, Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
  rcases le_or_gt L 0 with hL0 | hLpos
  · linarith [mul_nonpos_of_nonpos_of_nonneg hL0
      (div_nonneg (by linarith : 0 ≤ r + 1) (by positivity : 0 ≤ max L 1))]
  · calc L * ((r + 1) / max L 1) ≤ max L 1 * ((r + 1) / max L 1) :=
          mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity)
      _ = r + 1 := mul_div_cancel₀ _ (by positivity)

private def localVelMap (r : ℝ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (g : H → H)
    (γ : C(Icc (0 : ℝ) T₀, H)) (v : ℝ) : H :=
  -((projIcc (0 : ℝ) T₀ hT₀ v : ℝ) •
    ∫ s in (0 : ℝ)..1,
      ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) •
        g (γ (projIcc 0 T₀ hT₀
          ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * (projIcc (0 : ℝ) T₀ hT₀ v : ℝ)))))

private lemma continuous_localVelMap {r T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 ≤ T₀) {g : H → H}
    (hg : Continuous g) (γ : C(Icc (0 : ℝ) T₀, H)) :
    Continuous (localVelMap r hT₀ g γ) := by
  let F : ℝ → ℝ → H := fun v s ↦
    ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) •
      g (γ (projIcc 0 T₀ hT₀
        ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * (projIcc (0 : ℝ) T₀ hT₀ v : ℝ))))
  have hps : Continuous (fun q : ℝ × ℝ ↦ (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  have hpv : Continuous (fun q : ℝ × ℝ ↦ (projIcc (0 : ℝ) T₀ hT₀ q.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hF : Continuous F.uncurry :=
    (hps.rpow_const fun _ ↦ Or.inr hr.le).smul
      (hg.comp (γ.continuous.comp (continuous_projIcc.comp (hps.mul hpv))))
  have hint : Continuous (fun v : ℝ ↦ ∫ s in (0 : ℝ)..1, F v s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  exact ((continuous_subtype_val.comp continuous_projIcc).smul hint).neg

private def localVolterraOp [CompleteSpace H] (r : ℝ) {T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 ≤ T₀)
    {g : H → H} (hg : Continuous g) (x₀ : H) (γ : C(Icc (0 : ℝ) T₀, H)) : C(Icc (0 : ℝ) T₀, H) :=
  ⟨fun t ↦ x₀ + ∫ v in (0 : ℝ)..(t : ℝ), localVelMap r hT₀ g γ v,
    continuous_const.add ((Differentiable.continuous fun w ↦
      ((continuous_localVelMap hr hT₀ hg γ).integral_hasStrictDerivAt 0 w
        ).hasDerivAt.differentiableAt).comp continuous_subtype_val)⟩

private lemma norm_localVelMap_sub_le {r T₀ L : ℝ} (hr : 0 < r) (hT₀ : 0 ≤ T₀)
    (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (γ₁ γ₂ : C(Icc (0 : ℝ) T₀, H)) {v : ℝ} (hv : v ∈ Icc 0 T₀) :
    ‖localVelMap r hT₀ g γ₁ v - localVelMap r hT₀ g γ₂ v‖ ≤
      L * v / (r + 1) * ‖γ₁ - γ₂‖ := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  dsimp [localVelMap]
  rw [projIcc_of_mem hT₀ hv, neg_sub_neg, ← smul_sub]
  let pt : ℝ → Icc (0 : ℝ) T₀ := fun s ↦
    projIcc 0 T₀ hT₀ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * v)
  have hpt_cont : Continuous pt :=
    continuous_projIcc.comp ((continuous_subtype_val.comp continuous_projIcc).mul continuous_const)
  have hint1 : IntervalIntegrable
      (fun s ↦ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) • g (γ₁ (pt s))) volume 0 1 :=
    (((continuous_subtype_val.comp continuous_projIcc).rpow_const fun _ ↦ Or.inr hr.le).smul
      (hg_cont.comp (γ₁.continuous.comp hpt_cont))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s ↦ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) • g (γ₂ (pt s))) volume 0 1 :=
    (((continuous_subtype_val.comp continuous_projIcc).rpow_const fun _ ↦ Or.inr hr.le).smul
      (hg_cont.comp (γ₂.continuous.comp hpt_cont))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint2 hint1, norm_smul, Real.norm_of_nonneg hv.1]
  have hint_le : ‖∫ s in (0 : ℝ)..1,
      (((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) • g (γ₂ (pt s)) -
        ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) • g (γ₁ (pt s)))‖ ≤
      ∫ s in (0 : ℝ)..1, s ^ r * (L * ‖γ₁ - γ₂‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun s hs ↦ ?_)
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).intervalIntegrable).mul_const _)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [← smul_sub, projIcc_of_mem zero_le_one hs_mem, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), norm_sub_rev (g (γ₂ _))]
    have hpt : ‖γ₁ (pt s) - γ₂ (pt s)‖ ≤ ‖γ₁ - γ₂‖ := ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) _
    exact mul_le_mul_of_nonneg_left ((hg_lip _ _).trans (mul_le_mul_of_nonneg_left hpt hL))
      (Real.rpow_nonneg hs.1.le _)
  have heval : (∫ s in (0 : ℝ)..1, s ^ r * (L * ‖γ₁ - γ₂‖)) = L * ‖γ₁ - γ₂‖ / (r + 1) := by
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    ring
  calc v * ‖∫ s in (0 : ℝ)..1, _‖ ≤ v * (L * ‖γ₁ - γ₂‖ / (r + 1)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq heval) hv.1
    _ = L * v / (r + 1) * ‖γ₁ - γ₂‖ := by ring

private lemma contractingWith_localVolterraOp [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_cont : Continuous g) (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x₀ : H) :
    ContractingWith (1 / 2)
      (localVolterraOp r hr (localSingularHorizon_pos hr L).le hg_cont x₀) := by
  let T₀ := localSingularHorizon r L
  have hT₀ : 0 ≤ T₀ := (localSingularHorizon_pos hr L).le
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  rw [ContinuousMap.sub_apply]
  dsimp [localVolterraOp]
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((continuous_localVelMap hr hT₀ hg_cont γ₁).intervalIntegrable 0 t)
    ((continuous_localVelMap hr hT₀ hg_cont γ₂).intervalIntegrable 0 t)]
  have hint_le : ‖∫ v in (0 : ℝ)..(t : ℝ), (localVelMap r hT₀ g γ₁ v - localVelMap r hT₀ g γ₂ v)‖ ≤
      ∫ v in (0 : ℝ)..(t : ℝ), L * v / (r + 1) * ‖γ₁ - γ₂‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Eventually.of_forall fun v hv ↦ ?_)
      ((((continuous_const.mul continuous_id').div_const (r + 1)).mul continuous_const
        ).intervalIntegrable 0 t)
    exact norm_localVelMap_sub_le hr hT₀ hL hg_lip γ₁ γ₂ ⟨hv.1.le, hv.2.trans t.2.2⟩
  have heval : (∫ v in (0 : ℝ)..(t : ℝ), L * v / (r + 1) * ‖γ₁ - γ₂‖) =
      L * (t : ℝ) ^ 2 / (2 * (r + 1)) * ‖γ₁ - γ₂‖ := by
    simp_rw [show ∀ v : ℝ, L * v / (r + 1) * ‖γ₁ - γ₂‖ =
      (L * ‖γ₁ - γ₂‖ / (r + 1)) * v by intro _; ring]
    rw [intervalIntegral.integral_const_mul, integral_id]
    have : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  have ht2 : L * (t : ℝ) ^ 2 ≤ r + 1 := by
    have hsq : (t : ℝ) ^ 2 ≤ T₀ ^ 2 := pow_le_pow_left₀ t.2.1 t.2.2 2
    exact (mul_le_mul_of_nonneg_left hsq hL).trans (mul_localSingularHorizon_sq_le hr L)
  have hcoef : L * (t : ℝ) ^ 2 / (2 * (r + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact (hint_le.trans_eq heval).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

private lemma localVelMap_eq_rpow_integral {r T₀ : ℝ} (hT₀ : 0 ≤ T₀) {g : H → H}
    (γ : C(Icc (0 : ℝ) T₀, H)) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ T₀) :
    localVelMap r hT₀ g γ t =
      -(t ^ (-r) • ∫ u in (0 : ℝ)..t, (max u 0) ^ r • g (γ (projIcc 0 T₀ hT₀ u))) := by
  have ht_mem : t ∈ Icc (0 : ℝ) T₀ := ⟨ht_pos.le, ht_le⟩
  let f : ℝ → H := fun u ↦ (max u 0) ^ r • g (γ (projIcc 0 T₀ hT₀ u))
  have hsub : t • ∫ s in (0 : ℝ)..1,
      ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) •
        g (γ (projIcc 0 T₀ hT₀ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * t))) =
      t ^ (-r) • (t • ∫ s in (0 : ℝ)..1, f (s * t)) := by
    have hcongr : EqOn
        (fun s : ℝ ↦ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ^ r) •
          g (γ (projIcc 0 T₀ hT₀ ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * t))))
        (fun s : ℝ ↦ t ^ (-r) • f (s * t)) (uIcc 0 1) := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hst_nn : 0 ≤ s * t := mul_nonneg hs.1 ht_pos.le
      dsimp [f]
      rw [projIcc_of_mem zero_le_one hs, max_eq_left hst_nn,
        Real.mul_rpow hs.1 ht_pos.le, smul_smul]
      have h1 : t ^ (-r) * t ^ r = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      have hcancel : t ^ (-r) * (s ^ r * t ^ r) = s ^ r := by
        calc t ^ (-r) * (s ^ r * t ^ r) = s ^ r * (t ^ (-r) * t ^ r) := by ring
          _ = s ^ r := by rw [h1, mul_one]
      rw [hcancel]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul,
      smul_smul, mul_comm t (t ^ (-r)), ← smul_smul]
  dsimp [localVelMap]
  rw [projIcc_of_mem hT₀ ht_mem, hsub, intervalIntegral.smul_integral_comp_mul_right]
  simp [f]

private lemma hasDerivAt_localVelMap [CompleteSpace H] {r T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 ≤ T₀)
    {g : H → H} (hg : Continuous g) (γ : C(Icc (0 : ℝ) T₀, H)) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (localVelMap r hT₀ g γ)
      (-(r / t) • localVelMap r hT₀ g γ t - g (γ ⟨t, Ioo_subset_Icc_self ht⟩)) t := by
  let f : ℝ → H := fun u ↦ (max u 0) ^ r • g (γ (projIcc 0 T₀ hT₀ u))
  have hf_cont : Continuous f :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hr.le).smul
      (hg.comp (γ.continuous.comp continuous_projIcc))
  have hint_deriv : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, f u) (f t) t :=
    (hf_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hrp_deriv : HasDerivAt (fun w : ℝ ↦ w ^ (-r)) (-r * t ^ (-r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hprod := (hrp_deriv.smul hint_deriv).neg
  have hEq : localVelMap r hT₀ g γ =ᶠ[𝓝 t]
      fun w ↦ -(w ^ (-r) • ∫ u in (0 : ℝ)..w, f u) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
    exact localVelMap_eq_rpow_integral hT₀ γ hw.1 hw.2.le
  refine (hprod.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [localVelMap_eq_rpow_integral hT₀ γ ht.1 ht.2.le]
  dsimp [f]
  have ht_mem : t ∈ Icc (0 : ℝ) T₀ := Ioo_subset_Icc_self ht
  have hp_eq : projIcc 0 T₀ hT₀ t = ⟨t, ht_mem⟩ := by ext; simp [projIcc_of_mem hT₀ ht_mem]
  have hc1 : t ^ (-r) * t ^ r = 1 := by
    rw [← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero]
  have hc2 : -(r / t) * t ^ (-r) = -r * t ^ (-r - 1) := by
    have htp : t⁻¹ * t ^ (-r) = t ^ (-r - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht.1]
      congr 1; ring
    calc -(r / t) * t ^ (-r) = -r * (t⁻¹ * t ^ (-r)) := by ring
      _ = -r * t ^ (-r - 1) := by rw [htp]
  rw [max_eq_left ht.1.le, hp_eq, neg_add, smul_smul, hc1, one_smul, ← hc2, ← smul_smul, smul_neg]
  abel

/-- Existence of a global solution `(X, X')` to `IsSingularDampedGradSol r g x₀` for any `r > 0`
and `L`-Lipschitz `g : H → H` (`0 ≤ L`) on a complete normed space `H`. -/
theorem exists_isSingularDampedGradSol [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    ∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X' := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  let T₀ := localSingularHorizon r L
  have hT₀_pos : 0 < T₀ := localSingularHorizon_pos hr L
  have hT₀ : 0 ≤ T₀ := hT₀_pos.le
  have : Nonempty (Icc (0 : ℝ) T₀) := ⟨⟨0, left_mem_Icc.2 hT₀⟩⟩
  have hcontr := contractingWith_localVolterraOp hr hL hg_cont hg_lip x₀
  let γ := ContractingWith.fixedPoint
    (localVolterraOp r hr hT₀ hg_cont x₀) hcontr
  have hfp : localVolterraOp r hr hT₀ hg_cont x₀ γ = γ :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  let V₀ : ℝ → H := localVelMap r hT₀ g γ
  have hV₀_cont : Continuous V₀ := continuous_localVelMap hr hT₀ hg_cont γ
  let X₀ : ℝ → H := fun t ↦ x₀ + ∫ v in (0 : ℝ)..t, V₀ v
  have hX₀_deriv : ∀ t : ℝ, HasDerivAt X₀ (V₀ t) t := fun t ↦
    (hV₀_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
  have hX₀_eq_γ : ∀ t : Icc (0 : ℝ) T₀, X₀ t = γ t := fun t ↦ by
    simpa [X₀, V₀, localVolterraOp] using congrArg (fun f : C(Icc (0 : ℝ) T₀, H) ↦ f t) hfp
  let t₁ : ℝ := T₀ / 2
  have ht₁_pos : 0 < t₁ := half_pos hT₀_pos
  have ht₁_mem : t₁ ∈ Ioo 0 T₀ := ⟨ht₁_pos, half_lt_self hT₀_pos⟩
  let S_tail : ℝ → H × H :=
    ODE.nonautFlowGlobal (smoothedDampedField r t₁ g) t₁ (X₀ t₁, V₀ t₁)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S_tail (smoothedDampedField r t₁ g t (S_tail t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal (continuous_uncurry_smoothedDampedField ht₁_pos hg_cont)
      (norm_smoothedDampedField_sub_le ht₁_pos hL hg_lip) t₁ (X₀ t₁, V₀ t₁)
  have hoverlap : ∀ t ∈ Icc t₁ T₀, (X₀ t, V₀ t) = S_tail t := fun t ht ↦ by
    have ht₁_Icc : t₁ ∈ Icc t₁ T₀ := ⟨le_rfl, ht₁_mem.2.le⟩
    have h1 := eq_nonautFlow_on_Icc_of_damped_ode ht₁_pos ht₁_mem.2.le hL hg_lip
      (Differentiable.continuous fun s ↦ (hX₀_deriv s).differentiableAt).continuousOn
      hV₀_cont.continuousOn
      (fun s _ ↦ hX₀_deriv s)
      (fun s hs ↦ by
        have hs_Ioo : s ∈ Ioo 0 T₀ := ⟨ht₁_pos.trans hs.1, hs.2⟩
        have hγs : γ ⟨s, Ioo_subset_Icc_self hs_Ioo⟩ = X₀ s :=
          (hX₀_eq_γ ⟨s, Ioo_subset_Icc_self hs_Ioo⟩).symm
        simpa only [V₀, hγs] using hasDerivAt_localVelMap hr hT₀ hg_cont γ hs_Ioo) ht
    have h2 := ODE.nonautFlowGlobal_eq_nonautFlow ht₁_Icc ht
      (continuous_uncurry_smoothedDampedField (r := r) ht₁_pos hg_cont).continuousOn
      (fun τ _ ↦ norm_smoothedDampedField_sub_le (r := r) ht₁_pos hL hg_lip τ) (X₀ t₁, V₀ t₁)
    exact h1.trans h2.symm
  let X : ℝ → H := fun t ↦ if t ≤ t₁ then X₀ t else (S_tail t).1
  let X' : ℝ → H := fun t ↦ if t ≤ t₁ then V₀ t else (S_tail t).2
  have hX_eq_X₀ : ∀ t ≤ T₀, X t = X₀ t := fun t ht ↦ by
    dsimp [X]
    split_ifs with hle
    · rfl
    · exact (congrArg Prod.fst (hoverlap t ⟨ le_of_not_ge hle, ht ⟩)).symm
  have hX'_eq_V₀ : ∀ t ≤ T₀, X' t = V₀ t := fun t ht ↦ by
    dsimp [X']
    split_ifs with hle
    · rfl
    · exact (congrArg Prod.snd (hoverlap t ⟨ le_of_not_ge hle, ht ⟩)).symm
  have hX_eq_S : ∀ t ≥ t₁, X t = (S_tail t).1 := fun t ht ↦ by
    dsimp [X]
    split_ifs with hle
    · rw [le_antisymm hle ht]; simp [S_tail, ODE.nonautFlowGlobal_init]
    · rfl
  have hX'_eq_S : ∀ t ≥ t₁, X' t = (S_tail t).2 := fun t ht ↦ by
    dsimp [X']
    split_ifs with hle
    · rw [le_antisymm hle ht]; simp [S_tail, ODE.nonautFlowGlobal_init]
    · rfl
  have hS_fst_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (S_tail s).1) (S_tail t).2 t := fun t ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', smoothedDampedField_fst] using
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
  have hS_snd_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (S_tail s).2)
      (-(r / max t t₁) • (S_tail t).2 - g (S_tail t).1) t := fun t ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', smoothedDampedField_snd] using
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
  have hX_deriv_all : ∀ t ≥ 0, HasDerivAt X (X' t) t := fun t _ ↦ by
    rcases lt_or_ge t T₀ with htT₀ | htT₀
    · rw [hX'_eq_V₀ t htT₀.le]
      exact (hX₀_deriv t).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds htT₀] with s hs using hX_eq_X₀ s hs.le)
    · have htt₁ : t₁ < t := ht₁_mem.2.trans_le htT₀
      rw [hX'_eq_S t htt₁.le]
      exact (hS_fst_deriv t).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds htt₁] with s hs using hX_eq_S s hs.le)
  have hX'_deriv_pos : ∀ t > 0, HasDerivAt X' (-(r / t) • X' t - g (X t)) t := fun t ht ↦ by
    rcases lt_or_ge t T₀ with htT₀ | htT₀
    · have ht_Ioo : t ∈ Ioo 0 T₀ := ⟨ht, htT₀⟩
      have hd : HasDerivAt V₀ (-(r / t) • V₀ t - g (γ ⟨t, Ioo_subset_Icc_self ht_Ioo⟩)) t :=
        hasDerivAt_localVelMap hr hT₀ hg_cont γ ht_Ioo
      have hγt : γ ⟨t, Ioo_subset_Icc_self ht_Ioo⟩ = X t := by
        rw [← hX₀_eq_γ ⟨t, Ioo_subset_Icc_self ht_Ioo⟩, hX_eq_X₀ t htT₀.le]
      rw [hγt, ← hX'_eq_V₀ t htT₀.le] at hd
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds htT₀] with s hs using hX'_eq_V₀ s hs.le)
    · have htt₁ : t₁ < t := ht₁_mem.2.trans_le htT₀
      have hd := hS_snd_deriv t
      rw [max_eq_left htt₁.le, ← hX_eq_S t htt₁.le, ← hX'_eq_S t htt₁.le] at hd
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds htt₁] with s hs using hX'_eq_S s hs.le)
  refine ⟨X, X', ?_, ?_, ?_, ?_, fun t ht ↦ (hX_deriv_all t ht).hasDerivWithinAt, fun t ht ↦ ?_⟩
  · rw [hX_eq_X₀ 0 hT₀]; simp [X₀]
  · rw [hX'_eq_V₀ 0 hT₀]; simp [V₀, localVelMap]
  · exact fun t ht ↦ (hX_deriv_all t ht).continuousAt.continuousWithinAt
  · refine fun t ht ↦ ?_
    rcases lt_or_ge t T₀ with htT₀ | htT₀
    · exact (hV₀_cont.continuousAt.congr (by
        filter_upwards [Iio_mem_nhds htT₀] with s hs using (hX'_eq_V₀ s hs.le).symm
        )).continuousWithinAt
    · have htt₁ : t₁ < t := ht₁_mem.2.trans_le htT₀
      exact ((hS_snd_deriv t).continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds htt₁] with s hs using (hX'_eq_S s hs.le).symm
        )).continuousWithinAt
  · have hd := hX'_deriv_pos t ht
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, neg_smul]; abel

/-- Canonical global trajectory `X(t)` of the singular damped equation
`X''(t) + (r / t) • X'(t) + g(X(t)) = 0` (`t > 0`) with `X(0) = x₀`, `X'(0) = 0` (extended by
`x₀` when no solution exists or for `t < 0`). -/
def singularDampedFlow (r : ℝ) (g : H → H) (x₀ : H) (t : ℝ) : H :=
  @dite _ (∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X') (Classical.propDecidable _)
    (fun h ↦ if 0 ≤ t then Classical.choose h t else x₀) (fun _ ↦ x₀)

/-- Defining formula for `Optimization.singularDampedFlow`. -/
theorem singularDampedFlow_def (r : ℝ) (g : H → H) (x₀ : H) (t : ℝ) :
    singularDampedFlow r g x₀ t =
      @dite _ (∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X') (Classical.propDecidable _)
        (fun h ↦ if 0 ≤ t then Classical.choose h t else x₀) (fun _ ↦ x₀) := rfl

/-- Canonical velocity `X'(t)` paired with `Optimization.singularDampedFlow`. -/
def singularDampedVel (r : ℝ) (g : H → H) (x₀ : H) (t : ℝ) : H :=
  @dite _ (∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X') (Classical.propDecidable _)
    (fun h ↦ if 0 ≤ t then Classical.choose (Classical.choose_spec h) t else 0) (fun _ ↦ 0)

/-- Defining formula for `Optimization.singularDampedVel`. -/
theorem singularDampedVel_def (r : ℝ) (g : H → H) (x₀ : H) (t : ℝ) :
    singularDampedVel r g x₀ t =
      @dite _ (∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X') (Classical.propDecidable _)
        (fun h ↦ if 0 ≤ t then Classical.choose (Classical.choose_spec h) t else 0)
        (fun _ ↦ 0) := rfl

/-- Initial value `singularDampedFlow r g x₀ 0 = x₀`. -/
@[simp]
theorem singularDampedFlow_zero (r : ℝ) (g : H → H) (x₀ : H) :
    singularDampedFlow r g x₀ 0 = x₀ := by
  rw [singularDampedFlow_def]
  by_cases h : ∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X'
  · rw [dite_eq_left h, ite_eq_left (le_refl (0 : ℝ))]
    exact (Classical.choose_spec (Classical.choose_spec h)).init_pos
  · rw [dite_eq_right h]

/-- Initial velocity `singularDampedVel r g x₀ 0 = 0`. -/
@[simp]
theorem singularDampedVel_zero (r : ℝ) (g : H → H) (x₀ : H) :
    singularDampedVel r g x₀ 0 = 0 := by
  rw [singularDampedVel_def]
  by_cases h : ∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X'
  · rw [dite_eq_left h, ite_eq_left (le_refl (0 : ℝ))]
    exact (Classical.choose_spec (Classical.choose_spec h)).init_vel
  · rw [dite_eq_right h]

/-- For every `r > 0` and `L`-Lipschitz `g : H → H` (`0 ≤ L`),
`(singularDampedFlow r g x₀, singularDampedVel r g x₀)` solves `IsSingularDampedGradSol r g x₀`. -/
theorem isSingularDampedGradSol_singularDampedFlow [CompleteSpace H] {r L : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    IsSingularDampedGradSol r g x₀ (singularDampedFlow r g x₀) (singularDampedVel r g x₀) := by
  have hex := exists_isSingularDampedGradSol hr hL hg_lip x₀
  let X₁ := Classical.choose hex
  let V₁ := Classical.choose (Classical.choose_spec hex)
  have hsol : IsSingularDampedGradSol r g x₀ X₁ V₁ :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hX_eq : EqOn (singularDampedFlow r g x₀) X₁ (Ici 0) := fun t ht ↦ by
    rw [singularDampedFlow_def, dite_eq_left hex, ite_eq_left (show 0 ≤ t from ht)]
  have hV_eq : EqOn (singularDampedVel r g x₀) V₁ (Ici 0) := fun t ht ↦ by
    rw [singularDampedVel_def, dite_eq_left hex, ite_eq_left (show 0 ≤ t from ht)]
  refine ⟨singularDampedFlow_zero r g x₀, singularDampedVel_zero r g x₀,
    hsol.continuousOn_pos.congr hX_eq, hsol.continuousOn_vel.congr hV_eq,
    fun t ht ↦ (hsol.hasDerivWithinAt_pos ht).congr hX_eq (hX_eq ht) |>.congr_deriv
      (hV_eq ht).symm, fun t ht ↦ ?_⟩
  have hV_nhd : singularDampedVel r g x₀ =ᶠ[𝓝 t] V₁ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hV_eq (le_of_lt hs)
  have hd : HasDerivAt (singularDampedVel r g x₀) (deriv V₁ t) t :=
    (hsol.differentiableAt_vel ht).hasDerivAt.congr_of_eventuallyEq hV_nhd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, hV_eq ht.le, hX_eq ht.le]
  exact hsol.ode_eq ht

/-- Uniqueness characterization: any global solution `(X, X')` of `IsSingularDampedGradSol r g x₀`
equals `(singularDampedFlow r g x₀, singularDampedVel r g x₀)` on `[0, ∞)`. -/
theorem eqOn_singularDampedFlow_of_isSingularDampedGradSol [CompleteSpace H] {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x₀ : H} {X X' : ℝ → H}
    (hX : IsSingularDampedGradSol r g x₀ X X') :
    EqOn X (singularDampedFlow r g x₀) (Ici 0) ∧ EqOn X' (singularDampedVel r g x₀) (Ici 0) :=
  eqOn_Ici_of_isSingularDampedGradSol hr hL hg_lip hX
    (isSingularDampedGradSol_singularDampedFlow hr hL hg_lip x₀)

/-- Combined global existence and uniqueness on `[0, ∞)` for `IsSingularDampedGradSol`. -/
theorem existsUnique_isSingularDampedGradSol_Ici [CompleteSpace H] {r L : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    (∃ X X' : ℝ → H, IsSingularDampedGradSol r g x₀ X X') ∧
      ∀ X₁ X₁' X₂ X₂' : ℝ → H,
        IsSingularDampedGradSol r g x₀ X₁ X₁' →
        IsSingularDampedGradSol r g x₀ X₂ X₂' →
        EqOn X₁ X₂ (Ici 0) ∧ EqOn X₁' X₂' (Ici 0) :=
  ⟨exists_isSingularDampedGradSol hr hL hg_lip x₀,
    fun _ _ _ _ h₁ h₂ ↦ eqOn_Ici_of_isSingularDampedGradSol hr hL hg_lip h₁ h₂⟩

private lemma smoothedDampedVel_sub_mid_le [CompleteSpace H] {r L T₀ C_init δ S₀ : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) {g : H → H} (hg_cont : Continuous g)
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H) (hC_init : 0 ≤ C_init)
    (hδ_pos : 0 < δ)
    (hV_δ : ‖smoothedDampedVel r δ g x₀ δ - singularDampedVel r g x₀ δ‖ ≤ C_init * δ)
    (hS₀ : ∀ s ∈ Icc 0 T₀,
      ‖smoothedDampedFlow r δ g x₀ s - singularDampedFlow r g x₀ s‖ ≤ S₀)
    {u : ℝ} (hu : u ∈ Icc δ T₀) :
    ‖smoothedDampedVel r δ g x₀ u - singularDampedVel r g x₀ u‖ ≤
      C_init * δ + L * u / (r + 1) * S₀ := by
  let X := singularDampedFlow r g x₀
  let V := singularDampedVel r g x₀
  have hsol := isSingularDampedGradSol_singularDampedFlow hr hL hg_lip x₀
  have hS₀_nn : 0 ≤ S₀ := (norm_nonneg _).trans (hS₀ δ ⟨hδ_pos.le, hu.1.trans hu.2⟩)
  have hu_pos : 0 < u := lt_of_lt_of_le hδ_pos hu.1
  have hid1 := rpow_smul_smoothedDampedVel_eq (r := r) hδ_pos hu.1 hL hg_lip x₀
  have hid2 : u ^ r • V u = δ ^ r • V δ - ∫ s in δ..u, s ^ r • g (X s) := by
    have h0u := hsol.rpow_smul_vel_eq_neg_integral hr hg_cont hu_pos.le
    have h0δ := hsol.rpow_smul_vel_eq_neg_integral hr hg_cont hδ_pos.le
    have hi0δ : IntervalIntegrable (fun s : ℝ ↦ s ^ r • g (X s)) volume 0 δ :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
        (hg_cont.comp_continuousOn (hsol.continuousOn_pos.mono
          (by rw [uIcc_of_le hδ_pos.le]; exact Icc_subset_Ici_self)))).intervalIntegrable
    have hiδu : IntervalIntegrable (fun s : ℝ ↦ s ^ r • g (X s)) volume δ u :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
        (hg_cont.comp_continuousOn (hsol.continuousOn_pos.mono
          (by rw [uIcc_of_le hu.1]; exact fun s hs ↦ hδ_pos.le.trans hs.1)))).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0δ hiδu
    rw [h0u, h0δ, ← hsplit]; abel
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ s ^ r • g (smoothedDampedFlow r δ g x₀ s)) volume δ u :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
      (hg_cont.comp (continuous_smoothedDampedFlow hδ_pos hL hg_lip x₀)).continuousOn
      ).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s ^ r • g (X s)) volume δ u :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).smul
      (hg_cont.comp_continuousOn (hsol.continuousOn_pos.mono
        (by rw [uIcc_of_le hu.1]; exact fun s hs ↦ hδ_pos.le.trans hs.1)))).intervalIntegrable
  have hsub : u ^ r • (smoothedDampedVel r δ g x₀ u - V u) =
      δ ^ r • (smoothedDampedVel r δ g x₀ δ - V δ) -
        ∫ s in δ..u, s ^ r • (g (smoothedDampedFlow r δ g x₀ s) - g (X s)) := by
    rw [smul_sub, hid1, hid2, ← sub_sub_sub_comm, ← smul_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    have hcongr : EqOn
        (fun s : ℝ ↦ s ^ r • g (smoothedDampedFlow r δ g x₀ s) - s ^ r • g (X s))
        (fun s : ℝ ↦ s ^ r • (g (smoothedDampedFlow r δ g x₀ s) - g (X s))) (uIcc δ u) :=
      fun _ _ ↦ (smul_sub _ _ _).symm
    exact intervalIntegral.integral_congr hcongr
  have hn := congrArg (‖·‖) hsub
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)] at hn
  have hint_le : ‖∫ s in δ..u, s ^ r • (g (smoothedDampedFlow r δ g x₀ s) - g (X s))‖ ≤
      u ^ (r + 1) / (r + 1) * (L * S₀) := by
    have h1 : ‖∫ s in δ..u, s ^ r • (g (smoothedDampedFlow r δ g x₀ s) - g (X s))‖ ≤
        ∫ s in δ..u, s ^ r * (L * S₀) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu.1
        (Eventually.of_forall fun s hs ↦ ?_)
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le).intervalIntegrable).mul_const _)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hδ_pos.trans hs.1).le _)]
      have hs_le : ‖smoothedDampedFlow r δ g x₀ s - X s‖ ≤ S₀ :=
        hS₀ s ⟨(hδ_pos.trans hs.1).le, hs.2.trans hu.2⟩
      exact mul_le_mul_of_nonneg_left ((hg_lip _ _).trans (mul_le_mul_of_nonneg_left hs_le hL))
        (Real.rpow_nonneg (hδ_pos.trans hs.1).le _)
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < r))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by gcongr; linarith [Real.rpow_nonneg hδ_pos.le (r + 1)]) (by positivity))
  have htri : u ^ r * ‖smoothedDampedVel r δ g x₀ u - V u‖ ≤
      u ^ r * (C_init * δ + L * u / (r + 1) * S₀) := by
    have hd_norm : ‖δ ^ r • (smoothedDampedVel r δ g x₀ δ - V δ)‖ ≤ u ^ r * (C_init * δ) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ_pos.le _)]
      exact (mul_le_mul_of_nonneg_left hV_δ (Real.rpow_nonneg hδ_pos.le _)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ_pos.le hu.1 hr.le)
          (mul_nonneg hC_init hδ_pos.le))
    have hrhs : u ^ r * (C_init * δ + L * u / (r + 1) * S₀) =
        u ^ r * (C_init * δ) + u ^ (r + 1) / (r + 1) * (L * S₀) := by
      rw [Real.rpow_add_one hu_pos.ne']; ring
    rw [hrhs, hn]
    exact (norm_sub_le _ _).trans (add_le_add hd_norm hint_le)
  exact le_of_mul_le_mul_left htri (Real.rpow_pos_of_pos hu_pos r)

private lemma smoothedDampedFlow_sub_short_le [CompleteSpace H] {r L T₀ CX δ : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L)
    (hT₀_pos : 0 < T₀) (hLT₀_contr : L * T₀ ^ 2 ≤ r + 1) (hLT₀_3 : L * T₀ ^ 2 ≤ 3)
    (hCX : 0 ≤ CX) {g : H → H} (hg_cont : Continuous g)
    (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H)
    (hbdX : ∀ u ∈ Ioc 0 T₀, ‖singularDampedVel r g x₀ u‖ ≤ CX * u)
    (hδ_pos : 0 < δ) (hδ_lt_T₀ : δ < T₀) :
    sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - singularDampedFlow r g x₀ t‖) ''
      Icc 0 T₀) ≤ 2 * (2 * ‖g x₀‖ + CX) * T₀ * δ ∧
      ‖smoothedDampedVel r δ g x₀ T₀ - singularDampedVel r g x₀ T₀‖ ≤
        ((2 * ‖g x₀‖ + CX) + L * T₀ / (r + 1) * (2 * (2 * ‖g x₀‖ + CX) * T₀)) * δ := by
  let X := singularDampedFlow r g x₀
  let V := singularDampedVel r g x₀
  let C_init : ℝ := 2 * ‖g x₀‖ + CX
  have hsol := isSingularDampedGradSol_singularDampedFlow hr hL hg_lip x₀
  have hLδ_le3 : L * δ ^ 2 ≤ 3 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_lt_T₀.le 2) hL).trans hLT₀_3
  have hMδ : velSlopeSup (smoothedDampedVel r δ g x₀) δ ≤ 2 * ‖g x₀‖ := by
    refine (velSlopeSup_smoothedDampedVel_delta_le hr hδ_pos hL (by linarith) hg_lip x₀).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (g x₀)]
  obtain ⟨_, _, hbdδ⟩ := exists_linear_smoothedDampedVel_bound (r := r) hδ_pos hL hg_lip x₀ δ
  have hV_small : ∀ u ∈ Icc 0 δ, ‖smoothedDampedVel r δ g x₀ u - V u‖ ≤ C_init * u := fun u hu ↦ by
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · simp [V]
    · calc ‖smoothedDampedVel r δ g x₀ u - V u‖
          ≤ ‖smoothedDampedVel r δ g x₀ u‖ + ‖V u‖ := norm_sub_le _ _
        _ ≤ 2 * ‖g x₀‖ * u + CX * u := add_le_add
            ((norm_le_velSlopeSup_mul ⟨hu_pos, hu.2⟩ hbdδ).trans
              (mul_le_mul_of_nonneg_right hMδ hu_pos.le))
            (hbdX u ⟨hu_pos, hu.2.trans hδ_lt_T₀.le⟩)
        _ = C_init * u := by dsimp [C_init]; ring
  have hdiff_cont : ContinuousOn (fun t ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) (Icc 0 T₀) :=
    ((continuous_smoothedDampedFlow hδ_pos hL hg_lip x₀).continuousOn.sub
      (hsol.continuousOn_pos.mono Icc_subset_Ici_self)).norm
  let S₀ : ℝ := sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T₀)
  have hbdd : BddAbove ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T₀) :=
    (isCompact_Icc.image_of_continuousOn hdiff_cont).bddAbove
  have hS₀_nn : 0 ≤ S₀ := le_trans (norm_nonneg _)
    (le_csSup hbdd ⟨0, left_mem_Icc.2 hT₀_pos.le, rfl⟩)
  have hV_mid : ∀ u ∈ Icc δ T₀,
      ‖smoothedDampedVel r δ g x₀ u - V u‖ ≤ C_init * δ + L * u / (r + 1) * S₀ := fun u hu ↦
    smoothedDampedVel_sub_mid_le hr hL hg_cont hg_lip x₀ (by dsimp [C_init]; positivity) hδ_pos
      (hV_small δ ⟨hδ_pos.le, le_rfl⟩) (fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩) hu
  have hS₀_self : S₀ ≤ C_init * (T₀ * δ) + 1 / 2 * S₀ := by
    rw [csSup_le_iff hbdd ((nonempty_Icc.2 hT₀_pos.le).image _)]
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [X, smoothedDampedFlow_zero, singularDampedFlow_zero, sub_self, norm_zero]
      dsimp [C_init]; positivity
    · have hftc1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        (continuous_smoothedDampedFlow (r := r) hδ_pos hL hg_lip x₀).continuousOn
        (fun s _ ↦ hasDerivAt_smoothedDampedFlow (r := r) hδ_pos hL hg_lip x₀ s)
        ((continuous_smoothedDampedVel (r := r) hδ_pos hL hg_lip x₀).intervalIntegrable 0 t)).symm
      rw [smoothedDampedFlow_zero] at hftc1
      have hftc2 := hsol.sub_init_eq_integral ht_pos.le
      have hdiff_int : smoothedDampedFlow r δ g x₀ t - X t =
          ∫ u in 0..t, (smoothedDampedVel r δ g x₀ u - V u) := by
        dsimp [X, V]
        rw [intervalIntegral.integral_sub
          ((continuous_smoothedDampedVel (r := r) hδ_pos hL hg_lip x₀).intervalIntegrable 0 t)
          ((hsol.continuousOn_vel.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le),
          ← hftc1, ← hftc2]; abel
      dsimp only
      rw [hdiff_int]
      have hint_le : ‖∫ u in 0..t, (smoothedDampedVel r δ g x₀ u - V u)‖ ≤
          ∫ u in 0..t, (C_init * δ + L * u / (r + 1) * S₀) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht_pos.le
          (Eventually.of_forall fun u hu ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        rcases le_or_gt u δ with huδ | hδu
        · exact ((hV_small u ⟨hu.1.le, huδ⟩).trans
            (mul_le_mul_of_nonneg_left huδ (by dsimp [C_init]; positivity))).trans
            (le_add_of_nonneg_right
              (mul_nonneg (div_nonneg (mul_nonneg hL hu.1.le) (by linarith)) hS₀_nn))
        · exact hV_mid u ⟨hδu.le, hu.2.trans ht.2⟩
      have heval : (∫ u in 0..t, (C_init * δ + L * u / (r + 1) * S₀)) =
          C_init * (t * δ) + L * t ^ 2 / (2 * (r + 1)) * S₀ := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        simp_rw [show ∀ u : ℝ, L * u / (r + 1) * S₀ = (L * S₀ / (r + 1)) * u by intro _; ring]
        rw [intervalIntegral.integral_const_mul, integral_id]
        have : r + 1 ≠ 0 := by linarith
        field_simp; ring
      have ht_le : C_init * (t * δ) ≤ C_init * (T₀ * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 hδ_pos.le)
          (by dsimp [C_init]; positivity)
      have hcoef : L * t ^ 2 / (2 * (r + 1)) ≤ 1 / 2 := by
        have hLt2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hL).trans
          hLT₀_contr
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact (hint_le.trans_eq heval).trans (add_le_add ht_le
        (mul_le_mul_of_nonneg_right hcoef hS₀_nn))
  have hS₀_le : S₀ ≤ 2 * C_init * T₀ * δ := by linarith
  refine ⟨hS₀_le, ?_⟩
  calc ‖smoothedDampedVel r δ g x₀ T₀ - V T₀‖
      ≤ C_init * δ + L * T₀ / (r + 1) * S₀ := hV_mid T₀ ⟨hδ_lt_T₀.le, le_rfl⟩
    _ ≤ C_init * δ + L * T₀ / (r + 1) * (2 * C_init * T₀ * δ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hS₀_le (by positivity))
    _ = (C_init + L * T₀ / (r + 1) * (2 * C_init * T₀)) * δ := by ring

/-- Uniform convergence
`sup_{t ∈ [0, T]} ‖smoothedDampedFlow r δ g x₀ t - singularDampedFlow r g x₀ t‖ → 0`
as `δ → 0⁺` for every `r > 0`, `T ≥ 0`, and `L`-Lipschitz `g : H → H`. -/
theorem tendsto_sSup_smoothedDampedFlow_sub [CompleteSpace H] {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {g : H → H} (hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x₀ : H)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun δ : ℝ ↦
      sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - singularDampedFlow r g x₀ t‖) ''
        Icc 0 T)) (𝓝[>] 0) (𝓝 0) := by
  have hg_cont := continuous_of_lipschitz_bound hL hg_lip
  let X := singularDampedFlow r g x₀
  let V := singularDampedVel r g x₀
  have hsol := isSingularDampedGradSol_singularDampedFlow hr hL hg_lip x₀
  let T₀ := min (localSingularHorizon r L) (Real.sqrt (3 / max L 1))
  have hT₀_pos : 0 < T₀ := lt_min (localSingularHorizon_pos hr L)
    (Real.sqrt_pos.2 (div_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right L 1))))
  have hLT₀_contr : L * T₀ ^ 2 ≤ r + 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀_pos.le (min_le_left _ _) 2) hL).trans
      (mul_localSingularHorizon_sq_le hr L)
  have hLT₀_3 : L * T₀ ^ 2 ≤ 3 := by
    have hsq : T₀ ^ 2 ≤ (Real.sqrt (3 / max L 1)) ^ 2 :=
      pow_le_pow_left₀ hT₀_pos.le (min_le_right _ _) 2
    rw [Real.sq_sqrt (div_nonneg (by norm_num) (by positivity))] at hsq
    rcases le_or_gt L 0 with hL0 | hLpos
    · linarith [mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg T₀)]
    · calc L * T₀ ^ 2 ≤ max L 1 * (3 / max L 1) :=
            mul_le_mul (le_max_left L 1) hsq (sq_nonneg _) (by positivity)
        _ = 3 := mul_div_cancel₀ 3 (by positivity)
  obtain ⟨CX, hCX, hbdX⟩ := hsol.exists_linear_vel_bound hr hg_cont T₀
  let C_loc : ℝ := 2 * (2 * ‖g x₀‖ + CX) * T₀
  let C_vel : ℝ := (2 * ‖g x₀‖ + CX) + L * T₀ / (r + 1) * C_loc
  let B_max : ℝ := max T T₀ + 1
  let K_tail : ℝ := max 1 (|r| / T₀ + L)
  let C_tot : ℝ := max C_loc ((C_loc + C_vel) * Real.exp (K_tail * (B_max - T₀))) + 1
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ C_loc := by positivity
    have : 0 ≤ C_vel := by positivity
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min T₀ (ε / (2 * C_tot)), lt_min hT₀_pos (by positivity), fun δ hδ_dist hδ_pos ↦ ?_⟩
  change 0 < δ at hδ_pos
  rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos] at hδ_dist
  have hδ_lt_T₀ : δ < T₀ := hδ_dist.trans_le (min_le_left _ _)
  have hδ_lt_eps : δ < ε / (2 * C_tot) := hδ_dist.trans_le (min_le_right _ _)
  obtain ⟨hS₀_le, hV_T₀_le⟩ := smoothedDampedFlow_sub_short_le hr hL hT₀_pos hLT₀_contr hLT₀_3
    hCX hg_cont hg_lip x₀ hbdX hδ_pos hδ_lt_T₀
  have hbdd_T₀ : BddAbove ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T₀) :=
    (isCompact_Icc.image_of_continuousOn
      (((continuous_smoothedDampedFlow hδ_pos hL hg_lip x₀).continuousOn.sub
        (hsol.continuousOn_pos.mono Icc_subset_Ici_self)).norm)).bddAbove
  have hbdd_T : BddAbove ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (((continuous_smoothedDampedFlow hδ_pos hL hg_lip x₀).continuousOn.sub
        (hsol.continuousOn_pos.mono Icc_subset_Ici_self)).norm)).bddAbove
  have hsSup_nn : 0 ≤ sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T) :=
    le_trans (norm_nonneg _) (le_csSup hbdd_T ⟨0, left_mem_Icc.2 hT, rfl⟩)
  rw [Real.dist_0_eq_abs, abs_of_nonneg hsSup_nn]
  have hsSup_le : sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T) ≤
      C_tot * δ := by
    rw [csSup_le_iff hbdd_T ((nonempty_Icc.2 hT).image _)]
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t T₀ with htT₀ | htT₀
    · exact ((le_csSup hbdd_T₀ ⟨t, ⟨ht.1, htT₀⟩, rfl⟩).trans hS₀_le).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) hδ_pos.le)
    · have hT₀_B : T₀ ≤ B_max := by dsimp [B_max]; linarith [le_max_right T T₀]
      have ht_B : t ∈ Icc T₀ B_max :=
        ⟨htT₀.le, by dsimp [B_max]; linarith [ht.2, le_max_left T T₀]⟩
      have hf1 := eq_nonautFlow_on_Icc_of_damped_ode hT₀_pos hT₀_B hL hg_lip
        (continuous_smoothedDampedFlow (r := r) hδ_pos hL hg_lip x₀).continuousOn
        (continuous_smoothedDampedVel (r := r) hδ_pos hL hg_lip x₀).continuousOn
        (fun s _ ↦ hasDerivAt_smoothedDampedFlow (r := r) hδ_pos hL hg_lip x₀ s)
        (fun s hs ↦ by
          simpa only [max_eq_left (hδ_lt_T₀.trans hs.1).le] using
            hasDerivAt_smoothedDampedVel (r := r) hδ_pos hL hg_lip x₀ s) ht_B
      have hsub_Ici : Icc T₀ B_max ⊆ Ici 0 :=
        Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT₀_pos.le)
      have hf2 := eq_nonautFlow_on_Icc_of_damped_ode hT₀_pos hT₀_B hL hg_lip
        (hsol.continuousOn_pos.mono hsub_Ici) (hsol.continuousOn_vel.mono hsub_Ici)
        (fun s hs ↦ hsol.hasDerivAt_pos (hT₀_pos.trans hs.1))
        (fun s hs ↦ hsol.hasDerivAt_vel (hT₀_pos.trans hs.1)) ht_B
      have hgron := ODE.dist_nonautFlow_self_le ⟨le_rfl, hT₀_B⟩ ht_B
        (continuous_uncurry_smoothedDampedField (r := r) hT₀_pos hg_cont).continuousOn
        (fun τ _ ↦ norm_smoothedDampedField_sub_le (r := r) hT₀_pos hL hg_lip τ)
        (smoothedDampedFlow r δ g x₀ T₀, smoothedDampedVel r δ g x₀ T₀) (X T₀, V T₀)
      rw [← hf1, ← hf2, dist_eq_norm, dist_eq_norm] at hgron
      have hpos_T₀ : ‖smoothedDampedFlow r δ g x₀ T₀ - X T₀‖ ≤ C_loc * δ :=
        (le_csSup hbdd_T₀ ⟨T₀, ⟨hT₀_pos.le, le_rfl⟩, rfl⟩).trans hS₀_le
      have hinit_T₀ : ‖(smoothedDampedFlow r δ g x₀ T₀, smoothedDampedVel r δ g x₀ T₀) -
          (X T₀, V T₀)‖ ≤ (C_loc + C_vel) * δ :=
        max_le (hpos_T₀.trans (by nlinarith [show 0 ≤ C_vel by positivity]))
          (hV_T₀_le.trans (by nlinarith [show 0 ≤ C_loc by positivity]))
      have hexp_le : Real.exp (K_tail * |t - T₀|) ≤ Real.exp (K_tail * (B_max - T₀)) := by
        rw [Real.exp_le_exp, abs_of_nonneg (sub_nonneg.2 htT₀.le)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht_B.2 T₀) (by dsimp [K_tail]; positivity)
      calc ‖smoothedDampedFlow r δ g x₀ t - X t‖
          ≤ ‖(smoothedDampedFlow r δ g x₀ t, smoothedDampedVel r δ g x₀ t) - (X t, V t)‖ :=
            norm_fst_le ((smoothedDampedFlow r δ g x₀ t, smoothedDampedVel r δ g x₀ t) - (X t, V t))
        _ ≤ ((C_loc + C_vel) * δ) * Real.exp (K_tail * (B_max - T₀)) :=
            hgron.trans (mul_le_mul hinit_T₀ hexp_le (Real.exp_pos _).le (by positivity))
        _ = ((C_loc + C_vel) * Real.exp (K_tail * (B_max - T₀))) * δ := by ring
        _ ≤ C_tot * δ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) hδ_pos.le
  calc sSup ((fun t : ℝ ↦ ‖smoothedDampedFlow r δ g x₀ t - X t‖) '' Icc 0 T)
      ≤ C_tot * δ := hsSup_le
    _ < C_tot * (ε / (2 * C_tot)) := mul_lt_mul_of_pos_left hδ_lt_eps hC_tot_pos
    _ = ε / 2 := by field_simp [hC_tot_pos.ne']
    _ < ε := half_lt_self hε

/-- Concrete non-vacuity witness on any nontrivial complete real normed space `H`: for `r = 3` and
a nonzero constant vector `v₀`, `singularDampedFlow 3 (fun _ ↦ v₀) 0 2 = -(1 / 2) • v₀ ≠ 0`. -/
theorem exists_nontrivial_singularDampedFlow [CompleteSpace H] [Nontrivial H] :
    ∃ (g : H → H) (x₀ : H),
      (∀ x y : H, ‖g x - g y‖ ≤ 0 * ‖x - y‖) ∧
        IsSingularDampedGradSol 3 g x₀ (singularDampedFlow 3 g x₀) (singularDampedVel 3 g x₀) ∧
        singularDampedFlow 3 g x₀ 2 ≠ x₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let g : H → H := fun _ ↦ v₀
  have hg_lip : ∀ x y : H, ‖g x - g y‖ ≤ 0 * ‖x - y‖ := fun _ _ ↦ by simp [g]
  have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) le_rfl hg_lip 0
  have hconst := isSingularDampedGradSol_const (r := 3) (by norm_num) 0 v₀
  have heq := (eqOn_singularDampedFlow_of_isSingularDampedGradSol (r := 3) (by norm_num) le_rfl
    hg_lip hconst).1 (show (2 : ℝ) ∈ Ici 0 by norm_num)
  refine ⟨g, 0, hg_lip, hsol, ?_⟩
  rw [← heq]
  simp only [zero_sub, ne_eq, neg_eq_zero, smul_eq_zero, not_or]
  exact ⟨by norm_num, hv₀⟩

end GlobalExistence

end Optimization

end
