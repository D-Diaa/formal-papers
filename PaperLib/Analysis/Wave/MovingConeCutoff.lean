/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.WeakLaplacianIBP
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Moving Backward-Cone Cutoff and Eikonal Boundary-Flux Identity

This module constructs the radially symmetric smooth moving-cone cutoff
$$\chi(t, x) := \psi\!\left(\frac{R_0 - t - \|x - x_0\|}{\delta}\right)$$
built from `Real.smoothTransition` on an inner product space `E`, establishes its uniform-norm
Fréchet time differentiability in `E →ᵇ ℝ`, spatial `C^∞` regularity when `δ < R₀ - t`, and the
exact pointwise eikonal balance `‖∇_x χ(t, x)‖ = -∂_t χ(t, x)`:

1. **Pointwise Bounds, Monotonicity & Compact Support**:
   `movingConeCutoff`, `movingConeCutoffTimeDeriv`, `movingConeCutoff_nonneg`,
   `movingConeCutoff_le_one`, `movingConeCutoffTimeDeriv_nonpos`, `movingConeCutoff_eq_one_of_le`,
   `movingConeCutoff_eq_zero_of_le`, `movingConeCutoff_antitone_time`,
   `hasCompactSupport_movingConeCutoff`, `hasCompactSupport_movingConeCutoffTimeDeriv`.
2. **Bounded Continuous Packaging & Sup-Norm Time Derivative**:
   `movingConeCutoffBcf`, `movingConeCutoffTimeDerivBcf`, `hasDerivAt_movingConeCutoffBcf`.
3. **Spatial Smoothness & Eikonal Flux Balance**:
   `contDiff_movingConeCutoff`, `norm_gradient_movingConeCutoff_eq`.

## Main declarations

* `HyperbolicWave.movingConeCutoff`
* `HyperbolicWave.movingConeCutoffTimeDeriv`
* `HyperbolicWave.movingConeCutoffBcf`
* `HyperbolicWave.movingConeCutoffTimeDerivBcf`
* `HyperbolicWave.hasDerivAt_movingConeCutoffBcf`
* `HyperbolicWave.contDiff_movingConeCutoff`
* `HyperbolicWave.norm_gradient_movingConeCutoff_eq`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4.3 & §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Gradient RealInnerProductSpace

namespace HyperbolicWave

/-! ### 1. Pointwise properties, continuity, and compact support -/

section MovingConeCutoff

/-- Smooth radially symmetric moving backward-cone cutoff
`χ(t, x) := Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ)`. -/
def movingConeCutoff {E : Type*} [NormedAddCommGroup E] (x₀ : E) (R₀ δ t : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ)

/-- Definitional unfolding of `HyperbolicWave.movingConeCutoff`. -/
theorem movingConeCutoff_def {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) (x : E) :
    movingConeCutoff x₀ R₀ δ t x = Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ) := (rfl)

/-- Classical time derivative of `HyperbolicWave.movingConeCutoff`. -/
def movingConeCutoffTimeDeriv {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) (x : E) : ℝ :=
  -(δ⁻¹) * deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ)

/-- Definitional unfolding of `HyperbolicWave.movingConeCutoffTimeDeriv`. -/
theorem movingConeCutoffTimeDeriv_def {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) (x : E) :
    movingConeCutoffTimeDeriv x₀ R₀ δ t x =
      -(δ⁻¹) * deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ) := (rfl)

/-- Nonnegativity of `HyperbolicWave.movingConeCutoff`. -/
theorem movingConeCutoff_nonneg {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) (x : E) : 0 ≤ movingConeCutoff x₀ R₀ δ t x :=
  Real.smoothTransition.nonneg _

/-- Upper bound `movingConeCutoff x₀ R₀ δ t x ≤ 1`. -/
theorem movingConeCutoff_le_one {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) (x : E) : movingConeCutoff x₀ R₀ δ t x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Nonpositivity of `movingConeCutoffTimeDeriv` for `0 < δ`. -/
theorem movingConeCutoffTimeDeriv_nonpos {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x : E) :
    movingConeCutoffTimeDeriv x₀ R₀ δ t x ≤ 0 := by
  rw [movingConeCutoffTimeDeriv_def]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr hδ).le)
    Real.smoothTransition.monotone.deriv_nonneg

/-- Inside `closedBall x₀ (R₀ - t - δ)`, `movingConeCutoff` equals `1`. -/
theorem movingConeCutoff_eq_one_of_le {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} {x : E} (hx : ‖x - x₀‖ ≤ R₀ - t - δ) :
    movingConeCutoff x₀ R₀ δ t x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))

/-- Outside `ball x₀ (R₀ - t)`, `movingConeCutoff` equals `0`. -/
theorem movingConeCutoff_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} {x : E} (hx : R₀ - t ≤ ‖x - x₀‖) :
    movingConeCutoff x₀ R₀ δ t x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- Strictly outside `closedBall x₀ (R₀ - t)`, `movingConeCutoffTimeDeriv` equals `0`. -/
theorem movingConeCutoffTimeDeriv_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} {x : E} (hx : R₀ - t < ‖x - x₀‖) :
    movingConeCutoffTimeDeriv x₀ R₀ δ t x = 0 := by
  rw [movingConeCutoffTimeDeriv_def,
    Real.smoothTransition.deriv_of_neg (div_neg_of_neg_of_pos (by linarith) hδ), mul_zero]

/-- Antitonicity of `movingConeCutoff` in time `t`. -/
theorem movingConeCutoff_antitone_time {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t τ : ℝ} (ht : t ≤ τ) (x : E) :
    movingConeCutoff x₀ R₀ δ τ x ≤ movingConeCutoff x₀ R₀ δ t x :=
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)

/-- Spatial continuity of `movingConeCutoff`. -/
theorem continuous_movingConeCutoff {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) : Continuous (movingConeCutoff x₀ R₀ δ t) :=
  Real.smoothTransition.continuous.comp
    (((continuous_const.sub (continuous_id.sub continuous_const).norm)).div_const δ)

/-- Spatial continuity of `movingConeCutoffTimeDeriv`. -/
theorem continuous_movingConeCutoffTimeDeriv {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ t : ℝ) : Continuous (movingConeCutoffTimeDeriv x₀ R₀ δ t) := by
  have hderiv_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact continuous_const.mul (hderiv_cont.comp
    (((continuous_const.sub (continuous_id.sub continuous_const).norm)).div_const δ))

/-- Compact spatial support of `movingConeCutoff` when `ProperSpace E` and `0 < δ`. -/
theorem hasCompactSupport_movingConeCutoff {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasCompactSupport (movingConeCutoff x₀ R₀ δ t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ (max 0 (R₀ - t) + 1)) fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  exact movingConeCutoff_eq_zero_of_le x₀ R₀ hδ
    ((le_max_right 0 (R₀ - t)).trans (by linarith))

/-- Compact spatial support of `movingConeCutoffTimeDeriv` when `ProperSpace E` and `0 < δ`. -/
theorem hasCompactSupport_movingConeCutoffTimeDeriv {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasCompactSupport (movingConeCutoffTimeDeriv x₀ R₀ δ t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ (max 0 (R₀ - t) + 1)) fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  exact movingConeCutoffTimeDeriv_eq_zero_of_lt x₀ R₀ hδ
    ((le_max_right 0 (R₀ - t)).trans_lt (by linarith))

/-! ### 2. Bounded continuous packaging & uniform-norm Fréchet time differentiability -/

/-- Bounded continuous function `E →ᵇ ℝ` packaging `movingConeCutoff x₀ R₀ δ t`. -/
def movingConeCutoffBcf {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ δ t : ℝ) (hδ : 0 < δ) : E →ᵇ ℝ :=
  bcfOfHasCompactSupport (movingConeCutoff x₀ R₀ δ t)
    (continuous_movingConeCutoff x₀ R₀ δ t)
    (hasCompactSupport_movingConeCutoff x₀ R₀ hδ t)

/-- Pointwise evaluation of `HyperbolicWave.movingConeCutoffBcf`. -/
@[simp]
theorem movingConeCutoffBcf_apply {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ δ t : ℝ) (hδ : 0 < δ) (x : E) :
    movingConeCutoffBcf x₀ R₀ δ t hδ x = movingConeCutoff x₀ R₀ δ t x :=
  bcfOfHasCompactSupport_apply (movingConeCutoff x₀ R₀ δ t)
    (continuous_movingConeCutoff x₀ R₀ δ t)
    (hasCompactSupport_movingConeCutoff x₀ R₀ hδ t) x

/-- Bounded continuous function `E →ᵇ ℝ` packaging `movingConeCutoffTimeDeriv x₀ R₀ δ t`. -/
def movingConeCutoffTimeDerivBcf {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ δ t : ℝ) (hδ : 0 < δ) : E →ᵇ ℝ :=
  bcfOfHasCompactSupport (movingConeCutoffTimeDeriv x₀ R₀ δ t)
    (continuous_movingConeCutoffTimeDeriv x₀ R₀ δ t)
    (hasCompactSupport_movingConeCutoffTimeDeriv x₀ R₀ hδ t)

/-- Pointwise evaluation of `HyperbolicWave.movingConeCutoffTimeDerivBcf`. -/
@[simp]
theorem movingConeCutoffTimeDerivBcf_apply {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ δ t : ℝ) (hδ : 0 < δ) (x : E) :
    movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ x = movingConeCutoffTimeDeriv x₀ R₀ δ t x :=
  bcfOfHasCompactSupport_apply (movingConeCutoffTimeDeriv x₀ R₀ δ t)
    (continuous_movingConeCutoffTimeDeriv x₀ R₀ δ t)
    (hasCompactSupport_movingConeCutoffTimeDeriv x₀ R₀ hδ t) x

private lemma smoothTransition_deriv_lipschitz :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ a b : ℝ,
      |deriv Real.smoothTransition a - deriv Real.smoothTransition b| ≤ M₂ * |a - b| := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  refine ⟨max 0 L, le_max_left 0 L, fun a b ↦ ?_⟩
  have hdiff : Differentiable ℝ (deriv Real.smoothTransition) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1).differentiable
      (by simp)
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (x := b) (y := a)
    (fun z _ ↦ hdiff z) (fun z _ ↦ (hL z).trans (le_max_right 0 L)) trivial trivial
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa only [abs_sub_comm] using h

private lemma hasDerivAt_movingConeCutoff_pointwise {E : Type*} [NormedAddCommGroup E]
    (x₀ : E) (R₀ δ : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ movingConeCutoff x₀ R₀ δ τ x)
      (movingConeCutoffTimeDeriv x₀ R₀ δ t x) t := by
  have hlin : HasDerivAt (fun τ ↦ (R₀ - τ - ‖x - x₀‖) / δ) (-(δ⁻¹)) t := by
    have h1 : HasDerivAt (fun τ ↦ R₀ - τ - ‖x - x₀‖) (-1) t := by
      have hsub := ((hasDerivAt_const t R₀).sub (hasDerivAt_id t)).sub_const ‖x - x₀‖
      simpa only [Pi.sub_apply, id_eq, zero_sub] using hsub
    simpa only [neg_div, one_div] using h1.div_const δ
  simpa only [mul_comm, movingConeCutoff_def, movingConeCutoffTimeDeriv_def] using
    hlin.smoothTransition

/-- Sup-norm differentiability of `t ↦ movingConeCutoffBcf x₀ R₀ δ t hδ` in `E →ᵇ ℝ`. -/
theorem hasDerivAt_movingConeCutoffBcf {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun τ ↦ movingConeCutoffBcf x₀ R₀ δ τ hδ)
      (movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ) t := by
  obtain ⟨M₂, hM₂, hLip⟩ := smoothTransition_deriv_lipschitz
  let C : ℝ := M₂ / δ ^ 2
  have hC0 : 0 ≤ C := by positivity
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := ε / (C + 1)
  have hη : 0 < η := by positivity
  filter_upwards [Metric.ball_mem_nhds t hη] with τ hτ
  have hτ_dist : |τ - t| < η := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hτ
  have hpt : ∀ x : E,
      dist ((movingConeCutoffBcf x₀ R₀ δ τ hδ - movingConeCutoffBcf x₀ R₀ δ t hδ -
          (τ - t) • movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ) x) 0 ≤ C * |τ - t| ^ 2 := fun x ↦ by
    rw [dist_zero_right, Real.norm_eq_abs, sub_apply, sub_apply, smul_apply, smul_eq_mul,
      movingConeCutoffBcf_apply, movingConeCutoffBcf_apply, movingConeCutoffTimeDerivBcf_apply]
    let f : ℝ → ℝ := fun s ↦ movingConeCutoff x₀ R₀ δ s x
    let φ : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight
      (movingConeCutoffTimeDeriv x₀ R₀ δ t x)
    have hdiff : ∀ s ∈ Metric.closedBall t |τ - t|, DifferentiableAt ℝ f s := fun s _ ↦
      (hasDerivAt_movingConeCutoff_pointwise x₀ R₀ δ x s).differentiableAt
    have hbnd : ∀ s ∈ Metric.closedBall t |τ - t|,
        ‖fderiv ℝ f s - φ‖ ≤ C * |τ - t| := fun s hs ↦ by
      have hs_dist : |s - t| ≤ |τ - t| := by
        simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hs
      have hfd_s : fderiv ℝ f s = (ContinuousLinearMap.id ℝ ℝ).smulRight
          (movingConeCutoffTimeDeriv x₀ R₀ δ s x) := by
        ext
        rw [(hasDerivAt_movingConeCutoff_pointwise x₀ R₀ δ x s).hasFDerivAt.fderiv]
        simp
      rw [hfd_s]
      have hsub : (ContinuousLinearMap.id ℝ ℝ).smulRight
          (movingConeCutoffTimeDeriv x₀ R₀ δ s x) - φ =
          (ContinuousLinearMap.id ℝ ℝ).smulRight
            (movingConeCutoffTimeDeriv x₀ R₀ δ s x - movingConeCutoffTimeDeriv x₀ R₀ δ t x) := by
        ext; simp [φ, mul_sub]
      rw [hsub]
      have hnorm_smul : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight
          (movingConeCutoffTimeDeriv x₀ R₀ δ s x - movingConeCutoffTimeDeriv x₀ R₀ δ t x)‖ ≤
          |movingConeCutoffTimeDeriv x₀ R₀ δ s x - movingConeCutoffTimeDeriv x₀ R₀ δ t x| := by
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, Real.norm_eq_abs, abs_mul]
        rw [mul_comm]
      refine hnorm_smul.trans ?_
      rw [movingConeCutoffTimeDeriv_def, movingConeCutoffTimeDeriv_def, ← mul_sub, abs_mul,
        abs_neg, abs_of_pos (inv_pos.mpr hδ)]
      have harg : |((R₀ - s - ‖x - x₀‖) / δ) - ((R₀ - t - ‖x - x₀‖) / δ)| =
          |s - t| / δ := by
        rw [← sub_div, abs_div, abs_of_pos hδ]
        congr 1
        rw [show (R₀ - s - ‖x - x₀‖) - (R₀ - t - ‖x - x₀‖) = -(s - t) by ring, abs_neg]
      calc δ⁻¹ * |deriv Real.smoothTransition ((R₀ - s - ‖x - x₀‖) / δ) -
              deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ)|
          ≤ δ⁻¹ * (M₂ * |((R₀ - s - ‖x - x₀‖) / δ) - ((R₀ - t - ‖x - x₀‖) / δ)|) :=
            mul_le_mul_of_nonneg_left (hLip _ _) (inv_pos.mpr hδ).le
        _ = C * |s - t| := by rw [harg]; dsimp only [C]; field_simp
        _ ≤ C * |τ - t| := mul_le_mul_of_nonneg_left hs_dist hC0
    have hmvt := (convex_closedBall t |τ - t|).norm_image_sub_le_of_norm_fderiv_le' hdiff hbnd
      (Metric.mem_closedBall_self (abs_nonneg (τ - t)))
      (Metric.mem_closedBall.mpr (by rw [Real.dist_eq]))
    have hmvt' : |f τ - f t - (τ - t) * movingConeCutoffTimeDeriv x₀ R₀ δ t x| ≤
        C * |τ - t| * |τ - t| := by
      simpa only [φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.norm_eq_abs] using hmvt
    exact hmvt'.trans_eq (by ring)
  have hnorm_le : ‖movingConeCutoffBcf x₀ R₀ δ τ hδ - movingConeCutoffBcf x₀ R₀ δ t hδ -
      (τ - t) • movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ‖ ≤ C * |τ - t| ^ 2 := by
    rw [← dist_zero_right, BoundedContinuousFunction.dist_le (mul_nonneg hC0 (sq_nonneg _))]
    intro x
    simpa only [zero_apply] using hpt x
  have hCτ : C * |τ - t| ≤ ε := by
    have hle1 : C * |τ - t| ≤ (C + 1) * |τ - t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hle2 : (C + 1) * |τ - t| ≤ (C + 1) * η :=
      mul_le_mul_of_nonneg_left hτ_dist.le (by positivity)
    have hη_eq : (C + 1) * η = ε := by
      dsimp only [η]; field_simp [show C + 1 ≠ 0 by positivity]
    exact hle1.trans (hle2.trans_eq hη_eq)
  have hsq : C * |τ - t| ^ 2 ≤ ε * |τ - t| := by
    calc C * |τ - t| ^ 2 = (C * |τ - t|) * |τ - t| := by ring
      _ ≤ ε * |τ - t| := mul_le_mul_of_nonneg_right hCτ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using hnorm_le.trans hsq

/-! ### 3. Spatial smoothness and exact eikonal boundary-flux identity -/

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `movingConeCutoff` whenever `δ < R₀ - t` (so `χ ≡ 1`
on a neighborhood of the radial singularity `x₀`). -/
theorem contDiff_movingConeCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ∞} (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ < R₀ - t) :
    ContDiff ℝ n (movingConeCutoff x₀ R₀ δ t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x x₀ with rfl | hx
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    have hr : 0 < R₀ - t - δ := sub_pos.mpr ht
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact movingConeCutoff_eq_one_of_le x R₀ hδ hy.le
  · have hnorm_cd : ContDiffAt ℝ n (fun y : E ↦ ‖y - x₀‖) x :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
        (contDiffAt_id.sub contDiffAt_const)
    have harg_cd : ContDiffAt ℝ n (fun y : E ↦ (R₀ - t - ‖y - x₀‖) / δ) x :=
      ((contDiffAt_const.sub hnorm_cd).div_const δ)
    exact (Real.smoothTransition.contDiff (n := n)).contDiffAt.comp x harg_cd

/-- Exact eikonal boundary-flux balance `‖∇_x χ(t, x)‖ = -∂_t χ(t, x)` for every `x ∈ E`
whenever `δ < R₀ - t`. -/
theorem norm_gradient_movingConeCutoff_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x₀ : E) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : δ < R₀ - t) (x : E) :
    ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ = -movingConeCutoffTimeDeriv x₀ R₀ δ t x := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  by_cases hlt : ‖x - x₀‖ < R₀ - t - δ
  · have hev : movingConeCutoff x₀ R₀ δ t =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact movingConeCutoff_eq_one_of_le x₀ R₀ hδ hy.le
    have hder0 : fderiv ℝ (movingConeCutoff x₀ R₀ δ t) x = 0 := by
      simp [hev.fderiv_eq]
    have h1 : 1 < (R₀ - t - ‖x - x₀‖) / δ := (one_lt_div hδ).mpr (by linarith)
    rw [hder0, norm_zero, movingConeCutoffTimeDeriv_def, Real.smoothTransition.deriv_of_one_lt h1]
    ring
  · push Not at hlt
    have hne : x - x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hsub_fd : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hnorm_fd : HasFDerivAt (fun y : E ↦ ‖y - x₀‖)
        (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)) x :=
      ((TauCeti.hasFDerivAt_norm_of_ne hne).comp x hsub_fd).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    have harg_fd : HasFDerivAt (fun y : E ↦ (R₀ - t - ‖y - x₀‖) / δ)
        (-(δ⁻¹ * ‖x - x₀‖⁻¹) • innerSL ℝ (x - x₀)) x := by
      have heq : (fun y : E ↦ (R₀ - t - ‖y - x₀‖) / δ) =
          fun y : E ↦ δ⁻¹ • (R₀ - t - ‖y - x₀‖) :=
        funext fun y ↦ by rw [smul_eq_mul, div_eq_inv_mul]
      rw [heq]
      refine (((hasFDerivAt_const (R₀ - t) x).sub hnorm_fd).const_smul δ⁻¹).congr_fderiv ?_
      ext v
      simp only [smul_apply, zero_sub, smul_eq_mul, neg_smul, neg_apply]
      ring
    have hcut_fd := harg_fd.smoothTransition
    have hcut_eq : movingConeCutoff x₀ R₀ δ t =
        fun y ↦ Real.smoothTransition ((R₀ - t - ‖y - x₀‖) / δ) := rfl
    rw [hcut_eq, hcut_fd.fderiv]
    have hψ'_nonneg : 0 ≤ deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hne
    rw [smul_smul, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    have hneg_prod : deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ) *
        -(δ⁻¹ * ‖x - x₀‖⁻¹) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hψ'_nonneg
        (neg_nonpos.mpr (mul_nonneg (inv_pos.mpr hδ).le (inv_pos.mpr hnorm_pos).le))
    rw [abs_of_nonpos hneg_prod, movingConeCutoffTimeDeriv_def]
    have hmul : -(deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ) *
        -(δ⁻¹ * ‖x - x₀‖⁻¹)) * ‖x - x₀‖ =
        -(-(δ⁻¹) * deriv Real.smoothTransition ((R₀ - t - ‖x - x₀‖) / δ)) := by
      field_simp [hnorm_pos.ne']
    exact hmul

end MovingConeCutoff

end HyperbolicWave

end
