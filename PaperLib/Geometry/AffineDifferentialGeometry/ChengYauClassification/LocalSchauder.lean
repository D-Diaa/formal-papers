/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.LinearOperator
import TauCeti.Analysis.Holder.Interpolation

/-!
# Blaschke Chart Transitions and Half-Ball Lifting

This module establishes the affine transition estimates between overlapping Blaschke
quasi-coordinate charts on a smooth strictly convex bounded domain `D`:

1. `chartTransition` (`chartTransition_self`, `chartTransition_norm_sq`, `chartTransition_bounds`,
   `chartMap_eq_chartMap_comp_transition`): affine transition linear map `S₁⁻¹ S₀` between
   Blaschke charts at `x₀` and `x₁`.
2. `chartC2Alpha_bounds_of_halfBall_holder`: lifts uniform half-ball `C^{2,1/2}` Hölder bounds
   from `closedBall 0 (r₀.val / 2)` across Blaschke chart transitions to full-ball `C^{2,1/2}`
   bounds on `closedBall 0 r₀.val`.
-/

public section

noncomputable section

open Metric Set Filter Topology TauCeti
open scoped ContDiff InnerProductSpace Matrix NNReal Gradient

namespace PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification

/-! ### Blaschke chart transition estimates -/

section ChartTransition

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Affine transition matrix `S₁⁻¹ S₀` between Blaschke charts at `x₀` and `x₁`. -/
@[expose] def chartTransition (x₀ x₁ : E) : E →L[ℝ] E :=
  Ring.inverse (D.chartInvSqrt x₁) ∘L D.chartInvSqrt x₀

/-- The Blaschke chart transition from `x₀` to itself is the identity map. -/
@[simp]
lemma chartTransition_self {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    chartTransition D x₀ x₀ = ContinuousLinearMap.id ℝ E := by
  have hU := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  exact Ring.inverse_mul_cancel (D.chartInvSqrt x₀) hU

/-- Quadratic-form identity relating the transition norm `‖S₁⁻¹ S₀ w‖²` to the pulled-back
Blaschke metric `D.pulledBackMetric x₀ y₁`. -/
lemma chartTransition_norm_sq {r₀ : D.ChartRadius} {x₀ y₁ : E}
    (hx₀ : x₀ ∈ D.domain) (hy₁ : y₁ ∈ closedBall (0 : E) (2 * r₀.val)) (w : E) :
    ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 =
      ⟪D.pulledBackMetric x₀ y₁ w, w⟫_ℝ := by
  set x₁ := D.chartMap x₀ y₁
  have hx₁ : x₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ hy₁
  set S₀ := D.chartInvSqrt x₀
  set S₁ := D.chartInvSqrt x₁
  have hS₀ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hS₁ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁)
    (D.posDef_blaschkeMetric hx₁)
  have hS₁U := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁) (D.posDef_blaschkeMetric hx₁))
  have hS₁inv_sym := isSymmetric_ringInverse hS₁ hS₁U
  have hsq : Ring.inverse S₁ ∘L Ring.inverse S₁ = D.blaschkeMetric x₁ := by
    have hS₁gS₁ : S₁ ∘L D.blaschkeMetric x₁ ∘L S₁ = ContinuousLinearMap.id ℝ E :=
      posDefInvSqrt_comp_self_comp_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁)
        (D.posDef_blaschkeMetric hx₁)
    have hL : Ring.inverse S₁ ∘L S₁ = ContinuousLinearMap.id ℝ E :=
      Ring.inverse_mul_cancel S₁ hS₁U
    have hR : S₁ ∘L Ring.inverse S₁ = ContinuousLinearMap.id ℝ E :=
      Ring.mul_inverse_cancel S₁ hS₁U
    calc Ring.inverse S₁ ∘L Ring.inverse S₁
        = Ring.inverse S₁ ∘L (S₁ ∘L D.blaschkeMetric x₁ ∘L S₁) ∘L Ring.inverse S₁ := by
            rw [hS₁gS₁, ContinuousLinearMap.id_comp]
      _ = (Ring.inverse S₁ ∘L S₁) ∘L D.blaschkeMetric x₁ ∘L (S₁ ∘L Ring.inverse S₁) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = D.blaschkeMetric x₁ := by
            rw [hL, hR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [← real_inner_self_eq_norm_sq]
  change ⟪Ring.inverse S₁ (S₀ w), Ring.inverse S₁ (S₀ w)⟫_ℝ = ⟪S₀ (D.blaschkeMetric x₁ (S₀ w)), w⟫_ℝ
  have h1 := hS₁inv_sym (S₀ w) (Ring.inverse S₁ (S₀ w))
  change ⟪Ring.inverse S₁ (S₀ w), Ring.inverse S₁ (S₀ w)⟫_ℝ =
    ⟪S₀ w, Ring.inverse S₁ (Ring.inverse S₁ (S₀ w))⟫_ℝ at h1
  rw [h1]
  have h2 : Ring.inverse S₁ (Ring.inverse S₁ (S₀ w)) = D.blaschkeMetric x₁ (S₀ w) := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hsq (S₀ w)
  rw [h2, real_inner_comm]
  exact (hS₀ (D.blaschkeMetric x₁ (S₀ w)) w).symm

/-- Uniform distortion and operator-norm bound `‖S₁⁻¹ S₀‖ ≤ √2` for Blaschke chart transitions on
a uniform chart radius `r₀`. -/
lemma chartTransition_bounds {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {x₀ y₁ : E} (hx₀ : x₀ ∈ D.domain) (hy₁ : y₁ ∈ closedBall (0 : E) (2 * r₀.val)) :
    (∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 ∧
      ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2) ∧
    ‖chartTransition D x₀ (D.chartMap x₀ y₁)‖ ≤ Real.sqrt 2 := by
  have heq : ∀ w : E, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 ∧
      ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [chartTransition_norm_sq D hx₀ hy₁ w]
    exact hr₀.elliptic x₀ hx₀ y₁ hy₁ w
  refine ⟨heq, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun w ↦ ?_⟩
  have hsq : ‖chartTransition D x₀ (D.chartMap x₀ y₁) w‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (heq w).2
  nlinarith [norm_nonneg (chartTransition D x₀ (D.chartMap x₀ y₁) w),
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w)]

/-- Change-of-charts formula expressing `D.chartMap x₀ y` via the chart centered at
`D.chartMap x₀ y₁` composed with `chartTransition`. -/
lemma chartMap_eq_chartMap_comp_transition {r₀ : D.ChartRadius} {x₀ y₁ : E}
    (hx₀ : x₀ ∈ D.domain) (hy₁ : y₁ ∈ closedBall (0 : E) (2 * r₀.val)) (y : E) :
    D.chartMap x₀ y =
      D.chartMap (D.chartMap x₀ y₁) (chartTransition D x₀ (D.chartMap x₀ y₁) (y - y₁)) := by
  set x₁ := D.chartMap x₀ y₁
  have hx₁ : x₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ hy₁
  have hS₁U := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁) (D.posDef_blaschkeMetric hx₁))
  have hmul : D.chartInvSqrt x₁ ∘L Ring.inverse (D.chartInvSqrt x₁) =
      ContinuousLinearMap.id ℝ E := Ring.mul_inverse_cancel (D.chartInvSqrt x₁) hS₁U
  have hR : D.chartInvSqrt x₁ (Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ (y - y₁))) =
      D.chartInvSqrt x₀ (y - y₁) :=
    DFunLike.congr_fun hmul (D.chartInvSqrt x₀ (y - y₁))
  change x₀ + D.chartInvSqrt x₀ y =
    (x₀ + D.chartInvSqrt x₀ y₁) +
      D.chartInvSqrt x₁ (Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ (y - y₁)))
  rw [hR, map_sub]
  abel

private lemma hasFDerivAt_comp_sub (L : E →L[ℝ] E) (y₁ y : E) :
    HasFDerivAt (fun z ↦ L (z - y₁)) L y := by
  have h1 : HasFDerivAt (fun z ↦ z - y₁) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const y₁
  have h2 := L.hasFDerivAt (x := y - y₁) |>.comp y h1
  rwa [ContinuousLinearMap.comp_id] at h2

private lemma fderiv_comp_chartTransition {r₀ : D.ChartRadius} {η : E → ℝ} {x₀ y₁ : E}
    (hx₀ : x₀ ∈ D.domain) (hy₁ : y₁ ∈ closedBall (0 : E) (2 * r₀.val))
    (hη : ContDiffOn ℝ 2 η D.domain) (y : E) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    fderiv ℝ (η ∘ D.chartMap x₀) y =
      (fderiv ℝ (η ∘ D.chartMap (D.chartMap x₀ y₁))
        (chartTransition D x₀ (D.chartMap x₀ y₁) (y - y₁))).comp
        (chartTransition D x₀ (D.chartMap x₀ y₁)) := by
  set x₁ := D.chartMap x₀ y₁
  set L := chartTransition D x₀ x₁
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hdiff : DifferentiableAt ℝ (η ∘ D.chartMap x₁) (L (y - y₁)) := by
    have h1 : D.chartMap x₁ (L (y - y₁)) ∈ D.domain := by
      rwa [← chartMap_eq_chartMap_comp_transition D hx₀ hy₁ y]
    exact ((hη.contDiffAt (D.isOpen_domain.mem_nhds h1)).differentiableAt (by norm_num)).comp _
      ((D.contDiff_chartMap x₁).contDiffAt.differentiableAt (by simp))
  have hcomp : η ∘ D.chartMap x₀ = (η ∘ D.chartMap x₁) ∘ (fun z ↦ L (z - y₁)) :=
    funext fun z ↦ by
      simp only [Function.comp_apply]
      rw [chartMap_eq_chartMap_comp_transition D hx₀ hy₁ z]
  rw [hcomp]
  exact (hdiff.hasFDerivAt.comp y (hasFDerivAt_comp_sub L y₁ y)).fderiv

private lemma iteratedFDeriv_two_comp_chartTransition {r₀ : D.ChartRadius} {η : E → ℝ} {x₀ y₁ : E}
    (hx₀ : x₀ ∈ D.domain) (hy₁ : y₁ ∈ closedBall (0 : E) (2 * r₀.val))
    (hη : ContDiffOn ℝ 2 η D.domain) (y : E) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y =
      (iteratedFDeriv ℝ 2 (η ∘ D.chartMap (D.chartMap x₀ y₁))
        (chartTransition D x₀ (D.chartMap x₀ y₁) (y - y₁))).compContinuousLinearMap
        (fun _ : Fin 2 ↦ chartTransition D x₀ (D.chartMap x₀ y₁)) := by
  set x₁ := D.chartMap x₀ y₁
  set L := chartTransition D x₀ x₁
  have hopen : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
    D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have h1 : D.chartMap x₁ (L (y - y₁)) ∈ D.domain := by
    rwa [← chartMap_eq_chartMap_comp_transition D hx₀ hy₁ y]
  have hcd1 : ContDiffAt ℝ 2 (η ∘ D.chartMap x₁) (L (y - y₁)) :=
    (hη.contDiffAt (D.isOpen_domain.mem_nhds h1)).comp _
      ((D.contDiff_chartMap x₁).of_le (by simp)).contDiffAt
  have heq_f : fderiv ℝ (η ∘ D.chartMap x₀) =ᶠ[𝓝 y]
      fun z ↦ (fderiv ℝ (η ∘ D.chartMap x₁) (L (z - y₁))).comp L := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    have hdz : DifferentiableAt ℝ (η ∘ D.chartMap x₁) (L (z - y₁)) := by
      have hz1 : D.chartMap x₁ (L (z - y₁)) ∈ D.domain := by
        rwa [← chartMap_eq_chartMap_comp_transition D hx₀ hy₁ z]
      exact ((hη.contDiffAt (D.isOpen_domain.mem_nhds hz1)).differentiableAt (by norm_num)).comp _
        ((D.contDiff_chartMap x₁).contDiffAt.differentiableAt (by simp))
    have hcomp : η ∘ D.chartMap x₀ = (η ∘ D.chartMap x₁) ∘ (fun w ↦ L (w - y₁)) :=
      funext fun w ↦ by
        simp only [Function.comp_apply]
        rw [chartMap_eq_chartMap_comp_transition D hx₀ hy₁ w]
    rw [hcomp]
    exact (hdz.hasFDerivAt.comp z (hasFDerivAt_comp_sub L y₁ z)).fderiv
  have hd2 : HasFDerivAt (fun z ↦ (fderiv ℝ (η ∘ D.chartMap x₁) (L (z - y₁))).comp L)
      (((ContinuousLinearMap.compL ℝ E E ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ (η ∘ D.chartMap x₁)) (L (y - y₁))).comp L)) y := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (η ∘ D.chartMap x₁)) (L (y - y₁)) :=
      (hcd1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip L).hasFDerivAt.comp y
      (hf1.hasFDerivAt.comp y (hasFDerivAt_comp_sub L y₁ y))
  have hf2 : fderiv ℝ (fderiv ℝ (η ∘ D.chartMap x₀)) y =
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ (η ∘ D.chartMap x₁)) (L (y - y₁))).comp L) := by
    rw [heq_f.fderiv_eq]; exact hd2.fderiv
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [iteratedFDeriv_two_apply, hf2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

/-- Lifts uniform half-ball `C^{2,1/2}` Hölder bounds (on `closedBall 0 (r₀.val / 2)` for every
chart center `x₁ ∈ D.domain`) to full-ball `C^{2,1/2}` bounds on `closedBall 0 r₀.val` via
Blaschke chart transitions. -/
lemma chartC2Alpha_bounds_of_halfBall_holder {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {η : E → ℝ} (hη : ContDiffOn ℝ 2 η D.domain)
    {M₀ H : ℝ} (hM₀ : 0 ≤ M₀) (hH : 0 ≤ H)
    (hbound : ∀ x ∈ D.domain, |η x| ≤ M₀)
    (hHalf : ∀ x₁ ∈ D.domain,
      HolderOnWith H.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁))
        (closedBall (0 : E) (r₀.val / 2))) :
    let B₁ : ℝ := Real.sqrt 2 * (4 * M₀ / r₀.val + H * (r₀.val / 4) ^ (3 / 2 : ℝ))
    let B₂ : ℝ := 2 * (32 * M₀ / r₀.val ^ 2 + 3 * H * (r₀.val / 4) ^ (1 / 2 : ℝ))
    let B_H : ℝ := 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * H +
      2 * B₂ * (r₀.val / (2 * Real.sqrt 2)) ^ (-(1 / 2 : ℝ))
    ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ ≤ B₁) ∧
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ ≤ B₂) ∧
      HolderOnWith B_H.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) := by
  intro B₁ B₂ B_H x₀ hx₀
  have hr₀_pos : 0 < r₀.val := r₀.pos
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith)
  have hzero : ∀ x₁ ∈ D.domain,
      ‖fderiv ℝ (η ∘ D.chartMap x₁) 0‖ ≤ 4 * M₀ / r₀.val + H * (r₀.val / 4) ^ (3 / 2 : ℝ) ∧
      ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0‖ ≤
        32 * M₀ / r₀.val ^ 2 + 3 * H * (r₀.val / 4) ^ (1 / 2 : ℝ) := fun x₁ hx₁ ↦ by
    have hcd : ContDiffOn ℝ 2 (η ∘ D.chartMap x₁) (ball (0 : E) r₀.val) :=
      hη.comp ((D.contDiff_chartMap x₁).of_le (by simp)).contDiffOn fun z hz ↦
        r₀.mapsTo x₁ hx₁ (hsub (ball_subset_closedBall hz))
    have hM' : ∀ z ∈ closedBall (0 : E) (r₀.val / 2), ‖(η ∘ D.chartMap x₁) z‖ ≤ M₀ := fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact hbound _ (r₀.mapsTo x₁ hx₁ (closedBall_subset_closedBall (by linarith) hz))
    have h1 := (hHalf x₁ hx₁).norm_fderiv_le_of_contDiffOn isOpen_ball hcd
      (closedBall_subset_ball (by linarith)) hM' (ε := r₀.val / 4) (by positivity)
      (closedBall_subset_closedBall (by linarith))
    have h2 := (hHalf x₁ hx₁).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hcd
      (closedBall_subset_ball (by linarith)) hM' (ε := r₀.val / 4) (by positivity)
      (closedBall_subset_closedBall (by linarith))
    have hw : (weightedAlpha : ℝ) = 1 / 2 := rfl
    have he1 : 1 + (weightedAlpha : ℝ) = 3 / 2 := by rw [hw]; norm_num
    rw [Real.coe_toNNReal _ hH, he1] at h1
    rw [Real.coe_toNNReal _ hH, hw] at h2
    refine ⟨?_, ?_⟩
    · have : M₀ / (r₀.val / 4) = 4 * M₀ / r₀.val := by ring
      linarith
    · have : 2 * M₀ / (r₀.val / 4) ^ 2 = 32 * M₀ / r₀.val ^ 2 := by ring
      linarith
  have hB1 : ∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ ≤ B₁ := by
    intro y hy
    have hx₁ : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    rw [fderiv_comp_chartTransition D hx₀ (hsub hy) hη y (hsub hy), sub_self, map_zero]
    have hL := (chartTransition_bounds D hr₀ hx₀ (hsub hy)).2
    have h0 := (hzero _ hx₁).1
    calc ‖(fderiv ℝ (η ∘ D.chartMap (D.chartMap x₀ y)) 0).comp
            (chartTransition D x₀ (D.chartMap x₀ y))‖
        ≤ ‖fderiv ℝ (η ∘ D.chartMap (D.chartMap x₀ y)) 0‖ *
            ‖chartTransition D x₀ (D.chartMap x₀ y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (4 * M₀ / r₀.val + H * (r₀.val / 4) ^ (3 / 2 : ℝ)) * Real.sqrt 2 := by gcongr
      _ = B₁ := by dsimp only [B₁]; ring
  have hB2 : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ ≤ B₂ := by
    intro y hy
    have hx₁ : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    rw [iteratedFDeriv_two_comp_chartTransition D hx₀ (hsub hy) hη y (hsub hy), sub_self, map_zero]
    have hL := (chartTransition_bounds D hr₀ hx₀ (hsub hy)).2
    have h0 := (hzero _ hx₁).2
    calc ‖(iteratedFDeriv ℝ 2 (η ∘ D.chartMap (D.chartMap x₀ y)) 0).compContinuousLinearMap
            (fun _ : Fin 2 ↦ chartTransition D x₀ (D.chartMap x₀ y))‖
        ≤ ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap (D.chartMap x₀ y)) 0‖ *
            ∏ _i : Fin 2, ‖chartTransition D x₀ (D.chartMap x₀ y)‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap (D.chartMap x₀ y)) 0‖ *
            ‖chartTransition D x₀ (D.chartMap x₀ y)‖ ^ 2 := by simp [sq]
      _ ≤ (32 * M₀ / r₀.val ^ 2 + 3 * H * (r₀.val / 4) ^ (1 / 2 : ℝ)) * (Real.sqrt 2) ^ 2 := by
          gcongr
      _ = B₂ := by rw [Real.sq_sqrt (by norm_num)]; dsimp only [B₂]; ring
  refine ⟨hB1, hB2, ?_⟩
  set δ_tr : ℝ := r₀.val / (2 * Real.sqrt 2)
  have hδtr : 0 < δ_tr := by positivity
  set δnn : ℝ≥0 := ⟨δ_tr, hδtr.le⟩
  have hδnn : 0 < δnn := by exact_mod_cast hδtr
  have hB2_nonneg : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hnear : ∀ y₁ ∈ closedBall (0 : E) r₀.val, ∀ y₂ ∈ closedBall (0 : E) r₀.val,
      dist y₁ y₂ < δnn →
      dist (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₁)
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₂) ≤
        ((2 * (2 : ℝ) ^ (1 / 4 : ℝ) * H).toNNReal : ℝ) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rw [Real.coe_toNNReal _ (by positivity)]
    set x₁ := D.chartMap x₀ y₁
    set L := chartTransition D x₀ x₁
    have hx₁ : x₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₁)
    have hL := (chartTransition_bounds D hr₀ hx₀ (hsub hy₁)).2
    rw [iteratedFDeriv_two_comp_chartTransition D hx₀ (hsub hy₁) hη y₁ (hsub hy₁),
      iteratedFDeriv_two_comp_chartTransition D hx₀ (hsub hy₁) hη y₂ (hsub hy₂),
      sub_self, map_zero, dist_eq_norm]
    have hmem2 : L (y₂ - y₁) ∈ closedBall (0 : E) (r₀.val / 2) := by
      rw [mem_closedBall, dist_zero_right]
      have hlt' : ‖y₂ - y₁‖ ≤ δ_tr := by
        rw [← dist_eq_norm, dist_comm]; exact le_of_lt hlt
      calc ‖L (y₂ - y₁)‖ ≤ ‖L‖ * ‖y₂ - y₁‖ := L.le_opNorm _
        _ ≤ Real.sqrt 2 * δ_tr := by gcongr
        _ = r₀.val / 2 := by dsimp only [δ_tr]; field_simp
    have hdiff_eq : (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0).compContinuousLinearMap
          (fun _ : Fin 2 ↦ L) -
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) (L (y₂ - y₁))).compContinuousLinearMap
          (fun _ : Fin 2 ↦ L) =
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0 -
          iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) (L (y₂ - y₁))).compContinuousLinearMap
          (fun _ : Fin 2 ↦ L) := by
      ext v; simp
    rw [hdiff_eq]
    have hHalf_d := (hHalf x₁ hx₁).dist_le (mem_closedBall_self (by positivity)) hmem2
    rw [Real.coe_toNNReal _ hH, dist_eq_norm, dist_zero_left] at hHalf_d
    have hL_pow : ‖L (y₂ - y₁)‖ ^ (weightedAlpha : ℝ) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
      have hw : (weightedAlpha : ℝ) = 1 / 2 := rfl
      rw [hw]
      have h1 : ‖L (y₂ - y₁)‖ ≤ Real.sqrt 2 * dist y₁ y₂ := by
        rw [dist_comm, dist_eq_norm]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      have h2 : (Real.sqrt 2) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
      calc ‖L (y₂ - y₁)‖ ^ (1 / 2 : ℝ)
          ≤ (Real.sqrt 2 * dist y₁ y₂) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
        _ = (Real.sqrt 2) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (Real.sqrt_nonneg 2) dist_nonneg
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by rw [h2]
    calc ‖(iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0 -
            iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) (L (y₂ - y₁))).compContinuousLinearMap
            (fun _ : Fin 2 ↦ L)‖
        ≤ ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0 -
            iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) (L (y₂ - y₁))‖ *
            ∏ _i : Fin 2, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) 0 -
            iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁) (L (y₂ - y₁))‖ * ‖L‖ ^ 2 := by simp [sq]
      _ ≤ (H * ‖L (y₂ - y₁)‖ ^ (weightedAlpha : ℝ)) * (Real.sqrt 2) ^ 2 := by gcongr
      _ ≤ (H * ((2 : ℝ) ^ (1 / 4 : ℝ) * dist y₁ y₂ ^ (weightedAlpha : ℝ))) * 2 := by
          rw [Real.sq_sqrt (by norm_num)]; gcongr
      _ = 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * H * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by ring
  have hfar : ∀ y₁ ∈ closedBall (0 : E) r₀.val, ∀ y₂ ∈ closedBall (0 : E) r₀.val,
      dist (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₁)
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₂) ≤ ((2 * B₂).toNNReal : ℝ) :=
    fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith [dist_le_norm_add_norm (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₁)
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y₂), hB2 y₁ hy₁, hB2 y₂ hy₂]
  have hcov := HolderOnWith.of_dist_lt_of_dist_le (r := weightedAlpha) hδnn hnear hfar
  refine hcov.mono_const ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by dsimp only [B_H]; positivity)]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hw : (weightedAlpha : ℝ) = 1 / 2 := rfl
  rw [hw]
  exact le_rfl

end ChartTransition

end PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification
