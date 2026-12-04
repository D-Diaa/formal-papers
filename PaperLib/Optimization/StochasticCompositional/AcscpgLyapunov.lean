/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.StochasticCompositional.AcscpgConvergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Step Lyapunov Descent Inequality for ACSCPG

One-step Lyapunov descent inequality for the Accelerated Constrained Stochastic Compositional
Proximal Gradient (ACSCPG) algorithm on `Optimization.CompositionalProblem`:

- **`Optimization.acscpg_lyapunov_step_le`**:
  Complete one-step descent inequality for
  `2 * α_t * 𝔼[F(x_{t+1}) - F(x⋆)] + 2 * δ_t * 𝔼[P(x_{t+1}) - P(x⋆)] +`
  `2 * α_t * 𝔼[R(x_{t+1}) - R(x⋆)] + 𝔼[‖x_{t+1} - x⋆‖ ^ 2]`,
  including all four cubic smoothness powers `α_t ^ 3 + α_t ^ 2 * δ_t + α_t * δ_t ^ 2 + δ_t ^ 3`
  together with the tracking-error Young-inequality terms in `γ > 0` and variance-regularization
  terms in `η > 0`.

## Main declarations

- `Optimization.acscpg_lyapunov_step_le`
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Optimization

/-! ### One-step Lyapunov descent inequality -/

section LyapunovStep

private noncomputable def stochGradF {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (s : Ξ) :
    EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint (euclidGrad prob.f y)

private noncomputable def stochGradP {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : Ξ) :
    EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint (euclidGrad (huberCompositePenalty prob) z)

private lemma norm_stochGradF_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (s : Ξ) :
    ‖stochGradF prob x y s‖ ≤ prob.boundG * prob.boundF := by
  rw [stochGradF]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, norm_euclidGrad]
  exact mul_le_mul (prob.hg_grad_bound x s) (prob.hf_grad_bound y) (norm_nonneg _) prob.hB_g

private lemma norm_stochGradP_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : Ξ) :
    ‖stochGradP prob x z s‖ ≤ prob.boundH * (prob.boundQ * (Real.sqrt J * prob.cHuber)) := by
  rw [stochGradP]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (prob.hh_grad_bound x s) (norm_euclidGrad_huberCompositePenalty_le prob z)
    (norm_nonneg _) prob.hB_h

private lemma norm_stochGradF_sub_mean_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (s : Ξ) :
    ‖stochGradF prob x y s - stochGradF prob x (meanMap prob.probLaw prob.g x) s‖ ≤
      prob.boundG * prob.lipF * ‖y - meanMap prob.probLaw prob.g x‖ := by
  have heq : stochGradF prob x y s - stochGradF prob x (meanMap prob.probLaw prob.g x) s =
      (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint
        (euclidGrad prob.f y - euclidGrad prob.f (meanMap prob.probLaw prob.g x)) := by
    simp only [stochGradF, map_sub]
  rw [heq]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, euclidGrad_def, euclidGrad_def, ← map_sub,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map, mul_assoc]
  exact mul_le_mul (prob.hg_grad_bound x s)
    (prob.hf_grad_lip y (meanMap prob.probLaw prob.g x)) (norm_nonneg _) prob.hB_g

private lemma norm_stochGradP_sub_mean_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s : Ξ) :
    ‖stochGradP prob x z s - stochGradP prob x (meanMap prob.probLaw prob.h x) s‖ ≤
      prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2) *
        ‖z - meanMap prob.probLaw prob.h x‖ := by
  have heq : stochGradP prob x z s - stochGradP prob x (meanMap prob.probLaw prob.h x) s =
      (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint
        (euclidGrad (huberCompositePenalty prob) z -
          euclidGrad (huberCompositePenalty prob) (meanMap prob.probLaw prob.h x)) := by
    simp only [stochGradP, map_sub]
  rw [heq]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, mul_assoc]
  have hlip := norm_sub_euclidGrad_huberCompositePenalty_le prob z (meanMap prob.probLaw prob.h x)
  rw [add_comm (prob.boundQ ^ 2)] at hlip
  exact mul_le_mul (prob.hh_grad_bound x s) hlip (norm_nonneg _) prob.hB_h

private lemma meanMap_stochGradF_eq {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    meanMap prob.probLaw (fun u s ↦ stochGradF prob u (meanMap prob.probLaw prob.g u) s) x =
      euclidGrad (compositionalF prob) x := by
  apply ext_inner_right ℝ
  intro w
  let v := euclidGrad prob.f (meanMap prob.probLaw prob.g x)
  have hinner_s : ∀ s,
      ⟪(fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v, w⟫_ℝ =
        ⟪v, fderiv ℝ (fun u ↦ prob.g u s) x w⟫_ℝ := fun s ↦
    ContinuousLinearMap.adjoint_inner_left _ w v
  have hint_adj :
      Integrable (fun s ↦ (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff
        prob.hg_grad_lip).comp (measurable_const.prodMk measurable_id)
    have hmeas_adj : Measurable (fun s ↦ (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        ((ContinuousLinearMap.adjoint.continuous.measurable.comp hmeas_fd).prodMk measurable_const)
    exact Integrable.of_bound hmeas_adj.aestronglyMeasurable (prob.boundG * prob.boundF)
      (Eventually.of_forall fun s ↦ norm_stochGradF_le prob x _ s)
  have hint_fd : Integrable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x w) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff
        prob.hg_grad_lip).comp (measurable_const.prodMk measurable_id)
    have hmeas_ev : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x w) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (hmeas_fd.prodMk measurable_const)
    exact Integrable.of_bound hmeas_ev.aestronglyMeasurable (prob.boundG * ‖w‖)
      (Eventually.of_forall fun s ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (prob.hg_grad_bound x s) (norm_nonneg _)))
  have hint_clm : Integrable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff
        prob.hg_grad_lip).comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hmeas_fd.aestronglyMeasurable prob.boundG
      (Eventually.of_forall fun s ↦ prob.hg_grad_bound x s)
  have hcomm1 : ∫ s, ⟪w, (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v⟫_ℝ ∂prob.probLaw =
      ⟪w, ∫ s, (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v ∂prob.probLaw⟫_ℝ :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hint_adj
  have hcomm2 : ∫ s, ⟪v, fderiv ℝ (fun u ↦ prob.g u s) x w⟫_ℝ ∂prob.probLaw =
      ⟪v, ∫ s, fderiv ℝ (fun u ↦ prob.g u s) x w ∂prob.probLaw⟫_ℝ :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_fd
  have hfd := (hasFDerivAt_meanMap prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g
    prob.hg_grad_bound prob.hg_grad_lip prob.hg_memLp x).fderiv
  have hLHS : ⟪meanMap prob.probLaw
      (fun u s ↦ stochGradF prob u (meanMap prob.probLaw prob.g u) s) x, w⟫_ℝ =
      ⟪v, (∫ s, fderiv ℝ (fun u ↦ prob.g u s) x w ∂prob.probLaw)⟫_ℝ := by
    rw [meanMap_def]; dsimp only [stochGradF]
    calc
      ⟪∫ s, (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v ∂prob.probLaw, w⟫_ℝ
          = ⟪w, ∫ s, (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v ∂prob.probLaw⟫_ℝ :=
              real_inner_comm w _
      _ = ∫ s, ⟪w, (fderiv ℝ (fun u ↦ prob.g u s) x).adjoint v⟫_ℝ ∂prob.probLaw := hcomm1.symm
      _ = ∫ s, ⟪v, fderiv ℝ (fun u ↦ prob.g u s) x w⟫_ℝ ∂prob.probLaw := by
            congr 1; ext s; rw [real_inner_comm, hinner_s s]
      _ = ⟪v, ∫ s, fderiv ℝ (fun u ↦ prob.g u s) x w ∂prob.probLaw⟫_ℝ := hcomm2
  rw [hLHS, ← ContinuousLinearMap.integral_apply hint_clm w, ← hfd,
    ← ContinuousLinearMap.adjoint_inner_left, euclidGrad_compositionalF]

private lemma meanMap_stochGradP_eq {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    meanMap prob.probLaw (fun u s ↦ stochGradP prob u (meanMap prob.probLaw prob.h u) s) x =
      euclidGrad (compositionalP prob) x := by
  apply ext_inner_right ℝ
  intro w
  let v := euclidGrad (huberCompositePenalty prob) (meanMap prob.probLaw prob.h x)
  have hinner_s : ∀ s,
      ⟪(fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v, w⟫_ℝ =
        ⟪v, fderiv ℝ (fun u ↦ prob.h u s) x w⟫_ℝ := fun s ↦
    ContinuousLinearMap.adjoint_inner_left _ w v
  have hint_adj :
      Integrable (fun s ↦ (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff
        prob.hh_grad_lip).comp (measurable_const.prodMk measurable_id)
    have hmeas_adj : Measurable (fun s ↦ (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        ((ContinuousLinearMap.adjoint.continuous.measurable.comp hmeas_fd).prodMk measurable_const)
    exact Integrable.of_bound hmeas_adj.aestronglyMeasurable
      (prob.boundH * (prob.boundQ * (Real.sqrt J * prob.cHuber)))
      (Eventually.of_forall fun s ↦ norm_stochGradP_le prob x _ s)
  have hint_fd : Integrable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x w) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff
        prob.hh_grad_lip).comp (measurable_const.prodMk measurable_id)
    have hmeas_ev : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x w) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (hmeas_fd.prodMk measurable_const)
    exact Integrable.of_bound hmeas_ev.aestronglyMeasurable (prob.boundH * ‖w‖)
      (Eventually.of_forall fun s ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (prob.hh_grad_bound x s) (norm_nonneg _)))
  have hint_clm : Integrable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) prob.probLaw := by
    have hmeas_fd : Measurable (fun s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) :=
      (measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff
        prob.hh_grad_lip).comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hmeas_fd.aestronglyMeasurable prob.boundH
      (Eventually.of_forall fun s ↦ prob.hh_grad_bound x s)
  have hcomm1 : ∫ s, ⟪w, (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v⟫_ℝ ∂prob.probLaw =
      ⟪w, ∫ s, (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v ∂prob.probLaw⟫_ℝ :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hint_adj
  have hcomm2 : ∫ s, ⟪v, fderiv ℝ (fun u ↦ prob.h u s) x w⟫_ℝ ∂prob.probLaw =
      ⟪v, ∫ s, fderiv ℝ (fun u ↦ prob.h u s) x w ∂prob.probLaw⟫_ℝ :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_fd
  have hfd := (hasFDerivAt_meanMap prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h
    prob.hh_grad_bound prob.hh_grad_lip prob.hh_memLp x).fderiv
  have hLHS : ⟪meanMap prob.probLaw
      (fun u s ↦ stochGradP prob u (meanMap prob.probLaw prob.h u) s) x, w⟫_ℝ =
      ⟪v, (∫ s, fderiv ℝ (fun u ↦ prob.h u s) x w ∂prob.probLaw)⟫_ℝ := by
    rw [meanMap_def]; dsimp only [stochGradP]
    calc
      ⟪∫ s, (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v ∂prob.probLaw, w⟫_ℝ
          = ⟪w, ∫ s, (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v ∂prob.probLaw⟫_ℝ :=
              real_inner_comm w _
      _ = ∫ s, ⟪w, (fderiv ℝ (fun u ↦ prob.h u s) x).adjoint v⟫_ℝ ∂prob.probLaw := hcomm1.symm
      _ = ∫ s, ⟪v, fderiv ℝ (fun u ↦ prob.h u s) x w⟫_ℝ ∂prob.probLaw := by
            congr 1; ext s; rw [real_inner_comm, hinner_s s]
      _ = ⟪v, ∫ s, fderiv ℝ (fun u ↦ prob.h u s) x w ∂prob.probLaw⟫_ℝ := hcomm2
  rw [hLHS, ← ContinuousLinearMap.integral_apply hint_clm w, ← hfd,
    ← ContinuousLinearMap.adjoint_inner_left, euclidGrad_compositionalP]

private lemma two_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ} (hθ : 0 < θ) (u v : E) :
    2 * ⟪u, v⟫_ℝ ≤ θ * ‖u‖ ^ 2 + (1 / θ) * ‖v‖ ^ 2 := by
  have h1 : 2 * ⟪u, v⟫_ℝ ≤ 2 * (‖u‖ * ‖v‖) := by
    have := real_inner_le_norm u v
    linarith
  have hsq : 0 ≤ (Real.sqrt θ * ‖u‖ - (1 / Real.sqrt θ) * ‖v‖) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hid : (Real.sqrt θ * ‖u‖ - (1 / Real.sqrt θ) * ‖v‖) ^ 2 =
      θ * ‖u‖ ^ 2 + (1 / θ) * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
    have h1' : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.le
    calc
      (Real.sqrt θ * ‖u‖ - (1 / Real.sqrt θ) * ‖v‖) ^ 2
          = (Real.sqrt θ) ^ 2 * ‖u‖ ^ 2 + (1 / (Real.sqrt θ) ^ 2) * ‖v‖ ^ 2 -
              2 * (Real.sqrt θ * (1 / Real.sqrt θ)) * (‖u‖ * ‖v‖) := by ring
      _ = θ * ‖u‖ ^ 2 + (1 / θ) * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
            rw [h1', mul_one_div_cancel hrt]
            ring
  linarith

private lemma continuous_euclidGrad_of_lip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖euclidGrad φ u - euclidGrad φ v‖ ≤ L * ‖u - v‖) :
    Continuous (euclidGrad φ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip u v).continuous

private lemma integrable_tracker_sub_mean_sq {n m d J k : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hξ_law : ∀ t, Measure.map (ξ t) P = prob.probLaw)
    (hα_pos : ∀ t, 1 ≤ t → 0 < α t)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun x ↦ G x s))
    {B_G L_G : ℝ} (hB_G : 0 ≤ B_G) (hG_grad_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ≤ B_G)
    (hG_grad_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 prob.probLaw)
    {σSq : ℝ} (_hσSq : 0 ≤ σSq) (hG_sec : ∀ x, ∫ s, ‖G x s‖ ^ 2 ∂prob.probLaw ≤ σSq)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (hY_one : ∀ ω, Y 1 ω = 0)
    (hY_succ : ∀ {t} (_ht : 1 ≤ t) ω,
      Y (t + 1) ω = (1 - β t) • Y t ω +
        β t • G (acscpgW prob α β δ ξ x₁ (t + 1) ω) (ξ (t + 1) ω))
    (hY_meas : ∀ t, 1 ≤ t → Measurable (Y t)) :
    ∀ t, 1 ≤ t → Integrable (fun ω ↦
      ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2) P := by
  have hcomp := measurable_acscpg_components prob α β δ ξ x₁ hξ hα_pos
  have hG_unc : Measurable (Function.uncurry G) := measurable_uncurry_innerMap hG_meas hG_diff
  have hnext_int : ∀ u, 1 ≤ u →
      Integrable (fun ω ↦ ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ ^ 2) P := by
    intro u hu
    let W := acscpgW prob α β δ ξ x₁ (u + 1)
    let V := ξ (u + 1)
    have hW_meas : Measurable W := by
      have heq : W = fun ω ↦ (1 - 1 / β u) • acscpgX prob α β δ ξ x₁ u ω +
          (1 / β u) • acscpgX prob α β δ ξ x₁ (u + 1) ω := by
        funext ω; exact acscpgW_succ prob α β δ ξ x₁ hu ω
      rw [heq]
      exact ((hcomp u hu).1.const_smul (1 - 1 / β u)).add
        ((hcomp u hu).2.2.2.2.const_smul (1 / β u))
    have hWV_indep : ProbabilityTheory.IndepFun W V P := by
      have hind := indepFun_acscpgStep_next_xi prob α β δ ξ x₁ hξ hξ_indep hα_pos hu
      exact hind.comp (measurable_fst.comp measurable_fst) measurable_id
    let Φ : EuclideanSpace ℝ (Fin n) × Ξ → ℝ := fun q ↦ ‖G q.1 q.2‖ ^ 2
    have hΦ_meas : Measurable Φ := hG_unc.norm.pow_const 2
    have hΦ_s : ∀ x, Integrable (fun s ↦ Φ (x, s)) prob.probLaw := fun x ↦ by
      simpa only [Φ, ENNReal.toReal_ofNat, Real.rpow_two] using
        (hG_memLp x).integrable_norm_rpow (by norm_num) (by norm_num)
    have hΦ_prod : Integrable Φ ((Measure.map W P).prod prob.probLaw) := by
      rw [MeasureTheory.integrable_prod_iff hΦ_meas.aestronglyMeasurable]
      refine ⟨Eventually.of_forall hΦ_s, ?_⟩
      refine Integrable.of_bound ?_ σSq (Eventually.of_forall fun x ↦ ?_)
      · exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
          hΦ_meas.norm.stronglyMeasurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun s ↦ norm_nonneg _)]
        have heq : (fun s ↦ ‖Φ (x, s)‖) = fun s ↦ ‖G x s‖ ^ 2 := by
          funext s; exact Real.norm_of_nonneg (sq_nonneg _)
        rw [heq]
        exact hG_sec x
    have hprod_map :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hW_meas.aemeasurable (hξ (u + 1)).aemeasurable).1 hWV_indep
    rw [hξ_law (u + 1)] at hprod_map
    rw [← hprod_map] at hΦ_prod
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hW_meas.prodMk (hξ (u + 1))).aemeasurable).1 hΦ_prod
  have hY_sq : ∀ t, 1 ≤ t → Integrable (fun ω ↦ ‖Y t ω‖ ^ 2) P := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have heq : (fun ω ↦ ‖Y 1 ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        funext ω; simp [hY_one ω]
      rw [heq]
      exact integrable_const 0
    | succ u hu ih =>
      have hmeas_u1 : Measurable (fun ω ↦ ‖Y (u + 1) ω‖ ^ 2) :=
        (hY_meas (u + 1) (by omega)).norm.pow_const 2
      have hdom : ∀ ω, ‖Y (u + 1) ω‖ ^ 2 ≤
          2 * (1 - β u) ^ 2 * ‖Y u ω‖ ^ 2 +
            2 * (β u) ^ 2 * ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ ^ 2 := by
        intro ω
        rw [hY_succ hu ω]
        have htri : ‖(1 - β u) • Y u ω +
            β u • G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ ≤
            |1 - β u| * ‖Y u ω‖ +
              |β u| * ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hsq : ‖(1 - β u) • Y u ω +
            β u • G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ ^ 2 ≤
            (|1 - β u| * ‖Y u ω‖ +
              |β u| * ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hnonneg : 0 ≤ (|1 - β u| * ‖Y u ω‖ -
            |β u| * ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖) ^ 2 := sq_nonneg _
        have habs1 : |1 - β u| ^ 2 = (1 - β u) ^ 2 := sq_abs _
        have habs2 : |β u| ^ 2 = β u ^ 2 := sq_abs _
        nlinarith
      have hrhs : Integrable (fun ω ↦
          2 * (1 - β u) ^ 2 * ‖Y u ω‖ ^ 2 +
            2 * (β u) ^ 2 * ‖G (acscpgW prob α β δ ξ x₁ (u + 1) ω) (ξ (u + 1) ω)‖ ^ 2) P :=
        (ih.const_mul _).add ((hnext_int u hu).const_mul _)
      exact hrhs.mono' hmeas_u1.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hdom ω)
  intro t ht
  have hgbar_meas : Measurable (meanMap prob.probLaw G) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right' hG_unc.stronglyMeasurable).measurable
  have hgbar_cont : Continuous (meanMap prob.probLaw G) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasFDerivAt_meanMap prob.probLaw hG_meas hG_diff hB_G
      hG_grad_bound hG_grad_lip hG_memLp x).continuousAt
  obtain ⟨M_g, _hM_g_pos, hM_g⟩ :=
    (prob.hX_compact.image hgbar_cont).isBounded.exists_pos_norm_le
  have hmeas_err : Measurable (fun ω ↦
      ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2) :=
    ((hY_meas t ht).sub (hgbar_meas.comp (hcomp t ht).1)).norm.pow_const 2
  have hrhs_err : Integrable (fun ω ↦ 2 * ‖Y t ω‖ ^ 2 + 2 * M_g ^ 2) P :=
    ((hY_sq t ht).const_mul 2).add (integrable_const _)
  refine hrhs_err.mono' hmeas_err.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ≤
      ‖Y t ω‖ + M_g :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hM_g _ (Set.mem_image_of_mem _
      (acscpgX_mem prob α β δ ξ hx₁ hα_pos ht ω))))
  have hsq : ‖Y t ω - meanMap prob.probLaw G (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ≤
      (‖Y t ω‖ + M_g) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hnonneg : 0 ≤ (‖Y t ω‖ - M_g) ^ 2 := sq_nonneg _
  nlinarith

/-- One-step Lyapunov descent inequality (Lemma 4): for any feasible reference point
`x_star ∈ prob.X`, step `t ≥ 1` with `0 < α t` and `0 ≤ δ t`, and auxiliary Young-inequality
parameters `γ > 0` and `η > 0`, the ACSCPG iterates satisfy the complete one-step descent bound
with all four cubic smoothness powers `α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3`. -/
theorem acscpg_lyapunov_step_le {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ x_star : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X) (hx_star : x_star ∈ prob.X)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hξ_law : ∀ t, Measure.map (ξ t) P = prob.probLaw)
    (hα_pos : ∀ t, 1 ≤ t → 0 < α t) (hδ_nonneg : ∀ t, 1 ≤ t → 0 ≤ δ t) :
    ∃ C_3 C_y C_z C_η1 C_η2 : ℝ,
      0 ≤ C_3 ∧ 0 ≤ C_y ∧ 0 ≤ C_z ∧ 0 ≤ C_η1 ∧ 0 ≤ C_η2 ∧
      ∀ (t : ℕ) (_ht : 1 ≤ t) (γ η : ℝ), 0 < γ → 0 < η →
        2 * α t * ∫ ω, (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
            compositionalF prob x_star) ∂P +
          2 * δ t * ∫ ω, (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
            compositionalP prob x_star) ∂P +
          2 * α t * ∫ ω, (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) ∂P +
          ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - x_star‖ ^ 2 ∂P ≤
        (1 + α t / γ) * ∫ ω, ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2 ∂P +
          C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) +
          C_y * (α t * γ) * ∫ ω, ‖acscpgY prob α β δ ξ x₁ t ω -
            meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P +
          C_z * (γ * δ t ^ 2 / α t) * ∫ ω, ‖acscpgZ prob α β δ ξ x₁ t ω -
            meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P +
          C_η1 * (α t * η + η * δ t ^ 2 / α t) +
          C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) := by
  obtain ⟨C_lin, hC_lin, hstep_norm⟩ :=
    acscpg_step_norm_le prob α β δ ξ hx₁ hα_pos hδ_nonneg
  obtain ⟨R_X, hR_X_pos, hR_X⟩ := prob.hX_compact.isBounded.exists_pos_norm_le
  have hR_X_nonneg : 0 ≤ R_X := hR_X_pos.le
  let L_F : ℝ := prob.boundG ^ 2 * prob.lipF + prob.lipG * prob.boundF
  let L_P : ℝ := prob.boundH ^ 2 * (prob.boundQ ^ 2 + prob.lipQ * (Real.sqrt J * prob.cHuber)) +
    prob.lipH * (prob.boundQ * (Real.sqrt J * prob.cHuber))
  have hL_F_nonneg : 0 ≤ L_F := by
    have := prob.hB_g; have := prob.hL_f; have := prob.hB_f; have := prob.hL_g; positivity
  have hL_P_nonneg : 0 ≤ L_P := by
    have := prob.hB_h; have := prob.hL_q; have := prob.hcHuber_nonneg; have := prob.hB_q
    have := prob.hL_h; positivity
  let B_GF : ℝ := prob.boundG * prob.boundF
  let B_GP : ℝ := prob.boundH * (prob.boundQ * (Real.sqrt J * prob.cHuber))
  have hB_GF_nonneg : 0 ≤ B_GF := mul_nonneg prob.hB_g prob.hB_f
  have hB_GP_nonneg : 0 ≤ B_GP := by
    have := prob.hB_h; have := prob.hB_q; have := prob.hcHuber_nonneg; positivity
  let C_3 : ℝ := 3 * max L_F L_P * C_lin ^ 2
  let C_y : ℝ := 2 * (prob.boundG * prob.lipF) ^ 2
  let C_z : ℝ := 2 * (prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2)) ^ 2
  let C_η1 : ℝ := 8 * max (B_GF ^ 2) (B_GP ^ 2)
  let C_η2 : ℝ := 2 * C_lin ^ 2
  refine ⟨C_3, C_y, C_z, C_η1, C_η2, by positivity, by positivity, by positivity,
    by positivity, by positivity, fun t ht γ η hγ hη ↦ ?_⟩
  have hαt : 0 < α t := hα_pos t ht
  have hδt : 0 ≤ δ t := hδ_nonneg t ht
  have hcomp := measurable_acscpg_components prob α β δ ξ x₁ hξ hα_pos
  have hF_diff : Differentiable ℝ (compositionalF prob) := differentiable_compositionalF prob
  have hP_diff : Differentiable ℝ (compositionalP prob) := differentiable_compositionalP prob
  have hF_lip : ∀ u v, ‖euclidGrad (compositionalF prob) u - euclidGrad (compositionalF prob) v‖ ≤
      L_F * ‖u - v‖ := norm_sub_euclidGrad_compositionalF_le prob
  have hP_lip : ∀ u v, ‖euclidGrad (compositionalP prob) u - euclidGrad (compositionalP prob) v‖ ≤
      L_P * ‖u - v‖ := norm_sub_euclidGrad_compositionalP_le prob
  have hR_cont : Continuous prob.R :=
    continuousOn_univ.1 (prob.hR_convex.continuousOn isOpen_univ)
  let GF : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n) :=
    fun u s ↦ stochGradF prob u (meanMap prob.probLaw prob.g u) s
  have hGF_meas : Measurable (Function.uncurry GF) := by
    have hfd_unc : Measurable (Function.uncurry fun u s ↦ fderiv ℝ (fun v ↦ prob.g v s) u) :=
      measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff prob.hg_grad_lip
    have hg_unc : Measurable (Function.uncurry prob.g) :=
      measurable_uncurry_innerMap prob.hg_meas prob.hg_diff
    have hgbar_meas : Measurable (meanMap prob.probLaw prob.g) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right' hg_unc.stronglyMeasurable).measurable
    have hf_grad_cont : Continuous (euclidGrad prob.f) :=
      continuous_euclidGrad_of_lip prob.hL_f fun y₁ y₂ ↦ by
        rw [euclidGrad_def, euclidGrad_def, ← map_sub,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map]
        exact prob.hf_grad_lip y₁ y₂
    have hgf_meas : Measurable (fun u ↦ euclidGrad prob.f (meanMap prob.probLaw prob.g u)) :=
      hf_grad_cont.measurable.comp hgbar_meas
    exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((ContinuousLinearMap.adjoint.continuous.measurable.comp hfd_unc).prodMk
        (hgf_meas.comp measurable_fst))
  have hint_orth_F : Integrable (fun ω ↦
      ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
      acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) P := by
    refine Integrable.of_bound ?_ ((2 * B_GF) * (2 * R_X)) ?_
    · have hm1 : Measurable (fun ω ↦
          euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
            GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω)) :=
        ((continuous_euclidGrad_of_lip hL_F_nonneg hF_lip).measurable.comp (hcomp t ht).1).sub
          (hGF_meas.comp ((hcomp t ht).1.prodMk (hξ t)))
      have hm2 : Measurable (fun ω ↦ acscpgX prob α β δ ξ x₁ t ω - x_star) :=
        (hcomp t ht).1.sub measurable_const
      exact (continuous_inner.measurable.comp (hm1.prodMk hm2)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      have hg1 : ‖euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω)‖ ≤ 2 * B_GF := by
        have := norm_sub_le (euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω))
          (GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω))
        linarith [norm_euclidGrad_compositionalF_le prob (acscpgX prob α β δ ξ x₁ t ω),
          norm_stochGradF_le prob (acscpgX prob α β δ ξ x₁ t ω)
            (meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)) (ξ t ω)]
      have hx1 : ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ≤ 2 * R_X := by
        have := norm_sub_le (acscpgX prob α β δ ξ x₁ t ω) x_star
        linarith [hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos ht ω), hR_X _ hx_star]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hg1 hx1 (norm_nonneg _) (by positivity))
  have horth_F : ∫ ω, ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
      GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
      acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ ∂P = 0 := by
    have hGF_int : ∀ u, Integrable (GF u) prob.probLaw := fun u ↦
      Integrable.of_bound
        (hGF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        B_GF (Eventually.of_forall fun s ↦ norm_stochGradF_le prob u _ s)
    have hmean_eq : ∀ u, meanMap prob.probLaw GF u = euclidGrad (compositionalF prob) u :=
      fun u ↦ meanMap_stochGradF_eq prob u
    have hneg : (fun ω ↦ ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
        acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) =
        fun ω ↦ -⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GF (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ := by
      ext ω
      rw [hmean_eq, real_inner_comm, ← inner_neg_right, neg_sub]
    have hinner_int : Integrable (fun ω ↦
        ⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GF (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ) P := by
      have hrew : (fun ω ↦ ⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GF (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ) =
          fun ω ↦ -(⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
            GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
            acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) := by
        ext ω
        rw [congrFun hneg ω, neg_neg]
      rw [hrew]
      exact hint_orth_F.neg
    have h0 := integral_indepFun_inner_sub_eq_zero (hcomp t ht).1 (hξ t)
      (indepFun_acscpgX_xi prob α β δ ξ x₁ hξ hξ_indep hα_pos ht)
      (hξ_law t) (fun u ↦ u - x_star) (measurable_id.sub measurable_const)
      GF hGF_meas hGF_int hinner_int
    simp only [meanMap_def] at hneg
    rw [hneg, integral_neg, h0, neg_zero]
  let GP : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n) :=
    fun u s ↦ stochGradP prob u (meanMap prob.probLaw prob.h u) s
  have hGP_meas : Measurable (Function.uncurry GP) := by
    have hfd_unc : Measurable (Function.uncurry fun u s ↦ fderiv ℝ (fun v ↦ prob.h v s) u) :=
      measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff prob.hh_grad_lip
    have hh_unc : Measurable (Function.uncurry prob.h) :=
      measurable_uncurry_innerMap prob.hh_meas prob.hh_diff
    have hhbar_meas : Measurable (meanMap prob.probLaw prob.h) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right' hh_unc.stronglyMeasurable).measurable
    have hp_grad_cont : Continuous (euclidGrad (huberCompositePenalty prob)) :=
      continuous_euclidGrad_of_lip
        (add_nonneg (sq_nonneg _) (mul_nonneg prob.hL_q (mul_nonneg (Real.sqrt_nonneg _)
          prob.hcHuber_nonneg)))
        (norm_sub_euclidGrad_huberCompositePenalty_le prob)
    have hgp_meas : Measurable (fun u ↦
        euclidGrad (huberCompositePenalty prob) (meanMap prob.probLaw prob.h u)) :=
      hp_grad_cont.measurable.comp hhbar_meas
    exact isBoundedBilinearMap_apply.continuous.measurable.comp
      ((ContinuousLinearMap.adjoint.continuous.measurable.comp hfd_unc).prodMk
        (hgp_meas.comp measurable_fst))
  have hint_orth_P : Integrable (fun ω ↦
      ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
      acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) P := by
    refine Integrable.of_bound ?_ ((2 * B_GP) * (2 * R_X)) ?_
    · have hm1 : Measurable (fun ω ↦
          euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
            GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω)) :=
        ((continuous_euclidGrad_of_lip hL_P_nonneg hP_lip).measurable.comp (hcomp t ht).1).sub
          (hGP_meas.comp ((hcomp t ht).1.prodMk (hξ t)))
      have hm2 : Measurable (fun ω ↦ acscpgX prob α β δ ξ x₁ t ω - x_star) :=
        (hcomp t ht).1.sub measurable_const
      exact (continuous_inner.measurable.comp (hm1.prodMk hm2)).aestronglyMeasurable
    · refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      have hg1 : ‖euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω)‖ ≤ 2 * B_GP := by
        have := norm_sub_le (euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω))
          (GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω))
        linarith [norm_euclidGrad_compositionalP_le prob (acscpgX prob α β δ ξ x₁ t ω),
          norm_stochGradP_le prob (acscpgX prob α β δ ξ x₁ t ω)
            (meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)) (ξ t ω)]
      have hx1 : ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ≤ 2 * R_X := by
        have := norm_sub_le (acscpgX prob α β δ ξ x₁ t ω) x_star
        linarith [hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos ht ω), hR_X _ hx_star]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hg1 hx1 (norm_nonneg _) (by positivity))
  have horth_P : ∫ ω, ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
      GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
      acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ ∂P = 0 := by
    have hGP_int : ∀ u, Integrable (GP u) prob.probLaw := fun u ↦
      Integrable.of_bound
        (hGP_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        B_GP (Eventually.of_forall fun s ↦ norm_stochGradP_le prob u _ s)
    have hmean_eq : ∀ u, meanMap prob.probLaw GP u = euclidGrad (compositionalP prob) u :=
      fun u ↦ meanMap_stochGradP_eq prob u
    have hneg : (fun ω ↦ ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
        acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) =
        fun ω ↦ -⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GP (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ := by
      ext ω
      rw [hmean_eq, real_inner_comm, ← inner_neg_right, neg_sub]
    have hinner_int : Integrable (fun ω ↦
        ⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GP (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ) P := by
      have hrew : (fun ω ↦ ⟪acscpgX prob α β δ ξ x₁ t ω - x_star,
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω) -
            meanMap prob.probLaw GP (acscpgX prob α β δ ξ x₁ t ω)⟫_ℝ) =
          fun ω ↦ -(⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
            GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
            acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) := by
        ext ω
        rw [congrFun hneg ω, neg_neg]
      rw [hrew]
      exact hint_orth_P.neg
    have h0 := integral_indepFun_inner_sub_eq_zero (hcomp t ht).1 (hξ t)
      (indepFun_acscpgX_xi prob α β δ ξ x₁ hξ hξ_indep hα_pos ht)
      (hξ_law t) (fun u ↦ u - x_star) (measurable_id.sub measurable_const)
      GP hGP_meas hGP_int hinner_int
    simp only [meanMap_def] at hneg
    rw [hneg, integral_neg, h0, neg_zero]
  -- Pointwise Lyapunov inequality
  have hpt : ∀ ω,
      2 * α t * (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) +
        2 * δ t * (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star) +
        2 * α t * (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) +
        ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - x_star‖ ^ 2 ≤
      (1 + α t / γ) * ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2 +
        C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) +
        C_y * (α t * γ) * ‖acscpgY prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_z * (γ * δ t ^ 2 / α t) * ‖acscpgZ prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_η1 * (α t * η + η * δ t ^ 2 / α t) +
        C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) +
        2 * α t * ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ +
        2 * δ t * ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ := by
    intro ω
    let xt := acscpgX prob α β δ ξ x₁ t ω
    let xt1 := acscpgX prob α β δ ξ x₁ (t + 1) ω
    let yt := acscpgY prob α β δ ξ x₁ t ω
    let zt := acscpgZ prob α β δ ξ x₁ t ω
    let gx := stochGradF prob xt yt (ξ t ω)
    let hx := stochGradP prob xt zt (ξ t ω)
    let gbar_x := GF xt (ξ t ω)
    let hbar_x := GP xt (ξ t ω)
    let gradF := euclidGrad (compositionalF prob) xt
    let gradP := euclidGrad (compositionalP prob) xt
    have hxt_mem : xt ∈ prob.X := acscpgX_mem prob α β δ ξ hx₁ hα_pos ht ω
    have hxt1_mem : xt1 ∈ prob.X := acscpgX_mem prob α β δ ξ hx₁ hα_pos (by omega) ω
    let vt := gx + (δ t / α t) • hx
    have hxt1_eq : xt1 = euclidProx prob.R prob.X (α t) (xt - α t • vt) := by
      have hv_eq : xt - α t • vt = xt - α t • gx - δ t • hx := by
        dsimp only [vt]
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hαt.ne', sub_sub]
      rw [hv_eq]
      dsimp only [xt1, gx, hx, stochGradF, stochGradP]
      exact acscpgX_succ prob α β δ ξ x₁ ht ω
    have hprox := norm_euclidProx_sub_sq_le prob.hX_ne prob.hX_compact.isClosed prob.hX_convex
      (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex)
      (hR_cont.continuousOn.mono (Set.subset_univ _)) hαt xt vt hx_star
    rw [← hxt1_eq] at hprox
    have hinner_vt : 2 * α t * ⟪vt, x_star - xt1⟫_ℝ =
        2 * α t * ⟪gx, x_star - xt1⟫_ℝ + 2 * δ t * ⟪hx, x_star - xt1⟫_ℝ := by
      dsimp only [vt]
      rw [inner_add_left, real_inner_smul_left]
      have hαne : α t ≠ 0 := hαt.ne'
      field_simp [hαne]
    have hconvF : compositionalF prob xt + ⟪gradF, x_star - xt⟫_ℝ ≤ compositionalF prob x_star :=
      convexOn_tangent_le prob.hF_convex hF_diff hxt_mem hx_star
    have hconvP : compositionalP prob xt + ⟪gradP, x_star - xt⟫_ℝ ≤ compositionalP prob x_star :=
      convexOn_tangent_le (convexOn_compositionalP prob) hP_diff hxt_mem hx_star
    have hsmF : compositionalF prob xt1 ≤
        compositionalF prob xt + ⟪gradF, xt1 - xt⟫_ℝ + (L_F / 2) * ‖xt1 - xt‖ ^ 2 :=
      sub_le_add_half_norm_sq_of_lipschitzWith_euclidGrad hL_F_nonneg hF_diff hF_lip xt xt1
    have hsmP : compositionalP prob xt1 ≤
        compositionalP prob xt + ⟪gradP, xt1 - xt⟫_ℝ + (L_P / 2) * ‖xt1 - xt‖ ^ 2 :=
      sub_le_add_half_norm_sq_of_lipschitzWith_euclidGrad hL_P_nonneg hP_diff hP_lip xt xt1
    have hT1_F : ⟪gradF, x_star - xt1⟫_ℝ ≤
        compositionalF prob x_star - compositionalF prob xt1 + (L_F / 2) * ‖xt1 - xt‖ ^ 2 := by
      have hsplit : ⟪gradF, x_star - xt1⟫_ℝ = ⟪gradF, x_star - xt⟫_ℝ + ⟪gradF, xt - xt1⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      have hneg_in : ⟪gradF, xt - xt1⟫_ℝ = -⟪gradF, xt1 - xt⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hT1_P : ⟪gradP, x_star - xt1⟫_ℝ ≤
        compositionalP prob x_star - compositionalP prob xt1 + (L_P / 2) * ‖xt1 - xt‖ ^ 2 := by
      have hsplit : ⟪gradP, x_star - xt1⟫_ℝ = ⟪gradP, x_star - xt⟫_ℝ + ⟪gradP, xt - xt1⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      have hneg_in : ⟪gradP, xt - xt1⟫_ℝ = -⟪gradP, xt1 - xt⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hdx_le : ‖xt1 - xt‖ ≤ C_lin * (α t + δ t) := hstep_norm t ht ω
    have hdx_sq_le : ‖xt1 - xt‖ ^ 2 ≤ C_lin ^ 2 * (α t + δ t) ^ 2 := by
      have h1 : ‖xt1 - xt‖ ^ 2 ≤ (C_lin * (α t + δ t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdx_le 2
      linarith [show (C_lin * (α t + δ t)) ^ 2 = C_lin ^ 2 * (α t + δ t) ^ 2 by ring]
    have hcubic : 2 * α t * ((L_F / 2) * ‖xt1 - xt‖ ^ 2) +
        2 * δ t * ((L_P / 2) * ‖xt1 - xt‖ ^ 2) ≤
        C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) := by
      have h1 : α t * L_F + δ t * L_P ≤ max L_F L_P * (α t + δ t) := by
        have := mul_le_mul_of_nonneg_left (le_max_left L_F L_P) hαt.le
        have := mul_le_mul_of_nonneg_left (le_max_right L_F L_P) hδt
        linarith
      have h2 : (α t + δ t) ^ 3 ≤ 3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) := by
        have : 0 ≤ α t ^ 3 + δ t ^ 3 := by positivity
        linarith [show (α t + δ t) ^ 3 =
          α t ^ 3 + 3 * α t ^ 2 * δ t + 3 * α t * δ t ^ 2 + δ t ^ 3 by ring]
      calc
        2 * α t * ((L_F / 2) * ‖xt1 - xt‖ ^ 2) + 2 * δ t * ((L_P / 2) * ‖xt1 - xt‖ ^ 2)
            = (α t * L_F + δ t * L_P) * ‖xt1 - xt‖ ^ 2 := by ring
        _ ≤ (max L_F L_P * (α t + δ t)) * (C_lin ^ 2 * (α t + δ t) ^ 2) :=
              mul_le_mul h1 hdx_sq_le (sq_nonneg _) (by positivity)
        _ = max L_F L_P * C_lin ^ 2 * (α t + δ t) ^ 3 := by ring
        _ ≤ max L_F L_P * C_lin ^ 2 *
              (3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) := by
              dsimp only [C_3]; ring
    let errG := gx - gradF
    let errP := hx - gradP
    have herr_split : 2 * α t * ⟪errG, x_star - xt1⟫_ℝ + 2 * δ t * ⟪errP, x_star - xt1⟫_ℝ =
        (2 * α t * ⟪gradF - gbar_x, xt - x_star⟫_ℝ +
          2 * δ t * ⟪gradP - hbar_x, xt - x_star⟫_ℝ) +
        (2 * α t * ⟪gbar_x - gx, xt - x_star⟫_ℝ +
          2 * δ t * ⟪hbar_x - hx, xt - x_star⟫_ℝ) +
        (2 * α t * ⟪errG, xt - xt1⟫_ℝ + 2 * δ t * ⟪errP, xt - xt1⟫_ℝ) := by
      have h1 : ⟪errG, x_star - xt1⟫_ℝ =
          ⟪gradF - gbar_x, xt - x_star⟫_ℝ + ⟪gbar_x - gx, xt - x_star⟫_ℝ + ⟪errG, xt - xt1⟫_ℝ := by
        have : ⟪errG, x_star - xt1⟫_ℝ = ⟪errG, x_star - xt⟫_ℝ + ⟪errG, xt - xt1⟫_ℝ := by
          rw [← inner_add_right, sub_add_sub_cancel]
        have : ⟪errG, x_star - xt⟫_ℝ = -⟪errG, xt - x_star⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        have : -errG = (gradF - gbar_x) + (gbar_x - gx) := by
          dsimp only [errG]; abel
        rw [‹⟪errG, x_star - xt1⟫_ℝ = _›, ‹⟪errG, x_star - xt⟫_ℝ = _›, ← inner_neg_left,
          ‹-errG = _›, inner_add_left]
      have h2 : ⟪errP, x_star - xt1⟫_ℝ =
          ⟪gradP - hbar_x, xt - x_star⟫_ℝ + ⟪hbar_x - hx, xt - x_star⟫_ℝ + ⟪errP, xt - xt1⟫_ℝ := by
        have : ⟪errP, x_star - xt1⟫_ℝ = ⟪errP, x_star - xt⟫_ℝ + ⟪errP, xt - xt1⟫_ℝ := by
          rw [← inner_add_right, sub_add_sub_cancel]
        have : ⟪errP, x_star - xt⟫_ℝ = -⟪errP, xt - x_star⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        have : -errP = (gradP - hbar_x) + (hbar_x - hx) := by
          dsimp only [errP]; abel
        rw [‹⟪errP, x_star - xt1⟫_ℝ = _›, ‹⟪errP, x_star - xt⟫_ℝ = _›, ← inner_neg_left,
          ‹-errP = _›, inner_add_left]
      rw [h1, h2]; ring
    have hT22 : 2 * α t * ⟪gbar_x - gx, xt - x_star⟫_ℝ +
        2 * δ t * ⟪hbar_x - hx, xt - x_star⟫_ℝ ≤
        (α t / γ) * ‖xt - x_star‖ ^ 2 +
          C_y * (α t * γ) * ‖yt - meanMap prob.probLaw prob.g xt‖ ^ 2 +
          C_z * (γ * δ t ^ 2 / α t) * ‖zt - meanMap prob.probLaw prob.h xt‖ ^ 2 := by
      let u22 := (gbar_x - gx) + (δ t / α t) • (hbar_x - hx)
      have hcomb22 : 2 * α t * ⟪gbar_x - gx, xt - x_star⟫_ℝ +
          2 * δ t * ⟪hbar_x - hx, xt - x_star⟫_ℝ = α t * (2 * ⟪u22, xt - x_star⟫_ℝ) := by
        dsimp only [u22]
        rw [inner_add_left, real_inner_smul_left]
        field_simp [hαt.ne']
      have hy22 := two_inner_le_young hγ u22 (xt - x_star)
      have hu22_sq : ‖u22‖ ^ 2 ≤
          2 * ‖gbar_x - gx‖ ^ 2 + 2 * ((δ t / α t) ^ 2 * ‖hbar_x - hx‖ ^ 2) := by
        have htri : ‖u22‖ ≤ ‖gbar_x - gx‖ + (δ t / α t) * ‖hbar_x - hx‖ := by
          dsimp only [u22]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsq : ‖u22‖ ^ 2 ≤ (‖gbar_x - gx‖ + (δ t / α t) * ‖hbar_x - hx‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hnonneg : 0 ≤ (‖gbar_x - gx‖ - (δ t / α t) * ‖hbar_x - hx‖) ^ 2 := sq_nonneg _
        linarith [show (‖gbar_x - gx‖ + (δ t / α t) * ‖hbar_x - hx‖) ^ 2 +
          (‖gbar_x - gx‖ - (δ t / α t) * ‖hbar_x - hx‖) ^ 2 =
          2 * ‖gbar_x - gx‖ ^ 2 + 2 * ((δ t / α t) ^ 2 * ‖hbar_x - hx‖ ^ 2) by ring]
      have hg_lip_sq : ‖gbar_x - gx‖ ^ 2 ≤
          (prob.boundG * prob.lipF) ^ 2 * ‖yt - meanMap prob.probLaw prob.g xt‖ ^ 2 := by
        have h1 := norm_stochGradF_sub_mean_le prob xt yt (ξ t ω)
        rw [norm_sub_rev] at h1
        have h2 : ‖gbar_x - gx‖ ^ 2 ≤
            (prob.boundG * prob.lipF * ‖yt - meanMap prob.probLaw prob.g xt‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (prob.boundG * prob.lipF * ‖yt - meanMap prob.probLaw prob.g xt‖) ^ 2 =
          (prob.boundG * prob.lipF) ^ 2 * ‖yt - meanMap prob.probLaw prob.g xt‖ ^ 2 by ring]
      have hh_lip_sq : ‖hbar_x - hx‖ ^ 2 ≤
          (prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2)) ^ 2 *
            ‖zt - meanMap prob.probLaw prob.h xt‖ ^ 2 := by
        have h1 := norm_stochGradP_sub_mean_le prob xt zt (ξ t ω)
        rw [norm_sub_rev] at h1
        have h2 : ‖hbar_x - hx‖ ^ 2 ≤
            (prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2) *
              ‖zt - meanMap prob.probLaw prob.h xt‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2) *
          ‖zt - meanMap prob.probLaw prob.h xt‖) ^ 2 =
          (prob.boundH * (prob.lipQ * (Real.sqrt J * prob.cHuber) + prob.boundQ ^ 2)) ^ 2 *
            ‖zt - meanMap prob.probLaw prob.h xt‖ ^ 2 by ring]
      have hmul_α := mul_le_mul_of_nonneg_left hy22 hαt.le
      have hmul_γ := mul_le_mul_of_nonneg_left hu22_sq (mul_nonneg hαt.le hγ.le)
      have h1_eq : α t * ((1 / γ) * ‖xt - x_star‖ ^ 2) =
          (α t / γ) * ‖xt - x_star‖ ^ 2 := by ring
      have h2_eq : α t * (γ * (2 * ‖gbar_x - gx‖ ^ 2)) =
          2 * (α t * γ) * ‖gbar_x - gx‖ ^ 2 := by ring
      have h3_eq : α t * (γ * (2 * ((δ t / α t) ^ 2 * ‖hbar_x - hx‖ ^ 2))) =
          2 * (γ * δ t ^ 2 / α t) * ‖hbar_x - hx‖ ^ 2 := by
        field_simp [hαt.ne']
      have hcy_bound : 2 * (α t * γ) * ‖gbar_x - gx‖ ^ 2 ≤
          C_y * (α t * γ) * ‖yt - meanMap prob.probLaw prob.g xt‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hg_lip_sq (show 0 ≤ 2 * (α t * γ) by positivity)
        dsimp only [C_y]; linarith
      have hcz_bound : 2 * (γ * δ t ^ 2 / α t) * ‖hbar_x - hx‖ ^ 2 ≤
          C_z * (γ * δ t ^ 2 / α t) * ‖zt - meanMap prob.probLaw prob.h xt‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hh_lip_sq (show 0 ≤ 2 * (γ * δ t ^ 2 / α t) by positivity)
        dsimp only [C_z]; linarith
      linarith
    have hT23 : 2 * α t * ⟪errG, xt - xt1⟫_ℝ + 2 * δ t * ⟪errP, xt - xt1⟫_ℝ ≤
        C_η1 * (α t * η + η * δ t ^ 2 / α t) + C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) := by
      let u23 := errG + (δ t / α t) • errP
      have hcomb23 : 2 * α t * ⟪errG, xt - xt1⟫_ℝ + 2 * δ t * ⟪errP, xt - xt1⟫_ℝ =
          α t * (2 * ⟪u23, xt - xt1⟫_ℝ) := by
        dsimp only [u23]
        rw [inner_add_left, real_inner_smul_left]
        field_simp [hαt.ne']
      have hy23 := two_inner_le_young hη u23 (xt - xt1)
      have herrG_norm : ‖errG‖ ≤ 2 * B_GF := by
        dsimp only [errG, gx, gradF, B_GF]
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_stochGradF_le prob xt yt (ξ t ω), norm_euclidGrad_compositionalF_le prob xt]
      have herrP_norm : ‖errP‖ ≤ 2 * B_GP := by
        dsimp only [errP, hx, gradP, B_GP]
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_stochGradP_le prob xt zt (ξ t ω), norm_euclidGrad_compositionalP_le prob xt]
      have hu23_sq : ‖u23‖ ^ 2 ≤ 8 * B_GF ^ 2 + 8 * ((δ t / α t) ^ 2 * B_GP ^ 2) := by
        have htri : ‖u23‖ ≤ 2 * B_GF + (δ t / α t) * (2 * B_GP) := by
          dsimp only [u23]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact add_le_add herrG_norm (mul_le_mul_of_nonneg_left herrP_norm (by positivity))
        have hsq : ‖u23‖ ^ 2 ≤ (2 * B_GF + (δ t / α t) * (2 * B_GP)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hnonneg : 0 ≤ (2 * B_GF - (δ t / α t) * (2 * B_GP)) ^ 2 := sq_nonneg _
        linarith [show (2 * B_GF + (δ t / α t) * (2 * B_GP)) ^ 2 +
          (2 * B_GF - (δ t / α t) * (2 * B_GP)) ^ 2 =
          8 * B_GF ^ 2 + 8 * ((δ t / α t) ^ 2 * B_GP ^ 2) by ring]
      have hdx_sq2 : ‖xt - xt1‖ ^ 2 ≤ 2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) := by
        rw [norm_sub_rev]
        have hnonneg : 0 ≤ (α t - δ t) ^ 2 := sq_nonneg _
        have hlin : (α t + δ t) ^ 2 ≤ 2 * (α t ^ 2 + δ t ^ 2) := by
          linarith [show (α t + δ t) ^ 2 + (α t - δ t) ^ 2 = 2 * (α t ^ 2 + δ t ^ 2) by ring]
        have := mul_le_mul_of_nonneg_left hlin (sq_nonneg C_lin)
        linarith [show C_lin ^ 2 * (2 * (α t ^ 2 + δ t ^ 2)) =
          2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) by ring]
      have hterm1 : α t * (η * ‖u23‖ ^ 2) ≤ C_η1 * (α t * η + η * δ t ^ 2 / α t) := by
        have hm1 : α t * (η * ‖u23‖ ^ 2) ≤
            8 * B_GF ^ 2 * (α t * η) + 8 * B_GP ^ 2 * (η * δ t ^ 2 / α t) := by
          have := mul_le_mul_of_nonneg_left hu23_sq (show 0 ≤ α t * η by positivity)
          have heq : α t * η * (8 * B_GF ^ 2 + 8 * ((δ t / α t) ^ 2 * B_GP ^ 2)) =
              8 * B_GF ^ 2 * (α t * η) + 8 * B_GP ^ 2 * (η * δ t ^ 2 / α t) := by
            field_simp [hαt.ne']
          linarith
        have hmax1 := mul_le_mul_of_nonneg_right
          (le_max_left (B_GF ^ 2) (B_GP ^ 2)) (show 0 ≤ 8 * (α t * η) by positivity)
        have hmax2 := mul_le_mul_of_nonneg_right
          (le_max_right (B_GF ^ 2) (B_GP ^ 2)) (show 0 ≤ 8 * (η * δ t ^ 2 / α t) by positivity)
        dsimp only [C_η1]; linarith
      have hterm2 : α t * ((1 / η) * ‖xt - xt1‖ ^ 2) ≤
          C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) := by
        have := mul_le_mul_of_nonneg_left hdx_sq2 (show 0 ≤ α t * (1 / η) by positivity)
        have heq : α t * (1 / η) * (2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2)) =
            C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) := by
          dsimp only [C_η2]; field_simp [hη.ne']
        linarith
      have hmul_α := mul_le_mul_of_nonneg_left hy23 hαt.le
      linarith
    have hF_split : 2 * α t * ⟪gx, x_star - xt1⟫_ℝ =
        2 * α t * ⟪gradF, x_star - xt1⟫_ℝ + 2 * α t * ⟪errG, x_star - xt1⟫_ℝ := by
      have : gx = gradF + errG := by dsimp only [errG]; abel
      rw [this, inner_add_left]; ring
    have hP_split : 2 * δ t * ⟪hx, x_star - xt1⟫_ℝ =
        2 * δ t * ⟪gradP, x_star - xt1⟫_ℝ + 2 * δ t * ⟪errP, x_star - xt1⟫_ℝ := by
      have : hx = gradP + errP := by dsimp only [errP]; abel
      rw [this, inner_add_left]; ring
    have hmulF := mul_le_mul_of_nonneg_left hT1_F (show 0 ≤ 2 * α t by positivity)
    have hmulP := mul_le_mul_of_nonneg_left hT1_P (show 0 ≤ 2 * δ t by positivity)
    have hdx_nonneg : 0 ≤ ‖xt1 - xt‖ ^ 2 := sq_nonneg _
    dsimp only [xt, xt1, yt, zt, gbar_x, hbar_x, gradF, gradP, errG, errP] at hprox hinner_vt
    dsimp only [xt, xt1, yt, zt, gbar_x, hbar_x, gradF, gradP, errG, errP] at hF_split hP_split
    dsimp only [xt, xt1, yt, zt, gbar_x, hbar_x, gradF, gradP, errG, errP] at hmulF hmulP hcubic
    dsimp only [xt, xt1, yt, zt, gbar_x, hbar_x, gradF, gradP, errG, errP] at herr_split hT22 hT23
    dsimp only [xt, xt1, yt, zt, gbar_x, hbar_x, gradF, gradP, errG, errP] at hdx_nonneg
    linarith
  -- Integrate pointwise inequality over P
  obtain ⟨M_F, hM_F_pos, hM_F⟩ :=
    (prob.hX_compact.image
      (differentiable_compositionalF prob).continuous).isBounded.exists_pos_norm_le
  obtain ⟨M_P, hM_P_pos, hM_P⟩ :=
    (prob.hX_compact.image
      (differentiable_compositionalP prob).continuous).isBounded.exists_pos_norm_le
  obtain ⟨M_R, hM_R_pos, hM_R⟩ :=
    (prob.hX_compact.image hR_cont).isBounded.exists_pos_norm_le
  have hint_F : Integrable (fun ω ↦
      compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) - compositionalF prob x_star) P :=
    (Integrable.of_bound
      ((differentiable_compositionalF prob).continuous.measurable.comp
        (hcomp (t + 1) (by omega)).1).aestronglyMeasurable M_F
      (Eventually.of_forall fun ω ↦ hM_F _ (Set.mem_image_of_mem _
        (acscpgX_mem prob α β δ ξ hx₁ hα_pos (by omega) ω)))).sub (integrable_const _)
  have hint_P : Integrable (fun ω ↦
      compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) - compositionalP prob x_star) P :=
    (Integrable.of_bound
      ((differentiable_compositionalP prob).continuous.measurable.comp
        (hcomp (t + 1) (by omega)).1).aestronglyMeasurable M_P
      (Eventually.of_forall fun ω ↦ hM_P _ (Set.mem_image_of_mem _
        (acscpgX_mem prob α β δ ξ hx₁ hα_pos (by omega) ω)))).sub (integrable_const _)
  have hint_R : Integrable (fun ω ↦
      prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) P :=
    (Integrable.of_bound
      (hR_cont.measurable.comp
        (hcomp (t + 1) (by omega)).1).aestronglyMeasurable M_R
      (Eventually.of_forall fun ω ↦ hM_R _ (Set.mem_image_of_mem _
        (acscpgX_mem prob α β δ ξ hx₁ hα_pos (by omega) ω)))).sub (integrable_const _)
  have hint_dist : ∀ u, 1 ≤ u →
      Integrable (fun ω ↦ ‖acscpgX prob α β δ ξ x₁ u ω - x_star‖ ^ 2) P := fun u hu ↦
    Integrable.of_bound
      (((hcomp u hu).1.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((2 * R_X) ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖acscpgX prob α β δ ξ x₁ u ω - x_star‖ ≤ 2 * R_X := by
          have := norm_sub_le (acscpgX prob α β δ ξ x₁ u ω) x_star
          linarith [hR_X _ (acscpgX_mem prob α β δ ξ hx₁ hα_pos hu ω), hR_X _ hx_star]
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2)
  have hint_y_err := integrable_tracker_sub_mean_sq prob α β δ ξ hx₁ hξ hξ_indep hξ_law hα_pos
    prob.hg_meas prob.hg_diff prob.hB_g prob.hg_grad_bound prob.hg_grad_lip
    prob.hg_memLp prob.hσ_gSq prob.hg_second_moment
    (acscpgY prob α β δ ξ x₁) (acscpgY_one prob α β δ ξ x₁)
    (fun {u} hu ω ↦ acscpgY_succ prob α β δ ξ x₁ hu ω)
    (fun u hu ↦ (hcomp u hu).2.2.1) t ht
  have hint_z_err := integrable_tracker_sub_mean_sq prob α β δ ξ hx₁ hξ hξ_indep hξ_law hα_pos
    prob.hh_meas prob.hh_diff prob.hB_h prob.hh_grad_bound prob.hh_grad_lip
    prob.hh_memLp prob.hσ_hSq prob.hh_second_moment
    (acscpgZ prob α β δ ξ x₁) (acscpgZ_one prob α β δ ξ x₁)
    (fun {u} hu ω ↦ acscpgZ_succ prob α β δ ξ x₁ hu ω)
    (fun u hu ↦ (hcomp u hu).2.2.2.1) t ht
  have hint_lhs : Integrable (fun ω ↦
      2 * α t * (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) +
        2 * δ t * (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star) +
        2 * α t * (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) +
        ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - x_star‖ ^ 2) P :=
    (((hint_F.const_mul _).add (hint_P.const_mul _)).add (hint_R.const_mul _)).add
      (hint_dist (t + 1) (by omega))
  have hint_rhs : Integrable (fun ω ↦
      (1 + α t / γ) * ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2 +
        C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) +
        C_y * (α t * γ) * ‖acscpgY prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_z * (γ * δ t ^ 2 / α t) * ‖acscpgZ prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_η1 * (α t * η + η * δ t ^ 2 / α t) +
        C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) +
        2 * α t * ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ +
        2 * δ t * ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) P :=
    ((((((((hint_dist t ht).const_mul _).add (integrable_const _)).add
      (hint_y_err.const_mul _)).add (hint_z_err.const_mul _)).add
      (integrable_const _)).add (integrable_const _)).add
      (hint_orth_F.const_mul _)).add (hint_orth_P.const_mul _)
  have hlhs_int_eq : ∫ ω,
      (2 * α t * (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) +
        2 * δ t * (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star) +
        2 * α t * (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) +
        ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - x_star‖ ^ 2) ∂P =
      2 * α t * ∫ ω, (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) ∂P +
        2 * δ t * ∫ ω, (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star) ∂P +
        2 * α t * ∫ ω, (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star) ∂P +
        ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - x_star‖ ^ 2 ∂P := by
    have h12 : Integrable (fun ω ↦
        2 * α t * (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) +
        2 * δ t * (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star)) P := (hint_F.const_mul _).add (hint_P.const_mul _)
    have h123 : Integrable (fun ω ↦
        2 * α t * (compositionalF prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalF prob x_star) +
        2 * δ t * (compositionalP prob (acscpgX prob α β δ ξ x₁ (t + 1) ω) -
          compositionalP prob x_star) +
        2 * α t * (prob.R (acscpgX prob α β δ ξ x₁ (t + 1) ω) - prob.R x_star)) P :=
      h12.add (hint_R.const_mul _)
    rw [integral_add h123 (hint_dist (t + 1) (by omega)), integral_add h12 (hint_R.const_mul _),
      integral_add (hint_F.const_mul _) (hint_P.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hrhs_int_eq : ∫ ω,
      ((1 + α t / γ) * ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2 +
        C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) +
        C_y * (α t * γ) * ‖acscpgY prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_z * (γ * δ t ^ 2 / α t) * ‖acscpgZ prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 +
        C_η1 * (α t * η + η * δ t ^ 2 / α t) +
        C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) +
        2 * α t * ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ +
        2 * δ t * ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
          GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
          acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ) ∂P =
      (1 + α t / γ) * ∫ ω, ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2 ∂P +
        C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3) +
        C_y * (α t * γ) * ∫ ω, ‖acscpgY prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P +
        C_z * (γ * δ t ^ 2 / α t) * ∫ ω, ‖acscpgZ prob α β δ ξ x₁ t ω -
          meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2 ∂P +
        C_η1 * (α t * η + η * δ t ^ 2 / α t) +
        C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η) := by
    let f1 : Ω → ℝ := fun ω ↦ (1 + α t / γ) * ‖acscpgX prob α β δ ξ x₁ t ω - x_star‖ ^ 2
    let f2 : Ω → ℝ := fun _ ↦ C_3 * (α t ^ 3 + α t ^ 2 * δ t + α t * δ t ^ 2 + δ t ^ 3)
    let f3 : Ω → ℝ := fun ω ↦ C_y * (α t * γ) *
      ‖acscpgY prob α β δ ξ x₁ t ω - meanMap prob.probLaw prob.g (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2
    let f4 : Ω → ℝ := fun ω ↦ C_z * (γ * δ t ^ 2 / α t) *
      ‖acscpgZ prob α β δ ξ x₁ t ω - meanMap prob.probLaw prob.h (acscpgX prob α β δ ξ x₁ t ω)‖ ^ 2
    let f5 : Ω → ℝ := fun _ ↦ C_η1 * (α t * η + η * δ t ^ 2 / α t)
    let f6 : Ω → ℝ := fun _ ↦ C_η2 * (α t ^ 3 / η + α t * δ t ^ 2 / η)
    let f7 : Ω → ℝ := fun ω ↦ 2 * α t *
      ⟪euclidGrad (compositionalF prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GF (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
        acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ
    let f8 : Ω → ℝ := fun ω ↦ 2 * δ t *
      ⟪euclidGrad (compositionalP prob) (acscpgX prob α β δ ξ x₁ t ω) -
        GP (acscpgX prob α β δ ξ x₁ t ω) (ξ t ω),
        acscpgX prob α β δ ξ x₁ t ω - x_star⟫_ℝ
    have i1 : Integrable f1 P := (hint_dist t ht).const_mul _
    have i2 : Integrable f2 P := integrable_const _
    have i3 : Integrable f3 P := hint_y_err.const_mul _
    have i4 : Integrable f4 P := hint_z_err.const_mul _
    have i5 : Integrable f5 P := integrable_const _
    have i6 : Integrable f6 P := integrable_const _
    have i7 : Integrable f7 P := hint_orth_F.const_mul _
    have i8 : Integrable f8 P := hint_orth_P.const_mul _
    have hsplit : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω + f7 ω + f8 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω + f7 ω) ∂P + ∫ ω, f8 ω ∂P :=
      integral_add (i1.add i2 |>.add i3 |>.add i4 |>.add i5 |>.add i6 |>.add i7) i8
    have h17 : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω + f7 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) ∂P + ∫ ω, f7 ω ∂P :=
      integral_add (i1.add i2 |>.add i3 |>.add i4 |>.add i5 |>.add i6) i7
    have h16 : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂P + ∫ ω, f6 ω ∂P :=
      integral_add (i1.add i2 |>.add i3 |>.add i4 |>.add i5) i6
    have h15 : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P + ∫ ω, f5 ω ∂P :=
      integral_add (i1.add i2 |>.add i3 |>.add i4) i5
    have h14 : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P + ∫ ω, f4 ω ∂P :=
      integral_add (i1.add i2 |>.add i3) i4
    have h13 : ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω) ∂P + ∫ ω, f3 ω ∂P :=
      integral_add (i1.add i2) i3
    have h12 : ∫ ω, (f1 ω + f2 ω) ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P :=
      integral_add i1 i2
    change ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω + f7 ω + f8 ω) ∂P = _
    rw [hsplit, h17, h16, h15, h14, h13, h12]
    dsimp only [f1, f2, f3, f4, f5, f6, f7, f8]
    simp_rw [integral_const_mul, integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
    rw [horth_F, horth_P, mul_zero, mul_zero, add_zero, add_zero]
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [hlhs_int_eq, hrhs_int_eq] at hint_mono
  exact hint_mono

end LyapunovStep

end Optimization
