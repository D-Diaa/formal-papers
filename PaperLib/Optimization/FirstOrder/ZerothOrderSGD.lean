/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zeroth-Order Stochastic Gradient Descent and High-Probability Convergence

Foundational theory for two-point spherical zeroth-order stochastic gradient descent (SGD) on real
inner product spaces and Frobenius-normed matrix spaces, built directly on
`TauCeti.HasLipschitzGrad`, Mathlib's `StrongConvexOn`, `NonsmoothOptimization.twoPointEstimator`,
`MeasureTheory.hittingAfter`, and `MeasureTheory.stoppedProcess`:

1. **Strong convexity gradient domination and operator quadratics**:
   `Optimization.isMinOn_of_strongConvexOn`, `Optimization.norm_sub_sq_le_of_strongConvexOn`,
   `Optimization.grad_domination_of_strongConvexOn`, and bounded linear-operator quadratics
   (`Optimization.quadFun`, `Optimization.quadFunGrad`, `Optimization.quadFun_eq_taylor`,
   `Optimization.quadFun_add_sub_quadFun_sub`, `Optimization.hasFDerivAt_quadFun`,
   `Optimization.hasLipschitzGrad_quadFun`, `Optimization.hasLipschitzGrad_quadFun_of_opNorm`,
   `Optimization.strongConvexOn_quadFun`).
2. **Spherical two-point zeroth-order estimator moments on quadratics and Frobenius equivalence**:
   spherical isotropic first-moment vector identity
   (`Optimization.integral_smul_inner_uniformSphereMeasure`), exact unbiasedness and
   dimension-scaled second-moment identities for `NonsmoothOptimization.twoPointEstimator` on
   quadratics (`Optimization.integral_twoPointEstimator_quadFun`,
   `Optimization.integral_norm_sq_twoPointEstimator_quadFun`), product-space stochastic quadratic
   identities (`Optimization.integral_prod_twoPointEstimator_quadFun`,
   `Optimization.integral_prod_norm_sq_twoPointEstimator_quadFun_le`,
   `Optimization.integral_prod_norm_sq_twoPointEstimator_quadFun_centered_le`), and the isometric
   linear equivalence between Frobenius-normed matrices and Euclidean space
   (`Matrix.matrixFrobeniusEquiv`, `Matrix.finrank_matrix_frobenius`).
3. **One-step expected descent, Ville-supermartingale stopped bounds, and unconditional Markov
   complexity**:
   one-step expected descent for quadratic zeroth-order updates under linear-in-suboptimality
   second moments (`Optimization.zeroth_order_quad_descent_step_of_linear_var`,
   `Optimization.zeroth_order_quad_descent_step_of_scale`,
   `Optimization.zeroth_order_quad_descent_step`); hitting-time stopping
   `Optimization.hittingIoiStopTime` paired with `MeasureTheory.stoppedProcess`, compensated
   supermartingale (`Optimization.supermartingale_stoppedProcess_add_compensator`), Ville escape and
   stopped high-probability bounds (`Optimization.measureReal_not_stopped_le`,
   `Optimization.integral_indicator_stopped_le`,
   `Optimization.prob_subopt_ge_le_of_stopped_descent`, `Optimization.prob_subopt_ge_le_of_steps`,
   `Optimization.one_sub_le_prob_subopt_lt_of_steps`,
   `Optimization.prob_subopt_ge_le_of_log_steps`); and unconditional geometric expectation
   contraction with all-horizon Markov tail guarantees
   (`Optimization.integral_le_of_uncond_contraction`,
   `Optimization.prob_subopt_ge_le_of_uncond_steps`,
   `Optimization.one_sub_le_prob_subopt_lt_of_uncond_steps`,
   `Optimization.prob_subopt_ge_le_of_uncond_log_steps`).
4. **Non-vacuity and sharpness witnesses**:
   a concrete `EuclideanSpace ℝ (Fin 2)` quadratic and uniform-sphere witness
   (`Optimization.exists_zeroth_order_quad_descent_witness`) and a tight smoothness witness
   (`Optimization.exists_grad_norm_sq_eq_two_mul_smooth_witness`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### 1. Strong convexity gradient domination and operator quadratics -/

section SmoothStronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stationary point of a differentiable `α`-strongly convex function (`0 ≤ α`) is a global
minimizer on `Set.univ`. -/
theorem isMinOn_of_strongConvexOn {α : ℝ} (hα : 0 ≤ α) {f : E → ℝ} {grad : E → E}
    (hf : StrongConvexOn univ α f) {xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ (grad xStar)) xStar) (hxStar : grad xStar = 0) :
    IsMinOn f univ xStar := fun y _ ↦ by
  have h := hf.add_inner_add_half_le_of_hasFDerivAt hd y
  rw [hxStar, inner_zero_left, add_zero] at h
  exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _))).trans h

/-- Squared distance to a global minimizer bounded by function suboptimality for an `α`-strongly
convex function (`0 < α`): `‖x - xStar‖ ^ 2 ≤ (2 / α) * (f x - f xStar)`. -/
theorem norm_sub_sq_le_of_strongConvexOn {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn univ α f) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    ‖x - xStar‖ ^ 2 ≤ (2 / α) * (f x - f xStar) := by
  have h := hf.half_mul_norm_sub_sq_le_of_isMin hmin x
  calc ‖x - xStar‖ ^ 2 = (2 / α) * (α / 2 * ‖x - xStar‖ ^ 2) := by field_simp
    _ ≤ (2 / α) * (f x - f xStar) := mul_le_mul_of_nonneg_left h (by positivity)

/-- **Polyak–Łojasiewicz (gradient domination) inequality**: every differentiable `α`-strongly
convex function (`0 < α`) satisfies `2 * α * (f x - f y) ≤ ‖grad x‖ ^ 2` for all `x, y : E`. -/
theorem grad_domination_of_strongConvexOn {α : ℝ} (hα : 0 < α) {f : E → ℝ} {grad : E → E}
    (hf : StrongConvexOn univ α f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (x y : E) :
    2 * α * (f x - f y) ≤ ‖grad x‖ ^ 2 := by
  have hle := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y
  have hsq : ‖grad x + α • (y - x)‖ ^ 2 =
      ‖grad x‖ ^ 2 + 2 * α * ⟪grad x, y - x⟫_ℝ + α ^ 2 * ‖y - x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα.le, real_inner_smul_right]; ring
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * α)
  have halg : 2 * α * (f x + ⟪grad x, y - x⟫_ℝ + α / 2 * ‖y - x‖ ^ 2) =
      2 * α * f x + 2 * α * ⟪grad x, y - x⟫_ℝ + α ^ 2 * ‖y - x‖ ^ 2 := by ring
  linarith [sq_nonneg ‖grad x + α • (y - x)‖]

/-- Quadratic objective `quadFun c b H x = c + ⟪b, x⟫_ℝ + (1 / 2) * ⟪x, H x⟫_ℝ` parameterized by
constant offset `c : ℝ`, linear term `b : E`, and bounded linear operator `H : E →L[ℝ] E`. -/
def quadFun (c : ℝ) (b : E) (H : E →L[ℝ] E) (x : E) : ℝ :=
  c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H x⟫_ℝ

/-- Definitional formula for `Optimization.quadFun`. -/
theorem quadFun_def (c : ℝ) (b : E) (H : E →L[ℝ] E) (x : E) :
    quadFun c b H x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H x⟫_ℝ :=
  rfl

/-- Evaluation lemma for `Optimization.quadFun`. -/
@[simp, grind =]
theorem quadFun_apply (c : ℝ) (b : E) (H : E →L[ℝ] E) (x : E) :
    quadFun c b H x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H x⟫_ℝ :=
  rfl

/-- Gradient map `quadFunGrad b H x = b + H x` of a symmetric quadratic objective
`Optimization.quadFun c b H`. -/
def quadFunGrad (b : E) (H : E →L[ℝ] E) (x : E) : E :=
  b + H x

/-- Definitional formula for `Optimization.quadFunGrad`. -/
theorem quadFunGrad_def (b : E) (H : E →L[ℝ] E) (x : E) :
    quadFunGrad b H x = b + H x :=
  rfl

/-- Evaluation lemma for `Optimization.quadFunGrad`. -/
@[simp, grind =]
theorem quadFunGrad_apply (b : E) (H : E →L[ℝ] E) (x : E) :
    quadFunGrad b H x = b + H x :=
  rfl

/-- Exact second-order Taylor expansion of `Optimization.quadFun c b H` when `H` is symmetric. -/
theorem quadFun_eq_taylor {c : ℝ} {b : E} {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) (x y : E) :
    quadFun c b H y =
      quadFun c b H x + ⟪quadFunGrad b H x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, H (y - x)⟫_ℝ := by
  have hy : y = x + (y - x) := by abel
  set d : E := y - x
  have hHd : ⟪H x, d⟫_ℝ = ⟪x, H d⟫_ℝ := hH x d
  calc quadFun c b H y = quadFun c b H (x + d) := by rw [← hy]
    _ = c + (⟪b, x⟫_ℝ + ⟪b, d⟫_ℝ) +
          (1 / 2 : ℝ) * (⟪x, H x⟫_ℝ + ⟪x, H d⟫_ℝ + ⟪d, H x⟫_ℝ + ⟪d, H d⟫_ℝ) := by
        simp only [quadFun_apply, map_add, inner_add_left, inner_add_right]; ring
    _ = (c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, H x⟫_ℝ) +
          (⟪b, d⟫_ℝ + ⟪H x, d⟫_ℝ) + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
        rw [← hHd, real_inner_comm d (H x)]; ring
    _ = quadFun c b H x + ⟪quadFunGrad b H x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
        simp only [quadFun_apply, quadFunGrad_apply, inner_add_left]

/-- Exact central finite-difference identity for a symmetric quadratic objective:
`quadFun c b H (x + r • u) - quadFun c b H (x - r • u) = 2 * r * ⟪quadFunGrad b H x, u⟫_ℝ`. -/
theorem quadFun_add_sub_quadFun_sub {c : ℝ} {b : E} {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) (x u : E) (r : ℝ) :
    quadFun c b H (x + r • u) - quadFun c b H (x - r • u) = 2 * r * ⟪quadFunGrad b H x, u⟫_ℝ := by
  have h1 := quadFun_eq_taylor (c := c) (b := b) hH x (x + r • u)
  have h2 := quadFun_eq_taylor (c := c) (b := b) hH x (x - r • u)
  have hd1 : x + r • u - x = r • u := by abel
  have hd2 : x - r • u - x = -(r • u) := by abel
  rw [hd1] at h1
  rw [hd2, map_neg, inner_neg_left, inner_neg_right] at h2
  rw [h1, h2]
  simp only [inner_smul_right, inner_neg_right]; ring

/-- Fréchet differentiability of `Optimization.quadFun c b H` for symmetric `H` with gradient
`Optimization.quadFunGrad b H x`. -/
theorem hasFDerivAt_quadFun (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) (x : E) :
    HasFDerivAt (quadFun c b H) (innerSL ℝ (quadFunGrad b H x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := ‖H‖ / 2 + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε hM)] with h hh
  have hnorm : ‖h‖ < ε / M := by simpa [dist_zero_right] using hh
  have htay := quadFun_eq_taylor (c := c) (b := b) hH x (x + h)
  rw [add_sub_cancel_left] at htay
  have hdiff : quadFun c b H (x + h) - quadFun c b H x - (innerSL ℝ (quadFunGrad b H x)) h =
      (1 / 2 : ℝ) * ⟪h, H h⟫_ℝ := by
    rw [htay, innerSL_apply_apply]; ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcs : |⟪h, H h⟫_ℝ| ≤ ‖H‖ * ‖h‖ ^ 2 := by
    calc |⟪h, H h⟫_ℝ| ≤ ‖h‖ * ‖H h‖ := abs_real_inner_le_norm h (H h)
      _ ≤ ‖h‖ * (‖H‖ * ‖h‖) := mul_le_mul_of_nonneg_left (H.le_opNorm h) (norm_nonneg h)
      _ = ‖H‖ * ‖h‖ ^ 2 := by ring
  have h1 : (1 / 2 : ℝ) * |⟪h, H h⟫_ℝ| ≤ (‖H‖ / 2) * ‖h‖ * ‖h‖ := by linarith
  have hlt : ‖h‖ * (‖H‖ / 2 + 1) < ε := (lt_div_iff₀ hM).mp hnorm
  have h2 : (‖H‖ / 2) * ‖h‖ ≤ ε := by nlinarith [norm_nonneg H, norm_nonneg h]
  calc (1 / 2 : ℝ) * |⟪h, H h⟫_ℝ| ≤ ((‖H‖ / 2) * ‖h‖) * ‖h‖ := h1
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

/-- A symmetric quadratic objective `quadFun c b H` with `0 ≤ L` and `∀ v, ‖H v‖ ≤ L * ‖v‖`
satisfies `TauCeti.HasLipschitzGrad L (quadFun c b H) (quadFunGrad b H)`. -/
theorem hasLipschitzGrad_quadFun_of_opNorm (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ v : E, ‖H v‖ ≤ L * ‖v‖) :
    TauCeti.HasLipschitzGrad L (quadFun c b H) (quadFunGrad b H) := by
  refine ⟨hL, hasFDerivAt_quadFun c b hH, fun x y ↦ ?_⟩
  simpa only [quadFunGrad_apply, add_sub_add_left_eq_sub, ← map_sub] using hbound (x - y)

/-- A positive-semidefinite symmetric quadratic objective `quadFun c b H` with
`0 ≤ ⟪v, H v⟫_ℝ ≤ L * ‖v‖ ^ 2` (`0 ≤ L`) satisfies
`TauCeti.HasLipschitzGrad L (quadFun c b H) (quadFunGrad b H)`. -/
theorem hasLipschitzGrad_quadFun (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) {L : ℝ} (hL : 0 ≤ L)
    (hpsd : ∀ v : E, 0 ≤ ⟪v, H v⟫_ℝ) (hbound : ∀ v : E, ⟪v, H v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    TauCeti.HasLipschitzGrad L (quadFun c b H) (quadFunGrad b H) := by
  refine hasLipschitzGrad_quadFun_of_opNorm c b hH hL fun v ↦ ?_
  by_cases hv : ‖H v‖ = 0
  · rw [hv]; exact mul_nonneg hL (norm_nonneg v)
  · have hHv_pos : 0 < ‖H v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    set b' : ℝ := ‖H v‖ ^ 2
    set a' : ℝ := ⟪H v, H (H v)⟫_ℝ
    set c' : ℝ := ⟪v, H v⟫_ℝ
    have hb'_pos : 0 < b' := sq_pos_of_pos hHv_pos
    have ha'_nn : 0 ≤ a' := hpsd (H v)
    have hpoly : ∀ t : ℝ, 0 ≤ c' - 2 * t * b' + t ^ 2 * a' := fun t ↦ by
      have h0 := hpsd (v - t • H v)
      have hsym : ⟪v, H (H v)⟫_ℝ = ‖H v‖ ^ 2 :=
        (hH v (H v)).symm.trans (real_inner_self_eq_norm_sq (H v))
      have heq : ⟪v - t • H v, H (v - t • H v)⟫_ℝ = c' - 2 * t * b' + t ^ 2 * a' := by
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hsym]
        dsimp only [a', b', c']; ring
      linarith
    have hdisc : b' ^ 2 ≤ a' * c' := by
      rcases ha'_nn.eq_or_lt with ha0 | ha_pos
      · exfalso
        have hbad := hpoly ((c' + 1) / (2 * b'))
        rw [← ha0, mul_zero, add_zero] at hbad
        have hcancel : 2 * ((c' + 1) / (2 * b')) * b' = c' + 1 := by
          field_simp [hb'_pos.ne']
        linarith
      · have hdisc' := hpoly (b' / a')
        have hmul := mul_le_mul_of_nonneg_left hdisc' ha_pos.le
        have halg : a' * (c' - 2 * (b' / a') * b' + (b' / a') ^ 2 * a') = a' * c' - b' ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
    have ha'_le : a' ≤ L * b' := hbound (H v)
    have hc'_le : c' ≤ L * ‖v‖ ^ 2 := hbound v
    have hsq_le : b' * b' ≤ b' * (L * ‖v‖) ^ 2 := by
      calc b' * b' = b' ^ 2 := (sq b').symm
        _ ≤ a' * c' := hdisc
        _ ≤ (L * b') * (L * ‖v‖ ^ 2) :=
            mul_le_mul ha'_le hc'_le (hpsd v) (mul_nonneg hL hb'_pos.le)
        _ = b' * (L * ‖v‖) ^ 2 := by ring
    have hHv_sq : ‖H v‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := le_of_mul_le_mul_left hsq_le hb'_pos
    exact le_of_sq_le_sq hHv_sq (mul_nonneg hL (norm_nonneg v))

/-- A symmetric quadratic objective `quadFun c b H` with `∀ v, α * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ` is
`StrongConvexOn Set.univ α (quadFun c b H)`. -/
theorem strongConvexOn_quadFun (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) (α : ℝ)
    (hbound : ∀ v : E, α * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) :
    StrongConvexOn univ α (quadFun c b H) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
  set x₀ : E := a • x + b' • y
  have hx_sub : x - x₀ = b' • (x - y) := by
    calc x - x₀ = (a + b') • x - (a • x + b' • y) := by rw [hab, one_smul]
      _ = b' • (x - y) := by module
  have hy_sub : y - x₀ = -(a • (x - y)) := by
    calc y - x₀ = (a + b') • y - (a • x + b' • y) := by rw [hab, one_smul]
      _ = -(a • (x - y)) := by module
  have hx_tay := quadFun_eq_taylor (c := c) (b := b) hH x₀ x
  have hy_tay := quadFun_eq_taylor (c := c) (b := b) hH x₀ y
  rw [hx_sub, real_inner_smul_right, real_inner_smul_left, map_smul, real_inner_smul_right]
    at hx_tay
  rw [hy_sub, inner_neg_right, real_inner_smul_right, map_neg, map_smul, inner_neg_left,
    inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right] at hy_tay
  have hcomb : a * quadFun c b H x + b' * quadFun c b H y =
      quadFun c b H x₀ + (a * b' / 2) * ⟪x - y, H (x - y)⟫_ℝ := by
    calc a * quadFun c b H x + b' * quadFun c b H y
        = a * (quadFun c b H x₀ + b' * ⟪quadFunGrad b H x₀, x - y⟫_ℝ +
              1 / 2 * (b' * (b' * ⟪x - y, H (x - y)⟫_ℝ))) +
            b' * (quadFun c b H x₀ + -(a * ⟪quadFunGrad b H x₀, x - y⟫_ℝ) +
              1 / 2 * (a * (a * ⟪x - y, H (x - y)⟫_ℝ))) := by rw [hx_tay, hy_tay]
      _ = (a + b') * quadFun c b H x₀ +
            ((a + b') * (a * b' / 2)) * ⟪x - y, H (x - y)⟫_ℝ := by ring
      _ = quadFun c b H x₀ + (a * b' / 2) * ⟪x - y, H (x - y)⟫_ℝ := by rw [hab, one_mul, one_mul]
  have hlb := mul_le_mul_of_nonneg_left (hbound (x - y)) (div_nonneg (mul_nonneg ha hb) zero_le_two)
  simp only [smul_eq_mul]
  linarith

end SmoothStronglyConvex

/-! ### 2. Spherical two-point estimator identities -/

section SphericalTwoPoint

private lemma twoPointEstimator_quadFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} {b : E} {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E))
    {r : ℝ} (hr : r ≠ 0) (x : E) (u : Metric.sphere (0 : E) 1) :
    NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x (u : E) =
      ((Module.finrank ℝ E : ℝ) * ⟪quadFunGrad b H x, (u : E)⟫_ℝ) • (u : E) := by
  rw [NonsmoothOptimization.twoPointEstimator_def, quadFun_add_sub_quadFun_sub hH, smul_smul]
  congr 1; field_simp

private lemma norm_smul_inner_sphere_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (u : Metric.sphere (0 : E) 1) :
    ‖⟪v, (u : E)⟫_ℝ • (u : E)‖ ≤ ‖v‖ := by
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  calc |⟪v, (u : E)⟫_ℝ| ≤ ‖v‖ * ‖(u : E)‖ := abs_real_inner_le_norm v (u : E)
    _ = ‖v‖ := by rw [hu, mul_one]

private lemma quadFunGrad_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b' : E) (H' : E →L[ℝ] E) (x : E) :
    ‖b' + H' x‖ ^ 2 ≤ 2 * ‖b'‖ ^ 2 + 2 * ‖H'‖ ^ 2 * ‖x‖ ^ 2 := by
  have h1 : ‖b' + H' x‖ ≤ ‖b'‖ + ‖H'‖ * ‖x‖ :=
    (norm_add_le _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm H' x)
  have h2 : (‖b'‖ + ‖H'‖ * ‖x‖) ^ 2 ≤ 2 * ‖b'‖ ^ 2 + 2 * (‖H'‖ * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg (‖b'‖ - ‖H'‖ * ‖x‖)]
  have h3 : (‖H'‖ * ‖x‖) ^ 2 = ‖H'‖ ^ 2 * ‖x‖ ^ 2 := by ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by linarith)

private lemma quadFunGrad_norm_sq_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₀ b' : E) (H' : E →L[ℝ] E) (x : E) :
    ‖v₀ + (b' + H' x)‖ ^ 2 ≤ 2 * ‖v₀‖ ^ 2 + (4 * ‖b'‖ ^ 2 + 4 * ‖H'‖ ^ 2 * ‖x‖ ^ 2) := by
  have h1 : ‖v₀ + (b' + H' x)‖ ≤ ‖v₀‖ + ‖b' + H' x‖ := norm_add_le _ _
  have h2 : (‖v₀‖ + ‖b' + H' x‖) ^ 2 ≤ 2 * ‖v₀‖ ^ 2 + 2 * ‖b' + H' x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v₀‖ - ‖b' + H' x‖)]
  linarith [(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2, quadFunGrad_norm_sq_le b' H' x]

/-- Isotropic first-moment vector identity on the unit sphere:
`∫ u, ⟪g, (u : E)⟫_ℝ • (u : E) ∂TauCeti.Probability.uniformSphereMeasure E = (d⁻¹) • g`. -/
theorem integral_smul_inner_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (g : E) :
    ∫ u : Metric.sphere (0 : E) 1,
        ⟪g, (u : E)⟫_ℝ • (u : E) ∂TauCeti.Probability.uniformSphereMeasure E =
      ((Module.finrank ℝ E : ℝ)⁻¹) • g := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hint : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪g, (u : E)⟫_ℝ • (u : E)) μ :=
    Integrable.of_bound (by fun_prop) ‖g‖ (ae_of_all _ (norm_smul_inner_sphere_le g))
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [← integral_inner hint v, real_inner_smul_right]
  have hcongr : (fun u : Metric.sphere (0 : E) 1 ↦ ⟪v, ⟪g, (u : E)⟫_ℝ • (u : E)⟫_ℝ) =
      fun u : Metric.sphere (0 : E) 1 ↦ ⟪g, (u : E)⟫_ℝ * ⟪v, (u : E)⟫_ℝ := by
    ext u; rw [real_inner_smul_right, mul_comm]
  rw [hcongr, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure g v,
    real_inner_comm]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Exact unbiasedness on symmetric quadratics**: for any symmetric `H` and `r ≠ 0`,
`NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x` has expectation equal to
`quadFunGrad b H x`. -/
theorem integral_twoPointEstimator_quadFun (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ u : Metric.sphere (0 : E) 1,
        NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x (u : E)
          ∂TauCeti.Probability.uniformSphereMeasure E =
      quadFunGrad b H x := by
  have hpt : (fun u : Metric.sphere (0 : E) 1 ↦
        NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x (u : E)) =
      fun u : Metric.sphere (0 : E) 1 ↦
        (Module.finrank ℝ E : ℝ) • (⟪quadFunGrad b H x, (u : E)⟫_ℝ • (u : E)) := by
    ext u; rw [twoPointEstimator_quadFun_eq hH hr x u, smul_smul]
  rw [hpt, integral_smul, integral_smul_inner_uniformSphereMeasure, smul_smul]
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [mul_inv_cancel₀ hd, one_smul]

/-- **Exact dimension-scaled second moment on symmetric quadratics**: for any symmetric `H` and
`r ≠ 0`,
`∫ u, ‖NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x u‖ ^ 2 ∂uniformSphereMeasure E =`
`d * ‖quadFunGrad b H x‖ ^ 2`. -/
theorem integral_norm_sq_twoPointEstimator_quadFun (c : ℝ) (b : E) {H : E →L[ℝ] E}
    (hH : LinearMap.IsSymmetric (H : E →ₗ[ℝ] E)) {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ u : Metric.sphere (0 : E) 1,
        ‖NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x (u : E)‖ ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure E =
      (Module.finrank ℝ E : ℝ) * ‖quadFunGrad b H x‖ ^ 2 := by
  have hpt : (fun u : Metric.sphere (0 : E) 1 ↦
        ‖NonsmoothOptimization.twoPointEstimator (quadFun c b H) r x (u : E)‖ ^ 2) =
      fun u : Metric.sphere (0 : E) 1 ↦
        (Module.finrank ℝ E : ℝ) ^ 2 *
          (⟪quadFunGrad b H x, (u : E)⟫_ℝ * ⟪quadFunGrad b H x, (u : E)⟫_ℝ) := by
    ext u
    rw [twoPointEstimator_quadFun_eq hH hr x u, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, sq_abs]
    ring
  rw [hpt, integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq]
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

private lemma integrable_prod_sphere_smul {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [SFinite ν] {f : Ω₀ → E} (hf : Integrable f ν) :
    Integrable (fun p : Metric.sphere (0 : E) 1 × Ω₀ ↦
      ((Module.finrank ℝ E : ℝ) * ⟪f p.2, (p.1 : E)⟫_ℝ) • (p.1 : E))
      ((TauCeti.Probability.uniformSphereMeasure E).prod ν) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let d : ℝ := Module.finrank ℝ E
  let f₀ : Ω₀ → E := hf.aestronglyMeasurable.mk _
  have hf₀_ae : f =ᵐ[ν] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : Metric.sphere (0 : E) 1 × Ω₀ → E := fun p ↦ (d * ⟪f₀ p.2, (p.1 : E)⟫_ℝ) • (p.1 : E)
  have hg₀_sm : StronglyMeasurable g₀ :=
    (((hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).inner
      (continuous_subtype_val.stronglyMeasurable.comp_measurable measurable_fst)).const_mul d).smul
      (continuous_subtype_val.stronglyMeasurable.comp_measurable measurable_fst)
  have hpt_bd : ∀ ω₀ (u : Metric.sphere (0 : E) 1), ‖g₀ (u, ω₀)‖ ≤ d * ‖f₀ ω₀‖ := fun ω₀ u ↦ by
    dsimp only [g₀]
    rw [← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_smul_inner_sphere_le (f₀ ω₀) u) (Nat.cast_nonneg _)
  have hg₀_int : Integrable g₀ (μ.prod ν) := by
    rw [integrable_prod_iff' hg₀_sm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω₀ ↦
      Integrable.of_bound (by fun_prop) (d * ‖f₀ ω₀‖) (ae_of_all _ (hpt_bd ω₀)), ?_⟩
    refine ((hf.congr hf₀_ae).norm.const_mul d).mono'
      hg₀_sm.norm.integral_prod_left.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ u : Metric.sphere (0 : E) 1, ‖g₀ (u, ω₀)‖ ∂μ
        ≤ ∫ _ : Metric.sphere (0 : E) 1, d * ‖f₀ ω₀‖ ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ (hpt_bd ω₀))
      _ = d * ‖f₀ ω₀‖ := by rw [integral_const, probReal_univ, one_smul]
  refine hg₀_int.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf₀_ae] with p hp
  dsimp only [g₀]; rw [hp]

private lemma integrable_prod_sphere_norm_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [SFinite ν] {f : Ω₀ → E} (hf : Integrable f ν) (hf2 : Integrable (fun ω₀ ↦ ‖f ω₀‖ ^ 2) ν) :
    Integrable (fun p : Metric.sphere (0 : E) 1 × Ω₀ ↦
      ‖((Module.finrank ℝ E : ℝ) * ⟪f p.2, (p.1 : E)⟫_ℝ) • (p.1 : E)‖ ^ 2)
      ((TauCeti.Probability.uniformSphereMeasure E).prod ν) := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let d : ℝ := Module.finrank ℝ E
  let f₀ : Ω₀ → E := hf.aestronglyMeasurable.mk _
  have hf₀_ae : f =ᵐ[ν] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : Metric.sphere (0 : E) 1 × Ω₀ → E := fun p ↦ (d * ⟪f₀ p.2, (p.1 : E)⟫_ℝ) • (p.1 : E)
  have hg₀2_sm : StronglyMeasurable (fun p ↦ ‖g₀ p‖ ^ 2) :=
    ((((hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).inner
      (continuous_subtype_val.stronglyMeasurable.comp_measurable measurable_fst)).const_mul d).smul
      (continuous_subtype_val.stronglyMeasurable.comp_measurable measurable_fst)).norm.pow 2
  have hpt_bd : ∀ ω₀ (u : Metric.sphere (0 : E) 1), ‖g₀ (u, ω₀)‖ ^ 2 ≤ d ^ 2 * ‖f₀ ω₀‖ ^ 2 :=
    fun ω₀ u ↦ by
      dsimp only [g₀]
      rw [← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_smul_inner_sphere_le (f₀ ω₀) u) 2) (sq_nonneg d)
  have hg₀2_int : Integrable (fun p ↦ ‖g₀ p‖ ^ 2) (μ.prod ν) := by
    rw [integrable_prod_iff' hg₀2_sm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω₀ ↦ Integrable.of_bound (by fun_prop) (d ^ 2 * ‖f₀ ω₀‖ ^ 2)
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd ω₀ u), ?_⟩
    refine ((hf2.congr (by filter_upwards [hf₀_ae] with ω₀ h; rw [h])).const_mul (d ^ 2)).mono'
      hg₀2_sm.norm.integral_prod_left.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    calc ∫ u : Metric.sphere (0 : E) 1, ‖g₀ (u, ω₀)‖ ^ 2 ∂μ
        ≤ ∫ _ : Metric.sphere (0 : E) 1, d ^ 2 * ‖f₀ ω₀‖ ^ 2 ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ (hpt_bd ω₀))
      _ = d ^ 2 * ‖f₀ ω₀‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  refine hg₀2_int.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf₀_ae] with p hp
  dsimp only [g₀]; rw [hp]

private lemma integral_prod_norm_sq_twoPointEstimator_quadFun_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [SFinite ν] (c : Ω₀ → ℝ) (b : Ω₀ → E) (H : Ω₀ → E →L[ℝ] E)
    (F : E → Ω₀ → ℝ) (hF : ∀ x ω₀, F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x)
    (hH : ∀ ω₀, LinearMap.IsSymmetric (H ω₀ : E →ₗ[ℝ] E))
    {r : ℝ} (hr : r ≠ 0) (x : E)
    (hgrad_int : Integrable (fun ω₀ ↦ quadFunGrad (b ω₀) (H ω₀) x) ν)
    (hgrad_sq_int : Integrable (fun ω₀ ↦ ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2) ν) :
    ∫ p : Metric.sphere (0 : E) 1 × Ω₀,
        ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)‖ ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod ν) =
      (Module.finrank ℝ E : ℝ) * ∫ ω₀, ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2 ∂ν := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hg2_int : Integrable (fun p : Metric.sphere (0 : E) 1 × Ω₀ ↦
      ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)‖ ^ 2)
      (μ.prod ν) := by
    refine (integrable_prod_sphere_norm_sq hgrad_int hgrad_sq_int).congr (ae_of_all _ fun p ↦ ?_)
    have hfun : (fun y ↦ F y p.2) = quadFun (c p.2) (b p.2) (H p.2) := funext fun y ↦ hF y p.2
    change _ = ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)‖ ^ 2
    rw [hfun, twoPointEstimator_quadFun_eq (hH p.2) hr x p.1]
  rw [integral_prod_symm _ hg2_int]
  have hinner : (fun ω₀ ↦ ∫ u : Metric.sphere (0 : E) 1,
      ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y ω₀) r x (u : E)‖ ^ 2 ∂μ) =
      fun ω₀ ↦ (Module.finrank ℝ E : ℝ) * ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2 := by
    ext ω₀
    have hfun : (fun y ↦ F y ω₀) = quadFun (c ω₀) (b ω₀) (H ω₀) := funext fun y ↦ hF y ω₀
    rw [hfun]; exact integral_norm_sq_twoPointEstimator_quadFun (c ω₀) (b ω₀) (hH ω₀) hr x
  rw [hinner, integral_const_mul]

/-- **Stochastic product-space unbiasedness on quadratics**: when
`F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x` with symmetric `H ω₀` and integrable coefficients, the
product-space expectation over `(TauCeti.Probability.uniformSphereMeasure E).prod ν` equals
`quadFunGrad (∫ ω₀, b ω₀ ∂ν) (∫ ω₀, H ω₀ ∂ν) x`. -/
theorem integral_prod_twoPointEstimator_quadFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [SFinite ν] (c : Ω₀ → ℝ) (b : Ω₀ → E) (H : Ω₀ → E →L[ℝ] E)
    (F : E → Ω₀ → ℝ) (hF : ∀ x ω₀, F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x)
    (hH : ∀ ω₀, LinearMap.IsSymmetric (H ω₀ : E →ₗ[ℝ] E))
    (hb : Integrable b ν) (hH_int : Integrable H ν) {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ p : Metric.sphere (0 : E) 1 × Ω₀,
        NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod ν) =
      quadFunGrad (∫ ω₀, b ω₀ ∂ν) (∫ ω₀, H ω₀ ∂ν) x := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hgrad_int : Integrable (fun ω₀ ↦ quadFunGrad (b ω₀) (H ω₀) x) ν :=
    hb.add (hH_int.apply_continuousLinearMap x)
  have hg_int : Integrable (fun p : Metric.sphere (0 : E) 1 × Ω₀ ↦
      NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)) (μ.prod ν) := by
    refine (integrable_prod_sphere_smul hgrad_int).congr (ae_of_all _ fun p ↦ ?_)
    have hfun : (fun y ↦ F y p.2) = quadFun (c p.2) (b p.2) (H p.2) := funext fun y ↦ hF y p.2
    change _ = NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)
    rw [hfun, twoPointEstimator_quadFun_eq (hH p.2) hr x p.1]
  rw [integral_prod_symm _ hg_int]
  have hinner : (fun ω₀ ↦ ∫ u : Metric.sphere (0 : E) 1,
      NonsmoothOptimization.twoPointEstimator (fun y ↦ F y ω₀) r x (u : E) ∂μ) =
      fun ω₀ ↦ quadFunGrad (b ω₀) (H ω₀) x := by
    ext ω₀
    have hfun : (fun y ↦ F y ω₀) = quadFun (c ω₀) (b ω₀) (H ω₀) := funext fun y ↦ hF y ω₀
    rw [hfun]; exact integral_twoPointEstimator_quadFun (c ω₀) (b ω₀) (hH ω₀) hr x
  rw [hinner]
  simp only [quadFunGrad_apply]
  rw [integral_add hb (hH_int.apply_continuousLinearMap x),
    ContinuousLinearMap.integral_apply hH_int]

/-- **Stochastic product-space second-moment upper bound on quadratics**: when
`F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x` with symmetric `H ω₀` and square-integrable
coefficients,
`∫ p, ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x p.1‖ ^ 2 ∂(μ_sph.prod ν) ≤`
`2 * d * (∫ ω₀, ‖b ω₀‖ ^ 2 ∂ν + (∫ ω₀, ‖H ω₀‖ ^ 2 ∂ν) * ‖x‖ ^ 2)`. -/
theorem integral_prod_norm_sq_twoPointEstimator_quadFun_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [SFinite ν] (c : Ω₀ → ℝ) (b : Ω₀ → E) (H : Ω₀ → E →L[ℝ] E)
    (F : E → Ω₀ → ℝ) (hF : ∀ x ω₀, F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x)
    (hH : ∀ ω₀, LinearMap.IsSymmetric (H ω₀ : E →ₗ[ℝ] E))
    (hb : Integrable b ν) (hH_int : Integrable H ν)
    (hb2 : Integrable (fun ω₀ ↦ ‖b ω₀‖ ^ 2) ν) (hH2 : Integrable (fun ω₀ ↦ ‖H ω₀‖ ^ 2) ν)
    {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ p : Metric.sphere (0 : E) 1 × Ω₀,
        ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)‖ ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod ν) ≤
      2 * (Module.finrank ℝ E : ℝ) *
        (∫ ω₀, ‖b ω₀‖ ^ 2 ∂ν + (∫ ω₀, ‖H ω₀‖ ^ 2 ∂ν) * ‖x‖ ^ 2) := by
  have hgrad_int : Integrable (fun ω₀ ↦ quadFunGrad (b ω₀) (H ω₀) x) ν :=
    hb.add (hH_int.apply_continuousLinearMap x)
  have hrhs_int : Integrable (fun ω₀ ↦ 2 * ‖b ω₀‖ ^ 2 + 2 * ‖H ω₀‖ ^ 2 * ‖x‖ ^ 2) ν :=
    (hb2.const_mul 2).add ((hH2.const_mul 2).mul_const (‖x‖ ^ 2))
  have hgrad_sq_int : Integrable (fun ω₀ ↦ ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2) ν := by
    refine hrhs_int.mono' (hgrad_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact quadFunGrad_norm_sq_le (b ω₀) (H ω₀) x
  rw [integral_prod_norm_sq_twoPointEstimator_quadFun_eq
    c b H F hF hH hr x hgrad_int hgrad_sq_int]
  have hmono := integral_mono hgrad_sq_int hrhs_int fun ω₀ ↦ quadFunGrad_norm_sq_le (b ω₀) (H ω₀) x
  have hrhs : ∫ ω₀, (2 * ‖b ω₀‖ ^ 2 + 2 * ‖H ω₀‖ ^ 2 * ‖x‖ ^ 2) ∂ν =
      2 * (∫ ω₀, ‖b ω₀‖ ^ 2 ∂ν + (∫ ω₀, ‖H ω₀‖ ^ 2 ∂ν) * ‖x‖ ^ 2) := by
    rw [integral_add (hb2.const_mul 2) ((hH2.const_mul 2).mul_const (‖x‖ ^ 2)),
      integral_const_mul, integral_mul_const, integral_const_mul]; ring
  rw [hrhs] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (Module.finrank ℝ E))]

/-- **Centered stochastic product-space second-moment upper bound on quadratics**: on a probability
space `ν`, decomposing `quadFunGrad (b ω₀) (H ω₀) x` around the expected gradient
`ḡ := quadFunGrad (∫ ω₀, b ω₀ ∂ν) (∫ ω₀, H ω₀ ∂ν) x` yields
`∫ p, ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x p.1‖ ^ 2 ∂(μ_sph.prod ν) ≤`
`2 * d * ‖ḡ‖ ^ 2 + 4 * d * (∫ ω₀, ‖b ω₀ - ∫ ω', b ω' ∂ν‖ ^ 2 ∂ν +`
`(∫ ω₀, ‖H ω₀ - ∫ ω', H ω' ∂ν‖ ^ 2 ∂ν) * ‖x‖ ^ 2)`. -/
theorem integral_prod_norm_sq_twoPointEstimator_quadFun_centered_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] (c : Ω₀ → ℝ) (b : Ω₀ → E) (H : Ω₀ → E →L[ℝ] E)
    (F : E → Ω₀ → ℝ) (hF : ∀ x ω₀, F x ω₀ = quadFun (c ω₀) (b ω₀) (H ω₀) x)
    (hH : ∀ ω₀, LinearMap.IsSymmetric (H ω₀ : E →ₗ[ℝ] E))
    (hb : Integrable b ν) (hH_int : Integrable H ν)
    (hb_var : Integrable (fun ω₀ ↦ ‖b ω₀ - ∫ ω', b ω' ∂ν‖ ^ 2) ν)
    (hH_var : Integrable (fun ω₀ ↦ ‖H ω₀ - ∫ ω', H ω' ∂ν‖ ^ 2) ν)
    {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ p : Metric.sphere (0 : E) 1 × Ω₀,
        ‖NonsmoothOptimization.twoPointEstimator (fun y ↦ F y p.2) r x (p.1 : E)‖ ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod ν) ≤
      2 * (Module.finrank ℝ E : ℝ) * ‖quadFunGrad (∫ ω₀, b ω₀ ∂ν) (∫ ω₀, H ω₀ ∂ν) x‖ ^ 2 +
        4 * (Module.finrank ℝ E : ℝ) *
          (∫ ω₀, ‖b ω₀ - ∫ ω', b ω' ∂ν‖ ^ 2 ∂ν +
            (∫ ω₀, ‖H ω₀ - ∫ ω', H ω' ∂ν‖ ^ 2 ∂ν) * ‖x‖ ^ 2) := by
  let bbar : E := ∫ ω₀, b ω₀ ∂ν
  let Hbar : E →L[ℝ] E := ∫ ω₀, H ω₀ ∂ν
  let gbar : E := quadFunGrad bbar Hbar x
  have hgrad_int : Integrable (fun ω₀ ↦ quadFunGrad (b ω₀) (H ω₀) x) ν :=
    hb.add (hH_int.apply_continuousLinearMap x)
  have hgrad_sq_le : ∀ ω₀, ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2 ≤
      2 * ‖gbar‖ ^ 2 + (4 * ‖b ω₀ - bbar‖ ^ 2 + 4 * ‖H ω₀ - Hbar‖ ^ 2 * ‖x‖ ^ 2) := fun ω₀ ↦ by
    have hsplit : quadFunGrad (b ω₀) (H ω₀) x = gbar + ((b ω₀ - bbar) + (H ω₀ - Hbar) x) := by
      simp only [gbar, quadFunGrad_apply, sub_apply]; abel
    rw [hsplit]; exact quadFunGrad_norm_sq_add_le gbar (b ω₀ - bbar) (H ω₀ - Hbar) x
  have hb_var' : Integrable (fun ω₀ ↦ ‖b ω₀ - bbar‖ ^ 2) ν := hb_var
  have hH_var' : Integrable (fun ω₀ ↦ ‖H ω₀ - Hbar‖ ^ 2) ν := hH_var
  have hrhs_int : Integrable (fun ω₀ ↦
      2 * ‖gbar‖ ^ 2 + (4 * ‖b ω₀ - bbar‖ ^ 2 + 4 * ‖H ω₀ - Hbar‖ ^ 2 * ‖x‖ ^ 2)) ν :=
    (integrable_const _).add ((hb_var'.const_mul 4).add ((hH_var'.const_mul 4).mul_const (‖x‖ ^ 2)))
  have hgrad_sq_int : Integrable (fun ω₀ ↦ ‖quadFunGrad (b ω₀) (H ω₀) x‖ ^ 2) ν := by
    refine hrhs_int.mono' (hgrad_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgrad_sq_le ω₀
  rw [integral_prod_norm_sq_twoPointEstimator_quadFun_eq
    c b H F hF hH hr x hgrad_int hgrad_sq_int]
  have hmono := integral_mono hgrad_sq_int hrhs_int hgrad_sq_le
  have hrhs : ∫ ω₀, (2 * ‖gbar‖ ^ 2 +
        (4 * ‖b ω₀ - bbar‖ ^ 2 + 4 * ‖H ω₀ - Hbar‖ ^ 2 * ‖x‖ ^ 2)) ∂ν =
      2 * ‖gbar‖ ^ 2 + 4 * (∫ ω₀, ‖b ω₀ - bbar‖ ^ 2 ∂ν +
        (∫ ω₀, ‖H ω₀ - Hbar‖ ^ 2 ∂ν) * ‖x‖ ^ 2) := by
    have hadd0 : ∫ ω₀, (2 * ‖gbar‖ ^ 2 +
          (4 * ‖b ω₀ - bbar‖ ^ 2 + 4 * ‖H ω₀ - Hbar‖ ^ 2 * ‖x‖ ^ 2)) ∂ν =
        (∫ _ : Ω₀, 2 * ‖gbar‖ ^ 2 ∂ν) +
          ∫ ω₀, (4 * ‖b ω₀ - bbar‖ ^ 2 + 4 * ‖H ω₀ - Hbar‖ ^ 2 * ‖x‖ ^ 2) ∂ν :=
      integral_add (integrable_const _)
        ((hb_var'.const_mul 4).add ((hH_var'.const_mul 4).mul_const (‖x‖ ^ 2)))
    rw [hadd0, integral_add (hb_var'.const_mul 4) ((hH_var'.const_mul 4).mul_const (‖x‖ ^ 2)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
      integral_const_mul]; ring
  rw [hrhs] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (Module.finrank ℝ E))]

end SphericalTwoPoint

/-! ### 3. One-step expected descent, Ville stopping bounds, and unconditional contraction -/

section DescentAndComplexity

section OneStepDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_smooth_sub_le {Ω_step : Type*} [MeasurableSpace Ω_step]
    (μ_step : Measure Ω_step) [IsProbabilityMeasure μ_step]
    {f : E → ℝ} {grad : E → E} {L : ℝ} (hf_sm : TauCeti.HasLipschitzGrad L f grad)
    (x xStar : E) (hxStar : ∀ y : E, f xStar ≤ f y) {η : ℝ} (hη0 : 0 < η)
    (g : Ω_step → E) (hg_int : Integrable g μ_step)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ_step) :
    ∫ ω, (f (x - η • g ω) - f xStar) ∂μ_step ≤
      (f x - f xStar) - η * ⟪grad x, ∫ ω, g ω ∂μ_step⟫_ℝ +
        (L * η ^ 2 / 2) * ∫ ω, ‖g ω‖ ^ 2 ∂μ_step := by
  have hpt : ∀ ω, f (x - η • g ω) - f xStar ≤
      (f x - f xStar) - η * ⟪grad x, g ω⟫_ℝ + (L * η ^ 2 / 2) * ‖g ω‖ ^ 2 := fun ω ↦ by
    have hsm := hf_sm.apply_le_add_inner_add_div_norm_sq x (x - η • g ω)
    have hsub : x - η • g ω - x = -(η • g ω) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη0.le] at hsm
    linarith [show (L / 2) * (η * ‖g ω‖) ^ 2 = (L * η ^ 2 / 2) * ‖g ω‖ ^ 2 by ring]
  have hint_inner : Integrable (fun ω ↦ ⟪grad x, g ω⟫_ℝ) μ_step :=
    (innerSL ℝ (grad x)).integrable_comp hg_int
  have h1 : Integrable (fun ω ↦ (f x - f xStar) - η * ⟪grad x, g ω⟫_ℝ) μ_step :=
    (integrable_const _).sub (hint_inner.const_mul η)
  have h2 : Integrable (fun ω ↦ (L * η ^ 2 / 2) * ‖g ω‖ ^ 2) μ_step :=
    hg_sq.const_mul (L * η ^ 2 / 2)
  have hint_lhs : Integrable (fun ω ↦ f (x - η • g ω) - f xStar) μ_step := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ f (x - η • g ω) - f xStar) μ_step :=
      (hf_sm.continuous.sub continuous_const).comp_aestronglyMeasurable
        (continuous_const.sub (continuous_const.smul continuous_id)
          |>.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
    refine (h1.add h2).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hxStar _))]
    exact hpt ω
  have hmono := integral_mono hint_lhs (h1.add h2) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add h1 h2, integral_sub (integrable_const _) (hint_inner.const_mul η),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hg_int (grad x)] at hmono
  exact hmono

/-- **One-step expected descent for quadratic zeroth-order SGD with linear-in-suboptimality
second-moment growth**: if `f = quadFun c₀ b H` satisfies `TauCeti.HasLipschitzGrad L f grad`
(`0 < L`) and `StrongConvexOn univ α f` (`0 < α`) with global minimizer `xStar`, `0 < η`,
`c * L * η ≤ 1`, `L * η * C₁ ≤ α` (`0 ≤ C₁`), `∫ g = quadFunGrad b H x`, and
`∫ ‖g‖ ^ 2 ≤ c * ‖quadFunGrad b H x‖ ^ 2 + C₁ * (f x - f xStar) + G₂₀`, then
`∫ ω, (f (x - η • g ω) - f xStar) ∂μ_step ≤`
`(1 - η * α / 2) * (f x - f xStar) + (L * η ^ 2 / 2) * G₂₀`. -/
theorem zeroth_order_quad_descent_step_of_linear_var
    {Ω_step : Type*} [MeasurableSpace Ω_step]
    (μ_step : Measure Ω_step) [IsProbabilityMeasure μ_step]
    (c₀ : ℝ) (b : E) (H : E →L[ℝ] E) {L α η c C₁ G₂₀ : ℝ}
    (hf_sm : TauCeti.HasLipschitzGrad L (quadFun c₀ b H) (quadFunGrad b H))
    (hf_sc : StrongConvexOn univ α (quadFun c₀ b H))
    (hα : 0 < α) (hL : 0 < L) (hC₁ : 0 ≤ C₁)
    (x xStar : E) (hxStar : ∀ y : E, quadFun c₀ b H xStar ≤ quadFun c₀ b H y)
    (hη0 : 0 < η) (hcLη : c * L * η ≤ 1) (hCLη : L * η * C₁ ≤ α)
    (g : Ω_step → E) (hg_int : Integrable g μ_step)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ_step)
    (hmean : ∫ ω, g ω ∂μ_step = quadFunGrad b H x)
    (hvar : ∫ ω, ‖g ω‖ ^ 2 ∂μ_step ≤
      c * ‖quadFunGrad b H x‖ ^ 2 + C₁ * (quadFun c₀ b H x - quadFun c₀ b H xStar) + G₂₀) :
    ∫ ω, (quadFun c₀ b H (x - η • g ω) - quadFun c₀ b H xStar) ∂μ_step ≤
      (1 - η * α / 2) * (quadFun c₀ b H x - quadFun c₀ b H xStar) + (L * η ^ 2 / 2) * G₂₀ := by
  let f := quadFun c₀ b H
  let grad := quadFunGrad b H
  have hbase := integral_smooth_sub_le μ_step hf_sm x xStar hxStar hη0 g hg_int hg_sq
  rw [hmean, real_inner_self_eq_norm_sq] at hbase
  have hstep1 : (f x - f xStar) - η * ‖grad x‖ ^ 2 +
        (L * η ^ 2 / 2) * ∫ ω, ‖g ω‖ ^ 2 ∂μ_step ≤
      (f x - f xStar) - η * (1 - c * L * η / 2) * ‖grad x‖ ^ 2 +
        (L * η ^ 2 * C₁ / 2) * (f x - f xStar) + (L * η ^ 2 / 2) * G₂₀ := by
    linarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ L * η ^ 2 / 2)]
  have hstep2 : η * (1 / 2) * ‖grad x‖ ^ 2 ≤ η * (1 - c * L * η / 2) * ‖grad x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη0.le) (sq_nonneg _)
  have hpl := grad_domination_of_strongConvexOn hα hf_sc hf_sm.hasFDerivAt x xStar
  have hstep3 : η * α * (f x - f xStar) ≤ η * (1 / 2) * ‖grad x‖ ^ 2 := by
    calc η * α * (f x - f xStar) = η * (1 / 2) * (2 * α * (f x - f xStar)) := by ring
      _ ≤ η * (1 / 2) * ‖grad x‖ ^ 2 := mul_le_mul_of_nonneg_left hpl (by positivity)
  have hlin_coef : L * η ^ 2 * C₁ / 2 ≤ η * α / 2 := by
    calc L * η ^ 2 * C₁ / 2 = (η / 2) * (L * η * C₁) := by ring
      _ ≤ (η / 2) * α := mul_le_mul_of_nonneg_left hCLη (div_nonneg hη0.le zero_le_two)
      _ = η * α / 2 := by ring
  have hstep4 : (L * η ^ 2 * C₁ / 2) * (f x - f xStar) ≤
      (η * α / 2) * (f x - f xStar) :=
    mul_le_mul_of_nonneg_right hlin_coef (sub_nonneg.mpr (hxStar x))
  have hC₁_nn : 0 ≤ C₁ := hC₁
  have hL_pos : 0 < L := hL
  linarith

/-- **One-step expected descent for quadratic zeroth-order SGD with arbitrary second-moment scale
`c`**: special case of `zeroth_order_quad_descent_step_of_linear_var` with `C₁ = 0`. -/
theorem zeroth_order_quad_descent_step_of_scale {Ω_step : Type*} [MeasurableSpace Ω_step]
    (μ_step : Measure Ω_step) [IsProbabilityMeasure μ_step]
    (c₀ : ℝ) (b : E) (H : E →L[ℝ] E) {L α η c G₂ : ℝ}
    (hf_sm : TauCeti.HasLipschitzGrad L (quadFun c₀ b H) (quadFunGrad b H))
    (hf_sc : StrongConvexOn univ α (quadFun c₀ b H))
    (hα : 0 < α) (hL : 0 < L)
    (x xStar : E) (hxStar : ∀ y : E, quadFun c₀ b H xStar ≤ quadFun c₀ b H y)
    (hη0 : 0 < η) (hcLη : c * L * η ≤ 1)
    (g : Ω_step → E) (hg_int : Integrable g μ_step)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ_step)
    (hmean : ∫ ω, g ω ∂μ_step = quadFunGrad b H x)
    (hvar : ∫ ω, ‖g ω‖ ^ 2 ∂μ_step ≤ c * ‖quadFunGrad b H x‖ ^ 2 + G₂) :
    ∫ ω, (quadFun c₀ b H (x - η • g ω) - quadFun c₀ b H xStar) ∂μ_step ≤
      (1 - η * α / 2) * (quadFun c₀ b H x - quadFun c₀ b H xStar) + (L * η ^ 2 / 2) * G₂ :=
  zeroth_order_quad_descent_step_of_linear_var μ_step c₀ b H hf_sm hf_sc hα hL le_rfl
    x xStar hxStar hη0 hcLη (by simpa only [mul_zero] using hα.le) g hg_int hg_sq hmean
    (by simpa only [zero_mul, add_zero] using hvar)

/-- **One-step expected descent for quadratic zeroth-order SGD**: if `f = quadFun c b H` satisfies
`TauCeti.HasLipschitzGrad L f grad` and `StrongConvexOn univ α f` (`0 < α`) with global
minimizer `xStar`, `0 < η ≤ 1 / (2 * L)`, and `g : Ω_step → E` has expectation `quadFunGrad b H x`
and second moment at most `2 * ‖quadFunGrad b H x‖ ^ 2 + G₂`, then
`∫ ω, (f (x - η • g ω) - f xStar) ∂μ_step ≤`
`(1 - η * α / 2) * (f x - f xStar) + (L * η ^ 2 / 2) * G₂`. -/
theorem zeroth_order_quad_descent_step {Ω_step : Type*} [MeasurableSpace Ω_step]
    (μ_step : Measure Ω_step) [IsProbabilityMeasure μ_step]
    (c : ℝ) (b : E) (H : E →L[ℝ] E) {L α η G₂ : ℝ}
    (hf_sm : TauCeti.HasLipschitzGrad L (quadFun c b H) (quadFunGrad b H))
    (hf_sc : StrongConvexOn univ α (quadFun c b H))
    (hα : 0 < α) (x xStar : E) (hxStar : ∀ y : E, quadFun c b H xStar ≤ quadFun c b H y)
    (hη0 : 0 < η) (hηL : η ≤ 1 / (2 * L))
    (g : Ω_step → E) (hg_int : Integrable g μ_step)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ_step)
    (hmean : ∫ ω, g ω ∂μ_step = quadFunGrad b H x)
    (hvar : ∫ ω, ‖g ω‖ ^ 2 ∂μ_step ≤ 2 * ‖quadFunGrad b H x‖ ^ 2 + G₂) :
    ∫ ω, (quadFun c b H (x - η • g ω) - quadFun c b H xStar) ∂μ_step ≤
      (1 - η * α / 2) * (quadFun c b H x - quadFun c b H xStar) + (L * η ^ 2 / 2) * G₂ := by
  have hL : 0 < L := by
    by_contra! hL0
    linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith : 2 * L ≤ 0)]
  have hcLη : 2 * L * η ≤ 1 := by
    calc 2 * L * η ≤ 2 * L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hηL (by positivity)
      _ = 1 := by field_simp
  exact zeroth_order_quad_descent_step_of_scale μ_step c b H hf_sm hf_sc hα hL x xStar hxStar
    hη0 hcLη g hg_int hg_sq hmean hvar

end OneStepDescent

section StoppedProcess

variable {Ω : Type*}

/-- Canonical stopping time at which `Δ` first exceeds threshold `M`:
`MeasureTheory.hittingAfter Δ (Set.Ioi M) 0`. -/
noncomputable def hittingIoiStopTime (Δ : ℕ → Ω → ℝ) (M : ℝ) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter Δ (Set.Ioi M) 0

/-- Definitional formula for `Optimization.hittingIoiStopTime`. -/
theorem hittingIoiStopTime_def (Δ : ℕ → Ω → ℝ) (M : ℝ) :
    hittingIoiStopTime Δ M = MeasureTheory.hittingAfter Δ (Set.Ioi M) 0 := rfl

/-- `hittingIoiStopTime Δ M` is an `ℱ`-stopping time whenever `Δ` is `ℱ`-strongly adapted. -/
theorem isStoppingTime_hittingIoiStopTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Δ : ℕ → Ω → ℝ} (hΔ : StronglyAdapted ℱ Δ) (M : ℝ) :
    IsStoppingTime ℱ (hittingIoiStopTime Δ M) :=
  hΔ.adapted.isStoppingTime_hittingAfter measurableSet_Ioi

/-- Strict comparison `(t : WithTop ℕ) < hittingIoiStopTime Δ M ω` holds if and only if
`Δ s ω ≤ M` for every `s ≤ t`. -/
theorem lt_hittingIoiStopTime_iff (Δ : ℕ → Ω → ℝ) (M : ℝ) (t : ℕ) (ω : Ω) :
    (t : WithTop ℕ) < hittingIoiStopTime Δ M ω ↔ ∀ s ≤ t, Δ s ω ≤ M := by
  have hcast : (t : WithTop ℕ) = WithTop.some t := rfl
  rw [hcast, ← not_le, hittingIoiStopTime_def, ← Nat.bot_eq_zero,
    MeasureTheory.hittingAfter_bot_le_iff (i := t)]
  simp only [Set.mem_Ioi, not_exists, not_and, not_lt]

/-- On the event `∀ s ≤ t, Δ s ω ≤ M`, the canonical `MeasureTheory.stoppedProcess` stopped at
`hittingIoiStopTime Δ M` coincides with `Δ t ω`. -/
theorem stoppedProcess_hittingIoi_eq_of_forall_le {Δ : ℕ → Ω → ℝ} {M : ℝ} {t : ℕ} {ω : Ω}
    (h : ∀ s ≤ t, Δ s ω ≤ M) :
    MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) t ω = Δ t ω :=
  MeasureTheory.stoppedProcess_eq_of_le (i := t)
    ((lt_hittingIoiStopTime_iff Δ M t ω).mpr h).le

private lemma stoppedProcess_hittingIoi_succ_sub (Δ : ℕ → Ω → ℝ) (M : ℝ) (t : ℕ) (ω : Ω) :
    MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) (t + 1) ω -
        MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) t ω =
      ({ω' : Ω | ∀ s ≤ t, Δ s ω' ≤ M}).indicator (fun ω' ↦ Δ (t + 1) ω' - Δ t ω') ω := by
  by_cases h : ∀ s ≤ t, Δ s ω ≤ M
  · have hlt : (t : WithTop ℕ) < hittingIoiStopTime Δ M ω :=
      (lt_hittingIoiStopTime_iff Δ M t ω).mpr h
    have hle1 : WithTop.some (t + 1) ≤ hittingIoiStopTime Δ M ω := by
      cases hτ : hittingIoiStopTime Δ M ω with
      | top => exact le_top
      | coe k =>
        rw [hτ] at hlt
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hlt)
    have hle0 : WithTop.some t ≤ hittingIoiStopTime Δ M ω := hlt.le
    rw [MeasureTheory.stoppedProcess_eq_of_le hle1,
      MeasureTheory.stoppedProcess_eq_of_le hle0,
      Set.indicator_of_mem h]
  · have hnot_lt : ¬ (t : WithTop ℕ) < hittingIoiStopTime Δ M ω :=
      mt (lt_hittingIoiStopTime_iff Δ M t ω).mp h
    have hle : hittingIoiStopTime Δ M ω ≤ WithTop.some t := not_lt.mp hnot_lt
    have hle1 : hittingIoiStopTime Δ M ω ≤ WithTop.some (t + 1) :=
      hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))
    rw [MeasureTheory.stoppedProcess_eq_of_ge hle1, MeasureTheory.stoppedProcess_eq_of_ge hle,
      sub_self, Set.indicator_of_notMem h]

private lemma stoppedProcess_hittingIoi_nonneg_ae {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {Δ : ℕ → Ω → ℝ} (hΔ : ∀ t, 0 ≤ᵐ[μ] Δ t) (M : ℝ) (t : ℕ) :
    0 ≤ᵐ[μ] MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) t := by
  filter_upwards [ae_all_iff.mpr hΔ] with ω hω
  exact hω _

private lemma measurableSet_stoppedEvent {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Δ : ℕ → Ω → ℝ} (hΔ : StronglyAdapted ℱ Δ) (M : ℝ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω : Ω | ∀ s ≤ t, Δ s ω ≤ M} := by
  have heq : {ω : Ω | ∀ s ≤ t, Δ s ω ≤ M} = ⋂ s ∈ Finset.Iic t, {ω : Ω | Δ s ω ≤ M} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Iic]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun s hs ↦ ?_
  exact measurableSet_le ((hΔ s).mono (ℱ.mono (Finset.mem_Iic.mp hs))).measurable measurable_const

private lemma condExp_stoppedProcess_hittingIoi_sub_le {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    {M b : ℝ} (hb : 0 ≤ b) (t : ℕ)
    (hstep : ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) - Δ t | ℱ t] ω ≤ b) :
    μ[MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) (t + 1) -
        MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) t | ℱ t] ≤ᵐ[μ] fun _ ↦ b := by
  have hE : MeasurableSet[ℱ t] {ω : Ω | ∀ s ≤ t, Δ s ω ≤ M} :=
    measurableSet_stoppedEvent hΔ_adp M t
  have hsub_eq : MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) (t + 1) -
        MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) t =
      ({ω : Ω | ∀ s ≤ t, Δ s ω ≤ M}).indicator (Δ (t + 1) - Δ t) := by
    ext ω; exact stoppedProcess_hittingIoi_succ_sub Δ M t ω
  rw [hsub_eq]
  filter_upwards [condExp_indicator ((hΔ_int (t + 1)).sub (hΔ_int t)) hE, hstep] with ω h1 h2
  rw [h1]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  exacts [h2 h, hb]

private lemma condExp_sub_le_of_contraction {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ] {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b : ℝ} (hρ1 : ρ ≤ 1) (t : ℕ)
    (hstep : ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b) :
    ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) - Δ t | ℱ t] ω ≤ b := by
  have hsub : μ[Δ (t + 1) - Δ t | ℱ t] =ᵐ[μ] μ[Δ (t + 1) | ℱ t] - Δ t := by
    have h1 := condExp_sub (hΔ_int (t + 1)) (hΔ_int t) (ℱ t)
    have h2 : μ[Δ t | ℱ t] = Δ t := condExp_of_stronglyMeasurable (ℱ.le t) (hΔ_adp t) (hΔ_int t)
    filter_upwards [h1] with ω hω; rw [hω, Pi.sub_apply, h2, Pi.sub_apply]
  filter_upwards [hsub, hΔ_nn t, hstep] with ω hsub_ω hnn_ω hstep_ω hstop
  have hnn : 0 ≤ Δ t ω := hnn_ω
  rw [hsub_ω, Pi.sub_apply]
  have hρΔ : ρ * Δ t ω ≤ Δ t ω := by nlinarith
  linarith [hstep_ω hstop]

/-- **Horizon-truncated compensator supermartingale**: for horizon `T : ℕ` and stopping time
`τ := hittingIoiStopTime Δ M`, the compensated stopped process
`Y t ω := MeasureTheory.stoppedProcess Δ τ (min t T) ω + ((T - min t T : ℕ) : ℝ) * b` is a
`Supermartingale Y ℱ μ` for all `t : ℕ`. -/
theorem supermartingale_stoppedProcess_add_compensator {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b : ℝ} (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b) :
    Supermartingale
      (fun t ω ↦ MeasureTheory.stoppedProcess Δ (hittingIoiStopTime Δ M) (min t T) ω +
        ((T - min t T : ℕ) : ℝ) * b) ℱ μ := by
  let τ := hittingIoiStopTime Δ M
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_hittingIoiStopTime hΔ_adp M
  have hstop_adp : StronglyAdapted ℱ (MeasureTheory.stoppedProcess Δ τ) :=
    hΔ_adp.stoppedProcess_of_discrete hτ
  have hstop_int : ∀ t, Integrable (MeasureTheory.stoppedProcess Δ τ t) μ :=
    MeasureTheory.integrable_stoppedProcess hτ hΔ_int
  let Y : ℕ → Ω → ℝ :=
    fun t ω ↦ MeasureTheory.stoppedProcess Δ τ (min t T) ω + ((T - min t T : ℕ) : ℝ) * b
  have hadp : StronglyAdapted ℱ Y := fun t ↦
    ((hstop_adp (min t T)).mono (ℱ.mono (min_le_left t T))).add stronglyMeasurable_const
  have hint : ∀ t, Integrable (Y t) μ := fun t ↦ (hstop_int (min t T)).add (integrable_const _)
  refine supermartingale_nat hadp hint fun t ↦ ?_
  rcases lt_or_ge t T with ht | ht
  · have hmin1 : min (t + 1) T = t + 1 := min_eq_left ht
    have hmin0 : min t T = t := min_eq_left ht.le
    have hsub_nat : ((T - (t + 1) : ℕ) : ℝ) * b = ((T - t : ℕ) : ℝ) * b - b := by
      have hcast : ((T - (t + 1) : ℕ) : ℝ) = ((T - t : ℕ) : ℝ) - 1 := by
        have h1 : T - (t + 1) + 1 = T - t := by omega
        have h2 : ((T - (t + 1) : ℕ) : ℝ) + 1 = ((T - t : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast]; ring
    have hY_diff : Y (t + 1) - Y t =
        MeasureTheory.stoppedProcess Δ τ (t + 1) - MeasureTheory.stoppedProcess Δ τ t -
          fun _ ↦ b := by
      ext ω; simp only [Y, Pi.sub_apply, hmin1, hmin0, hsub_nat]; ring
    have hinc := condExp_stoppedProcess_hittingIoi_sub_le hΔ_adp hΔ_int hb t
      (condExp_sub_le_of_contraction hΔ_adp hΔ_int hΔ_nn hρ1 t (hstep t ht))
    have hce_sub1 := condExp_sub (hint (t + 1)) (hint t) (ℱ t)
    have hce_Yt : μ[Y t | ℱ t] = Y t := condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hint t)
    have hce_sub2 := condExp_sub
      ((hstop_int (t + 1)).sub (hstop_int t)) (integrable_const b) (ℱ t)
    have hce_b : μ[(fun _ : Ω ↦ b) | ℱ t] = fun _ ↦ b := condExp_const (ℱ.le t) b
    filter_upwards [hinc, hce_sub1, hce_sub2] with ω hinc_ω hs1 hs2
    have heq1 : μ[Y (t + 1) - Y t | ℱ t] ω = μ[Y (t + 1) | ℱ t] ω - Y t ω := by
      rw [hs1, Pi.sub_apply, hce_Yt]
    have heq2 : μ[Y (t + 1) - Y t | ℱ t] ω =
        μ[MeasureTheory.stoppedProcess Δ τ (t + 1) -
            MeasureTheory.stoppedProcess Δ τ t | ℱ t] ω - b := by
      rw [hY_diff, hs2, Pi.sub_apply, hce_b]
    linarith
  · have hmin1 : min (t + 1) T = T := min_eq_right (ht.trans (Nat.le_succ t))
    have hmin0 : min t T = T := min_eq_right ht
    have hY_eq : Y (t + 1) = Y t := by ext ω; simp only [Y, hmin1, hmin0]
    change μ[Y (t + 1) | ℱ t] ≤ᵐ[μ] Y t
    rw [hY_eq]
    exact ae_of_all _ fun ω ↦ by rw [condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hint t)]

/-- **Escape probability bound via Ville's maximal inequality**: on a probability space, the event
that `Δ` exceeds `M > 0` at some time `s ≤ T` has probability at most
`(∫ ω, Δ 0 ω ∂μ + T * b) / M`. -/
theorem measureReal_not_stopped_le {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b : ℝ} (hM : 0 < M) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b) :
    μ.real {ω : Ω | ¬ ∀ s ≤ T, Δ s ω ≤ M} ≤ (∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b) / M := by
  let τ := hittingIoiStopTime Δ M
  let Y : ℕ → Ω → ℝ :=
    fun t ω ↦ MeasureTheory.stoppedProcess Δ τ (min t T) ω + ((T - min t T : ℕ) : ℝ) * b
  have hY : Supermartingale Y ℱ μ :=
    supermartingale_stoppedProcess_add_compensator hΔ_adp hΔ_int hΔ_nn hρ1 hb T hstep
  have hY_nn : ∀ t, 0 ≤ᵐ[μ] Y t := fun t ↦ by
    filter_upwards [stoppedProcess_hittingIoi_nonneg_ae hΔ_nn M (min t T)] with ω hω
    have hcomp : 0 ≤ ((T - min t T : ℕ) : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb
    dsimp only [Y]; linarith
  have hville := hY.measureReal_partialSups_ge_le hY_nn T hM
  have hsub : {ω : Ω | ¬ ∀ s ≤ T, Δ s ω ≤ M} ⊆ {ω : Ω | M ≤ partialSups Y T ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    push Not at hω
    classical
    let s₀ : ℕ := Nat.find hω
    have hs₀_spec : s₀ ≤ T ∧ M < Δ s₀ ω := Nat.find_spec hω
    have hs₀_le_T : s₀ ≤ T := hs₀_spec.1
    have hprior : ∀ k < s₀, Δ k ω ≤ M := fun k hk ↦ by
      by_contra! hgt; exact Nat.find_min hω hk ⟨hk.le.trans hs₀_le_T, hgt⟩
    have hτ_eq : τ ω = WithTop.some s₀ := by
      refine le_antisymm
        (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le s₀) hs₀_spec.2) ?_
      cases hs₀ : s₀ with
      | zero => exact bot_le
      | succ k =>
        have hk := (lt_hittingIoiStopTime_iff Δ M k ω).mpr fun j hj ↦
          hprior j (hs₀ ▸ Nat.lt_succ_of_le hj)
        cases hτ : τ ω with
        | top => exact le_top
        | coe m =>
          dsimp only [τ] at hτ; rw [hτ] at hk
          exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hk)
    have hstop_s₀ : MeasureTheory.stoppedProcess Δ τ s₀ ω = Δ s₀ ω :=
      MeasureTheory.stoppedProcess_eq_of_le (i := s₀) hτ_eq.ge
    have hY_s₀ : M ≤ Y s₀ ω := by
      dsimp only [Y]; rw [min_eq_left hs₀_le_T, hstop_s₀]
      linarith [mul_nonneg (Nat.cast_nonneg (T - s₀)) hb, hs₀_spec.2]
    rw [Pi.partialSups_apply]
    exact hY_s₀.trans (le_partialSups_of_le (Y · ω) hs₀_le_T)
  have hY0 : ∫ ω, Y 0 ω ∂μ = ∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b := by
    have hY0_eq : Y 0 = fun ω ↦ Δ 0 ω + (T : ℝ) * b := by
      ext ω
      simp only [Y, Nat.zero_min, Nat.sub_zero,
        MeasureTheory.stoppedProcess_eq_of_le (i := 0) (bot_le : WithTop.some 0 ≤ τ ω)]
    rw [hY0_eq, integral_add (hΔ_int 0) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [hY0] at hville
  exact (measureReal_mono hsub).trans hville

/-- **Stopped expected geometric contraction**: on a probability space, for `0 ≤ ρ < 1` and
`0 ≤ b`,
`∫ ω, {ω | ∀ s ≤ T, Δ s ω ≤ M}.indicator (Δ T) ω ∂μ ≤`
`ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)`. -/
theorem integral_indicator_stopped_le {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b) :
    ∫ ω, ({ω' : Ω | ∀ s ≤ T, Δ s ω' ≤ M}).indicator (Δ T) ω ∂μ ≤
      ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ) := by
  let E : ℕ → Set Ω := fun t ↦ {ω : Ω | ∀ s ≤ t, Δ s ω ≤ M}
  have hE_meas : ∀ t, MeasurableSet[ℱ t] (E t) := fun t ↦ measurableSet_stoppedEvent hΔ_adp M t
  have hgeom : ∀ k ≤ T,
      ∫ ω, (E k).indicator (Δ k) ω ∂μ ≤
        ρ ^ k * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range k, ρ ^ j := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      refine integral_mono_ae ((hΔ_int 0).indicator (ℱ.le 0 _ (hE_meas 0))) (hΔ_int 0) ?_
      filter_upwards [hΔ_nn 0] with ω hω
      exact Set.indicator_le_self' (fun _ _ ↦ hω) ω
    | succ m ih =>
      intro hmT
      have hm_lt : m < T := Nat.lt_of_succ_le hmT
      have ihm := ih hm_lt.le
      have hsub : E (m + 1) ⊆ E m := fun ω hω s hs ↦ hω s (Nat.le_succ_of_le hs)
      have hstep1 : ∫ ω, (E (m + 1)).indicator (Δ (m + 1)) ω ∂μ ≤
          ∫ ω, (E m).indicator (Δ (m + 1)) ω ∂μ := by
        refine integral_mono_ae ((hΔ_int (m + 1)).indicator (ℱ.le (m + 1) _ (hE_meas (m + 1))))
          ((hΔ_int (m + 1)).indicator (ℱ.le m _ (hE_meas m))) ?_
        filter_upwards [hΔ_nn (m + 1)] with ω hω
        exact Set.indicator_le_indicator_of_subset hsub (fun _ ↦ hω) ω
      have hstep2 : ∫ ω, (E m).indicator (Δ (m + 1)) ω ∂μ =
          ∫ ω in E m, μ[Δ (m + 1) | ℱ m] ω ∂μ := by
        rw [integral_indicator (ℱ.le m _ (hE_meas m)),
          setIntegral_condExp (ℱ.le m) (hΔ_int (m + 1)) (hE_meas m)]
      have hEm_meas : MeasurableSet (E m) := ℱ.le m _ (hE_meas m)
      have hstep3 : ∫ ω in E m, μ[Δ (m + 1) | ℱ m] ω ∂μ ≤
          ∫ ω in E m, (ρ * Δ m ω + b) ∂μ := by
        refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (((hΔ_int m).const_mul ρ).add (integrable_const b)).integrableOn ?_
        filter_upwards [ae_restrict_of_ae (hstep m hm_lt), ae_restrict_mem hEm_meas] with ω h1 h2
        exact h1 h2
      have hstep4 : ∫ ω in E m, (ρ * Δ m ω + b) ∂μ ≤
          ρ * ∫ ω, (E m).indicator (Δ m) ω ∂μ + b := by
        rw [integral_add ((hΔ_int m).const_mul ρ).integrableOn (integrable_const b).integrableOn,
          integral_const_mul, setIntegral_const, smul_eq_mul, ← integral_indicator hEm_meas]
        have hprob : μ.real (E m) ≤ 1 := by
          simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ (E m))
        nlinarith
      have hstep5 : ρ * ∫ ω, (E m).indicator (Δ m) ω ∂μ + b ≤
          ρ ^ (m + 1) * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
        calc ρ * ∫ ω, (E m).indicator (Δ m) ω ∂μ + b
            ≤ ρ * (ρ ^ m * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range m, ρ ^ j) + b := by gcongr
          _ = ρ ^ (m + 1) * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
              rw [Finset.sum_range_succ', mul_add, ← mul_assoc, ← pow_succ', mul_left_comm ρ b,
                Finset.mul_sum]; simp_rw [← pow_succ']; ring
      exact hstep1.trans (hstep2.symm ▸ hstep3.trans (hstep4.trans hstep5))
  have hT := hgeom T le_rfl
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_le : ∑ j ∈ Finset.range T, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq hρ1.ne]
    have hrew : (ρ ^ T - 1) / (ρ - 1) = (1 - ρ ^ T) / (1 - ρ) := by
      field_simp [h1ρ.ne', sub_ne_zero.mpr hρ1.ne]; ring
    rw [hrew, div_le_div_iff_of_pos_right h1ρ]; linarith [pow_nonneg hρ0 T]
  have hb_mul : b * ∑ j ∈ Finset.range T, ρ ^ j ≤ b / (1 - ρ) := by
    calc b * ∑ j ∈ Finset.range T, ρ ^ j ≤ b * (1 / (1 - ρ)) := by gcongr
      _ = b / (1 - ρ) := by ring
  linarith

/-- **High-probability suboptimality tail bound from stopped conditional descent**: combining
Ville's escape bound with Markov's inequality on the stopped expectation gives
`μ.real {ω | ς ≤ Δ T ω} ≤`
`(∫ ω, Δ 0 ω ∂μ + T * b) / M + (ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)) / ς`. -/
theorem prob_subopt_ge_le_of_stopped_descent {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b ς : ℝ} (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hς : 0 < ς) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b) :
    μ.real {ω : Ω | ς ≤ Δ T ω} ≤
      (∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b) / M +
        (ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)) / ς := by
  let E : Set Ω := {ω : Ω | ∀ s ≤ T, Δ s ω ≤ M}
  have hE_meas : MeasurableSet E := ℱ.le T _ (measurableSet_stoppedEvent hΔ_adp M T)
  have hsub : {ω : Ω | ς ≤ Δ T ω} ⊆ Eᶜ ∪ {ω : Ω | ς ≤ E.indicator (Δ T) ω} := fun ω hω ↦ by
    by_cases hE : ω ∈ E
    · exact Or.inr (by simpa [Set.indicator_of_mem hE] using hω)
    · exact Or.inl hE
  have hville : μ.real Eᶜ ≤ (∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b) / M := by
    simpa only [E, Set.compl_ofPred] using
      measureReal_not_stopped_le hΔ_adp hΔ_int hΔ_nn hM hρ1.le hb T hstep
  have hind_nn : 0 ≤ᵐ[μ] E.indicator (Δ T) := by
    filter_upwards [hΔ_nn T] with ω hω; exact Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hmarkov : μ.real {ω : Ω | ς ≤ E.indicator (Δ T) ω} ≤
      (ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)) / ς := by
    rw [le_div_iff₀ hς, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg hind_nn ((hΔ_int T).indicator hE_meas) ς).trans
      (integral_indicator_stopped_le hΔ_adp hΔ_int hΔ_nn hρ0 hρ1 hb T hstep)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add hville hmarkov)

/-- **High-probability suboptimality upper bound at horizon `T`**: under the step-count, threshold,
and drift budget inequalities
`∫ ω, Δ 0 ω ∂μ + T * b ≤ M * (δ / 2)`, `ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 4)`, and
`b ≤ (1 - ρ) * (ς * (δ / 4))`, we have `μ.real {ω | ς ≤ Δ T ω} ≤ δ`. -/
theorem prob_subopt_ge_le_of_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b ς δ : ℝ} (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hς : 0 < ς) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b)
    (hM_le : ∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b ≤ M * (δ / 2))
    (hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 4))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 4))) :
    μ.real {ω : Ω | ς ≤ Δ T ω} ≤ δ := by
  have hbase := prob_subopt_ge_le_of_stopped_descent hΔ_adp hΔ_int hΔ_nn hM hρ0 hρ1 hb hς T hstep
  have hterm1 : (∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b) / M ≤ δ / 2 := by rw [div_le_iff₀ hM]; linarith
  have hb_div : b / (1 - ρ) ≤ ς * (δ / 4) := by rw [div_le_iff₀ (sub_pos.mpr hρ1)]; linarith
  have hterm2 : (ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)) / ς ≤ δ / 2 := by
    rw [div_le_iff₀ hς]; linarith
  linarith

/-- **High-probability suboptimality lower bound at horizon `T`**: under the same hypotheses as
`Optimization.prob_subopt_ge_le_of_steps`, the complementary event `{ω | Δ T ω < ς}` has
probability at least `1 - δ`. -/
theorem one_sub_le_prob_subopt_lt_of_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b ς δ : ℝ} (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hς : 0 < ς) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b)
    (hM_le : ∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b ≤ M * (δ / 2))
    (hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 4))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 4))) :
    1 - δ ≤ μ.real {ω : Ω | Δ T ω < ς} := by
  have hge := prob_subopt_ge_le_of_steps hΔ_adp hΔ_int hΔ_nn hM hρ0 hρ1 hb hς T hstep
    hM_le hT_le hb_le
  have hmeas : MeasurableSet {ω : Ω | ς ≤ Δ T ω} :=
    measurableSet_le measurable_const ((hΔ_adp T).mono (ℱ.le T)).measurable
  have hcompl : {ω : Ω | Δ T ω < ς} = {ω : Ω | ς ≤ Δ T ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]; linarith

/-- **Logarithmic step-count high-probability guarantee for stopped descent**: when `0 < ρ < 1`
and `T ≥ Real.log (4 * max (∫ ω, Δ 0 ω ∂μ) 1 / (ς * δ)) / Real.log (1 / ρ)` together with
`∫ ω, Δ 0 ω ∂μ + T * b ≤ M * (δ / 2)` and `b ≤ (1 - ρ) * (ς * (δ / 4))`, both
`μ.real {ω | ς ≤ Δ T ω} ≤ δ` and `1 - δ ≤ μ.real {ω | Δ T ω < ς}` hold. -/
theorem prob_subopt_ge_le_of_log_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {M ρ b ς δ : ℝ} (hM : 0 < M) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hς : 0 < ς) (hδ : 0 < δ) (T : ℕ)
    (hstep : ∀ t < T, ∀ᵐ ω ∂μ, (∀ s ≤ t, Δ s ω ≤ M) → μ[Δ (t + 1) | ℱ t] ω ≤ ρ * Δ t ω + b)
    (hM_le : ∫ ω, Δ 0 ω ∂μ + (T : ℝ) * b ≤ M * (δ / 2))
    (hT_log : Real.log (4 * max (∫ ω, Δ 0 ω ∂μ) 1 / (ς * δ)) / Real.log (1 / ρ) ≤ (T : ℝ))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 4))) :
    μ.real {ω : Ω | ς ≤ Δ T ω} ≤ δ ∧ 1 - δ ≤ μ.real {ω : Ω | Δ T ω < ς} := by
  let D₀ : ℝ := max (∫ ω, Δ 0 ω ∂μ) 1
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have hlog_le : Real.log (4 * D₀ / (ς * δ)) ≤ (T : ℝ) * Real.log (1 / ρ) :=
    (div_le_iff₀ hlog_pos).mp hT_log
  rw [← Real.log_rpow (by positivity : 0 < 1 / ρ), Real.rpow_natCast] at hlog_le
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity), one_div, inv_pow] at hexp
  have h1 : 4 * D₀ / (ς * δ) * ρ ^ T ≤ 1 := by
    calc 4 * D₀ / (ς * δ) * ρ ^ T ≤ (ρ ^ T)⁻¹ * ρ ^ T :=
          mul_le_mul_of_nonneg_right hexp (pow_nonneg hρ0.le T)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero T hρ0.ne')
  have h2 : ρ ^ T * D₀ ≤ ς * (δ / 4) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ς * δ)
    have halg : ς * δ * (4 * D₀ / (ς * δ) * ρ ^ T) = 4 * (ρ ^ T * D₀) := by field_simp
    linarith
  have hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 4) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ 1) (pow_nonneg hρ0.le T)).trans h2
  exact ⟨prob_subopt_ge_le_of_steps hΔ_adp hΔ_int hΔ_nn hM hρ0.le hρ1 hb hς T hstep
      hM_le hT_le hb_le,
    one_sub_le_prob_subopt_lt_of_steps hΔ_adp hΔ_int hΔ_nn hM hρ0.le hρ1 hb hς T hstep
      hM_le hT_le hb_le⟩

end StoppedProcess

section UnconditionalMarkov

variable {Ω : Type*}

/-- **Unconditional expected geometric contraction**: if a nonnegative adapted process `Δ` satisfies
`μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * Δ t ω + b` for all `t < T` with `0 ≤ ρ < 1` and `0 ≤ b`,
then `∫ ω, Δ T ω ∂μ ≤ ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ)`. -/
theorem integral_le_of_uncond_contraction {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_int : ∀ t, Integrable (Δ t) μ)
    {ρ b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b) (T : ℕ)
    (hstep : ∀ t < T, μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * Δ t ω + b) :
    ∫ ω, Δ T ω ∂μ ≤ ρ ^ T * (∫ ω, Δ 0 ω ∂μ) + b / (1 - ρ) := by
  have hgeom : ∀ k ≤ T,
      ∫ ω, Δ k ω ∂μ ≤ ρ ^ k * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range k, ρ ^ j := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ m ih =>
      intro hmT
      have hm_lt : m < T := Nat.lt_of_succ_le hmT
      have ihm := ih hm_lt.le
      have hce_int : ∫ ω, μ[Δ (m + 1) | ℱ m] ω ∂μ = ∫ ω, Δ (m + 1) ω ∂μ :=
        integral_condExp (ℱ.le m)
      have hrhs_int : Integrable (fun ω ↦ ρ * Δ m ω + b) μ :=
        ((hΔ_int m).const_mul ρ).add (integrable_const b)
      have hmono := integral_mono_ae integrable_condExp hrhs_int (hstep m hm_lt)
      rw [hce_int, integral_add ((hΔ_int m).const_mul ρ) (integrable_const b),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
      calc ∫ ω, Δ (m + 1) ω ∂μ ≤ ρ * ∫ ω, Δ m ω ∂μ + b := hmono
        _ ≤ ρ * (ρ ^ m * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range m, ρ ^ j) + b := by gcongr
        _ = ρ ^ (m + 1) * (∫ ω, Δ 0 ω ∂μ) + b * ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
            rw [Finset.sum_range_succ', mul_add, ← mul_assoc, ← pow_succ', mul_left_comm ρ b,
              Finset.mul_sum]; simp_rw [← pow_succ']; ring
  have hT := hgeom T le_rfl
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_le : ∑ j ∈ Finset.range T, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq hρ1.ne]
    have hrew : (ρ ^ T - 1) / (ρ - 1) = (1 - ρ ^ T) / (1 - ρ) := by
      field_simp [h1ρ.ne', sub_ne_zero.mpr hρ1.ne]; ring
    rw [hrew, div_le_div_iff_of_pos_right h1ρ]; linarith [pow_nonneg hρ0 T]
  have hb_mul : b * ∑ j ∈ Finset.range T, ρ ^ j ≤ b / (1 - ρ) := by
    calc b * ∑ j ∈ Finset.range T, ρ ^ j ≤ b * (1 / (1 - ρ)) := by gcongr
      _ = b / (1 - ρ) := by ring
  linarith

/-- **Unconditional Markov tail upper bound at any horizon `T`**: when `Δ` satisfies
unconditional one-step contraction with `ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 2)` and
`b ≤ (1 - ρ) * (ς * (δ / 2))`, we have `μ.real {ω | ς ≤ Δ T ω} ≤ δ` with no upper bound on `T`. -/
theorem prob_subopt_ge_le_of_uncond_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_int : ∀ t, Integrable (Δ t) μ) (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t)
    {ρ b ς δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b) (hς : 0 < ς) (T : ℕ)
    (hstep : ∀ t < T, μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * Δ t ω + b)
    (hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 2))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 2))) :
    μ.real {ω : Ω | ς ≤ Δ T ω} ≤ δ := by
  have hexp := integral_le_of_uncond_contraction hΔ_int hρ0 hρ1 hb T hstep
  have hmarkov : μ.real {ω : Ω | ς ≤ Δ T ω} ≤ (∫ ω, Δ T ω ∂μ) / ς := by
    rw [le_div_iff₀ hς, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (hΔ_nn T) (hΔ_int T) ς
  have hb_div : b / (1 - ρ) ≤ ς * (δ / 2) := by rw [div_le_iff₀ (sub_pos.mpr hρ1)]; linarith
  have hnum : ∫ ω, Δ T ω ∂μ ≤ ς * δ := by linarith
  exact hmarkov.trans ((div_le_iff₀ hς).mpr (by linarith))

/-- **Unconditional Markov high-probability lower bound at any horizon `T`**: under the same
hypotheses as `Optimization.prob_subopt_ge_le_of_uncond_steps`,
`1 - δ ≤ μ.real {ω | Δ T ω < ς}` with no upper bound on `T`. -/
theorem one_sub_le_prob_subopt_lt_of_uncond_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {ρ b ς δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hς : 0 < ς) (T : ℕ)
    (hstep : ∀ t < T, μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * Δ t ω + b)
    (hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 2))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 2))) :
    1 - δ ≤ μ.real {ω : Ω | Δ T ω < ς} := by
  have hge := prob_subopt_ge_le_of_uncond_steps hΔ_int hΔ_nn hρ0 hρ1 hb hς T hstep hT_le hb_le
  have hmeas : MeasurableSet {ω : Ω | ς ≤ Δ T ω} :=
    measurableSet_le measurable_const ((hΔ_adp T).mono (ℱ.le T)).measurable
  have hcompl : {ω : Ω | Δ T ω < ς} = {ω : Ω | ς ≤ Δ T ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]; linarith

/-- **All-horizon logarithmic high-probability guarantee for unconditional contraction**: for any
`T ≥ Real.log (2 * max (∫ ω, Δ 0 ω ∂μ) 1 / (ς * δ)) / Real.log (1 / ρ)` and
`b ≤ (1 - ρ) * (ς * (δ / 2))`, both `μ.real {ω | ς ≤ Δ T ω} ≤ δ` and
`1 - δ ≤ μ.real {ω | Δ T ω < ς}` hold with no upper bound on `T`. -/
theorem prob_subopt_ge_le_of_uncond_log_steps {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → ℝ}
    (hΔ_adp : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hΔ_nn : ∀ t, 0 ≤ᵐ[μ] Δ t) {ρ b ς δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hς : 0 < ς) (hδ : 0 < δ) (T : ℕ)
    (hstep : ∀ t < T, μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ ρ * Δ t ω + b)
    (hT_log : Real.log (2 * max (∫ ω, Δ 0 ω ∂μ) 1 / (ς * δ)) / Real.log (1 / ρ) ≤ (T : ℝ))
    (hb_le : b ≤ (1 - ρ) * (ς * (δ / 2))) :
    μ.real {ω : Ω | ς ≤ Δ T ω} ≤ δ ∧ 1 - δ ≤ μ.real {ω | Δ T ω < ς} := by
  let D₀ : ℝ := max (∫ ω, Δ 0 ω ∂μ) 1
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have hlog_le := (div_le_iff₀ hlog_pos).mp hT_log
  rw [← Real.log_rpow (by positivity : 0 < 1 / ρ), Real.rpow_natCast] at hlog_le
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity), one_div, inv_pow] at hexp
  have h1 : 2 * D₀ / (ς * δ) * ρ ^ T ≤ 1 :=
    (mul_le_mul_of_nonneg_right hexp (pow_nonneg hρ0.le T)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero T hρ0.ne'))
  have h2 : ρ ^ T * D₀ ≤ ς * (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ς * δ)
    have halg : ς * δ * (2 * D₀ / (ς * δ) * ρ ^ T) = 2 * (ρ ^ T * D₀) := by field_simp
    linarith
  have hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 2) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ 1) (pow_nonneg hρ0.le T)).trans h2
  exact ⟨prob_subopt_ge_le_of_uncond_steps hΔ_int hΔ_nn hρ0.le hρ1 hb hς T hstep hT_le hb_le,
    one_sub_le_prob_subopt_lt_of_uncond_steps hΔ_adp hΔ_int hΔ_nn hρ0.le hρ1 hb hς T hstep
      hT_le hb_le⟩

end UnconditionalMarkov
end DescentAndComplexity

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for quadratic zeroth-order SGD**: on `EuclideanSpace ℝ (Fin 2)` with
the isotropic quadratic `f x = (1 / 2) * ‖x‖ ^ 2`, `L = 1`, `α = 1`, `xStar = 0`, non-stationary
iterate `x = EuclideanSpace.single 0 1`, step size `η = 1 / 2`, and
`NonsmoothOptimization.twoPointEstimator` under `TauCeti.Probability.uniformSphereMeasure`, `g` is
unbiased with exact second moment `2 * ‖quadFunGrad 0 H x‖ ^ 2` and satisfies the one-step
descent inequality with `G₂ = 0`. -/
theorem exists_zeroth_order_quad_descent_witness :
    ∃ (c : ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      let f := quadFun c b H
      let grad := quadFunGrad b H
      let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      let g := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        NonsmoothOptimization.twoPointEstimator f 1 x (u : EuclideanSpace ℝ (Fin 2))
      TauCeti.HasLipschitzGrad 1 f grad ∧
      StrongConvexOn univ 1 f ∧
      (∀ y, f 0 ≤ f y) ∧
      0 < f x - f 0 ∧
      ∫ u, g u ∂μ = grad x ∧
      ∫ u, ‖g u‖ ^ 2 ∂μ = 2 * ‖grad x‖ ^ 2 ∧
      ∫ u, (f (x - (1 / 2 : ℝ) • g u) - f 0) ∂μ ≤
        (1 - (1 / 2 : ℝ) * 1 / 2) * (f x - f 0) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let H : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
  let x : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨0, 0, H, x, ?_⟩
  dsimp only
  have hH_symm : LinearMap.IsSymmetric (H : E2 →ₗ[ℝ] E2) := fun u v ↦ rfl
  have hf_eq : ∀ y : E2, quadFun 0 0 H y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := fun y ↦ by
    simp only [quadFun_apply, inner_zero_left, zero_add, H, ContinuousLinearMap.coe_id',
      id_eq, real_inner_self_eq_norm_sq]
  have hid : ∀ y : E2, ⟪y, H y⟫_ℝ = 1 * ‖y‖ ^ 2 := fun y ↦ by
    simp only [H, ContinuousLinearMap.coe_id', id_eq, real_inner_self_eq_norm_sq, one_mul]
  have hsm : TauCeti.HasLipschitzGrad 1 (quadFun 0 0 H) (quadFunGrad 0 H) :=
    hasLipschitzGrad_quadFun_of_opNorm 0 0 hH_symm zero_le_one fun y ↦ by simp [H]
  have hsc : StrongConvexOn univ 1 (quadFun 0 0 H) :=
    strongConvexOn_quadFun 0 0 hH_symm 1 fun y ↦ (hid y).ge
  have hmin : ∀ y : E2, quadFun 0 0 H 0 ≤ quadFun 0 0 H y := fun y ↦ by
    rw [hf_eq 0, hf_eq y, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x]
  have hgap : 0 < quadFun 0 0 H x - quadFun 0 0 H 0 := by
    rw [hf_eq x, hf_eq 0, hx_norm]; norm_num
  have hmean : ∫ u : Metric.sphere (0 : E2) 1,
      NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2)
        ∂TauCeti.Probability.uniformSphereMeasure E2 =
      quadFunGrad 0 H x := integral_twoPointEstimator_quadFun 0 0 hH_symm one_ne_zero x
  have hvar : ∫ u : Metric.sphere (0 : E2) 1,
      ‖NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2)‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E2 =
      2 * ‖quadFunGrad 0 H x‖ ^ 2 := by
    rw [integral_norm_sq_twoPointEstimator_quadFun 0 0 hH_symm one_ne_zero x,
      finrank_euclideanSpace_fin]; norm_num
  have hg_cont : Continuous (fun u : Metric.sphere (0 : E2) 1 ↦
      NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2)) := by
    simp only [NonsmoothOptimization.twoPointEstimator_def, quadFun]; fun_prop
  have hg_int : Integrable (fun u : Metric.sphere (0 : E2) 1 ↦
      NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2))
      (TauCeti.Probability.uniformSphereMeasure E2) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_sq : Integrable (fun u : Metric.sphere (0 : E2) 1 ↦
      ‖NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2)‖ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E2) :=
    (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdesc := zeroth_order_quad_descent_step
    (TauCeti.Probability.uniformSphereMeasure E2) 0 0 H hsm hsc zero_lt_one x 0 hmin
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / (2 * 1))
    (fun u : Metric.sphere (0 : E2) 1 ↦
      NonsmoothOptimization.twoPointEstimator (quadFun 0 0 H) 1 x (u : E2))
    hg_int hg_sq hmean (by rw [hvar, add_zero])
  simp only [mul_zero, add_zero] at hdesc
  exact ⟨hsm, hsc, hmin, hgap, hmean, hvar, hdesc⟩

/-- Tightness witness for `TauCeti.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin`. -/
theorem exists_grad_norm_sq_eq_two_mul_smooth_witness :
    ∃ (f grad : ℝ → ℝ) (L x xStar : ℝ),
      2 < L ∧ TauCeti.HasLipschitzGrad L f grad ∧ (∀ y : ℝ, f xStar ≤ f y) ∧
      ‖grad x‖ ^ 2 = 2 * L * (f x - f xStar) ∧ ¬ (‖grad x‖ ≤ 2 * √(f x - f xStar)) := by
  refine ⟨fun y ↦ (3 / 2 : ℝ) * y ^ 2, fun y ↦ 3 * y, 3, 1, 0, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y ^ 2) (3 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ) using 1; norm_num; ring
      exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [innerSL_apply_apply, mul_comm])
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.norm_eq_abs]
  · intro y; dsimp only; norm_num; positivity
  · norm_num
  · rw [not_le]; dsimp only
    rw [show (3 / 2 : ℝ) * 1 ^ 2 - (3 / 2 : ℝ) * 0 ^ 2 = 3 / 2 by norm_num]
    have hsq : (2 * √(3 / 2 : ℝ)) ^ 2 = 6 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : (2 * √(3 / 2 : ℝ)) ^ 2 < ‖(3 : ℝ) * 1‖ ^ 2 := by rw [hsq]; norm_num
    simp only [Real.norm_eq_abs, sq_abs] at hlt ⊢; nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]

end Witnesses
end Optimization

/-! ### 5. Frobenius matrix isometric equivalence and dimension -/

namespace Matrix
open scoped Matrix.Norms.Frobenius

/-- Linear isometric equivalence between Frobenius `Matrix m n ℝ` and
`EuclideanSpace ℝ (m × n)`. -/
def matrixFrobeniusEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2)
  invFun x := Matrix.of (fun i j ↦ x (i, j))
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1; rw [Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl

/-- Definitional formula for `Matrix.matrixFrobeniusEquiv`. -/
theorem matrixFrobeniusEquiv_def (m n : Type*) [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixFrobeniusEquiv m n A = WithLp.toLp 2 (fun p : m × n ↦ A p.1 p.2) := rfl

/-- Evaluation formula for `Matrix.matrixFrobeniusEquiv`. -/
@[simp, grind =]
theorem matrixFrobeniusEquiv_apply (m n : Type*) [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (p : m × n) : matrixFrobeniusEquiv m n A p = A p.1 p.2 := rfl

/-- Inverse evaluation formula for `Matrix.matrixFrobeniusEquiv`. -/
@[simp, grind =]
theorem matrixFrobeniusEquiv_symm_apply (m n : Type*) [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ (m × n)) (i : m) (j : n) :
    (matrixFrobeniusEquiv m n).symm x i j = x (i, j) := rfl

/-- Dimension of `Matrix m n ℝ` equipped with the scoped Frobenius norm. -/
theorem finrank_matrix_frobenius (m n : Type*) [Fintype m] [Fintype n] :
    Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := by
  rw [(matrixFrobeniusEquiv m n).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_prod]

end Matrix
end
