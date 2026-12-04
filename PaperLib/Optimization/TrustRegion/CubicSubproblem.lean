/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cubic-Regularized Quadratic Subproblem and Cubic Partial-Sum Inequality

Cubic-regularized quadratic models on real inner product spaces, following Nesterov and Polyak
(2006), together with the discrete cubic partial-sum inequality of Doikov, Chayti, and Jaggi
(2023):

- **Cubic model and gradient (`Optimization.cubicRegModel`, `Optimization.cubicModelGrad`)**:
  for `g : E`, `H : E →L[ℝ] E`, and `M : ℝ`, the cubic-regularized quadratic objective
  `m(s) = ⟪g, s⟫_ℝ + (1 / 2) * ⟪H s, s⟫_ℝ + (M / 6) * ‖s‖ ^ 3` and its Riesz gradient
  `∇m(s) = g + H s + (M / 2 * ‖s‖) • s`. We establish global Fréchet differentiability
  (including at the origin `s = 0`), continuity, ball-restricted Lipschitz continuity of the
  gradient with constant `‖H‖ + M * R`, and the corresponding quadratic smoothness upper bound on
  balls.
- **Global minimizer existence (`Optimization.exists_isMinOn_cubicModel`)**:
  on any finite-dimensional real inner product space, strict positivity `0 < M` yields coercivity
  and existence of a global minimizer on `Set.univ`.
- **Nesterov–Polyak optimality characterization & exact suboptimality identity**:
  for symmetric `H`, every global minimizer `sStar` satisfies first-order stationarity
  `cubicModelGrad g H M sStar = 0`, the exact suboptimality identity
  `m(s) - m(sStar) = (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2)`
  `+ (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖)`, the shifted positive semidefiniteness
  condition `0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2`, the model decrease bound
  `m(sStar) ≤ -(M / 12) * ‖sStar‖ ^ 3`, and (for `0 < M`) the explicit step-norm bound
  `‖sStar‖ ≤ ‖H‖ / M + √((‖H‖ / M) ^ 2 + 2 * ‖g‖ / M)`. For `0 ≤ M`, first-order stationarity
  together with shifted positive semidefiniteness is both necessary and sufficient for global
  optimality (`Optimization.isMinOn_cubicModel_iff`).
- **Cubic partial-sum inequalities (`Optimization.sum_cube_partial_sum_le`,
  `Optimization.sum_cube_range_partial_sum_le`)**:
  for nonnegative real sequences `r : ℕ → ℝ`, both the `1`-indexed and `0`-indexed sums of cubed
  partial sums are bounded by `(m ^ 3 / 3)` times the sum of cubes.
- **Non-vacuity and sharpness witnesses**:
  a two-dimensional non-convex witness on `EuclideanSpace ℝ (Fin 2)` with indefinite diagonal
  Hessian `diag(-1, 2)` and nonzero gradient, a one-dimensional sharpness witness attaining exact
  equality in the `-(M / 12) * ‖sStar‖ ^ 3` decrease bound, and a concrete `m = 3` witness for
  the cubic partial-sum inequality.

## Main declarations

- **Model, gradient, and calculus**: `Optimization.cubicRegModel`, `Optimization.cubicRegModel_def`,
  `Optimization.cubicRegModel_zero`, `Optimization.cubicModel_smul`, `Optimization.cubicModelGrad`,
  `Optimization.cubicModelGrad_def`, `Optimization.cubicModelGrad_zero`,
  `Optimization.hasFDerivAt_cubicModel`, `Optimization.continuous_cubicModel`,
  `Optimization.differentiable_cubicModel`, `Optimization.norm_cubicModelGrad_sub_le`,
  `Optimization.cubicModel_le_of_ball`.
- **Existence and Nesterov–Polyak optimality**: `Optimization.exists_isMinOn_cubicModel`,
  `Optimization.cubicModelGrad_eq_zero_of_isMinOn`,
  `Optimization.cubicModel_sub_eq_of_cubicModelGrad_eq_zero`,
  `Optimization.cubicModel_sub_min_eq`,
  `Optimization.inner_hess_add_half_mul_norm_nonneg_of_isMinOn`,
  `Optimization.isMinOn_cubicModel_iff`,
  `Optimization.cubicModel_le_neg_div_twelve_of_isMinOn`,
  `Optimization.norm_isMinOn_cubicModel_le`.
- **Cubic partial-sum inequalities**: `Optimization.sum_cube_partial_sum_le`,
  `Optimization.sum_cube_range_partial_sum_le`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.exists_nontrivial_cubicModel_euclideanTwo_witness`,
  `Optimization.cubicModel_sharp_neg_div_twelve_witness`,
  `Optimization.sum_cube_partial_sum_concrete_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Cubic-Regularized Quadratic Model and Gradient -/

section CubicModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cubic-regularized quadratic model
`s ↦ ⟪g, s⟫_ℝ + (1 / 2) * ⟪H s, s⟫_ℝ + (M / 6) * ‖s‖ ^ 3` on a real inner product space. -/
def cubicRegModel (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) : ℝ :=
  ⟪g, s⟫_ℝ + (1 / 2) * ⟪H s, s⟫_ℝ + (M / 6) * ‖s‖ ^ 3

/-- Defining formula for `Optimization.cubicRegModel`. -/
theorem cubicRegModel_def (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) :
    cubicRegModel g H M s = ⟪g, s⟫_ℝ + (1 / 2) * ⟪H s, s⟫_ℝ + (M / 6) * ‖s‖ ^ 3 := by
  rw [cubicRegModel]

/-- The cubic-regularized quadratic model vanishes at the origin. -/
@[simp]
theorem cubicRegModel_zero (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    cubicRegModel g H M 0 = 0 := by
  simp [cubicRegModel_def]

/-- Scaling formula for `Optimization.cubicRegModel` along a ray `t • s`. -/
theorem cubicModel_smul (g : E) (H : E →L[ℝ] E) (M t : ℝ) (s : E) :
    cubicRegModel g H M (t • s) =
      t * ⟪g, s⟫_ℝ + (t ^ 2 / 2) * ⟪H s, s⟫_ℝ + (M / 6) * |t| ^ 3 * ‖s‖ ^ 3 := by
  rw [cubicRegModel_def, real_inner_smul_right, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow]
  ring

/-- Riesz gradient `s ↦ g + H s + (M / 2 * ‖s‖) • s` of the cubic-regularized quadratic model
when `H` is symmetric. -/
def cubicModelGrad (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) : E :=
  g + H s + (M / 2 * ‖s‖) • s

/-- Defining formula for `Optimization.cubicModelGrad`. -/
theorem cubicModelGrad_def (g : E) (H : E →L[ℝ] E) (M : ℝ) (s : E) :
    cubicModelGrad g H M s = g + H s + (M / 2 * ‖s‖) • s := by
  rw [cubicModelGrad]

/-- At the origin, the gradient of the cubic-regularized quadratic model equals `g`. -/
@[simp]
theorem cubicModelGrad_zero (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    cubicModelGrad g H M 0 = g := by
  simp [cubicModelGrad_def]

/-- Fréchet derivative of `x ↦ ‖x‖ ^ 3` at every point `s : E`, including `s = 0`. -/
private lemma hasFDerivAt_norm_cube (s : E) :
    HasFDerivAt (fun x : E ↦ ‖x‖ ^ 3) (innerSL ℝ ((3 * ‖s‖) • s)) s := by
  by_cases hs : s = 0
  · subst hs
    have hzero : innerSL ℝ ((3 * ‖(0 : E)‖) • (0 : E)) = 0 := by
      ext v
      simp
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero, zero_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) (lt_min hc zero_lt_one)] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_le_c : ‖x‖ ≤ c := hx.trans (min_le_left _ _)
    have hx_le_one : ‖x‖ ≤ 1 := hx.trans (min_le_right _ _)
    have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx_nonneg 3)]
    have hsq : ‖x‖ ^ 2 ≤ c := by nlinarith
    calc
      ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ := by ring
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hsq hx_nonneg
  · have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    have hns2 : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 hns
    have hnorm : HasFDerivAt (fun x : E ↦ ‖x‖)
        (((2 * Real.sqrt (‖s‖ ^ 2))⁻¹ * 2) • innerSL ℝ s) s := by
      have hsq := (hasStrictFDerivAt_norm_sq s).hasFDerivAt.sqrt hns2
      have heq : (fun x : E ↦ Real.sqrt (‖x‖ ^ 2)) = fun x : E ↦ ‖x‖ :=
        funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
      rw [heq] at hsq
      convert hsq using 1
      ext v
      simp [mul_assoc]
    have hcube := hnorm.pow 3
    convert hcube using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul, Real.sqrt_sq (norm_nonneg s)]
    field_simp [hns]
    ring

/-- Global Fréchet derivative of `cubicRegModel g H M` at every point `s : E` (including `s = 0`)
when `H` is symmetric. -/
theorem hasFDerivAt_cubicModel (g : E) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (M : ℝ) (s : E) :
    HasFDerivAt (cubicRegModel g H M) (innerSL ℝ (cubicModelGrad g H M s)) s := by
  have h1 : HasFDerivAt (fun x : E ↦ ⟪g, x⟫_ℝ) (innerSL ℝ g) s :=
    (innerSL ℝ g).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ⟪H x, x⟫_ℝ) (innerSL ℝ (H s)) s := by
    have hinner := (H.hasFDerivAt (x := s)).inner ℝ (hasFDerivAt_id s)
    have hmul := hinner.const_mul (1 / 2 : ℝ)
    have hderiv :
        (1 / 2 : ℝ) •
            ((fderivInnerCLM ℝ (H s, id s)).comp (H.prod (ContinuousLinearMap.id ℝ E))) =
          innerSL ℝ (H s) := by
      ext v
      have hsym : ⟪H v, s⟫_ℝ = ⟪H s, v⟫_ℝ :=
        (hH v s).trans (real_inner_comm (H s) v)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul,
        innerSL_apply_apply, hsym]
      ring
    rwa [hderiv] at hmul
  have h3 : HasFDerivAt (fun x : E ↦ (M / 6) * ‖x‖ ^ 3)
      (innerSL ℝ ((M / 2 * ‖s‖) • s)) s := by
    have hmul := (hasFDerivAt_norm_cube s).const_mul (M / 6)
    have hderiv : (M / 6) • innerSL ℝ ((3 * ‖s‖) • s) = innerSL ℝ ((M / 2 * ‖s‖) • s) := by
      ext v
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    rwa [hderiv] at hmul
  have hsum := (h1.add h2).add h3
  have heq : cubicRegModel g H M =
      fun x : E ↦ ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪H x, x⟫_ℝ + (M / 6) * ‖x‖ ^ 3 :=
    funext (cubicRegModel_def g H M)
  have hgrad_sum : innerSL ℝ g + innerSL ℝ (H s) + innerSL ℝ ((M / 2 * ‖s‖) • s) =
      innerSL ℝ (cubicModelGrad g H M s) := by
    ext v
    simp [cubicModelGrad_def]
  rw [heq, ← hgrad_sum]
  exact hsum

/-- `cubicRegModel g H M` is continuous on `E`. -/
theorem continuous_cubicModel (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    Continuous (cubicRegModel g H M) := by
  have heq : cubicRegModel g H M =
      fun x : E ↦ ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪H x, x⟫_ℝ + (M / 6) * ‖x‖ ^ 3 :=
    funext (cubicRegModel_def g H M)
  rw [heq]
  exact (((innerSL ℝ g).continuous).add
    (continuous_const.mul (H.continuous.inner continuous_id))).add
    (continuous_const.mul (continuous_norm.pow 3))

/-- `cubicRegModel g H M` is globally Fréchet differentiable on `E`. -/
theorem differentiable_cubicModel (g : E) (H : E →L[ℝ] E) (M : ℝ) :
    Differentiable ℝ (cubicRegModel g H M) := by
  have heq : cubicRegModel g H M =
      fun x : E ↦ ⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ⟪H x, x⟫_ℝ + (M / 6) * ‖x‖ ^ 3 :=
    funext (cubicRegModel_def g H M)
  rw [heq]
  intro s
  have h1 : DifferentiableAt ℝ (fun x : E ↦ ⟪g, x⟫_ℝ) s :=
    (innerSL ℝ g).differentiableAt
  have h2 : DifferentiableAt ℝ (fun x : E ↦ (1 / 2 : ℝ) * ⟪H x, x⟫_ℝ) s :=
    (H.differentiableAt.inner ℝ differentiableAt_id).const_mul (1 / 2 : ℝ)
  have h3 : DifferentiableAt ℝ (fun x : E ↦ (M / 6) * ‖x‖ ^ 3) s :=
    ((hasFDerivAt_norm_cube s).const_mul (M / 6)).differentiableAt
  exact (h1.add h2).add h3

/-- Ball-restricted Lipschitz continuity of `cubicModelGrad`: for `0 ≤ M` and `‖x‖, ‖y‖ ≤ R`,
`‖∇m(x) - ∇m(y)‖ ≤ (‖H‖ + M * R) * ‖x - y‖`. -/
theorem norm_cubicModelGrad_sub_le (g : E) (H : E →L[ℝ] E) {M R : ℝ} (hM : 0 ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖cubicModelGrad g H M x - cubicModelGrad g H M y‖ ≤ (‖H‖ + M * R) * ‖x - y‖ := by
  have hdecomp :
      cubicModelGrad g H M x - cubicModelGrad g H M y =
        H (x - y) + (M / 2) • (‖x‖ • (x - y) + (‖x‖ - ‖y‖) • y) := by
    rw [cubicModelGrad_def, cubicModelGrad_def, map_sub]
    module
  have hcubic : ‖‖x‖ • (x - y) + (‖x‖ - ‖y‖) • y‖ ≤ (2 * R) * ‖x - y‖ := by
    calc
      ‖‖x‖ • (x - y) + (‖x‖ - ‖y‖) • y‖
          ≤ ‖‖x‖ • (x - y)‖ + ‖(‖x‖ - ‖y‖) • y‖ := norm_add_le _ _
      _ = ‖x‖ * ‖x - y‖ + |‖x‖ - ‖y‖| * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg x)]
      _ ≤ ‖x‖ * ‖x - y‖ + ‖x - y‖ * ‖y‖ := by
            gcongr
            exact abs_norm_sub_norm_le x y
      _ = (‖x‖ + ‖y‖) * ‖x - y‖ := by ring
      _ ≤ (2 * R) * ‖x - y‖ := by
            have hsum : ‖x‖ + ‖y‖ ≤ 2 * R := by linarith
            exact mul_le_mul_of_nonneg_right hsum (norm_nonneg (x - y))
  rw [hdecomp]
  calc
    ‖H (x - y) + (M / 2) • (‖x‖ • (x - y) + (‖x‖ - ‖y‖) • y)‖
        ≤ ‖H (x - y)‖ + ‖(M / 2) • (‖x‖ • (x - y) + (‖x‖ - ‖y‖) • y)‖ := norm_add_le _ _
    _ ≤ ‖H‖ * ‖x - y‖ + (M / 2) * ((2 * R) * ‖x - y‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          gcongr
          exact H.le_opNorm (x - y)
    _ = (‖H‖ + M * R) * ‖x - y‖ := by ring

/-- Quadratic smoothness upper bound for `cubicRegModel` on the closed ball of radius `R`:
for symmetric `H`, `0 ≤ M`, and `‖x‖, ‖y‖ ≤ R`,
`m(y) ≤ m(x) + ⟪∇m(x), y - x⟫_ℝ + ((‖H‖ + M * R) / 2) * ‖y - x‖ ^ 2`. -/
theorem cubicModel_le_of_ball (g : E) {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M R : ℝ} (hM : 0 ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    cubicRegModel g H M y ≤
      cubicRegModel g H M x + ⟪cubicModelGrad g H M x, y - x⟫_ℝ +
        ((‖H‖ + M * R) / 2) * ‖y - x‖ ^ 2 := by
  let L : ℝ := ‖H‖ + M * R
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦
    cubicRegModel g H M (γ t) - cubicRegModel g H M x -
      t * ⟪cubicModelGrad g H M x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (⟪cubicModelGrad g H M (γ t) - cubicModelGrad g H M x, y - x⟫_ℝ -
        L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hcomp : HasDerivAt (fun u ↦ cubicRegModel g H M (γ u))
        ⟪cubicModelGrad g H M (γ t), y - x⟫_ℝ t :=
      (hasFDerivAt_cubicModel g hH M (γ t)).comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪cubicModelGrad g H M x, y - x⟫_ℝ)
        ⟪cubicModelGrad g H M x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪cubicModelGrad g H M x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun u : ℝ ↦ (L / 2) * ‖y - x‖ ^ 2 * u ^ 2)
        (L * ‖y - x‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hp.const_mul ((L / 2) * ‖y - x‖ ^ 2) using 1
      ring
    have hall := ((hcomp.sub_const (cubicRegModel g H M x)).sub hlin).sub hquad
    convert hall using 1
    rw [inner_sub_left]
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht.2)
    have hγ_norm : ‖γ t‖ ≤ R := by
      have hconv : γ t = (1 - t) • x + t • y := by
        simp only [γ]
        module
      rw [hconv]
      calc
        ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - t) * R + t * R := by gcongr
        _ = R := by ring
    have hstep : ‖γ t - x‖ = t * ‖y - x‖ := by
      have hsub : γ t - x = t • (y - x) := by simp [γ]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hlip := norm_cubicModelGrad_sub_le g H hM hγ_norm hx
    have hcs := real_inner_le_norm (cubicModelGrad g H M (γ t) - cubicModelGrad g H M x) (y - x)
    have hbound : ⟪cubicModelGrad g H M (γ t) - cubicModelGrad g H M x, y - x⟫_ℝ ≤
        L * ‖y - x‖ ^ 2 * t := by
      calc
        ⟪cubicModelGrad g H M (γ t) - cubicModelGrad g H M x, y - x⟫_ℝ
            ≤ ‖cubicModelGrad g H M (γ t) - cubicModelGrad g H M x‖ * ‖y - x‖ := hcs
        _ ≤ (L * ‖γ t - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖y - x‖ ^ 2 * t := by rw [hstep]; ring
    linarith
  have h10 : φ 1 ≤ φ 0 := hφ_anti (by simp) (by simp) zero_le_one
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hφ0 : φ 0 = 0 := by simp [φ, hγ0]
  have hφ1 : φ 1 = cubicRegModel g H M y - cubicRegModel g H M x -
      ⟪cubicModelGrad g H M x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [φ, hγ1]
  linarith

end CubicModel

/-! ### Existence of a Global Minimizer (Finite-Dimensional) -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any finite-dimensional real inner product space, `cubicRegModel g H M` with `0 < M` is
coercive and attains a global minimum on `Set.univ`. -/
theorem exists_isMinOn_cubicModel [FiniteDimensional ℝ E]
    (g : E) (H : E →L[ℝ] E) {M : ℝ} (hM : 0 < M) :
    ∃ sStar : E, IsMinOn (cubicRegModel g H M) Set.univ sStar := by
  let R₀ : ℝ := max 1 ((3 * ‖H‖ + 6 * ‖g‖) / M)
  have hR₀_nonneg : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : E) R₀) := isCompact_closedBall 0 R₀
  have hne : (Metric.closedBall (0 : E) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₀_nonneg⟩
  obtain ⟨sStar, _, hsStar_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_cubicModel g H M).continuousOn
  have hsStar_le_zero : cubicRegModel g H M sStar ≤ 0 := by
    have h0 := hsStar_min (Metric.mem_closedBall_self hR₀_nonneg)
    simpa using h0
  refine ⟨sStar, fun s _ ↦ ?_⟩
  by_cases hs : ‖s‖ ≤ R₀
  · exact hsStar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hs)
  · push Not at hs
    have h1 : 1 ≤ ‖s‖ := le_trans (le_max_left _ _) (le_of_lt hs)
    have h2 : (3 * ‖H‖ + 6 * ‖g‖) / M ≤ ‖s‖ := le_trans (le_max_right _ _) (le_of_lt hs)
    have h3 : ‖H‖ / 2 + ‖g‖ ≤ (M / 6) * ‖s‖ := by
      have hmul := (div_le_iff₀ hM).mp h2
      linarith
    have hsq : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
    have hlin : -‖g‖ * ‖s‖ ≤ ⟪g, s⟫_ℝ := by
      have h := abs_real_inner_le_norm g s
      linarith [neg_abs_le ⟪g, s⟫_ℝ]
    have hquad : -(‖H‖ / 2) * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪H s, s⟫_ℝ := by
      have h := abs_real_inner_le_norm (H s) s
      have hop : ‖H s‖ * ‖s‖ ≤ ‖H‖ * ‖s‖ ^ 2 := by
        calc
          ‖H s‖ * ‖s‖ ≤ (‖H‖ * ‖s‖) * ‖s‖ :=
            mul_le_mul_of_nonneg_right (H.le_opNorm s) (norm_nonneg s)
          _ = ‖H‖ * ‖s‖ ^ 2 := by ring
      linarith [neg_abs_le ⟪H s, s⟫_ℝ]
    have hcoerc : 0 ≤ cubicRegModel g H M s := by
      rw [cubicRegModel_def]
      have hdom : (‖H‖ / 2) * ‖s‖ ^ 2 + ‖g‖ * ‖s‖ ≤ (M / 6) * ‖s‖ ^ 3 := by
        calc
          (‖H‖ / 2) * ‖s‖ ^ 2 + ‖g‖ * ‖s‖
              ≤ (‖H‖ / 2) * ‖s‖ ^ 2 + ‖g‖ * ‖s‖ ^ 2 := by
                gcongr
          _ = (‖H‖ / 2 + ‖g‖) * ‖s‖ ^ 2 := by ring
          _ ≤ ((M / 6) * ‖s‖) * ‖s‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖s‖)
          _ = (M / 6) * ‖s‖ ^ 3 := by ring
      linarith
    exact le_trans hsStar_le_zero hcoerc

end Existence

/-! ### Nesterov–Polyak Optimality Conditions and Exact Suboptimality Identity -/

section Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order necessary optimality condition: any global minimizer `sStar` of
`cubicRegModel g H M` (with symmetric `H`) satisfies `cubicModelGrad g H M sStar = 0`. -/
theorem cubicModelGrad_eq_zero_of_isMinOn {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} {sStar : E}
    (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar) :
    cubicModelGrad g H M sStar = 0 := by
  have hloc : IsLocalMin (cubicRegModel g H M) sStar := hmin.isLocalMin Filter.univ_mem
  have hfd : innerSL ℝ (cubicModelGrad g H M sStar) = 0 :=
    hloc.hasFDerivAt_eq_zero (hasFDerivAt_cubicModel g hH M sStar)
  have hself : ⟪cubicModelGrad g H M sStar, cubicModelGrad g H M sStar⟫_ℝ = 0 := by
    have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (cubicModelGrad g H M sStar)) hfd
    simpa [innerSL_apply_apply] using h
  exact inner_self_eq_zero.mp hself

/-- Exact suboptimality identity at any stationary point `sStar` (`cubicModelGrad g H M sStar = 0`)
when `H` is symmetric: for every `s : E`,
`m(s) - m(sStar) = (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2)`
`+ (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖)`. -/
theorem cubicModel_sub_eq_of_cubicModelGrad_eq_zero {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} {sStar : E}
    (hgrad : cubicModelGrad g H M sStar = 0) (s : E) :
    cubicRegModel g H M s - cubicRegModel g H M sStar =
      (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ +
        (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2) +
      (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖) := by
  have hg : g + H sStar = -((M / 2 * ‖sStar‖) • sStar) := by
    rw [cubicModelGrad_def] at hgrad
    exact eq_neg_of_add_eq_zero_left hgrad
  have hquad : ⟪H s, s⟫_ℝ - ⟪H sStar, sStar⟫_ℝ =
      2 * ⟪H sStar, s - sStar⟫_ℝ + ⟪H (s - sStar), s - sStar⟫_ℝ := by
    have hs : s = sStar + (s - sStar) := by abel
    have hsym : ⟪H (s - sStar), sStar⟫_ℝ = ⟪H sStar, s - sStar⟫_ℝ :=
      (hH (s - sStar) sStar).trans (real_inner_comm (H sStar) (s - sStar))
    conv_lhs => rw [hs, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  have hlin : ⟪g + H sStar, s - sStar⟫_ℝ =
      -(M / 2 * ‖sStar‖) * (⟪sStar, s⟫_ℝ - ‖sStar‖ ^ 2) := by
    rw [hg, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm_sub : ‖s - sStar‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪sStar, s⟫_ℝ + ‖sStar‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_diff : ⟪sStar, s⟫_ℝ - ‖sStar‖ ^ 2 =
      (1 / 2) * (‖s‖ ^ 2 - ‖sStar‖ ^ 2 - ‖s - sStar‖ ^ 2) := by
    linarith
  rw [hinner_diff] at hlin
  have hdiff_lin : ⟪g, s⟫_ℝ - ⟪g, sStar⟫_ℝ = ⟪g, s - sStar⟫_ℝ := (inner_sub_right g s sStar).symm
  have hadd_inner : ⟪g, s - sStar⟫_ℝ + ⟪H sStar, s - sStar⟫_ℝ = ⟪g + H sStar, s - sStar⟫_ℝ :=
    (inner_add_left g (H sStar) (s - sStar)).symm
  have hcubic_id :
      -(M / 2 * ‖sStar‖) * ((1 / 2) * (‖s‖ ^ 2 - ‖sStar‖ ^ 2 - ‖s - sStar‖ ^ 2)) +
          (M / 6) * (‖s‖ ^ 3 - ‖sStar‖ ^ 3) =
        (1 / 2) * ((M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2) +
          (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖) := by
    ring
  rw [cubicRegModel_def, cubicRegModel_def]
  linarith [hquad, hlin, hdiff_lin, hadd_inner, hcubic_id]

/-- Exact suboptimality identity (Nesterov–Polyak) at any global minimizer `sStar` of
`cubicRegModel g H M` when `H` is symmetric: for every `s : E`,
`m(s) - m(sStar) = (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2)`
`+ (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖)`. -/
theorem cubicModel_sub_min_eq {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} {sStar : E}
    (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar) (s : E) :
    cubicRegModel g H M s - cubicRegModel g H M sStar =
      (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ +
        (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2) +
      (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖) :=
  cubicModel_sub_eq_of_cubicModelGrad_eq_zero hH (cubicModelGrad_eq_zero_of_isMinOn hH hmin) s

/-- Second-order necessary optimality condition (Nesterov–Polyak): at any global minimizer `sStar`
of `cubicRegModel g H M` (with symmetric `H`), the shifted Hessian `H + (M / 2 * ‖sStar‖) • I` is
positive semidefinite, i.e., `0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2` for all `v : E`. -/
theorem inner_hess_add_half_mul_norm_nonneg_of_isMinOn {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} {sStar : E}
    (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar) (v : E) :
    0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2 := by
  have hgrad := cubicModelGrad_eq_zero_of_isMinOn hH hmin
  by_cases hs0 : sStar = 0
  · subst hs0
    have hg0 : g = 0 := by simpa using hgrad
    simp only [norm_zero, mul_zero, zero_mul, add_zero]
    have hseq : ∀ n : ℕ, 0 ≤ ⟪H v, v⟫_ℝ + (M / 3) * ‖v‖ ^ 3 * (1 / ((n : ℝ) + 1)) := by
      intro n
      have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle : cubicRegModel g H M 0 ≤ cubicRegModel g H M ((1 / ((n : ℝ) + 1)) • v) :=
        hmin (Set.mem_univ _)
      rw [cubicRegModel_zero, cubicModel_smul, hg0, inner_zero_left, mul_zero, zero_add,
        abs_of_pos ht_pos] at hle
      have hfactor :
          ((1 / ((n : ℝ) + 1)) ^ 2 / 2) *
              (⟪H v, v⟫_ℝ + (M / 3) * ‖v‖ ^ 3 * (1 / ((n : ℝ) + 1))) =
            ((1 / ((n : ℝ) + 1)) ^ 2 / 2) * ⟪H v, v⟫_ℝ +
              (M / 6) * (1 / ((n : ℝ) + 1)) ^ 3 * ‖v‖ ^ 3 := by
        ring
      have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 / 2 := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hpos
    have htend :
        Tendsto (fun n : ℕ ↦ ⟪H v, v⟫_ℝ + (M / 3) * ‖v‖ ^ 3 * (1 / ((n : ℝ) + 1)))
          atTop (𝓝 (⟪H v, v⟫_ℝ + (M / 3) * ‖v‖ ^ 3 * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa using ge_of_tendsto htend (Eventually.of_forall hseq)
  · have hnonorth : ∀ w : E, ⟪w, sStar⟫_ℝ ≠ 0 →
        0 ≤ ⟪H w, w⟫_ℝ + (M / 2 * ‖sStar‖) * ‖w‖ ^ 2 := by
      intro w hws
      have hw0 : w ≠ 0 := by
        intro hw
        exact hws (by simp [hw])
      have hwnorm_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
      let t : ℝ := -2 * ⟪w, sStar⟫_ℝ / ‖w‖ ^ 2
      have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hws) hwnorm_ne
      let s : E := sStar + t • w
      have hnorm_eq : ‖s‖ = ‖sStar‖ := by
        have hsq : ‖s‖ ^ 2 = ‖sStar‖ ^ 2 := by
          simp only [s, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]
          rw [real_inner_comm w sStar]
          have ht_id : t * ‖w‖ ^ 2 = -2 * ⟪w, sStar⟫_ℝ := div_mul_cancel₀ _ hwnorm_ne
          linear_combination t * ht_id
        nlinarith [norm_nonneg s, norm_nonneg sStar]
      have hsub_nonneg : 0 ≤ cubicRegModel g H M s - cubicRegModel g H M sStar :=
        sub_nonneg.mpr (hmin (Set.mem_univ s))
      have hid := cubicModel_sub_min_eq hH hmin s
      have hs_sub : s - sStar = t • w := by simp [s]
      rw [hnorm_eq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero,
        hs_sub, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hid
      have hfactor :
          (t ^ 2 / 2) * (⟪H w, w⟫_ℝ + (M / 2 * ‖sStar‖) * ‖w‖ ^ 2) =
            cubicRegModel g H M s - cubicRegModel g H M sStar := by
        linarith
      have ht2_pos : 0 < t ^ 2 / 2 := by positivity
      exact nonneg_of_mul_nonneg_right (by linarith) ht2_pos
    by_cases hv : ⟪v, sStar⟫_ℝ ≠ 0
    · exact hnonorth v hv
    · push Not at hv
      let w : ℕ → E := fun n ↦ v + (1 / ((n : ℝ) + 1)) • sStar
      have hseq : ∀ n : ℕ, 0 ≤ ⟪H (w n), w n⟫_ℝ + (M / 2 * ‖sStar‖) * ‖w n‖ ^ 2 := by
        intro n
        apply hnonorth (w n)
        have hs_pos : 0 < ‖sStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0)
        have hpos : 0 < (1 / ((n : ℝ) + 1)) * ‖sStar‖ ^ 2 := by positivity
        have hinner : ⟪w n, sStar⟫_ℝ = (1 / ((n : ℝ) + 1)) * ‖sStar‖ ^ 2 := by
          simp [w, inner_add_left, hv, real_inner_smul_left]
        linarith
      have hw_tendsto : Tendsto w atTop (𝓝 v) := by
        have h := (tendsto_const_nhds (x := v)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const sStar)
        simpa [w] using h
      have hcont : Continuous (fun u : E ↦ ⟪H u, u⟫_ℝ + (M / 2 * ‖sStar‖) * ‖u‖ ^ 2) :=
        (H.continuous.inner continuous_id).add
          (continuous_const.mul (continuous_norm.pow 2))
      exact ge_of_tendsto ((hcont.tendsto v).comp hw_tendsto) (Eventually.of_forall hseq)

/-- Full Nesterov–Polyak necessary and sufficient global optimality characterization: for symmetric
`H` and `0 ≤ M`, `sStar` is a global minimizer of `cubicRegModel g H M` on `Set.univ` if and only if
`cubicModelGrad g H M sStar = 0` and `0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2` for all
`v : E`. -/
theorem isMinOn_cubicModel_iff {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} (hM : 0 ≤ M) {sStar : E} :
    IsMinOn (cubicRegModel g H M) Set.univ sStar ↔
      cubicModelGrad g H M sStar = 0 ∧
        ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2 := by
  constructor
  · intro hmin
    exact ⟨cubicModelGrad_eq_zero_of_isMinOn hH hmin,
      inner_hess_add_half_mul_norm_nonneg_of_isMinOn hH hmin⟩
  · rintro ⟨hgrad, hpsd⟩ s _
    have hid := cubicModel_sub_eq_of_cubicModelGrad_eq_zero hH hgrad s
    have h1 : 0 ≤ (1 / 2 : ℝ) *
        (⟪H (s - sStar), s - sStar⟫_ℝ + (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2) :=
      mul_nonneg (by norm_num) (hpsd (s - sStar))
    have h2 : 0 ≤ (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖) := by
      have ha : 0 ≤ M / 12 := by linarith
      have hb : 0 ≤ (‖sStar‖ - ‖s‖) ^ 2 := sq_nonneg _
      have hc : 0 ≤ ‖sStar‖ + 2 * ‖s‖ := by linarith [norm_nonneg sStar, norm_nonneg s]
      positivity
    change cubicRegModel g H M sStar ≤ cubicRegModel g H M s
    linarith

/-- Model decrease bound (Nesterov–Polyak): at any global minimizer `sStar` of `cubicRegModel g H M`
(with symmetric `H`), `cubicRegModel g H M sStar ≤ -(M / 12) * ‖sStar‖ ^ 3`. -/
theorem cubicModel_le_neg_div_twelve_of_isMinOn {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} {sStar : E}
    (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar) :
    cubicRegModel g H M sStar ≤ -(M / 12) * ‖sStar‖ ^ 3 := by
  have hid := cubicModel_sub_min_eq hH hmin 0
  have hpsd := inner_hess_add_half_mul_norm_nonneg_of_isMinOn hH hmin (-sStar)
  rw [cubicRegModel_zero, zero_sub, zero_sub, norm_zero, sub_zero, mul_zero, add_zero] at hid
  linarith

/-- Explicit step-norm upper bound at any global minimizer `sStar` of `cubicRegModel g H M` for
symmetric `H` and `0 < M`:
`‖sStar‖ ≤ ‖H‖ / M + √((‖H‖ / M) ^ 2 + 2 * ‖g‖ / M)`. -/
theorem norm_isMinOn_cubicModel_le {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {M : ℝ} (hM : 0 < M) {sStar : E}
    (hmin : IsMinOn (cubicRegModel g H M) Set.univ sStar) :
    ‖sStar‖ ≤ ‖H‖ / M + Real.sqrt ((‖H‖ / M) ^ 2 + 2 * ‖g‖ / M) := by
  have hgrad := cubicModelGrad_eq_zero_of_isMinOn hH hmin
  rw [cubicModelGrad_def] at hgrad
  have heq : (M / 2 * ‖sStar‖) • sStar = -(g + H sStar) := eq_neg_of_add_eq_zero_right hgrad
  have hnorm : (M / 2) * ‖sStar‖ ^ 2 ≤ ‖g‖ + ‖H‖ * ‖sStar‖ := by
    have hlhs : ‖(M / 2 * ‖sStar‖) • sStar‖ = (M / 2) * ‖sStar‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    calc
      (M / 2) * ‖sStar‖ ^ 2 = ‖-(g + H sStar)‖ := by rw [← hlhs, heq]
      _ = ‖g + H sStar‖ := norm_neg _
      _ ≤ ‖g‖ + ‖H sStar‖ := norm_add_le _ _
      _ ≤ ‖g‖ + ‖H‖ * ‖sStar‖ := by gcongr; exact H.le_opNorm sStar
  have hquad : (‖sStar‖ - ‖H‖ / M) ^ 2 ≤ (‖H‖ / M) ^ 2 + 2 * ‖g‖ / M := by
    have hdiv : ‖sStar‖ ^ 2 ≤ (2 * ‖H‖ / M) * ‖sStar‖ + 2 * ‖g‖ / M := by
      have hM_ne : M ≠ 0 := ne_of_gt hM
      have hmul : M * ‖sStar‖ ^ 2 ≤ 2 * ‖H‖ * ‖sStar‖ + 2 * ‖g‖ := by linarith
      have hle := div_le_div_of_nonneg_right hmul (le_of_lt hM)
      have h1 : M * ‖sStar‖ ^ 2 / M = ‖sStar‖ ^ 2 := mul_div_cancel_left₀ _ hM_ne
      have h2 : (2 * ‖H‖ * ‖sStar‖ + 2 * ‖g‖) / M = (2 * ‖H‖ / M) * ‖sStar‖ + 2 * ‖g‖ / M := by
        field_simp [hM_ne]
      linarith
    linarith [show (‖sStar‖ - ‖H‖ / M) ^ 2 =
      ‖sStar‖ ^ 2 - (2 * ‖H‖ / M) * ‖sStar‖ + (‖H‖ / M) ^ 2 by ring]
  have hsqrt : ‖sStar‖ - ‖H‖ / M ≤ Real.sqrt ((‖H‖ / M) ^ 2 + 2 * ‖g‖ / M) :=
    calc
      ‖sStar‖ - ‖H‖ / M ≤ |‖sStar‖ - ‖H‖ / M| := le_abs_self _
      _ = Real.sqrt ((‖sStar‖ - ‖H‖ / M) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((‖H‖ / M) ^ 2 + 2 * ‖g‖ / M) := Real.sqrt_le_sqrt hquad
  linarith

end Optimality

/-! ### Cubic Partial-Sum Inequality (Doikov–Chayti–Jaggi) -/

section CubicPartialSum

/-- Elementary power-mean inequality for cubes: for nonnegative values on a finite set `s`,
`(∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, f i ^ 3`. -/
private lemma pow_three_sum_le_card_sq_mul_sum_pow_three {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have iht := ih ht
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Finset.card_insert_of_notMem hat,
      Nat.cast_add, Nat.cast_one]
    set S : ℝ := ∑ i ∈ t, f i
    set Q : ℝ := ∑ i ∈ t, f i ^ 3
    set k : ℝ := (t.card : ℝ)
    have hS : 0 ≤ S := Finset.sum_nonneg ht
    by_cases hk : t.card = 0
    · have ht_empty : t = ∅ := Finset.card_eq_zero.mp hk
      simp [S, Q, k, ht_empty]
    · have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hdiff :
          (k + 1) ^ 2 * (S ^ 3 + k ^ 2 * f a ^ 3) - k ^ 2 * (f a + S) ^ 3 =
            (S - k * f a) ^ 2 * ((2 * k + 1) * S + (k ^ 2 + 2 * k) * f a) := by
        ring
      have hnonneg :
          0 ≤ (S - k * f a) ^ 2 * ((2 * k + 1) * S + (k ^ 2 + 2 * k) * f a) := by
        positivity
      have hstep1 : k ^ 2 * (f a + S) ^ 3 ≤ (k + 1) ^ 2 * (S ^ 3 + k ^ 2 * f a ^ 3) := by
        linarith
      have hstep2 :
          (k + 1) ^ 2 * (S ^ 3 + k ^ 2 * f a ^ 3) ≤
            k ^ 2 * ((k + 1) ^ 2 * (f a ^ 3 + Q)) := by
        have hinner : S ^ 3 + k ^ 2 * f a ^ 3 ≤ k ^ 2 * (f a ^ 3 + Q) := by linarith
        calc
          (k + 1) ^ 2 * (S ^ 3 + k ^ 2 * f a ^ 3)
              ≤ (k + 1) ^ 2 * (k ^ 2 * (f a ^ 3 + Q)) :=
                mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
          _ = k ^ 2 * ((k + 1) ^ 2 * (f a ^ 3 + Q)) := by ring
      exact le_of_mul_le_mul_left (hstep1.trans hstep2) (sq_pos_of_pos hk_pos)

/-- Closed-form sum of squares bound: `∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3`. -/
private lemma sum_range_sq_le_cube_div_three (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
  have hformula :
      ∀ n : ℕ, 6 * ∑ t ∈ Finset.range n, (t : ℝ) ^ 2 =
        (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have hdiff :
      6 * ((m : ℝ) ^ 3 / 3 - ∑ t ∈ Finset.range m, (t : ℝ) ^ 2) =
        (m : ℝ) * (3 * (m : ℝ) - 1) := by
    linarith [hformula m]
  have hnonneg : 0 ≤ (m : ℝ) * (3 * (m : ℝ) - 1) := by
    cases m with
    | zero => simp
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
  linarith

/-- Cubic partial-sum inequality (Doikov–Chayti–Jaggi, `1`-indexed form): for any nonnegative
sequence `r : ℕ → ℝ` and any `m : ℕ`, the sum over `1 ≤ t < m` of `(∑_{i=1}^t r i) ^ 3` is at most
`((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.Ico 1 m, r t ^ 3`. -/
theorem sum_cube_partial_sum_le {r : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t) (m : ℕ) :
    ∑ t ∈ Finset.Ico 1 m, (∑ i ∈ Finset.Ico 1 (t + 1), r i) ^ 3 ≤
      ((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.Ico 1 m, r t ^ 3 := by
  have hterm : ∀ t ∈ Finset.Ico 1 m,
      (∑ i ∈ Finset.Ico 1 (t + 1), r i) ^ 3 ≤
        (t : ℝ) ^ 2 * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 := by
    intro t ht
    have hcard : (Finset.Ico 1 (t + 1)).card = t := by simp
    have hpow := pow_three_sum_le_card_sq_mul_sum_pow_three (Finset.Ico 1 (t + 1))
      (fun i _ ↦ hr i)
    rw [hcard] at hpow
    have hsub : Finset.Ico 1 (t + 1) ⊆ Finset.Ico 1 m :=
      Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2)
    have hmono : ∑ i ∈ Finset.Ico 1 (t + 1), r i ^ 3 ≤ ∑ i ∈ Finset.Ico 1 m, r i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ pow_nonneg (hr i) 3)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
  have hsum_sq : ∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
    have hsub : Finset.Ico 1 m ⊆ Finset.range m := fun t ht ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ ↦ sq_nonneg (t : ℝ))).trans
      (sum_range_sq_le_cube_div_three m)
  have htotal_nonneg : 0 ≤ ∑ t ∈ Finset.Ico 1 m, r t ^ 3 :=
    Finset.sum_nonneg (fun t _ ↦ pow_nonneg (hr t) 3)
  calc
    ∑ t ∈ Finset.Ico 1 m, (∑ i ∈ Finset.Ico 1 (t + 1), r i) ^ 3
        ≤ ∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2 * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 :=
          Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2) * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 := by
          rw [Finset.sum_mul]
    _ ≤ ((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.Ico 1 m, r t ^ 3 :=
          mul_le_mul_of_nonneg_right hsum_sq htotal_nonneg

/-- Cubic partial-sum inequality (`0`-indexed `Finset.range` form): for any nonnegative sequence
`r : ℕ → ℝ` and any `m : ℕ`, the sum over `t < m` of `(∑_{i < t} r i) ^ 3` is at most
`((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.range m, r t ^ 3`. -/
theorem sum_cube_range_partial_sum_le {r : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t) (m : ℕ) :
    ∑ t ∈ Finset.range m, (∑ i ∈ Finset.range t, r i) ^ 3 ≤
      ((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.range m, r t ^ 3 := by
  have hterm : ∀ t ∈ Finset.range m,
      (∑ i ∈ Finset.range t, r i) ^ 3 ≤
        (t : ℝ) ^ 2 * ∑ i ∈ Finset.range m, r i ^ 3 := by
    intro t ht
    have hpow := pow_three_sum_le_card_sq_mul_sum_pow_three (Finset.range t) (fun i _ ↦ hr i)
    rw [Finset.card_range] at hpow
    have hsub : Finset.range t ⊆ Finset.range m :=
      Finset.range_mono (le_of_lt (Finset.mem_range.mp ht))
    have hmono : ∑ i ∈ Finset.range t, r i ^ 3 ≤ ∑ i ∈ Finset.range m, r i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ pow_nonneg (hr i) 3)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
  have htotal_nonneg : 0 ≤ ∑ t ∈ Finset.range m, r t ^ 3 :=
    Finset.sum_nonneg (fun t _ ↦ pow_nonneg (hr t) 3)
  calc
    ∑ t ∈ Finset.range m, (∑ i ∈ Finset.range t, r i) ^ 3
        ≤ ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 * ∑ i ∈ Finset.range m, r i ^ 3 :=
          Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range m, (t : ℝ) ^ 2) * ∑ i ∈ Finset.range m, r i ^ 3 := by
          rw [Finset.sum_mul]
    _ ≤ ((m : ℝ) ^ 3 / 3) * ∑ t ∈ Finset.range m, r t ^ 3 :=
          mul_le_mul_of_nonneg_right (sum_range_sq_le_cube_div_three m) htotal_nonneg

end CubicPartialSum

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: with indefinite diagonal Hessian
`H = diag(-1, 2)`, nonzero gradient `g = (-12, -28)`, and `M = 2`, the point `sStar = (3, 4)`
is a global minimizer of `cubicRegModel g H M` on `Set.univ` satisfying all three Nesterov–Polyak
optimality conditions and the exact suboptimality identity. -/
theorem exists_nontrivial_cubicModel_euclideanTwo_witness :
    ∃ (g sStar : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (M : ℝ),
      g ≠ 0 ∧ sStar ≠ 0 ∧ 0 < M ∧
      (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∃ u : EuclideanSpace ℝ (Fin 2), ⟪H u, u⟫_ℝ < 0) ∧
      (∃ w : EuclideanSpace ℝ (Fin 2), 0 < ⟪H w, w⟫_ℝ) ∧
      IsMinOn (cubicRegModel g H M) Set.univ sStar ∧
      cubicModelGrad g H M sStar = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        0 ≤ ⟪H v, v⟫_ℝ + (M / 2 * ‖sStar‖) * ‖v‖ ^ 2) ∧
      cubicRegModel g H M sStar ≤ -(M / 12) * ‖sStar‖ ^ 3 ∧
      ∀ s : EuclideanSpace ℝ (Fin 2),
        cubicRegModel g H M s - cubicRegModel g H M sStar =
          (1 / 2) * (⟪H (s - sStar), s - sStar⟫_ℝ +
            (M / 2 * ‖sStar‖) * ‖s - sStar‖ ^ 2) +
          (M / 12) * (‖sStar‖ - ‖s‖) ^ 2 * (‖sStar‖ + 2 * ‖s‖) := by
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-12 : ℝ), -28]
  let sStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
  let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![-(v 0), 2 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          ring }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Hlin.toContinuousLinearMap
  have hH_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      H v = WithLp.toLp 2 ![-(v 0), 2 * v 1] := fun _ ↦ rfl
  have hH_sym : (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
    intro u v
    simp only [ContinuousLinearMap.coe_coe, hH_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnorm_sStar : ‖sStar‖ = 5 := by
    have hsq : ‖sStar‖ ^ 2 = 25 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      norm_num [sStar]
    nlinarith [norm_nonneg sStar]
  have hgrad : cubicModelGrad g H 2 sStar = 0 := by
    rw [cubicModelGrad_def, hnorm_sStar]
    ext i
    fin_cases i <;> norm_num [g, sStar, hH_apply]
  have hpsd : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪H v, v⟫_ℝ + ((2 : ℝ) / 2 * ‖sStar‖) * ‖v‖ ^ 2 := by
    intro v
    rw [hnorm_sStar, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hH_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmin : IsMinOn (cubicRegModel g H 2) Set.univ sStar :=
    (isMinOn_cubicModel_iff hH_sym (by norm_num)).mpr ⟨hgrad, hpsd⟩
  refine ⟨g, sStar, H, 2, ?_, ?_, by norm_num, hH_sym, ?_, ?_, hmin, hgrad, hpsd,
    cubicModel_le_neg_div_twelve_of_isMinOn hH_sym hmin,
    cubicModel_sub_min_eq hH_sym hmin⟩
  · intro hg0
    have h0 : g 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg0
    norm_num [g] at h0
  · intro hs0
    have h0 : sStar 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs0
    norm_num [sStar] at h0
  · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ?_⟩
    simp only [hH_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ?_⟩
    simp only [hH_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Sharpness witness for the `-(M / 12) * ‖sStar‖ ^ 3` decrease bound: on `ℝ` with `g = 0`,
`H = -id`, and `M = 2`, the minimizer `sStar = 1` attains exact equality
`cubicRegModel 0 (-id) 2 1 = -(1 / 6) = -(2 / 12) * ‖(1 : ℝ)‖ ^ 3`. -/
theorem cubicModel_sharp_neg_div_twelve_witness :
    IsMinOn (cubicRegModel (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) 2) Set.univ (1 : ℝ) ∧
    cubicRegModel (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) 2 1 = -(1 / 6 : ℝ) ∧
    cubicRegModel (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) 2 1 =
      -((2 : ℝ) / 12) * ‖(1 : ℝ)‖ ^ 3 := by
  have hH_sym : ((-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).IsSymmetric := by
    intro u v
    simp [mul_comm]
  have hmin : IsMinOn (cubicRegModel (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) 2) Set.univ (1 : ℝ) := by
    rw [isMinOn_cubicModel_iff hH_sym (by norm_num)]
    refine ⟨?_, ?_⟩
    · rw [cubicModelGrad_def]
      norm_num
    · intro v
      simp only [neg_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
        norm_one, Real.norm_eq_abs, sq_abs]
      linarith
  have hval : cubicRegModel (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) 2 1 = -(1 / 6 : ℝ) := by
    rw [cubicRegModel_def]
    simp only [neg_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      norm_one]
    norm_num
  refine ⟨hmin, hval, ?_⟩
  rw [hval]
  norm_num

/-- Concrete numerical witness for `sum_cube_partial_sum_le` at `m = 3` and constant sequence
`r t = 1`, where the left-hand side is `9` and the right-hand side is `18`. -/
theorem sum_cube_partial_sum_concrete_witness :
    (∑ t ∈ Finset.Ico 1 3, (∑ _ ∈ Finset.Ico 1 (t + 1), (1 : ℝ)) ^ 3) = 9 ∧
    ((3 : ℝ) ^ 3 / 3) * (∑ _ ∈ Finset.Ico 1 3, (1 : ℝ) ^ 3) = 18 ∧
    (∑ t ∈ Finset.Ico 1 3, (∑ _ ∈ Finset.Ico 1 (t + 1), (1 : ℝ)) ^ 3) ≤
      ((3 : ℝ) ^ 3 / 3) * (∑ _ ∈ Finset.Ico 1 3, (1 : ℝ) ^ 3) := by
  have hlhs : (∑ t ∈ Finset.Ico 1 3, (∑ _ ∈ Finset.Ico 1 (t + 1), (1 : ℝ)) ^ 3) = 9 := by
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    have h12 : Finset.Ico 1 2 = {1} := by decide
    rw [hIco]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, h12, hIco]
    norm_num
  have hrhs : ((3 : ℝ) ^ 3 / 3) * (∑ _ ∈ Finset.Ico 1 3, (1 : ℝ) ^ 3) = 18 := by
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco]
    norm_num
  exact ⟨hlhs, hrhs, sum_cube_partial_sum_le (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) 3⟩

end Witnesses

end Optimization
