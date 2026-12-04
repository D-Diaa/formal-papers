/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.SingularDampedFlow
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lyapunov Phase Transition at `r = 3`, Power-Convexity Cure, and Sharpness of Constant `2`

This module develops the smooth continuous-time Lyapunov convergence theory of the singular damped
second-order gradient equation `X''(t) + (r / t) • X'(t) + ∇f(X(t)) = 0` on real inner product
spaces, the fractional-power convexity cure in the low-friction regime `1 < r < 3`, and the
sharpness of the optimal numerator `2` at `r = 3`:

1. **Damped Lyapunov energy and high-friction rates (`r ≥ 3`)**: for
   `dampedLyapunovEnergy r f xStar X X' t =
   2 * t^2 / (r - 1) * (f(X(t)) - f(xStar)) + (r - 1) * ‖X(t) + (t / (r - 1)) • X'(t) - xStar‖^2`,
   we establish the exact derivative identity
   `E'(t) = 4 * t / (r - 1) * (f(X(t)) - f(xStar)) - 2 * t * ⟪X(t) - xStar, g(X(t))⟫`,
   monotonicity for `r ≥ 3`, the `O(1 / t^2)` objective bound
   `f(X(t)) - f(xStar) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * t^2)` (giving `2 * ‖x₀ - xStar‖^2 / t^2`
   at `r = 3`), anchor boundedness `‖dampedAnchor r xStar X X' t‖^2 ≤ ‖x₀ - xStar‖^2`, and for
   `r > 3` global Lebesgue integrability and the weighted integral bound
   `∫ t in Ioi 0, t * (f(X(t)) - f(xStar)) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * (r - 3))`.
2. **First-order gradient-flow comparison and power-convexity rate (`1 < r < 3`)**: we record the
   `O(1 / (2 t))` Lyapunov bound for `X'(t) + ∇f(X(t)) = 0`, and prove that when `1 < r` and
   `x ↦ (f x - f xStar)^((r - 1) / 2)` is convex, `dampedLyapunovEnergy` remains nonincreasing and
   recovers `f(X(t)) - f(xStar) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * t^2)`.
3. **Sharpness of the constant `2` at `r = 3`**: we prove that no differentiable function on `ℝ`
   agreeing with `x ↦ x` on `[0, ∞)` can attain a global minimum at `0`, construct the smooth
   `L`-Lipschitz-gradient ramp family `smoothedRampObj L` with global minimum `-1 / (2 * L)` at
   `xStar = -1 / L`, identify the exact trajectory `x₀ - t^2 / 8` on `[0, 2 * √(2 * x₀)]`, and prove
   that for every `L > 0` and every `C < 2`, no bound `C * (x₀ - xStar)^2 / t^2` holds globally.

## Main declarations

- `Optimization.dampedAnchor`, `Optimization.dampedLyapunovEnergy`,
  `Optimization.hasDerivAt_dampedLyapunovEnergy`.
- `Optimization.sub_min_le_of_three_le`, `Optimization.sub_min_le_two_div_sq_of_three`,
  `Optimization.integrableOn_mul_sub_min_of_three_lt`,
  `Optimization.setIntegral_mul_sub_min_le_of_three_lt`.
- `Optimization.gradientFlowEnergy`, `Optimization.sub_min_le_of_gradient_flow`,
  `Optimization.star_ineq_of_rpow_convex`, `Optimization.sub_min_le_of_rpow_convex`,
  `Optimization.smoothedRampObj`, `Optimization.sharpness_two_singularDampedFlow`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### 1. Damped Lyapunov Energy, `r ≥ 3` Phase Transition, and Power-Convexity Cure -/

section EnergyDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Anchor curve `X(t) + (t / (r - 1)) • X'(t) - xStar` appearing in the continuous-time damped
Lyapunov functional. -/
def dampedAnchor (r : ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) : H :=
  X t + (t / (r - 1)) • X' t - xStar

/-- Defining formula for `Optimization.dampedAnchor`. -/
theorem dampedAnchor_def (r : ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) :
    dampedAnchor r xStar X X' t = X t + (t / (r - 1)) • X' t - xStar := rfl

/-- Initial value `dampedAnchor r xStar X X' 0 = X 0 - xStar`. -/
@[simp]
theorem dampedAnchor_zero (r : ℝ) (xStar : H) (X X' : ℝ → H) :
    dampedAnchor r xStar X X' 0 = X 0 - xStar := by
  simp [dampedAnchor]

/-- Continuous-time Lyapunov energy
`E(t) = 2 * t^2 / (r - 1) * (f(X(t)) - f(xStar)) + (r - 1) * ‖dampedAnchor r xStar X X' t‖^2`. -/
def dampedLyapunovEnergy (r : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) : ℝ :=
  2 * t ^ 2 / (r - 1) * (f (X t) - f xStar) + (r - 1) * ‖dampedAnchor r xStar X X' t‖ ^ 2

/-- Defining formula for `Optimization.dampedLyapunovEnergy`. -/
theorem dampedLyapunovEnergy_def (r : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) :
    dampedLyapunovEnergy r f xStar X X' t =
      2 * t ^ 2 / (r - 1) * (f (X t) - f xStar) +
        (r - 1) * ‖dampedAnchor r xStar X X' t‖ ^ 2 := rfl

/-- Initial energy `dampedLyapunovEnergy r f xStar X X' 0 = (r - 1) * ‖X 0 - xStar‖^2`. -/
@[simp]
theorem dampedLyapunovEnergy_zero (r : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) :
    dampedLyapunovEnergy r f xStar X X' 0 = (r - 1) * ‖X 0 - xStar‖ ^ 2 := by
  simp [dampedLyapunovEnergy]

/-- Pointwise time derivative of `dampedAnchor` along a solution of
`X''(t) + (r / t) • X'(t) + g(X(t)) = 0` (`t ≠ 0`, `r ≠ 1`):
`d/dt (dampedAnchor r xStar X X' t) = -(t / (r - 1)) • g(X(t))`. -/
theorem hasDerivAt_dampedAnchor {r t : ℝ} (hr : r ≠ 1) (ht : t ≠ 0) {g : H → H}
    {xStar : H} {X X' : ℝ → H} (hX : HasDerivAt X (X' t) t)
    (hX' : HasDerivAt X' (-(r / t) • X' t - g (X t)) t) :
    HasDerivAt (dampedAnchor r xStar X X') (-(t / (r - 1)) • g (X t)) t := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (r - 1)) (1 / (r - 1)) t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const (r - 1)
  have hsmul := hlin.smul hX'
  refine ((hX.add hsmul).sub_const xStar).congr_deriv ?_
  have hc1 : (1 : ℝ) + 1 / (r - 1) = r / (r - 1) := by field_simp [hr1]; ring
  have hc2 : t / (r - 1) * -(r / t) = -(r / (r - 1)) := by field_simp [hr1, ht]
  have hsum_x : X' t + (1 / (r - 1)) • X' t = (r / (r - 1)) • X' t := by
    rw [← hc1, add_smul, one_smul]
  rw [smul_sub, smul_smul, hc2, neg_smul, neg_smul]
  exact (by abel :
    X' t + (-((r / (r - 1)) • X' t) - (t / (r - 1)) • g (X t) + (1 / (r - 1)) • X' t) =
      (X' t + (1 / (r - 1)) • X' t) - (r / (r - 1)) • X' t - (t / (r - 1)) • g (X t)).trans
    (by rw [hsum_x, sub_self, zero_sub])

end EnergyDefs

section GradientFlowDef

variable {H : Type*} [NormedAddCommGroup H]

/-- First-order gradient-flow Lyapunov energy
`gradientFlowEnergy f xStar X t = t * (f(X(t)) - f(xStar)) + ‖X(t) - xStar‖^2 / 2`. -/
def gradientFlowEnergy (f : H → ℝ) (xStar : H) (X : ℝ → H) (t : ℝ) : ℝ :=
  t * (f (X t) - f xStar) + ‖X t - xStar‖ ^ 2 / 2

/-- Defining formula for `Optimization.gradientFlowEnergy`. -/
theorem gradientFlowEnergy_def (f : H → ℝ) (xStar : H) (X : ℝ → H) (t : ℝ) :
    gradientFlowEnergy f xStar X t = t * (f (X t) - f xStar) + ‖X t - xStar‖ ^ 2 / 2 := rfl

/-- Initial value `gradientFlowEnergy f xStar X 0 = ‖X 0 - xStar‖^2 / 2`. -/
@[simp]
theorem gradientFlowEnergy_zero (f : H → ℝ) (xStar : H) (X : ℝ → H) :
    gradientFlowEnergy f xStar X 0 = ‖X 0 - xStar‖ ^ 2 / 2 := by
  simp [gradientFlowEnergy]

end GradientFlowDef

section SmoothLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact time-derivative identity for `dampedLyapunovEnergy` (`t ≠ 0`, `r ≠ 1`):
`E'(t) = 4 * t / (r - 1) * (f(X(t)) - f(xStar)) - 2 * t * ⟪X(t) - xStar, g(X(t))⟫`. -/
theorem hasDerivAt_dampedLyapunovEnergy {r t : ℝ} (hr : r ≠ 1) (ht : t ≠ 0)
    {f : H → ℝ} {g : H → H} {xStar : H} {X X' : ℝ → H}
    (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : HasDerivAt X (X' t) t)
    (hX' : HasDerivAt X' (-(r / t) • X' t - g (X t)) t) :
    HasDerivAt (dampedLyapunovEnergy r f xStar X X')
      (4 * t / (r - 1) * (f (X t) - f xStar) - 2 * t * ⟪X t - xStar, g (X t)⟫) t := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  have ht2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 / (r - 1)) (4 * t / (r - 1)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ((hp.const_mul 2).div_const (r - 1)).congr_deriv (by ring)
  have hfX : HasDerivAt (fun s : ℝ ↦ f (X s) - f xStar) ⟪g (X t), X' t⟫ t := by
    simpa [Function.comp_def] using (hf.comp_hasDerivAt t hX).sub_const (f xStar)
  have hterm1 := ht2.mul hfX
  have hterm2 := ((hasDerivAt_dampedAnchor (xStar := xStar) hr ht hX hX').norm_sq).const_mul (r - 1)
  refine (hterm1.add hterm2).congr_deriv ?_
  dsimp [dampedAnchor]
  rw [neg_smul, inner_neg_right, real_inner_smul_right,
    show X t + (t / (r - 1)) • X' t - xStar = (X t - xStar) + (t / (r - 1)) • X' t by abel,
    inner_add_left, real_inner_smul_left, real_inner_comm (X' t) (g (X t))]
  field_simp [hr1]
  ring

/-- Continuity of `dampedLyapunovEnergy r f xStar X X'` on `[0, ∞)` along any
`IsSingularDampedGradSol`. -/
theorem continuousOn_dampedLyapunovEnergy {r : ℝ} {f : H → ℝ} (hf : Continuous f)
    {g : H → H} {x₀ xStar : H} {X X' : ℝ → H} (hsol : IsSingularDampedGradSol r g x₀ X X') :
    ContinuousOn (dampedLyapunovEnergy r f xStar X X') (Ici 0) := by
  have hanch : ContinuousOn (dampedAnchor r xStar X X') (Ici 0) :=
    (hsol.continuousOn_pos.add ((continuousOn_id.div_const (r - 1)).smul hsol.continuousOn_vel)
      ).sub continuousOn_const
  exact (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const (r - 1)).mul
    ((hf.comp_continuousOn hsol.continuousOn_pos).sub continuousOn_const)).add
    (continuousOn_const.mul (hanch.norm.pow 2))

/-- Monotonicity (`AntitoneOn`) of `dampedLyapunovEnergy` on `[0, ∞)` when `r > 1` and the
star-convex inequality `2 / (r - 1) * (f x - f xStar) ≤ ⟪x - xStar, g x⟫` holds along `X`. -/
theorem antitoneOn_dampedLyapunovEnergy_of_star_ineq {r : ℝ} (hr : 1 < r)
    {f : H → ℝ} {g : H → H} (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} {X X' : ℝ → H} (hsol : IsSingularDampedGradSol r g x₀ X X')
    (hineq : ∀ t > 0, 2 / (r - 1) * (f (X t) - f xStar) ≤ ⟪X t - xStar, g (X t)⟫) :
    AntitoneOn (dampedLyapunovEnergy r f xStar X X') (Ici 0) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  have hderiv : ∀ t > 0,
      HasDerivAt (dampedLyapunovEnergy r f xStar X X')
        (4 * t / (r - 1) * (f (X t) - f xStar) - 2 * t * ⟪X t - xStar, g (X t)⟫) t :=
    fun t ht ↦ hasDerivAt_dampedLyapunovEnergy hr.ne' ht.ne' (hf_diff (X t))
      (hsol.hasDerivAt_pos ht) (hsol.hasDerivAt_vel ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuousOn_dampedLyapunovEnergy hf_cont hsol) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hderiv t ht).deriv]
    have h1 := mul_le_mul_of_nonneg_left (hineq t ht) (mul_nonneg zero_le_two ht.le)
    linarith [show 2 * t * (2 / (r - 1) * (f (X t) - f xStar)) =
      4 * t / (r - 1) * (f (X t) - f xStar) by ring]

/-- Monotonicity (`AntitoneOn`) of `dampedLyapunovEnergy` on `[0, ∞)` for `r ≥ 3`, convex `f`,
and global minimizer `xStar`. -/
theorem antitoneOn_dampedLyapunovEnergy_of_three_le {r : ℝ} (hr : 3 ≤ r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') :
    AntitoneOn (dampedLyapunovEnergy r f xStar X X') (Ici 0) := by
  refine antitoneOn_dampedLyapunovEnergy_of_star_ineq (by linarith) hf_diff hsol fun t _ ↦ ?_
  have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff (X t)) xStar
  have hfgap : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (hmin (mem_univ (X t)))
  have hcoef : 2 / (r - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hcomm : ⟪g (X t), xStar - X t⟫ = -⟪X t - xStar, g (X t)⟫ := by
    rw [real_inner_comm, show xStar - X t = -(X t - xStar) by abel, inner_neg_left]
  calc 2 / (r - 1) * (f (X t) - f xStar)
      ≤ 1 * (f (X t) - f xStar) := mul_le_mul_of_nonneg_right hcoef hfgap
    _ ≤ ⟪X t - xStar, g (X t)⟫ := by linarith

/-- Energy upper bound `dampedLyapunovEnergy r f xStar X X' t ≤ (r - 1) * ‖x₀ - xStar‖^2` for
`r ≥ 3` and `t ≥ 0`. -/
theorem dampedLyapunovEnergy_le_init_of_three_le {r : ℝ} (hr : 3 ≤ r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    dampedLyapunovEnergy r f xStar X X' t ≤ (r - 1) * ‖x₀ - xStar‖ ^ 2 := by
  have hant := antitoneOn_dampedLyapunovEnergy_of_three_le hr hf_conv hf_diff hmin hsol
    (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simpa [hsol.init_pos] using hant

/-- Anchor norm bound `‖dampedAnchor r xStar X X' t‖^2 ≤ ‖x₀ - xStar‖^2` for `r ≥ 3` and `t ≥ 0`. -/
theorem norm_dampedAnchor_sq_le_of_three_le {r : ℝ} (hr : 3 ≤ r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 ≤ t) :
    ‖dampedAnchor r xStar X X' t‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
  have hE := dampedLyapunovEnergy_le_init_of_three_le hr hf_conv hf_diff hmin hsol ht
  rw [dampedLyapunovEnergy_def] at hE
  have hgap : 0 ≤ 2 * t ^ 2 / (r - 1) * (f (X t) - f xStar) :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (sub_nonneg.2 (hmin (mem_univ (X t))))
  exact le_of_mul_le_mul_left (by linarith) (by linarith : 0 < r - 1)

/-- High-friction `O(1 / t^2)` convergence bound (`r ≥ 3`): along any solution of
`X''(t) + (r / t) • X'(t) + ∇f(X(t)) = 0`, for every `t > 0`,
`f(X(t)) - f(xStar) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * t^2)`. -/
theorem sub_min_le_of_three_le {r : ℝ} (hr : 3 ≤ r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * t ^ 2) := by
  have hE := dampedLyapunovEnergy_le_init_of_three_le hr hf_conv hf_diff hmin hsol ht.le
  rw [dampedLyapunovEnergy_def] at hE
  have hanch_nn : 0 ≤ (r - 1) * ‖dampedAnchor r xStar X X' t‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h1 : 2 * t ^ 2 / (r - 1) * (f (X t) - f xStar) ≤ (r - 1) * ‖x₀ - xStar‖ ^ 2 := by
    linarith
  have hr1 : 0 < r - 1 := by linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left h1 hr1.le
  have hlhs : (r - 1) * (2 * t ^ 2 / (r - 1) * (f (X t) - f xStar)) =
      (f (X t) - f xStar) * (2 * t ^ 2) := by field_simp [hr1.ne']
  linarith

/-- Specialization of `sub_min_le_of_three_le` at the critical damping `r = 3`:
`f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2` for all `t > 0`. -/
theorem sub_min_le_two_div_sq_of_three {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol 3 g x₀ X X') {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / t ^ 2 := by
  refine (sub_min_le_of_three_le le_rfl hf_conv hf_diff hmin hsol ht).trans_eq ?_
  ring

/-- Canonical flow `singularDampedFlow 3 g x₀` satisfies
`f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2` for any convex `L`-smooth `f` (`t > 0`). -/
theorem sub_min_singularDampedFlow_three_le [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf_conv : ConvexOn ℝ univ f) (hsm : TauCeti.HasLipschitzGrad L f g)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {t : ℝ} (ht : 0 < t) :
    f (singularDampedFlow 3 g x₀ t) - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / t ^ 2 :=
  sub_min_le_two_div_sq_of_three hf_conv hsm.hasFDerivAt hmin
    (isSingularDampedGradSol_singularDampedFlow (by norm_num) hsm.nonneg hsm.lipschitz x₀) ht

/-- Finite-horizon weighted integral bound for `r > 3`: for every `T ≥ 0`,
`∫ t in 0..T, t * (f(X(t)) - f(xStar)) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * (r - 3))`. -/
theorem intervalIntegral_mul_sub_min_le_of_three_lt {r : ℝ} (hr : 3 < r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, t * (f (X t) - f xStar)) ≤
      (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * (r - 3)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp only [intervalIntegral.integral_same]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  · have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
    let E := dampedLyapunovEnergy r f xStar X X'
    let D : ℝ → ℝ := fun t ↦
      4 * t / (r - 1) * (f (X t) - f xStar) - 2 * t * ⟪X t - xStar, g (X t)⟫
    let c : ℝ := 2 * (r - 3) / (r - 1)
    let φ : ℝ → ℝ := fun s ↦ max s 0 * (f (X (max s 0)) - f xStar)
    have hφ_cont : Continuous φ :=
      (continuous_id.max continuous_const).mul
        ((hf_cont.comp (hsol.continuousOn_pos.comp_continuous
          (continuous_id.max continuous_const) fun s ↦ le_max_right s 0)).sub continuous_const)
    let Φ : ℝ → ℝ := fun t ↦ E t + c * ∫ s in (0 : ℝ)..t, φ s
    have hΦ_cont : ContinuousOn Φ (Ici 0) :=
      (continuousOn_dampedLyapunovEnergy hf_cont hsol).add
        (continuous_const.mul (Differentiable.continuous fun w ↦
          ((hφ_cont.integral_hasStrictDerivAt 0 w).hasDerivAt.differentiableAt))).continuousOn
    have hΦ_deriv : ∀ t > 0, HasDerivAt Φ (D t + c * (t * (f (X t) - f xStar))) t := fun t ht ↦ by
      have hdE := hasDerivAt_dampedLyapunovEnergy (xStar := xStar) (by linarith : r ≠ 1) ht.ne'
        (hf_diff (X t)) (hsol.hasDerivAt_pos ht) (hsol.hasDerivAt_vel ht)
      have hdI : HasDerivAt (fun w ↦ c * ∫ s in (0 : ℝ)..w, φ s) (c * φ t) t :=
        ((hφ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul c
      refine (hdE.add hdI).congr_deriv ?_
      simp only [D, φ, max_eq_left ht.le]
    have hΦ_ant : AntitoneOn Φ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hΦ_cont ?_ ?_
      · rw [interior_Ici]
        exact fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hΦ_deriv t ht).deriv]
        have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff (X t)) xStar
        have hcomm : ⟪g (X t), xStar - X t⟫ = -⟪X t - xStar, g (X t)⟫ := by
          rw [real_inner_comm, show xStar - X t = -(X t - xStar) by abel, inner_neg_left]
        have hin : f (X t) - f xStar ≤ ⟪X t - xStar, g (X t)⟫ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hin (mul_nonneg zero_le_two ht.le)
        dsimp [D, c]
        have halg : 4 * t / (r - 1) * (f (X t) - f xStar) +
            2 * (r - 3) / (r - 1) * (t * (f (X t) - f xStar)) =
            2 * t * (f (X t) - f xStar) := by
          have hr1 : r - 1 ≠ 0 := by linarith
          field_simp [hr1]; ring
        linarith
    have hle := hΦ_ant (le_rfl : (0 : ℝ) ∈ Ici 0) hT_pos.le hT_pos.le
    have hE_nn : 0 ≤ E T := add_nonneg
      (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (sub_nonneg.2 (hmin (mem_univ (X T)))))
      (mul_nonneg (by linarith) (sq_nonneg _))
    have hΦ0 : Φ 0 = (r - 1) * ‖x₀ - xStar‖ ^ 2 := by
      simp [Φ, E, hsol.init_pos]
    have hint_eq : (∫ s in (0 : ℝ)..T, φ s) = ∫ s in (0 : ℝ)..T, s * (f (X s) - f xStar) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hT_pos.le] at hs
      simp only [φ, max_eq_left hs.1]
    rw [hΦ0] at hle
    dsimp [Φ] at hle
    rw [hint_eq] at hle
    have h2 : c * ∫ s in (0 : ℝ)..T, s * (f (X s) - f xStar) ≤ (r - 1) * ‖x₀ - xStar‖ ^ 2 := by
      linarith
    rw [le_div_iff₀ (by linarith : 0 < 2 * (r - 3))]
    have hr1_pos : 0 < r - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hr1_pos.le
    have hlhs : (r - 1) * (c * ∫ s in (0 : ℝ)..T, s * (f (X s) - f xStar)) =
        (∫ s in (0 : ℝ)..T, s * (f (X s) - f xStar)) * (2 * (r - 3)) := by
      dsimp [c]; field_simp [hr1_pos.ne']
    linarith

/-- Global Lebesgue integrability on `(0, ∞)` of `t ↦ t * (f(X(t)) - f(xStar))` for `r > 3`. -/
theorem integrableOn_mul_sub_min_of_three_lt {r : ℝ} (hr : 3 < r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') :
    IntegrableOn (fun t : ℝ ↦ t * (f (X t) - f xStar)) (Ioi 0) volume := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  have hcont : ContinuousOn (fun t : ℝ ↦ t * (f (X t) - f xStar)) (Ici 0) :=
    continuousOn_id.mul ((hf_cont.comp_continuousOn hsol.continuousOn_pos).sub continuousOn_const)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * (r - 3))) 0
    (b := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
  · intro n
    exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine Eventually.of_forall fun n ↦ ?_
    have hcongr : (∫ t in (0 : ℝ)..(n : ℝ), ‖t * (f (X t) - f xStar)‖) =
        ∫ t in (0 : ℝ)..(n : ℝ), t * (f (X t) - f xStar) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (Nat.cast_nonneg n)] at ht
      exact Real.norm_of_nonneg (mul_nonneg ht.1 (sub_nonneg.2 (hmin (mem_univ (X t)))))
    rw [hcongr]
    exact intervalIntegral_mul_sub_min_le_of_three_lt hr hf_conv hf_diff hmin hsol
      (Nat.cast_nonneg n)

/-- Improper weighted integral bound on `(0, ∞)` for `r > 3`:
`∫ t in Ioi 0, t * (f(X(t)) - f(xStar)) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * (r - 3))`. -/
theorem setIntegral_mul_sub_min_le_of_three_lt {r : ℝ} (hr : 3 < r)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') :
    (∫ t in Ioi (0 : ℝ), t * (f (X t) - f xStar)) ≤
      (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * (r - 3)) := by
  have hint := integrableOn_mul_sub_min_of_three_lt hr hf_conv hf_diff hmin hsol
  have htend := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop
  exact le_of_tendsto htend (Eventually.of_forall fun n ↦
    intervalIntegral_mul_sub_min_le_of_three_lt hr hf_conv hf_diff hmin hsol (Nat.cast_nonneg n))

/-- Along first-order gradient flow `X'(t) = -g(X(t))` (`t > 0`) of a convex differentiable
objective `f`, `f(X(t)) - f(xStar) ≤ ‖X(0) - xStar‖^2 / (2 * t)`. -/
theorem sub_min_le_of_gradient_flow {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) {xStar : H}
    {X : ℝ → H} (hX_cont : ContinuousOn X (Ici 0))
    (hX_deriv : ∀ t > 0, HasDerivAt X (-g (X t)) t) {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ ‖X 0 - xStar‖ ^ 2 / (2 * t) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  have hE_cont : ContinuousOn (gradientFlowEnergy f xStar X) (Ici 0) :=
    (continuousOn_id.mul ((hf_cont.comp_continuousOn hX_cont).sub continuousOn_const)).add
      (((hX_cont.sub continuousOn_const).norm.pow 2).div_const 2)
  have hE_deriv : ∀ s > 0, HasDerivAt (gradientFlowEnergy f xStar X)
      ((f (X s) - f xStar) - ⟪X s - xStar, g (X s)⟫ - s * ‖g (X s)‖ ^ 2) s := fun s hs ↦ by
    have hdX : HasDerivAt (fun u ↦ f (X u) - f xStar) ⟪g (X s), -g (X s)⟫ s := by
      simpa [Function.comp_def] using
        ((hf_diff (X s)).comp_hasDerivAt s (hX_deriv s hs)).sub_const (f xStar)
    have hd1 := (hasDerivAt_id' s).mul hdX
    have hd2 := (((hX_deriv s hs).sub_const xStar).norm_sq).div_const 2
    refine (hd1.add hd2).congr_deriv ?_
    rw [inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hant : AntitoneOn (gradientFlowEnergy f xStar X) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hE_cont ?_ ?_
    · rw [interior_Ici]
      exact fun s hs ↦ (hE_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hE_deriv s hs).deriv]
      have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff (X s)) xStar
      have hcomm : ⟪g (X s), xStar - X s⟫ = -⟪X s - xStar, g (X s)⟫ := by
        rw [real_inner_comm, show xStar - X s = -(X s - xStar) by abel, inner_neg_left]
      have hsq : 0 ≤ s * ‖g (X s)‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
      linarith
  have hle := hant (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht.le
  rw [gradientFlowEnergy_def, gradientFlowEnergy_zero] at hle
  have hnn : 0 ≤ ‖X t - xStar‖ ^ 2 / 2 := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
  linarith

/-- Star-convex gradient inequality from convexity of `(f - f(xStar))^((r - 1) / 2)` (`1 < r`):
`2 / (r - 1) * (f x - f xStar) ≤ ⟪x - xStar, g x⟫` for every `x : H`. -/
theorem star_ineq_of_rpow_convex {r : ℝ} (hr : 1 < r) {f : H → ℝ} {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xStar : H} (hmin : IsMinOn f univ xStar)
    (hpow_conv : ConvexOn ℝ univ (fun x ↦ (f x - f xStar) ^ ((r - 1) / 2))) (x : H) :
    2 / (r - 1) * (f x - f xStar) ≤ ⟪x - xStar, g x⟫ := by
  let p : ℝ := (r - 1) / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hgap : 0 ≤ f x - f xStar := sub_nonneg.2 (hmin (mem_univ x))
  rcases hgap.eq_or_lt with heq | hpos
  · rw [← heq, mul_zero]
    let φ : ℝ → ℝ := fun τ ↦ f (x + τ • (x - xStar))
    have hloc : IsLocalMin φ 0 := Eventually.of_forall fun τ ↦ by
      change φ 0 ≤ φ τ
      dsimp [φ]
      have hm : f xStar ≤ f (x + τ • (x - xStar)) := hmin (mem_univ (x + τ • (x - xStar)))
      simp only [zero_smul, add_zero]
      linarith
    have hpath : HasDerivAt (fun τ : ℝ ↦ x + τ • (x - xStar)) (x - xStar) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - xStar)).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • (x - xStar)) := by
      simpa only [zero_smul, add_zero] using hf_diff x
    have hd : HasDerivAt φ ⟪g x, x - xStar⟫ 0 := by
      simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hzero := hloc.hasDerivAt_eq_zero hd
    rw [real_inner_comm] at hzero
    linarith
  · let u : ℝ := f x - f xStar
    have hu : 0 < u := hpos
    have hrp : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * u ^ (p - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hsub_fderiv : HasFDerivAt (fun y : H ↦ f y - f xStar) (innerSL ℝ (g x)) x :=
      (hf_diff x).sub_const (f xStar)
    have hh_fderiv : HasFDerivAt (fun y : H ↦ (f y - f xStar) ^ p)
        (innerSL ℝ ((p * u ^ (p - 1)) • g x)) x := by
      refine (hrp.comp_hasFDerivAt x hsub_fderiv).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    have hsupp := hpow_conv.add_inner_le_of_hasFDerivAt
      (g := fun _ ↦ (p * u ^ (p - 1)) • g x) hh_fderiv xStar
    have hxStar_zero : (f xStar - f xStar) ^ p = 0 := by
      rw [sub_self, Real.zero_rpow hp.ne']
    rw [hxStar_zero, real_inner_smul_left, real_inner_comm (xStar - x) (g x),
      show xStar - x = -(x - xStar) by abel, inner_neg_left] at hsupp
    have hle1 : u ^ p ≤ p * u ^ (p - 1) * ⟪x - xStar, g x⟫ := by
      dsimp [u] at hsupp ⊢; linarith
    have hmult_pos : 0 < u ^ (1 - p) / p := div_pos (Real.rpow_pos_of_pos hu _) hp
    have hle2 := mul_le_mul_of_nonneg_left hle1 hmult_pos.le
    have hlhs : u ^ (1 - p) / p * u ^ p = 2 / (r - 1) * u := by
      have h1 : u ^ (1 - p) * u ^ p = u := by
        rw [← Real.rpow_add hu, show 1 - p + p = 1 by ring, Real.rpow_one]
      calc u ^ (1 - p) / p * u ^ p = (u ^ (1 - p) * u ^ p) / p := by ring
        _ = u / p := by rw [h1]
        _ = 2 / (r - 1) * u := by dsimp [p]; field_simp [show r - 1 ≠ 0 by linarith]
    have hrhs : u ^ (1 - p) / p * (p * u ^ (p - 1) * ⟪x - xStar, g x⟫) = ⟪x - xStar, g x⟫ := by
      have h1 : u ^ (1 - p) * u ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hu, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
      calc u ^ (1 - p) / p * (p * u ^ (p - 1) * ⟪x - xStar, g x⟫)
          = (p / p) * (u ^ (1 - p) * u ^ (p - 1)) * ⟪x - xStar, g x⟫ := by ring
        _ = ⟪x - xStar, g x⟫ := by rw [div_self hp.ne', h1, one_mul, one_mul]
    rw [hlhs, hrhs] at hle2
    exact hle2

/-- Fractional-power convexity convergence rate (`1 < r`, covering the low-friction regime
`1 < r < 3`): if `(f - f(xStar))^((r - 1) / 2)` is convex, then
`f(X(t)) - f(xStar) ≤ (r - 1)^2 * ‖x₀ - xStar‖^2 / (2 * t^2)` for all `t > 0`. -/
theorem sub_min_le_of_rpow_convex {r : ℝ} (hr : 1 < r) {f : H → ℝ} {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar)
    (hpow_conv : ConvexOn ℝ univ (fun x ↦ (f x - f xStar) ^ ((r - 1) / 2)))
    {X X' : ℝ → H} (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * t ^ 2) := by
  have hant := antitoneOn_dampedLyapunovEnergy_of_star_ineq hr hf_diff hsol fun s _ ↦
    star_ineq_of_rpow_convex hr hf_diff hmin hpow_conv (X s)
  have hE := hant (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht.le
  rw [dampedLyapunovEnergy_def, dampedLyapunovEnergy_zero, hsol.init_pos] at hE
  have hr1 : 0 < r - 1 := by linarith
  have hanch_nn : 0 ≤ (r - 1) * ‖dampedAnchor r xStar X X' t‖ ^ 2 :=
    mul_nonneg hr1.le (sq_nonneg _)
  have h1 : 2 * t ^ 2 / (r - 1) * (f (X t) - f xStar) ≤ (r - 1) * ‖x₀ - xStar‖ ^ 2 := by
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left h1 hr1.le
  have hlhs : (r - 1) * (2 * t ^ 2 / (r - 1) * (f (X t) - f xStar)) =
      (f (X t) - f xStar) * (2 * t ^ 2) := by field_simp [hr1.ne']
  linarith

end SmoothLyapunov

/-! ### 2. Sharpness of Constant `2` at `r = 3` and Smooth Ramp Family -/

section Sharpness

/-- Obstruction to naive smooth extension of `x ↦ x` (`x ≥ 0`) with global minimum at `0`:
no differentiable function `f : ℝ → ℝ` agreeing with `id` on `[0, ∞)` can attain a global minimum
at `0`. -/
theorem not_exists_differentiable_nonneg_ext_id :
    ¬ ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x ≥ 0, f x = x) ∧ IsMinOn f univ 0 := by
  rintro ⟨f, hdiff, heq, hmin⟩
  have hd_zero : deriv f 0 = 0 := (hmin.isLocalMin univ_mem).deriv_eq_zero
  have ht1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 (hdiff 0).hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ (hz : 0 < _) ↦ hz.ne')
  have ht2 : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [zero_add, heq t ht.le, heq 0 le_rfl, sub_zero, inv_mul_cancel₀ ht.ne']
  have hd_one : deriv f 0 = 1 := tendsto_nhds_unique ht1 ht2
  linarith

/-- Clamped affine derivative `smoothedRampGrad L x = max 0 (min 1 (L * x + 1))` of the smooth ramp
objective. -/
def smoothedRampGrad (L x : ℝ) : ℝ :=
  max 0 (min 1 (L * x + 1))

/-- Defining formula for `Optimization.smoothedRampGrad`. -/
theorem smoothedRampGrad_def (L x : ℝ) :
    smoothedRampGrad L x = max 0 (min 1 (L * x + 1)) := rfl

/-- On `[0, ∞)` with `L ≥ 0`, `smoothedRampGrad L x = 1`. -/
@[simp]
theorem smoothedRampGrad_of_nonneg {L x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) :
    smoothedRampGrad L x = 1 := by
  rw [smoothedRampGrad_def, min_eq_left (by nlinarith), max_eq_right zero_le_one]

/-- Smooth convex ramp objective `smoothedRampObj L x = ∫ s in 0..x, smoothedRampGrad L s`. -/
def smoothedRampObj (L x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, smoothedRampGrad L s

/-- Defining formula for `Optimization.smoothedRampObj`. -/
theorem smoothedRampObj_def (L x : ℝ) :
    smoothedRampObj L x = ∫ s in (0 : ℝ)..x, smoothedRampGrad L s := rfl

/-- Value at `0`: `smoothedRampObj L 0 = 0`. -/
@[simp]
theorem smoothedRampObj_zero (L : ℝ) : smoothedRampObj L 0 = 0 := by
  simp [smoothedRampObj]

/-- `L`-Lipschitz gradient and convexity properties of `smoothedRampObj L` (`L > 0`), with global
minimum `-1 / (2 * L)` attained at `xStar = -1 / L` and `smoothedRampObj L x = x` for `x ≥ 0`. -/
theorem smoothedRampObj_properties {L : ℝ} (hL : 0 < L) :
    TauCeti.HasLipschitzGrad L (smoothedRampObj L) (smoothedRampGrad L) ∧
      ConvexOn ℝ univ (smoothedRampObj L) ∧
      IsMinOn (smoothedRampObj L) univ (-1 / L) ∧
      smoothedRampObj L (-1 / L) = -1 / (2 * L) ∧
      ∀ x ≥ 0, smoothedRampObj L x = x := by
  have hg_cont : Continuous (smoothedRampGrad L) := by
    unfold smoothedRampGrad; fun_prop
  have hg_lip : ∀ x y : ℝ, ‖smoothedRampGrad L x - smoothedRampGrad L y‖ ≤ L * ‖x - y‖ := by
    intro x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smoothedRampGrad_def, smoothedRampGrad_def]
    have h1 : |min 1 (L * x + 1) - min 1 (L * y + 1)| ≤ |(L * x + 1) - (L * y + 1)| := by
      cases le_total 1 (L * x + 1) <;> cases le_total 1 (L * y + 1) <;>
        simp only [min_eq_left, min_eq_right, *] <;>
        (rw [abs_le]; constructor <;> linarith [le_abs_self ((L * x + 1) - (L * y + 1)),
          neg_abs_le ((L * x + 1) - (L * y + 1))])
    have h2 : |max 0 (min 1 (L * x + 1)) - max 0 (min 1 (L * y + 1))| ≤
        |min 1 (L * x + 1) - min 1 (L * y + 1)| := by
      cases le_total 0 (min 1 (L * x + 1)) <;> cases le_total 0 (min 1 (L * y + 1)) <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        (rw [abs_le]; constructor <;>
          linarith [le_abs_self (min 1 (L * x + 1) - min 1 (L * y + 1)),
            neg_abs_le (min 1 (L * x + 1) - min 1 (L * y + 1))])
    calc |max 0 (min 1 (L * x + 1)) - max 0 (min 1 (L * y + 1))|
        ≤ |(L * x + 1) - (L * y + 1)| := h2.trans h1
      _ = |L * (x - y)| := by ring_nf
      _ = L * |x - y| := by rw [abs_mul, abs_of_pos hL]
  have hfderiv : ∀ x : ℝ, HasFDerivAt (smoothedRampObj L) (innerSL ℝ (smoothedRampGrad L x)) x := by
    intro x
    have hd : HasDerivAt (smoothedRampObj L) (smoothedRampGrad L x) x :=
      (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hsm : TauCeti.HasLipschitzGrad L (smoothedRampObj L) (smoothedRampGrad L) :=
    ⟨hL.le, hfderiv, hg_lip⟩
  have hg_mono : Monotone (smoothedRampGrad L) := fun x y hxy ↦
    max_le_max le_rfl (min_le_min le_rfl (by nlinarith))
  have hconv : ConvexOn ℝ univ (smoothedRampObj L) := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := smoothedRampGrad L) fun x y ↦ ?_
    rw [smoothedRampObj_def, smoothedRampObj_def]
    have hi1 : IntervalIntegrable (smoothedRampGrad L) volume 0 x :=
      hg_cont.intervalIntegrable 0 x
    have hi2 : IntervalIntegrable (smoothedRampGrad L) volume x y :=
      hg_cont.intervalIntegrable x y
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [← hsplit]
    change (∫ s in (0 : ℝ)..x, smoothedRampGrad L s) + (y - x) * smoothedRampGrad L x ≤ _
    suffices smoothedRampGrad L x * (y - x) ≤ ∫ s in x..y, smoothedRampGrad L s by linarith
    rcases le_total x y with hxy | hyx
    · have hc : smoothedRampGrad L x * (y - x) = ∫ _ in x..y, smoothedRampGrad L x := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      exact intervalIntegral.integral_mono_on hxy (continuous_const.intervalIntegrable x y)
        (hg_cont.intervalIntegrable x y) fun s hs ↦ hg_mono hs.1
    · rw [intervalIntegral.integral_symm y x]
      have hc : smoothedRampGrad L x * (y - x) = -(∫ _ in y..x, smoothedRampGrad L x) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc, neg_le_neg_iff]
      exact intervalIntegral.integral_mono_on hyx (hg_cont.intervalIntegrable y x)
        (continuous_const.intervalIntegrable y x) fun s hs ↦ hg_mono hs.2
  have hg_star : smoothedRampGrad L (-1 / L) = 0 := by
    rw [smoothedRampGrad_def, show L * (-1 / L) + 1 = 0 by field_simp [hL.ne']; ring]
    simp
  have hmin : IsMinOn (smoothedRampObj L) univ (-1 / L) := fun y _ ↦ by
    have hsupp := hconv.add_inner_le_of_hasFDerivAt (hfderiv (-1 / L)) y
    simpa [hg_star] using hsupp
  have hval_star : smoothedRampObj L (-1 / L) = -1 / (2 * L) := by
    rw [smoothedRampObj_def, intervalIntegral.integral_symm (-1 / L) 0]
    have hneg : -1 / L ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.2 (by positivity)
    have hcongr : EqOn (smoothedRampGrad L) (fun s : ℝ ↦ L * s + 1) (uIcc (-1 / L) 0) := by
      intro s hs
      rw [uIcc_of_le hneg] at hs
      have h0 : 0 ≤ L * s + 1 := by
        have := mul_le_mul_of_nonneg_left hs.1 hL.le
        have h1 : L * (-1 / L) = -1 := by field_simp [hL.ne']
        linarith
      have h1 : L * s + 1 ≤ 1 := by nlinarith [hs.2]
      rw [smoothedRampGrad_def, min_eq_right h1, max_eq_right h0]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp [hL.ne']; ring
  have hval_nonneg : ∀ x ≥ 0, smoothedRampObj L x = x := fun x hx ↦ by
    rw [smoothedRampObj_def]
    have hcongr : EqOn (smoothedRampGrad L) (fun _ : ℝ ↦ (1 : ℝ)) (uIcc 0 x) := by
      intro s hs
      rw [uIcc_of_le hx] at hs
      exact smoothedRampGrad_of_nonneg hL.le hs.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact ⟨hsm, hconv, hmin, hval_star, hval_nonneg⟩

private lemma singularDampedFlow_smoothedRampGrad_short {L x₀ s : ℝ} (hL : 0 < L)
    (hx₀ : 0 < x₀)
    (hs : s ∈ Icc 0 (min (2 * Real.sqrt (2 * x₀)) (1 / Real.sqrt (L + 1)))) :
    singularDampedFlow 3 (smoothedRampGrad L) x₀ s = x₀ - s ^ 2 / 8 ∧
      singularDampedVel 3 (smoothedRampGrad L) x₀ s = -s / 4 := by
  obtain ⟨hsm, _, _, _, _⟩ := smoothedRampObj_properties hL
  let X := singularDampedFlow 3 (smoothedRampGrad L) x₀
  let V := singularDampedVel 3 (smoothedRampGrad L) x₀
  have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hsm.nonneg
    hsm.lipschitz x₀
  let B := 2 * Real.sqrt (2 * x₀)
  have hB_pos : 0 < B := by positivity
  let Xc : ℝ → ℝ := fun w ↦ x₀ - w ^ 2 / 8
  let Vc : ℝ → ℝ := fun w ↦ -w / 4
  have hXc_nn : ∀ w ∈ Icc 0 B, 0 ≤ Xc w := fun w hw ↦ by
    have hsq : w ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hw.1 hw.2 2
    have hB2 : B ^ 2 = 8 * x₀ := by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    dsimp [Xc]; linarith
  have hXc_deriv : ∀ w : ℝ, HasDerivAt Xc (Vc w) w := fun w ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 8) (2 * w / 8) w :=
      ((hasDerivAt_pow 2 w).div_const 8).congr_deriv (by ring)
    exact (hp.const_sub x₀).congr_deriv (by dsimp [Vc]; ring)
  let t₀ := min B (1 / Real.sqrt (L + 1))
  have ht₀_pos : 0 < t₀ := lt_min hB_pos (by positivity)
  have ht₀_B : t₀ ≤ B := min_le_left _ _
  let S := sSup ((fun u : ℝ ↦ ‖X u - Xc u‖) '' Icc 0 t₀)
  have hcont_diff : ContinuousOn (fun u ↦ ‖X u - Xc u‖) (Icc 0 t₀) :=
    ((hsol.continuousOn_pos.mono Icc_subset_Ici_self).sub
      (Differentiable.continuous fun u ↦ (hXc_deriv u).differentiableAt).continuousOn).norm
  have hbdd : BddAbove ((fun u : ℝ ↦ ‖X u - Xc u‖) '' Icc 0 t₀) :=
    (isCompact_Icc.image_of_continuousOn hcont_diff).bddAbove
  have hS_nn : 0 ≤ S :=
    le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, left_mem_Icc.2 ht₀_pos.le, rfl⟩)
  have hV_le : ∀ u ∈ Ioc 0 t₀, ‖V u - Vc u‖ ≤ L * u / 4 * S := fun u hu ↦ by
    have hid1 := hsol.rpow_smul_vel_eq_neg_integral (by norm_num) hsm.continuous_grad hu.1.le
    have hid2 : u ^ (3 : ℝ) • Vc u =
        -∫ w in (0 : ℝ)..u, w ^ (3 : ℝ) • smoothedRampGrad L (Xc w) := by
      have hcongr : EqOn (fun w : ℝ ↦ w ^ (3 : ℝ) • smoothedRampGrad L (Xc w))
          (fun w : ℝ ↦ w ^ 3) (uIcc 0 u) := fun w hw ↦ by
        dsimp only
        rw [uIcc_of_le hu.1.le] at hw
        rw [smoothedRampGrad_of_nonneg hL.le (hXc_nn w ⟨hw.1, hw.2.trans (hu.2.trans ht₀_B)⟩),
          smul_eq_mul, mul_one, Real.rpow_ofNat]
      rw [intervalIntegral.integral_congr hcongr, integral_pow, zero_pow (by norm_num),
        Real.rpow_ofNat, smul_eq_mul]
      dsimp [Vc]; ring
    have hint1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (3 : ℝ) • smoothedRampGrad L (X w))
        volume 0 u :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).smul
        (hsm.continuous_grad.comp_continuousOn
          (hsol.continuousOn_pos.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hu.1.le
    have hint2 : IntervalIntegrable (fun w : ℝ ↦ w ^ (3 : ℝ) • smoothedRampGrad L (Xc w))
        volume 0 u :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).smul
        (hsm.continuous_grad.comp
          (Differentiable.continuous fun w ↦ (hXc_deriv w).differentiableAt)).continuousOn
        ).intervalIntegrable_of_Icc hu.1.le
    have hsub : u ^ (3 : ℝ) • (V u - Vc u) =
        -∫ w in (0 : ℝ)..u,
          w ^ (3 : ℝ) • (smoothedRampGrad L (X w) - smoothedRampGrad L (Xc w)) := by
      rw [smul_sub, hid1, hid2, neg_sub_neg, ← intervalIntegral.integral_sub hint2 hint1]
      have hc : EqOn (fun w : ℝ ↦ w ^ (3 : ℝ) • smoothedRampGrad L (Xc w) -
            w ^ (3 : ℝ) • smoothedRampGrad L (X w))
          (fun w : ℝ ↦ -(w ^ (3 : ℝ) • (smoothedRampGrad L (X w) - smoothedRampGrad L (Xc w))))
          (uIcc 0 u) := fun _ _ ↦ by dsimp only; rw [smul_sub]; abel
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg]
    have hn := congrArg (‖·‖) hsub
    rw [norm_smul, Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hu.1.le 3), norm_neg] at hn
    have hint_le : ‖∫ w in (0 : ℝ)..u,
        w ^ (3 : ℝ) • (smoothedRampGrad L (X w) - smoothedRampGrad L (Xc w))‖ ≤
        ∫ w in (0 : ℝ)..u, w ^ 3 * (L * S) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hu.1.le
        (Eventually.of_forall fun w hw ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 u)
      rw [norm_smul, Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hw.1.le 3)]
      have hwS : ‖X w - Xc w‖ ≤ S := le_csSup hbdd ⟨w, ⟨hw.1.le, hw.2.trans hu.2⟩, rfl⟩
      exact mul_le_mul_of_nonneg_left
        ((hsm.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hwS hL.le)) (pow_nonneg hw.1.le 3)
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (by norm_num)] at hint_le
    have hmul : u ^ 3 * ‖V u - Vc u‖ ≤ u ^ 3 * (L * u / 4 * S) := by
      calc u ^ 3 * ‖V u - Vc u‖ ≤ (u ^ 4 - 0) / (3 + 1) * (L * S) := hn.trans_le hint_le
        _ = u ^ 3 * (L * u / 4 * S) := by ring
    exact le_of_mul_le_mul_left hmul (pow_pos hu.1 3)
  have hS_half : S ≤ 1 / 8 * S := by
    rw [csSup_le_iff hbdd ((nonempty_Icc.2 ht₀_pos.le).image _)]
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · simp only [X, Xc, singularDampedFlow_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
        sub_zero, sub_self, norm_zero]
      positivity
    · have hf1 := hsol.sub_init_eq_integral hu_pos.le
      have hf2 := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu_pos.le
        (Differentiable.continuous fun w ↦ (hXc_deriv w).differentiableAt).continuousOn
        (fun w _ ↦ hXc_deriv w)
        (Continuous.intervalIntegrable (by unfold Vc; fun_prop) 0 u)).symm
      have hX0 : Xc 0 = x₀ := by simp [Xc]
      rw [hX0] at hf2
      have hd_eq : X u - Xc u = ∫ w in (0 : ℝ)..u, (V w - Vc w) := by
        dsimp [X, V]
        rw [intervalIntegral.integral_sub
          ((hsol.continuousOn_vel.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu_pos.le)
          (Continuous.intervalIntegrable (by unfold Vc; fun_prop) 0 u),
          ← hf1, ← hf2]; abel
      dsimp only
      rw [hd_eq]
      have hi : ‖∫ w in (0 : ℝ)..u, (V w - Vc w)‖ ≤ ∫ w in (0 : ℝ)..u, L * w / 4 * S :=
        intervalIntegral.norm_integral_le_of_norm_le hu_pos.le
          (Eventually.of_forall fun w hw ↦ hV_le w ⟨hw.1, hw.2.trans hu.2⟩)
          (Continuous.intervalIntegrable (by fun_prop) 0 u)
      have hev : (∫ w in (0 : ℝ)..u, L * w / 4 * S) = L * u ^ 2 / 8 * S := by
        simp_rw [show ∀ w : ℝ, L * w / 4 * S = (L * S / 4) * w by intro _; ring]
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      have hLu2 : L * u ^ 2 ≤ 1 := by
        have hu2 : u ^ 2 ≤ (1 / Real.sqrt (L + 1)) ^ 2 :=
          pow_le_pow_left₀ hu_pos.le (hu.2.trans (min_le_right _ _)) 2
        rw [one_div, inv_pow, Real.sq_sqrt (by positivity)] at hu2
        have := mul_le_mul_of_nonneg_left hu2 hL.le
        have hle1 : L * (L + 1)⁻¹ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        linarith
      exact (hi.trans_eq hev).trans (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
  have hS0 : S = 0 := le_antisymm (by linarith) hS_nn
  have hs_t₀ : s ∈ Icc 0 t₀ := hs
  have hsX : ‖X s - Xc s‖ ≤ 0 := (le_csSup hbdd ⟨s, hs_t₀, rfl⟩).trans_eq hS0
  have hXeq : X s = Xc s := sub_eq_zero.1 (norm_le_zero_iff.1 hsX)
  refine ⟨hXeq, ?_⟩
  rcases hs_t₀.1.eq_or_lt with rfl | hs_pos
  · simp
  · have hV0 : ‖V s - Vc s‖ ≤ 0 := by
      simpa [hS0] using hV_le s ⟨hs_pos, hs_t₀.2⟩
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hV0)

/-- Before hitting `0` (`0 ≤ t ≤ 2 * √(2 * x₀)` for `x₀ > 0`), the canonical `r = 3` flow of
`smoothedRampGrad L` follows the exact parabola `x₀ - t^2 / 8`. -/
theorem singularDampedFlow_smoothedRampGrad_eq {L x₀ t : ℝ} (hL : 0 < L) (hx₀ : 0 < x₀)
    (ht : t ∈ Icc 0 (2 * Real.sqrt (2 * x₀))) :
    singularDampedFlow 3 (smoothedRampGrad L) x₀ t = x₀ - t ^ 2 / 8 := by
  obtain ⟨hsm, _, _, _, _⟩ := smoothedRampObj_properties hL
  let X := singularDampedFlow 3 (smoothedRampGrad L) x₀
  let V := singularDampedVel 3 (smoothedRampGrad L) x₀
  have hsol := isSingularDampedGradSol_singularDampedFlow (r := 3) (by norm_num) hsm.nonneg
    hsm.lipschitz x₀
  let B := 2 * Real.sqrt (2 * x₀)
  have hB_pos : 0 < B := by positivity
  let Xc : ℝ → ℝ := fun s ↦ x₀ - s ^ 2 / 8
  let Vc : ℝ → ℝ := fun s ↦ -s / 4
  have hXc_nn : ∀ s ∈ Icc 0 B, 0 ≤ Xc s := fun s hs ↦ by
    have hsq : s ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    have hB2 : B ^ 2 = 8 * x₀ := by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    dsimp [Xc]; linarith
  have hXc_deriv : ∀ s : ℝ, HasDerivAt Xc (Vc s) s := fun s ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 8) (2 * s / 8) s :=
      ((hasDerivAt_pow 2 s).div_const 8).congr_deriv (by ring)
    exact (hp.const_sub x₀).congr_deriv (by dsimp [Vc]; ring)
  have hVc_deriv : ∀ s ∈ Icc 0 B, s > 0 →
      HasDerivAt Vc (-(3 / s) • Vc s - smoothedRampGrad L (Xc s)) s := fun s hs hs_pos ↦ by
    have hd : HasDerivAt Vc (-1 / 4) s :=
      ((hasDerivAt_id' s).neg.div_const 4).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    rw [smoothedRampGrad_of_nonneg hL.le (hXc_nn s hs), smul_eq_mul]
    dsimp [Vc]; field_simp [hs_pos.ne']; ring
  let t₀ := min B (1 / Real.sqrt (L + 1))
  have ht₀_pos : 0 < t₀ := lt_min hB_pos (by positivity)
  have ht₀_B : t₀ ≤ B := min_le_left _ _
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · exact (singularDampedFlow_smoothedRampGrad_short hL hx₀ ⟨ht.1, htt₀⟩).1
  · have ht_Icc : t ∈ Icc t₀ B := ⟨ht₀t.le, ht.2⟩
    have hsub_Ici : Icc t₀ B ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₀_pos.le)
    have hf1 := eq_nonautFlow_on_Icc_of_damped_ode (r := 3) ht₀_pos ht₀_B hL.le hsm.lipschitz
      (hsol.continuousOn_pos.mono hsub_Ici) (hsol.continuousOn_vel.mono hsub_Ici)
      (fun s hs ↦ hsol.hasDerivAt_pos (ht₀_pos.trans hs.1))
      (fun s hs ↦ hsol.hasDerivAt_vel (ht₀_pos.trans hs.1)) ht_Icc
    have hf2 := eq_nonautFlow_on_Icc_of_damped_ode (r := 3) ht₀_pos ht₀_B hL.le hsm.lipschitz
      (Differentiable.continuous fun w ↦ (hXc_deriv w).differentiableAt).continuousOn
      (Continuous.continuousOn (by unfold Vc; fun_prop))
      (fun s _ ↦ hXc_deriv s)
      (fun s hs ↦ hVc_deriv s ⟨(ht₀_pos.trans hs.1).le, hs.2.le⟩ (ht₀_pos.trans hs.1))
      ht_Icc
    obtain ⟨hXt₀, hVt₀⟩ := singularDampedFlow_smoothedRampGrad_short hL hx₀ ⟨ht₀_pos.le, le_rfl⟩
    rw [hXt₀, hVt₀] at hf1
    exact congrArg Prod.fst (hf1.trans hf2.symm)

/-- Sharpness of the constant `2` in `f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2`:
for every smoothness parameter `L > 0` and every `C < 2`, `smoothedRampObj L` is convex and
`L`-smooth with global minimizer `xStar = -1 / L`, and there exist `x₀ > 0` and `t > 0` such that
`C * (x₀ - xStar)^2 / t^2 < smoothedRampObj L (singularDampedFlow 3 (smoothedRampGrad L) x₀ t) -
smoothedRampObj L xStar`. -/
theorem sharpness_two_singularDampedFlow {L C : ℝ} (hL : 0 < L) (hC : C < 2) :
    ∃ x₀ > 0, ∃ t > 0,
      C * (x₀ - (-1 / L)) ^ 2 / t ^ 2 <
        smoothedRampObj L (singularDampedFlow 3 (smoothedRampGrad L) x₀ t) -
          smoothedRampObj L (-1 / L) := by
  obtain ⟨_, _, _, hval_star, hval_nonneg⟩ := smoothedRampObj_properties hL
  let x₀ : ℝ := max 1 ((max C 0 + 1) / (L * (2 - C)))
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t : ℝ := 2 * Real.sqrt x₀
  have ht_pos : 0 < t := by positivity
  have ht_mem : t ∈ Icc 0 (2 * Real.sqrt (2 * x₀)) :=
    ⟨ht_pos.le, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two⟩
  have hX := singularDampedFlow_smoothedRampGrad_eq hL hx₀_pos ht_mem
  have ht2 : t ^ 2 = 4 * x₀ := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt hx₀_pos.le]; ring
  have hXt : x₀ - t ^ 2 / 8 = x₀ / 2 := by rw [ht2]; ring
  have hobj : smoothedRampObj L (singularDampedFlow 3 (smoothedRampGrad L) x₀ t) -
      smoothedRampObj L (-1 / L) = (x₀ + 1 / L) / 2 := by
    rw [hX, hXt, hval_nonneg (x₀ / 2) (by positivity), hval_star]
    ring
  refine ⟨x₀, hx₀_pos, t, ht_pos, ?_⟩
  rw [hobj, ht2, show x₀ - (-1 / L) = x₀ + 1 / L by ring,
    div_lt_div_iff₀ (by positivity) zero_lt_two]
  have h2C : 0 < 2 - C := sub_pos.2 hC
  have hx₀_ge : (max C 0 + 1) / (L * (2 - C)) ≤ x₀ := le_max_right _ _
  have hmul : max C 0 + 1 ≤ x₀ * (L * (2 - C)) := (div_le_iff₀ (mul_pos hL h2C)).1 hx₀_ge
  have hCL : C * (1 / L) < (2 - C) * x₀ := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : C < x₀ * (L * (2 - C)) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 (one_div_pos.2 hL)
    calc C * (1 / L) < x₀ * (L * (2 - C)) * (1 / L) := h3
      _ = (2 - C) * x₀ := by field_simp [hL.ne']
  have hpos_sum : 0 < x₀ + 1 / L := by positivity
  nlinarith

/-- Concrete non-vacuity witness on any nontrivial complete real Hilbert space `H`: for
`f(x) = ‖x‖^2 / 2` (`g = id`), a nonzero `x₀ : H` satisfies `x₀ ≠ 0`, `IsMinOn f univ 0`, and
both the `r = 3` objective bound and the `r = 4` weighted integral bound hold simultaneously. -/
theorem exists_nontrivial_phaseTransition_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (x₀ : H),
      x₀ ≠ 0 ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
        (∀ t > 0, f (singularDampedFlow 3 g x₀ t) - f 0 ≤ 2 * ‖x₀‖ ^ 2 / t ^ 2) ∧
        (∫ t in Ioi (0 : ℝ), t * (f (singularDampedFlow 4 g x₀ t) - f 0)) ≤
          9 * ‖x₀‖ ^ 2 / 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : H → H := id
  have hsm : TauCeti.HasLipschitzGrad 1 f g := TauCeti.hasLipschitzGrad_half_norm_sq
  have hconv : ConvexOn ℝ univ f := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := g) fun x y ↦ ?_
    dsimp [f, g]
    have hexp : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    rw [hexp]
    linarith [sq_nonneg ‖y - x‖]
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change ‖(0 : H)‖ ^ 2 / 2 ≤ ‖x‖ ^ 2 / 2
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
    positivity
  refine ⟨f, g, x₀, hx₀, hconv, hsm, hmin, ?_, ?_⟩
  · intro t ht
    simpa [sub_zero] using sub_min_singularDampedFlow_three_le hconv hsm hmin ht
  · have hsol4 := isSingularDampedGradSol_singularDampedFlow (r := 4) (by norm_num)
      hsm.nonneg hsm.lipschitz x₀
    have h4 := setIntegral_mul_sub_min_le_of_three_lt (by norm_num : (3 : ℝ) < 4)
      hconv hsm.hasFDerivAt hmin hsol4
    refine h4.trans_eq ?_
    rw [sub_zero]; norm_num

end Sharpness

end Optimization

end
