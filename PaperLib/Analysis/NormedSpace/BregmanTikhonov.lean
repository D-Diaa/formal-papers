module

public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import Mathlib.Analysis.InnerProductSpace.Convex

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Bregman-Regularized Tikhonov Minimization on Smooth Banach Spaces

This module develops the general Bregman-regularized Tikhonov variational problem
$$\Phi_\alpha(x) = \frac{1}{r} \|b - A(x - x_0)\|_Y^r + \alpha D_p(x, x_0)$$
for a continuous linear operator `A : X →L[ℝ] Y`, anchor `x₀ : X`, target `b : Y`, exponents
`p, r > 1`, and regularization parameter `α > 0`.

## Main declarations

* `NormedSpace.bregmanTikhonovFunctional`: the Bregman-regularized Tikhonov functional
  $\Phi_\alpha(x) = \frac{1}{r} \|b - A(x - x_0)\|^r + \alpha D_p(x, x_0)$.
* `NormedSpace.bregmanTikhonovFunctional_nonneg`,
  `NormedSpace.convexOn_bregmanTikhonovFunctional`,
  `NormedSpace.strictConvexOn_bregmanTikhonovFunctional`,
  `NormedSpace.continuous_bregmanTikhonovFunctional`,
  `NormedSpace.hasDerivAt_bregmanTikhonovFunctional_add_smul`: nonnegativity, convexity, strict
  convexity, continuity, and Gâteaux differentiability of $\Phi_\alpha$.
* `NormedSpace.bregmanTikhonovFunctional_sub_eq_add_bregmanDist`,
  `NormedSpace.bregmanTikhonovFunctional_sub_ge_bregmanDist`,
  `NormedSpace.bregmanTikhonovFunctional_sub_ge_bregmanDist_of_isMinOn`,
  `NormedSpace.isMinOn_bregmanTikhonovFunctional_iff_euler`: variational Bregman gap estimates and
  first-order Euler--Lagrange optimality characterization.
* `NormedSpace.existsUnique_isMinOn_bregmanTikhonovFunctional`,
  `NormedSpace.existsUnique_bregmanTikhonov_euler`: existence and uniqueness of the minimizer and
  Euler--Lagrange solution on smooth uniformly convex real Banach spaces.
* `NormedSpace.bregmanTikhonovMinimizer`, `NormedSpace.bregmanTikhonovResidual`: canonical
  minimizer $x_\alpha$ and residual norm $\|b - A(x_\alpha - x_0)\|$ as functions of `α : ℝ`.
* `NormedSpace.antitoneOn_bregmanDist_bregmanTikhonovMinimizer`,
  `NormedSpace.monotoneOn_bregmanTikhonovResidual`,
  `NormedSpace.continuousOn_bregmanTikhonovMinimizer`,
  `NormedSpace.continuousOn_bregmanTikhonovResidual`,
  `NormedSpace.tendsto_bregmanTikhonovMinimizer_atTop`,
  `NormedSpace.tendsto_bregmanTikhonovResidual_atTop`: monotonicity, continuity, and large-`α`
  asymptotics on `(0, ∞)`.
* `NormedSpace.existsUnique_bregmanTikhonovResidual_eq`: generalized discrepancy-principle root
  existence and uniqueness criterion.
* `NormedSpace.bregmanTikhonovMinimizer_real_id`, `NormedSpace.bregmanTikhonovResidual_real_id`,
  `NormedSpace.existsUnique_bregmanTikhonovResidual_eq_real_id`: explicit closed-form evaluation
  and discrepancy-principle root on `ℝ`.
-/

public section

open Filter Set
open scoped Topology

namespace NormedSpace

/-! ### Bregman-regularized Tikhonov functional -/

section Functional

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The **Bregman-regularized Tikhonov functional**
`‖b - A (x - x₀)‖ ^ r / r + α * bregmanDist p x x₀` associated with a continuous linear operator
`A : X →L[ℝ] Y`, anchor `x₀ : X`, target `b : Y`, exponents `p, r`, and parameter `α`. -/
noncomputable def bregmanTikhonovFunctional (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ)
    (x : X) : ℝ :=
  ‖b - A (x - x₀)‖ ^ r / r + α * bregmanDist p x x₀

/-- Defining formula for `NormedSpace.bregmanTikhonovFunctional`. -/
theorem bregmanTikhonovFunctional_def (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ) (x : X) :
    bregmanTikhonovFunctional p r x₀ A b α x =
      ‖b - A (x - x₀)‖ ^ r / r + α * bregmanDist p x x₀ := by
  rfl

@[simp, grind =]
theorem bregmanTikhonovFunctional_self (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ) :
    bregmanTikhonovFunctional p r x₀ A b α x₀ = ‖b‖ ^ r / r := by
  simp [bregmanTikhonovFunctional_def]

/-- For `1 < p`, `1 < r`, and `0 ≤ α`, `bregmanTikhonovFunctional p r x₀ A b α` is nonnegative. -/
theorem bregmanTikhonovFunctional_nonneg {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 ≤ α) (x : X) :
    0 ≤ bregmanTikhonovFunctional p r x₀ A b α x := by
  rw [bregmanTikhonovFunctional_def]
  exact add_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith))
    (mul_nonneg hα (bregmanDist_nonneg hp x x₀))

omit [IsSmoothNorm X] in
private lemma convexOn_residual_rpow_div {r : ℝ} (hr : 1 < r) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) :
    ConvexOn ℝ Set.univ (fun x : X ↦ ‖b - A (x - x₀)‖ ^ r / r) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hcomb : b - A (a • x₁ + c • x₂ - x₀) = a • (b - A (x₁ - x₀)) + c • (b - A (x₂ - x₀)) := by
    have hx : a • x₁ + c • x₂ - x₀ = a • (x₁ - x₀) + c • (x₂ - x₀) := by
      calc
        a • x₁ + c • x₂ - x₀ = a • x₁ + c • x₂ - (a + c) • x₀ := by rw [hac, one_smul]
        _ = a • (x₁ - x₀) + c • (x₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hb : b = a • b + c • b := by rw [← add_smul, hac, one_smul]
    rw [hx, map_add, map_smul, map_smul]
    conv_lhs => rw [hb]
    rw [smul_sub, smul_sub]
    abel
  have hrpow := (TauCeti.convexOn_norm_rpow (E := Y) hr.le).2 (mem_univ (b - A (x₁ - x₀)))
    (mem_univ (b - A (x₂ - x₀))) ha hc hac
  simp only [smul_eq_mul] at hrpow ⊢
  rw [hcomb]
  have hdiv := div_le_div_of_nonneg_right hrpow hr_pos.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact hdiv

/-- For `1 < p`, `1 < r`, and `0 ≤ α`, `bregmanTikhonovFunctional p r x₀ A b α` is convex on
`Set.univ`. -/
theorem convexOn_bregmanTikhonovFunctional {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (bregmanTikhonovFunctional p r x₀ A b α) := by
  have hconv := (convexOn_residual_rpow_div hr x₀ A b).add
    ((convexOn_bregmanDist_left hp x₀).smul hα)
  have hfun : bregmanTikhonovFunctional p r x₀ A b α =
      (fun x : X ↦ ‖b - A (x - x₀)‖ ^ r / r) + fun x : X ↦ α • bregmanDist p x x₀ := by
    ext x
    simp [bregmanTikhonovFunctional_def]
  rwa [hfun]

/-- For `1 < p` and `1 < r`, `bregmanTikhonovFunctional p r x₀ A b α` is continuous. -/
theorem continuous_bregmanTikhonovFunctional {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) (α : ℝ) :
    Continuous (bregmanTikhonovFunctional p r x₀ A b α) := by
  have hres : Continuous (fun x : X ↦ ‖b - A (x - x₀)‖) :=
    (continuous_const.sub (A.continuous.comp (continuous_id.sub continuous_const))).norm
  have h1 : Continuous (fun x : X ↦ ‖b - A (x - x₀)‖ ^ r / r) :=
    (hres.rpow_const fun _ ↦ Or.inr (by linarith)).div_const r
  have h2 : Continuous (fun x : X ↦ α * bregmanDist p x x₀) :=
    continuous_const.mul (continuous_bregmanDist_left hp x₀)
  have hfun : bregmanTikhonovFunctional p r x₀ A b α =
      fun x : X ↦ ‖b - A (x - x₀)‖ ^ r / r + α * bregmanDist p x x₀ := by
    ext x
    exact bregmanTikhonovFunctional_def p r x₀ A b α x
  rw [hfun]
  exact h1.add h2

/-- **Variational Bregman gap from optimality**: for `1 < p` and `1 < r`, any global minimizer `x`
of `bregmanTikhonovFunctional p r x₀ A b α` satisfies `α * bregmanDist p z x ≤ Φ_α z - Φ_α x` for
every `z : X`, without requiring smoothness of `Y`. -/
theorem bregmanTikhonovFunctional_sub_ge_bregmanDist_of_isMinOn {p r : ℝ} (hp : 1 < p)
    (hr : 1 < r) {x₀ : X} {A : X →L[ℝ] Y} {b : Y} {α : ℝ} {x : X}
    (hx : IsMinOn (bregmanTikhonovFunctional p r x₀ A b α) Set.univ x) (z : X) :
    α * bregmanDist p z x ≤
      bregmanTikhonovFunctional p r x₀ A b α z - bregmanTikhonovFunctional p r x₀ A b α x := by
  let g : X → ℝ := fun u ↦ ‖b - A (u - x₀)‖ ^ r / r
  have hg_conv := convexOn_residual_rpow_div hr x₀ A b
  have hderiv := hasDerivAt_bregmanDist_left_add_smul hp x x₀ (z - x)
  have hslope : Tendsto
      (fun t : ℝ ↦ (bregmanDist p (x + t • (z - x)) x₀ - bregmanDist p x x₀) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((dualityMapP p x - dualityMapP p x₀) (z - x))) := by
    have h0 := hderiv.tendsto_slope_zero_right
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp [div_eq_inv_mul]
  have hlim : Tendsto
      (fun t : ℝ ↦
        (g z - g x) + α * ((bregmanDist p (x + t • (z - x)) x₀ - bregmanDist p x x₀) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((g z - g x) + α * (dualityMapP p x - dualityMapP p x₀) (z - x))) :=
    tendsto_const_nhds.add (hslope.const_mul α)
  have hge : 0 ≤ (g z - g x) + α * (dualityMapP p x - dualityMapP p x₀) (z - x) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hcomb : x + t • (z - x) = (1 - t) • x + t • z := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hmin := isMinOn_univ_iff.mp hx (x + t • (z - x))
    rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def] at hmin
    have hconv_t := hg_conv.2 (mem_univ x) (mem_univ z) h1t ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_t
    rw [← hcomb] at hconv_t
    have hdiff : 0 ≤ t * (g z - g x) +
        α * (bregmanDist p (x + t • (z - x)) x₀ - bregmanDist p x x₀) := by
      dsimp only [g] at hconv_t ⊢
      linarith
    have hdiv := div_nonneg hdiff ht_pos.le
    rw [add_div, mul_div_cancel_left₀ _ ht_pos.ne', mul_div_assoc] at hdiv
    exact hdiv
  have h3 := bregmanDist_three_point p z x x₀
  have hneg : (dualityMapP p x - dualityMapP p x₀) (x - z) =
      -((dualityMapP p x - dualityMapP p x₀) (z - x)) := by
    rw [← map_neg, neg_sub]
  rw [hneg] at h3
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def]
  have hα3 : α * (bregmanDist p z x₀ - bregmanDist p x x₀) =
      α * bregmanDist p z x + α * (dualityMapP p x - dualityMapP p x₀) (z - x) := by
    have : bregmanDist p z x₀ - bregmanDist p x x₀ =
        bregmanDist p z x + (dualityMapP p x - dualityMapP p x₀) (z - x) := by linarith
    rw [this, mul_add]
  dsimp only [g] at hge
  linarith

end Functional

section StrictConvex

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X]
  [StrictConvexSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a smooth strictly convex real normed space `X`, for `1 < p`, `1 < r`, and `0 < α`,
`bregmanTikhonovFunctional p r x₀ A b α` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_bregmanTikhonovFunctional {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (bregmanTikhonovFunctional p r x₀ A b α) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ hne a c ha hc hac ↦ ?_⟩
  have hres := (convexOn_residual_rpow_div hr x₀ A b).2 (mem_univ x₁) (mem_univ x₂)
    ha.le hc.le hac
  have hreg := (strictConvexOn_bregmanDist_left hp x₀).2 (mem_univ x₁) (mem_univ x₂) hne
    ha hc hac
  simp only [smul_eq_mul] at hres hreg ⊢
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def]
  have hαreg : α * bregmanDist p (a • x₁ + c • x₂) x₀ <
      α * (a * bregmanDist p x₁ x₀ + c * bregmanDist p x₂ x₀) :=
    mul_lt_mul_of_pos_left hreg hα
  linarith

end StrictConvex

/-! ### Gâteaux differentiability, Euler--Lagrange equation, and variational Bregman gap -/

section EulerLagrange

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [IsSmoothNorm X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]

/-- For `1 < p` and `1 < r`, `bregmanTikhonovFunctional p r x₀ A b α` is Gâteaux differentiable
everywhere with directional derivative
`(α • (dualityMapP p x - dualityMapP p x₀) -
  ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) h`. -/
theorem hasDerivAt_bregmanTikhonovFunctional_add_smul {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ) (x h : X) :
    HasDerivAt (fun t : ℝ ↦ bregmanTikhonovFunctional p r x₀ A b α (x + t • h))
      ((α • (dualityMapP p x - dualityMapP p x₀) -
        ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) h) 0 := by
  have h1 := hasDerivAt_norm_rpow_div_add_smul hr (b - A (x - x₀)) (-A h)
  have h1_fun : (fun t : ℝ ↦ ‖b - A (x + t • h - x₀)‖ ^ r / r) =
      fun t : ℝ ↦ ‖(b - A (x - x₀)) + t • (-A h)‖ ^ r / r := by
    ext t
    have hsub : b - A (x + t • h - x₀) = (b - A (x - x₀)) + t • (-A h) := by
      have hx : x + t • h - x₀ = (x - x₀) + t • h := by abel
      rw [hx, map_add, map_smul, smul_neg]
      abel
    rw [hsub]
  rw [← h1_fun] at h1
  have h2 := HasDerivAt.const_mul α (hasDerivAt_bregmanDist_left_add_smul hp x x₀ h)
  have hsum := h1.add h2
  have hfun : (fun t : ℝ ↦ bregmanTikhonovFunctional p r x₀ A b α (x + t • h)) =
      fun t : ℝ ↦ ‖b - A (x + t • h - x₀)‖ ^ r / r + α * bregmanDist p (x + t • h) x₀ := by
    ext t
    exact bregmanTikhonovFunctional_def p r x₀ A b α (x + t • h)
  have hval : dualityMapP r (b - A (x - x₀)) (-A h) +
      α * (dualityMapP p x - dualityMapP p x₀) h =
      (α • (dualityMapP p x - dualityMapP p x₀) -
        ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) h := by
    simp only [sub_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, map_neg]
    ring
  rw [hfun, ← hval]
  exact hsum

/-- **Exact variational Bregman identity**: whenever `x` satisfies the Euler--Lagrange equation
`α • (dualityMapP p x - dualityMapP p x₀) =
  ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))`,
the functional difference `Φ_α z - Φ_α x` splits exactly as the sum of the residual Bregman
distance in `Y` and `α` times `bregmanDist p z x`. -/
theorem bregmanTikhonovFunctional_sub_eq_add_bregmanDist {p r : ℝ} {x₀ : X} {A : X →L[ℝ] Y}
    {b : Y} {α : ℝ} {x : X}
    (heuler : α • (dualityMapP p x - dualityMapP p x₀) =
      ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) (z : X) :
    bregmanTikhonovFunctional p r x₀ A b α z - bregmanTikhonovFunctional p r x₀ A b α x =
      bregmanDist r (b - A (z - x₀)) (b - A (x - x₀)) + α * bregmanDist p z x := by
  have heval : α * (dualityMapP p x - dualityMapP p x₀) (z - x) =
      dualityMapP r (b - A (x - x₀)) (A (z - x)) := by
    have h := congrArg (fun f : StrongDual ℝ X ↦ f (z - x)) heuler
    simpa only [smul_apply, smul_eq_mul, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply] using h
  have hsubY : (b - A (z - x₀)) - (b - A (x - x₀)) = -A (z - x) := by
    calc
      (b - A (z - x₀)) - (b - A (x - x₀)) = A (x - x₀) - A (z - x₀) := by abel
      _ = A ((x - x₀) - (z - x₀)) := (map_sub A _ _).symm
      _ = A (-(z - x)) := by congr 1; abel
      _ = -A (z - x) := map_neg A _
  have hDY : bregmanDist r (b - A (z - x₀)) (b - A (x - x₀)) =
      ‖b - A (z - x₀)‖ ^ r / r - ‖b - A (x - x₀)‖ ^ r / r +
        dualityMapP r (b - A (x - x₀)) (A (z - x)) := by
    rw [bregmanDist_def, hsubY, map_neg]
    ring
  have h3 := bregmanDist_three_point p z x x₀
  have hneg : (dualityMapP p x - dualityMapP p x₀) (x - z) =
      -((dualityMapP p x - dualityMapP p x₀) (z - x)) := by
    rw [← map_neg, neg_sub]
  rw [hneg] at h3
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def, hDY]
  have hDX : bregmanDist p z x =
      bregmanDist p z x₀ - bregmanDist p x x₀ - (dualityMapP p x - dualityMapP p x₀) (z - x) := by
    linarith
  rw [hDX, mul_sub, mul_sub, heval]
  ring

/-- **Variational Bregman gap inequality**: for `1 < r`, if `x` satisfies the Euler--Lagrange
equation `α • (dualityMapP p x - dualityMapP p x₀) =
  ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))`, then for every `z : X`,
`α * bregmanDist p z x ≤ Φ_α z - Φ_α x`. -/
theorem bregmanTikhonovFunctional_sub_ge_bregmanDist {p r : ℝ} (hr : 1 < r) {x₀ : X}
    {A : X →L[ℝ] Y} {b : Y} {α : ℝ} {x : X}
    (heuler : α • (dualityMapP p x - dualityMapP p x₀) =
      ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) (z : X) :
    α * bregmanDist p z x ≤
      bregmanTikhonovFunctional p r x₀ A b α z - bregmanTikhonovFunctional p r x₀ A b α x := by
  rw [bregmanTikhonovFunctional_sub_eq_add_bregmanDist heuler z]
  linarith [bregmanDist_nonneg hr (b - A (z - x₀)) (b - A (x - x₀))]

/-- **First-order Euler--Lagrange optimality characterization**: for `1 < p`, `1 < r`, and
`0 ≤ α`, a point `x : X` minimizes `bregmanTikhonovFunctional p r x₀ A b α` globally if and only
if it satisfies the Euler--Lagrange equation
`α • (dualityMapP p x - dualityMapP p x₀) =
  ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))`. -/
theorem isMinOn_bregmanTikhonovFunctional_iff_euler {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {x₀ : X} {A : X →L[ℝ] Y} {b : Y} {α : ℝ} (hα : 0 ≤ α) {x : X} :
    IsMinOn (bregmanTikhonovFunctional p r x₀ A b α) Set.univ x ↔
      α • (dualityMapP p x - dualityMapP p x₀) =
        ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀))) := by
  constructor
  · intro hmin
    rw [← sub_eq_zero]
    ext h
    have hloc : IsLocalMin (fun t : ℝ ↦ bregmanTikhonovFunctional p r x₀ A b α (x + t • h)) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simpa only [zero_smul, add_zero] using isMinOn_univ_iff.mp hmin (x + t • h)
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_bregmanTikhonovFunctional_add_smul hp hr x₀ A b α x h)
  · intro heuler
    rw [isMinOn_univ_iff]
    intro z
    have hgap := bregmanTikhonovFunctional_sub_ge_bregmanDist hr heuler z
    have hnonneg : 0 ≤ α * bregmanDist p z x := mul_nonneg hα (bregmanDist_nonneg hp z x)
    linarith

end EulerLagrange

/-! ### Existence and uniqueness on smooth uniformly convex Banach spaces -/

section ExistenceUniqueness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [IsSmoothNorm X] [UniformConvexSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Existence and uniqueness of the Bregman-regularized Tikhonov minimizer**: on a smooth
uniformly convex real Banach space `X`, for `1 < p`, `1 < r`, and `0 < α`,
`bregmanTikhonovFunctional p r x₀ A b α` attains its global minimum at a unique point `x : X`. -/
theorem existsUnique_isMinOn_bregmanTikhonovFunctional {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (x₀ : X) (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    ∃! x : X, IsMinOn (bregmanTikhonovFunctional p r x₀ A b α) Set.univ x := by
  let Φ : X → ℝ := bregmanTikhonovFunctional p r x₀ A b α
  have hΦ_cont : Continuous Φ := continuous_bregmanTikhonovFunctional hp hr x₀ A b α
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_bregmanTikhonovFunctional hp hr x₀ A b hα.le
  let S : Set X := {x : X | Φ x ≤ ‖b‖ ^ r / r}
  have hx₀ : x₀ ∈ S := by simp [S, Φ]
  have hS_closed : IsClosed S := isClosed_le hΦ_cont continuous_const
  have hS_conv : Convex ℝ S := by
    simpa only [S, mem_univ, true_and] using hΦ_conv.convex_le (‖b‖ ^ r / r)
  have hS_bdd : Bornology.IsBounded S := by
    refine (isBounded_sublevel_bregmanDist_left hp x₀ ((‖b‖ ^ r / r) / α)).subset fun x hx ↦ ?_
    have hmem : Φ x ≤ ‖b‖ ^ r / r := hx
    have hres : 0 ≤ ‖b - A (x - x₀)‖ ^ r / r :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
    have hmul : α * bregmanDist p x x₀ ≤ ‖b‖ ^ r / r := by
      dsimp only [Φ] at hmem
      rw [bregmanTikhonovFunctional_def] at hmem
      linarith
    exact (le_div_iff₀' hα).mpr hmul
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have himg_ne : (Φ '' S).Nonempty := ⟨Φ x₀, x₀, hx₀, rfl⟩
  have himg_bdd : BddBelow (Φ '' S) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact bregmanTikhonovFunctional_nonneg hp hr x₀ A b hα.le x⟩
  let m : ℝ := sInf (Φ '' S)
  let T : ℕ → Set X := fun n ↦ S ∩ {x : X | Φ x ≤ m + 1 / ((n : ℝ) + 1)}
  have hT_ne : ∀ n : ℕ, (T n).Nonempty := fun n ↦ by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨x, hxS, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt himg_ne hlt
    exact ⟨x, hxS, hxlt.le⟩
  have hT_closed : ∀ n : ℕ, IsClosed (T n) := fun n ↦
    hS_closed.inter (isClosed_le hΦ_cont continuous_const)
  have hT_conv : ∀ n : ℕ, Convex ℝ (T n) := fun n ↦ by
    refine hS_conv.inter ?_
    simpa only [mem_univ, true_and] using hΦ_conv.convex_le (m + 1 / ((n : ℝ) + 1))
  have hT_bdd : ∀ n : ℕ, Bornology.IsBounded (T n) := fun n ↦
    hS_bdd.subset inter_subset_left
  let K : ℕ → Set (WeakSpace ℝ X) := fun n ↦ toWeakSpace ℝ X '' T n
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n ↦ (hT_ne n).image _
  have hK_compact : ∀ n : ℕ, IsCompact (K n) := fun n ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl
      (hT_closed n) (hT_conv n) (hT_bdd n)
  have hK_anti : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n ↦ by
    refine image_mono (inter_subset_inter_right S fun x hx ↦ ?_)
    have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      omega
    exact hx.trans (add_le_add_right h1 m)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_compact 0) (fun n ↦ (hK_compact n).isClosed)
  let xStar : X := (toWeakSpace ℝ X).symm w
  have hxStar_mem : ∀ n : ℕ, xStar ∈ T n := fun n ↦ by
    obtain ⟨y, hy, hyw⟩ := mem_iInter.mp hw n
    have hyx : y = xStar := by
      dsimp only [xStar]
      rw [← hyw, LinearEquiv.symm_apply_apply]
    rwa [← hyx]
  have hxStar_le_m : Φ xStar ≤ m := by
    have hlim : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hxStar_mem n).2)
  have hxStar_min : IsMinOn Φ Set.univ xStar := by
    intro z _
    by_cases hz : z ∈ S
    · exact hxStar_le_m.trans (csInf_le himg_bdd ⟨z, hz, rfl⟩)
    · have hzgt : ‖b‖ ^ r / r < Φ z := lt_of_not_ge hz
      exact (hxStar_mem 0).1.trans hzgt.le
  refine ⟨xStar, hxStar_min, fun y hy ↦ ?_⟩
  by_contra hne
  have heq : Φ y = Φ xStar := le_antisymm (hy (mem_univ xStar)) (hxStar_min (mem_univ y))
  have hlt := (strictConvexOn_bregmanTikhonovFunctional hp hr x₀ A b hα).2
    (mem_univ y) (mem_univ xStar) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hmid : Φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) < Φ xStar := by linarith
  exact (isMinOn_univ_iff.mp hxStar_min _).not_gt hmid

/-- **Existence and uniqueness for the Bregman--Tikhonov Euler--Lagrange equation**: on a smooth
uniformly convex real Banach space `X` and smooth real seminormed space `Y`, for `1 < p`, `1 < r`,
and `0 < α`, there is a unique `x : X` solving
`α • (dualityMapP p x - dualityMapP p x₀) =
  ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))`. -/
theorem existsUnique_bregmanTikhonov_euler [IsSmoothNorm Y] {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (x₀ : X) (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    ∃! x : X, α • (dualityMapP p x - dualityMapP p x₀) =
      ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀))) := by
  simpa only [isMinOn_bregmanTikhonovFunctional_iff_euler hp hr hα.le] using
    existsUnique_isMinOn_bregmanTikhonovFunctional hp hr x₀ A b hα

/-! ### Canonical minimizer, residual, monotonicity, continuity, and asymptotics -/

/-- The canonical **Bregman-regularized Tikhonov minimizer** as a function of the regularization
parameter `α : ℝ` (equal to the unique global minimizer of `bregmanTikhonovFunctional p r x₀ A b α`
whenever `1 < p`, `1 < r`, and `0 < α`, and defaulting to `x₀` outside that domain). -/
noncomputable def bregmanTikhonovMinimizer (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y)
    (α : ℝ) : X := by
  classical
  exact if h : 1 < p ∧ 1 < r ∧ 0 < α then
    (existsUnique_isMinOn_bregmanTikhonovFunctional h.1 h.2.1 x₀ A b h.2.2).choose
  else x₀

/-- The **Bregman--Tikhonov residual norm** `‖b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀)‖`
associated with the canonical minimizer at regularization parameter `α`. -/
noncomputable def bregmanTikhonovResidual (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y)
    (α : ℝ) : ℝ :=
  ‖b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀)‖

/-- Defining norm formula for `NormedSpace.bregmanTikhonovResidual`. -/
theorem bregmanTikhonovResidual_def (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ) :
    bregmanTikhonovResidual p r x₀ A b α =
      ‖b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀)‖ := by
  rfl

/-- The Bregman--Tikhonov residual norm is always nonnegative. -/
theorem bregmanTikhonovResidual_nonneg (p r : ℝ) (x₀ : X) (A : X →L[ℝ] Y) (b : Y) (α : ℝ) :
    0 ≤ bregmanTikhonovResidual p r x₀ A b α :=
  norm_nonneg _

/-- For `1 < p`, `1 < r`, and `0 < α`, `bregmanTikhonovMinimizer p r x₀ A b α` is a global
minimizer of `bregmanTikhonovFunctional p r x₀ A b α`. -/
theorem isMinOn_bregmanTikhonovMinimizer {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    IsMinOn (bregmanTikhonovFunctional p r x₀ A b α) Set.univ
      (bregmanTikhonovMinimizer p r x₀ A b α) := by
  have h : 1 < p ∧ 1 < r ∧ 0 < α := ⟨hp, hr, hα⟩
  have hdef : bregmanTikhonovMinimizer p r x₀ A b α =
      (existsUnique_isMinOn_bregmanTikhonovFunctional hp hr x₀ A b hα).choose := by
    rw [bregmanTikhonovMinimizer, dite_eq_left_of_eq_true (eq_true h)]
  rw [hdef]
  exact (existsUnique_isMinOn_bregmanTikhonovFunctional hp hr x₀ A b hα).choose_spec.1

/-- Any global minimizer of `bregmanTikhonovFunctional p r x₀ A b α` (`1 < p`, `1 < r`, `0 < α`)
equals `bregmanTikhonovMinimizer p r x₀ A b α`. -/
theorem eq_bregmanTikhonovMinimizer_of_isMinOn {p r : ℝ} (hp : 1 < p) (hr : 1 < r) {x₀ : X}
    {A : X →L[ℝ] Y} {b : Y} {α : ℝ} (hα : 0 < α) {x : X}
    (hx : IsMinOn (bregmanTikhonovFunctional p r x₀ A b α) Set.univ x) :
    x = bregmanTikhonovMinimizer p r x₀ A b α := by
  have h : 1 < p ∧ 1 < r ∧ 0 < α := ⟨hp, hr, hα⟩
  have hdef : bregmanTikhonovMinimizer p r x₀ A b α =
      (existsUnique_isMinOn_bregmanTikhonovFunctional hp hr x₀ A b hα).choose := by
    rw [bregmanTikhonovMinimizer, dite_eq_left_of_eq_true (eq_true h)]
  rw [hdef]
  exact (existsUnique_isMinOn_bregmanTikhonovFunctional hp hr x₀ A b hα).choose_spec.2 x hx

/-- For `1 < p`, `1 < r`, and `0 < α` with smooth `Y`, `bregmanTikhonovMinimizer p r x₀ A b α`
satisfies the Euler--Lagrange equation. -/
theorem bregmanTikhonovMinimizer_euler [IsSmoothNorm Y] {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (x₀ : X) (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    α • (dualityMapP p (bregmanTikhonovMinimizer p r x₀ A b α) - dualityMapP p x₀) =
      ContinuousLinearMap.precomp ℝ A
        (dualityMapP r (b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀))) :=
  (isMinOn_bregmanTikhonovFunctional_iff_euler hp hr hα.le).mp
    (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα)

/-- Any solution of the Euler--Lagrange equation for `1 < p`, `1 < r`, and `0 < α` with smooth `Y`
equals `bregmanTikhonovMinimizer p r x₀ A b α`. -/
theorem eq_bregmanTikhonovMinimizer_of_euler [IsSmoothNorm Y] {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {x₀ : X} {A : X →L[ℝ] Y} {b : Y} {α : ℝ} (hα : 0 < α) {x : X}
    (heuler : α • (dualityMapP p x - dualityMapP p x₀) =
      ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x - x₀)))) :
    x = bregmanTikhonovMinimizer p r x₀ A b α :=
  eq_bregmanTikhonovMinimizer_of_isMinOn hp hr hα
    ((isMinOn_bregmanTikhonovFunctional_iff_euler hp hr hα.le).mpr heuler)

/-- When the target is `0`, the Bregman--Tikhonov minimizer equals the anchor `x₀`. -/
theorem bregmanTikhonovMinimizer_zero_rhs {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) :
    bregmanTikhonovMinimizer p r x₀ A 0 α = x₀ := by
  symm
  refine eq_bregmanTikhonovMinimizer_of_isMinOn hp hr hα (isMinOn_univ_iff.mpr fun z ↦ ?_)
  rw [bregmanTikhonovFunctional_self, norm_zero, Real.zero_rpow (by linarith : r ≠ 0), zero_div]
  exact bregmanTikhonovFunctional_nonneg hp hr x₀ A 0 hα.le z

/-- Upper bound on the Bregman penalty of the canonical minimizer: for `1 < p`, `1 < r`, and
`0 < α`, `bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α) x₀ ≤ (‖b‖ ^ r / r) / α`. -/
theorem bregmanDist_bregmanTikhonovMinimizer_le {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α) x₀ ≤ (‖b‖ ^ r / r) / α := by
  have hmin := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα) x₀
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_self] at hmin
  have hres : 0 ≤ ‖b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀)‖ ^ r / r :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
  exact (le_div_iff₀' hα).mpr (by linarith)

/-- The Bregman--Tikhonov residual never exceeds `‖b‖` for `1 < p`, `1 < r`, and `0 < α`. -/
theorem bregmanTikhonovResidual_le_norm {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α) :
    bregmanTikhonovResidual p r x₀ A b α ≤ ‖b‖ := by
  have hr_pos : 0 < r := by linarith
  have hmin := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα) x₀
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_self] at hmin
  have hpen : 0 ≤ α * bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α) x₀ :=
    mul_nonneg hα.le (bregmanDist_nonneg hp _ x₀)
  have hpow : bregmanTikhonovResidual p r x₀ A b α ^ r ≤ ‖b‖ ^ r := by
    rw [bregmanTikhonovResidual_def]
    have hdiv : ‖b - A (bregmanTikhonovMinimizer p r x₀ A b α - x₀)‖ ^ r / r ≤ ‖b‖ ^ r / r := by
      linarith
    exact (div_le_div_iff_of_pos_right hr_pos).mp hdiv
  exact (Real.rpow_le_rpow_iff (bregmanTikhonovResidual_nonneg _ _ _ _ _ _) (norm_nonneg b)
    hr_pos).mp hpow

/-- For `1 < p` and `1 < r`, the Bregman distance `α ↦ bregmanDist p (x α) x₀` from the canonical
minimizer to the anchor is antitone on `(0, ∞)`. -/
theorem antitoneOn_bregmanDist_bregmanTikhonovMinimizer {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (x₀ : X) (A : X →L[ℝ] Y) (b : Y) :
    AntitoneOn (fun α ↦ bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α) x₀) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα₁)
      (bregmanTikhonovMinimizer p r x₀ A b α₂)
    have h2 := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα₂)
      (bregmanTikhonovMinimizer p r x₀ A b α₁)
    rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def] at h1 h2
    have hprod : 0 ≤ (α₂ - α₁) *
        (bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₁) x₀ -
          bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₂) x₀) := by
      nlinarith
    have hsub : 0 ≤ bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₁) x₀ -
        bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₂) x₀ :=
      nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith

/-- For `1 < p` and `1 < r`, the residual norm `α ↦ bregmanTikhonovResidual p r x₀ A b α` is
monotone on `(0, ∞)`. -/
theorem monotoneOn_bregmanTikhonovResidual {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) :
    MonotoneOn (bregmanTikhonovResidual p r x₀ A b) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hle
  have hr_pos : 0 < r := by linarith
  have h1 := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα₁)
    (bregmanTikhonovMinimizer p r x₀ A b α₂)
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def] at h1
  have hD : bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₂) x₀ ≤
      bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₁) x₀ :=
    antitoneOn_bregmanDist_bregmanTikhonovMinimizer hp hr x₀ A b hα₁ hα₂ hle
  have hαD : α₁ * bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₂) x₀ ≤
      α₁ * bregmanDist p (bregmanTikhonovMinimizer p r x₀ A b α₁) x₀ :=
    mul_le_mul_of_nonneg_left hD (le_of_lt hα₁)
  have hdiv : bregmanTikhonovResidual p r x₀ A b α₁ ^ r / r ≤
      bregmanTikhonovResidual p r x₀ A b α₂ ^ r / r := by
    rw [bregmanTikhonovResidual_def, bregmanTikhonovResidual_def]
    linarith
  have hpow : bregmanTikhonovResidual p r x₀ A b α₁ ^ r ≤
      bregmanTikhonovResidual p r x₀ A b α₂ ^ r :=
    (div_le_div_iff_of_pos_right hr_pos).mp hdiv
  exact (Real.rpow_le_rpow_iff (bregmanTikhonovResidual_nonneg _ _ _ _ _ _)
    (bregmanTikhonovResidual_nonneg _ _ _ _ _ _) hr_pos).mp hpow

/-- For `1 < p` and `1 < r`, the canonical Bregman--Tikhonov minimizer depends continuously on
`α ∈ (0, ∞)`. -/
theorem continuousOn_bregmanTikhonovMinimizer {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) :
    ContinuousOn (bregmanTikhonovMinimizer p r x₀ A b) (Set.Ioi 0) := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀ := hα₀
  let x : ℝ → X := bregmanTikhonovMinimizer p r x₀ A b
  change Tendsto x (𝓝[Set.Ioi 0] α₀) (𝓝 (x α₀))
  rw [tendsto_iff_bregmanDist_tendsto_zero hp]
  let M : ℝ := (‖b‖ ^ r / r) / (α₀ / 2) + bregmanDist p (x α₀) x₀
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (div_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg b) r) (by linarith))
      (by linarith)) (bregmanDist_nonneg hp (x α₀) x₀)
  have hlim : Tendsto (fun α : ℝ ↦ |α₀ - α| * (M / α₀)) (𝓝[Set.Ioi 0] α₀) (𝓝 0) := by
    have hcont : Continuous (fun α : ℝ ↦ |α₀ - α| * (M / α₀)) :=
      (continuous_const.sub continuous_id).abs.mul continuous_const
    simpa only [sub_self, abs_zero, zero_mul] using
      (hcont.tendsto α₀).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun α ↦ bregmanDist_nonneg hp (x α) (x α₀)) ?_ hlim
  have hev : ∀ᶠ α : ℝ in 𝓝[Set.Ioi 0] α₀, α₀ / 2 < α :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hα₀_pos))
  filter_upwards [hev] with α hα_gt
  have hα_pos : 0 < α := (half_pos hα₀_pos).trans hα_gt
  have hgap := bregmanTikhonovFunctional_sub_ge_bregmanDist_of_isMinOn hp hr
    (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα₀_pos) (x α)
  have hminα := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα_pos) (x α₀)
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def] at hgap hminα
  have hdiff : α₀ * bregmanDist p (x α) (x α₀) ≤
      (α₀ - α) * (bregmanDist p (x α) x₀ - bregmanDist p (x α₀) x₀) := by
    linarith
  have hDα_le : bregmanDist p (x α) x₀ ≤ (‖b‖ ^ r / r) / (α₀ / 2) := by
    refine (bregmanDist_bregmanTikhonovMinimizer_le hp hr x₀ A b hα_pos).trans ?_
    exact div_le_div_of_nonneg_left
      (div_nonneg (Real.rpow_nonneg (norm_nonneg b) r) (by linarith)) (half_pos hα₀_pos) hα_gt.le
  have habs_D : |bregmanDist p (x α) x₀ - bregmanDist p (x α₀) x₀| ≤ M := by
    have hD1 : 0 ≤ bregmanDist p (x α) x₀ := bregmanDist_nonneg hp (x α) x₀
    have hD2 : 0 ≤ bregmanDist p (x α₀) x₀ := bregmanDist_nonneg hp (x α₀) x₀
    rw [abs_le]
    dsimp only [M]
    constructor <;> linarith
  have hbound : α₀ * bregmanDist p (x α) (x α₀) ≤ |α₀ - α| * M := by
    calc
      α₀ * bregmanDist p (x α) (x α₀)
          ≤ (α₀ - α) * (bregmanDist p (x α) x₀ - bregmanDist p (x α₀) x₀) := hdiff
      _ ≤ |(α₀ - α) * (bregmanDist p (x α) x₀ - bregmanDist p (x α₀) x₀)| := le_abs_self _
      _ = |α₀ - α| * |bregmanDist p (x α) x₀ - bregmanDist p (x α₀) x₀| := abs_mul _ _
      _ ≤ |α₀ - α| * M := mul_le_mul_of_nonneg_left habs_D (abs_nonneg _)
  have hdiv := (le_div_iff₀' hα₀_pos).mpr hbound
  simpa only [mul_div_assoc] using hdiv

/-- For `1 < p` and `1 < r`, the Bregman--Tikhonov residual norm depends continuously on
`α ∈ (0, ∞)`. -/
theorem continuousOn_bregmanTikhonovResidual {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) :
    ContinuousOn (bregmanTikhonovResidual p r x₀ A b) (Set.Ioi 0) := by
  have hfun : bregmanTikhonovResidual p r x₀ A b =
      (fun u : X ↦ ‖b - A (u - x₀)‖) ∘ bregmanTikhonovMinimizer p r x₀ A b := by
    ext α
    exact bregmanTikhonovResidual_def p r x₀ A b α
  have houter : Continuous (fun u : X ↦ ‖b - A (u - x₀)‖) :=
    (continuous_const.sub (A.continuous.comp (continuous_id.sub continuous_const))).norm
  rw [hfun]
  exact houter.comp_continuousOn (continuousOn_bregmanTikhonovMinimizer hp hr x₀ A b)

/-- As `α → ∞`, the canonical Bregman--Tikhonov minimizer converges in norm to the anchor `x₀`. -/
theorem tendsto_bregmanTikhonovMinimizer_atTop {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) :
    Tendsto (bregmanTikhonovMinimizer p r x₀ A b) atTop (𝓝 x₀) := by
  rw [tendsto_iff_bregmanDist_tendsto_zero hp]
  refine squeeze_zero'
    (Eventually.of_forall fun α ↦ bregmanDist_nonneg hp _ x₀)
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦
      bregmanDist_bregmanTikhonovMinimizer_le hp hr x₀ A b hα)
    (tendsto_const_nhds.div_atTop tendsto_id)

/-- As `α → ∞`, the Bregman--Tikhonov residual norm converges to `‖b‖`. -/
theorem tendsto_bregmanTikhonovResidual_atTop {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (x₀ : X)
    (A : X →L[ℝ] Y) (b : Y) :
    Tendsto (bregmanTikhonovResidual p r x₀ A b) atTop (𝓝 ‖b‖) := by
  have houter : Continuous (fun u : X ↦ ‖b - A (u - x₀)‖) :=
    (continuous_const.sub (A.continuous.comp (continuous_id.sub continuous_const))).norm
  have hcomp := (houter.tendsto x₀).comp (tendsto_bregmanTikhonovMinimizer_atTop hp hr x₀ A b)
  simpa only [Function.comp_def, sub_self, map_zero, sub_zero, ← bregmanTikhonovResidual_def] using
    hcomp

end ExistenceUniqueness

/-! ### Generalized discrepancy-principle root criterion -/

section DiscrepancyRoot

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [IsSmoothNorm X] [UniformConvexSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsSmoothNorm Y]

/-- **Generalized discrepancy-principle root criterion**: on a smooth uniformly convex real Banach
space `X` and smooth real normed space `Y`, let `1 < p`, `1 < r`, `μ < 1`, and `b ≠ 0`. If there
exists `C : ℝ` such that every `α > 0` with `μ * ‖b‖ ≤ bregmanTikhonovResidual p r x₀ A b α`
satisfies `‖b‖ ^ r ≤ C * α`, then there is a unique `α > 0` solving the discrepancy equation
`bregmanTikhonovResidual p r x₀ A b α = μ * ‖b‖`. -/
theorem existsUnique_bregmanTikhonovResidual_eq {p r μ : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hμ : μ < 1) (x₀ : X) (A : X →L[ℝ] Y) {b : Y} (hb : b ≠ 0)
    (hC : ∃ C : ℝ, ∀ α : ℝ, 0 < α →
      μ * ‖b‖ ≤ bregmanTikhonovResidual p r x₀ A b α → ‖b‖ ^ r ≤ C * α) :
    ∃! α : ℝ, 0 < α ∧ bregmanTikhonovResidual p r x₀ A b α = μ * ‖b‖ := by
  let ρ : ℝ → ℝ := bregmanTikhonovResidual p r x₀ A b
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hμb_lt : μ * ‖b‖ < ‖b‖ := by nlinarith
  have hex_high : ∃ α₂ : ℝ, 0 < α₂ ∧ μ * ‖b‖ < ρ α₂ := by
    have hev1 : ∀ᶠ α : ℝ in atTop, 0 < α := eventually_gt_atTop 0
    have hev2 : ∀ᶠ α : ℝ in atTop, μ * ‖b‖ < ρ α :=
      (tendsto_bregmanTikhonovResidual_atTop hp hr x₀ A b).eventually (Ioi_mem_nhds hμb_lt)
    exact (hev1.and hev2).exists
  have hex_low : ∃ α₁ : ℝ, 0 < α₁ ∧ ρ α₁ < μ * ‖b‖ := by
    by_contra hno
    push Not at hno
    obtain ⟨C, hC_spec⟩ := hC
    have hbr_pos : 0 < ‖b‖ ^ r := Real.rpow_pos_of_pos hb_pos r
    let α : ℝ := ‖b‖ ^ r / (2 * (|C| + 1))
    have hden_pos : 0 < 2 * (|C| + 1) := by positivity
    have hα_pos : 0 < α := div_pos hbr_pos hden_pos
    have hle := hC_spec α hα_pos (hno α hα_pos)
    have hCα : C * α < ‖b‖ ^ r := by
      have h1 : C * α ≤ |C| * α := mul_le_mul_of_nonneg_right (le_abs_self C) hα_pos.le
      have h2 : |C| * α < (|C| + 1) * α := by nlinarith
      have h3 : (|C| + 1) * α = ‖b‖ ^ r / 2 := by
        dsimp only [α]
        field_simp [hden_pos.ne']
      linarith
    linarith
  obtain ⟨α₁, hα₁_pos, hρ₁⟩ := hex_low
  obtain ⟨α₂, hα₂_pos, hρ₂⟩ := hex_high
  have hα₁₂ : α₁ < α₂ := by
    by_contra hge
    push Not at hge
    have hmono := monotoneOn_bregmanTikhonovResidual hp hr x₀ A b hα₂_pos hα₁_pos hge
    linarith
  have hsub : Set.Icc α₁ α₂ ⊆ Set.Ioi 0 := fun α hα ↦ hα₁_pos.trans_le hα.1
  have hcont_Icc : ContinuousOn ρ (Set.Icc α₁ α₂) :=
    (continuousOn_bregmanTikhonovResidual hp hr x₀ A b).mono hsub
  obtain ⟨αStar, hαStar_mem, hαStar_eq⟩ :=
    intermediate_value_Icc hα₁₂.le hcont_Icc ⟨hρ₁.le, hρ₂.le⟩
  refine ⟨αStar, ⟨hsub hαStar_mem, hαStar_eq⟩, fun α ⟨hα_pos, hα_eq⟩ ↦ ?_⟩
  have hαStar_pos : 0 < αStar := hsub hαStar_mem
  let x₁ : X := bregmanTikhonovMinimizer p r x₀ A b α
  let x₂ : X := bregmanTikhonovMinimizer p r x₀ A b αStar
  have hnorm_eq : ‖b - A (x₁ - x₀)‖ = ‖b - A (x₂ - x₀)‖ := by
    have h1 : ρ α = ρ αStar := hα_eq.trans hαStar_eq.symm
    simpa only [ρ, bregmanTikhonovResidual_def] using h1
  have hmin1 := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hα_pos) x₂
  have hmin2 := isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hαStar_pos) x₁
  rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def] at hmin1 hmin2
  have hD_le1 : bregmanDist p x₁ x₀ ≤ bregmanDist p x₂ x₀ := by
    have h : α * bregmanDist p x₁ x₀ ≤ α * bregmanDist p x₂ x₀ := by
      dsimp only [x₁, x₂] at hnorm_eq ⊢
      rw [hnorm_eq] at hmin1
      linarith
    exact le_of_mul_le_mul_left h hα_pos
  have hD_le2 : bregmanDist p x₂ x₀ ≤ bregmanDist p x₁ x₀ := by
    have h : αStar * bregmanDist p x₂ x₀ ≤ αStar * bregmanDist p x₁ x₀ := by
      dsimp only [x₁, x₂] at hnorm_eq ⊢
      rw [hnorm_eq] at hmin2
      linarith
    exact le_of_mul_le_mul_left h hαStar_pos
  have hD_eq : bregmanDist p x₁ x₀ = bregmanDist p x₂ x₀ := le_antisymm hD_le1 hD_le2
  have hx₁_min₂ : IsMinOn (bregmanTikhonovFunctional p r x₀ A b αStar) Set.univ x₁ := by
    rw [isMinOn_univ_iff]
    intro z
    have hval : bregmanTikhonovFunctional p r x₀ A b αStar x₁ =
        bregmanTikhonovFunctional p r x₀ A b αStar x₂ := by
      rw [bregmanTikhonovFunctional_def, bregmanTikhonovFunctional_def, hnorm_eq, hD_eq]
    rw [hval]
    exact isMinOn_univ_iff.mp (isMinOn_bregmanTikhonovMinimizer hp hr x₀ A b hαStar_pos) z
  have hx_eq : x₁ = x₂ := eq_bregmanTikhonovMinimizer_of_isMinOn hp hr hαStar_pos hx₁_min₂
  have he1 := bregmanTikhonovMinimizer_euler hp hr x₀ A b hα_pos
  have he2 := bregmanTikhonovMinimizer_euler hp hr x₀ A b hαStar_pos
  change α • (dualityMapP p x₁ - dualityMapP p x₀) =
    ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x₁ - x₀))) at he1
  change αStar • (dualityMapP p x₂ - dualityMapP p x₀) =
    ContinuousLinearMap.precomp ℝ A (dualityMapP r (b - A (x₂ - x₀))) at he2
  rw [hx_eq] at he1
  have hsmul : (α - αStar) • (dualityMapP p x₂ - dualityMapP p x₀) = 0 := by
    rw [sub_smul, he1, he2, sub_self]
  by_contra hne
  have hsub_ne : α - αStar ≠ 0 := sub_ne_zero.mpr hne
  have hJ_zero : dualityMapP p x₂ - dualityMapP p x₀ = 0 :=
    (smul_eq_zero.mp hsmul).resolve_left hsub_ne
  have hx₂_eq : x₂ = x₀ := dualityMapP_injective hp (sub_eq_zero.mp hJ_zero)
  have hρ_self : ρ αStar = ‖b‖ := by
    change ‖b - A (x₂ - x₀)‖ = ‖b‖
    rw [hx₂_eq, sub_self, map_zero, sub_zero]
  linarith [hαStar_eq]

end DiscrepancyRoot

/-! ### Explicit evaluation on `ℝ` -/

section RealExample

/-- Explicit closed-form evaluation on `ℝ`: for `p = r = 2`, anchor `0`, identity operator, and
`0 < α`, the Bregman--Tikhonov minimizer is `b / (1 + α)`. -/
theorem bregmanTikhonovMinimizer_real_id (b : ℝ) {α : ℝ} (hα : 0 < α) :
    bregmanTikhonovMinimizer 2 2 (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) b α = b / (1 + α) := by
  symm
  refine eq_bregmanTikhonovMinimizer_of_euler one_lt_two one_lt_two hα ?_
  ext
  simp only [smul_apply, dualityMapP_zero, sub_zero, smul_eq_mul,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.dualityMapP_apply, sub_self,
    Real.rpow_zero, one_mul, RCLike.inner_apply, conj_trivial]
  have h1α : 1 + α ≠ 0 := by linarith
  field_simp [h1α]
  ring

/-- Explicit residual evaluation on `ℝ`: for `p = r = 2`, anchor `0`, identity operator, and
`0 < α`, the Bregman--Tikhonov residual norm equals `α / (1 + α) * |b|`. -/
theorem bregmanTikhonovResidual_real_id (b : ℝ) {α : ℝ} (hα : 0 < α) :
    bregmanTikhonovResidual 2 2 (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) b α =
      α / (1 + α) * |b| := by
  rw [bregmanTikhonovResidual_def, bregmanTikhonovMinimizer_real_id b hα]
  simp only [sub_zero, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
  have h1α : 0 < 1 + α := by linarith
  have hsub : b - b / (1 + α) = α / (1 + α) * b := by
    field_simp [h1α.ne']
    ring
  rw [hsub, abs_mul, abs_of_pos (div_pos hα h1α)]

/-- Explicit discrepancy-principle root on `ℝ`: with `p = r = 2`, `x₀ = 0`, `A = id`, `b ≠ 0`,
and `0 < μ < 1`, the discrepancy-principle hypotheses of
`existsUnique_bregmanTikhonovResidual_eq` hold, yielding a unique positive discrepancy root. -/
theorem existsUnique_bregmanTikhonovResidual_eq_real_id {μ b : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hb : b ≠ 0) :
    ∃! α : ℝ, 0 < α ∧
      bregmanTikhonovResidual 2 2 (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) b α = μ * ‖b‖ := by
  refine existsUnique_bregmanTikhonovResidual_eq one_lt_two one_lt_two hμ1 0
    (ContinuousLinearMap.id ℝ ℝ) hb ⟨(1 - μ) / μ * ‖b‖ ^ (2 : ℝ), fun α hα hle ↦ ?_⟩
  rw [bregmanTikhonovResidual_real_id b hα] at hle
  rw [Real.norm_eq_abs] at hle ⊢
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have h1α : 0 < 1 + α := by linarith
  have hfrac : μ ≤ α / (1 + α) := le_of_mul_le_mul_right hle hb_pos
  have hμ_le : μ * (1 + α) ≤ α := (le_div_iff₀ h1α).mp hfrac
  have hα_ge : μ / (1 - μ) ≤ α := (div_le_iff₀ (by linarith : 0 < 1 - μ)).mpr (by linarith)
  have hmul : 1 ≤ (1 - μ) / μ * α := by
    have h1 : (1 - μ) / μ * (μ / (1 - μ)) ≤ (1 - μ) / μ * α :=
      mul_le_mul_of_nonneg_left hα_ge (div_nonneg (by linarith) hμ0.le)
    have hcancel : (1 - μ) / μ * (μ / (1 - μ)) = 1 := by
      field_simp [hμ0.ne', (sub_pos.mpr hμ1).ne']
    linarith
  have hpow_nonneg : 0 ≤ |b| ^ (2 : ℝ) := Real.rpow_nonneg hb_pos.le 2
  calc
    |b| ^ (2 : ℝ) = 1 * |b| ^ (2 : ℝ) := (one_mul _).symm
    _ ≤ ((1 - μ) / μ * α) * |b| ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hmul hpow_nonneg
    _ = (1 - μ) / μ * |b| ^ (2 : ℝ) * α := by ring

end RealExample

end NormedSpace
