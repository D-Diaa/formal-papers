/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dynamic Rosenbrock Linearization and Stiffness-Free Remainders

Banach-space theory of **dynamic Rosenbrock linearization** for an autonomous ordinary differential
equation `u'(t) = F(u(t))` around a reference state `u₀ ∈ E`, separating the local Fréchet
linearization from a stiffness-free nonlinear remainder whose differential vanishes at `u₀`:

1. **Dynamic Jacobian and nonlinear remainder** (`ODE.rosenbrockJacobian`,
   `ODE.rosenbrockRemainder`, `ODE.rosenbrock_split`): exact splitting
   `F u = rosenbrockJacobian F u₀ u + rosenbrockRemainder F u₀ u`, evaluation on constant and
   continuous linear fields, and **semilinear invariance** (`ODE.rosenbrockRemainder_add_clm`),
   showing that for any continuous linear operator `L : E →L[ℝ] E` and any `N : E → E`
   differentiable at `u₀`, the remainder of `F = L + N` is strictly independent of the stiff
   linear part `L`.
2. **Fréchet and trajectory derivatives** (`ODE.hasFDerivAt_rosenbrockRemainder`,
   `ODE.fderiv_rosenbrockRemainder`, `ODE.hasFDerivAt_rosenbrockRemainder_self`,
   `ODE.fderiv_rosenbrockRemainder_self`, `ODE.hasDerivAt_rosenbrockRemainder_comp`,
   `ODE.hasDerivAt_rosenbrockRemainder_comp_zero`, `ODE.deriv_rosenbrockRemainder_comp_zero`):
   exact differential away from `u₀`, vanishing Fréchet derivative at `u₀`, and vanishing time
   derivative at `τ = 0` along any differentiable trajectory `τ ↦ g_n(u(tₙ + τ))`.
3. **Stiffness-free local Lipschitz and sharp quadratic bounds**
   (`ODE.norm_rosenbrockRemainder_sub_le`, `ODE.norm_rosenbrockRemainder_sub_le_of_snd_fderiv`,
   `ODE.rosenbrockRemainder_sub_self_eq_integral`, `ODE.norm_rosenbrockRemainder_sub_self_le`,
   `ODE.norm_rosenbrockRemainder_sub_self_le_of_snd_fderiv`): local Lipschitz constant `L₂ * r` on
   `Metric.closedBall u₀ r` and sharp quadratic bound `(L₂ / 2) * ‖x - u₀‖ ^ 2` at `u₀`.
4. **Banach-space integral Taylor expansion and quadratic trajectory remainder**
   (`ODE.taylor_integral_remainder_of_hasDerivAt`, `ODE.norm_sub_taylorSum_le_of_hasDerivAt`,
   `ODE.taylor_integral_remainder_of_contDiffOn`, `ODE.norm_sub_taylorSum_le_of_contDiffOn`,
   `ODE.rosenbrockRemainder_comp_sub_eq_integral`, `ODE.norm_rosenbrockRemainder_comp_sub_le`,
   `ODE.norm_rosenbrockRemainder_comp_sub_le_of_contDiffOn`): exact Bochner integral Taylor formula
   for curves with explicit derivative chains or `C^{m+1}` regularity, specializing to the
   `O(|τ|^2)` bound `M₂ * |τ| ^ 2 / 2` for `g_n(u(tₙ + τ)) - g_n(u(tₙ))`.
5. **Nontrivial stiff separation and sharpness witnesses** (`ODE.stiffQuadraticField`,
   `ODE.rosenbrockRemainder_stiffQuadraticField`,
   `ODE.rosenbrockRemainder_stiffQuadraticField_indep`,
   `ODE.rosenbrockRemainder_stiffQuadraticField_sub_self`,
   `ODE.rosenbrockRemainder_stiffQuadraticField_ne_self`,
   `ODE.fderiv_rosenbrockRemainder_stiffQuadraticField_ne_zero`): concrete stiff quadratic model
   `F_λ(u) = -λ u + u^2` on `ℝ` confirming `λ`-independence, exact quadratic growth `(u - u₀)^2`
   achieving equality in the `(L₂ / 2) * ‖u - u₀‖ ^ 2` bound, and nondegeneracy away from `u₀`.

## Main declarations

* `ODE.rosenbrockJacobian`, `ODE.rosenbrockJacobian_def`,
  `ODE.rosenbrockJacobian_eq_of_hasFDerivAt`, `ODE.rosenbrockJacobian_clm`,
  `ODE.rosenbrockJacobian_const`, `ODE.rosenbrockJacobian_add`,
  `ODE.rosenbrockJacobian_add_clm`, `ODE.rosenbrockJacobian_smul`.
* `ODE.rosenbrockRemainder`, `ODE.rosenbrockRemainder_def`, `ODE.rosenbrock_split`,
  `ODE.rosenbrockRemainder_eq_of_hasFDerivAt`, `ODE.rosenbrockRemainder_clm`,
  `ODE.rosenbrockRemainder_const`, `ODE.rosenbrockRemainder_add_clm`.
* `ODE.hasFDerivAt_rosenbrockRemainder`, `ODE.differentiableAt_rosenbrockRemainder`,
  `ODE.fderiv_rosenbrockRemainder`, `ODE.hasFDerivAt_rosenbrockRemainder_self`,
  `ODE.fderiv_rosenbrockRemainder_self`, `ODE.hasDerivAt_rosenbrockRemainder_comp`,
  `ODE.hasDerivAt_rosenbrockRemainder_comp_zero`, `ODE.deriv_rosenbrockRemainder_comp_zero`.
* `ODE.norm_rosenbrockRemainder_sub_le`, `ODE.norm_rosenbrockRemainder_sub_le_of_snd_fderiv`,
  `ODE.rosenbrockRemainder_sub_self_eq_integral`, `ODE.norm_rosenbrockRemainder_sub_self_le`,
  `ODE.norm_rosenbrockRemainder_sub_self_le_of_snd_fderiv`.
* `ODE.taylor_integral_remainder_of_hasDerivAt`, `ODE.norm_sub_taylorSum_le_of_hasDerivAt`,
  `ODE.taylor_integral_remainder_of_contDiffOn`, `ODE.norm_sub_taylorSum_le_of_contDiffOn`,
  `ODE.rosenbrockRemainder_comp_sub_eq_integral`, `ODE.norm_rosenbrockRemainder_comp_sub_le`,
  `ODE.norm_rosenbrockRemainder_comp_sub_le_of_contDiffOn`.
* `ODE.stiffQuadraticField`, `ODE.stiffQuadraticField_def`,
  `ODE.rosenbrockJacobian_stiffQuadraticField`, `ODE.rosenbrockRemainder_stiffQuadraticField`,
  `ODE.rosenbrockRemainder_stiffQuadraticField_indep`,
  `ODE.fderiv_rosenbrockRemainder_stiffQuadraticField_self`,
  `ODE.rosenbrockRemainder_stiffQuadraticField_sub_self`,
  `ODE.rosenbrockRemainder_stiffQuadraticField_ne_self`,
  `ODE.fderiv_rosenbrockRemainder_stiffQuadraticField_ne_zero`.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set
open scoped Interval Nat Topology

namespace ODE

/-! ### 1. Dynamic Rosenbrock Jacobian and Nonlinear Remainder -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dynamic Rosenbrock Jacobian of an autonomous vector field `F : E → E` frozen at a reference
state `u₀ ∈ E`, given by the Fréchet derivative `fderiv ℝ F u₀`. -/
def rosenbrockJacobian (F : E → E) (u₀ : E) : E →L[ℝ] E :=
  fderiv ℝ F u₀

/-- Defining identity for `ODE.rosenbrockJacobian`. -/
theorem rosenbrockJacobian_def (F : E → E) (u₀ : E) :
    rosenbrockJacobian F u₀ = fderiv ℝ F u₀ := rfl

/-- If `F` has Fréchet derivative `J` at `u₀`, then `rosenbrockJacobian F u₀ = J`. -/
theorem rosenbrockJacobian_eq_of_hasFDerivAt {F : E → E} {J : E →L[ℝ] E} {u₀ : E}
    (hF : HasFDerivAt F J u₀) : rosenbrockJacobian F u₀ = J :=
  hF.fderiv

@[simp, grind =]
theorem rosenbrockJacobian_clm (L : E →L[ℝ] E) (u₀ : E) :
    rosenbrockJacobian (fun u ↦ L u) u₀ = L :=
  L.hasFDerivAt.fderiv

@[simp]
theorem rosenbrockJacobian_const (c u₀ : E) :
    rosenbrockJacobian (fun _ ↦ c) u₀ = 0 :=
  (hasFDerivAt_const c u₀).fderiv

/-- Additivity of the dynamic Rosenbrock Jacobian at a common point of differentiability. -/
theorem rosenbrockJacobian_add {F₁ F₂ : E → E} {u₀ : E}
    (hF₁ : DifferentiableAt ℝ F₁ u₀) (hF₂ : DifferentiableAt ℝ F₂ u₀) :
    rosenbrockJacobian (fun u ↦ F₁ u + F₂ u) u₀ =
      rosenbrockJacobian F₁ u₀ + rosenbrockJacobian F₂ u₀ :=
  fderiv_fun_add hF₁ hF₂

/-- Dynamic Jacobian of a semilinear field `u ↦ L u + N u`: `J(L + N, u₀) = L + DN(u₀)` whenever
`N` is differentiable at `u₀`. -/
theorem rosenbrockJacobian_add_clm (L : E →L[ℝ] E) {N : E → E} {u₀ : E}
    (hN : DifferentiableAt ℝ N u₀) :
    rosenbrockJacobian (fun u ↦ L u + N u) u₀ = L + rosenbrockJacobian N u₀ := by
  rw [rosenbrockJacobian_add L.differentiableAt hN, rosenbrockJacobian_clm]

/-- Scalar homogeneity of the dynamic Rosenbrock Jacobian at a point of differentiability. -/
theorem rosenbrockJacobian_smul (c : ℝ) {F : E → E} {u₀ : E} (hF : DifferentiableAt ℝ F u₀) :
    rosenbrockJacobian (fun u ↦ c • F u) u₀ = c • rosenbrockJacobian F u₀ :=
  fderiv_const_smul hF c

/-- Dynamic Rosenbrock nonlinear remainder `g_n(u) = F(u) - DF(u₀)(u)` obtained by subtracting
the frozen Fréchet linearization at `u₀` from `F`. -/
def rosenbrockRemainder (F : E → E) (u₀ u : E) : E :=
  F u - rosenbrockJacobian F u₀ u

/-- Defining identity for `ODE.rosenbrockRemainder`. -/
theorem rosenbrockRemainder_def (F : E → E) (u₀ u : E) :
    rosenbrockRemainder F u₀ u = F u - rosenbrockJacobian F u₀ u := rfl

/-- Exact Rosenbrock splitting identity: `F u = J(F, u₀)(u) + g(F, u₀)(u)`. -/
theorem rosenbrock_split (F : E → E) (u₀ u : E) :
    F u = rosenbrockJacobian F u₀ u + rosenbrockRemainder F u₀ u := by
  rw [rosenbrockRemainder_def, add_sub_cancel]

/-- Evaluation of `ODE.rosenbrockRemainder` when `F` has known Fréchet derivative `J` at `u₀`. -/
theorem rosenbrockRemainder_eq_of_hasFDerivAt {F : E → E} {J : E →L[ℝ] E} {u₀ : E}
    (hF : HasFDerivAt F J u₀) (u : E) :
    rosenbrockRemainder F u₀ u = F u - J u := by
  rw [rosenbrockRemainder_def, rosenbrockJacobian_eq_of_hasFDerivAt hF]

@[simp, grind =]
theorem rosenbrockRemainder_clm (L : E →L[ℝ] E) (u₀ u : E) :
    rosenbrockRemainder (fun v ↦ L v) u₀ u = 0 := by
  rw [rosenbrockRemainder_def, rosenbrockJacobian_clm, sub_self]

@[simp]
theorem rosenbrockRemainder_const (c u₀ u : E) :
    rosenbrockRemainder (fun _ ↦ c) u₀ u = c := by
  rw [rosenbrockRemainder_def, rosenbrockJacobian_const]
  simp

/-- **Semilinear invariance of the Rosenbrock remainder**: for any continuous linear operator
`L : E →L[ℝ] E` and any map `N : E → E` differentiable at `u₀`, the Rosenbrock remainder of
`u ↦ L u + N u` around `u₀` is strictly independent of `L` and coincides with the remainder of
`N`. -/
theorem rosenbrockRemainder_add_clm (L : E →L[ℝ] E) {N : E → E} {u₀ : E}
    (hN : DifferentiableAt ℝ N u₀) (u : E) :
    rosenbrockRemainder (fun v ↦ L v + N v) u₀ u = rosenbrockRemainder N u₀ u := by
  rw [rosenbrockRemainder_def, rosenbrockJacobian_add_clm L hN, add_apply, rosenbrockRemainder_def]
  abel

/-! ### 2. Fréchet and Trajectory Derivatives of the Remainder -/

/-- Fréchet derivative of `u ↦ rosenbrockRemainder F u₀ u` at any point `u` where `F` has Fréchet
derivative `J`: its differential is `J - rosenbrockJacobian F u₀`. -/
theorem hasFDerivAt_rosenbrockRemainder {F : E → E} {J : E →L[ℝ] E} {u₀ u : E}
    (hF : HasFDerivAt F J u) :
    HasFDerivAt (rosenbrockRemainder F u₀) (J - rosenbrockJacobian F u₀) u :=
  hF.sub (rosenbrockJacobian F u₀).hasFDerivAt

/-- Differentiability of `rosenbrockRemainder F u₀` at any point of differentiability of `F`. -/
theorem differentiableAt_rosenbrockRemainder {F : E → E} {u₀ u : E} (hF : DifferentiableAt ℝ F u) :
    DifferentiableAt ℝ (rosenbrockRemainder F u₀) u :=
  (hasFDerivAt_rosenbrockRemainder hF.hasFDerivAt).differentiableAt

/-- Explicit formula for `fderiv ℝ (rosenbrockRemainder F u₀) u` away from `u₀`. -/
theorem fderiv_rosenbrockRemainder {F : E → E} {u₀ u : E} (hF : DifferentiableAt ℝ F u) :
    fderiv ℝ (rosenbrockRemainder F u₀) u = fderiv ℝ F u - rosenbrockJacobian F u₀ :=
  (hasFDerivAt_rosenbrockRemainder hF.hasFDerivAt).fderiv

/-- The Fréchet derivative of `rosenbrockRemainder F u₀` vanishes at the expansion point `u₀`
whenever `F` is differentiable at `u₀`. -/
theorem hasFDerivAt_rosenbrockRemainder_self {F : E → E} {u₀ : E} (hF : DifferentiableAt ℝ F u₀) :
    HasFDerivAt (rosenbrockRemainder F u₀) (0 : E →L[ℝ] E) u₀ := by
  simpa [rosenbrockJacobian_def] using hasFDerivAt_rosenbrockRemainder (u₀ := u₀) hF.hasFDerivAt

/-- Vanishing `fderiv` of `rosenbrockRemainder F u₀` at the expansion point `u₀`. -/
theorem fderiv_rosenbrockRemainder_self {F : E → E} {u₀ : E} (hF : DifferentiableAt ℝ F u₀) :
    fderiv ℝ (rosenbrockRemainder F u₀) u₀ = 0 :=
  (hasFDerivAt_rosenbrockRemainder_self hF).fderiv

/-- Chain rule for `s ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + s))` at an arbitrary offset `τ`. -/
theorem hasDerivAt_rosenbrockRemainder_comp {F : E → E} {u : ℝ → E} {J : E →L[ℝ] E} {v : E}
    {tₙ τ : ℝ} (hF : HasFDerivAt F J (u (tₙ + τ))) (hu : HasDerivAt u v (tₙ + τ)) :
    HasDerivAt (fun s ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
      ((J - rosenbrockJacobian F (u tₙ)) v) τ := by
  have hshift : HasDerivAt (fun s : ℝ ↦ tₙ + s) 1 τ := by
    simpa using (hasDerivAt_id τ).const_add tₙ
  have hcomp : HasDerivAt (fun s : ℝ ↦ u (tₙ + s)) v τ := by
    simpa [Function.comp_def] using hu.scomp τ hshift
  exact (hasFDerivAt_rosenbrockRemainder hF).comp_hasDerivAt τ hcomp

/-- **Vanishing time derivative along a curve**: for any curve `u : ℝ → E` differentiable at `tₙ`
and any vector field `F` differentiable at `u tₙ`, the shifted remainder trajectory
`τ ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + τ))` has zero derivative at `τ = 0`. -/
theorem hasDerivAt_rosenbrockRemainder_comp_zero {F : E → E} {u : ℝ → E} {tₙ : ℝ}
    (hF : DifferentiableAt ℝ F (u tₙ)) (hu : DifferentiableAt ℝ u tₙ) :
    HasDerivAt (fun τ ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) 0 0 := by
  have hF0 : HasFDerivAt F (rosenbrockJacobian F (u tₙ)) (u (tₙ + 0)) := by
    simpa [rosenbrockJacobian_def] using hF.hasFDerivAt
  have hu0 : HasDerivAt u (deriv u tₙ) (tₙ + 0) := by
    simpa using hu.hasDerivAt
  simpa using hasDerivAt_rosenbrockRemainder_comp hF0 hu0

/-- Vanishing `deriv` of `τ ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + τ))` at `τ = 0`. -/
theorem deriv_rosenbrockRemainder_comp_zero {F : E → E} {u : ℝ → E} {tₙ : ℝ}
    (hF : DifferentiableAt ℝ F (u tₙ)) (hu : DifferentiableAt ℝ u tₙ) :
    deriv (fun τ ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) 0 = 0 :=
  (hasDerivAt_rosenbrockRemainder_comp_zero hF hu).deriv

end Basic

/-! ### 3. Stiffness-Free Local Lipschitz and Sharp Quadratic Bounds -/

section LocalBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local Lipschitz bound for the Rosenbrock remainder on a closed ball**: if `F` is
differentiable at every point of `Metric.closedBall u₀ r` and its Fréchet derivative obeys
`‖fderiv ℝ F z - fderiv ℝ F u₀‖ ≤ L₂ * ‖z - u₀‖` there, then for all
`x, y ∈ Metric.closedBall u₀ r`,
`‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ y‖ ≤ L₂ * r * ‖x - y‖`. -/
theorem norm_rosenbrockRemainder_sub_le {F : E → E} {u₀ x y : E} {r L₂ : ℝ}
    (hdiff : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ F z)
    (hL : ∀ z ∈ closedBall u₀ r, ‖fderiv ℝ F z - fderiv ℝ F u₀‖ ≤ L₂ * ‖z - u₀‖)
    (hx : x ∈ closedBall u₀ r) (hy : y ∈ closedBall u₀ r) :
    ‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ y‖ ≤ L₂ * r * ‖x - y‖ := by
  by_cases hxy : x = u₀ ∧ y = u₀
  · rcases hxy with ⟨rfl, rfl⟩
    simp
  have hL₂_nonneg : 0 ≤ L₂ := by
    by_cases hxu : x = u₀
    · have hyu : y ≠ u₀ := fun hyu ↦ hxy ⟨hxu, hyu⟩
      have hpos : 0 < ‖y - u₀‖ := norm_sub_pos_iff.mpr hyu
      have h0 : 0 ≤ L₂ * ‖y - u₀‖ := (norm_nonneg _).trans (hL y hy)
      exact nonneg_of_mul_nonneg_left h0 hpos
    · have hpos : 0 < ‖x - u₀‖ := norm_sub_pos_iff.mpr hxu
      have h0 : 0 ≤ L₂ * ‖x - u₀‖ := (norm_nonneg _).trans (hL x hx)
      exact nonneg_of_mul_nonneg_left h0 hpos
  have hbound : ∀ z ∈ closedBall u₀ r,
      ‖fderiv ℝ (rosenbrockRemainder F u₀) z‖ ≤ L₂ * r := fun z hz ↦ by
    rw [fderiv_rosenbrockRemainder (hdiff z hz), rosenbrockJacobian_def]
    calc ‖fderiv ℝ F z - fderiv ℝ F u₀‖
        ≤ L₂ * ‖z - u₀‖ := hL z hz
      _ ≤ L₂ * r := by
          refine mul_le_mul_of_nonneg_left ?_ hL₂_nonneg
          simpa [dist_eq_norm] using mem_closedBall.mp hz
  exact (convex_closedBall u₀ r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ differentiableAt_rosenbrockRemainder (hdiff z hz)) hbound hy hx

/-- Local Lipschitz bound on `Metric.closedBall u₀ r` deduced from a uniform second Fréchet
derivative bound `‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂`. -/
theorem norm_rosenbrockRemainder_sub_le_of_snd_fderiv {F : E → E} {u₀ x y : E} {r M₂ : ℝ}
    (hdiff : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ F z)
    (hdiff₂ : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ (fderiv ℝ F) z)
    (hM₂ : ∀ z ∈ closedBall u₀ r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hx : x ∈ closedBall u₀ r) (hy : y ∈ closedBall u₀ r) :
    ‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ y‖ ≤ M₂ * r * ‖x - y‖ := by
  have hu₀ : u₀ ∈ closedBall u₀ r :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx))
  refine norm_rosenbrockRemainder_sub_le hdiff (fun z hz ↦ ?_) hx hy
  exact (convex_closedBall u₀ r).norm_image_sub_le_of_norm_fderiv_le hdiff₂ hM₂ hu₀ hz

private lemma mem_closedBall_line {u₀ x : E} {r θ : ℝ}
    (hx : x ∈ closedBall u₀ r) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    u₀ + θ • (x - u₀) ∈ closedBall u₀ r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθ.1]
  calc θ * ‖x - u₀‖ ≤ 1 * ‖x - u₀‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
    _ = ‖x - u₀‖ := one_mul _
    _ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hx

private lemma hasDerivAt_rosenbrockRemainder_line {F : E → E} {u₀ x : E} {θ : ℝ}
    (hdiff : DifferentiableAt ℝ F (u₀ + θ • (x - u₀))) :
    HasDerivAt (fun t : ℝ ↦ rosenbrockRemainder F u₀ (u₀ + t • (x - u₀)))
      ((fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀) (x - u₀)) θ := by
  have hline : HasDerivAt (fun t : ℝ ↦ u₀ + t • (x - u₀)) (x - u₀) θ := by
    simpa using ((hasDerivAt_id θ).smul_const (x - u₀)).const_add u₀
  exact (hasFDerivAt_rosenbrockRemainder hdiff.hasFDerivAt).comp_hasDerivAt θ hline

/-- **Sharp quadratic bound at the expansion point**: if `F` is differentiable at every point of
`Metric.closedBall u₀ r` and `‖fderiv ℝ F z - fderiv ℝ F u₀‖ ≤ L₂ * ‖z - u₀‖` there, then for
every `x ∈ Metric.closedBall u₀ r`,
`‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ u₀‖ ≤ (L₂ / 2) * ‖x - u₀‖ ^ 2`. -/
theorem norm_rosenbrockRemainder_sub_self_le {F : E → E} {u₀ x : E} {r L₂ : ℝ}
    (hdiff : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ F z)
    (hL : ∀ z ∈ closedBall u₀ r, ‖fderiv ℝ F z - fderiv ℝ F u₀‖ ≤ L₂ * ‖z - u₀‖)
    (hx : x ∈ closedBall u₀ r) :
    ‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ u₀‖ ≤ (L₂ / 2) * ‖x - u₀‖ ^ 2 := by
  let γ : ℝ → E := fun θ ↦
    rosenbrockRemainder F u₀ (u₀ + θ • (x - u₀)) - rosenbrockRemainder F u₀ u₀
  let γ' : ℝ → E := fun θ ↦
    (fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀) (x - u₀)
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' θ) θ := fun θ hθ ↦
    (hasDerivAt_rosenbrockRemainder_line (hdiff _ (mem_closedBall_line hx hθ))).sub_const _
  let B : ℝ → ℝ := fun θ ↦ (L₂ / 2) * ‖x - u₀‖ ^ 2 * θ ^ 2
  let B' : ℝ → ℝ := fun θ ↦ L₂ * ‖x - u₀‖ ^ 2 * θ
  have hB : ∀ θ, HasDerivAt B (B' θ) θ := fun θ ↦ by
    convert (hasDerivAt_pow 2 θ).const_mul ((L₂ / 2) * ‖x - u₀‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ θ ∈ Ico (0 : ℝ) 1, ‖γ' θ‖ ≤ B' θ := fun θ hθ ↦ by
    have hz := mem_closedBall_line hx (Ico_subset_Icc_self hθ)
    calc ‖γ' θ‖
        ≤ ‖fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀‖ * ‖x - u₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L₂ * ‖(u₀ + θ • (x - u₀)) - u₀‖) * ‖x - u₀‖ := by
          rw [rosenbrockJacobian_def]
          exact mul_le_mul_of_nonneg_right (hL _ hz) (norm_nonneg _)
      _ = B' θ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
          simp only [B']; ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hderiv θ (Ico_subset_Icc_self hθ)).hasDerivWithinAt)
    (by simp [γ, B]) hB hbound (right_mem_Icc.mpr zero_le_one)
  simpa [γ, B] using h1

/-- Sharp quadratic bound at `u₀` deduced from a uniform second Fréchet derivative bound
`‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂` on `Metric.closedBall u₀ r`. -/
theorem norm_rosenbrockRemainder_sub_self_le_of_snd_fderiv {F : E → E} {u₀ x : E} {r M₂ : ℝ}
    (hdiff : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ F z)
    (hdiff₂ : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ (fderiv ℝ F) z)
    (hM₂ : ∀ z ∈ closedBall u₀ r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hx : x ∈ closedBall u₀ r) :
    ‖rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ u₀‖ ≤ (M₂ / 2) * ‖x - u₀‖ ^ 2 := by
  have hu₀ : u₀ ∈ closedBall u₀ r :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx))
  refine norm_rosenbrockRemainder_sub_self_le hdiff (fun z hz ↦ ?_) hx
  exact (convex_closedBall u₀ r).norm_image_sub_le_of_norm_fderiv_le hdiff₂ hM₂ hu₀ hz

/-- **Exact FTC line-segment integral representation** of the Rosenbrock remainder increment
`g_n(x) - g_n(u₀)` on a real Banach space when `fderiv ℝ F` is continuous on
`Metric.closedBall u₀ r`. -/
theorem rosenbrockRemainder_sub_self_eq_integral [CompleteSpace E] {F : E → E} {u₀ x : E} {r : ℝ}
    (hdiff : ∀ z ∈ closedBall u₀ r, DifferentiableAt ℝ F z)
    (hcont : ContinuousOn (fderiv ℝ F) (closedBall u₀ r))
    (hx : x ∈ closedBall u₀ r) :
    rosenbrockRemainder F u₀ x - rosenbrockRemainder F u₀ u₀ =
      ∫ θ in (0 : ℝ)..1,
        (fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀) (x - u₀) := by
  have hmem : ∀ θ ∈ uIcc (0 : ℝ) 1, u₀ + θ • (x - u₀) ∈ closedBall u₀ r := fun θ hθ ↦
    mem_closedBall_line hx (by rwa [Set.uIcc_of_le zero_le_one] at hθ)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ rosenbrockRemainder F u₀ (u₀ + t • (x - u₀)))
        ((fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀) (x - u₀)) θ := fun θ hθ ↦
    hasDerivAt_rosenbrockRemainder_line (hdiff _ (hmem θ hθ))
  have hline_cont : Continuous (fun t : ℝ ↦ u₀ + t • (x - u₀)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ (fderiv ℝ F (u₀ + θ • (x - u₀)) - rosenbrockJacobian F u₀) (x - u₀))
      MeasureTheory.volume 0 1 :=
    (((hcont.comp hline_cont.continuousOn hmem).sub continuousOn_const).clm_apply
      continuousOn_const).intervalIntegrable
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

end LocalBounds

/-! ### 4. Banach-Space Integral Taylor Expansion and Quadratic Trajectory Remainder -/

section BanachTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_pow_zero_aux (k : ℕ) (c : ℝ) :
    ∫ u in (0 : ℝ)..c, u ^ k = c ^ (k + 1) / (k + 1 : ℝ) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) c,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1 : ℝ)) (u ^ k) u := fun u _ ↦ by
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (k + 1) u).div_const (k + 1 : ℝ) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow k).intervalIntegrable 0 c)]
  simp

private lemma norm_integral_taylorKernel_le {f : ℝ → E} {m : ℕ} {τ M : ℝ}
    (hM : ∀ s ∈ uIcc (0 : ℝ) τ, ‖f s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..τ, ((τ - s) ^ m / (m.factorial : ℝ)) • f s‖ ≤
      M * |τ| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  rcases le_or_gt 0 τ with hτ | hτ
  · have hbound : ∀ s ∈ Ioc (0 : ℝ) τ,
        ‖((τ - s) ^ m / (m.factorial : ℝ)) • f s‖ ≤
          (M / (m.factorial : ℝ)) * (τ - s) ^ m := fun s hs ↦ by
      have hnn : 0 ≤ τ - s := sub_nonneg.mpr hs.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hnn m) hfac_pos.le)]
      calc ((τ - s) ^ m / (m.factorial : ℝ)) * ‖f s‖
          ≤ ((τ - s) ^ m / (m.factorial : ℝ)) * M :=
            mul_le_mul_of_nonneg_left
              (hM s (by rw [Set.uIcc_of_le hτ]; exact ⟨hs.1.le, hs.2⟩))
              (div_nonneg (pow_nonneg hnn m) hfac_pos.le)
        _ = (M / (m.factorial : ℝ)) * (τ - s) ^ m := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall hbound)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable
        0 τ)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) τ, sub_self, sub_zero,
      integral_pow_zero_aux, abs_of_nonneg hτ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hfac_pos.ne', hm1_ne]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hbound : ∀ s ∈ Ioc τ (0 : ℝ),
        ‖((τ - s) ^ m / (m.factorial : ℝ)) • f s‖ ≤
          (M / (m.factorial : ℝ)) * (s - τ) ^ m := fun s hs ↦ by
      have hnn : 0 ≤ s - τ := sub_nonneg.mpr hs.1.le
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos,
        abs_sub_comm, abs_of_nonneg hnn]
      calc ((s - τ) ^ m / (m.factorial : ℝ)) * ‖f s‖
          ≤ ((s - τ) ^ m / (m.factorial : ℝ)) * M :=
            mul_le_mul_of_nonneg_left
              (hM s (by rw [Set.uIcc_of_ge hτ.le]; exact ⟨hs.1.le, hs.2⟩))
              (div_nonneg (pow_nonneg hnn m) hfac_pos.le)
        _ = (M / (m.factorial : ℝ)) * (s - τ) ^ m := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hτ.le (Eventually.of_forall hbound)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow m)).intervalIntegrable
        τ 0)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) τ, sub_self, zero_sub,
      integral_pow_zero_aux, abs_of_neg hτ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hfac_pos.ne', hm1_ne]

variable [CompleteSpace E]

/-- **Banach-space Taylor expansion with exact Bochner integral remainder** for a curve with an
explicit derivative chain `γ 0, γ 1, …, γ (m + 1)` on `Set.uIcc 0 τ`:
`γ 0 τ = ∑ j ∈ range (m + 1), (τ ^ j / j!) • γ j 0 +`
`∫ s in 0..τ, ((τ - s) ^ m / m!) • γ (m + 1) s`. -/
theorem taylor_integral_remainder_of_hasDerivAt {γ : ℕ → ℝ → E} {m : ℕ} {τ : ℝ}
    (hderiv : ∀ j < m + 1, ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (γ j) (γ (j + 1) s) s)
    (hcont : ContinuousOn (γ (m + 1)) (uIcc (0 : ℝ) τ)) :
    γ 0 τ = (∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) • γ j 0) +
      ∫ s in (0 : ℝ)..τ, ((τ - s) ^ m / (m.factorial : ℝ)) • γ (m + 1) s := by
  induction m with
  | zero =>
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (hderiv 0 (Nat.zero_lt_one)) hcont.intervalIntegrable
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul]
    rw [hftc, add_sub_cancel]
  | succ k ih =>
    have hcont_k : ContinuousOn (γ (k + 1)) (uIcc (0 : ℝ) τ) :=
      fun s hs ↦ (hderiv (k + 1) (Nat.lt_succ_self _) s hs).continuousAt.continuousWithinAt
    have hih := ih (fun j hj ↦ hderiv j (Nat.lt_succ_of_lt hj)) hcont_k
    let u : ℝ → ℝ := fun s ↦ -((τ - s) ^ (k + 1) / ((k + 1).factorial : ℝ))
    let u' : ℝ → ℝ := fun s ↦ (τ - s) ^ k / (k.factorial : ℝ)
    have hu : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt u (u' s) s := fun s _ ↦ by
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      have hsub : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub τ
      have hpow : HasDerivAt (fun r : ℝ ↦ (τ - r) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (τ - s) ^ k * (-1)) s := by
        simpa [Nat.add_sub_cancel] using hsub.fun_pow (k + 1)
      convert (hpow.div_const ((k + 1).factorial : ℝ)).neg using 1
      simp only [u', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hk1_ne, hfac_ne]
    have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 τ :=
      (((continuous_const.sub continuous_id).pow k).div_const _).intervalIntegrable 0 τ
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu
      (hderiv (k + 1) (Nat.lt_succ_self _)) hu'_int hcont.intervalIntegrable
    have huτ : u τ = 0 := by simp [u]
    have hu0 : -u 0 = τ ^ (k + 1) / ((k + 1).factorial : ℝ) := by simp [u]
    have hneg_int : ∫ s in (0 : ℝ)..τ, u s • γ (k + 2) s =
        -(∫ s in (0 : ℝ)..τ, ((τ - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) • γ (k + 2) s) := by
      simp_rw [u, neg_smul]
      exact intervalIntegral.integral_neg
    have hstep : ∫ s in (0 : ℝ)..τ, u' s • γ (k + 1) s =
        (τ ^ (k + 1) / ((k + 1).factorial : ℝ)) • γ (k + 1) 0 +
          ∫ s in (0 : ℝ)..τ, ((τ - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) • γ (k + 2) s := by
      rw [huτ, zero_smul, zero_sub, ← neg_smul, hu0, hneg_int] at hibp
      exact eq_add_of_sub_eq' (neg_inj.mp (by simpa [sub_eq_add_neg] using hibp.symm))
    rw [hih, hstep, ← add_assoc, ← Finset.sum_range_succ]

/-- **Sharp `O(|τ|^{m+1})` Banach-space Taylor remainder bound** for a curve with an explicit
derivative chain `γ 0, …, γ (m + 1)` on `Set.uIcc 0 τ`. -/
theorem norm_sub_taylorSum_le_of_hasDerivAt {γ : ℕ → ℝ → E} {m : ℕ} {τ M : ℝ}
    (hderiv : ∀ j < m + 1, ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (γ j) (γ (j + 1) s) s)
    (hcont : ContinuousOn (γ (m + 1)) (uIcc (0 : ℝ) τ))
    (hM : ∀ s ∈ uIcc (0 : ℝ) τ, ‖γ (m + 1) s‖ ≤ M) :
    ‖γ 0 τ - ∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) • γ j 0‖ ≤
      M * |τ| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rw [sub_eq_iff_eq_add'.mpr (taylor_integral_remainder_of_hasDerivAt hderiv hcont)]
  exact norm_integral_taylorKernel_le hM

/-- **Banach-space Taylor expansion with exact Bochner integral remainder** for a curve `γ : ℝ → E`
of class `C^{m + 1}` on an open set `U ⊇ Set.uIcc 0 τ`. -/
theorem taylor_integral_remainder_of_contDiffOn {γ : ℝ → E} {U : Set ℝ} {m : ℕ} {τ : ℝ}
    (hU : IsOpen U) (hsub : uIcc (0 : ℝ) τ ⊆ U)
    (hγ : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) γ U) :
    γ τ = (∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) • iteratedDeriv j γ 0) +
      ∫ s in (0 : ℝ)..τ, ((τ - s) ^ m / (m.factorial : ℝ)) • iteratedDeriv (m + 1) γ s := by
  have heq : ∀ j ≤ m + 1, ∀ s ∈ U, iteratedDerivWithin j γ U s = iteratedDeriv j γ s := by
    intro j hj s hs
    have hcat : ContDiffAt ℝ (j : WithTop ℕ∞) γ s :=
      (hγ.contDiffAt (hU.mem_nhds hs)).of_le (by exact_mod_cast hj)
    exact iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn hcat hs
  have hderiv : ∀ j < m + 1, ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (iteratedDeriv j γ) (iteratedDeriv (j + 1) γ s) s := fun j hj s hs ↦ by
    have hsU : s ∈ U := hsub hs
    have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin j γ U) U :=
      hγ.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn
    have hdiff_at : DifferentiableAt ℝ (iteratedDerivWithin j γ U) s :=
      hdiff_on.differentiableAt (hU.mem_nhds hsU)
    have hfeq : iteratedDerivWithin j γ U =ᶠ[𝓝 s] iteratedDeriv j γ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hsU) (heq j (le_of_lt hj))
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j γ) s :=
      hdiff_at.congr_of_eventuallyEq hfeq.symm
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  have hcont : ContinuousOn (iteratedDeriv (m + 1) γ) (uIcc (0 : ℝ) τ) := by
    have hcU : ContinuousOn (iteratedDerivWithin (m + 1) γ U) U :=
      hγ.continuousOn_iteratedDerivWithin le_rfl hU.uniqueDiffOn
    exact (hcU.congr (fun s hs ↦ (heq (m + 1) le_rfl s hs).symm)).mono hsub
  simpa [iteratedDeriv_zero] using taylor_integral_remainder_of_hasDerivAt hderiv hcont

/-- **Sharp `O(|τ|^{m+1})` Banach-space Taylor remainder bound** for a curve `γ : ℝ → E` of class
`C^{m + 1}` on an open set `U ⊇ Set.uIcc 0 τ`. -/
theorem norm_sub_taylorSum_le_of_contDiffOn {γ : ℝ → E} {U : Set ℝ} {m : ℕ} {τ M : ℝ}
    (hU : IsOpen U) (hsub : uIcc (0 : ℝ) τ ⊆ U)
    (hγ : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) γ U)
    (hM : ∀ s ∈ uIcc (0 : ℝ) τ, ‖iteratedDeriv (m + 1) γ s‖ ≤ M) :
    ‖γ τ - ∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) • iteratedDeriv j γ 0‖ ≤
      M * |τ| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rw [sub_eq_iff_eq_add'.mpr (taylor_integral_remainder_of_contDiffOn hU hsub hγ)]
  exact norm_integral_taylorKernel_le hM

/-- **Exact quadratic integral representation of the Rosenbrock remainder along a curve**:
because the first time derivative of `τ ↦ g_n(u(tₙ + τ))` vanishes at `τ = 0`, the linear Taylor
term drops out identically, leaving `g_n(u(tₙ + τ)) - g_n(u(tₙ)) = ∫ s in 0..τ, (τ - s) • g₂ s`. -/
theorem rosenbrockRemainder_comp_sub_eq_integral {F : E → E} {u g₁ g₂ : ℝ → E} {tₙ τ : ℝ}
    (hF : DifferentiableAt ℝ F (u tₙ)) (hu : DifferentiableAt ℝ u tₙ)
    (hderiv₁ : ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))) (g₁ s) s)
    (hderiv₂ : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt g₁ (g₂ s) s)
    (hcont₂ : ContinuousOn g₂ (uIcc (0 : ℝ) τ)) :
    rosenbrockRemainder F (u tₙ) (u (tₙ + τ)) - rosenbrockRemainder F (u tₙ) (u tₙ) =
      ∫ s in (0 : ℝ)..τ, (τ - s) • g₂ s := by
  let γ : ℕ → ℝ → E
    | 0 => fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))
    | 1 => g₁
    | _ + 2 => g₂
  have hderiv : ∀ j < 2, ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (γ j) (γ (j + 1) s) s := by
    intro j hj s hs
    match j with
    | 0 => exact hderiv₁ s hs
    | 1 => exact hderiv₂ s hs
  have hg₁0 : g₁ 0 = 0 :=
    (hderiv₁ 0 left_mem_uIcc).unique (hasDerivAt_rosenbrockRemainder_comp_zero hF hu)
  have htay := taylor_integral_remainder_of_hasDerivAt (γ := γ) (m := 1) hderiv hcont₂
  simp only [γ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_smul, add_zero, hg₁0,
    smul_zero] at htay
  exact sub_eq_iff_eq_add'.mpr htay

/-- **Quadratic `O(|τ|²)` Rosenbrock remainder bound along a trajectory**: if the shifted remainder
curve `τ ↦ g_n(u(tₙ + τ))` has continuous second derivative `g₂` bounded by `M₂` on
`Set.uIcc 0 τ`, then `‖g_n(u(tₙ + τ)) - g_n(u(tₙ))‖ ≤ M₂ * |τ| ^ 2 / 2`. -/
theorem norm_rosenbrockRemainder_comp_sub_le {F : E → E} {u g₁ g₂ : ℝ → E} {tₙ τ M₂ : ℝ}
    (hF : DifferentiableAt ℝ F (u tₙ)) (hu : DifferentiableAt ℝ u tₙ)
    (hderiv₁ : ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))) (g₁ s) s)
    (hderiv₂ : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt g₁ (g₂ s) s)
    (hcont₂ : ContinuousOn g₂ (uIcc (0 : ℝ) τ))
    (hM₂ : ∀ s ∈ uIcc (0 : ℝ) τ, ‖g₂ s‖ ≤ M₂) :
    ‖rosenbrockRemainder F (u tₙ) (u (tₙ + τ)) - rosenbrockRemainder F (u tₙ) (u tₙ)‖ ≤
      M₂ * |τ| ^ 2 / 2 := by
  rw [rosenbrockRemainder_comp_sub_eq_integral hF hu hderiv₁ hderiv₂ hcont₂]
  have h := norm_integral_taylorKernel_le (m := 1) hM₂
  simpa [Nat.factorial] using h

/-- **`C²` quadratic `O(|τ|²)` Rosenbrock remainder bound along a trajectory**: if
`r ↦ g_n(u(tₙ + r))` is `C²` on an open set `U ⊇ Set.uIcc 0 τ` with second derivative bounded by
`M₂`, then `‖g_n(u(tₙ + τ)) - g_n(u(tₙ))‖ ≤ M₂ * |τ| ^ 2 / 2`. -/
theorem norm_rosenbrockRemainder_comp_sub_le_of_contDiffOn {F : E → E} {u : ℝ → E} {U : Set ℝ}
    {tₙ τ M₂ : ℝ} (hU : IsOpen U) (hsub : uIcc (0 : ℝ) τ ⊆ U)
    (hF : DifferentiableAt ℝ F (u tₙ)) (hu : DifferentiableAt ℝ u tₙ)
    (hg : ContDiffOn ℝ 2 (fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))) U)
    (hM₂ : ∀ s ∈ uIcc (0 : ℝ) τ,
      ‖iteratedDeriv 2 (fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))) s‖ ≤ M₂) :
    ‖rosenbrockRemainder F (u tₙ) (u (tₙ + τ)) - rosenbrockRemainder F (u tₙ) (u tₙ)‖ ≤
      M₂ * |τ| ^ 2 / 2 := by
  let g : ℝ → E := fun r ↦ rosenbrockRemainder F (u tₙ) (u (tₙ + r))
  have hd0 : deriv g 0 = 0 := deriv_rosenbrockRemainder_comp_zero hF hu
  have h := norm_sub_taylorSum_le_of_contDiffOn (γ := g) (m := 1) hU hsub hg hM₂
  simpa [g, Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, hd0,
    Nat.factorial] using h

end BanachTaylor

/-! ### 5. Nontrivial Stiff Separation and Sharpness Witnesses -/

section Witnesses

/-- Stiff scalar nonlinear model field `F_λ(u) = -λ u + u^2` on `ℝ`, combining a stiff linear
operator `-λ u` of arbitrary magnitude `λ` with a smooth quadratic nonlinearity `u^2`. -/
def stiffQuadraticField (lam u : ℝ) : ℝ :=
  -lam * u + u ^ 2

/-- Defining identity for `ODE.stiffQuadraticField`. -/
theorem stiffQuadraticField_def (lam u : ℝ) :
    stiffQuadraticField lam u = -lam * u + u ^ 2 := rfl

private lemma hasFDerivAt_stiffQuadraticField (lam u₀ : ℝ) :
    HasFDerivAt (stiffQuadraticField lam) ((-lam + 2 * u₀) • ContinuousLinearMap.id ℝ ℝ) u₀ := by
  have hd : HasDerivAt (stiffQuadraticField lam) (-lam + 2 * u₀) u₀ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul (-lam)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u₀) u₀ := by
      simpa using hasDerivAt_pow 2 u₀
    exact h1.add h2
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (-lam + 2 * u₀) =
      (-lam + 2 * u₀) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  have hf := hd.hasFDerivAt
  rwa [hclm] at hf

/-- Dynamic Rosenbrock Jacobian of `F_λ(u) = -λ u + u^2` at `u₀` is multiplication by
`-λ + 2 u₀`. -/
theorem rosenbrockJacobian_stiffQuadraticField (lam u₀ : ℝ) :
    rosenbrockJacobian (stiffQuadraticField lam) u₀ =
      (-lam + 2 * u₀) • ContinuousLinearMap.id ℝ ℝ :=
  rosenbrockJacobian_eq_of_hasFDerivAt (hasFDerivAt_stiffQuadraticField lam u₀)

/-- Exact Rosenbrock remainder of `F_λ(u) = -λ u + u^2` around `u₀`:
`g(u) = u^2 - 2 u₀ u`, completely free of the stiffness parameter `λ`. -/
theorem rosenbrockRemainder_stiffQuadraticField (lam u₀ u : ℝ) :
    rosenbrockRemainder (stiffQuadraticField lam) u₀ u = u ^ 2 - 2 * u₀ * u := by
  rw [rosenbrockRemainder_def, rosenbrockJacobian_stiffQuadraticField, stiffQuadraticField_def]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- **Stiffness-parameter independence witness**: for any two stiffness parameters `lam₁, lam₂`,
the Rosenbrock remainders of `stiffQuadraticField lam₁` and `stiffQuadraticField lam₂` agree
identically. -/
theorem rosenbrockRemainder_stiffQuadraticField_indep (lam₁ lam₂ u₀ u : ℝ) :
    rosenbrockRemainder (stiffQuadraticField lam₁) u₀ u =
      rosenbrockRemainder (stiffQuadraticField lam₂) u₀ u := by
  rw [rosenbrockRemainder_stiffQuadraticField, rosenbrockRemainder_stiffQuadraticField]

/-- Positive witness: the Fréchet derivative of `rosenbrockRemainder (stiffQuadraticField lam) u₀`
vanishes at `u₀`. -/
theorem fderiv_rosenbrockRemainder_stiffQuadraticField_self (lam u₀ : ℝ) :
    fderiv ℝ (rosenbrockRemainder (stiffQuadraticField lam) u₀) u₀ = 0 :=
  fderiv_rosenbrockRemainder_self (hasFDerivAt_stiffQuadraticField lam u₀).differentiableAt

/-- **Exact quadratic increment and sharpness witness**:
`g_n(u) - g_n(u₀) = (u - u₀)^2`, achieving equality in `ODE.norm_rosenbrockRemainder_sub_self_le`
with `L₂ = 2` (so `(L₂ / 2) * ‖u - u₀‖^2 = (u - u₀)^2`). -/
theorem rosenbrockRemainder_stiffQuadraticField_sub_self (lam u₀ u : ℝ) :
    rosenbrockRemainder (stiffQuadraticField lam) u₀ u -
      rosenbrockRemainder (stiffQuadraticField lam) u₀ u₀ = (u - u₀) ^ 2 := by
  rw [rosenbrockRemainder_stiffQuadraticField, rosenbrockRemainder_stiffQuadraticField]
  ring

/-- **Negative separation witness**: the Rosenbrock remainder of `stiffQuadraticField lam` is
non-constant, with `g_n(u₀ + 1) ≠ g_n(u₀)`. -/
theorem rosenbrockRemainder_stiffQuadraticField_ne_self (lam u₀ : ℝ) :
    rosenbrockRemainder (stiffQuadraticField lam) u₀ (u₀ + 1) ≠
      rosenbrockRemainder (stiffQuadraticField lam) u₀ u₀ := by
  intro h
  have hsub := rosenbrockRemainder_stiffQuadraticField_sub_self lam u₀ (u₀ + 1)
  rw [h, sub_self] at hsub
  norm_num at hsub

/-- **Negative derivative separation witness**: away from the expansion point (`u = u₀ + 1`), the
Fréchet derivative of `rosenbrockRemainder (stiffQuadraticField lam) u₀` does not vanish. -/
theorem fderiv_rosenbrockRemainder_stiffQuadraticField_ne_zero (lam u₀ : ℝ) :
    fderiv ℝ (rosenbrockRemainder (stiffQuadraticField lam) u₀) (u₀ + 1) ≠ 0 := by
  intro h
  have hdiff := (hasFDerivAt_stiffQuadraticField lam (u₀ + 1)).differentiableAt
  rw [fderiv_rosenbrockRemainder hdiff,
    (hasFDerivAt_stiffQuadraticField lam (u₀ + 1)).fderiv,
    rosenbrockJacobian_stiffQuadraticField] at h
  have h1 := DFunLike.congr_fun h 1
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, zero_apply, smul_eq_mul] at h1
  linarith

end Witnesses

end ODE
