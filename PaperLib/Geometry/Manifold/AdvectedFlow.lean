module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Diffeomorphism Flow Groups, Scalar Advection, and Particle Relabelling Symmetry

This module develops paper-independent, universe-polymorphic kinematics for one-parameter
families of bijections (`FlowGroup`), scalar field pull-back and push-forward, right-invariant
Eulerian velocity fields and particle relabelling symmetry, the Lie derivative chain rule, the
Eulerian scalar advection equation, and symmetry-breaking isotropy subgroups of advected
quantities.

## Main declarations

- `Geometry.AdvectedFlow.FlowGroup`: one-parameter group of bijections `ℝ → M ≃ M` satisfying
  `toEquiv 0 = Equiv.refl M` and `toEquiv (t + s) = (toEquiv s).trans (toEquiv t)`.
- `Geometry.AdvectedFlow.FlowGroup.refl`, `Geometry.AdvectedFlow.FlowGroup.reverse`,
  `Geometry.AdvectedFlow.FlowGroup.rescale`, `Geometry.AdvectedFlow.FlowGroup.conj`:
  basic flow group constructions (static flow, time reversal, time rescaling, and conjugacy).
- `Geometry.AdvectedFlow.pullbackScalar`, `Geometry.AdvectedFlow.pushforwardScalar`:
  contravariant pull-back and covariant push-forward of scalar fields along bijections, with
  functoriality and Lagrangian trajectory invariance `pushforwardScalar_toEquiv_apply_self`.
- `Geometry.AdvectedFlow.curveEulerianVelocity`, `Geometry.AdvectedFlow.eulerianVelocity`,
  `Geometry.AdvectedFlow.rightRelabel`: right-invariant Eulerian velocity field, the Lagrangian-to-
  Eulerian reconstruction identity `eulerianVelocity_apply_self`, and invariance under right
  particle relabelling `curveEulerianVelocity_comp_right`.
- `Geometry.AdvectedFlow.scalarLieDeriv`, `Geometry.AdvectedFlow.hasDerivAt_pullbackScalar_toEquiv`,
  `Geometry.AdvectedFlow.eulerianAdvection_of_differentiableAt_uncurry`: directional / Lie
  derivative of maps on real normed spaces, the Lie chain rule along a flow, and the Eulerian
  advection partial differential equation.
- `Geometry.AdvectedFlow.isotropySubgroup`, `Geometry.AdvectedFlow.isotropySubgroup_inf`:
  stabilizer subgroup of an advected quantity and symmetry breaking under joint advection.
- `Geometry.AdvectedFlow.translationFlow`: concrete non-degenerate translation flow on `ℝ` with
  constant nonzero Eulerian velocity satisfying the Eulerian advection equation.
-/

public section

open Filter Topology

namespace Geometry.AdvectedFlow

/-! ### One-parameter flow groups of bijections -/

/-- A one-parameter group of bijections on `M`, modeling a global time-autonomous flow
`t ↦ φ_t` with `φ_0 = id` and `φ_{t + s} = φ_t ∘ φ_s`. -/
structure FlowGroup (M : Type*) where
  /-- The time-`t` bijection of the flow. -/
  toEquiv : ℝ → M ≃ M
  /-- At time `0`, the flow bijection is the identity. -/
  toEquiv_zero : toEquiv 0 = Equiv.refl M
  /-- Composition law `φ_{t + s} = φ_t ∘ φ_s` (written `(φ_s).trans (φ_t)`). -/
  toEquiv_add : ∀ t s : ℝ, toEquiv (t + s) = (toEquiv s).trans (toEquiv t)

attribute [simp] FlowGroup.toEquiv_zero

namespace FlowGroup

variable {M N : Type*}

@[ext]
theorem ext {φ ψ : FlowGroup M} (h : ∀ (t : ℝ) (x : M), φ.toEquiv t x = ψ.toEquiv t x) :
    φ = ψ := by
  cases φ
  cases ψ
  congr 1
  ext t x
  exact h t x

/-- Evaluating a flow group at time `0` fixes every point. -/
@[grind =]
theorem toEquiv_zero_apply (φ : FlowGroup M) (x : M) : φ.toEquiv 0 x = x := by
  rw [φ.toEquiv_zero, Equiv.refl_apply]

/-- Pointwise flow composition law `φ_{t + s}(x) = φ_t(φ_s(x))`. -/
@[simp, grind =]
theorem toEquiv_add_apply (φ : FlowGroup M) (t s : ℝ) (x : M) :
    φ.toEquiv (t + s) x = φ.toEquiv t (φ.toEquiv s x) := by
  rw [φ.toEquiv_add, Equiv.trans_apply]

/-- Flow maps at different times commute. -/
theorem toEquiv_comm (φ : FlowGroup M) (t s : ℝ) :
    (φ.toEquiv s).trans (φ.toEquiv t) = (φ.toEquiv t).trans (φ.toEquiv s) := by
  rw [← φ.toEquiv_add, ← φ.toEquiv_add, add_comm]

/-- Pointwise commutativity of flow maps at times `t` and `s`. -/
theorem toEquiv_comm_apply (φ : FlowGroup M) (t s : ℝ) (x : M) :
    φ.toEquiv t (φ.toEquiv s x) = φ.toEquiv s (φ.toEquiv t x) := by
  rw [← toEquiv_add_apply, ← toEquiv_add_apply, add_comm]

/-- The inverse of the time-`t` flow map is the time-`(-t)` flow map. -/
theorem toEquiv_symm_eq_neg (φ : FlowGroup M) (t : ℝ) :
    (φ.toEquiv t).symm = φ.toEquiv (-t) := by
  ext x
  apply (φ.toEquiv t).injective
  rw [Equiv.apply_symm_apply, ← toEquiv_add_apply, add_neg_cancel, toEquiv_zero_apply]

/-- Pointwise inverse of a flow map: `(φ_t)⁻¹(x) = φ_{-t}(x)`. -/
@[simp, grind =]
theorem toEquiv_symm_apply (φ : FlowGroup M) (t : ℝ) (x : M) :
    (φ.toEquiv t).symm x = φ.toEquiv (-t) x := by
  rw [toEquiv_symm_eq_neg]

/-- Applying `φ_{-t}` after `φ_t` recovers the initial point. -/
@[simp, grind =]
theorem toEquiv_neg_apply_self (φ : FlowGroup M) (t : ℝ) (x : M) :
    φ.toEquiv (-t) (φ.toEquiv t x) = x := by
  rw [← toEquiv_add_apply, neg_add_cancel, toEquiv_zero_apply]

/-- Applying `φ_t` after `φ_{-t}` recovers the initial point. -/
@[simp, grind =]
theorem toEquiv_apply_neg_self (φ : FlowGroup M) (t : ℝ) (x : M) :
    φ.toEquiv t (φ.toEquiv (-t) x) = x := by
  rw [← toEquiv_add_apply, add_neg_cancel, toEquiv_zero_apply]

/-- Difference of times corresponds to composition with the inverse map. -/
theorem toEquiv_sub_apply (φ : FlowGroup M) (t s : ℝ) (x : M) :
    φ.toEquiv (t - s) x = φ.toEquiv t ((φ.toEquiv s).symm x) := by
  rw [sub_eq_add_neg, toEquiv_add_apply, toEquiv_symm_apply]

/-- The trivial (static) flow group on `M`. -/
@[expose] def refl (M : Type*) : FlowGroup M where
  toEquiv _ := Equiv.refl M
  toEquiv_zero := rfl
  toEquiv_add _ _ := by ext; rfl

/-- Definitional unfolding for `FlowGroup.refl`. -/
theorem refl_toEquiv_def (M : Type*) (t : ℝ) : (refl M).toEquiv t = Equiv.refl M := rfl

/-- Pointwise evaluation of the static flow group `FlowGroup.refl`. -/
@[simp, grind =]
theorem refl_toEquiv_apply (M : Type*) (t : ℝ) (x : M) : (refl M).toEquiv t x = x := rfl

/-- Time-reversed flow group `t ↦ φ_{-t}`. -/
@[expose] def reverse (φ : FlowGroup M) : FlowGroup M where
  toEquiv t := φ.toEquiv (-t)
  toEquiv_zero := by simp
  toEquiv_add t s := by
    ext x
    simp [toEquiv_comm_apply]

/-- Definitional unfolding for `FlowGroup.reverse`. -/
theorem reverse_toEquiv_def (φ : FlowGroup M) (t : ℝ) :
    φ.reverse.toEquiv t = φ.toEquiv (-t) := rfl

/-- Pointwise evaluation of the time-reversed flow group. -/
@[simp, grind =]
theorem reverse_toEquiv_apply (φ : FlowGroup M) (t : ℝ) (x : M) :
    φ.reverse.toEquiv t x = φ.toEquiv (-t) x := rfl

/-- Time reversal is an involution on flow groups. -/
theorem reverse_reverse (φ : FlowGroup M) : φ.reverse.reverse = φ := by
  ext t x
  simp

/-- Time-rescaled flow group `t ↦ φ_{c * t}`. -/
@[expose] def rescale (φ : FlowGroup M) (c : ℝ) : FlowGroup M where
  toEquiv t := φ.toEquiv (c * t)
  toEquiv_zero := by simp
  toEquiv_add t s := by
    ext x
    simp [mul_add]

/-- Definitional unfolding for `FlowGroup.rescale`. -/
theorem rescale_toEquiv_def (φ : FlowGroup M) (c t : ℝ) :
    (φ.rescale c).toEquiv t = φ.toEquiv (c * t) := rfl

/-- Pointwise evaluation of a time-rescaled flow group. -/
@[simp, grind =]
theorem rescale_toEquiv_apply (φ : FlowGroup M) (c t : ℝ) (x : M) :
    (φ.rescale c).toEquiv t x = φ.toEquiv (c * t) x := rfl

/-- Conjugate a flow group on `M` along a bijection `h : M ≃ N` to obtain a flow group on `N`
given by `t ↦ h ∘ φ_t ∘ h⁻¹`. -/
@[expose] def conj (φ : FlowGroup M) (h : M ≃ N) : FlowGroup N where
  toEquiv t := (h.symm.trans (φ.toEquiv t)).trans h
  toEquiv_zero := by ext y; simp
  toEquiv_add t s := by ext y; simp

/-- Definitional unfolding for `FlowGroup.conj`. -/
theorem conj_toEquiv_def (φ : FlowGroup M) (h : M ≃ N) (t : ℝ) :
    (φ.conj h).toEquiv t = (h.symm.trans (φ.toEquiv t)).trans h := rfl

/-- Pointwise evaluation of a conjugated flow group. -/
@[simp, grind =]
theorem conj_toEquiv_apply (φ : FlowGroup M) (h : M ≃ N) (t : ℝ) (y : N) :
    (φ.conj h).toEquiv t y = h (φ.toEquiv t (h.symm y)) := rfl

end FlowGroup

/-! ### Pull-back and push-forward of scalar fields -/

section ScalarTransport

variable {M α R : Type*}

/-- Pull-back of a scalar field `f : M → α` along a bijection `φ : M ≃ M`:
`(φ^* f)(x) = f(φ(x))`. -/
@[expose] def pullbackScalar (φ : M ≃ M) (f : M → α) : M → α := fun x ↦ f (φ x)

/-- Push-forward of a scalar field `f : M → α` along a bijection `φ : M ≃ M`:
`(φ_* f)(x) = f(φ⁻¹(x))`. -/
@[expose] def pushforwardScalar (φ : M ≃ M) (f : M → α) : M → α := fun x ↦ f (φ.symm x)

/-- Definitional unfolding of `pullbackScalar`. -/
theorem pullbackScalar_def (φ : M ≃ M) (f : M → α) :
    pullbackScalar φ f = fun x ↦ f (φ x) := rfl

/-- Definitional unfolding of `pushforwardScalar`. -/
theorem pushforwardScalar_def (φ : M ≃ M) (f : M → α) :
    pushforwardScalar φ f = fun x ↦ f (φ.symm x) := rfl

/-- Pointwise evaluation of `pullbackScalar`. -/
@[simp, grind =]
theorem pullbackScalar_apply (φ : M ≃ M) (f : M → α) (x : M) :
    pullbackScalar φ f x = f (φ x) := rfl

/-- Pointwise evaluation of `pushforwardScalar`. -/
@[simp, grind =]
theorem pushforwardScalar_apply (φ : M ≃ M) (f : M → α) (x : M) :
    pushforwardScalar φ f x = f (φ.symm x) := rfl

/-- Pull-back along the identity bijection is the identity operator on scalar fields. -/
@[simp]
theorem pullbackScalar_refl (f : M → α) : pullbackScalar (Equiv.refl M) f = f := rfl

/-- Push-forward along the identity bijection is the identity operator on scalar fields. -/
@[simp]
theorem pushforwardScalar_refl (f : M → α) : pushforwardScalar (Equiv.refl M) f = f := rfl

/-- Pull-back is contravariant with respect to composition `φ.trans ψ` (`ψ ∘ φ`):
`(ψ ∘ φ)^* f = φ^* (ψ^* f)`. -/
theorem pullbackScalar_trans (φ ψ : M ≃ M) (f : M → α) :
    pullbackScalar (φ.trans ψ) f = pullbackScalar φ (pullbackScalar ψ f) := rfl

/-- Push-forward is covariant with respect to composition `φ.trans ψ` (`ψ ∘ φ`):
`(ψ ∘ φ)_* f = ψ_* (φ_* f)`. -/
theorem pushforwardScalar_trans (φ ψ : M ≃ M) (f : M → α) :
    pushforwardScalar (φ.trans ψ) f = pushforwardScalar ψ (pushforwardScalar φ f) := rfl

/-- Push-forward along `φ` equals pull-back along `φ.symm`. -/
theorem pushforwardScalar_eq_pullbackScalar_symm (φ : M ≃ M) (f : M → α) :
    pushforwardScalar φ f = pullbackScalar φ.symm f := rfl

/-- Pull-back along `φ` equals push-forward along `φ.symm`. -/
theorem pullbackScalar_eq_pushforwardScalar_symm (φ : M ≃ M) (f : M → α) :
    pullbackScalar φ f = pushforwardScalar φ.symm f := by
  ext x
  simp

/-- Push-forward followed by pull-back along the same bijection is the identity:
`φ_* (φ^* f) = f`. -/
@[simp]
theorem pushforwardScalar_pullbackScalar (φ : M ≃ M) (f : M → α) :
    pushforwardScalar φ (pullbackScalar φ f) = f := by
  ext x
  simp

/-- Pull-back followed by push-forward along the same bijection is the identity:
`φ^* (φ_* f) = f`. -/
@[simp]
theorem pullbackScalar_pushforwardScalar (φ : M ≃ M) (f : M → α) :
    pullbackScalar φ (pushforwardScalar φ f) = f := by
  ext x
  simp

/-- Pull-back along a flow group obeys the contravariant semigroup law. -/
theorem pullbackScalar_toEquiv_add (φ : FlowGroup M) (t s : ℝ) (f : M → α) :
    pullbackScalar (φ.toEquiv (t + s)) f =
      pullbackScalar (φ.toEquiv s) (pullbackScalar (φ.toEquiv t) f) := by
  rw [φ.toEquiv_add, pullbackScalar_trans]

/-- Push-forward along a flow group obeys the covariant semigroup law. -/
theorem pushforwardScalar_toEquiv_add (φ : FlowGroup M) (t s : ℝ) (f : M → α) :
    pushforwardScalar (φ.toEquiv (t + s)) f =
      pushforwardScalar (φ.toEquiv t) (pushforwardScalar (φ.toEquiv s) f) := by
  rw [φ.toEquiv_add, pushforwardScalar_trans]

/-- **Lagrangian trajectory invariance**: a pushed-forward scalar tracer `a_t = (φ_t)_* f₀`
is constant along particle trajectories `x_t = φ_t(x₀)`. -/
@[grind =]
theorem pushforwardScalar_toEquiv_apply_self (φ : FlowGroup M) (t : ℝ) (f₀ : M → α) (x₀ : M) :
    pushforwardScalar (φ.toEquiv t) f₀ (φ.toEquiv t x₀) = f₀ x₀ := by
  simp

/-- Pull-back along `φ_t` evaluated at `φ_t⁻¹(x)` recovers `f₀(x)`. -/
@[grind =]
theorem pullbackScalar_toEquiv_symm_apply_self (φ : FlowGroup M) (t : ℝ) (f₀ : M → α) (x : M) :
    pullbackScalar (φ.toEquiv t) f₀ ((φ.toEquiv t).symm x) = f₀ x := by
  simp

/-- Pull-back preserves pointwise addition of scalar fields. -/
theorem pullbackScalar_add [Add α] (φ : M ≃ M) (f g : M → α) :
    pullbackScalar φ (f + g) = pullbackScalar φ f + pullbackScalar φ g := rfl

/-- Push-forward preserves pointwise addition of scalar fields. -/
theorem pushforwardScalar_add [Add α] (φ : M ≃ M) (f g : M → α) :
    pushforwardScalar φ (f + g) = pushforwardScalar φ f + pushforwardScalar φ g := rfl

/-- Pull-back preserves pointwise scalar multiplication. -/
theorem pullbackScalar_smul [SMul R α] (φ : M ≃ M) (c : R) (f : M → α) :
    pullbackScalar φ (c • f) = c • pullbackScalar φ f := rfl

/-- Push-forward preserves pointwise scalar multiplication. -/
theorem pushforwardScalar_smul [SMul R α] (φ : M ≃ M) (c : R) (f : M → α) :
    pushforwardScalar φ (c • f) = c • pushforwardScalar φ f := rfl

end ScalarTransport

/-! ### Right-invariant Eulerian velocity and particle relabelling symmetry -/

section EulerianVelocity

variable {M E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-invariant Eulerian velocity field of a time-dependent curve of bijections
`ψ : ℝ → E ≃ E`: `u_t(x) = ∂_s|_{s = t} ψ_s(ψ_t⁻¹(x))`. -/
@[expose] noncomputable def curveEulerianVelocity (ψ : ℝ → E ≃ E) (t : ℝ) (x : E) : E :=
  deriv (fun s ↦ ψ s ((ψ t).symm x)) t

/-- Definitional unfolding of `curveEulerianVelocity`. -/
theorem curveEulerianVelocity_def (ψ : ℝ → E ≃ E) (t : ℝ) (x : E) :
    curveEulerianVelocity ψ t x = deriv (fun s ↦ ψ s ((ψ t).symm x)) t := rfl

/-- Pointwise evaluation of `curveEulerianVelocity`. -/
@[simp, grind =]
theorem curveEulerianVelocity_apply (ψ : ℝ → E ≃ E) (t : ℝ) (x : E) :
    curveEulerianVelocity ψ t x = deriv (fun s ↦ ψ s ((ψ t).symm x)) t := rfl

/-- Lagrangian-to-Eulerian reconstruction identity for a curve of bijections:
`u_t(ψ_t(x₀)) = ∂_s|_{s = t} ψ_s(x₀)`. -/
theorem curveEulerianVelocity_apply_self (ψ : ℝ → E ≃ E) (t : ℝ) (x₀ : E) :
    curveEulerianVelocity ψ t (ψ t x₀) = deriv (fun s ↦ ψ s x₀) t := by
  simp

/-- **Right particle relabelling invariance** for any curve of bijections `ψ : ℝ → E ≃ E` and
any relabelling bijection `h : E ≃ E`: replacing `ψ_t` by `ψ_t ∘ h` (`h.trans (ψ t)`) leaves
the Eulerian velocity field unchanged. -/
theorem curveEulerianVelocity_comp_right (ψ : ℝ → E ≃ E) (h : E ≃ E) (t : ℝ) (x : E) :
    curveEulerianVelocity (fun s ↦ h.trans (ψ s)) t x = curveEulerianVelocity ψ t x := by
  simp

/-- Right-invariant Eulerian velocity field of a flow group `φ : FlowGroup E`:
`u_t(x) = ∂_s|_{s = t} φ_s(φ_t⁻¹(x))`. -/
@[expose] noncomputable def eulerianVelocity (φ : FlowGroup E) (t : ℝ) (x : E) : E :=
  curveEulerianVelocity φ.toEquiv t x

/-- Definitional unfolding of `eulerianVelocity`. -/
theorem eulerianVelocity_def (φ : FlowGroup E) (t : ℝ) (x : E) :
    eulerianVelocity φ t x = deriv (fun s ↦ φ.toEquiv s ((φ.toEquiv t).symm x)) t := rfl

/-- `eulerianVelocity φ` is `curveEulerianVelocity φ.toEquiv`. -/
theorem eulerianVelocity_eq_curveEulerianVelocity (φ : FlowGroup E) :
    eulerianVelocity φ = curveEulerianVelocity φ.toEquiv := rfl

/-- Pointwise evaluation of `eulerianVelocity`. -/
@[simp, grind =]
theorem eulerianVelocity_apply (φ : FlowGroup E) (t : ℝ) (x : E) :
    eulerianVelocity φ t x = deriv (fun s ↦ φ.toEquiv s ((φ.toEquiv t).symm x)) t := rfl

/-- **Reconstruction identity**: evaluating the Eulerian velocity field along a particle
trajectory `x_t = φ_t(x₀)` recovers the Lagrangian particle velocity `∂_s|_{s = t} φ_s(x₀)`. -/
theorem eulerianVelocity_apply_self (φ : FlowGroup E) (t : ℝ) (x₀ : E) :
    eulerianVelocity φ t (φ.toEquiv t x₀) = deriv (fun s ↦ φ.toEquiv s x₀) t := by
  simp

/-- Right particle relabelling of a flow `φ : FlowGroup M` by a label bijection `h : M ≃ M`,
producing the relabelled trajectory curve `t ↦ φ_t ∘ h` (`h.trans (φ.toEquiv t)`). -/
@[expose] def rightRelabel (φ : FlowGroup M) (h : M ≃ M) : ℝ → M ≃ M :=
  fun t ↦ h.trans (φ.toEquiv t)

/-- Definitional unfolding of `rightRelabel`. -/
theorem rightRelabel_def (φ : FlowGroup M) (h : M ≃ M) :
    rightRelabel φ h = fun t ↦ h.trans (φ.toEquiv t) := rfl

/-- Pointwise evaluation of `rightRelabel`. -/
@[simp, grind =]
theorem rightRelabel_apply (φ : FlowGroup M) (h : M ≃ M) (t : ℝ) (x : M) :
    rightRelabel φ h t x = φ.toEquiv t (h x) := rfl

/-- Relabelling by the identity bijection recovers the original flow curve. -/
@[simp]
theorem rightRelabel_refl (φ : FlowGroup M) :
    rightRelabel φ (Equiv.refl M) = φ.toEquiv := by
  ext t x
  rfl

/-- Right relabelling is compatible with composition of label bijections. -/
theorem rightRelabel_trans (φ : FlowGroup M) (h₁ h₂ : M ≃ M) :
    rightRelabel φ (h₁.trans h₂) = fun t ↦ h₁.trans (rightRelabel φ h₂ t) := by
  ext t x
  rfl

/-- **Particle relabelling symmetry of the Eulerian velocity**: the Eulerian velocity of the
right-relabelled trajectory curve `t ↦ φ_t ∘ h` agrees identically with `eulerianVelocity φ`. -/
theorem curveEulerianVelocity_rightRelabel (φ : FlowGroup E) (h : E ≃ E) (t : ℝ) (x : E) :
    curveEulerianVelocity (rightRelabel φ h) t x = eulerianVelocity φ t x :=
  curveEulerianVelocity_comp_right φ.toEquiv h t x

/-- If an initial scalar field `f₀` is invariant under the label bijection `h`
(`pullbackScalar h f₀ = f₀`), then pushing `f₀` forward along the right-relabelled flow
`t ↦ φ_t ∘ h` produces the exact same Eulerian scalar field as pushing forward along `φ_t`. -/
theorem pushforwardScalar_rightRelabel_eq (φ : FlowGroup M) (h : M ≃ M) (f₀ : M → α)
    (hf₀ : pullbackScalar h f₀ = f₀) (t : ℝ) :
    pushforwardScalar (rightRelabel φ h t) f₀ = pushforwardScalar (φ.toEquiv t) f₀ := by
  ext x
  have hsymm : f₀ (h.symm ((φ.toEquiv t).symm x)) = f₀ ((φ.toEquiv t).symm x) := by
    have := congrFun hf₀ (h.symm ((φ.toEquiv t).symm x))
    simpa using this.symm
  simpa [rightRelabel, pushforwardScalar_apply] using hsymm

end EulerianVelocity

/-! ### Lie derivative chain rule and Eulerian advection equation -/

section LieDerivAndAdvection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional (Lie) derivative of a map `f : E → F` along a vector field `u : E → E` on a
real normed space, defined via the Fréchet derivative: `(ℒ_u f)(x) = Df(x)(u(x))`. -/
@[expose] noncomputable def scalarLieDeriv (u : E → E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (u x)

/-- Definitional unfolding of `scalarLieDeriv`. -/
theorem scalarLieDeriv_def (u : E → E) (f : E → F) (x : E) :
    scalarLieDeriv u f x = fderiv ℝ f x (u x) := rfl

/-- Pointwise evaluation of `scalarLieDeriv`. -/
@[simp, grind =]
theorem scalarLieDeriv_apply (u : E → E) (f : E → F) (x : E) :
    scalarLieDeriv u f x = fderiv ℝ f x (u x) := rfl

/-- The Lie derivative along the zero vector field vanishes identically. -/
theorem scalarLieDeriv_zero_field (f : E → F) (x : E) :
    scalarLieDeriv 0 f x = 0 := by
  simp

/-- Linearity of `scalarLieDeriv` in the vector field argument under pointwise addition. -/
theorem scalarLieDeriv_add_field (u v : E → E) (f : E → F) (x : E) :
    scalarLieDeriv (u + v) f x = scalarLieDeriv u f x + scalarLieDeriv v f x := by
  simp

/-- Homogeneity of `scalarLieDeriv` in the vector field argument under scalar multiplication. -/
theorem scalarLieDeriv_smul_field (c : ℝ) (u : E → E) (f : E → F) (x : E) :
    scalarLieDeriv (c • u) f x = c • scalarLieDeriv u f x := by
  simp

/-- The Lie derivative of a constant function vanishes. -/
theorem scalarLieDeriv_const (u : E → E) (c : F) (x : E) :
    scalarLieDeriv u (fun _ ↦ c) x = 0 := by
  simp

/-- The Lie derivative of the identity map `id : E → E` along `u` is `u`. -/
theorem scalarLieDeriv_id (u : E → E) (x : E) :
    scalarLieDeriv u id x = u x := by
  simp

/-- Linearity of `scalarLieDeriv` in the differentiable function argument under addition. -/
theorem scalarLieDeriv_add_fun (u : E → E) {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    scalarLieDeriv u (f + g) x = scalarLieDeriv u f x + scalarLieDeriv u g x := by
  simp only [scalarLieDeriv_apply]
  rw [fderiv_add hf hg]
  simp

/-- Homogeneity of `scalarLieDeriv` in the differentiable function argument under scaling. -/
theorem scalarLieDeriv_smul_fun (u : E → E) (c : ℝ) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    scalarLieDeriv u (c • f) x = c • scalarLieDeriv u f x := by
  simp only [scalarLieDeriv_apply]
  rw [fderiv_const_smul hf]
  simp

/-- **Lie chain rule**: if the trajectory `s ↦ φ.toEquiv s x₀` is differentiable at `t`
(so its velocity at `t` is `eulerianVelocity φ t (φ.toEquiv t x₀)`) and `f` is Fréchet
differentiable at `φ.toEquiv t x₀`, then `s ↦ pullbackScalar (φ.toEquiv s) f x₀` has
derivative `pullbackScalar (φ.toEquiv t) (scalarLieDeriv (eulerianVelocity φ t) f) x₀` at `t`. -/
theorem hasDerivAt_pullbackScalar_toEquiv (φ : FlowGroup E) (f : E → F) (t : ℝ) (x₀ : E)
    (hγ : DifferentiableAt ℝ (fun s ↦ φ.toEquiv s x₀) t)
    (hf : DifferentiableAt ℝ f (φ.toEquiv t x₀)) :
    HasDerivAt (fun s ↦ pullbackScalar (φ.toEquiv s) f x₀)
      (pullbackScalar (φ.toEquiv t) (scalarLieDeriv (eulerianVelocity φ t) f) x₀) t := by
  have hγ' : HasDerivAt (fun s ↦ φ.toEquiv s x₀) (eulerianVelocity φ t (φ.toEquiv t x₀)) t := by
    rw [eulerianVelocity_apply_self]
    exact hγ.hasDerivAt
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ'

/-- Derivative form of the Lie chain rule along a flow group. -/
theorem deriv_pullbackScalar_toEquiv (φ : FlowGroup E) (f : E → F) (t : ℝ) (x₀ : E)
    (hγ : DifferentiableAt ℝ (fun s ↦ φ.toEquiv s x₀) t)
    (hf : DifferentiableAt ℝ f (φ.toEquiv t x₀)) :
    deriv (fun s ↦ pullbackScalar (φ.toEquiv s) f x₀) t =
      pullbackScalar (φ.toEquiv t) (scalarLieDeriv (eulerianVelocity φ t) f) x₀ :=
  (hasDerivAt_pullbackScalar_toEquiv φ f t x₀ hγ hf).deriv

/-- **Eulerian advection equation** (from joint differentiability of `a t x := (φ_t)_* f₀ x`):
differentiating the Lagrangian invariance identity `a s (φ_s(x₀)) = f₀(x₀)` at `s = t` with
`x₀ = φ_t⁻¹(x)` yields `∂_t a(t, x) + (ℒ_{u_t} a(t, ·))(x) = 0`. -/
theorem eulerianAdvection_of_differentiableAt_uncurry (φ : FlowGroup E) (f₀ : E → F)
    (t : ℝ) (x : E)
    (ha : DifferentiableAt ℝ
      (Function.uncurry fun s y ↦ pushforwardScalar (φ.toEquiv s) f₀ y) (t, x))
    (hγ : DifferentiableAt ℝ (fun s ↦ φ.toEquiv s ((φ.toEquiv t).symm x)) t) :
    deriv (fun s ↦ pushforwardScalar (φ.toEquiv s) f₀ x) t +
      scalarLieDeriv (eulerianVelocity φ t) (pushforwardScalar (φ.toEquiv t) f₀) x = 0 := by
  set a : ℝ → E → F := fun s y ↦ pushforwardScalar (φ.toEquiv s) f₀ y
  set x₀ : E := (φ.toEquiv t).symm x
  set γ : ℝ → E := fun s ↦ φ.toEquiv s x₀
  have hγt : γ t = x := (φ.toEquiv t).apply_symm_apply x
  have hγ' : HasDerivAt γ (eulerianVelocity φ t x) t := by
    have h1 : HasDerivAt γ (eulerianVelocity φ t (γ t)) t := by
      rw [eulerianVelocity_apply_self]
      exact hγ.hasDerivAt
    rwa [hγt] at h1
  set L : ℝ × E →L[ℝ] F := fderiv ℝ (Function.uncurry a) (t, x)
  have haL : HasFDerivAt (Function.uncurry a) L (t, x) := ha.hasFDerivAt
  have h_time : deriv (fun s ↦ a s x) t = L (1, 0) := by
    have ht_path : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (haL.comp_hasDerivAt t ht_path).deriv
  have h_space : fderiv ℝ (a t) x (eulerianVelocity φ t x) = L (0, eulerianVelocity φ t x) := by
    have hx_path : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (a t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      haL.comp x hx_path
    rw [hcomp.fderiv]
    rfl
  have h_total : HasDerivAt (fun s ↦ a s (γ s)) (L (1, eulerianVelocity φ t x)) t := by
    have hpath : HasDerivAt (fun s ↦ (s, γ s)) (1, eulerianVelocity φ t x) t :=
      (hasDerivAt_id t).prodMk hγ'
    exact haL.comp_hasDerivAt_of_eq t hpath (Prod.ext rfl hγt.symm)
  have h_const : HasDerivAt (fun s ↦ a s (γ s)) 0 t := by
    have h_eq : (fun s ↦ a s (γ s)) = fun _ ↦ f₀ x₀ := by
      ext s
      exact pushforwardScalar_toEquiv_apply_self φ s f₀ x₀
    rw [h_eq]
    exact hasDerivAt_const t (f₀ x₀)
  have h_zero : L (1, eulerianVelocity φ t x) = 0 := h_total.unique h_const
  have h_split : (1, eulerianVelocity φ t x) =
      ((1 : ℝ), (0 : E)) + (0, eulerianVelocity φ t x) := by
    ext <;> simp
  simp only [scalarLieDeriv_apply]
  change deriv (fun s ↦ a s x) t + fderiv ℝ (a t) x (eulerianVelocity φ t x) = 0
  rw [h_time, h_space, ← map_add, ← h_split, h_zero]

end LieDerivAndAdvection

/-! ### Symmetry-breaking isotropy subgroups -/

section IsotropySubgroup

/-- The isotropy (stabilizer) subgroup `G_{a₀} = {g ∈ G | g • a₀ = a₀}` of an advected
quantity `a₀ : V` under a group action `[MulAction G V]`. -/
@[expose] def isotropySubgroup (G : Type*) [Group G] {V : Type*} [MulAction G V] (a₀ : V) :
    Subgroup G :=
  MulAction.stabilizer G a₀

/-- Definitional unfolding of `isotropySubgroup`. -/
theorem isotropySubgroup_def (G : Type*) [Group G] {V : Type*} [MulAction G V] (a₀ : V) :
    isotropySubgroup G a₀ = MulAction.stabilizer G a₀ := rfl

/-- Membership characterization for `isotropySubgroup`: `g ∈ G_{a₀} ↔ g • a₀ = a₀`. -/
@[simp, grind =]
theorem mem_isotropySubgroup_iff {G : Type*} [Group G] {V : Type*} [MulAction G V]
    {a₀ : V} {g : G} :
    g ∈ isotropySubgroup G a₀ ↔ g • a₀ = a₀ := Iff.rfl

/-- **Symmetry-breaking intersection law**: jointly advecting two quantities `(a₀, b₀)`
breaks symmetry down to the intersection `G_{a₀} ⊓ G_{b₀}` of their isotropy subgroups. -/
theorem isotropySubgroup_inf (G : Type*) [Group G] {V W : Type*} [MulAction G V] [MulAction G W]
    (a₀ : V) (b₀ : W) :
    isotropySubgroup G (a₀, b₀) = isotropySubgroup G a₀ ⊓ isotropySubgroup G b₀ := by
  ext g
  simp [Prod.smul_mk]

/-- Jointly advecting an additional parameter `b₀` shrinks the isotropy subgroup. -/
theorem isotropySubgroup_fst_le (G : Type*) [Group G] {V W : Type*} [MulAction G V] [MulAction G W]
    (a₀ : V) (b₀ : W) :
    isotropySubgroup G (a₀, b₀) ≤ isotropySubgroup G a₀ := by
  rw [isotropySubgroup_inf]
  exact inf_le_left

/-- A `G`-equivariant map `f : V → W` cannot shrink the isotropy subgroup:
`G_{a₀} ≤ G_{f(a₀)}`. -/
theorem isotropySubgroup_le_of_equivariant (G : Type*) [Group G] {V W : Type*}
    [MulAction G V] [MulAction G W] (f : V → W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v)
    (a₀ : V) :
    isotropySubgroup G a₀ ≤ isotropySubgroup G (f a₀) := by
  intro g hg
  rw [mem_isotropySubgroup_iff] at hg ⊢
  rw [← hf, hg]

/-- Transporting an advected quantity by `g : G` conjugates its isotropy subgroup:
`h ∈ G_{g • a₀} ↔ g⁻¹ * h * g ∈ G_{a₀}`. -/
theorem mem_isotropySubgroup_smul_iff {G : Type*} [Group G] {V : Type*} [MulAction G V]
    (g h : G) (a₀ : V) :
    h ∈ isotropySubgroup G (g • a₀) ↔ g⁻¹ * h * g ∈ isotropySubgroup G a₀ := by
  simp only [mem_isotropySubgroup_iff, mul_smul]
  constructor
  · intro hh
    rw [hh, inv_smul_smul]
  · intro hh
    calc
      h • g • a₀ = g • (g⁻¹ • h • g • a₀) := by rw [smul_inv_smul]
      _ = g • a₀ := by rw [hh]

end IsotropySubgroup

/-! ### Non-degenerate witness: uniform translation flow on `ℝ` -/

section Witness

/-- Uniform translation flow on `ℝ` with constant velocity `c : ℝ`:
`φ_t(x) = x + t * c`. -/
@[expose] def translationFlow (c : ℝ) : FlowGroup ℝ where
  toEquiv t := Equiv.addRight (t * c)
  toEquiv_zero := by
    ext x
    simp
  toEquiv_add t s := by
    ext x
    simp [add_mul]
    ring

/-- Definitional unfolding of `translationFlow`. -/
theorem translationFlow_toEquiv_def (c t : ℝ) :
    (translationFlow c).toEquiv t = Equiv.addRight (t * c) := rfl

/-- Pointwise evaluation of `translationFlow c`: `φ_t(x) = x + t * c`. -/
@[simp, grind =]
theorem translationFlow_toEquiv_apply (c t x : ℝ) :
    (translationFlow c).toEquiv t x = x + t * c := rfl

/-- Pointwise inverse of `translationFlow c`: `φ_t⁻¹(x) = x - t * c`. -/
@[simp, grind =]
theorem translationFlow_toEquiv_symm_apply (c t x : ℝ) :
    ((translationFlow c).toEquiv t).symm x = x - t * c := rfl

private theorem hasDerivAt_translationFlow_trajectory (c t x₀ : ℝ) :
    HasDerivAt (fun s ↦ (translationFlow c).toEquiv s x₀) c t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s * c) (0 + 1 * c) t :=
    (hasDerivAt_const t x₀).add ((hasDerivAt_id t).mul_const c)
  simpa using h1

/-- The Eulerian velocity field of `translationFlow c` is identically equal to `c`. -/
theorem eulerianVelocity_translationFlow (c t x : ℝ) :
    eulerianVelocity (translationFlow c) t x = c := by
  rw [eulerianVelocity_apply]
  exact (hasDerivAt_translationFlow_trajectory c t (x - t * c)).deriv

/-- The Lie derivative of the coordinate function `id : ℝ → ℝ` along `translationFlow c`
equals `c`. -/
theorem scalarLieDeriv_translationFlow_id (c t x : ℝ) :
    scalarLieDeriv (eulerianVelocity (translationFlow c) t) id x = c := by
  rw [scalarLieDeriv_id, eulerianVelocity_translationFlow]

/-- Non-degeneracy: when `c ≠ 0`, the Lie derivative of `id` along `translationFlow c` is
nonzero. -/
theorem scalarLieDeriv_translationFlow_id_ne_zero {c : ℝ} (hc : c ≠ 0) (t x : ℝ) :
    scalarLieDeriv (eulerianVelocity (translationFlow c) t) id x ≠ 0 := by
  rw [scalarLieDeriv_translationFlow_id]
  exact hc

/-- Explicit verification of the Eulerian advection equation for the advected coordinate
`pushforwardScalar ((translationFlow c).toEquiv t) id`. -/
theorem advection_translationFlow_id (c t x : ℝ) :
    deriv (fun s ↦ pushforwardScalar ((translationFlow c).toEquiv s) id x) t +
      scalarLieDeriv (eulerianVelocity (translationFlow c) t)
        (pushforwardScalar ((translationFlow c).toEquiv t) id) x = 0 := by
  have h_time :
      HasDerivAt (fun s ↦ pushforwardScalar ((translationFlow c).toEquiv s) id x) (-c) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s * c) (0 - 1 * c) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).mul_const c)
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s * c) (-c) t := by
      convert h1 using 1
      ring
    have h_eq : (fun s ↦ pushforwardScalar ((translationFlow c).toEquiv s) id x) =
        fun s : ℝ ↦ x - s * c := by
      ext s
      simp [sub_eq_add_neg]
    rwa [h_eq]
  have h_space :
      HasFDerivAt (pushforwardScalar ((translationFlow c).toEquiv t) id)
        (ContinuousLinearMap.id ℝ ℝ) x := by
    have h1 : HasFDerivAt (fun y : ℝ ↦ y - t * c) (ContinuousLinearMap.id ℝ ℝ) x :=
      (hasFDerivAt_id x).sub_const (t * c)
    have h_eq : pushforwardScalar ((translationFlow c).toEquiv t) id = fun y : ℝ ↦ y - t * c := by
      ext y
      simp [sub_eq_add_neg]
    rwa [h_eq]
  rw [h_time.deriv, scalarLieDeriv_apply, h_space.fderiv, ContinuousLinearMap.id_apply,
    eulerianVelocity_translationFlow]
  ring

/-- Concrete strict symmetry-breaking witness on `Equiv.Perm ℝ`: the transposition
`Equiv.swap (0 : ℝ) 1` fixes `2` (`∈ G_2`) but moves `0` (`∉ G_0`), so jointly fixing `(2, 0)`
strictly shrinks the isotropy subgroup: `G_{(2, 0)} < G_2`. -/
theorem isotropySubgroup_perm_real_strict_lt :
    isotropySubgroup (Equiv.Perm ℝ) ((2 : ℝ), (0 : ℝ)) <
      isotropySubgroup (Equiv.Perm ℝ) (2 : ℝ) := by
  refine lt_of_le_of_ne (isotropySubgroup_fst_le (Equiv.Perm ℝ) (2 : ℝ) (0 : ℝ)) ?_
  intro heq
  have hmem2 : Equiv.swap (0 : ℝ) 1 ∈ isotropySubgroup (Equiv.Perm ℝ) (2 : ℝ) := by
    rw [mem_isotropySubgroup_iff]
    exact Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  rw [← heq, isotropySubgroup_inf, Subgroup.mem_inf, mem_isotropySubgroup_iff] at hmem2
  have h0 : Equiv.swap (0 : ℝ) 1 0 = 0 := hmem2.2
  rw [Equiv.swap_apply_left] at h0
  norm_num at h0

end Witness

end Geometry.AdvectedFlow
