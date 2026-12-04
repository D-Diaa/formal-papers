/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Geometry.Sphere.Quaternion
public import TauCeti.Geometry.Sphere.TangentCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kinematics of Tangent Circles and Quaternionic Tangent Frames

This module develops, unconditionally under standard Lean axioms, the symmetry, differential
kinematics, constant speed, curvature acceleration, and sphere tangency of the parametrized
tangent circles `TauCeti.tangentCircle` in a real inner product space, together with the
algebraic equivariance, linear independence, augmented four-frame, imaginary quaternion span, and
unit `3`-sphere orthonormal basis properties of the quaternionic tangent frame
`TauCeti.quaternionFrame`.

## Main definitions

* `PaperLib.Geometry.Sphere.quaternionAugmentedFrame`: the augmented quaternionic four-frame
  `(x, x <• i, x <• j, x <• k)` obtained by prepending `x` to `TauCeti.quaternionFrame x`.
* `PaperLib.Geometry.Sphere.quaternionAugmentedOrthonormalBasis`: the orthonormal basis of `ℍ`
  over `ℝ` associated with a unit quaternion `x : ℍ`.

## Main results

* `PaperLib.Geometry.Sphere.tangentCircle_eq_midpoint_add`,
  `PaperLib.Geometry.Sphere.tangentCircle_sub_midpoint`,
  `PaperLib.Geometry.Sphere.tangentCircle_sub_mem_span`,
  `PaperLib.Geometry.Sphere.norm_tangentCircle_sub_midpoint`: midpoint decomposition, affine plane
  containment, and constant radius `‖q - p‖ / 2` of `TauCeti.tangentCircle`.
* `PaperLib.Geometry.Sphere.tangentCircle_neg_angle`,
  `PaperLib.Geometry.Sphere.tangentCircle_two_pi_sub`,
  `PaperLib.Geometry.Sphere.tangentCircle_add_pi`: angle reflection and half-period shift
  symmetries of `TauCeti.tangentCircle`.
* `PaperLib.Geometry.Sphere.contDiff_tangentCircle_angle`,
  `PaperLib.Geometry.Sphere.hasDerivAt_tangentCircle`,
  `PaperLib.Geometry.Sphere.deriv_tangentCircle`,
  `PaperLib.Geometry.Sphere.hasDerivAt_deriv_tangentCircle`,
  `PaperLib.Geometry.Sphere.deriv_deriv_tangentCircle`,
  `PaperLib.Geometry.Sphere.iteratedDeriv_two_tangentCircle`,
  `PaperLib.Geometry.Sphere.deriv_deriv_tangentCircle_eq_midpoint_sub`: smoothness, velocity, and
  centripetal acceleration of `TauCeti.tangentCircle`.
* `PaperLib.Geometry.Sphere.norm_deriv_tangentCircle`,
  `PaperLib.Geometry.Sphere.inner_deriv_tangentCircle_sub_midpoint`,
  `PaperLib.Geometry.Sphere.inner_deriv_tangentCircle_self`: constant speed `‖q - p‖ / 2`,
  orthogonality to the radial vector from the midpoint, and tangency to the unit sphere.
* `PaperLib.Geometry.Sphere.map_quaternionFrame`,
  `PaperLib.Geometry.Sphere.norm_quaternionFrame`,
  `PaperLib.Geometry.Sphere.quaternionFrame_zero_vec`,
  `PaperLib.Geometry.Sphere.quaternionFrame_neg`,
  `PaperLib.Geometry.Sphere.quaternionFrame_smul`: norm, linearity, and `ℍᵐᵒᵖ`-equivariance of
  `TauCeti.quaternionFrame`.
* `PaperLib.Geometry.Sphere.inner_quaternionFrame_eq_zero_of_ne`,
  `PaperLib.Geometry.Sphere.linearIndependent_quaternionFrame`,
  `PaperLib.Geometry.Sphere.orthonormal_quaternionAugmentedFrame`,
  `PaperLib.Geometry.Sphere.linearIndependent_quaternionAugmentedFrame`: pairwise orthogonality,
  orthonormality, and `ℝ`-linear independence of `TauCeti.quaternionFrame` and
  `PaperLib.Geometry.Sphere.quaternionAugmentedFrame`.
* `PaperLib.Geometry.Sphere.span_range_quaternionFrame`,
  `PaperLib.Geometry.Sphere.span_quaternionFrame_eq_orthogonal`: identification of the `ℝ`-span of
  `TauCeti.quaternionFrame x` with the purely imaginary quaternion orbit and, on the unit
  `3`-sphere in `ℍ`, with the tangent hyperplane `(ℝ ∙ x)ᗮ`.

## References

* [M. Berger, *Geometry I*][berger1987] (1987), Universitext, ISBN 978-3-540-11658-5.
* [J. Gallier, *Geometric Methods and Applications for Computer Science and
  Engineering*][Gallier2011GeometricMethods] (2011), Springer New York, NY,
  doi:10.1007/978-1-4419-9961-0.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York,
  doi:10.1007/978-1-4419-9982-5.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Springer, ISBN 978-3-031-41025-3.

## Tags

tangent circle, unit sphere, quaternion frame, orthonormal basis, inner product space
-/

public section

open MulOpposite Quaternion Real
open scoped ContDiff RealInnerProductSpace RightActions

namespace PaperLib.Geometry.Sphere

open TauCeti

/-! ### Symmetry, midpoint decomposition, and kinematics of tangent circles -/

section TangentCircle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Expansion of `TauCeti.tangentCircle` around the chord midpoint `(1 / 2 : ℝ) • (p + q)`. -/
theorem tangentCircle_eq_midpoint_add (p u q : V) (θ : ℝ) :
    tangentCircle p u q θ =
      (1 / 2 : ℝ) • (p + q) + (Real.cos θ / 2) • (p - q) + (‖q - p‖ / 2 * Real.sin θ) • u := by
  rw [tangentCircle_def]
  module

/-- Displacement of `TauCeti.tangentCircle` from the chord midpoint `(1 / 2 : ℝ) • (p + q)`. -/
theorem tangentCircle_sub_midpoint (p u q : V) (θ : ℝ) :
    tangentCircle p u q θ - (1 / 2 : ℝ) • (p + q) =
      (Real.cos θ / 2) • (p - q) + (‖q - p‖ / 2 * Real.sin θ) • u := by
  rw [tangentCircle_eq_midpoint_add]
  abel

/-- Every point of `TauCeti.tangentCircle p u q` lies in the affine plane through `p` directed by
`Submodule.span ℝ {q - p, u}`. -/
theorem tangentCircle_sub_mem_span (p u q : V) (θ : ℝ) :
    tangentCircle p u q θ - p ∈ Submodule.span ℝ {q - p, u} := by
  have hsub : tangentCircle p u q θ - p =
      ((1 - Real.cos θ) / 2) • (q - p) + (‖q - p‖ / 2 * Real.sin θ) • u := by
    rw [tangentCircle_def]
    module
  rw [hsub]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma norm_smul_sub_add_half_smul_eq {p u q : V} (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hqu : ⟪q, u⟫ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(a / 2) • (q - p) + (‖q - p‖ / 2 * b) • u‖ = ‖q - p‖ / 2 := by
  have hqp_u : ⟪q - p, u⟫ = 0 := by rw [inner_sub_left, hqu, hpu, sub_zero]
  have hsq : ‖(a / 2) • (q - p) + (‖q - p‖ / 2 * b) • u‖ ^ 2 = (‖q - p‖ / 2) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hqp_u, mul_zero,
      mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu, one_pow, mul_one]
    linear_combination (‖q - p‖ ^ 2 / 4) * hab
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- When `u` is a unit vector orthogonal to `p` and `q`, `TauCeti.tangentCircle p u q` stays at
constant distance `‖q - p‖ / 2` from the chord midpoint `(1 / 2 : ℝ) • (p + q)`. -/
theorem norm_tangentCircle_sub_midpoint {p u q : V} (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hqu : ⟪q, u⟫ = 0) (θ : ℝ) :
    ‖tangentCircle p u q θ - (1 / 2 : ℝ) • (p + q)‖ = ‖q - p‖ / 2 := by
  rw [tangentCircle_sub_midpoint, show (Real.cos θ / 2) • (p - q) =
    ((-Real.cos θ) / 2) • (q - p) by module]
  exact norm_smul_sub_add_half_smul_eq hu hpu hqu (by simp)

/-- Negating the angle in `TauCeti.tangentCircle` reverses the initial tangent vector `u`. -/
@[scoped simp]
theorem tangentCircle_neg_angle (p u q : V) (θ : ℝ) :
    tangentCircle p u q (-θ) = tangentCircle p (-u) q θ := by
  rw [tangentCircle_def, tangentCircle_def, Real.cos_neg, Real.sin_neg, mul_neg, neg_smul,
    smul_neg]

/-- Reflecting the angle across `2 * Real.pi` reverses the initial tangent vector `u`. -/
theorem tangentCircle_two_pi_sub (p u q : V) (θ : ℝ) :
    tangentCircle p u q (2 * Real.pi - θ) = tangentCircle p (-u) q θ := by
  rw [sub_eq_add_neg, add_comm, tangentCircle_add_two_pi, tangentCircle_neg_angle]

/-- Shifting the angle by `Real.pi` swaps `p` and `q` and negates the tangent direction `u`. -/
theorem tangentCircle_add_pi (p u q : V) (θ : ℝ) :
    tangentCircle p u q (θ + Real.pi) = tangentCircle q (-u) p θ := by
  rw [tangentCircle_def, tangentCircle_def, Real.cos_add_pi, Real.sin_add_pi, norm_sub_rev q p]
  module

/-- For fixed `p`, `u`, and `q`, the angle parametrization `TauCeti.tangentCircle p u q` is `C^m`
for every smoothness order `m : ℕ∞ω` (in particular smooth and real-analytic). -/
theorem contDiff_tangentCircle_angle {m : ℕ∞ω} (p u q : V) :
    ContDiff ℝ m (tangentCircle p u q) := by
  have h : tangentCircle p u q = fun θ ↦
      ((1 + Real.cos θ) / 2) • p + ((1 - Real.cos θ) / 2) • q + (‖q - p‖ / 2 * Real.sin θ) • u :=
    funext (tangentCircle_def p u q)
  rw [h]
  fun_prop

/-- First derivative of `TauCeti.tangentCircle p u q` at angle `θ` as a `HasDerivAt` statement. -/
theorem hasDerivAt_tangentCircle (p u q : V) (θ : ℝ) :
    HasDerivAt (tangentCircle p u q)
      ((Real.sin θ / 2) • (q - p) + (‖q - p‖ / 2 * Real.cos θ) • u) θ := by
  have h : tangentCircle p u q = fun t ↦
      ((1 + Real.cos t) / 2) • p + ((1 - Real.cos t) / 2) • q + (‖q - p‖ / 2 * Real.sin t) • u :=
    funext (tangentCircle_def p u q)
  rw [h]
  have h1 : HasDerivAt (fun t ↦ (1 + Real.cos t) / 2) (-Real.sin θ / 2) θ := by
    simpa [neg_div] using ((Real.hasDerivAt_cos θ).const_add 1).div_const 2
  have h2 : HasDerivAt (fun t ↦ (1 - Real.cos t) / 2) (Real.sin θ / 2) θ := by
    simpa using ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2
  have h3 : HasDerivAt (fun t ↦ ‖q - p‖ / 2 * Real.sin t) (‖q - p‖ / 2 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (‖q - p‖ / 2)
  convert ((h1.smul_const p).add (h2.smul_const q)).add (h3.smul_const u) using 1
  module

/-- Velocity vector of `TauCeti.tangentCircle p u q` at angle `θ`. -/
theorem deriv_tangentCircle (p u q : V) (θ : ℝ) :
    deriv (tangentCircle p u q) θ =
      (Real.sin θ / 2) • (q - p) + (‖q - p‖ / 2 * Real.cos θ) • u :=
  (hasDerivAt_tangentCircle p u q θ).deriv

/-- Initial velocity of `TauCeti.tangentCircle p u q` at `θ = 0`. -/
@[scoped simp]
theorem deriv_tangentCircle_zero (p u q : V) :
    deriv (tangentCircle p u q) 0 = (‖q - p‖ / 2) • u := by
  simp [deriv_tangentCircle]

/-- Velocity of `TauCeti.tangentCircle p u q` at the half-period `θ = Real.pi`. -/
@[scoped simp]
theorem deriv_tangentCircle_pi (p u q : V) :
    deriv (tangentCircle p u q) Real.pi = -((‖q - p‖ / 2) • u) := by
  simp [deriv_tangentCircle]

/-- Second derivative of `TauCeti.tangentCircle p u q` at angle `θ` as a `HasDerivAt` statement
for `deriv (TauCeti.tangentCircle p u q)`. -/
theorem hasDerivAt_deriv_tangentCircle (p u q : V) (θ : ℝ) :
    HasDerivAt (deriv (tangentCircle p u q))
      ((Real.cos θ / 2) • (q - p) - (‖q - p‖ / 2 * Real.sin θ) • u) θ := by
  have h : deriv (tangentCircle p u q) = fun t ↦
      (Real.sin t / 2) • (q - p) + (‖q - p‖ / 2 * Real.cos t) • u :=
    funext (deriv_tangentCircle p u q)
  rw [h]
  have h1 : HasDerivAt (fun t ↦ Real.sin t / 2) (Real.cos θ / 2) θ :=
    (Real.hasDerivAt_sin θ).div_const 2
  have h2 : HasDerivAt (fun t ↦ ‖q - p‖ / 2 * Real.cos t) (-(‖q - p‖ / 2 * Real.sin θ)) θ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul (‖q - p‖ / 2)
  convert (h1.smul_const (q - p)).add (h2.smul_const u) using 1
  module

/-- Acceleration vector `deriv (deriv (TauCeti.tangentCircle p u q)) θ` at angle `θ`. -/
theorem deriv_deriv_tangentCircle (p u q : V) (θ : ℝ) :
    deriv (deriv (tangentCircle p u q)) θ =
      (Real.cos θ / 2) • (q - p) - (‖q - p‖ / 2 * Real.sin θ) • u :=
  (hasDerivAt_deriv_tangentCircle p u q θ).deriv

/-- Second iterated derivative `iteratedDeriv 2 (TauCeti.tangentCircle p u q) θ` at angle `θ`. -/
theorem iteratedDeriv_two_tangentCircle (p u q : V) (θ : ℝ) :
    iteratedDeriv 2 (tangentCircle p u q) θ =
      (Real.cos θ / 2) • (q - p) - (‖q - p‖ / 2 * Real.sin θ) • u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_tangentCircle]

/-- Centripetal form of the acceleration of `TauCeti.tangentCircle`: the second derivative points
from `TauCeti.tangentCircle p u q θ` toward the chord midpoint `(1 / 2 : ℝ) • (p + q)`. -/
theorem deriv_deriv_tangentCircle_eq_midpoint_sub (p u q : V) (θ : ℝ) :
    deriv (deriv (tangentCircle p u q)) θ =
      (1 / 2 : ℝ) • (p + q) - tangentCircle p u q θ := by
  rw [deriv_deriv_tangentCircle, tangentCircle_eq_midpoint_add]
  module

/-- When `u` is a unit vector orthogonal to `p` and `q`, `TauCeti.tangentCircle p u q` moves at
constant speed `‖q - p‖ / 2`. -/
theorem norm_deriv_tangentCircle {p u q : V} (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hqu : ⟪q, u⟫ = 0) (θ : ℝ) :
    ‖deriv (tangentCircle p u q) θ‖ = ‖q - p‖ / 2 := by
  rw [deriv_tangentCircle]
  exact norm_smul_sub_add_half_smul_eq hu hpu hqu (Real.sin_sq_add_cos_sq θ)

/-- When `u` is a unit vector orthogonal to `p` and `q`, the velocity of
`TauCeti.tangentCircle p u q` is orthogonal to the radial vector from `(1 / 2 : ℝ) • (p + q)`. -/
theorem inner_deriv_tangentCircle_sub_midpoint {p u q : V} (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hqu : ⟪q, u⟫ = 0) (θ : ℝ) :
    ⟪deriv (tangentCircle p u q) θ, tangentCircle p u q θ - (1 / 2 : ℝ) • (p + q)⟫ = 0 := by
  have hqp_u : ⟪q - p, u⟫ = 0 := by rw [inner_sub_left, hqu, hpu, sub_zero]
  have hu_pq : ⟪u, p - q⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm p u, real_inner_comm q u, hpu, hqu, sub_zero]
  have hqp_pq : ⟪q - p, p - q⟫ = -‖q - p‖ ^ 2 := by
    rw [show p - q = -(q - p) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [deriv_tangentCircle, tangentCircle_sub_midpoint, inner_add_left, inner_add_right,
    inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, hqp_pq, hqp_u, hu_pq,
    real_inner_self_eq_norm_sq, hu]
  ring

/-- When `p` and `q` are unit vectors orthogonal to the unit vector `u`, the velocity of
`TauCeti.tangentCircle p u q` is everywhere tangent to the unit sphere. -/
theorem inner_deriv_tangentCircle_self {p u q : V} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1)
    (hpu : ⟪p, u⟫ = 0) (hq : ‖q‖ = 1) (hqu : ⟪q, u⟫ = 0) (θ : ℝ) :
    ⟪deriv (tangentCircle p u q) θ, tangentCircle p u q θ⟫ = 0 := by
  have hmid : ⟪deriv (tangentCircle p u q) θ, (1 / 2 : ℝ) • (p + q)⟫ = 0 := by
    have hqp_add : ⟪q - p, p + q⟫ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hp, hq, real_inner_comm q p]
      ring
    have hu_add : ⟪u, p + q⟫ = 0 := by
      rw [inner_add_right, real_inner_comm p u, real_inner_comm q u, hpu, hqu, add_zero]
    rw [deriv_tangentCircle, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hqp_add, hu_add]
    ring
  calc ⟪deriv (tangentCircle p u q) θ, tangentCircle p u q θ⟫
      = ⟪deriv (tangentCircle p u q) θ,
          (tangentCircle p u q θ - (1 / 2 : ℝ) • (p + q)) + (1 / 2 : ℝ) • (p + q)⟫ := by
        rw [sub_add_cancel]
    _ = 0 := by
      rw [inner_add_right, inner_deriv_tangentCircle_sub_midpoint hu hpu hqu θ, hmid, add_zero]

end TangentCircle

/-! ### Algebraic equivariance, augmented frame, and span of the quaternionic tangent frame -/

section LinearEquivariance

variable {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [Module ℍᵐᵒᵖ E] [Module ℍᵐᵒᵖ F]

/-- Every `ℍᵐᵒᵖ`-linear map (right `ℍ`-linear map) commutes with `TauCeti.quaternionFrame`. -/
theorem map_quaternionFrame (f : E →ₗ[ℍᵐᵒᵖ] F) (x : E) (j : Fin 3) :
    f (TauCeti.quaternionFrame x j) = TauCeti.quaternionFrame (f x) j := by
  fin_cases j <;> simp

end LinearEquivariance

section AugmentedFrameDefs

variable {E : Type*} [SMul ℍᵐᵒᵖ E]

/-- The augmented quaternionic four-frame `(x, x <• i, x <• j, x <• k)` obtained by prepending `x`
to `TauCeti.quaternionFrame x`. -/
def quaternionAugmentedFrame (x : E) : Fin 4 → E :=
  Fin.cons x (quaternionFrame x)

/-- Defining formula of `PaperLib.Geometry.Sphere.quaternionAugmentedFrame` via `Fin.cons`. -/
theorem quaternionAugmentedFrame_def (x : E) :
    quaternionAugmentedFrame x = Fin.cons x (quaternionFrame x) :=
  (rfl)

/-- The initial vector of `PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` is `x`. -/
@[simp, grind =]
theorem quaternionAugmentedFrame_zero (x : E) :
    quaternionAugmentedFrame x 0 = x :=
  (rfl)

/-- On successor indices, `PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` agrees with
`TauCeti.quaternionFrame x`. -/
@[simp, grind =]
theorem quaternionAugmentedFrame_succ (x : E) (j : Fin 3) :
    quaternionAugmentedFrame x j.succ = quaternionFrame x j :=
  (rfl)

end AugmentedFrameDefs

section QuaternionFrameAlgebra

/-- At the zero vector, `TauCeti.quaternionFrame` vanishes identically. -/
@[scoped simp]
theorem quaternionFrame_zero_vec {E : Type*} [Zero E] [SMulZeroClass ℍᵐᵒᵖ E] :
    quaternionFrame (0 : E) = 0 := by
  ext j
  fin_cases j <;> simp

/-- `TauCeti.quaternionFrame` commutes with negation of the base vector. -/
@[scoped simp]
theorem quaternionFrame_neg {E : Type*} [AddGroup E] [DistribSMul ℍᵐᵒᵖ E] (x : E) (j : Fin 3) :
    quaternionFrame (-x) j = -quaternionFrame x j := by
  fin_cases j <;> simp

/-- `TauCeti.quaternionFrame` commutes with real scalar multiplication whenever the `ℝ` and `ℍᵐᵒᵖ`
actions commute. -/
theorem quaternionFrame_smul {E : Type*} [SMul ℝ E] [SMul ℍᵐᵒᵖ E] [SMulCommClass ℝ ℍᵐᵒᵖ E]
    (c : ℝ) (x : E) (j : Fin 3) :
    quaternionFrame (c • x) j = c • quaternionFrame x j := by
  fin_cases j <;> simp [smul_comm]

private lemma norm_unit_quaternion_mk (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ‖(⟨a, b, c, d⟩ : ℍ)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def', h, Real.sqrt_one]

/-- Every vector in `TauCeti.quaternionFrame x` has the same norm as `x`. -/
@[scoped simp]
theorem norm_quaternionFrame {E : Type*} [Norm E] [SMul ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]
    (x : E) (j : Fin 3) :
    ‖quaternionFrame x j‖ = ‖x‖ := by
  fin_cases j
  · simp [norm_smul, norm_op, norm_unit_quaternion_mk 0 1 0 0 (by norm_num)]
  · simp [norm_smul, norm_op, norm_unit_quaternion_mk 0 0 1 0 (by norm_num)]
  · simp [norm_smul, norm_op, norm_unit_quaternion_mk 0 0 0 1 (by norm_num)]

/-- Every vector in `PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` has the same norm as
`x`. -/
@[simp]
theorem norm_quaternionAugmentedFrame {E : Type*} [Norm E] [SMul ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]
    (x : E) (i : Fin 4) :
    ‖quaternionAugmentedFrame x i‖ = ‖x‖ := by
  refine Fin.cases ?_ ?_ i <;> simp

end QuaternionFrameAlgebra

section QuaternionFrameOrthogonal

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- Distinct vectors of `TauCeti.quaternionFrame x` are orthogonal. -/
theorem inner_quaternionFrame_eq_zero_of_ne (x : E) {i j : Fin 3} (hij : i ≠ j) :
    ⟪quaternionFrame x i, quaternionFrame x j⟫ = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [Quaternion.inner_def]

/-- Distinct vectors of `PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` are orthogonal. -/
theorem inner_quaternionAugmentedFrame_eq_zero_of_ne (x : E) {i j : Fin 4} (hij : i ≠ j) :
    ⟪quaternionAugmentedFrame x i, quaternionAugmentedFrame x j⟫ = 0 := by
  revert hij
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · refine Fin.cases (fun h ↦ (h rfl).elim) (fun l _ ↦ ?_) j
    rw [quaternionAugmentedFrame_zero, quaternionAugmentedFrame_succ, real_inner_comm,
      inner_quaternionFrame_self]
  · refine Fin.cases (fun _ ↦ ?_) (fun l hkl ↦ ?_) j
    · rw [quaternionAugmentedFrame_succ, quaternionAugmentedFrame_zero, inner_quaternionFrame_self]
    · rw [quaternionAugmentedFrame_succ, quaternionAugmentedFrame_succ]
      exact inner_quaternionFrame_eq_zero_of_ne x ((Fin.succ_injective _).ne_iff.mp hkl)

/-- For a unit vector `x`, the augmented four-frame
`PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` is orthonormal over `ℝ`. -/
theorem orthonormal_quaternionAugmentedFrame {x : E} (hx : ‖x‖ = 1) :
    Orthonormal ℝ (quaternionAugmentedFrame x) := by
  rw [quaternionAugmentedFrame_def]
  exact orthonormal_vecCons_quaternionFrame hx

end QuaternionFrameOrthogonal

section QuaternionFrameLinearIndependent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- For a nonzero vector `x`, the four vectors of
`PaperLib.Geometry.Sphere.quaternionAugmentedFrame x` are `ℝ`-linearly independent. -/
theorem linearIndependent_quaternionAugmentedFrame {x : E} (hx : x ≠ 0) :
    LinearIndependent ℝ (quaternionAugmentedFrame x) := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_)
    (fun i j hij ↦ inner_quaternionAugmentedFrame_eq_zero_of_ne x hij)
  rw [← norm_ne_zero_iff, norm_quaternionAugmentedFrame, norm_ne_zero_iff]
  exact hx

/-- For a nonzero vector `x`, the three vectors of `TauCeti.quaternionFrame x` are `ℝ`-linearly
independent. -/
theorem linearIndependent_quaternionFrame {x : E} (hx : x ≠ 0) :
    LinearIndependent ℝ (quaternionFrame x) :=
  (linearIndependent_quaternionAugmentedFrame hx).comp Fin.succ (Fin.succ_injective _)

end QuaternionFrameLinearIndependent

section ImaginarySpan

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- The `ℝ`-linear span of `TauCeti.quaternionFrame x` coincides with the set of vectors obtained
from `x` by right multiplication with purely imaginary quaternions (`q.re = 0`). -/
theorem span_range_quaternionFrame (x : E) :
    (Submodule.span ℝ (Set.range (quaternionFrame x)) : Set E) =
      {y : E | ∃ q : ℍ, q.re = 0 ∧ x <• q = y} := by
  ext y
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · -- Forward inclusion: span elements arise from purely imaginary quaternions.
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact ⟨⟨0, 1, 0, 0⟩, rfl, (quaternionFrame_zero x).symm⟩
      · exact ⟨⟨0, 0, 1, 0⟩, rfl, (quaternionFrame_one x).symm⟩
      · exact ⟨⟨0, 0, 0, 1⟩, rfl, (quaternionFrame_two x).symm⟩
    · exact ⟨0, rfl, by simp⟩
    · rintro u v _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p + q, by simp [hp, hq], by rw [op_add, add_smul]⟩
    · rintro c u _ ⟨q, hq, rfl⟩
      exact ⟨c • q, by simp [hq], by rw [op_smul, smul_assoc]⟩
  · -- Reverse inclusion: expand purely imaginary `q` in the `(i, j, k)` basis.
    rintro ⟨q, hq, rfl⟩
    have hq_decomp : q =
        q.imI • (⟨0, 1, 0, 0⟩ : ℍ) + q.imJ • (⟨0, 0, 1, 0⟩ : ℍ) + q.imK • (⟨0, 0, 0, 1⟩ : ℍ) := by
      ext <;> simp [hq]
    have hx_decomp : x <• q =
        q.imI • quaternionFrame x 0 + q.imJ • quaternionFrame x 1 +
          q.imK • quaternionFrame x 2 := by
      nth_rw 1 [hq_decomp]
      rw [op_add, op_add, add_smul, add_smul, op_smul, op_smul, op_smul,
        smul_assoc, smul_assoc, smul_assoc, quaternionFrame_zero, quaternionFrame_one,
        quaternionFrame_two]
    rw [hx_decomp]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

end ImaginarySpan

section QuaternionThreeSphere

private noncomputable def mulLeftLinearIsometryEquiv {x : ℍ} (hx : ‖x‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := x * q
  map_add' q r := mul_add x q r
  map_smul' c q := by simp [Algebra.mul_smul_comm]
  invFun q := star x * q
  left_inv q := by
    dsimp only
    have hxs : star x * x = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hx, mul_one,
        Quaternion.coe_one]
    rw [← mul_assoc, hxs, one_mul]
  right_inv q := by
    dsimp only
    have hsx : x * star x = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx, mul_one,
        Quaternion.coe_one]
    rw [← mul_assoc, hsx, one_mul]
  norm_map' q := by
    change ‖x * q‖ = ‖q‖
    rw [norm_mul, hx, one_mul]

private lemma mulLeftLinearIsometryEquiv_apply {x : ℍ} (hx : ‖x‖ = 1) (q : ℍ) :
    mulLeftLinearIsometryEquiv hx q = x * q :=
  (rfl)

private lemma mulLeftLinearIsometryEquiv_symm_apply {x : ℍ} (hx : ‖x‖ = 1) (q : ℍ) :
    (mulLeftLinearIsometryEquiv hx).symm q = star x * q :=
  (rfl)

/-- For a unit quaternion `x : ℍ`, the augmented four-frame `(x, x <• i, x <• j, x <• k)` forms an
orthonormal basis of `ℍ` over `ℝ`. -/
noncomputable def quaternionAugmentedOrthonormalBasis {x : ℍ} (hx : ‖x‖ = 1) :
    OrthonormalBasis (Fin 4) ℝ ℍ :=
  Quaternion.orthonormalBasisOneIJK.map (mulLeftLinearIsometryEquiv hx)

/-- The underlying vector family of `PaperLib.Geometry.Sphere.quaternionAugmentedOrthonormalBasis`
is `PaperLib.Geometry.Sphere.quaternionAugmentedFrame x`. -/
@[simp, grind =]
theorem coe_quaternionAugmentedOrthonormalBasis {x : ℍ} (hx : ‖x‖ = 1) :
    (quaternionAugmentedOrthonormalBasis hx : Fin 4 → ℍ) = quaternionAugmentedFrame x := by
  ext i : 1
  rw [quaternionAugmentedOrthonormalBasis, OrthonormalBasis.map_apply,
    Quaternion.coe_orthonormalBasisOneIJK, mulLeftLinearIsometryEquiv_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · rw [quaternionAugmentedFrame_succ]
    fin_cases j <;> simp

/-- Pointwise evaluation formula for
`PaperLib.Geometry.Sphere.quaternionAugmentedOrthonormalBasis`. -/
theorem quaternionAugmentedOrthonormalBasis_def {x : ℍ} (hx : ‖x‖ = 1) (i : Fin 4) :
    quaternionAugmentedOrthonormalBasis hx i = quaternionAugmentedFrame x i := by
  rw [coe_quaternionAugmentedOrthonormalBasis]

/-- Coordinate representation of `q : ℍ` in
`PaperLib.Geometry.Sphere.quaternionAugmentedOrthonormalBasis hx`. -/
@[simp, grind =]
theorem quaternionAugmentedOrthonormalBasis_repr_apply {x : ℍ} (hx : ‖x‖ = 1) (q : ℍ) :
    (quaternionAugmentedOrthonormalBasis hx).repr q =
      Quaternion.linearIsometryEquivTuple (star x * q) := by
  simp [quaternionAugmentedOrthonormalBasis, OrthonormalBasis.map,
    mulLeftLinearIsometryEquiv_symm_apply]

/-- Inverse coordinate map of `PaperLib.Geometry.Sphere.quaternionAugmentedOrthonormalBasis hx`. -/
@[simp, grind =]
theorem quaternionAugmentedOrthonormalBasis_repr_symm_apply {x : ℍ} (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (quaternionAugmentedOrthonormalBasis hx).repr.symm v =
      x * Quaternion.linearIsometryEquivTuple.symm v := by
  simp [quaternionAugmentedOrthonormalBasis, OrthonormalBasis.map,
    mulLeftLinearIsometryEquiv_apply]

/-- For a unit quaternion `x : ℍ`, the three vectors `TauCeti.quaternionFrame x` span the tangent
hyperplane `(ℝ ∙ x)ᗮ` to the unit `3`-sphere `sphere (0 : ℍ) 1` at `x`. -/
theorem span_quaternionFrame_eq_orthogonal {x : ℍ} (hx : ‖x‖ = 1) :
    Submodule.span ℝ (Set.range (quaternionFrame x)) = (ℝ ∙ x)ᗮ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_quaternionFrame_self x j
  · intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
    let b := quaternionAugmentedOrthonormalBasis hx
    have hexp := b.sum_repr' v
    rw [Fin.sum_univ_succ] at hexp
    have hb0 : b 0 = x := by simp [b]
    have hbsucc (j : Fin 3) : b j.succ = quaternionFrame x j := by simp [b]
    rw [hb0, hv, zero_smul, zero_add] at hexp
    rw [← hexp]
    refine sum_mem fun j _ ↦ ?_
    rw [hbsucc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Concrete positive witness on `ℍ`: the imaginary unit `i = ⟨0, 1, 0, 0⟩` lies in the span of
`TauCeti.quaternionFrame (1 : ℍ)`. -/
theorem imI_mem_span_quaternionFrame_one :
    (⟨0, 1, 0, 0⟩ : ℍ) ∈ Submodule.span ℝ (Set.range (quaternionFrame (1 : ℍ))) := by
  have h : quaternionFrame (1 : ℍ) 0 = ⟨0, 1, 0, 0⟩ := by simp
  rw [← h]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- Concrete negative witness on `ℍ`: the real unit `(1 : ℍ)` does not lie in the span of
`TauCeti.quaternionFrame (1 : ℍ)`. -/
theorem one_notMem_span_quaternionFrame_one :
    (1 : ℍ) ∉ Submodule.span ℝ (Set.range (quaternionFrame (1 : ℍ))) := by
  rw [span_quaternionFrame_eq_orthogonal norm_one,
    Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-- Concrete witness for `TauCeti.tangentCircle` on `ℍ`: the semicircle from `1` to `-1` tangent
to `i = ⟨0, 1, 0, 0⟩` passes through `i` at `θ = Real.pi / 2` with unit speed. -/
theorem tangentCircle_quaternion_pi_div_two :
    tangentCircle (1 : ℍ) ⟨0, 1, 0, 0⟩ (-1) (Real.pi / 2) = ⟨0, 1, 0, 0⟩ ∧
      ‖deriv (tangentCircle (1 : ℍ) ⟨0, 1, 0, 0⟩ (-1)) 0‖ = 1 := by
  have hnorm_two : ‖(-1 : ℍ) - 1‖ = 2 := by
    have htwo : (-1 : ℍ) - 1 = (-2 : ℝ) • (1 : ℍ) := by ext <;> simp; norm_num
    rw [htwo, norm_smul, norm_one, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [tangentCircle_def, Real.cos_pi_div_two, Real.sin_pi_div_two, hnorm_two]
    ext <;> simp
  · rw [deriv_tangentCircle_zero, hnorm_two, div_self two_ne_zero, one_smul]
    exact norm_unit_quaternion_mk 0 1 0 0 (by norm_num)

end QuaternionThreeSphere

end PaperLib.Geometry.Sphere
