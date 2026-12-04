/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Boris and Modified Boris Integrators for Lorentz Dynamics

This module develops continuous-time charged-particle Lorentz dynamics on
`EuclideanSpace ℝ (Fin 3)`, parallel and perpendicular magnetic-field projections, the magnetic
moment and its strong-field rescaling, the Boris Cayley magnetic rotation isometry, algebraic
equivalence between the staggered one-step Boris velocity integrator and the symmetric two-step
Boris position scheme, discrete kinetic-power and axial angular momentum conservation laws, the
Lubich–Shi modified Boris scheme with grad-B force and parallel velocity initialization, and
the perpendicular nondegeneracy operator on `(ℝ ∙ B x)ᗮ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `NumericalAnalysis.euclidCross`, `NumericalAnalysis.fieldParallelProj`,
  `NumericalAnalysis.fieldPerpProj`: continuous bilinear Euclidean cross product and orthogonal
  magnetic-field projections on `EuclideanSpace ℝ (Fin 3)`.
- `NumericalAnalysis.IsLorentzSolutionOn`, `NumericalAnalysis.magneticMoment`: continuous
  Lorentz trajectories and the first adiabatic invariant
  `μ_B(x, v) = ‖v × B(x)‖ ^ 2 / (2 * ‖B(x)‖ ^ 3)`.
- `NumericalAnalysis.borisCayley`: the Boris Cayley magnetic rotation bundled as a linear
  isometric equivalence on `EuclideanSpace ℝ (Fin 3)`.
- `NumericalAnalysis.borisHalfVelStep`, `NumericalAnalysis.borisCenteredVel`,
  `NumericalAnalysis.borisSecondDiff`, `NumericalAnalysis.borisForwardVel`,
  `NumericalAnalysis.IsTwoStepBorisOn`, `NumericalAnalysis.borisTrajectoryPairs`,
  `NumericalAnalysis.borisTrajectory`: staggered velocity update, symmetric finite-difference
  operators, two-step Boris predicate, and explicit trajectory rollout.
- `NumericalAnalysis.modifiedBorisForce`, `NumericalAnalysis.modifiedBorisInitVel`,
  `NumericalAnalysis.IsModifiedBorisOn`, `NumericalAnalysis.modifiedBorisTrajectory`,
  `NumericalAnalysis.borisNondegeneracyMap`: modified Boris grad-B force, parallel initial
  velocity, trajectory rollout, and perpendicular nondegeneracy operator on `(ℝ ∙ B x)ᗮ`.

## Main results

- `NumericalAnalysis.IsLorentzSolutionOn.energy_eq`,
  `NumericalAnalysis.IsLorentzSolutionOn.angularMomentum_eq`: exact conservation of total energy
  and axial angular momentum for continuous Lorentz trajectories.
- `NumericalAnalysis.magneticMoment_eq_norm_fieldPerpProj_sq`,
  `NumericalAnalysis.magneticMoment_inv_smul`: perpendicular-projection identity and strong-field
  scaling `μ_{(1 / ε) • B₁}(x, v) = ε * μ_{B₁}(x, v)` for `0 < ε`.
- `NumericalAnalysis.borisCayley_eq_iff`,
  `NumericalAnalysis.borisSecondDiff_eq_iff_borisForwardVel_eq`,
  `NumericalAnalysis.isTwoStepBorisOn_borisTrajectory`,
  `NumericalAnalysis.IsTwoStepBorisOn.eq_borisTrajectory`: implicit-midpoint characterization of
  the Cayley rotation, one-step/two-step Boris equivalence, and rollout existence and uniqueness.
- `NumericalAnalysis.IsTwoStepBorisOn.kinetic_power_step`,
  `NumericalAnalysis.IsTwoStepBorisOn.angularMomentum_step`,
  `NumericalAnalysis.IsTwoStepBorisOn.angularMomentum_const`: exact discrete kinetic-power and
  axial angular momentum conservation laws.
- `NumericalAnalysis.modifiedBorisForce_inv_smul`,
  `NumericalAnalysis.euclidCross_modifiedBorisInitVel_B`,
  `NumericalAnalysis.isModifiedBorisOn_modifiedBorisTrajectory`,
  `NumericalAnalysis.IsModifiedBorisOn.eq_modifiedBorisTrajectory`,
  `NumericalAnalysis.borisNondegeneracyMap_bijective_of_lt`: strong-field force invariance,
  well-posedness of modified Boris rollouts, and smallness nondegeneracy criterion.

## References

- J. P. Boris, *Relativistic plasma simulation–optimization of a hybrid code*, Proceedings of the
  Fourth Conference on Numerical Simulation of Plasmas, Naval Research Laboratory, Washington,
  D.C., 1970, pp. 3–67.
- E. Hairer and C. Lubich, *Energy behaviour of the Boris method for charged-particle dynamics*,
  BIT Numerical Mathematics **58** (2018), no. 4, 969–979, doi:10.1007/s10543-018-0713-1.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer-Verlag, Berlin, 2002,
  doi:10.1007/978-3-662-05018-7.
- B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge University Press,
  2005, doi:10.1017/cbo9780511614118.

## Tags

Boris integrator, modified Boris, Lorentz force, Cayley rotation, magnetic moment, geometric
numerical integration, time integration
-/

public section

open ContinuousLinearMap InnerProductSpace Matrix WithLp
open scoped RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace NumericalAnalysis

/-! ### Section 1: Euclidean 3D Cross Product and Magnetic Field Projections -/

section CrossProduct

private lemma inner_eq_coord (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_coord (u : E3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

private lemma norm_sq_sub_norm_sq_eq_inner (w v : E3) : ‖w‖ ^ 2 - ‖v‖ ^ 2 = ⟪w + v, w - v⟫ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v w]
  ring

/-- Continuous bilinear Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, lifting
`Matrix.crossProduct` across `PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)`. -/
@[expose] noncomputable def euclidCross : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  (LinearMap.mk₂ ℝ (fun u v : E3 ↦ e.symm (e u ⨯₃ e v))
    (fun u₁ u₂ v ↦ by simp [map_add]) (fun c u v ↦ by simp [map_smul])
    (fun u v₁ v₂ ↦ by simp [map_add]) (fun c u v ↦ by simp [map_smul])).mkContinuous₂ 1
    fun u v ↦ by
      change ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [InnerProductGeometry.norm_ofLp_crossProduct, one_mul]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Real.sin_le_one _)

/-- Definitional characterization of `euclidCross` in terms of `Matrix.crossProduct`. -/
theorem euclidCross_def (u v : E3) : euclidCross u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

/-- Zeroth Cartesian coordinate of `euclidCross u v`. -/
@[simp, grind =] theorem euclidCross_apply_zero (u v : E3) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- First Cartesian coordinate of `euclidCross u v`. -/
@[simp, grind =] theorem euclidCross_apply_one (u v : E3) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Second Cartesian coordinate of `euclidCross u v`. -/
@[simp, grind =] theorem euclidCross_apply_two (u v : E3) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Alternating property `u × u = 0` of the Euclidean cross product. -/
@[simp, grind =] theorem euclidCross_self (u : E3) : euclidCross u u = 0 :=
  PiLp.ext fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, euclidCross_apply_zero, PiLp.zero_apply]; ring
    · simp only [Fin.mk_one, euclidCross_apply_one, PiLp.zero_apply]; ring
    · simp only [Fin.reduceFinMk, euclidCross_apply_two, PiLp.zero_apply]; ring

/-- Skew-symmetry `u × v = -(v × u)` of the Euclidean cross product. -/
theorem euclidCross_anticomm (u v : E3) : euclidCross u v = -euclidCross v u :=
  PiLp.ext fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, euclidCross_apply_zero, PiLp.neg_apply]; ring
    · simp only [Fin.mk_one, euclidCross_apply_one, PiLp.neg_apply]; ring
    · simp only [Fin.reduceFinMk, euclidCross_apply_two, PiLp.neg_apply]; ring

/-- Orthogonality `⟪u, u × v⟫ = 0` on the left. -/
@[simp, grind =] theorem inner_euclidCross_self_left (u v : E3) : ⟪u, euclidCross u v⟫ = 0 := by
  rw [inner_eq_coord]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Orthogonality `⟪v, u × v⟫ = 0` on the right. -/
@[simp, grind =] theorem inner_euclidCross_self_right (u v : E3) : ⟪v, euclidCross u v⟫ = 0 := by
  rw [inner_eq_coord]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Orthogonality `⟪u × v, u⟫ = 0` on the left. -/
@[simp, grind =] theorem inner_self_euclidCross_left (u v : E3) : ⟪euclidCross u v, u⟫ = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_left]

/-- Orthogonality `⟪u × v, v⟫ = 0` on the right. -/
@[simp, grind =] theorem inner_self_euclidCross_right (u v : E3) : ⟪euclidCross u v, v⟫ = 0 := by
  rw [real_inner_comm, inner_euclidCross_self_right]

/-- Cyclic invariance `⟪u, v × w⟫ = ⟪u × v, w⟫` of the scalar triple product on `E3`. -/
theorem inner_euclidCross_cyclic (u v w : E3) : ⟪u, euclidCross v w⟫ = ⟪euclidCross u v, w⟫ := by
  rw [inner_eq_coord, inner_eq_coord]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Skew-adjointness `⟪u × w, v⟫ = -⟪u, v × w⟫` of right cross-product multiplication. -/
theorem inner_euclidCross_skew (u v w : E3) : ⟪euclidCross u w, v⟫ = -⟪u, euclidCross v w⟫ := by
  rw [inner_eq_coord, inner_eq_coord]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Lagrange's identity `‖u × v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2` on `E3`. -/
theorem norm_euclidCross_sq (u v : E3) :
    ‖euclidCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_eq_coord, norm_sq_eq_coord, norm_sq_eq_coord, inner_eq_coord]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
  ring

/-- Submultiplicative norm bound `‖u × v‖ ≤ ‖u‖ * ‖v‖` on `E3`. -/
theorem norm_euclidCross_le (u v : E3) : ‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v)), mul_pow,
    norm_euclidCross_sq]
  linarith [sq_nonneg ⟪u, v⟫]

/-- For orthogonal vectors `⟪u, e⟫ = 0`, `‖u × e‖ = ‖u‖ * ‖e‖`. -/
theorem norm_euclidCross_of_inner_eq_zero {u e : E3} (h : ⟪u, e⟫ = 0) :
    ‖euclidCross u e‖ = ‖u‖ * ‖e‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg e)), mul_pow,
    norm_euclidCross_sq, h]
  ring

/-- Cross product with an orthogonal unit vector preserves the Euclidean norm. -/
theorem norm_euclidCross_unit_of_inner_eq_zero {u e : E3} (he : ‖e‖ = 1) (h : ⟪u, e⟫ = 0) :
    ‖euclidCross u e‖ = ‖u‖ := by
  rw [norm_euclidCross_of_inner_eq_zero h, he, mul_one]

/-- Left vector triple product identity `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem euclidCross_euclidCross_left (u v w : E3) :
    euclidCross (euclidCross u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u :=
  PiLp.ext fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring
    · simp only [Fin.mk_one, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring
    · simp only [Fin.reduceFinMk, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring

/-- Right vector triple product identity `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem euclidCross_euclidCross_right (u v w : E3) :
    euclidCross u (euclidCross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w :=
  PiLp.ext fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring
    · simp only [Fin.mk_one, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring
    · simp only [Fin.reduceFinMk, euclidCross_apply_zero, euclidCross_apply_one,
        euclidCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord]
      ring

/-- Iterated cross product with a unit vector `e`: `(v × e) × e = -(v - ⟪e, v⟫ • e)`. -/
theorem euclidCross_euclidCross_unit {v e : E3} (he : ‖e‖ = 1) :
    euclidCross (euclidCross v e) e = -(v - ⟪e, v⟫ • e) := by
  rw [euclidCross_euclidCross_left, real_inner_self_eq_norm_sq, he, one_pow, one_smul,
    real_inner_comm, neg_sub]

end CrossProduct

end NumericalAnalysis

/-- Product rule `(u × v)' = u' × v + u × v'` for `HasDerivAt` on `E3`. -/
theorem HasDerivAt.euclidCross {u v : ℝ → E3} {u' v' : E3} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ NumericalAnalysis.euclidCross (u s) (v s))
      (NumericalAnalysis.euclidCross u' (v t) + NumericalAnalysis.euclidCross (u t) v') t :=
  (NumericalAnalysis.euclidCross.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

/-- Product rule `(u × v)' = u' × v + u × v'` for `HasDerivWithinAt` on `E3`. -/
theorem HasDerivWithinAt.euclidCross {u v : ℝ → E3} {u' v' : E3} {I : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun s ↦ NumericalAnalysis.euclidCross (u s) (v s))
      (NumericalAnalysis.euclidCross u' (v t) + NumericalAnalysis.euclidCross (u t) v') I t :=
  (NumericalAnalysis.euclidCross.hasFDerivAt.comp_hasDerivWithinAt t hu).clm_apply hv

/-- Fréchet product rule for `euclidCross` on `E3`. -/
theorem HasFDerivAt.euclidCross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : G → E3} {u' v' : G →L[ℝ] E3} {x : G}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ NumericalAnalysis.euclidCross (u y) (v y))
      ((NumericalAnalysis.euclidCross.flip (v x)).comp u' +
        (NumericalAnalysis.euclidCross (u x)).comp v') x := by
  have happ := (NumericalAnalysis.euclidCross.hasFDerivAt.comp x hu).clm_apply hv
  dsimp only [Function.comp_apply] at happ
  rwa [show (NumericalAnalysis.euclidCross (u x)).comp v' +
      (NumericalAnalysis.euclidCross.comp u').flip (v x) =
      (NumericalAnalysis.euclidCross.flip (v x)).comp u' +
        (NumericalAnalysis.euclidCross (u x)).comp v' from by
      ext y : 1
      exact add_comm _ _] at happ

namespace NumericalAnalysis

section FieldProjections

/-- Orthogonal projection `v ↦ (⟪b, v⟫ / ‖b‖ ^ 2) • b` onto `ℝ ∙ b` (equal to `0` when `b = 0`). -/
@[expose] noncomputable def fieldParallelProj (b : E3) : E3 →L[ℝ] E3 :=
  (1 / ‖b‖ ^ 2) • (innerSL ℝ b).smulRight b

/-- Definitional characterization of `fieldParallelProj`. -/
theorem fieldParallelProj_def (b : E3) :
    fieldParallelProj b = (1 / ‖b‖ ^ 2) • (innerSL ℝ b).smulRight b := rfl

/-- Pointwise evaluation of `fieldParallelProj b`. -/
@[grind =] theorem fieldParallelProj_apply (b v : E3) :
    fieldParallelProj b v = (⟪b, v⟫ / ‖b‖ ^ 2) • b := by
  rw [fieldParallelProj_def, smul_apply, smulRight_apply, innerSL_apply_apply, smul_smul,
    one_div_mul_eq_div]

/-- Orthogonal projection `v ↦ v - fieldParallelProj b v` onto `(ℝ ∙ b)ᗮ`. -/
@[expose] noncomputable def fieldPerpProj (b : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - fieldParallelProj b

/-- Definitional characterization of `fieldPerpProj`. -/
theorem fieldPerpProj_def (b : E3) :
    fieldPerpProj b = ContinuousLinearMap.id ℝ E3 - fieldParallelProj b := rfl

/-- Pointwise evaluation of `fieldPerpProj b`. -/
@[grind =] theorem fieldPerpProj_apply (b v : E3) :
    fieldPerpProj b v = v - (⟪b, v⟫ / ‖b‖ ^ 2) • b := by
  rw [fieldPerpProj_def, sub_apply, ContinuousLinearMap.id_apply, fieldParallelProj_apply]

/-- `fieldParallelProj` vanishes at `b = 0`. -/
@[simp, grind =] theorem fieldParallelProj_zero : fieldParallelProj 0 = 0 := by
  ext v : 1
  simp [fieldParallelProj_apply]

/-- `fieldPerpProj` is the identity at `b = 0`. -/
@[simp, grind =] theorem fieldPerpProj_zero : fieldPerpProj 0 = ContinuousLinearMap.id ℝ E3 := by
  rw [fieldPerpProj_def, fieldParallelProj_zero, sub_zero]

/-- Parallel-perpendicular decomposition `fieldParallelProj b v + fieldPerpProj b v = v`. -/
theorem fieldParallelProj_add_fieldPerpProj (b v : E3) :
    fieldParallelProj b v + fieldPerpProj b v = v := by
  rw [fieldPerpProj_def, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

/-- Along a unit vector `e`, `fieldParallelProj e v = ⟪e, v⟫ • e`. -/
theorem fieldParallelProj_of_norm_eq_one {e : E3} (he : ‖e‖ = 1) (v : E3) :
    fieldParallelProj e v = ⟪e, v⟫ • e := by
  rw [fieldParallelProj_apply, he, one_pow, div_one]

/-- Along a unit vector `e`, `fieldPerpProj e v = v - ⟪e, v⟫ • e`. -/
theorem fieldPerpProj_of_norm_eq_one {e : E3} (he : ‖e‖ = 1) (v : E3) :
    fieldPerpProj e v = v - ⟪e, v⟫ • e := by
  rw [fieldPerpProj_apply, he, one_pow, div_one]

/-- Scale invariance of `fieldParallelProj` under nonzero scalar multiples `c ≠ 0`. -/
theorem fieldParallelProj_smul {c : ℝ} (hc : c ≠ 0) (b : E3) :
    fieldParallelProj (c • b) = fieldParallelProj b := by
  ext v : 1
  simp only [fieldParallelProj_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_smul]
  refine congr_arg (· • b) ?_
  rw [show c * ⟪b, v⟫ / (c ^ 2 * ‖b‖ ^ 2) * c = (c ^ 2 * ⟪b, v⟫) / (c ^ 2 * ‖b‖ ^ 2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Scale invariance of `fieldPerpProj` under nonzero scalar multiples `c ≠ 0`. -/
theorem fieldPerpProj_smul {c : ℝ} (hc : c ≠ 0) (b : E3) :
    fieldPerpProj (c • b) = fieldPerpProj b := by
  rw [fieldPerpProj_def, fieldPerpProj_def, fieldParallelProj_smul hc]

/-- Idempotence of `fieldParallelProj b`. -/
@[simp, grind =] theorem fieldParallelProj_idem (b v : E3) :
    fieldParallelProj b (fieldParallelProj b v) = fieldParallelProj b v := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [fieldParallelProj_apply, fieldParallelProj_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))]

/-- Mutual annihilation `fieldParallelProj b (fieldPerpProj b v) = 0`. -/
@[simp, grind =] theorem fieldParallelProj_fieldPerpProj (b v : E3) :
    fieldParallelProj b (fieldPerpProj b v) = 0 := by
  rw [fieldPerpProj_def, sub_apply, ContinuousLinearMap.id_apply, map_sub, fieldParallelProj_idem,
    sub_self]

/-- Mutual annihilation `fieldPerpProj b (fieldParallelProj b v) = 0`. -/
@[simp, grind =] theorem fieldPerpProj_fieldParallelProj (b v : E3) :
    fieldPerpProj b (fieldParallelProj b v) = 0 := by
  rw [fieldPerpProj_def, sub_apply, ContinuousLinearMap.id_apply, fieldParallelProj_idem, sub_self]

/-- Idempotence of `fieldPerpProj b`. -/
@[simp, grind =] theorem fieldPerpProj_idem (b v : E3) :
    fieldPerpProj b (fieldPerpProj b v) = fieldPerpProj b v := by
  nth_rw 1 [fieldPerpProj_def]
  rw [sub_apply, ContinuousLinearMap.id_apply, fieldParallelProj_fieldPerpProj, sub_zero]

/-- `fieldPerpProj b v` is orthogonal to `b`. -/
@[simp, grind =] theorem inner_self_fieldPerpProj (b v : E3) : ⟪b, fieldPerpProj b v⟫ = 0 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [fieldPerpProj_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)), sub_self]

/-- Parallel and perpendicular projections are mutually orthogonal. -/
@[simp, grind =] theorem inner_fieldParallelProj_fieldPerpProj (b u v : E3) :
    ⟪fieldParallelProj b u, fieldPerpProj b v⟫ = 0 := by
  rw [fieldParallelProj_apply, real_inner_smul_left, inner_self_fieldPerpProj, mul_zero]

/-- Pythagorean decomposition `‖v‖ ^ 2 = ‖fieldParallelProj b v‖ ^ 2 + ‖fieldPerpProj b v‖ ^ 2`. -/
theorem norm_sq_eq_fieldParallelProj_add_fieldPerpProj (b v : E3) :
    ‖v‖ ^ 2 = ‖fieldParallelProj b v‖ ^ 2 + ‖fieldPerpProj b v‖ ^ 2 := by
  conv_lhs => rw [← fieldParallelProj_add_fieldPerpProj b v]
  rw [norm_add_sq_real, inner_fieldParallelProj_fieldPerpProj, mul_zero, add_zero]

/-- `fieldPerpProj b` is norm-nonexpansive: `‖fieldPerpProj b v‖ ≤ ‖v‖`. -/
theorem norm_fieldPerpProj_le (b v : E3) : ‖fieldPerpProj b v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_fieldParallelProj_add_fieldPerpProj b v]
  linarith [sq_nonneg ‖fieldParallelProj b v‖]

/-- Crossing the parallel projection with `b` vanishes. -/
@[simp, grind =] theorem euclidCross_fieldParallelProj_self (b v : E3) :
    euclidCross (fieldParallelProj b v) b = 0 := by
  rw [fieldParallelProj_apply, map_smul, smul_apply, euclidCross_self, smul_zero]

/-- Crossing `v` with `b` depends only on `fieldPerpProj b v`. -/
@[simp, grind =] theorem euclidCross_fieldPerpProj_self (b v : E3) :
    euclidCross (fieldPerpProj b v) b = euclidCross v b := by
  conv_rhs => rw [← fieldParallelProj_add_fieldPerpProj b v]
  rw [map_add, add_apply, euclidCross_fieldParallelProj_self, zero_add]

/-- Double cross-product formula `fieldPerpProj b v = -(‖b‖ ^ 2)⁻¹ • ((v × b) × b)` for `b ≠ 0`. -/
theorem fieldPerpProj_eq_neg_euclidCross_twice {b : E3} (hb : b ≠ 0) (v : E3) :
    fieldPerpProj b v = -(‖b‖ ^ 2)⁻¹ • euclidCross (euclidCross v b) b := by
  have : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  rw [euclidCross_euclidCross_left, real_inner_self_eq_norm_sq, real_inner_comm b v,
    fieldPerpProj_apply]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Norm identity `‖v × b‖ = ‖fieldPerpProj b v‖ * ‖b‖` valid for all `b, v : E3`. -/
theorem norm_euclidCross_eq_norm_fieldPerpProj_mul (b v : E3) :
    ‖euclidCross v b‖ = ‖fieldPerpProj b v‖ * ‖b‖ := by
  rw [← euclidCross_fieldPerpProj_self b v]
  exact norm_euclidCross_of_inner_eq_zero (by rw [real_inner_comm, inner_self_fieldPerpProj])

/-- `fieldPerpProj b v` always lies in the orthogonal complement `(ℝ ∙ b)ᗮ`. -/
theorem fieldPerpProj_mem_orthogonal (b v : E3) : fieldPerpProj b v ∈ (ℝ ∙ b)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_self_fieldPerpProj b v)

/-- Vectors in `(ℝ ∙ b)ᗮ` are annihilated by `fieldParallelProj b`. -/
theorem fieldParallelProj_eq_zero_of_mem_orthogonal {b v : E3} (hv : v ∈ (ℝ ∙ b)ᗮ) :
    fieldParallelProj b v = 0 := by
  rw [fieldParallelProj_apply, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, zero_div,
    zero_smul]

/-- `fieldPerpProj b` acts as the identity on `(ℝ ∙ b)ᗮ`. -/
theorem fieldPerpProj_eq_self_of_mem_orthogonal {b v : E3} (hv : v ∈ (ℝ ∙ b)ᗮ) :
    fieldPerpProj b v = v := by
  rw [fieldPerpProj_def, sub_apply, ContinuousLinearMap.id_apply,
    fieldParallelProj_eq_zero_of_mem_orthogonal hv, sub_zero]

end FieldProjections

/-! ### Section 2: Continuous Lorentz Dynamics, Conservation Laws, and Magnetic Moment -/

section ContinuousLorentz

/-- `(x, v)` solves the continuous Lorentz equations `x' = v`, `v' = v × B(x) + E(x)` within `I`. -/
@[expose] def IsLorentzSolutionOn (B E : E3 → E3) (x v : ℝ → E3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt x (v t) I t ∧
    HasDerivWithinAt v (euclidCross (v t) (B (x t)) + E (x t)) I t

/-- Definitional unfolding of `IsLorentzSolutionOn`. -/
theorem isLorentzSolutionOn_def (B E : E3 → E3) (x v : ℝ → E3) (I : Set ℝ) :
    IsLorentzSolutionOn B E x v I = (∀ t ∈ I, HasDerivWithinAt x (v t) I t ∧
      HasDerivWithinAt v (euclidCross (v t) (B (x t)) + E (x t)) I t) := rfl

/-- Characterization of `IsLorentzSolutionOn`. -/
theorem isLorentzSolutionOn_iff {B E : E3 → E3} {x v : ℝ → E3} {I : Set ℝ} :
    IsLorentzSolutionOn B E x v I ↔ ∀ t ∈ I, HasDerivWithinAt x (v t) I t ∧
      HasDerivWithinAt v (euclidCross (v t) (B (x t)) + E (x t)) I t := Iff.rfl

/-- Restriction of a continuous Lorentz solution to a smaller time subset `I ⊆ J`. -/
theorem IsLorentzSolutionOn.mono {B E : E3 → E3} {x v : ℝ → E3} {I J : Set ℝ}
    (h : IsLorentzSolutionOn B E x v J) (hIJ : I ⊆ J) : IsLorentzSolutionOn B E x v I :=
  fun t ht ↦ ⟨(h t (hIJ ht)).1.mono hIJ, (h t (hIJ ht)).2.mono hIJ⟩

/-- Constructor for `IsLorentzSolutionOn` from pointwise `HasDerivAt` hypotheses on `I`. -/
theorem isLorentzSolutionOn_of_hasDerivAt {B E : E3 → E3} {x v : ℝ → E3} (I : Set ℝ)
    (hx : ∀ t ∈ I, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (euclidCross (v t) (B (x t)) + E (x t)) t) :
    IsLorentzSolutionOn B E x v I :=
  fun t ht ↦ ⟨(hx t ht).hasDerivWithinAt, (hv t ht).hasDerivWithinAt⟩

private lemma eq_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    (hf : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt f 0 (Set.Icc t₀ T) s) :
    ∀ t ∈ Set.Icc t₀ T, f t = f t₀ := fun t ht ↦ by
  have hle : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ by simp)
      (convex_Icc t₀ T) (Set.left_mem_Icc.mpr ht₀) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

/-- Exact conservation of total energy `‖v t‖ ^ 2 / 2 + φ (x t)` on `[t₀, T]` when `E = -∇φ`. -/
theorem IsLorentzSolutionOn.energy_eq {B E : E3 → E3} {x v : ℝ → E3} {φ : E3 → ℝ}
    {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (hsol : IsLorentzSolutionOn B E x v (Set.Icc t₀ T))
    (hφ : ∀ t ∈ Set.Icc t₀ T, HasGradientAt φ (-E (x t)) (x t)) :
    ∀ t ∈ Set.Icc t₀ T, ‖v t‖ ^ 2 / 2 + φ (x t) = ‖v t₀‖ ^ 2 / 2 + φ (x t₀) := by
  refine eq_on_Icc_of_hasDerivWithinAt_zero ht₀ fun s hs ↦ ?_
  obtain ⟨hx, hv⟩ := hsol s hs
  have hkin : HasDerivWithinAt (fun τ ↦ ‖v τ‖ ^ 2 / 2) ⟪v s, E (x s)⟫ (Set.Icc t₀ T) s := by
    convert hv.norm_sq.div_const 2 using 1
    rw [inner_add_right, inner_euclidCross_self_left, zero_add]
    ring
  have hpot : HasDerivWithinAt (fun τ ↦ φ (x τ)) (-⟪v s, E (x s)⟫) (Set.Icc t₀ T) s := by
    have hc := (hφ s hs).hasFDerivAt.comp_hasDerivWithinAt s hx
    rwa [Function.comp_def, toDual_apply_apply, inner_neg_left, real_inner_comm] at hc
  have hsum := hkin.fun_add hpot
  rwa [add_neg_cancel] at hsum

/-- Exact conservation of axial angular momentum `⟪axis, x t × v t⟫` on `[t₀, T]`. -/
theorem IsLorentzSolutionOn.angularMomentum_eq {B E : E3 → E3} {x v : ℝ → E3}
    {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (hsol : IsLorentzSolutionOn B E x v (Set.Icc t₀ T)) (axis : E3)
    (htorque : ∀ t ∈ Set.Icc t₀ T,
      ⟪euclidCross axis (x t), euclidCross (v t) (B (x t)) + E (x t)⟫ = 0) :
    ∀ t ∈ Set.Icc t₀ T,
      ⟪axis, euclidCross (x t) (v t)⟫ = ⟪axis, euclidCross (x t₀) (v t₀)⟫ := by
  refine eq_on_Icc_of_hasDerivWithinAt_zero ht₀ fun s hs ↦ ?_
  obtain ⟨hx, hv⟩ := hsol s hs
  have hcross := hx.euclidCross hv
  rw [euclidCross_self, zero_add] at hcross
  have hinner := (hasDerivWithinAt_const s (Set.Icc t₀ T) axis).inner ℝ hcross
  rwa [inner_zero_left, add_zero, inner_euclidCross_cyclic, htorque s hs] at hinner

/-- Classical magnetic moment `μ_B(x, v) = ‖v × B(x)‖ ^ 2 / (2 * ‖B(x)‖ ^ 3)`. -/
@[expose] noncomputable def magneticMoment (B : E3 → E3) (x v : E3) : ℝ :=
  ‖euclidCross v (B x)‖ ^ 2 / (2 * ‖B x‖ ^ 3)

/-- Definitional formula for `magneticMoment`. -/
theorem magneticMoment_def (B : E3 → E3) (x v : E3) :
    magneticMoment B x v = ‖euclidCross v (B x)‖ ^ 2 / (2 * ‖B x‖ ^ 3) := rfl

/-- Nonnegativity of `magneticMoment`. -/
@[simp] theorem magneticMoment_nonneg (B : E3 → E3) (x v : E3) : 0 ≤ magneticMoment B x v := by
  rw [magneticMoment_def]
  positivity

/-- Vanishing of `magneticMoment` at zero velocity. -/
@[simp, grind =] theorem magneticMoment_zero_vel (B : E3 → E3) (x : E3) :
    magneticMoment B x 0 = 0 := by
  simp [magneticMoment_def]

/-- `magneticMoment B x v = 0` at points where the magnetic field vanishes. -/
theorem magneticMoment_of_B_eq_zero {B : E3 → E3} {x : E3} (hB : B x = 0) (v : E3) :
    magneticMoment B x v = 0 := by
  simp [magneticMoment_def, hB]

/-- Strong-field rescaling `μ_{ε⁻¹ B₁}(x, v) = ε * μ_{B₁}(x, v)` for `0 < ε`. -/
theorem magneticMoment_inv_smul' {ε : ℝ} (hε : 0 < ε) (B₁ : E3 → E3) (x v : E3) :
    magneticMoment (fun y ↦ ε⁻¹ • B₁ y) x v = ε * magneticMoment B₁ x v := by
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  rw [magneticMoment_def, magneticMoment_def, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hinv_pos, mul_pow, mul_pow,
    show 2 * ((ε⁻¹) ^ 3 * ‖B₁ x‖ ^ 3) = (ε⁻¹) ^ 2 * (ε⁻¹ * (2 * ‖B₁ x‖ ^ 3)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hinv_pos.ne'), div_mul_eq_div_div_swap, div_inv_eq_mul,
    mul_comm]

/-- Strong-field rescaling `μ_{(1 / ε) • B₁}(x, v) = ε * μ_{B₁}(x, v)` for `0 < ε`. -/
theorem magneticMoment_inv_smul {ε : ℝ} (hε : 0 < ε) (B₁ : E3 → E3) (x v : E3) :
    magneticMoment (fun y ↦ (1 / ε) • B₁ y) x v = ε * magneticMoment B₁ x v := by
  simpa only [one_div] using magneticMoment_inv_smul' hε B₁ x v

/-- Perpendicular-projection form `μ_B(x, v) = ‖fieldPerpProj (B x) v‖ ^ 2 / (2 * ‖B x‖)`. -/
theorem magneticMoment_eq_norm_fieldPerpProj_sq {B : E3 → E3} {x : E3} (hB : B x ≠ 0) (v : E3) :
    magneticMoment B x v = ‖fieldPerpProj (B x) v‖ ^ 2 / (2 * ‖B x‖) := by
  rw [magneticMoment_def, norm_euclidCross_eq_norm_fieldPerpProj_mul, mul_pow,
    show 2 * ‖B x‖ ^ 3 = (2 * ‖B x‖) * ‖B x‖ ^ 2 by ring]
  exact mul_div_mul_right _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB))

end ContinuousLorentz

/-! ### Section 3: Boris Cayley Rotation, One-Step/Two-Step Boris, and Modified Boris -/

section BorisCayley

private lemma borisCayley_aux_eq_iff (t v w : E3) :
    v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t = w ↔
      w - v = euclidCross (w + v) t := by
  have hden : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, fun hw ↦ ?_⟩
  · -- Step 1: Forward direction by direct coordinate verification.
    rintro rfl
    exact PiLp.ext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two, norm_sq_eq_coord]
        field_simp
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two, norm_sq_eq_coord]
        field_simp
        ring
      · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two, norm_sq_eq_coord]
        field_simp
        ring
  · -- Step 2: Converse direction by solving `d = 2 (v × t) + d × t` for `d = w - v`.
    have hdt : ⟪w - v, t⟫ = 0 := by rw [hw, inner_self_euclidCross_right]
    have hd1 : w - v = (2 : ℝ) • euclidCross v t + euclidCross (w - v) t := by
      have hsum : w + v = (2 : ℝ) • v + (w - v) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      nth_rw 1 [hw]
      rw [hsum, map_add, map_smul, add_apply, smul_apply]
    have hdcross :
        euclidCross (w - v) t = (2 : ℝ) • euclidCross (euclidCross v t) t - ‖t‖ ^ 2 • (w - v) := by
      nth_rw 1 [hd1]
      rw [map_add, map_smul, add_apply, smul_apply, euclidCross_euclidCross_left (w - v) t t, hdt,
        zero_smul, real_inner_self_eq_norm_sq, zero_sub, ← sub_eq_add_neg]
    have hsolve : (1 + ‖t‖ ^ 2) • (w - v) = (2 : ℝ) • euclidCross (v + euclidCross v t) t := by
      rw [add_smul, one_smul, map_add, add_apply, smul_add]
      nth_rw 1 [hd1]
      rw [hdcross]
      abel
    have hdiff : w - v = (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t := by
      rw [show w - v = (1 + ‖t‖ ^ 2)⁻¹ • ((1 + ‖t‖ ^ 2) • (w - v)) by
        rw [smul_smul, inv_mul_cancel₀ hden, one_smul], hsolve, smul_smul]
      congr 1
      ring
    rw [← hdiff, add_sub_cancel]

/-- The Boris Cayley magnetic rotation `v ↦ v + (2 / (1 + ‖t‖ ^ 2)) • ((v + v × t) × t)` on `E3`,
bundled as a linear isometric equivalence with inverse `borisCayley (-t)`. -/
@[expose] noncomputable def borisCayley (t : E3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t
  invFun v := v + (2 / (1 + ‖-t‖ ^ 2)) • euclidCross (v + euclidCross v (-t)) (-t)
  map_add' u v := by
    simp only [map_add, add_apply, smul_add]
    abel
  map_smul' r v := by
    rw [RingHom.id_apply, map_smul, smul_apply, ← smul_add, map_smul, smul_apply, smul_add,
      smul_comm]
  left_inv v := by
    set u := v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t
    rw [borisCayley_aux_eq_iff, ← neg_sub u v, (borisCayley_aux_eq_iff t v u).mp rfl,
      add_comm v u, ContinuousLinearMap.map_neg]
  right_inv v := by
    set u := v + (2 / (1 + ‖-t‖ ^ 2)) • euclidCross (v + euclidCross v (-t)) (-t)
    rw [borisCayley_aux_eq_iff, ← neg_sub u v, (borisCayley_aux_eq_iff (-t) v u).mp rfl,
      add_comm v u, ContinuousLinearMap.map_neg, neg_neg]
  norm_map' v := by
    set w := v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t
    have hw : w - v = euclidCross (w + v) t := (borisCayley_aux_eq_iff t v w).mp rfl
    have hsq : ‖w‖ ^ 2 - ‖v‖ ^ 2 = 0 := by
      rw [norm_sq_sub_norm_sq_eq_inner, hw, inner_euclidCross_self_left]
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp (sub_eq_zero.mp hsq)

/-- Definitional formula for `borisCayley`. -/
theorem borisCayley_def (t v : E3) :
    borisCayley t v = v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t := rfl

/-- Pointwise evaluation of `borisCayley`. -/
@[grind =] theorem borisCayley_apply (t v : E3) :
    borisCayley t v = v + (2 / (1 + ‖t‖ ^ 2)) • euclidCross (v + euclidCross v t) t := rfl

/-- `borisCayley 0` is the identity isometry on `E3`. -/
@[simp, grind =] theorem borisCayley_zero : borisCayley 0 = LinearIsometryEquiv.refl ℝ E3 := by
  ext v : 1
  simp [borisCayley_apply]

/-- The inverse of `borisCayley t` is `borisCayley (-t)`. -/
@[simp, grind =] theorem borisCayley_symm (t : E3) : (borisCayley t).symm = borisCayley (-t) := by
  ext v : 1
  rfl

/-- `borisCayley t` fixes its rotation vector `t`. -/
@[simp, grind =] theorem borisCayley_self (t : E3) : borisCayley t t = t := by
  simp [borisCayley_apply]

/-- Implicit-midpoint characterization `borisCayley t v = w ↔ w - v = (w + v) × t`. -/
theorem borisCayley_eq_iff (t v w : E3) : borisCayley t v = w ↔ w - v = euclidCross (w + v) t :=
  borisCayley_aux_eq_iff t v w

/-- `borisCayley t` preserves the component along the rotation vector `t`. -/
theorem inner_borisCayley_self (t v : E3) : ⟪t, borisCayley t v⟫ = ⟪t, v⟫ := by
  rw [borisCayley_apply, inner_add_right, real_inner_smul_right, inner_euclidCross_self_right,
    mul_zero, add_zero]

end BorisCayley

section StaggeredAndTwoStepBoris

/-- Staggered one-step Boris half-step velocity map. -/
@[expose] noncomputable def borisHalfVelStep (B E : E3 → E3) (h : ℝ) (x vHalf : E3) : E3 :=
  borisCayley ((h / 2) • B x) (vHalf + (h / 2) • E x) + (h / 2) • E x

/-- Definitional formula for `borisHalfVelStep`. -/
theorem borisHalfVelStep_def (B E : E3 → E3) (h : ℝ) (x vHalf : E3) :
    borisHalfVelStep B E h x vHalf =
      borisCayley ((h / 2) • B x) (vHalf + (h / 2) • E x) + (h / 2) • E x := rfl

/-- Pointwise evaluation of `borisHalfVelStep`. -/
@[simp, grind =] theorem borisHalfVelStep_apply (B E : E3 → E3) (h : ℝ) (x vHalf : E3) :
    borisHalfVelStep B E h x vHalf =
      borisCayley ((h / 2) • B x) (vHalf + (h / 2) • E x) + (h / 2) • E x := rfl

/-- Centered discrete velocity `(1 / (2 * h)) • (x (n + 1) - x (n - 1))`. -/
@[expose] noncomputable def borisCenteredVel (h : ℝ) (x : ℤ → E3) (n : ℤ) : E3 :=
  (1 / (2 * h)) • (x (n + 1) - x (n - 1))

/-- Definitional formula for `borisCenteredVel`. -/
theorem borisCenteredVel_def (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisCenteredVel h x n = (1 / (2 * h)) • (x (n + 1) - x (n - 1)) := rfl

/-- Pointwise evaluation of `borisCenteredVel`. -/
@[grind =] theorem borisCenteredVel_apply (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisCenteredVel h x n = (1 / (2 * h)) • (x (n + 1) - x (n - 1)) := rfl

/-- Symmetric second finite difference `(1 / h ^ 2) • (x (n + 1) - 2 • x n + x (n - 1))`. -/
@[expose] noncomputable def borisSecondDiff (h : ℝ) (x : ℤ → E3) (n : ℤ) : E3 :=
  (1 / h ^ 2) • (x (n + 1) - 2 • x n + x (n - 1))

/-- Definitional formula for `borisSecondDiff`. -/
theorem borisSecondDiff_def (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisSecondDiff h x n = (1 / h ^ 2) • (x (n + 1) - 2 • x n + x (n - 1)) := rfl

/-- Pointwise evaluation of `borisSecondDiff`. -/
@[grind =] theorem borisSecondDiff_apply (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisSecondDiff h x n = (1 / h ^ 2) • (x (n + 1) - 2 • x n + x (n - 1)) := rfl

/-- Staggered forward difference velocity `(1 / h) • (x (n + 1) - x n)`. -/
@[expose] noncomputable def borisForwardVel (h : ℝ) (x : ℤ → E3) (n : ℤ) : E3 :=
  (1 / h) • (x (n + 1) - x n)

/-- Definitional formula for `borisForwardVel`. -/
theorem borisForwardVel_def (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisForwardVel h x n = (1 / h) • (x (n + 1) - x n) := rfl

/-- Pointwise evaluation of `borisForwardVel`. -/
@[grind =] theorem borisForwardVel_apply (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisForwardVel h x n = (1 / h) • (x (n + 1) - x n) := rfl

/-- Average of consecutive staggered velocities equals the centered velocity. -/
theorem borisForwardVel_add_prev (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    (1 / 2 : ℝ) • (borisForwardVel h x n + borisForwardVel h x (n - 1)) =
      borisCenteredVel h x n := by
  rw [borisForwardVel_def, borisForwardVel_def, borisCenteredVel_def, sub_add_cancel, ← smul_add,
    smul_smul, sub_add_sub_cancel]
  congr 1
  ring

/-- Difference quotient of consecutive staggered velocities equals the second difference. -/
theorem borisForwardVel_sub_prev (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    (1 / h) • (borisForwardVel h x n - borisForwardVel h x (n - 1)) = borisSecondDiff h x n := by
  rw [borisForwardVel_def, borisForwardVel_def, borisSecondDiff_def, sub_add_cancel, ← smul_sub,
    smul_smul]
  congr 1
  · ring
  · rw [two_smul]
    abel

/-- Forward velocity in terms of centered velocity and second difference. -/
theorem borisForwardVel_eq_centered_add (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisForwardVel h x n = borisCenteredVel h x n + (h / 2) • borisSecondDiff h x n := by
  rw [borisForwardVel_def, borisCenteredVel_def, borisSecondDiff_def]
  by_cases hh : h = 0
  · subst hh; simp
  · ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul]
    field_simp
    ring

/-- Backward half-step velocity in terms of centered velocity and second difference. -/
theorem borisForwardVel_prev_eq_centered_sub (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    borisForwardVel h x (n - 1) = borisCenteredVel h x n - (h / 2) • borisSecondDiff h x n := by
  rw [borisForwardVel_def, borisCenteredVel_def, borisSecondDiff_def, sub_add_cancel]
  by_cases hh : h = 0
  · subst hh; simp
  · ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul]
    field_simp
    ring

/-- Telescoping sum of consecutive second differences into increment of centered velocities. -/
theorem borisSecondDiff_add_succ (h : ℝ) (x : ℤ → E3) (n : ℤ) :
    (h / 2) • (borisSecondDiff h x (n + 1) + borisSecondDiff h x n) =
      borisCenteredVel h x (n + 1) - borisCenteredVel h x n := by
  by_cases hh : h = 0
  · subst hh
    simp [borisCenteredVel_def, borisSecondDiff_def]
  · rw [borisSecondDiff_def, borisSecondDiff_def, borisCenteredVel_def, borisCenteredVel_def,
      add_sub_cancel_right]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul]
    field_simp
    ring

/-- Predicate asserting that `x : ℤ → E3` satisfies the symmetric two-step Boris equations on
`0, 1, ..., N`. -/
@[expose] def IsTwoStepBorisOn (B E : E3 → E3) (h : ℝ) (x : ℤ → E3) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → borisSecondDiff h x n = euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n)

/-- Definitional unfolding of `IsTwoStepBorisOn`. -/
theorem isTwoStepBorisOn_def (B E : E3 → E3) (h : ℝ) (x : ℤ → E3) (N : ℕ) :
    IsTwoStepBorisOn B E h x N = (∀ n : ℕ, n ≤ N →
      borisSecondDiff h x n = euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n)) := rfl

/-- Characterization of `IsTwoStepBorisOn`. -/
@[simp, grind =] theorem isTwoStepBorisOn_iff {B E : E3 → E3} {h : ℝ} {x : ℤ → E3} {N : ℕ} :
    IsTwoStepBorisOn B E h x N ↔ ∀ n : ℕ, n ≤ N →
      borisSecondDiff h x n = euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n) := Iff.rfl

/-- Horizon monotonicity of `IsTwoStepBorisOn`. -/
theorem IsTwoStepBorisOn.mono {B E : E3 → E3} {h : ℝ} {x : ℤ → E3} {M N : ℕ}
    (hsol : IsTwoStepBorisOn B E h x N) (hMN : M ≤ N) : IsTwoStepBorisOn B E h x M :=
  fun n hn ↦ hsol n (hn.trans hMN)

/-- Exact algebraic equivalence between the symmetric two-step Boris position scheme and the
staggered one-step Boris velocity update at step `n : ℤ` whenever `h ≠ 0`. -/
theorem borisSecondDiff_eq_iff_borisForwardVel_eq {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    (x : ℤ → E3) (n : ℤ) :
    borisSecondDiff h x n = euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n) ↔
      borisForwardVel h x n = borisHalfVelStep B E h (x n) (borisForwardVel h x (n - 1)) := by
  -- Step 1: Introduce electric-shifted half-step velocities and apply `borisCayley_eq_iff`.
  set uPos := borisForwardVel h x n - (h / 2) • E (x n)
  set uNeg := borisForwardVel h x (n - 1) + (h / 2) • E (x n)
  have hrhs : (borisForwardVel h x n = borisHalfVelStep B E h (x n) (borisForwardVel h x (n - 1))) ↔
      uPos - uNeg = euclidCross (uPos + uNeg) ((h / 2) • B (x n)) := by
    rw [borisHalfVelStep_apply, ← sub_eq_iff_eq_add, eq_comm, borisCayley_eq_iff]
  -- Step 2: Express `uPos + uNeg` and `uPos - uNeg` in terms of centered velocity and second diff.
  have hsum : uPos + uNeg = (2 : ℝ) • borisCenteredVel h x n := by
    dsimp only [uPos, uNeg]
    rw [← borisForwardVel_add_prev h x n]
    ext i
    simp
  have hdiff : uPos - uNeg = h • (borisSecondDiff h x n - E (x n)) := by
    have hv : borisForwardVel h x n - borisForwardVel h x (n - 1) = h • borisSecondDiff h x n := by
      rw [← borisForwardVel_sub_prev h x n, smul_smul, mul_one_div_cancel hh, one_smul]
    ext i
    have hi := congr_arg (· i) hv
    simp only [uPos, uNeg, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hcross : euclidCross ((2 : ℝ) • borisCenteredVel h x n) ((h / 2) • B (x n)) =
      h • euclidCross (borisCenteredVel h x n) (B (x n)) := by
    rw [map_smul, map_smul, smul_apply, smul_smul]
    congr 1
    ring
  rw [hrhs, hsum, hdiff, hcross, smul_right_inj hh, sub_eq_iff_eq_add]

/-- Trajectory-level equivalence between `IsTwoStepBorisOn` and staggered half-step updates. -/
theorem isTwoStepBorisOn_iff_borisForwardVel {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    (x : ℤ → E3) (N : ℕ) :
    IsTwoStepBorisOn B E h x N ↔ ∀ n : ℕ, n ≤ N →
      borisForwardVel h x n = borisHalfVelStep B E h (x n) (borisForwardVel h x ((n : ℤ) - 1)) :=
  forall₂_congr fun n _ ↦ borisSecondDiff_eq_iff_borisForwardVel_eq hh x n

/-- Consecutive state-pair rollout `(x_{k-1}, x_k)` for the two-step Boris integrator. -/
@[expose] noncomputable def borisTrajectoryPairs (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) :
    ℕ → E3 × E3
  | 0 => (x₀ - h • v₀ + (h ^ 2 / 2) • (euclidCross v₀ (B x₀) + E x₀), x₀)
  | k + 1 =>
      let p := borisTrajectoryPairs B E h x₀ v₀ k
      (p.2, p.2 + h • borisHalfVelStep B E h p.2 ((1 / h) • (p.2 - p.1)))

/-- Initial state pair `(x_{-1}, x_0)` of `borisTrajectoryPairs`. -/
@[simp, grind =] theorem borisTrajectoryPairs_zero (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) :
    borisTrajectoryPairs B E h x₀ v₀ 0 =
      (x₀ - h • v₀ + (h ^ 2 / 2) • (euclidCross v₀ (B x₀) + E x₀), x₀) := rfl

/-- Recurrence step of `borisTrajectoryPairs`. -/
@[simp, grind =] theorem borisTrajectoryPairs_succ (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (k : ℕ) :
    borisTrajectoryPairs B E h x₀ v₀ (k + 1) =
      let p := borisTrajectoryPairs B E h x₀ v₀ k
      (p.2, p.2 + h • borisHalfVelStep B E h p.2 ((1 / h) • (p.2 - p.1))) := rfl

/-- Explicit rollout trajectory `ℤ → E3` of the two-step Boris scheme from `(x₀, v₀)` at `n = 0`. -/
@[expose] noncomputable def borisTrajectory (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) : ℤ → E3
  | Int.ofNat n => (borisTrajectoryPairs B E h x₀ v₀ n).2
  | Int.negSucc 0 => (borisTrajectoryPairs B E h x₀ v₀ 0).1
  | Int.negSucc (_ + 1) => 0

/-- Definitional case split of `borisTrajectory`. -/
theorem borisTrajectory_def (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (n : ℤ) :
    borisTrajectory B E h x₀ v₀ n = match n with
      | Int.ofNat k => (borisTrajectoryPairs B E h x₀ v₀ k).2
      | Int.negSucc 0 => (borisTrajectoryPairs B E h x₀ v₀ 0).1
      | Int.negSucc (_ + 1) => 0 := rfl

/-- Initial position `borisTrajectory B E h x₀ v₀ 0 = x₀`. -/
@[simp, grind =] theorem borisTrajectory_zero (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) :
    borisTrajectory B E h x₀ v₀ 0 = x₀ := rfl

private lemma borisTrajectory_pair_nat (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (k : ℕ) :
    (borisTrajectory B E h x₀ v₀ ((k : ℤ) - 1), borisTrajectory B E h x₀ v₀ k) =
      borisTrajectoryPairs B E h x₀ v₀ k := by
  cases k with
  | zero =>
    change (borisTrajectory B E h x₀ v₀ (Int.negSucc 0),
      borisTrajectory B E h x₀ v₀ (Int.ofNat 0)) = _
    rfl
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
    rfl

private lemma borisTrajectory_step_nat (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (k : ℕ) :
    borisTrajectory B E h x₀ v₀ ((k : ℤ) + 1) = borisTrajectory B E h x₀ v₀ k +
      h • borisHalfVelStep B E h (borisTrajectory B E h x₀ v₀ k)
        (borisForwardVel h (borisTrajectory B E h x₀ v₀) ((k : ℤ) - 1)) := by
  have hpair := borisTrajectory_pair_nat B E h x₀ v₀ k
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
    show borisTrajectory B E h x₀ v₀ ((k + 1 : ℕ) : ℤ) =
      (borisTrajectoryPairs B E h x₀ v₀ (k + 1)).2 from rfl, borisTrajectoryPairs_succ]
  dsimp only
  rw [← congr_arg Prod.fst hpair, ← congr_arg Prod.snd hpair, borisForwardVel_def, sub_add_cancel]

/-- For `h ≠ 0`, `borisTrajectory B E h x₀ v₀` satisfies `IsTwoStepBorisOn` for every `N : ℕ`. -/
theorem isTwoStepBorisOn_borisTrajectory (B E : E3 → E3) {h : ℝ} (hh : h ≠ 0)
    (x₀ v₀ : E3) (N : ℕ) : IsTwoStepBorisOn B E h (borisTrajectory B E h x₀ v₀) N := by
  rw [isTwoStepBorisOn_iff_borisForwardVel hh]
  intro n _
  rw [borisForwardVel_def, borisTrajectory_step_nat, add_sub_cancel_left, smul_smul,
    one_div_mul_cancel hh, one_smul]

/-- For `h ≠ 0`, `borisTrajectory B E h x₀ v₀` has initial centered velocity `v₀` at `n = 0`. -/
theorem borisCenteredVel_borisTrajectory_zero (B E : E3 → E3) {h : ℝ} (hh : h ≠ 0) (x₀ v₀ : E3) :
    borisCenteredVel h (borisTrajectory B E h x₀ v₀) 0 = v₀ := by
  set x := borisTrajectory B E h x₀ v₀
  set F₀ := euclidCross v₀ (B x₀) + E x₀
  -- Step 1: Compute the backward half-step velocity `v_{-1/2}`.
  have hvm1 : borisForwardVel h x (-1) = v₀ - (h / 2) • F₀ := by
    rw [borisForwardVel_def, neg_add_cancel, show x 0 = x₀ from rfl,
      show x (-1) = x₀ - h • v₀ + (h ^ 2 / 2) • F₀ from rfl]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  -- Step 2: Apply the Cayley rotation at `n = 0` to obtain `v_{1/2}` and average.
  have hcay : borisCayley ((h / 2) • B x₀) (v₀ - (h / 2) • euclidCross v₀ (B x₀)) =
      v₀ + (h / 2) • euclidCross v₀ (B x₀) := by
    rw [borisCayley_eq_iff,
      show v₀ + (h / 2) • euclidCross v₀ (B x₀) + (v₀ - (h / 2) • euclidCross v₀ (B x₀)) =
        (2 : ℝ) • v₀ by
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul]
          ring,
      show v₀ + (h / 2) • euclidCross v₀ (B x₀) - (v₀ - (h / 2) • euclidCross v₀ (B x₀)) =
        h • euclidCross v₀ (B x₀) by
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring,
      map_smul, map_smul, smul_apply, smul_smul]
    congr 1
    ring
  have hv0 : borisForwardVel h x 0 = v₀ + (h / 2) • F₀ := by
    have hstep := (isTwoStepBorisOn_iff_borisForwardVel hh x 0).mp
      (isTwoStepBorisOn_borisTrajectory B E hh x₀ v₀ 0) 0 le_rfl
    simp only [Nat.cast_zero, zero_sub] at hstep
    rw [hstep, show x 0 = x₀ from rfl, hvm1, borisHalfVelStep_apply,
      show v₀ - (h / 2) • F₀ + (h / 2) • E x₀ = v₀ - (h / 2) • euclidCross v₀ (B x₀) by
        dsimp only [F₀]
        rw [smul_add]
        abel,
      hcay]
    dsimp only [F₀]
    rw [smul_add]
    abel
  rw [← borisForwardVel_add_prev h x 0, zero_sub, hv0, hvm1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Uniqueness of the two-step Boris trajectory on `[-1, N + 1]` for `(x₀, v₀)` and `h ≠ 0`. -/
theorem IsTwoStepBorisOn.eq_borisTrajectory {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    {x : ℤ → E3} {x₀ v₀ : E3} {N : ℕ}
    (hx₀ : x 0 = x₀) (hv₀ : borisCenteredVel h x 0 = v₀) (hsol : IsTwoStepBorisOn B E h x N) :
    ∀ k : ℤ, -1 ≤ k → k ≤ (N : ℤ) + 1 → x k = borisTrajectory B E h x₀ v₀ k := by
  -- Step 1: Identify `x (-1)` from the `n = 0` Boris equation and centered velocity `v₀`.
  have hxm1 : x (-1) = borisTrajectory B E h x₀ v₀ (-1) := by
    have hprev := borisForwardVel_prev_eq_centered_sub h x 0
    have hsec0 : borisSecondDiff h x 0 = euclidCross v₀ (B x₀) + E x₀ := by
      simpa only [Nat.cast_zero, hv₀, hx₀] using hsol 0 (Nat.zero_le N)
    rw [zero_sub, hv₀, hsec0, borisForwardVel_def, neg_add_cancel, hx₀] at hprev
    have hdiff : x₀ - x (-1) = h • (v₀ - (h / 2) • (euclidCross v₀ (B x₀) + E x₀)) := by
      rw [← hprev, smul_smul, mul_one_div_cancel hh, one_smul]
    change x (-1) = x₀ - h • v₀ + (h ^ 2 / 2) • (euclidCross v₀ (B x₀) + E x₀)
    ext i
    have hi := congr_arg (· i) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  -- Step 2: Induct over consecutive pairs `(m - 1, m)` for `0 ≤ m ≤ N + 1`.
  have hnat : ∀ m : ℕ, m ≤ N + 1 → x ((m : ℤ) - 1) = borisTrajectory B E h x₀ v₀ ((m : ℤ) - 1) ∧
      x m = borisTrajectory B E h x₀ v₀ m := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, borisTrajectory_zero]
      exact ⟨hxm1, hx₀⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      have hn : n ≤ N := Nat.le_of_succ_le_succ hm
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
      refine ⟨ih2, ?_⟩
      have hstep_x := (borisSecondDiff_eq_iff_borisForwardVel_eq hh x n).mp (hsol n hn)
      have hstep_b := (borisSecondDiff_eq_iff_borisForwardVel_eq hh
        (borisTrajectory B E h x₀ v₀) n).mp (isTwoStepBorisOn_borisTrajectory B E hh x₀ v₀ N n hn)
      have hfv_prev : borisForwardVel h x ((n : ℤ) - 1) =
          borisForwardVel h (borisTrajectory B E h x₀ v₀) ((n : ℤ) - 1) := by
        rw [borisForwardVel_def, borisForwardVel_def, sub_add_cancel, ih1, ih2]
      rw [ih2, hfv_prev, ← hstep_b, borisForwardVel_def, borisForwardVel_def] at hstep_x
      have hdiff_eq : x ((n : ℤ) + 1) - x n =
          borisTrajectory B E h x₀ v₀ ((n : ℤ) + 1) - borisTrajectory B E h x₀ v₀ n := by
        simpa only [smul_smul, mul_one_div_cancel hh, one_smul] using congr_arg (h • ·) hstep_x
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega,
        ← add_sub_cancel (x n) (x ((n : ℤ) + 1)), hdiff_eq, ih2, add_sub_cancel]
  intro k hk_lo hk_hi
  by_cases hk0 : k = -1
  · subst hk0; exact hxm1
  · lift k to ℕ using (by omega)
    exact (hnat k (by omega)).2

/-- Exact discrete kinetic-power identity for the two-step Boris scheme (`h ≠ 0`). -/
theorem IsTwoStepBorisOn.kinetic_power_step {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    {x : ℤ → E3} {N n : ℕ} (hsol : IsTwoStepBorisOn B E h x N) (hn : n ≤ N) :
    (‖borisForwardVel h x n‖ ^ 2 - ‖borisForwardVel h x ((n : ℤ) - 1)‖ ^ 2) / (2 * h) =
      ⟪borisCenteredVel h x n, E (x n)⟫ := by
  have hsum : borisForwardVel h x n + borisForwardVel h x ((n : ℤ) - 1) =
      (2 : ℝ) • borisCenteredVel h x n := by
    rw [← borisForwardVel_add_prev h x n, smul_smul]
    norm_num
  have hdiff : borisForwardVel h x n - borisForwardVel h x ((n : ℤ) - 1) =
      h • borisSecondDiff h x n := by
    rw [← borisForwardVel_sub_prev h x n, smul_smul, mul_one_div_cancel hh, one_smul]
  have hsq : ‖borisForwardVel h x n‖ ^ 2 - ‖borisForwardVel h x ((n : ℤ) - 1)‖ ^ 2 =
      (2 * h) * ⟪borisCenteredVel h x n, borisSecondDiff h x n⟫ := by
    calc ‖borisForwardVel h x n‖ ^ 2 - ‖borisForwardVel h x ((n : ℤ) - 1)‖ ^ 2
        = ⟪borisForwardVel h x n + borisForwardVel h x ((n : ℤ) - 1),
            borisForwardVel h x n - borisForwardVel h x ((n : ℤ) - 1)⟫ :=
            norm_sq_sub_norm_sq_eq_inner _ _
      _ = (2 * h) * ⟪borisCenteredVel h x n, borisSecondDiff h x n⟫ := by
            rw [hsum, hdiff, real_inner_smul_left, real_inner_smul_right]
            ring
  rw [hsq, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hh), hsol n hn, inner_add_right,
    inner_euclidCross_self_left, zero_add]

/-- Single-step discrete axial angular momentum conservation for the two-step Boris scheme. -/
theorem IsTwoStepBorisOn.angularMomentum_step {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    {x : ℤ → E3} {N n : ℕ} (hsol : IsTwoStepBorisOn B E h x N) (hn : n ≤ N) (axis : E3)
    (htorque :
      ⟪euclidCross axis (x n), euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n)⟫ = 0) :
    ⟪axis, euclidCross (x n) (x ((n : ℤ) + 1))⟫ =
      ⟪axis, euclidCross (x ((n : ℤ) - 1)) (x n)⟫ := by
  have hsec : x ((n : ℤ) + 1) - 2 • x n + x ((n : ℤ) - 1) =
      h ^ 2 • (euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n)) := by
    rw [← hsol n hn, borisSecondDiff_def, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hh),
      one_smul]
  have hzero : ⟪axis, euclidCross (x n) (x ((n : ℤ) + 1) - 2 • x n + x ((n : ℤ) - 1))⟫ = 0 := by
    rw [hsec, map_smul, real_inner_smul_right, inner_euclidCross_cyclic, htorque, mul_zero]
  rw [map_add, map_sub, map_nsmul, euclidCross_self, smul_zero, sub_zero, inner_add_right,
    euclidCross_anticomm (x n) (x ((n : ℤ) - 1)), inner_neg_right] at hzero
  linarith

/-- Global discrete axial angular momentum conservation across `0 ≤ n ≤ N` for both the two-point
invariant `⟪axis, x n × x (n + 1)⟫` and `⟪axis × x n, borisCenteredVel h x n⟫`. -/
theorem IsTwoStepBorisOn.angularMomentum_const {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    {x : ℤ → E3} {N : ℕ} (hsol : IsTwoStepBorisOn B E h x N) (axis : E3)
    (htorque : ∀ n : ℕ, n ≤ N →
      ⟪euclidCross axis (x n), euclidCross (borisCenteredVel h x n) (B (x n)) + E (x n)⟫ = 0) :
    ∀ n : ℕ, n ≤ N →
      ⟪axis, euclidCross (x n) (x ((n : ℤ) + 1))⟫ = ⟪axis, euclidCross (x 0) (x 1)⟫ ∧
        ⟪euclidCross axis (x n), borisCenteredVel h x n⟫ =
          ⟪euclidCross axis (x 0), borisCenteredVel h x 0⟫ := by
  -- Step 1: Propagate the two-point invariant `⟪axis, x_n × x_{n+1}⟫` across `0 ≤ n ≤ N`.
  have hpair : ∀ n : ℕ, n ≤ N →
      ⟪axis, euclidCross (x n) (x ((n : ℤ) + 1))⟫ = ⟪axis, euclidCross (x 0) (x 1)⟫ ∧
        ⟪axis, euclidCross (x ((n : ℤ) - 1)) (x n)⟫ = ⟪axis, euclidCross (x 0) (x 1)⟫ := by
    intro n hn
    induction n with
    | zero =>
      have h0 := hsol.angularMomentum_step hh (Nat.zero_le N) axis (htorque 0 (Nat.zero_le N))
      simp only [Nat.cast_zero, zero_add] at h0
      exact ⟨rfl, h0.symm⟩
    | succ m ih =>
      obtain ⟨ih_curr, _⟩ := ih (Nat.le_of_succ_le hn)
      have hstep := hsol.angularMomentum_step hh hn axis (htorque (m + 1) hn)
      rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega] at hstep ⊢
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at ih_curr
      exact ⟨hstep.trans ih_curr, ih_curr⟩
  -- Step 2: Deduce invariance of `⟪axis × x_n, borisCenteredVel h x n⟫` from the two-point average.
  have hvel_eq : ∀ m : ℤ, ⟪euclidCross axis (x m), borisCenteredVel h x m⟫ = (1 / (2 * h)) *
      (⟪axis, euclidCross (x m) (x (m + 1))⟫ + ⟪axis, euclidCross (x (m - 1)) (x m)⟫) := by
    intro m
    rw [borisCenteredVel_def, ← inner_euclidCross_cyclic, map_smul, real_inner_smul_right,
      map_sub, inner_sub_right, euclidCross_anticomm (x m) (x (m - 1)), inner_neg_right,
      sub_neg_eq_add]
  intro n hn
  obtain ⟨hn_curr, hn_prev⟩ := hpair n hn
  have h0_prev : ⟪axis, euclidCross (x (-1)) (x 0)⟫ = ⟪axis, euclidCross (x 0) (x 1)⟫ := by
    simpa only [Nat.cast_zero, zero_sub] using (hpair 0 (Nat.zero_le N)).2
  refine ⟨hn_curr, ?_⟩
  rw [hvel_eq n, hvel_eq 0, zero_add, zero_sub, hn_curr, hn_prev, h0_prev]

end StaggeredAndTwoStepBoris

section ModifiedBoris

/-- Modified Boris electric-plus-grad-$B$ force `E x - μ₀ • gradient (fun y ↦ ‖B y‖) x`. -/
@[expose] noncomputable def modifiedBorisForce (B E : E3 → E3) (μ₀ : ℝ) : E3 → E3 :=
  fun x ↦ E x - μ₀ • gradient (fun y ↦ ‖B y‖) x

/-- Definitional formula for `modifiedBorisForce`. -/
theorem modifiedBorisForce_def (B E : E3 → E3) (μ₀ : ℝ) :
    modifiedBorisForce B E μ₀ = fun x ↦ E x - μ₀ • gradient (fun y ↦ ‖B y‖) x := rfl

/-- Pointwise evaluation of `modifiedBorisForce`. -/
@[simp, grind =] theorem modifiedBorisForce_apply (B E : E3 → E3) (μ₀ : ℝ) (x : E3) :
    modifiedBorisForce B E μ₀ x = E x - μ₀ • gradient (fun y ↦ ‖B y‖) x := rfl

private lemma gradient_const_smul (c : ℝ) (g : E3 → ℝ) (x : E3) :
    gradient (fun y ↦ c * g y) x = c • gradient g x := by
  apply (toDual ℝ E3).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := g) c) x

/-- Strong-field $\varepsilon$-invariance of `modifiedBorisForce` under `B(y) = ε⁻¹ • B₁(y)`. -/
theorem modifiedBorisForce_inv_smul' {ε : ℝ} (hε : 0 < ε) (B₁ E : E3 → E3) (x₀ v₀ x : E3) :
    modifiedBorisForce (fun y ↦ ε⁻¹ • B₁ y) E
        (magneticMoment (fun y ↦ ε⁻¹ • B₁ y) x₀ v₀) x =
      E x - magneticMoment B₁ x₀ v₀ • gradient (fun y ↦ ‖B₁ y‖) x := by
  have hnorm_fun : (fun y : E3 ↦ ‖ε⁻¹ • B₁ y‖) = (fun y : E3 ↦ ε⁻¹ * ‖B₁ y‖) := by
    ext y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  rw [modifiedBorisForce_apply, magneticMoment_inv_smul' hε, hnorm_fun, gradient_const_smul,
    smul_smul, mul_assoc, mul_comm (magneticMoment B₁ x₀ v₀) ε⁻¹, ← mul_assoc,
    mul_inv_cancel₀ hε.ne', one_mul]

/-- Strong-field $\varepsilon$-invariance of `modifiedBorisForce` under
`B(y) = (1 / ε) • B₁(y)`. -/
theorem modifiedBorisForce_inv_smul {ε : ℝ} (hε : 0 < ε) (B₁ E : E3 → E3) (x₀ v₀ x : E3) :
    modifiedBorisForce (fun y ↦ (1 / ε) • B₁ y) E
        (magneticMoment (fun y ↦ (1 / ε) • B₁ y) x₀ v₀) x =
      E x - magneticMoment B₁ x₀ v₀ • gradient (fun y ↦ ‖B₁ y‖) x := by
  simpa only [one_div] using modifiedBorisForce_inv_smul' hε B₁ E x₀ v₀ x

/-- Parallel-projected initial velocity `fieldParallelProj (B x₀) v₀` of modified Boris. -/
@[expose] noncomputable def modifiedBorisInitVel (B : E3 → E3) (x₀ v₀ : E3) : E3 :=
  fieldParallelProj (B x₀) v₀

/-- Definitional formula for `modifiedBorisInitVel`. -/
theorem modifiedBorisInitVel_def (B : E3 → E3) (x₀ v₀ : E3) :
    modifiedBorisInitVel B x₀ v₀ = fieldParallelProj (B x₀) v₀ := rfl

/-- Pointwise evaluation of `modifiedBorisInitVel`. -/
@[grind =] theorem modifiedBorisInitVel_apply (B : E3 → E3) (x₀ v₀ : E3) :
    modifiedBorisInitVel B x₀ v₀ = fieldParallelProj (B x₀) v₀ := rfl

/-- Parallel alignment `modifiedBorisInitVel B x₀ v₀ × B x₀ = 0`. -/
@[simp, grind =] theorem euclidCross_modifiedBorisInitVel_B (B : E3 → E3) (x₀ v₀ : E3) :
    euclidCross (modifiedBorisInitVel B x₀ v₀) (B x₀) = 0 := by
  rw [modifiedBorisInitVel_def, euclidCross_fieldParallelProj_self]

/-- Predicate asserting that `x : ℤ → E3` solves the Lubich–Shi modified Boris scheme over
`0, ..., N` with initial state `(x₀, v₀)`. -/
@[expose] def IsModifiedBorisOn (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (x : ℤ → E3) (N : ℕ) : Prop :=
  x 0 = x₀ ∧ borisCenteredVel h x 0 = modifiedBorisInitVel B x₀ v₀ ∧
    IsTwoStepBorisOn B (modifiedBorisForce B E (magneticMoment B x₀ v₀)) h x N

/-- Definitional unfolding of `IsModifiedBorisOn`. -/
theorem isModifiedBorisOn_def (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) (x : ℤ → E3) (N : ℕ) :
    IsModifiedBorisOn B E h x₀ v₀ x N =
      (x 0 = x₀ ∧ borisCenteredVel h x 0 = modifiedBorisInitVel B x₀ v₀ ∧
        IsTwoStepBorisOn B (modifiedBorisForce B E (magneticMoment B x₀ v₀)) h x N) := rfl

/-- Characterization of `IsModifiedBorisOn`. -/
@[simp, grind =] theorem isModifiedBorisOn_iff {B E : E3 → E3} {h : ℝ} {x₀ v₀ : E3}
    {x : ℤ → E3} {N : ℕ} : IsModifiedBorisOn B E h x₀ v₀ x N ↔
      x 0 = x₀ ∧ borisCenteredVel h x 0 = modifiedBorisInitVel B x₀ v₀ ∧
        IsTwoStepBorisOn B (modifiedBorisForce B E (magneticMoment B x₀ v₀)) h x N := Iff.rfl

/-- Horizon monotonicity of `IsModifiedBorisOn`. -/
theorem IsModifiedBorisOn.mono {B E : E3 → E3} {h : ℝ} {x₀ v₀ : E3} {x : ℤ → E3} {M N : ℕ}
    (hsol : IsModifiedBorisOn B E h x₀ v₀ x N) (hMN : M ≤ N) :
    IsModifiedBorisOn B E h x₀ v₀ x M := ⟨hsol.1, hsol.2.1, hsol.2.2.mono hMN⟩

/-- Explicit rollout trajectory of the modified Boris scheme from initial data `(x₀, v₀)`. -/
@[expose] noncomputable def modifiedBorisTrajectory (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) :
    ℤ → E3 :=
  borisTrajectory B (modifiedBorisForce B E (magneticMoment B x₀ v₀)) h x₀
    (modifiedBorisInitVel B x₀ v₀)

/-- Definitional formula for `modifiedBorisTrajectory`. -/
theorem modifiedBorisTrajectory_def (B E : E3 → E3) (h : ℝ) (x₀ v₀ : E3) :
    modifiedBorisTrajectory B E h x₀ v₀ =
      borisTrajectory B (modifiedBorisForce B E (magneticMoment B x₀ v₀)) h x₀
        (modifiedBorisInitVel B x₀ v₀) := rfl

/-- Existence of a modified Boris trajectory over `[0, N]` for every `h ≠ 0` and `N : ℕ`. -/
theorem isModifiedBorisOn_modifiedBorisTrajectory (B E : E3 → E3) {h : ℝ} (hh : h ≠ 0)
    (x₀ v₀ : E3) (N : ℕ) :
    IsModifiedBorisOn B E h x₀ v₀ (modifiedBorisTrajectory B E h x₀ v₀) N :=
  ⟨borisTrajectory_zero _ _ _ _ _, borisCenteredVel_borisTrajectory_zero B _ hh x₀ _,
    isTwoStepBorisOn_borisTrajectory B _ hh x₀ _ N⟩

/-- Uniqueness of the modified Boris trajectory on `[-1, N + 1]` for `h ≠ 0`. -/
theorem IsModifiedBorisOn.eq_modifiedBorisTrajectory {B E : E3 → E3} {h : ℝ} (hh : h ≠ 0)
    {x₀ v₀ : E3} {x : ℤ → E3} {N : ℕ} (hsol : IsModifiedBorisOn B E h x₀ v₀ x N) :
    ∀ k : ℤ, -1 ≤ k → k ≤ (N : ℤ) + 1 → x k = modifiedBorisTrajectory B E h x₀ v₀ k :=
  hsol.2.2.eq_borisTrajectory hh hsol.1 hsol.2.1

/-- The Lubich–Shi perpendicular nondegeneracy operator
`z ↦ z + (h ^ 2 / 4) • fieldPerpProj (B x) (v × fderiv ℝ B x z)` on `(ℝ ∙ B x)ᗮ`. -/
@[expose] noncomputable def borisNondegeneracyMap (B : E3 → E3) (h : ℝ) (x v : E3) :
    (ℝ ∙ B x)ᗮ →L[ℝ] (ℝ ∙ B x)ᗮ :=
  ContinuousLinearMap.id ℝ (ℝ ∙ B x)ᗮ + (h ^ 2 / 4) •
    (((fieldPerpProj (B x)).comp ((euclidCross v).comp
      ((fderiv ℝ B x).comp (ℝ ∙ B x)ᗮ.subtypeL))).codRestrict
        (ℝ ∙ B x)ᗮ fun _ ↦ fieldPerpProj_mem_orthogonal (B x) _)

/-- Definitional formula for `borisNondegeneracyMap`. -/
theorem borisNondegeneracyMap_def (B : E3 → E3) (h : ℝ) (x v : E3) :
    borisNondegeneracyMap B h x v = ContinuousLinearMap.id ℝ (ℝ ∙ B x)ᗮ + (h ^ 2 / 4) •
      (((fieldPerpProj (B x)).comp ((euclidCross v).comp
        ((fderiv ℝ B x).comp (ℝ ∙ B x)ᗮ.subtypeL))).codRestrict
          (ℝ ∙ B x)ᗮ fun _ ↦ fieldPerpProj_mem_orthogonal (B x) _) := rfl

/-- Coercion of `borisNondegeneracyMap B h x v z` to `E3`. -/
@[simp, grind =] theorem coe_borisNondegeneracyMap_apply (B : E3 → E3) (h : ℝ) (x v : E3)
    (z : (ℝ ∙ B x)ᗮ) : (borisNondegeneracyMap B h x v z : E3) =
      (z : E3) + (h ^ 2 / 4) • fieldPerpProj (B x) (euclidCross v (fderiv ℝ B x (z : E3))) := rfl

/-- `borisNondegeneracyMap` reduces to the identity at step size `h = 0`. -/
@[simp, grind =] theorem borisNondegeneracyMap_zero_step (B : E3 → E3) (x v : E3) :
    borisNondegeneracyMap B 0 x v = ContinuousLinearMap.id ℝ (ℝ ∙ B x)ᗮ := by
  ext z : 1
  apply Subtype.ext
  simp

/-- `borisNondegeneracyMap` reduces to the identity at velocity `v = 0`. -/
@[simp, grind =] theorem borisNondegeneracyMap_zero_vel (B : E3 → E3) (h : ℝ) (x : E3) :
    borisNondegeneracyMap B h x 0 = ContinuousLinearMap.id ℝ (ℝ ∙ B x)ᗮ := by
  ext z : 1
  apply Subtype.ext
  simp

/-- Finite-dimensional Fredholm equivalence `Bijective ↔ Injective` for `borisNondegeneracyMap`. -/
theorem borisNondegeneracyMap_bijective_iff_injective (B : E3 → E3) (h : ℝ) (x v : E3) :
    Function.Bijective (borisNondegeneracyMap B h x v) ↔
      Function.Injective (borisNondegeneracyMap B h x v) :=
  ⟨fun hbij ↦ hbij.1, fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- Smallness nondegeneracy criterion: if `h ^ 2 * (‖v‖ * ‖fderiv ℝ B x‖) < 4`, then
`borisNondegeneracyMap B h x v` is bijective on `(ℝ ∙ B x)ᗮ`. -/
theorem borisNondegeneracyMap_bijective_of_lt {B : E3 → E3} {h : ℝ} {x v : E3}
    (hlt : h ^ 2 * (‖v‖ * ‖fderiv ℝ B x‖) < 4) :
    Function.Bijective (borisNondegeneracyMap B h x v) := by
  rw [borisNondegeneracyMap_bijective_iff_injective, injective_iff_map_eq_zero]
  intro z hz
  have hc0 : (borisNondegeneracyMap B h x v z : E3) = 0 := congr_arg Subtype.val hz
  rw [coe_borisNondegeneracyMap_apply] at hc0
  have hzeq :
      (z : E3) = -((h ^ 2 / 4) • fieldPerpProj (B x) (euclidCross v (fderiv ℝ B x (z : E3)))) :=
    eq_neg_of_add_eq_zero_left hc0
  have hbound : ‖(z : E3)‖ ≤ (h ^ 2 / 4) * (‖v‖ * ‖fderiv ℝ B x‖) * ‖(z : E3)‖ := by
    calc ‖(z : E3)‖
        = (h ^ 2 / 4) * ‖fieldPerpProj (B x) (euclidCross v (fderiv ℝ B x (z : E3)))‖ := by
            nth_rw 1 [hzeq]
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (h ^ 2 / 4) * (‖v‖ * (‖fderiv ℝ B x‖ * ‖(z : E3)‖)) :=
            mul_le_mul_of_nonneg_left ((norm_fieldPerpProj_le _ _).trans
              ((norm_euclidCross_le _ _).trans
                (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg v)))) (by positivity)
      _ = (h ^ 2 / 4) * (‖v‖ * ‖fderiv ℝ B x‖) * ‖(z : E3)‖ := by ring
  by_contra hz0
  have hznorm : 0 < ‖(z : E3)‖ := norm_pos_iff.mpr fun h0 ↦ hz0 (Subtype.ext h0)
  nlinarith

end ModifiedBoris

/-! ### Section 4: Concrete `[Nontrivial]` Positive and Negative Separation Witnesses -/

section Witnesses

/-- Unit cyclotron position trajectory `t ↦ !₂[sin t, cos t, 0]` in uniform field `!₂[0, 0, 1]`. -/
@[expose] noncomputable def cyclotronPos (t : ℝ) : E3 :=
  Real.sin t • !₂[1, 0, 0] + Real.cos t • !₂[0, 1, 0]

/-- Unit cyclotron velocity trajectory `t ↦ !₂[cos t, -sin t, 0]`. -/
@[expose] noncomputable def cyclotronVel (t : ℝ) : E3 :=
  Real.cos t • !₂[1, 0, 0] - Real.sin t • !₂[0, 1, 0]

/-- Concrete nontrivial positive witness for `IsLorentzSolutionOn` on `EuclideanSpace ℝ (Fin 3)`
given by circular cyclotron motion in the uniform field `B = !₂[0, 0, 1]`, `E = 0`. -/
theorem isLorentzSolutionOn_cyclotron (I : Set ℝ) :
    IsLorentzSolutionOn (fun _ ↦ !₂[0, 0, 1]) 0 cyclotronPos cyclotronVel I := by
  refine isLorentzSolutionOn_of_hasDerivAt I (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have hsum := ((Real.hasDerivAt_sin t).smul_const (!₂[1, 0, 0] : E3)).fun_add
      ((Real.hasDerivAt_cos t).smul_const (!₂[0, 1, 0] : E3))
    rwa [show Real.cos t • (!₂[1, 0, 0] : E3) + (-Real.sin t) • (!₂[0, 1, 0] : E3) =
      cyclotronVel t by rw [neg_smul, ← sub_eq_add_neg]; rfl] at hsum
  · have hsub := ((Real.hasDerivAt_cos t).smul_const (!₂[1, 0, 0] : E3)).fun_sub
      ((Real.hasDerivAt_sin t).smul_const (!₂[0, 1, 0] : E3))
    rwa [show (-Real.sin t) • (!₂[1, 0, 0] : E3) - Real.cos t • (!₂[0, 1, 0] : E3) =
      euclidCross (cyclotronVel t) !₂[0, 0, 1] + (0 : E3 → E3) (cyclotronPos t) by
        ext i
        fin_cases i <;> simp [cyclotronVel]] at hsub

/-- Concrete negative witness showing `IsLorentzSolutionOn` is non-tautological on `[0, 1]`. -/
theorem not_isLorentzSolutionOn_linear_in_uniform_B :
    ¬ IsLorentzSolutionOn (fun _ ↦ !₂[0, 0, 1]) 0
        (fun t : ℝ ↦ t • (!₂[1, 0, 0] : E3)) (fun _ ↦ !₂[1, 0, 0]) (Set.Icc 0 1) := by
  intro hsol
  have hv := (hsol 0 (by simp)).2
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (!₂[1, 0, 0] : E3)) 0 (Set.Icc 0 1) 0 :=
    hasDerivWithinAt_const 0 (Set.Icc 0 1) !₂[1, 0, 0]
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 (by simp)
  have h1 := congr_arg (· 1) ((hv.derivWithin huniq).symm.trans (hconst.derivWithin huniq))
  norm_num at h1

/-- Concrete nontrivial positive and negative witnesses for `IsTwoStepBorisOn` on `E3`. -/
theorem exists_isTwoStepBorisOn_pos_and_neg_witnesses :
    (∃ x : ℤ → E3, x 0 ≠ x 1 ∧ IsTwoStepBorisOn (fun _ ↦ !₂[0, 0, 1]) 0 1 x 2) ∧
    (∃ x : ℤ → E3, ¬ IsTwoStepBorisOn 0 (fun _ ↦ !₂[1, 0, 0]) 1 x 1) := by
  refine ⟨⟨borisTrajectory (fun _ ↦ !₂[0, 0, 1]) 0 1 0 !₂[1, 0, 0], ?_,
    isTwoStepBorisOn_borisTrajectory _ _ one_ne_zero _ _ 2⟩, ⟨fun _ ↦ 0, ?_⟩⟩
  · -- Step 1: Show the positive trajectory moves (`x 0 ≠ x 1`) from its nonzero initial velocity.
    intro heq
    set x := borisTrajectory (fun _ ↦ !₂[0, 0, 1]) 0 1 0 !₂[1, 0, 0]
    have hstep := (isTwoStepBorisOn_iff_borisForwardVel one_ne_zero x 0).mp
      (isTwoStepBorisOn_borisTrajectory _ _ one_ne_zero _ _ 0) 0 le_rfl
    have hvc := borisCenteredVel_borisTrajectory_zero (fun _ ↦ !₂[0, 0, 1]) 0 one_ne_zero 0
      !₂[1, 0, 0]
    have hfv0 : borisForwardVel 1 x 0 = 0 := by
      rw [borisForwardVel_def, zero_add, ← heq, sub_self, smul_zero]
    have hnorm : ‖borisForwardVel 1 x 0‖ = ‖borisForwardVel 1 x (-1)‖ := by
      change ‖borisForwardVel 1 x (0 : ℕ)‖ = ‖borisForwardVel 1 x (((0 : ℕ) : ℤ) - 1)‖
      rw [hstep, borisHalfVelStep_apply]
      simp
    have hfvm1 : borisForwardVel 1 x (-1) = 0 := by
      rw [hfv0, norm_zero, eq_comm, norm_eq_zero] at hnorm
      exact hnorm
    rw [← borisForwardVel_add_prev 1 x 0, zero_sub, hfv0, hfvm1, add_zero, smul_zero] at hvc
    have h0 := congr_arg (· 0) hvc
    norm_num at h0
  · -- Step 2: Show the zero trajectory fails `IsTwoStepBorisOn` under a constant nonzero field `E`.
    intro hsol
    have h0 := congr_arg (· 0) (hsol 0 (Nat.zero_le 1))
    simp [borisSecondDiff_def, borisCenteredVel_def] at h0

/-- Smooth inhomogeneous magnetic field `B(x) = (1 + x 0) • !₂[0, 0, 1]`. -/
@[expose] noncomputable def linearGradMagField (x : E3) : E3 := (1 + x 0) • !₂[0, 0, 1]

private lemma linearGradMagField_zero : linearGradMagField 0 = !₂[0, 0, 1] := by
  ext i
  fin_cases i <;> simp [linearGradMagField]

private lemma e0_mem_orthogonal_linearGradMagField_zero :
    (!₂[1, 0, 0] : E3) ∈ (ℝ ∙ linearGradMagField 0)ᗮ := by
  rw [linearGradMagField_zero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_coord]
  norm_num

private lemma fderiv_linearGradMagField_zero (z : E3) :
    fderiv ℝ linearGradMagField 0 z = z 0 • !₂[0, 0, 1] := by
  let coord0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfun : linearGradMagField = fun x : E3 ↦ !₂[0, 0, 1] + coord0 x • (!₂[0, 0, 1] : E3) := by
    ext x i
    fin_cases i <;> simp [linearGradMagField, coord0]
  have hd : HasFDerivAt linearGradMagField (coord0.smulRight (!₂[0, 0, 1] : E3)) 0 := by
    rw [hfun]
    simpa only [zero_add] using (hasFDerivAt_const (!₂[0, 0, 1] : E3) (0 : E3)).fun_add
      (coord0.hasFDerivAt.smul_const (!₂[0, 0, 1] : E3))
  rw [hd.fderiv]
  rfl

/-- Concrete active witness on `E3` where `borisNondegeneracyMap` is bijective and non-identity. -/
theorem exists_borisNondegeneracyMap_bijective_witness :
    Function.Bijective (borisNondegeneracyMap linearGradMagField 1 0 !₂[0, 2, 0]) ∧
      borisNondegeneracyMap linearGradMagField 1 0 !₂[0, 2, 0] ≠
        ContinuousLinearMap.id ℝ (ℝ ∙ linearGradMagField 0)ᗮ := by
  -- Step 1: Compute the explicit action `z ↦ z + (z 0 / 2) • e₀` on `(ℝ ∙ B(0))ᗮ`.
  have hformula : ∀ z : (ℝ ∙ linearGradMagField 0)ᗮ,
      (borisNondegeneracyMap linearGradMagField 1 0 !₂[0, 2, 0] z : E3) =
        (z : E3) + ((z : E3) 0 / 2) • !₂[1, 0, 0] := fun z ↦ by
    rw [coe_borisNondegeneracyMap_apply, fderiv_linearGradMagField_zero,
      show euclidCross !₂[0, 2, 0] ((z : E3) 0 • !₂[0, 0, 1]) = (2 * (z : E3) 0) • !₂[1, 0, 0] by
        ext i
        fin_cases i <;> simp [mul_comm],
      map_smul, fieldPerpProj_eq_self_of_mem_orthogonal e0_mem_orthogonal_linearGradMagField_zero,
      smul_smul]
    congr 1
    congr 1
    ring
  -- Step 2: Deduce bijectivity from injectivity and non-identity by evaluating at `e₀`.
  refine ⟨?_, fun hid ↦ ?_⟩
  · rw [borisNondegeneracyMap_bijective_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    have hval : (borisNondegeneracyMap linearGradMagField 1 0 !₂[0, 2, 0] z : E3) = 0 :=
      congr_arg Subtype.val hz
    rw [hformula z] at hval
    have hz0 : (z : E3) 0 = 0 := by
      have h0 := congr_arg (· 0) hval
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, mul_one] at h0
      linarith
    rw [hz0, zero_div, zero_smul, add_zero] at hval
    exact Subtype.ext hval
  · let z0 : (ℝ ∙ linearGradMagField 0)ᗮ :=
      ⟨!₂[1, 0, 0], e0_mem_orthogonal_linearGradMagField_zero⟩
    have hz_eq := congr_arg
      (fun L : (ℝ ∙ linearGradMagField 0)ᗮ →L[ℝ] (ℝ ∙ linearGradMagField 0)ᗮ ↦ (L z0 : E3) 0) hid
    have hlhs := congr_arg (· 0) (hformula z0)
    simp only [z0, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at hz_eq hlhs
    linarith

/-- Concrete negative witness on `E3` where `borisNondegeneracyMap` is not injective. -/
theorem exists_borisNondegeneracyMap_not_injective_witness :
    ¬ Function.Injective (borisNondegeneracyMap linearGradMagField 1 0 !₂[0, -4, 0]) := by
  let z0 : (ℝ ∙ linearGradMagField 0)ᗮ :=
    ⟨!₂[1, 0, 0], e0_mem_orthogonal_linearGradMagField_zero⟩
  intro hinj
  have hz_zero : borisNondegeneracyMap linearGradMagField 1 0 !₂[0, -4, 0] z0 = 0 := by
    apply Subtype.ext
    rw [coe_borisNondegeneracyMap_apply, fderiv_linearGradMagField_zero,
      show euclidCross !₂[0, -4, 0] ((z0 : E3) 0 • !₂[0, 0, 1]) = (-4 : ℝ) • !₂[1, 0, 0] by
        ext i
        fin_cases i <;> simp [z0],
      map_smul, fieldPerpProj_eq_self_of_mem_orthogonal e0_mem_orthogonal_linearGradMagField_zero]
    ext i
    fin_cases i <;> simp [z0]
  have hz_eq : z0 = 0 :=
    hinj (hz_zero.trans (map_zero (borisNondegeneracyMap linearGradMagField 1 0 !₂[0, -4, 0])).symm)
  have h0 := congr_arg (fun z : (ℝ ∙ linearGradMagField 0)ᗮ ↦ (z : E3) 0) hz_eq
  simp [z0] at h0

end Witnesses

end NumericalAnalysis
