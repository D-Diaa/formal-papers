/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# One-Dimensional Inexact Newton Iteration: Definitions, Contraction Factors, and Step Bounds

Core one-dimensional definitions, algebraic APIs, contraction factors, drift bounds, asymmetric
Lyapunov norms, single-step contraction and clamping lemmas, and scalar `Filter.limsup` recurrence
estimates for exact, inexact, fixed-gain, and safeguarded Newton iterations over `ℝ` under
standard Lean axioms.

## Main definitions

* Iteration schemes and predicates: `PaperLib.Optimization.InexactNewton.trackingResidual`,
  `PaperLib.Optimization.InexactNewton.fixedGainIter`,
  `PaperLib.Optimization.InexactNewton.newtonGain`,
  `PaperLib.Optimization.InexactNewton.newtonStep`,
  `PaperLib.Optimization.InexactNewton.newtonIter`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonGain`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonStep`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.timeVaryingInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.lowerGuard`,
  `PaperLib.Optimization.InexactNewton.lowerGuardedInexactNewtonStep`,
  `PaperLib.Optimization.InexactNewton.lowerGuardedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.boxClampedInexactNewtonStep`,
  `PaperLib.Optimization.InexactNewton.boxClampedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.boundedStepInexactNewtonStep`,
  `PaperLib.Optimization.InexactNewton.boundedStepInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.HasUniformDerivMagBounds`,
  `PaperLib.Optimization.InexactNewton.HasUniformPosDerivBounds`,
  `PaperLib.Optimization.InexactNewton.relDerivError`,
  `PaperLib.Optimization.InexactNewton.HasBoundedRelDerivError`.
* Contraction factors, drift bounds, and asymmetric Lyapunov norm:
  `PaperLib.Optimization.InexactNewton.convexLyapunovWeight`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonContractionFactor`,
  `PaperLib.Optimization.InexactNewton.convexInexactNewtonContractionFactor`,
  `PaperLib.Optimization.InexactNewton.oneSidedConvexContractionFactor`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonDriftBound`,
  `PaperLib.Optimization.InexactNewton.convexInexactNewtonDriftBound`,
  `PaperLib.Optimization.InexactNewton.oneSidedConvexDriftBound`,
  `PaperLib.Optimization.InexactNewton.asymNorm`.

## Main results

* Contraction factor and monotonicity estimates:
  `PaperLib.Optimization.InexactNewton.inexactNewtonContractionFactor_mem_Ico`,
  `PaperLib.Optimization.InexactNewton.convexLyapunovWeight_pos`,
  `PaperLib.Optimization.InexactNewton.convexInexactNewtonContractionFactor_mem_Ico`,
  `PaperLib.Optimization.InexactNewton.oneSidedConvexContractionFactor_mem_Ico`,
  `PaperLib.Optimization.InexactNewton.strictMono_inexactNewtonDriftBound`,
  `PaperLib.Optimization.InexactNewton.strictMono_convexInexactNewtonDriftBound`,
  `PaperLib.Optimization.InexactNewton.strictMono_oneSidedConvexDriftBound`.
* Step contraction, calculus, clamping, and recurrence estimates:
  `PaperLib.Optimization.InexactNewton.hasBoundedRelDerivError_iff_relDerivError_le`,
  `PaperLib.Optimization.InexactNewton.deriv_const_sign_on_convex`,
  `PaperLib.Optimization.InexactNewton.mvt_on_convex`,
  `PaperLib.Optimization.InexactNewton.abs_sub_bounds_of_hasUniformDerivMagBounds`,
  `PaperLib.Optimization.InexactNewton.step_dist_to_exact_le`,
  `PaperLib.Optimization.InexactNewton.nonexpansive_clamp_sub`,
  `PaperLib.Optimization.InexactNewton.oneStep_curvatureFree`,
  `PaperLib.Optimization.InexactNewton.oneStep_convex_signed`,
  `PaperLib.Optimization.InexactNewton.oneStep_convex_oneSided_signed`,
  `PaperLib.Optimization.InexactNewton.clamp_boundary_prop`,
  `PaperLib.Optimization.InexactNewton.limsup_le_of_linear_recurrence`,
  `PaperLib.Optimization.InexactNewton.limsup_le_of_clamped_recurrence`,
  `PaperLib.Optimization.InexactNewton.tendsto_of_limsup_zero_residual`.

## References

* R. S. Dembo, S. C. Eisenstat, and T. Steihaug, *Inexact Newton Methods*,
  SIAM J. Numer. Anal. 19 (1982), no. 2, 400–408, `doi:10.1137/0719025`.
* S. C. Eisenstat and H. F. Walker, *Globally Convergent Inexact Newton Methods*,
  SIAM J. Optim. 4 (1994), no. 2, 393–422, `doi:10.1137/0804022`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization.InexactNewton

/-! ### 1. Definitions and basic algebraic API -/

section Defs

/-- Tracking residual $r - g(u)$. -/
@[expose] def trackingResidual (g : ℝ → ℝ) (r u : ℝ) : ℝ := r - g u

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.trackingResidual`. -/
theorem trackingResidual_def (g : ℝ → ℝ) (r u : ℝ) : trackingResidual g r u = r - g u := rfl

@[simp, grind =] theorem trackingResidual_eq_zero_iff {g : ℝ → ℝ} {r u : ℝ} :
    trackingResidual g r u = 0 ↔ g u = r := by rw [trackingResidual_def, sub_eq_zero, eq_comm]

/-- Fixed-gain time-varying iteration $u_{n+1} = u_n + A (r - g_n(u_n))$. -/
@[expose] def fixedGainIter (g : ℕ → ℝ → ℝ) (r A u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => fixedGainIter g r A u₀ n + A * (r - g n (fixedGainIter g r A u₀ n))

/-- Definitional recursion for `PaperLib.Optimization.InexactNewton.fixedGainIter`. -/
theorem fixedGainIter_def (g : ℕ → ℝ → ℝ) (r A u₀ : ℝ) (n : ℕ) :
    fixedGainIter g r A u₀ (n + 1) =
      fixedGainIter g r A u₀ n + A * (r - g n (fixedGainIter g r A u₀ n)) := rfl

@[simp, grind =] theorem fixedGainIter_zero (g : ℕ → ℝ → ℝ) (r A u₀ : ℝ) :
    fixedGainIter g r A u₀ 0 = u₀ := rfl

@[simp, grind =] theorem fixedGainIter_succ (g : ℕ → ℝ → ℝ) (r A u₀ : ℝ) (n : ℕ) :
    fixedGainIter g r A u₀ (n + 1) =
      fixedGainIter g r A u₀ n + A * (r - g n (fixedGainIter g r A u₀ n)) := rfl

/-- Exact inverse-slope Newton gain $(g'(u))^{-1}$. -/
@[expose] def newtonGain (g : ℝ → ℝ) (u : ℝ) : ℝ := (deriv g u)⁻¹

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.newtonGain`. -/
theorem newtonGain_def (g : ℝ → ℝ) (u : ℝ) : newtonGain g u = (deriv g u)⁻¹ := rfl

/-- Exact 1D Newton step $u + (g'(u))^{-1} (r - g(u))$ for $g(u) = r$. -/
@[expose] def newtonStep (g : ℝ → ℝ) (r u : ℝ) : ℝ := u + newtonGain g u * (r - g u)

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.newtonStep`. -/
theorem newtonStep_def (g : ℝ → ℝ) (r u : ℝ) :
    newtonStep g r u = u + newtonGain g u * (r - g u) := rfl

/-- Any solution of $g(u) = r$ is a fixed point of
`PaperLib.Optimization.InexactNewton.newtonStep`. -/
theorem newtonStep_of_eq {g : ℝ → ℝ} {r u : ℝ} (hu : g u = r) : newtonStep g r u = u := by
  simp [newtonStep_def, hu]

/-- Exact 1D Newton iteration sequence for $g(u) = r$ starting at $u_0$. -/
@[expose] def newtonIter (g : ℝ → ℝ) (r u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => newtonStep g r (newtonIter g r u₀ n)

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.newtonIter` as iterated
`newtonStep`. -/
theorem newtonIter_def (g : ℝ → ℝ) (r u₀ : ℝ) (n : ℕ) :
    newtonIter g r u₀ n = (newtonStep g r)^[n] u₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg (newtonStep g r) ih

@[simp, grind =] theorem newtonIter_zero (g : ℝ → ℝ) (r u₀ : ℝ) : newtonIter g r u₀ 0 = u₀ := rfl

@[simp, grind =] theorem newtonIter_succ (g : ℝ → ℝ) (r u₀ : ℝ) (n : ℕ) :
    newtonIter g r u₀ (n + 1) = newtonStep g r (newtonIter g r u₀ n) := rfl

/-- Inexact inverse-slope Newton gain $(g'(u) + \xi)^{-1}$. -/
@[expose] def inexactNewtonGain (g : ℝ → ℝ) (ξ u : ℝ) : ℝ := (deriv g u + ξ)⁻¹

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.inexactNewtonGain`. -/
theorem inexactNewtonGain_def (g : ℝ → ℝ) (ξ u : ℝ) :
    inexactNewtonGain g ξ u = (deriv g u + ξ)⁻¹ := rfl

@[simp, grind =] theorem inexactNewtonGain_zero (g : ℝ → ℝ) (u : ℝ) :
    inexactNewtonGain g 0 u = newtonGain g u := by simp [inexactNewtonGain_def, newtonGain_def]

/-- Inexact 1D Newton step $u + (g'(u) + \xi)^{-1} (r - g(u))$. -/
@[expose] def inexactNewtonStep (g : ℝ → ℝ) (r ξ u : ℝ) : ℝ :=
  u + inexactNewtonGain g ξ u * (r - g u)

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.inexactNewtonStep`. -/
theorem inexactNewtonStep_def (g : ℝ → ℝ) (r ξ u : ℝ) :
    inexactNewtonStep g r ξ u = u + inexactNewtonGain g ξ u * (r - g u) := rfl

@[simp, grind =] theorem inexactNewtonStep_zero (g : ℝ → ℝ) (r u : ℝ) :
    inexactNewtonStep g r 0 u = newtonStep g r u := by simp [inexactNewtonStep_def, newtonStep_def]

/-- Any solution of $g(u) = r$ is a fixed point of
`PaperLib.Optimization.InexactNewton.inexactNewtonStep`. -/
theorem inexactNewtonStep_of_eq {g : ℝ → ℝ} {r ξ u : ℝ} (hu : g u = r) :
    inexactNewtonStep g r ξ u = u := by simp [inexactNewtonStep_def, hu]

/-- Stationary inexact 1D Newton iteration with perturbations $(\xi_n)_{n \ge 0}$. -/
@[expose] def inexactNewtonIter (g : ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => inexactNewtonStep g r (ξ n) (inexactNewtonIter g r ξ u₀ n)

/-- Definitional recursion for `PaperLib.Optimization.InexactNewton.inexactNewtonIter`. -/
theorem inexactNewtonIter_def (g : ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) :
    inexactNewtonIter g r ξ u₀ (n + 1) =
      inexactNewtonStep g r (ξ n) (inexactNewtonIter g r ξ u₀ n) := rfl

@[simp, grind =] theorem inexactNewtonIter_zero (g : ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) :
    inexactNewtonIter g r ξ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem inexactNewtonIter_succ (g : ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) :
    inexactNewtonIter g r ξ u₀ (n + 1) =
      inexactNewtonStep g r (ξ n) (inexactNewtonIter g r ξ u₀ n) := rfl

/-- Zero perturbation reduces `inexactNewtonIter` to `newtonIter`. -/
theorem inexactNewtonIter_zero_pert (g : ℝ → ℝ) (r u₀ : ℝ) :
    inexactNewtonIter g r (fun _ ↦ 0) u₀ = newtonIter g r u₀ := by
  funext n; induction n with | zero => rfl | succ n ih => simp [ih]

/-- Time-varying inexact 1D Newton iteration
$u_{n+1} = u_n + (g_{n+1}'(u_n) + \xi_n)^{-1}(r - g_n(u_n))$. -/
@[expose] def timeVaryingInexactNewtonIter (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 =>
      let u := timeVaryingInexactNewtonIter g r ξ u₀ n
      u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u)

/-- Definitional recursion for `PaperLib.Optimization.InexactNewton.timeVaryingInexactNewtonIter`.
-/
theorem timeVaryingInexactNewtonIter_def (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) :
    timeVaryingInexactNewtonIter g r ξ u₀ (n + 1) =
      let u := timeVaryingInexactNewtonIter g r ξ u₀ n
      u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u) := rfl

@[simp, grind =] theorem timeVaryingInexactNewtonIter_zero (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ)
    (u₀ : ℝ) : timeVaryingInexactNewtonIter g r ξ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem timeVaryingInexactNewtonIter_succ (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ)
    (u₀ : ℝ) (n : ℕ) : timeVaryingInexactNewtonIter g r ξ u₀ (n + 1) =
      timeVaryingInexactNewtonIter g r ξ u₀ n +
        inexactNewtonGain (g (n + 1)) (ξ n) (timeVaryingInexactNewtonIter g r ξ u₀ n) *
          (r - g n (timeVaryingInexactNewtonIter g r ξ u₀ n)) := rfl

/-- A constant plant family reduces `timeVaryingInexactNewtonIter` to `inexactNewtonIter`. -/
theorem timeVaryingInexactNewtonIter_const (g : ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) :
    timeVaryingInexactNewtonIter (fun _ ↦ g) r ξ u₀ = inexactNewtonIter g r ξ u₀ := by
  funext n; induction n with | zero => rfl | succ n ih => simp [ih, inexactNewtonStep_def]

/-- Lower-threshold guard $x \mapsto \max(a, x)$ onto $[a, \infty)$. -/
@[expose] def lowerGuard (a x : ℝ) : ℝ := max a x

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.lowerGuard`. -/
theorem lowerGuard_def (a x : ℝ) : lowerGuard a x = max a x := rfl

@[simp] theorem le_lowerGuard_left (a x : ℝ) : a ≤ lowerGuard a x := le_max_left a x

@[simp] theorem lowerGuard_eq_self_iff {a x : ℝ} : lowerGuard a x = x ↔ a ≤ x := max_eq_right_iff

/-- Lower-guarded inexact Newton step projecting onto $[a, \infty)$. -/
@[expose] def lowerGuardedInexactNewtonStep (a : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) : ℝ :=
  lowerGuard a (inexactNewtonStep g r ξ u)

/-- Definitional formula for
`PaperLib.Optimization.InexactNewton.lowerGuardedInexactNewtonStep`. -/
theorem lowerGuardedInexactNewtonStep_def (a : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) :
    lowerGuardedInexactNewtonStep a g r ξ u = lowerGuard a (inexactNewtonStep g r ξ u) := rfl

/-- Lower-guarded time-varying inexact Newton iteration on $[a, \infty)$. -/
@[expose] def lowerGuardedInexactNewtonIter (a : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) :
    ℕ → ℝ
  | 0 => u₀
  | n + 1 =>
      let u := lowerGuardedInexactNewtonIter a g r ξ u₀ n
      lowerGuard a (u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u))

/-- Definitional recursion for
`PaperLib.Optimization.InexactNewton.lowerGuardedInexactNewtonIter`. -/
theorem lowerGuardedInexactNewtonIter_def (a : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ)
    (u₀ : ℝ) (n : ℕ) : lowerGuardedInexactNewtonIter a g r ξ u₀ (n + 1) =
      let u := lowerGuardedInexactNewtonIter a g r ξ u₀ n
      lowerGuard a (u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u)) := rfl

@[simp, grind =] theorem lowerGuardedInexactNewtonIter_zero (a : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) : lowerGuardedInexactNewtonIter a g r ξ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem lowerGuardedInexactNewtonIter_succ (a : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) : lowerGuardedInexactNewtonIter a g r ξ u₀ (n + 1) =
      lowerGuard a (lowerGuardedInexactNewtonIter a g r ξ u₀ n +
        inexactNewtonGain (g (n + 1)) (ξ n) (lowerGuardedInexactNewtonIter a g r ξ u₀ n) *
          (r - g n (lowerGuardedInexactNewtonIter a g r ξ u₀ n))) := rfl

/-- Box-clamped inexact Newton step projecting onto $[a, b]$. -/
@[expose] def boxClampedInexactNewtonStep (a b : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) : ℝ :=
  max a (min b (inexactNewtonStep g r ξ u))

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.boxClampedInexactNewtonStep`. -/
theorem boxClampedInexactNewtonStep_def (a b : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) :
    boxClampedInexactNewtonStep a b g r ξ u = max a (min b (inexactNewtonStep g r ξ u)) := rfl

/-- Box-clamped time-varying inexact Newton iteration on $[a, b]$. -/
@[expose] def boxClampedInexactNewtonIter (a b : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) :
    ℕ → ℝ
  | 0 => u₀
  | n + 1 =>
      let u := boxClampedInexactNewtonIter a b g r ξ u₀ n
      max a (min b (u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u)))

/-- Definitional recursion for `PaperLib.Optimization.InexactNewton.boxClampedInexactNewtonIter`.
-/
theorem boxClampedInexactNewtonIter_def (a b : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ)
    (u₀ : ℝ) (n : ℕ) : boxClampedInexactNewtonIter a b g r ξ u₀ (n + 1) =
      let u := boxClampedInexactNewtonIter a b g r ξ u₀ n
      max a (min b (u + inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u))) := rfl

@[simp, grind =] theorem boxClampedInexactNewtonIter_zero (a b : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) : boxClampedInexactNewtonIter a b g r ξ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem boxClampedInexactNewtonIter_succ (a b : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) : boxClampedInexactNewtonIter a b g r ξ u₀ (n + 1) =
      max a (min b (boxClampedInexactNewtonIter a b g r ξ u₀ n +
        inexactNewtonGain (g (n + 1)) (ξ n) (boxClampedInexactNewtonIter a b g r ξ u₀ n) *
          (r - g n (boxClampedInexactNewtonIter a b g r ξ u₀ n)))) := rfl

/-- Step-length clamped inexact Newton step with maximum step magnitude $\Delta$. -/
@[expose] def boundedStepInexactNewtonStep (Δ : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) : ℝ :=
  u + max (-Δ) (min Δ (inexactNewtonGain g ξ u * (r - g u)))

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.boundedStepInexactNewtonStep`.
-/
theorem boundedStepInexactNewtonStep_def (Δ : ℝ) (g : ℝ → ℝ) (r ξ u : ℝ) :
    boundedStepInexactNewtonStep Δ g r ξ u =
      u + max (-Δ) (min Δ (inexactNewtonGain g ξ u * (r - g u))) := rfl

/-- Step-length clamped time-varying inexact Newton iteration. -/
@[expose] def boundedStepInexactNewtonIter (Δ : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ) :
    ℕ → ℝ
  | 0 => u₀
  | n + 1 =>
      let u := boundedStepInexactNewtonIter Δ g r ξ u₀ n
      u + max (-Δ) (min Δ (inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u)))

/-- Definitional recursion for
`PaperLib.Optimization.InexactNewton.boundedStepInexactNewtonIter`. -/
theorem boundedStepInexactNewtonIter_def (Δ : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ) (ξ : ℕ → ℝ)
    (u₀ : ℝ) (n : ℕ) : boundedStepInexactNewtonIter Δ g r ξ u₀ (n + 1) =
      let u := boundedStepInexactNewtonIter Δ g r ξ u₀ n
      u + max (-Δ) (min Δ (inexactNewtonGain (g (n + 1)) (ξ n) u * (r - g n u))) := rfl

@[simp, grind =] theorem boundedStepInexactNewtonIter_zero (Δ : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) : boundedStepInexactNewtonIter Δ g r ξ u₀ 0 = u₀ := rfl

@[simp, grind =] theorem boundedStepInexactNewtonIter_succ (Δ : ℝ) (g : ℕ → ℝ → ℝ) (r : ℝ)
    (ξ : ℕ → ℝ) (u₀ : ℝ) (n : ℕ) : boundedStepInexactNewtonIter Δ g r ξ u₀ (n + 1) =
      boundedStepInexactNewtonIter Δ g r ξ u₀ n + max (-Δ) (min Δ
        (inexactNewtonGain (g (n + 1)) (ξ n) (boundedStepInexactNewtonIter Δ g r ξ u₀ n) *
          (r - g n (boundedStepInexactNewtonIter Δ g r ξ u₀ n)))) := rfl

/-- Uniform two-sided derivative magnitude bounds $m \le |g'(x)| \le M$ on $s \subseteq \mathbb{R}$.
-/
@[expose] def HasUniformDerivMagBounds (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) : Prop :=
  ∀ x ∈ s, m ≤ |deriv g x| ∧ |deriv g x| ≤ M

/-- Definitional equality for `PaperLib.Optimization.InexactNewton.HasUniformDerivMagBounds`.
-/
theorem hasUniformDerivMagBounds_def (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) :
    HasUniformDerivMagBounds g s m M = ∀ x ∈ s, m ≤ |deriv g x| ∧ |deriv g x| ≤ M := rfl

/-- Equivalence unfolding `PaperLib.Optimization.InexactNewton.HasUniformDerivMagBounds`. -/
@[grind =] theorem hasUniformDerivMagBounds_iff (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) :
    HasUniformDerivMagBounds g s m M ↔ ∀ x ∈ s, m ≤ |deriv g x| ∧ |deriv g x| ≤ M := Iff.rfl

/-- Uniform two-sided positive derivative bounds $m \le g'(x) \le M$ on $s \subseteq \mathbb{R}$. -/
@[expose] def HasUniformPosDerivBounds (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) : Prop :=
  ∀ x ∈ s, m ≤ deriv g x ∧ deriv g x ≤ M

/-- Definitional equality for `PaperLib.Optimization.InexactNewton.HasUniformPosDerivBounds`.
-/
theorem hasUniformPosDerivBounds_def (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) :
    HasUniformPosDerivBounds g s m M = ∀ x ∈ s, m ≤ deriv g x ∧ deriv g x ≤ M := rfl

/-- Equivalence unfolding `PaperLib.Optimization.InexactNewton.HasUniformPosDerivBounds`. -/
@[grind =] theorem hasUniformPosDerivBounds_iff (g : ℝ → ℝ) (s : Set ℝ) (m M : ℝ) :
    HasUniformPosDerivBounds g s m M ↔ ∀ x ∈ s, m ≤ deriv g x ∧ deriv g x ≤ M := Iff.rfl

/-- Positive derivative bounds with $0 \le m$ imply magnitude bounds. -/
theorem HasUniformPosDerivBounds.toMagBounds {g : ℝ → ℝ} {s : Set ℝ} {m M : ℝ}
    (h : HasUniformPosDerivBounds g s m M) (hm : 0 ≤ m) : HasUniformDerivMagBounds g s m M := by
  intro x hx; obtain ⟨h1, h2⟩ := h x hx; rw [abs_of_nonneg (hm.trans h1)]; exact ⟨h1, h2⟩

/-- Relative derivative perturbation magnitude $|\xi| / |g'(u)|$. -/
@[expose] def relDerivError (g : ℝ → ℝ) (ξ u : ℝ) : ℝ := |ξ| / |deriv g u|

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.relDerivError`. -/
theorem relDerivError_def (g : ℝ → ℝ) (ξ u : ℝ) : relDerivError g ξ u = |ξ| / |deriv g u| := rfl

/-- Bounded relative derivative error $|\xi_n| \le \alpha |g'(u_n)|$ along $(u_n)$. -/
@[expose] def HasBoundedRelDerivError (g : ℝ → ℝ) (ξ : ℕ → ℝ) (u : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ n, |ξ n| ≤ α * |deriv g (u n)|

/-- Definitional equality for `PaperLib.Optimization.InexactNewton.HasBoundedRelDerivError`. -/
theorem hasBoundedRelDerivError_def (g : ℝ → ℝ) (ξ : ℕ → ℝ) (u : ℕ → ℝ) (α : ℝ) :
    HasBoundedRelDerivError g ξ u α = ∀ n, |ξ n| ≤ α * |deriv g (u n)| := rfl

/-- Equivalence unfolding `PaperLib.Optimization.InexactNewton.HasBoundedRelDerivError`. -/
@[grind =] theorem hasBoundedRelDerivError_iff (g : ℝ → ℝ) (ξ : ℕ → ℝ) (u : ℕ → ℝ) (α : ℝ) :
    HasBoundedRelDerivError g ξ u α ↔ ∀ n, |ξ n| ≤ α * |deriv g (u n)| := Iff.rfl

/-- Equivalence between `HasBoundedRelDerivError` and pointwise `relDerivError ≤ α` when
$g'(u_n) \ne 0$. -/
theorem hasBoundedRelDerivError_iff_relDerivError_le {g : ℝ → ℝ} {ξ u : ℕ → ℝ} {α : ℝ}
    (hd : ∀ n, deriv g (u n) ≠ 0) :
    HasBoundedRelDerivError g ξ u α ↔ ∀ n, relDerivError g (ξ n) (u n) ≤ α := by
  simp only [hasBoundedRelDerivError_iff, relDerivError_def]
  exact forall_congr' fun n ↦ (div_le_iff₀ (abs_pos.mpr (hd n))).symm

end Defs

/-! ### 2. Contraction factors and drift bounds -/

section ContractionFactors

/-- Curvature-free contraction factor $\max(1 - m / ((1 + \alpha) M), M / ((1 - \alpha) m) - 1)$. -/
@[expose] def inexactNewtonContractionFactor (m M α : ℝ) : ℝ :=
  max (1 - m / ((1 + α) * M)) (M / ((1 - α) * m) - 1)

/-- Definitional formula for
`PaperLib.Optimization.InexactNewton.inexactNewtonContractionFactor`. -/
theorem inexactNewtonContractionFactor_def (m M α : ℝ) :
    inexactNewtonContractionFactor m M α =
      max (1 - m / ((1 + α) * M)) (M / ((1 - α) * m) - 1) := rfl

/-- Asymmetric Lyapunov weight $w(m, M, \alpha) = a + \frac{1 - ab}{2}$ with
$a = M / ((1 - \alpha) m) - 1$ and $b = \alpha / (1 - \alpha)$. -/
@[expose] def convexLyapunovWeight (m M α : ℝ) : ℝ :=
  let a := M / ((1 - α) * m) - 1; let b := α / (1 - α); a + (1 - a * b) / 2

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.convexLyapunovWeight`. -/
theorem convexLyapunovWeight_def (m M α : ℝ) :
    convexLyapunovWeight m M α =
      (M / ((1 - α) * m) - 1) + (1 - (M / ((1 - α) * m) - 1) * (α / (1 - α))) / 2 := rfl

/-- Sharp convex/concave two-sided contraction factor in the weighted Lyapunov norm. -/
@[expose] def convexInexactNewtonContractionFactor (m M α : ℝ) : ℝ :=
  max (1 - m / ((1 + α) * M)) (max ((M / ((1 - α) * m) - 1) / convexLyapunovWeight m M α)
    (convexLyapunovWeight m M α * (α / (1 - α))))

/-- Definitional formula for
`PaperLib.Optimization.InexactNewton.convexInexactNewtonContractionFactor`. -/
theorem convexInexactNewtonContractionFactor_def (m M α : ℝ) :
    convexInexactNewtonContractionFactor m M α =
      max (1 - m / ((1 + α) * M)) (max ((M / ((1 - α) * m) - 1) / convexLyapunovWeight m M α)
        (convexLyapunovWeight m M α * (α / (1 - α)))) := rfl

/-- One-sided / damped convex/concave contraction factor $1 - m / ((1 + \alpha) M)$. -/
@[expose] def oneSidedConvexContractionFactor (m M α : ℝ) : ℝ := 1 - m / ((1 + α) * M)

/-- Definitional formula for
`PaperLib.Optimization.InexactNewton.oneSidedConvexContractionFactor`. -/
theorem oneSidedConvexContractionFactor_def (m M α : ℝ) :
    oneSidedConvexContractionFactor m M α = 1 - m / ((1 + α) * M) := rfl

/-- Curvature-free asymptotic drift tracking bound. -/
@[expose] def inexactNewtonDriftBound (m M α δ : ℝ) : ℝ :=
  ((M / ((1 - α) * m) + inexactNewtonContractionFactor m M α) /
    (1 - inexactNewtonContractionFactor m M α)) * δ

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.inexactNewtonDriftBound`. -/
theorem inexactNewtonDriftBound_def (m M α δ : ℝ) :
    inexactNewtonDriftBound m M α δ =
      ((M / ((1 - α) * m) + inexactNewtonContractionFactor m M α) /
        (1 - inexactNewtonContractionFactor m M α)) * δ := rfl

/-- Sharp convex/concave asymptotic drift tracking bound in residual magnitude. -/
@[expose] def convexInexactNewtonDriftBound (m M α δ : ℝ) : ℝ :=
  (((M / ((1 - α) * m) + 1) * max (convexLyapunovWeight m M α) 1) /
    (min (convexLyapunovWeight m M α) 1 * (1 - convexInexactNewtonContractionFactor m M α))) * δ

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.convexInexactNewtonDriftBound`.
-/
theorem convexInexactNewtonDriftBound_def (m M α δ : ℝ) :
    convexInexactNewtonDriftBound m M α δ =
      (((M / ((1 - α) * m) + 1) * max (convexLyapunovWeight m M α) 1) /
        (min (convexLyapunovWeight m M α) 1 *
          (1 - convexInexactNewtonContractionFactor m M α))) * δ := rfl

/-- One-sided / damped convex/concave asymptotic drift tracking bound
$2 (1 + \alpha) (M / m)^3 \delta$. -/
@[expose] def oneSidedConvexDriftBound (m M α δ : ℝ) : ℝ := 2 * (1 + α) * (M / m) ^ 3 * δ

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.oneSidedConvexDriftBound`. -/
theorem oneSidedConvexDriftBound_def (m M α δ : ℝ) :
    oneSidedConvexDriftBound m M α δ = 2 * (1 + α) * (M / m) ^ 3 * δ := rfl

/-- Curvature-free contraction factor lies in $[0, 1)$ when $M < 2 (1 - \alpha) m$. -/
theorem inexactNewtonContractionFactor_mem_Ico {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : M < 2 * (1 - α) * m) :
    0 ≤ inexactNewtonContractionFactor m M α ∧ inexactNewtonContractionFactor m M α < 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have h1 : 0 ≤ 1 - m / ((1 + α) * M) := by
    rw [sub_nonneg, div_le_one (mul_pos h1p hM)]; nlinarith
  have h3 : M / ((1 - α) * m) - 1 < 1 := by
    rw [sub_lt_iff_lt_add, show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ (mul_pos h1α hm)]; linarith
  exact ⟨le_trans h1 (le_max_left _ _), max_lt (by linarith [div_pos hm (mul_pos h1p hM)]) h3⟩

private lemma convexLyapunovWeight_props {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) :
    let a := M / ((1 - α) * m) - 1; let b := α / (1 - α); let w := convexLyapunovWeight m M α
    0 ≤ a ∧ 0 ≤ b ∧ b < 1 ∧ 0 < 1 - a * b ∧ 0 < w ∧ a < w ∧ a / w < 1 ∧ w * b < 1 := by
  intro a b w
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ha0 : 0 ≤ a := by
    change 0 ≤ M / ((1 - α) * m) - 1; rw [sub_nonneg, one_le_div (mul_pos h1α hm)]; nlinarith
  have hb0 : 0 ≤ b := div_nonneg hα0 h1α.le
  have hb1 : b < 1 := by change α / (1 - α) < 1; rw [div_lt_one h1α]; nlinarith
  have hab : 1 - a * b = ((1 - α) * m - α * M) / ((1 - α) ^ 2 * m) := by
    change 1 - (M / ((1 - α) * m) - 1) * (α / (1 - α)) = _; field_simp [h1α.ne', hm.ne']; ring
  have h1ab : 0 < 1 - a * b := by
    rw [hab]; exact div_pos (sub_pos.mpr hcond) (mul_pos (pow_pos h1α 2) hm)
  have haw : a < w := by change a < a + (1 - a * b) / 2; linarith
  have hw0 : 0 < w := lt_of_le_of_lt ha0 haw
  have hwb1 : w * b < 1 := by
    have : w * b = a * b + b * ((1 - a * b) / 2) := by
      change (a + (1 - a * b) / 2) * b = _; ring
    rw [this]; linarith [mul_le_mul_of_nonneg_right hb1.le (by linarith : 0 ≤ (1 - a * b) / 2)]
  exact ⟨ha0, hb0, hb1, h1ab, hw0, haw, (div_lt_one hw0).mpr haw, hwb1⟩

/-- The asymmetric Lyapunov weight `convexLyapunovWeight m M α` is strictly positive whenever
$0 < m \le M$, $0 \le \alpha < 1$, and $\alpha M < (1 - \alpha) m$. -/
theorem convexLyapunovWeight_pos {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) :
    0 < convexLyapunovWeight m M α :=
  (convexLyapunovWeight_props hm hmM hα0 hα1 hcond).2.2.2.2.1

/-- Sharp convex/concave contraction factor lies in $[0, 1)$ when $\alpha M < (1 - \alpha) m$. -/
theorem convexInexactNewtonContractionFactor_mem_Ico {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) :
    0 ≤ convexInexactNewtonContractionFactor m M α ∧
      convexInexactNewtonContractionFactor m M α < 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1p : 0 < 1 + α := by linarith
  have ⟨_, _, _, _, _, _, haw1, hwb1⟩ := convexLyapunovWeight_props hm hmM hα0 hα1 hcond
  have h1 : 0 ≤ 1 - m / ((1 + α) * M) := by
    rw [sub_nonneg, div_le_one (mul_pos h1p hM)]; nlinarith
  rw [convexInexactNewtonContractionFactor_def]
  exact ⟨le_trans h1 (le_max_left _ _),
    max_lt (by linarith [div_pos hm (mul_pos h1p hM)]) (max_lt haw1 hwb1)⟩

/-- One-sided contraction factor lies in $[0, 1)$ whenever $0 < m \le M$ and $0 \le \alpha$. -/
theorem oneSidedConvexContractionFactor_mem_Ico {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) :
    0 ≤ oneSidedConvexContractionFactor m M α ∧ oneSidedConvexContractionFactor m M α < 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1p : 0 < 1 + α := by linarith
  rw [oneSidedConvexContractionFactor_def]
  exact ⟨by rw [sub_nonneg, div_le_one (mul_pos h1p hM)]; nlinarith,
    by linarith [div_pos hm (mul_pos h1p hM)]⟩

/-- `inexactNewtonDriftBound` is strictly increasing in `δ`. -/
theorem strictMono_inexactNewtonDriftBound {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : M < 2 * (1 - α) * m) :
    StrictMono (inexactNewtonDriftBound m M α) := fun _ _ hδ ↦ by
  obtain ⟨hq0, hq1⟩ := inexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  have hc : 0 < (M / ((1 - α) * m) + inexactNewtonContractionFactor m M α) /
      (1 - inexactNewtonContractionFactor m M α) :=
    div_pos (add_pos_of_pos_of_nonneg (div_pos (lt_of_lt_of_le hm hmM)
      (mul_pos (sub_pos.mpr hα1) hm)) hq0) (sub_pos.mpr hq1)
  simpa [inexactNewtonDriftBound_def] using mul_lt_mul_of_pos_left hδ hc

/-- `convexInexactNewtonDriftBound` is strictly increasing in `δ`. -/
theorem strictMono_convexInexactNewtonDriftBound {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) :
    StrictMono (convexInexactNewtonDriftBound m M α) := fun _ _ hδ ↦ by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
  have hq := (convexInexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond).2
  have hc : 0 < ((M / ((1 - α) * m) + 1) * max (convexLyapunovWeight m M α) 1) /
      (min (convexLyapunovWeight m M α) 1 * (1 - convexInexactNewtonContractionFactor m M α)) :=
    div_pos (mul_pos (add_pos (div_pos hM (mul_pos h1α hm)) zero_lt_one)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
      (mul_pos (lt_min hw0 zero_lt_one) (sub_pos.mpr hq))
  simpa [convexInexactNewtonDriftBound_def] using mul_lt_mul_of_pos_left hδ hc

/-- `oneSidedConvexDriftBound` is strictly increasing in `δ`. -/
theorem strictMono_oneSidedConvexDriftBound {m M α : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) : StrictMono (oneSidedConvexDriftBound m M α) := fun _ _ hδ ↦ by
  have hc : 0 < 2 * (1 + α) * (M / m) ^ 3 :=
    mul_pos (mul_pos two_pos (by linarith)) (pow_pos (div_pos (lt_of_lt_of_le hm hmM) hm) 3)
  simpa [oneSidedConvexDriftBound_def] using mul_lt_mul_of_pos_left hδ hc

end ContractionFactors

/-! ### 3. Asymmetric Lyapunov norm, calculus, clamping, and scalar recurrence lemmas -/

section LyapunovAndStepLemmas

/-- Asymmetric weighted Lyapunov norm $\max(w e, -e)$ on $\mathbb{R}$. -/
@[expose] def asymNorm (w e : ℝ) : ℝ := max (w * e) (-e)

/-- Definitional formula for `PaperLib.Optimization.InexactNewton.asymNorm`. -/
theorem asymNorm_def (w e : ℝ) : asymNorm w e = max (w * e) (-e) := rfl

/-- Nonnegativity of `PaperLib.Optimization.InexactNewton.asymNorm` for positive weight `w > 0`. -/
theorem asymNorm_nonneg {w : ℝ} (hw : 0 < w) (e : ℝ) : 0 ≤ asymNorm w e := by
  rw [asymNorm_def]
  rcases le_total 0 e with he | he
  · exact le_trans (mul_nonneg hw.le he) (le_max_left _ _)
  · exact le_trans (neg_nonneg.mpr he) (le_max_right _ _)

/-- Subadditivity of `PaperLib.Optimization.InexactNewton.asymNorm`. -/
theorem asymNorm_add_le (w x y : ℝ) : asymNorm w (x + y) ≤ asymNorm w x + asymNorm w y := by
  rw [asymNorm_def, asymNorm_def, asymNorm_def, max_le_iff]
  exact ⟨by rw [mul_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _),
    by rw [neg_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _)⟩

/-- Lower comparison $\min(w, 1) |e| \le \mathrm{asymNorm}(w, e)$. -/
theorem min_mul_abs_le_asymNorm (w e : ℝ) : min w 1 * |e| ≤ asymNorm w e := by
  rw [asymNorm_def]
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left w 1) he) (le_max_left _ _)
  · rw [abs_of_nonpos he]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right w 1) (neg_nonneg.mpr he)
    exact le_trans (by simpa using h1) (le_max_right _ _)

/-- Upper comparison $\mathrm{asymNorm}(w, e) \le \max(w, 1) |e|$ for $w > 0$. -/
theorem asymNorm_le_max_mul_abs {w : ℝ} (hw : 0 < w) (e : ℝ) :
    asymNorm w e ≤ max w 1 * |e| := by
  rw [asymNorm_def, max_le_iff]
  have ha := mul_le_mul_of_nonneg_right (le_max_right w 1) (abs_nonneg e); rw [one_mul] at ha
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (le_abs_self e) hw.le)
    (mul_le_mul_of_nonneg_right (le_max_left w 1) (abs_nonneg e)), (neg_le_abs e).trans ha⟩

/-- By Darboux's theorem, a differentiable function on a convex set `s` with $|g'(x)| \ge m > 0$
has uniformly positive derivative either for `g` or for `-g`. -/
theorem deriv_const_sign_on_convex {g : ℝ → ℝ} {s : Set ℝ} {m M : ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) :
    HasUniformPosDerivBounds g s m M ∨ HasUniformPosDerivBounds (-g) s m M := by
  have hord : OrdConnected (deriv g '' s) :=
    hs.ordConnected.image_hasDerivWithinAt fun x hx ↦ (hdiff x hx).hasDerivAt.hasDerivWithinAt
  by_cases hpos : ∃ x₀ ∈ s, 0 < deriv g x₀
  · left; obtain ⟨x₀, hx₀, hd₀⟩ := hpos; intro x hx
    have hdx : 0 < deriv g x := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hcz⟩ := hord.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hle, hd₀.le⟩
      have := (hmag c hc).1; rw [hcz, abs_zero] at this; linarith
    obtain ⟨h1, h2⟩ := hmag x hx; rw [abs_of_pos hdx] at h1 h2; exact ⟨h1, h2⟩
  · right; push Not at hpos; intro x hx
    rw [deriv.neg]; obtain ⟨h1, h2⟩ := hmag x hx
    rw [abs_of_nonpos (hpos x hx)] at h1 h2; exact ⟨h1, h2⟩

/-- Mean value theorem on a convex subset `s ⊆ ℝ` with an intermediate point between `x` and `y`. -/
theorem mvt_on_convex {g : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ c ∈ s, (x ≤ c ∧ c ≤ y ∨ y ≤ c ∧ c ≤ x) ∧ g y - g x = deriv g c * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hlt
  · have hIcc : Icc x y ⊆ s := hs.ordConnected.out hx hy
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (fun z hz ↦ (hdiff z (hIcc hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff z (hIcc (Ioo_subset_Icc_self hz))).hasDerivAt)
    exact ⟨c, hIcc (Ioo_subset_Icc_self hc), Or.inl ⟨hc.1.le, hc.2.le⟩,
      by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith⟩
  · exact ⟨x, hx, Or.inl ⟨le_rfl, le_rfl⟩, by simp⟩
  · have hIcc : Icc y x ⊆ s := hs.ordConnected.out hy hx
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (fun z hz ↦ (hdiff z (hIcc hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff z (hIcc (Ioo_subset_Icc_self hz))).hasDerivAt)
    exact ⟨c, hIcc (Ioo_subset_Icc_self hc), Or.inr ⟨hc.1.le, hc.2.le⟩,
      by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith⟩

/-- Two-sided bi-Lipschitz increment bounds on a convex set from uniform derivative magnitude
bounds. -/
theorem abs_sub_bounds_of_hasUniformDerivMagBounds {g : ℝ → ℝ} {s : Set ℝ} {m M x y : ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hx : x ∈ s) (hy : y ∈ s) :
    m * |y - x| ≤ |g y - g x| ∧ |g y - g x| ≤ M * |y - x| := by
  obtain ⟨c, hc, _, hmvt⟩ := mvt_on_convex hs hdiff hx hy; rw [hmvt, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_right (hmag c hc).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_right (hmag c hc).2 (abs_nonneg _)⟩

/-- Stability of a nonexpansively post-processed inexact Newton step with respect to residual
perturbation. -/
theorem step_dist_to_exact_le {g : ℝ → ℝ} {s : Set ℝ} {m M α ξ u v₁ v₂ e₁ e₂ : ℝ}
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hα1 : α < 1)
    (hu : u ∈ s) (hξ : |ξ| ≤ α * |deriv g u|)
    (hv : |v₁ - v₂| ≤ |(u + inexactNewtonGain g ξ u * e₁) - (u + inexactNewtonGain g ξ u * e₂)|) :
    |v₁ - v₂| ≤ |e₁ - e₂| / ((1 - α) * m) := by
  have hd_lo : (1 - α) * m ≤ |deriv g u + ξ| := by
    have hdu := (hmag u hu).1
    rcases le_total 0 (deriv g u) with h0 | h0
    · rw [abs_of_nonneg h0] at hdu hξ
      rw [abs_of_pos (by nlinarith [(abs_le.mp hξ).1, sub_pos.mpr hα1])]
      nlinarith [(abs_le.mp hξ).1, sub_pos.mpr hα1]
    · rw [abs_of_nonpos h0] at hdu hξ
      rw [abs_of_neg (by nlinarith [(abs_le.mp hξ).2, sub_pos.mpr hα1])]
      nlinarith [(abs_le.mp hξ).2, sub_pos.mpr hα1]
  have hrhs : |(u + inexactNewtonGain g ξ u * e₁) - (u + inexactNewtonGain g ξ u * e₂)| =
      |e₁ - e₂| / |deriv g u + ξ| := by
    rw [show (u + inexactNewtonGain g ξ u * e₁) - (u + inexactNewtonGain g ξ u * e₂) =
        (e₁ - e₂) / (deriv g u + ξ) by simp [inexactNewtonGain_def, div_eq_inv_mul]; ring, abs_div]
  exact hv.trans (hrhs.le.trans (div_le_div_of_nonneg_left (abs_nonneg _)
    (mul_pos (sub_pos.mpr hα1) hm) hd_lo))

/-- Box clamping `x ↦ max a (min b x)` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem nonexpansive_clamp_sub (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hbx <;> rcases le_total b y with hby | hby
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hby, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hbx, min_eq_left hby, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right hbx, min_eq_right hby]
  rcases le_total a (min b x) with hax | hax <;> rcases le_total a (min b y) with hay | hay
  · rw [max_eq_right hax, max_eq_right hay]; exact hmin
  · rw [max_eq_right hax, max_eq_left hay, abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)] at hmin; linarith
  · rw [max_eq_left hax, max_eq_right hay, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)] at hmin; linarith
  · simp [max_eq_left hax, max_eq_left hay]

private lemma inexactNewtonStep_neg (g : ℝ → ℝ) (r ξ u : ℝ) :
    inexactNewtonStep (-g) (-r) (-ξ) u = inexactNewtonStep g r ξ u := by
  simp only [inexactNewtonStep_def, inexactNewtonGain_def, Pi.neg_apply, deriv.neg]
  rw [show -deriv g u + -ξ = -(deriv g u + ξ) by ring, inv_neg]; ring

private lemma step_condition_neg {g : ℝ → ℝ} {r ξ u u' : ℝ}
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    u' = inexactNewtonStep (-g) (-r) (-ξ) u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep (-g) (-r) (-ξ) u - u) ∧
        |u' - u| ≤ |inexactNewtonStep (-g) (-r) (-ξ) u - u| ∧
        (-r - (-g) u') * (-r - (-g) u) ≤ 0) := by
  rw [inexactNewtonStep_neg]
  rcases hstep with rfl | ⟨hsame, hlen, hopp⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨hsame, hlen, ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply,
      show (-r - -g u') * (-r - -g u) = (r - g u') * (r - g u) by ring]
    exact hopp

private lemma oneStep_curvatureFree_pos {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : HasUniformPosDerivBounds g s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hu : u ∈ s) (hu' : u' ∈ s) (hξ : |ξ| ≤ α * deriv g u)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    |r - g u'| ≤ inexactNewtonContractionFactor m M α * |r - g u| := by
  obtain ⟨hdu_lo, hdu_hi⟩ := hpos u hu
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hd_lo : (1 - α) * m ≤ deriv g u + ξ := by nlinarith [(abs_le.mp hξ).1]
  have hd_hi : deriv g u + ξ ≤ (1 + α) * M := by nlinarith [(abs_le.mp hξ).2]
  have hd_pos : 0 < deriv g u + ξ := lt_of_lt_of_le (mul_pos h1α hm) hd_lo
  obtain ⟨c, hc, _, hmvt⟩ := mvt_on_convex hs hdiff hu hu'
  obtain ⟨hdc_lo, hdc_hi⟩ := hpos c hc
  have hratio_lo : m / ((1 + α) * M) ≤ deriv g c / (deriv g u + ξ) :=
    div_le_div₀ (lt_of_lt_of_le hm hdc_lo).le hdc_lo hd_pos hd_hi
  have hratio_hi : deriv g c / (deriv g u + ξ) ≤ M / ((1 - α) * m) :=
    div_le_div₀ (lt_of_lt_of_le hm hmM).le hdc_hi (mul_pos h1α hm) hd_lo
  rcases hstep with rfl | ⟨_, hlen, hopp⟩
  · have hres : r - g (inexactNewtonStep g r ξ u) =
        (1 - deriv g c / (deriv g u + ξ)) * (r - g u) := by
      have hsub : inexactNewtonStep g r ξ u - u = (deriv g u + ξ)⁻¹ * (r - g u) := by
        simp [inexactNewtonStep_def, inexactNewtonGain_def]
      rw [hsub] at hmvt
      have : g (inexactNewtonStep g r ξ u) =
          g u + deriv g c / (deriv g u + ξ) * (r - g u) := by rw [div_eq_mul_inv]; linarith
      rw [this]; ring
    rw [hres, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le, inexactNewtonContractionFactor_def]
    exact ⟨by linarith [le_max_right (1 - m / ((1 + α) * M)) (M / ((1 - α) * m) - 1)],
      by linarith [le_max_left (1 - m / ((1 + α) * M)) (M / ((1 - α) * m) - 1)]⟩
  · have hstep_len : |inexactNewtonStep g r ξ u - u| = |r - g u| / (deriv g u + ξ) := by
      rw [show inexactNewtonStep g r ξ u - u = (r - g u) / (deriv g u + ξ) by
        simp [inexactNewtonStep_def, inexactNewtonGain_def, div_eq_inv_mul],
        abs_div, abs_of_pos hd_pos]
    have hdiff_abs : |g u' - g u| ≤ (M / ((1 - α) * m)) * |r - g u| := by
      rw [hmvt, abs_mul, abs_of_pos (lt_of_lt_of_le hm hdc_lo)]
      calc deriv g c * |u' - u| ≤ deriv g c * (|r - g u| / (deriv g u + ξ)) := by
              rw [← hstep_len]
              exact mul_le_mul_of_nonneg_left hlen (lt_of_lt_of_le hm hdc_lo).le
        _ = (deriv g c / (deriv g u + ξ)) * |r - g u| := by ring
        _ ≤ (M / ((1 - α) * m)) * |r - g u| := mul_le_mul_of_nonneg_right hratio_hi (abs_nonneg _)
    have hsum : |r - g u'| + |r - g u| = |g u' - g u| := by
      by_cases h0 : r - g u = 0
      · rw [h0, abs_zero, zero_div] at hstep_len; rw [hstep_len] at hlen
        have : u' = u := by linarith [abs_nonpos_iff.mp hlen]
        rw [this, h0]; simp
      · rcases lt_or_gt_of_ne h0 with hn | hp
        · rw [abs_of_nonneg (nonneg_of_mul_nonpos_left hopp hn), abs_of_neg hn,
            abs_of_nonpos (by linarith [nonneg_of_mul_nonpos_left hopp hn])]; ring
        · rw [abs_of_nonpos (nonpos_of_mul_nonpos_left hopp hp), abs_of_pos hp,
            abs_of_nonneg (by linarith [nonpos_of_mul_nonpos_left hopp hp])]; ring
    exact le_trans (by linarith : |r - g u'| ≤ (M / ((1 - α) * m) - 1) * |r - g u|)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Single-step curvature-free residual contraction for exact or sign-flipping shortened inexact
Newton steps on a convex set `s`. -/
theorem oneStep_curvatureFree {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hu : u ∈ s) (hu' : u' ∈ s) (hξ : |ξ| ≤ α * |deriv g u|)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    |r - g u'| ≤ inexactNewtonContractionFactor m M α * |r - g u| := by
  rcases deriv_const_sign_on_convex hs hdiff hmag hm with hpos | hneg
  · rw [abs_of_pos (lt_of_lt_of_le hm (hpos u hu).1)] at hξ
    exact oneStep_curvatureFree_pos hs hdiff hpos hm hmM hα0 hα1 hu hu' hξ hstep
  · have hdu : deriv g u < 0 := by have := (hneg u hu).1; rw [deriv.neg] at this; linarith
    have hξ' : |-ξ| ≤ α * deriv (-g) u := by rw [abs_neg, deriv.neg]; rwa [abs_of_neg hdu] at hξ
    have hres := oneStep_curvatureFree_pos hs (fun z hz ↦ (hdiff z hz).neg) hneg hm hmM hα0 hα1
      hu hu' hξ' (step_condition_neg hstep)
    rw [Pi.neg_apply, Pi.neg_apply, show -r - -g u' = -(r - g u') by ring,
      show -r - -g u = -(r - g u) by ring, abs_neg, abs_neg] at hres
    exact hres

private lemma oneStep_convex_asymNorm {g : ℝ → ℝ} {s : Set ℝ} {m M r ξ u u' w q : ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : HasUniformPosDerivBounds g s m M) (hm : 0 < m)
    (hu : u ∈ s) (hu' : u' ∈ s) (hd_pos : 0 < deriv g u + ξ)
    (hov_pos : (M / (deriv g u + ξ) - 1) ≤ q * w)
    (hov_neg : ∀ c ∈ s, c ≤ u → (deriv g c / (deriv g u + ξ) - 1) * w ≤ q)
    (hstay_pos : ∀ c ∈ s, u ≤ c → (1 - deriv g c / (deriv g u + ξ)) ≤ q)
    (hstay_neg : ∀ c ∈ s, c ≤ u → (1 - deriv g c / (deriv g u + ξ)) ≤ q)
    (hw : 0 < w) (hq0 : 0 ≤ q)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm w (r - g u') ≤ q * asymNorm w (r - g u) := by
  obtain ⟨c, hc, hbet, hmvt⟩ := mvt_on_convex hs hdiff hu hu'
  obtain ⟨hdc_lo, hdc_hi⟩ := hpos c hc
  have hdc_pos : 0 < deriv g c := lt_of_lt_of_le hm hdc_lo
  have hstep_sub : inexactNewtonStep g r ξ u - u = (r - g u) / (deriv g u + ξ) := by
    simp [inexactNewtonStep_def, inexactNewtonGain_def, div_eq_inv_mul]
  rcases le_total 0 (r - g u) with he | he
  · have huu' : u ≤ u' := by
      rcases hstep with rfl | ⟨hsame, hlen, _⟩
      · rw [← sub_nonneg, hstep_sub]; exact div_nonneg he hd_pos.le
      · by_cases h0 : r - g u = 0
        · rw [h0, zero_div] at hstep_sub; rw [hstep_sub, abs_zero] at hlen
          linarith [abs_nonpos_iff.mp hlen]
        · rw [hstep_sub] at hsame
          linarith [nonneg_of_mul_nonneg_left hsame
            (div_pos (lt_of_le_of_ne he (Ne.symm h0)) hd_pos)]
    have huc : u ≤ c := hbet.elim (fun h ↦ h.1) (fun h ↦ huu'.trans h.1)
    rw [show asymNorm w (r - g u) = w * (r - g u) from max_eq_left (by nlinarith)]
    rcases le_total 0 (r - g u') with he' | he'
    · rw [show asymNorm w (r - g u') = w * (r - g u') from max_eq_left (by nlinarith)]
      rcases hstep with rfl | ⟨_, hlen, hopp⟩
      · have hres : r - g (inexactNewtonStep g r ξ u) =
            (1 - deriv g c / (deriv g u + ξ)) * (r - g u) := by
          rw [hstep_sub] at hmvt
          have : g (inexactNewtonStep g r ξ u) =
              g u + deriv g c / (deriv g u + ξ) * (r - g u) := by
            rw [div_eq_mul_inv] at hmvt ⊢; linarith
          rw [this]; ring
        rw [hres]
        nlinarith [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hstay_pos c hc huc) he) hw.le]
      · have hzero : r - g u' = 0 := by
          by_cases h0 : r - g u = 0
          · rw [h0, zero_div] at hstep_sub; rw [hstep_sub, abs_zero] at hlen
            have : u' = u := by linarith [abs_nonpos_iff.mp hlen]
            rw [this, h0]
          · linarith [nonpos_of_mul_nonpos_left hopp (lt_of_le_of_ne he (Ne.symm h0))]
        rw [hzero, mul_zero]; exact mul_nonneg hq0 (mul_nonneg hw.le he)
    · rw [show asymNorm w (r - g u') = -(r - g u') from max_eq_right (by nlinarith)]
      have hdu'_le : u' - u ≤ (r - g u) / (deriv g u + ξ) := by
        rcases hstep with rfl | ⟨_, hlen, _⟩
        · rw [hstep_sub]
        · rwa [abs_of_nonneg (sub_nonneg.mpr huu'), hstep_sub,
            abs_of_nonneg (div_nonneg he hd_pos.le)] at hlen
      have hgu : g u' - g u ≤ (M / (deriv g u + ξ)) * (r - g u) := by
        rw [hmvt]
        calc deriv g c * (u' - u) ≤ deriv g c * ((r - g u) / (deriv g u + ξ)) :=
                mul_le_mul_of_nonneg_left hdu'_le hdc_pos.le
          _ = (deriv g c / (deriv g u + ξ)) * (r - g u) := by ring
          _ ≤ (M / (deriv g u + ξ)) * (r - g u) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdc_hi hd_pos.le) he
      nlinarith
  · have hu'u : u' ≤ u := by
      rcases hstep with rfl | ⟨hsame, hlen, _⟩
      · rw [← sub_nonpos, hstep_sub]; exact div_nonpos_of_nonpos_of_nonneg he hd_pos.le
      · by_cases h0 : r - g u = 0
        · rw [h0, zero_div] at hstep_sub; rw [hstep_sub, abs_zero] at hlen
          linarith [abs_nonpos_iff.mp hlen]
        · rw [hstep_sub] at hsame
          linarith [nonpos_of_mul_nonneg_left hsame
            (div_neg_of_neg_of_pos (lt_of_le_of_ne he h0) hd_pos)]
    have hcu : c ≤ u := hbet.elim (fun h ↦ h.2.trans hu'u) (fun h ↦ h.2)
    rw [show asymNorm w (r - g u) = -(r - g u) from max_eq_right (by nlinarith)]
    rcases le_total 0 (r - g u') with he' | he'
    · rw [show asymNorm w (r - g u') = w * (r - g u') from max_eq_left (by nlinarith)]
      have hdu'_le : u - u' ≤ -(r - g u) / (deriv g u + ξ) := by
        rcases hstep with rfl | ⟨_, hlen, _⟩
        · rw [show u - inexactNewtonStep g r ξ u = -(inexactNewtonStep g r ξ u - u) by ring,
            hstep_sub, neg_div]
        · rw [abs_of_nonpos (sub_nonpos.mpr hu'u), hstep_sub,
            abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg he hd_pos.le)] at hlen
          rw [neg_div]; linarith
      have hgu : g u - g u' ≤ (deriv g c / (deriv g u + ξ)) * (-(r - g u)) := by
        rw [show g u - g u' = deriv g c * (u - u') by linarith]
        calc deriv g c * (u - u') ≤ deriv g c * (-(r - g u) / (deriv g u + ξ)) :=
                mul_le_mul_of_nonneg_left hdu'_le hdc_pos.le
          _ = (deriv g c / (deriv g u + ξ)) * (-(r - g u)) := by ring
      nlinarith [hov_neg c hc hcu]
    · rw [show asymNorm w (r - g u') = -(r - g u') from max_eq_right (by nlinarith)]
      rcases hstep with rfl | ⟨_, hlen, hopp⟩
      · have hres : -(r - g (inexactNewtonStep g r ξ u)) =
            (1 - deriv g c / (deriv g u + ξ)) * (-(r - g u)) := by
          rw [hstep_sub] at hmvt
          have : g (inexactNewtonStep g r ξ u) =
              g u + deriv g c / (deriv g u + ξ) * (r - g u) := by
            rw [div_eq_mul_inv] at hmvt ⊢; linarith
          rw [this]; ring
        rw [hres]; exact mul_le_mul_of_nonneg_right (hstay_neg c hc hcu) (neg_nonneg.mpr he)
      · have hzero : r - g u' = 0 := by
          by_cases h0 : r - g u = 0
          · rw [h0, zero_div] at hstep_sub; rw [hstep_sub, abs_zero] at hlen
            have : u' = u := by linarith [abs_nonpos_iff.mp hlen]
            rw [this, h0]
          · linarith [nonneg_of_mul_nonpos_left hopp (lt_of_le_of_ne he h0)]
        rw [hzero, neg_zero]; exact mul_nonneg hq0 (neg_nonneg.mpr he)

private lemma convex_reflect_data {g : ℝ → ℝ} {s : Set ℝ} {m M r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hconv : ConvexOn ℝ s g) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hneg : HasUniformPosDerivBounds (-g) s m M) (hu : u ∈ s)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    let h : ℝ → ℝ := fun y ↦ g (-y); let s' : Set ℝ := Neg.neg '' s
    Convex ℝ s' ∧ ConvexOn ℝ s' h ∧ (∀ z ∈ s', DifferentiableAt ℝ h z) ∧
      (∀ y ∈ s', deriv h y = -deriv g (-y)) ∧ HasUniformPosDerivBounds h s' m M ∧
      (-u' = inexactNewtonStep h r (-ξ) (-u) ∨
        (0 ≤ (-u' - -u) * (inexactNewtonStep h r (-ξ) (-u) - -u) ∧
          |-u' - -u| ≤ |inexactNewtonStep h r (-ξ) (-u) - -u| ∧
          (r - h (-u')) * (r - h (-u)) ≤ 0)) := by
  intro h s'
  have hs' : Convex ℝ s' := hs.linear_image (-LinearMap.id)
  have hconv' : ConvexOn ℝ s' h := ⟨hs', by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    simpa [h, smul_eq_mul, neg_add_rev, mul_neg, add_comm] using hconv.2 hx hy ha hb hab⟩
  have hdiff' : ∀ z ∈ s', DifferentiableAt ℝ h z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (by simpa using hdiff x hx : DifferentiableAt ℝ g (- -x)).comp (-x)
      differentiableAt_id.neg
  have hderiv' : ∀ y ∈ s', deriv h y = -deriv g (-y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hc : HasDerivAt (fun z ↦ g (-z)) (deriv g (- -x) * (-1)) (-x) :=
      (by simpa using (hdiff x hx).hasDerivAt : HasDerivAt g (deriv g (- -x)) (- -x)).comp (-x)
        (hasDerivAt_id (-x)).neg
    simpa [h] using hc.deriv
  have hpos' : HasUniformPosDerivBounds h s' m M := by
    rintro y ⟨x, hx, rfl⟩; rw [hderiv' _ ⟨x, hx, rfl⟩]; simpa [deriv.neg] using hneg x hx
  refine ⟨hs', hconv', hdiff', hderiv', hpos', ?_⟩
  have hstep_h : inexactNewtonStep h r (-ξ) (-u) = -inexactNewtonStep g r ξ u := by
    simp only [inexactNewtonStep_def, inexactNewtonGain_def, h, hderiv' (-u) ⟨u, hu, rfl⟩,
      neg_neg]
    rw [show -deriv g u + -ξ = -(deriv g u + ξ) by ring, inv_neg]; ring
  rcases hstep with rfl | ⟨hsame, hlen, hopp⟩
  · exact Or.inl hstep_h.symm
  · right; rw [hstep_h]
    have h1 : -u' - -u = -(u' - u) := by ring
    have h2 : -inexactNewtonStep g r ξ u - -u = -(inexactNewtonStep g r ξ u - u) := by ring
    exact ⟨by rw [h1, h2, neg_mul_neg]; exact hsame,
      by rw [h1, h2, abs_neg, abs_neg]; exact hlen, by simpa [h] using hopp⟩

private lemma oneStep_convex_sharp_pos {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hconv : ConvexOn ℝ s g) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : HasUniformPosDerivBounds g s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m)
    (hu : u ∈ s) (hu' : u' ∈ s) (hξ : |ξ| ≤ α * deriv g u)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm (convexLyapunovWeight m M α) (r - g u') ≤
      convexInexactNewtonContractionFactor m M α *
        asymNorm (convexLyapunovWeight m M α) (r - g u) := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
  have ⟨hq0, _⟩ := convexInexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  have hq1 : 1 - m / ((1 + α) * M) ≤ convexInexactNewtonContractionFactor m M α := le_max_left _ _
  have hq2 : (M / ((1 - α) * m) - 1) / convexLyapunovWeight m M α ≤
      convexInexactNewtonContractionFactor m M α := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq3 : convexLyapunovWeight m M α * (α / (1 - α)) ≤
      convexInexactNewtonContractionFactor m M α := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd_lo : (1 - α) * m ≤ deriv g u + ξ := by nlinarith [(hpos u hu).1, (abs_le.mp hξ).1]
  have hd_hi : deriv g u + ξ ≤ (1 + α) * M := by nlinarith [(hpos u hu).2, (abs_le.mp hξ).2]
  have hd_pos : 0 < deriv g u + ξ := lt_of_lt_of_le (mul_pos h1α hm) hd_lo
  refine oneStep_convex_asymNorm hs hdiff hpos hm hu hu' hd_pos ?_ ?_ ?_ ?_ hw0 hq0 hstep
  · have : M / (deriv g u + ξ) - 1 ≤ M / ((1 - α) * m) - 1 := by
      linarith [div_le_div_of_nonneg_left hM.le (mul_pos h1α hm) hd_lo]
    linarith [(div_le_iff₀ hw0).mp hq2]
  · intro c hc hcu
    have hdc := hconv.monotoneOn_deriv hdiff hc hu hcu
    have hrat : deriv g c / (deriv g u + ξ) ≤ 1 / (1 - α) := by
      rw [div_le_div_iff₀ hd_pos h1α]; nlinarith [(abs_le.mp hξ).1]
    have : 1 / (1 - α) - 1 = α / (1 - α) := by field_simp [h1α.ne']; ring
    nlinarith
  · intro c hc huc
    have hdc := hconv.monotoneOn_deriv hdiff hu hc huc
    have hrat : 1 / (1 + α) ≤ deriv g c / (deriv g u + ξ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 + α) hd_pos]; nlinarith [(abs_le.mp hξ).2]
    have : m / ((1 + α) * M) ≤ 1 / (1 + α) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hM) (by linarith)]; nlinarith
    linarith
  · intro c hc _
    linarith [div_le_div₀ (lt_of_lt_of_le hm (hpos c hc).1).le (hpos c hc).1 hd_pos hd_hi]

private lemma oneStep_convex_sharp {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hconv : ConvexOn ℝ s g) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m)
    (hu : u ∈ s) (hu' : u' ∈ s) (hξ : |ξ| ≤ α * |deriv g u|)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm (convexLyapunovWeight m M α) (r - g u') ≤
      convexInexactNewtonContractionFactor m M α *
        asymNorm (convexLyapunovWeight m M α) (r - g u) := by
  rcases deriv_const_sign_on_convex hs hdiff hmag hm with hpos | hneg
  · rw [abs_of_pos (lt_of_lt_of_le hm (hpos u hu).1)] at hξ
    exact oneStep_convex_sharp_pos hs hconv hdiff hpos hm hmM hα0 hα1 hcond hu hu' hξ hstep
  · obtain ⟨hs', hconv', hdiff', hderiv', hpos', hstep'⟩ :=
      convex_reflect_data hs hconv hdiff hneg hu hstep
    have hdu : deriv g u < 0 := by have := (hneg u hu).1; rw [deriv.neg] at this; linarith
    have hξ' : |-ξ| ≤ α * deriv (fun y ↦ g (-y)) (-u) := by
      rw [abs_neg, hderiv' (-u) ⟨u, hu, rfl⟩, neg_neg]; rwa [abs_of_neg hdu] at hξ
    simpa using oneStep_convex_sharp_pos hs' hconv' hdiff' hpos' hm hmM hα0 hα1 hcond
      ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ hξ' hstep'

/-- Single-step weighted Lyapunov contraction for convex (`sgn = 1`) or concave (`sgn = -1`)
plants under the sharp two-sided threshold $\alpha M < (1 - \alpha) m$. -/
theorem oneStep_convex_signed {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' sgn : ℝ}
    (hs : Convex ℝ s) (hcurv : sgn = 1 ∧ ConvexOn ℝ s g ∨ sgn = -1 ∧ ConcaveOn ℝ s g)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m)
    (hu : u ∈ s) (hu' : u' ∈ s) (hξ : |ξ| ≤ α * |deriv g u|)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm (convexLyapunovWeight m M α) (sgn * (r - g u')) ≤
      convexInexactNewtonContractionFactor m M α *
        asymNorm (convexLyapunovWeight m M α) (sgn * (r - g u)) := by
  rcases hcurv with ⟨rfl, hconv⟩ | ⟨rfl, hconc⟩
  · simpa using oneStep_convex_sharp hs hconv hdiff hmag hm hmM hα0 hα1 hcond hu hu' hξ hstep
  · simp only [neg_one_mul]
    have hmag' : HasUniformDerivMagBounds (-g) s m M := fun x hx ↦ by
      simpa [deriv.neg] using hmag x hx
    have hres := oneStep_convex_sharp hs hconc.neg (fun z hz ↦ (hdiff z hz).neg) hmag'
      hm hmM hα0 hα1 hcond hu hu' (by simpa [deriv.neg] using hξ) (step_condition_neg hstep)
    rw [Pi.neg_apply, Pi.neg_apply, show -r - -g u' = -(r - g u') by ring,
      show -r - -g u = -(r - g u) by ring] at hres
    exact hres

private lemma oneStep_convex_oneSided_pos {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' : ℝ}
    (hs : Convex ℝ s) (hconv : ConvexOn ℝ s g) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hpos : HasUniformPosDerivBounds g s m M) (hm : 0 < m) (hmM : m ≤ M) (hα0 : 0 ≤ α)
    (hu : u ∈ s) (hu' : u' ∈ s) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ α * deriv g u)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm (M / m) (r - g u') ≤
      oneSidedConvexContractionFactor m M α * asymNorm (M / m) (r - g u) := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have ⟨hq0, _⟩ := oneSidedConvexContractionFactor_mem_Ico hm hmM hα0
  have hd_lo : m ≤ deriv g u + ξ := by linarith [(hpos u hu).1]
  have hd_hi : deriv g u + ξ ≤ (1 + α) * M := by nlinarith [(hpos u hu).2]
  have hd_pos : 0 < deriv g u + ξ := lt_of_lt_of_le hm hd_lo
  refine oneStep_convex_asymNorm hs hdiff hpos hm hu hu' hd_pos ?_ ?_ ?_ ?_
    (div_pos hM hm) hq0 hstep
  · have h1 : M / (deriv g u + ξ) - 1 ≤ M / m - 1 := by
      linarith [div_le_div_of_nonneg_left hM.le hm hd_lo]
    have h2 : M / m - 1 ≤ (1 - m / ((1 + α) * M)) * (M / m) := by
      have : (1 - m / ((1 + α) * M)) * (M / m) = M / m - 1 / (1 + α) := by
        field_simp [hm.ne', hM.ne', (by linarith : (1 + α) ≠ 0)]
      rw [this]; linarith [show 1 / (1 + α) ≤ 1 by rw [div_le_one (by linarith)]; linarith]
    exact le_trans h1 (by simpa [oneSidedConvexContractionFactor_def] using h2)
  · intro c hc hcu
    have hdc := hconv.monotoneOn_deriv hdiff hc hu hcu
    have hrat : deriv g c / (deriv g u + ξ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos hM hm).le) hq0
  · intro c hc huc
    have hdc := hconv.monotoneOn_deriv hdiff hu hc huc
    have hrat : 1 / (1 + α) ≤ deriv g c / (deriv g u + ξ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 + α) hd_pos]; nlinarith
    have : m / ((1 + α) * M) ≤ 1 / (1 + α) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hM) (by linarith)]; nlinarith
    rw [oneSidedConvexContractionFactor_def]; linarith
  · intro c hc _
    have hratio := div_le_div₀ (lt_of_lt_of_le hm (hpos c hc).1).le (hpos c hc).1 hd_pos hd_hi
    rw [oneSidedConvexContractionFactor_def]; linarith

/-- Single-step weighted Lyapunov contraction for convex (`sgn = 1`) or concave (`sgn = -1`)
plants under one-sided damping $0 \le \xi g'(u)$ and $|\xi| \le \alpha |g'(u)|$. -/
theorem oneStep_convex_oneSided_signed {g : ℝ → ℝ} {s : Set ℝ} {m M α r ξ u u' sgn : ℝ}
    (hs : Convex ℝ s) (hcurv : sgn = 1 ∧ ConvexOn ℝ s g ∨ sgn = -1 ∧ ConcaveOn ℝ s g)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hmM : m ≤ M) (hα0 : 0 ≤ α)
    (hu : u ∈ s) (hu' : u' ∈ s) (hdamp : 0 ≤ ξ * deriv g u) (hξ : |ξ| ≤ α * |deriv g u|)
    (hstep : u' = inexactNewtonStep g r ξ u ∨
      (0 ≤ (u' - u) * (inexactNewtonStep g r ξ u - u) ∧
        |u' - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g u') * (r - g u) ≤ 0)) :
    asymNorm (M / m) (sgn * (r - g u')) ≤
      oneSidedConvexContractionFactor m M α * asymNorm (M / m) (sgn * (r - g u)) := by
  have hconv_case : ∀ {f : ℝ → ℝ} {rf ξf : ℝ}, ConvexOn ℝ s f →
      (∀ z ∈ s, DifferentiableAt ℝ f z) → HasUniformDerivMagBounds f s m M →
      0 ≤ ξf * deriv f u → |ξf| ≤ α * |deriv f u| →
      (u' = inexactNewtonStep f rf ξf u ∨
        (0 ≤ (u' - u) * (inexactNewtonStep f rf ξf u - u) ∧
          |u' - u| ≤ |inexactNewtonStep f rf ξf u - u| ∧ (rf - f u') * (rf - f u) ≤ 0)) →
      asymNorm (M / m) (rf - f u') ≤
        oneSidedConvexContractionFactor m M α * asymNorm (M / m) (rf - f u) := by
    intro f rf ξf hcf hdf hmf hdmp hξf hst
    rcases deriv_const_sign_on_convex hs hdf hmf hm with hpos | hneg
    · have hdu : 0 < deriv f u := lt_of_lt_of_le hm (hpos u hu).1
      have hξ0 : 0 ≤ ξf := nonneg_of_mul_nonneg_left hdmp hdu
      rw [abs_of_nonneg hξ0, abs_of_pos hdu] at hξf
      exact oneStep_convex_oneSided_pos hs hcf hdf hpos hm hmM hα0 hu hu' hξ0 hξf hst
    · obtain ⟨hs', hconv', hdiff', hderiv', hpos', hstep'⟩ :=
        convex_reflect_data hs hcf hdf hneg hu hst
      have hdu : deriv f u < 0 := by have := (hneg u hu).1; rw [deriv.neg] at this; linarith
      have hξ0 : 0 ≤ -ξf := by linarith [nonpos_of_mul_nonneg_left hdmp hdu]
      have hξ' : -ξf ≤ α * deriv (fun y ↦ f (-y)) (-u) := by
        rw [hderiv' (-u) ⟨u, hu, rfl⟩, neg_neg]; rw [abs_of_neg hdu] at hξf
        linarith [(abs_le.mp hξf).1]
      simpa using oneStep_convex_oneSided_pos hs' hconv' hdiff' hpos' hm hmM hα0
        ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ hξ0 hξ' hstep'
  rcases hcurv with ⟨rfl, hconv⟩ | ⟨rfl, hconc⟩
  · simpa using hconv_case hconv hdiff hmag hdamp hξ hstep
  · simp only [neg_one_mul]
    have hres := hconv_case (rf := -r) (ξf := -ξ) hconc.neg (fun z hz ↦ (hdiff z hz).neg)
      (fun x hx ↦ by simpa [deriv.neg] using hmag x hx)
      (by rw [deriv.neg, neg_mul_neg]; exact hdamp) (by simpa [deriv.neg] using hξ)
      (step_condition_neg hstep)
    rw [Pi.neg_apply, Pi.neg_apply, show -r - -g u' = -(r - g u') by ring,
      show -r - -g u = -(r - g u) by ring] at hres
    exact hres

/-- Clamping an overshooting inexact Newton step to a boundary point `bdry ∈ s` between the root
and the raw step produces a shortened, sign-flipping step. -/
theorem clamp_boundary_prop {s : Set ℝ} {m M α r ξ u bdry : ℝ} {g : ℝ → ℝ}
    (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m) (hα1 : α < 1)
    (hu : u ∈ s) (hbdry : bdry ∈ s) (hξ : |ξ| ≤ α * |deriv g u|)
    (hov : (bdry ≤ u ∧ inexactNewtonStep g r ξ u < bdry ∧ ∃ ustar ∈ s, g ustar = r ∧ bdry ≤ ustar) ∨
      (u ≤ bdry ∧ bdry < inexactNewtonStep g r ξ u ∧ ∃ ustar ∈ s, g ustar = r ∧ ustar ≤ bdry)) :
    0 ≤ (bdry - u) * (inexactNewtonStep g r ξ u - u) ∧
      |bdry - u| ≤ |inexactNewtonStep g r ξ u - u| ∧ (r - g bdry) * (r - g u) ≤ 0 := by
  have hstep_sub : inexactNewtonStep g r ξ u - u = (r - g u) / (deriv g u + ξ) := by
    simp [inexactNewtonStep_def, inexactNewtonGain_def, div_eq_inv_mul]
  have hsign : 0 < (deriv g u + ξ) * deriv g u := by
    have hdu0 : deriv g u ≠ 0 := fun hz ↦ by
      have := (hmag u hu).1; rw [hz, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne hdu0 with hn | hp
    · rw [abs_of_neg hn] at hξ; exact mul_pos_of_neg_of_neg (by nlinarith [(abs_le.mp hξ).2]) hn
    · rw [abs_of_pos hp] at hξ; exact mul_pos (by nlinarith [(abs_le.mp hξ).1]) hp
  rcases hov with ⟨hbu, hlt, ustar, hustar, hroot, hle_star⟩ |
      ⟨hub, hlt, ustar, hustar, hroot, hstar_le⟩
  · refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
      by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith, ?_⟩
    have hstep_neg : (r - g u) / (deriv g u + ξ) < 0 := by linarith
    rcases deriv_const_sign_on_convex hs hdiff hmag hm with hpos | hneg
    · have hmono := monotoneOn_of_deriv_nonneg hs
        (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (interior_subset hz)).differentiableWithinAt)
        (fun z hz ↦ (lt_of_lt_of_le hm (hpos z (interior_subset hz)).1).le)
      have hgb : g bdry ≤ r := hroot ▸ hmono hbdry hustar hle_star
      have hd_pos := pos_of_mul_pos_left hsign (lt_of_lt_of_le hm (hpos u hu).1).le
      have he_neg : r - g u < 0 := by
        have := mul_neg_of_neg_of_pos hstep_neg hd_pos; rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) he_neg.le
    · have hanti := antitoneOn_of_deriv_nonpos hs
        (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (interior_subset hz)).differentiableWithinAt)
        (fun z hz ↦ by have := (hneg z (interior_subset hz)).1; rw [deriv.neg] at this; linarith)
      have hgb : r ≤ g bdry := hroot ▸ hanti hbdry hustar hle_star
      have hdu_neg : deriv g u < 0 := by have := (hneg u hu).1; rw [deriv.neg] at this; linarith
      have hd_neg := neg_of_mul_pos_left hsign hdu_neg.le
      have he_pos : 0 < r - g u := by
        have := mul_pos_of_neg_of_neg hstep_neg hd_neg; rwa [div_mul_cancel₀ _ hd_neg.ne] at this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) he_pos.le
  · refine ⟨mul_nonneg (by linarith) (by linarith),
      by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith, ?_⟩
    have hstep_pos : 0 < (r - g u) / (deriv g u + ξ) := by linarith
    rcases deriv_const_sign_on_convex hs hdiff hmag hm with hpos | hneg
    · have hmono := monotoneOn_of_deriv_nonneg hs
        (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (interior_subset hz)).differentiableWithinAt)
        (fun z hz ↦ (lt_of_lt_of_le hm (hpos z (interior_subset hz)).1).le)
      have hgb : r ≤ g bdry := hroot ▸ hmono hustar hbdry hstar_le
      have hd_pos := pos_of_mul_pos_left hsign (lt_of_lt_of_le hm (hpos u hu).1).le
      have he_pos : 0 < r - g u := by
        have := mul_pos hstep_pos hd_pos; rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) he_pos.le
    · have hanti := antitoneOn_of_deriv_nonpos hs
        (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (interior_subset hz)).differentiableWithinAt)
        (fun z hz ↦ by have := (hneg z (interior_subset hz)).1; rw [deriv.neg] at this; linarith)
      have hgb : g bdry ≤ r := hroot ▸ hanti hustar hbdry hstar_le
      have hdu_neg : deriv g u < 0 := by have := (hneg u hu).1; rw [deriv.neg] at this; linarith
      have hd_neg := neg_of_mul_pos_left hsign hdu_neg.le
      have he_neg : r - g u < 0 := by
        have := mul_neg_of_pos_of_neg hstep_pos hd_neg; rwa [div_mul_cancel₀ _ hd_neg.ne] at this
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) he_neg.le

/-- Guarded `Filter.limsup` bound $B / (1 - q)$ for a nonnegative contractive affine recurrence
$x_{n+1} \le q x_n + B$. -/
theorem limsup_le_of_linear_recurrence {x : ℕ → ℝ} {q B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B) (hx0 : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 1) ≤ q * x n + B) :
    IsBoundedUnder (· ≤ ·) atTop x ∧ IsCoboundedUnder (· ≤ ·) atTop x ∧
      limsup x atTop ≤ B / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hind : ∀ n, x n ≤ q ^ n * x 0 + B / (1 - q) := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; exact div_nonneg hB h1q.le
    | succ n ih =>
      have h3 : q * (q ^ n * x 0 + B / (1 - q)) + B = q ^ (n + 1) * x 0 + B / (1 - q) := by
        field_simp [h1q.ne']; ring
      linarith [hrec n, mul_le_mul_of_nonneg_left ih hq0]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop x := isBoundedUnder_of
    ⟨x 0 + B / (1 - q), fun n ↦ by
      linarith [hind n, mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hq0 hq1.le) (hx0 0)]⟩
  have htop : Tendsto (fun n ↦ q ^ n * x 0 + B / (1 - q)) atTop (𝓝 (0 * x 0 + B / (1 - q))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (x 0)).add_const _
  rw [zero_mul, zero_add] at htop
  have hle := limsup_le_limsup (Eventually.of_forall hind)
    (isCoboundedUnder_le_of_le atTop (fun n ↦ hx0 n)) htop.isBoundedUnder_le
  exact ⟨hbdd, isCoboundedUnder_le_of_le atTop (fun n ↦ hx0 n), by rwa [htop.limsup_eq] at hle⟩

/-- Guarded `Filter.limsup` bound $B / (1 - q)$ for a nonnegative clamped recurrence
$x_{n+1} \le \max(q x_n, x_n - c) + B$ with $0 \le B < c$. -/
theorem limsup_le_of_clamped_recurrence {x : ℕ → ℝ} {q c B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 < c) (hB0 : 0 ≤ B) (hBc : B < c)
    (hx0 : ∀ n, 0 ≤ x n) (hrec : ∀ n, x (n + 1) ≤ max (q * x n) (x n - c) + B) :
    IsBoundedUnder (· ≤ ·) atTop x ∧ IsCoboundedUnder (· ≤ ·) atTop x ∧
      limsup x atTop ≤ B / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set M₀ := c / (1 - q)
  have hN : ∃ N, x N ≤ M₀ := by
    by_contra hall; push Not at hall
    have hdrop : ∀ n, x n ≤ x 0 - n * (c - B) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hgt := hall n
        have hmax : max (q * x n) (x n - c) = x n - c := max_eq_right <| by
          have : c < (1 - q) * x n := by rwa [div_lt_iff₀ h1q, mul_comm] at hgt
          linarith
        have h1 := hrec n; rw [hmax] at h1; push_cast; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((x 0) / (c - B))
    linarith [hdrop n, hx0 n, (div_lt_iff₀ (sub_pos.mpr hBc)).mp hn]
  obtain ⟨N, hNM⟩ := hN
  have hinv : ∀ k, x (N + k) ≤ M₀ ∧ x (N + k + 1) ≤ q * x (N + k) + B := fun k ↦ by
    induction k with
    | zero =>
      simp only [add_zero]
      have hmax : max (q * x N) (x N - c) = q * x N := max_eq_left <| by
        have : (1 - q) * x N ≤ c := by rwa [le_div_iff₀ h1q, mul_comm] at hNM
        linarith
      exact ⟨hNM, by simpa [hmax] using hrec N⟩
    | succ k ih =>
      have hle : x (N + (k + 1)) ≤ M₀ := by
        have h1 : x (N + k + 1) ≤ q * M₀ + B := by
          linarith [ih.2, mul_le_mul_of_nonneg_left ih.1 hq0]
        have h2 : q * M₀ + B ≤ M₀ := by
          have : c / (1 - q) - q * (c / (1 - q)) = c := by field_simp [h1q.ne']
          change q * (c / (1 - q)) + B ≤ c / (1 - q); linarith
        simpa [add_assoc] using h1.trans h2
      have hmax : max (q * x (N + (k + 1))) (x (N + (k + 1)) - c) = q * x (N + (k + 1)) :=
        max_eq_left <| by
          have : (1 - q) * x (N + (k + 1)) ≤ c := by rwa [le_div_iff₀ h1q, mul_comm] at hle
          linarith
      exact ⟨hle, by have hstep := hrec (N + (k + 1)); rwa [hmax] at hstep⟩
  obtain ⟨_, _, hlim_s⟩ := limsup_le_of_linear_recurrence hq0 hq1 hB0
    (fun k ↦ hx0 (N + k)) (fun k ↦ by simpa [add_assoc] using (hinv k).2)
  have hshift_eq : limsup (fun k ↦ x (N + k)) atTop = limsup x atTop := by
    simpa [add_comm] using limsup_nat_add x N
  have hbdd : IsBoundedUnder (· ≤ ·) atTop x := ⟨M₀, eventually_map.mpr (eventually_atTop.mpr
    ⟨N, fun n hn ↦ by simpa [Nat.add_sub_of_le hn] using (hinv (n - N)).1⟩)⟩
  exact ⟨hbdd, isCoboundedUnder_le_of_le atTop (fun n ↦ hx0 n), by rwa [← hshift_eq]⟩

/-- Zero residual `Filter.limsup` implies iterate and output convergence under uniform derivative
magnitude bounds on a convex set `s`. -/
theorem tendsto_of_limsup_zero_residual {g : ℝ → ℝ} {s : Set ℝ} {m M r ustar : ℝ}
    {u : ℕ → ℝ} (hs : Convex ℝ s) (hdiff : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g s m M) (hm : 0 < m)
    (hustar : ustar ∈ s) (hroot : g ustar = r) (hu : ∀ n, u n ∈ s)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g (u n)|))
    (hlim : limsup (fun n ↦ |r - g (u n)|) atTop ≤ 0) :
    Tendsto u atTop (𝓝 ustar) ∧ Tendsto (fun n ↦ g (u n)) atTop (𝓝 r) := by
  have hinf : 0 ≤ liminf (fun n ↦ |r - g (u n)|) atTop :=
    le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hres : Tendsto (fun n ↦ |r - g (u n)|) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le hinf hlim hbdd (isBoundedUnder_of ⟨0, fun _ ↦ abs_nonneg _⟩)
  refine ⟨?_, by rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [abs_sub_comm] using hres⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hres.div_const m)
  rw [Real.norm_eq_abs, le_div_iff₀ hm, mul_comm]
  simpa [hroot, abs_sub_comm] using
    (abs_sub_bounds_of_hasUniformDerivMagBounds hs hdiff hmag hustar (hu n)).1

end LyapunovAndStepLemmas

/-! ### 4. Predicate non-vacuity witnesses -/

section Witnesses

/-- Positive and negative witnesses for
`PaperLib.Optimization.InexactNewton.HasUniformDerivMagBounds`. -/
private theorem exists_hasUniformDerivMagBounds_and_not :
    (∃ g : ℝ → ℝ, HasUniformDerivMagBounds g univ 1 3) ∧
      ∃ h : ℝ → ℝ, ¬ HasUniformDerivMagBounds h univ 1 3 := by
  refine ⟨⟨fun x ↦ 2 * x, fun x _ ↦ ?_⟩, ⟨fun _ ↦ 0, fun H ↦ ?_⟩⟩
  · have hd : deriv (fun z : ℝ ↦ 2 * z) x = 2 :=
      ((hasDerivAt_id x).const_mul 2).deriv.trans (mul_one 2)
    rw [hd]; norm_num
  · have h0 := (H 0 trivial).1
    rw [deriv_const] at h0; norm_num at h0

/-- Positive and negative witnesses for
`PaperLib.Optimization.InexactNewton.HasBoundedRelDerivError`. -/
private theorem exists_hasBoundedRelDerivError_and_not :
    (∃ ξ : ℕ → ℝ, HasBoundedRelDerivError id ξ (fun n ↦ (n : ℝ)) (1 / 2)) ∧
      ∃ ζ : ℕ → ℝ, ¬ HasBoundedRelDerivError id ζ (fun n ↦ (n : ℝ)) (1 / 2) :=
  ⟨⟨fun _ ↦ 1 / 4, (hasBoundedRelDerivError_iff _ _ _ _).mpr fun _ ↦ by
      rw [deriv_id, abs_one, mul_one]; norm_num⟩,
    ⟨fun _ ↦ 1, fun H ↦ by
      have h0 := (hasBoundedRelDerivError_iff _ _ _ _).mp H 0
      rw [deriv_id, abs_one, mul_one] at h0
      norm_num at h0⟩⟩

end Witnesses

end PaperLib.Optimization.InexactNewton
