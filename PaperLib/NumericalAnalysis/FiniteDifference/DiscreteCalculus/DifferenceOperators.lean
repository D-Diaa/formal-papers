module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mesh-Stepped Finite Difference Operators and Discrete Calculus

Foundational finite-difference calculus on uniform one-dimensional and `d`-dimensional grids,
covering mesh-stepped forward, backward, central, and second-order difference operators, the
discrete Laplacian, discrete Green / summation-by-parts identities, discrete `L^∞` Sobolev and
Poincaré inequalities, discrete minimum, maximum, and comparison principles in one and arbitrary
dimensions, sharp `O(h)` and `O(h²)` Taylor consistency error bounds, and sharpness witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `DiscreteCalculus.stepFwdDiff`, `DiscreteCalculus.stepBwdDiff`,
  `DiscreteCalculus.stepCentralDiff`, `DiscreteCalculus.stepSecondDiff`: mesh-stepped 1D
  forward, backward, central, and second-order difference operators over any field `𝕜`.
* `DiscreteCalculus.stepFwdDiffCoord`, `DiscreteCalculus.stepBwdDiffCoord`,
  `DiscreteCalculus.stepCentralDiffCoord`, `DiscreteCalculus.stepSecondDiffCoord`,
  `DiscreteCalculus.stepLaplacian`: coordinate difference operators and discrete Laplacian on
  `Fin d → 𝕜`.
* `DiscreteCalculus.gridFwdDiff`, `DiscreteCalculus.gridSecondDiff`: 1D integer-indexed grid
  difference operators, sampled-grid bridges, and discrete Green identities
  (`DiscreteCalculus.discreteGreen_1d`, `DiscreteCalculus.discreteGreen_1d_weighted`,
  `DiscreteCalculus.discreteGreen_1d_dirichlet`, `DiscreteCalculus.discreteGreen_second_1d`,
  `DiscreteCalculus.discreteEnergy_nonneg`).
* `DiscreteCalculus.discreteSobolev_pointwise_1d`, `DiscreteCalculus.discreteSobolev_linfty_1d`,
  `DiscreteCalculus.discretePoincare_1d`, `DiscreteCalculus.discretePoincare_1d_domain`,
  `DiscreteCalculus.discretePoincare_1d_laplacian`: discrete `L^∞` Sobolev and Poincaré
  inequalities on 1D Dirichlet grids.
* `DiscreteCalculus.discreteMinPrinciple_1d`, `DiscreteCalculus.discreteMaxPrinciple_1d`,
  `DiscreteCalculus.discreteMaxPrinciple_1d_harmonic`, `DiscreteCalculus.discreteComparison_1d`,
  `DiscreteCalculus.gridLaplacian`, `DiscreteCalculus.discreteMinPrinciple_box`,
  `DiscreteCalculus.discreteMaxPrinciple_box`, `DiscreteCalculus.discreteComparison_box`:
  discrete minimum, maximum, and comparison principles in 1D and on `d`-dimensional boxes.
* `DiscreteCalculus.abs_stepFwdDiff_sub_deriv_le`,
  `DiscreteCalculus.abs_stepBwdDiff_sub_deriv_le`,
  `DiscreteCalculus.abs_stepCentralDiff_sub_deriv_le`,
  `DiscreteCalculus.abs_stepSecondDiff_sub_iteratedDeriv_two_le`: sharp quantitative Taylor
  consistency error bounds.
* `DiscreteCalculus.discretePoincare_1d_two_eq_witness`,
  `DiscreteCalculus.stepFwdDiff_quadratic_sharp_witness`,
  `DiscreteCalculus.stepCentralDiff_cubic_sharp_witness`,
  `DiscreteCalculus.stepSecondDiff_quartic_sharp_witness`,
  `DiscreteCalculus.discreteGreen_1d_witness`,
  `DiscreteCalculus.discreteMinPrinciple_box_witness`: sharpness and non-vacuity witnesses.
-/

public section

open Finset

namespace DiscreteCalculus

/-! ### Section 1: Mesh-Stepped 1D Difference Operators -/

section Step1D

variable {𝕜 : Type*} [Field 𝕜]

/-- Forward finite-difference quotient with step `h` at `x`: `(u (x + h) - u x) / h`. -/
def stepFwdDiff (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (u (x + h) - u x) / h

/-- Backward finite-difference quotient with step `h` at `x`: `(u x - u (x - h)) / h`. -/
def stepBwdDiff (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (u x - u (x - h)) / h

/-- Central finite-difference quotient with step `h` at `x`:
`(u (x + h) - u (x - h)) / (2 * h)`. -/
def stepCentralDiff (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (u (x + h) - u (x - h)) / (2 * h)

/-- Centered second-order finite-difference quotient with step `h` at `x`:
`(u (x + h) - 2 * u x + u (x - h)) / h ^ 2`. -/
def stepSecondDiff (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (u (x + h) - 2 * u x + u (x - h)) / h ^ 2

/-- Function-level defining formula for `stepFwdDiff`. -/
theorem stepFwdDiff_def (h : 𝕜) (u : 𝕜 → 𝕜) :
    stepFwdDiff h u = fun x ↦ (u (x + h) - u x) / h := by rfl

/-- Pointwise evaluation of `stepFwdDiff`. -/
@[simp, grind =]
theorem stepFwdDiff_apply (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepFwdDiff h u x = (u (x + h) - u x) / h := by rfl

/-- Function-level defining formula for `stepBwdDiff`. -/
theorem stepBwdDiff_def (h : 𝕜) (u : 𝕜 → 𝕜) :
    stepBwdDiff h u = fun x ↦ (u x - u (x - h)) / h := by rfl

/-- Pointwise evaluation of `stepBwdDiff`. -/
@[simp, grind =]
theorem stepBwdDiff_apply (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h u x = (u x - u (x - h)) / h := by rfl

/-- Function-level defining formula for `stepCentralDiff`. -/
theorem stepCentralDiff_def (h : 𝕜) (u : 𝕜 → 𝕜) :
    stepCentralDiff h u = fun x ↦ (u (x + h) - u (x - h)) / (2 * h) := by rfl

/-- Pointwise evaluation of `stepCentralDiff`. -/
@[simp, grind =]
theorem stepCentralDiff_apply (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h u x = (u (x + h) - u (x - h)) / (2 * h) := by rfl

/-- Function-level defining formula for `stepSecondDiff`. -/
theorem stepSecondDiff_def (h : 𝕜) (u : 𝕜 → 𝕜) :
    stepSecondDiff h u = fun x ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := by rfl

/-- Pointwise evaluation of `stepSecondDiff`. -/
@[simp, grind =]
theorem stepSecondDiff_apply (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h u x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := by rfl

/-- Forward difference vanishes on constant functions. -/
theorem stepFwdDiff_const (h c x : 𝕜) : stepFwdDiff h (fun _ ↦ c) x = 0 := by
  simp [stepFwdDiff_apply]

/-- Additivity of `stepFwdDiff`. -/
theorem stepFwdDiff_add (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepFwdDiff h (fun t ↦ u t + v t) x = stepFwdDiff h u x + stepFwdDiff h v x := by
  simp only [stepFwdDiff_apply]; rw [← add_div]; ring

/-- `stepFwdDiff` preserves subtraction. -/
theorem stepFwdDiff_sub (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepFwdDiff h (fun t ↦ u t - v t) x = stepFwdDiff h u x - stepFwdDiff h v x := by
  simp only [stepFwdDiff_apply]; rw [← sub_div]; ring

/-- `stepFwdDiff` commutes with negation. -/
theorem stepFwdDiff_neg (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepFwdDiff h (fun t ↦ -u t) x = -stepFwdDiff h u x := by
  simp only [stepFwdDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `stepFwdDiff` under constant multiplication. -/
theorem stepFwdDiff_const_mul (h c : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepFwdDiff h (fun t ↦ c * u t) x = c * stepFwdDiff h u x := by
  simp only [stepFwdDiff_apply]; rw [← mul_sub, mul_div_assoc]

/-- Backward difference vanishes on constant functions. -/
theorem stepBwdDiff_const (h c x : 𝕜) : stepBwdDiff h (fun _ ↦ c) x = 0 := by
  simp [stepBwdDiff_apply]

/-- Additivity of `stepBwdDiff`. -/
theorem stepBwdDiff_add (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h (fun t ↦ u t + v t) x = stepBwdDiff h u x + stepBwdDiff h v x := by
  simp only [stepBwdDiff_apply]; rw [← add_div]; ring

/-- `stepBwdDiff` preserves subtraction. -/
theorem stepBwdDiff_sub (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h (fun t ↦ u t - v t) x = stepBwdDiff h u x - stepBwdDiff h v x := by
  simp only [stepBwdDiff_apply]; rw [← sub_div]; ring

/-- `stepBwdDiff` commutes with negation. -/
theorem stepBwdDiff_neg (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h (fun t ↦ -u t) x = -stepBwdDiff h u x := by
  simp only [stepBwdDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `stepBwdDiff` under constant multiplication. -/
theorem stepBwdDiff_const_mul (h c : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h (fun t ↦ c * u t) x = c * stepBwdDiff h u x := by
  simp only [stepBwdDiff_apply]; rw [← mul_sub, mul_div_assoc]

/-- Central difference vanishes on constant functions. -/
theorem stepCentralDiff_const (h c x : 𝕜) : stepCentralDiff h (fun _ ↦ c) x = 0 := by
  simp [stepCentralDiff_apply]

/-- Additivity of `stepCentralDiff`. -/
theorem stepCentralDiff_add (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h (fun t ↦ u t + v t) x =
      stepCentralDiff h u x + stepCentralDiff h v x := by
  simp only [stepCentralDiff_apply]; rw [← add_div]; ring

/-- `stepCentralDiff` preserves subtraction. -/
theorem stepCentralDiff_sub (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h (fun t ↦ u t - v t) x =
      stepCentralDiff h u x - stepCentralDiff h v x := by
  simp only [stepCentralDiff_apply]; rw [← sub_div]; ring

/-- `stepCentralDiff` commutes with negation. -/
theorem stepCentralDiff_neg (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h (fun t ↦ -u t) x = -stepCentralDiff h u x := by
  simp only [stepCentralDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `stepCentralDiff` under constant multiplication. -/
theorem stepCentralDiff_const_mul (h c : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h (fun t ↦ c * u t) x = c * stepCentralDiff h u x := by
  simp only [stepCentralDiff_apply]; rw [← mul_sub, mul_div_assoc]

/-- Second difference vanishes on constant functions. -/
theorem stepSecondDiff_const (h c x : 𝕜) : stepSecondDiff h (fun _ ↦ c) x = 0 := by
  simp only [stepSecondDiff_apply]; rw [show c - 2 * c + c = 0 by ring, zero_div]

/-- Additivity of `stepSecondDiff`. -/
theorem stepSecondDiff_add (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h (fun t ↦ u t + v t) x =
      stepSecondDiff h u x + stepSecondDiff h v x := by
  simp only [stepSecondDiff_apply]; rw [← add_div]; ring

/-- `stepSecondDiff` preserves subtraction. -/
theorem stepSecondDiff_sub (h : 𝕜) (u v : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h (fun t ↦ u t - v t) x =
      stepSecondDiff h u x - stepSecondDiff h v x := by
  simp only [stepSecondDiff_apply]; rw [← sub_div]; ring

/-- `stepSecondDiff` commutes with negation. -/
theorem stepSecondDiff_neg (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h (fun t ↦ -u t) x = -stepSecondDiff h u x := by
  simp only [stepSecondDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `stepSecondDiff` under constant multiplication. -/
theorem stepSecondDiff_const_mul (h c : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h (fun t ↦ c * u t) x = c * stepSecondDiff h u x := by
  simp only [stepSecondDiff_apply]
  rw [show c * u (x + h) - 2 * (c * u x) + c * u (x - h) =
    c * (u (x + h) - 2 * u x + u (x - h)) by ring, mul_div_assoc]

/-- The central difference equals the average of the forward and backward differences. -/
theorem stepCentralDiff_eq_avg (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepCentralDiff h u x = (stepFwdDiff h u x + stepBwdDiff h u x) / 2 := by
  simp only [stepCentralDiff_apply, stepFwdDiff_apply, stepBwdDiff_apply]
  rw [← add_div, div_div, mul_comm h 2]; congr 1; ring

/-- The backward difference at `x` equals the forward difference at `x - h`. -/
theorem stepBwdDiff_eq_stepFwdDiff_sub (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepBwdDiff h u x = stepFwdDiff h u (x - h) := by
  simp [stepBwdDiff_apply, stepFwdDiff_apply]

/-- The centered second difference equals the backward difference of the forward difference. -/
theorem stepSecondDiff_eq_bwd_fwd (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h u x = stepBwdDiff h (stepFwdDiff h u) x := by
  simp only [stepSecondDiff_apply, stepBwdDiff_apply, stepFwdDiff_apply, sub_add_cancel]
  rw [← sub_div, div_div, ← sq]; congr 1; ring

/-- The centered second difference equals the forward difference of the backward difference. -/
theorem stepSecondDiff_eq_fwd_bwd (h : 𝕜) (u : 𝕜 → 𝕜) (x : 𝕜) :
    stepSecondDiff h u x = stepFwdDiff h (stepBwdDiff h u) x := by
  simp only [stepSecondDiff_apply, stepFwdDiff_apply, stepBwdDiff_apply, add_sub_cancel_right]
  rw [← sub_div, div_div, ← sq]; congr 1; ring

end Step1D

/-! ### Section 2: Mesh-Stepped `d`-Dimensional Grid Operators and Discrete Laplacian -/

section StepND

variable {d : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- Coordinate forward finite-difference quotient in direction `i` with step `h`. -/
def stepFwdDiffCoord (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) : 𝕜 :=
  (u (x + Pi.single i h) - u x) / h

/-- Coordinate backward finite-difference quotient in direction `i` with step `h`. -/
def stepBwdDiffCoord (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) : 𝕜 :=
  (u x - u (x - Pi.single i h)) / h

/-- Coordinate central finite-difference quotient in direction `i` with step `h`. -/
def stepCentralDiffCoord (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) : 𝕜 :=
  (u (x + Pi.single i h) - u (x - Pi.single i h)) / (2 * h)

/-- Coordinate centered second-order difference quotient in direction `i` with step `h`. -/
def stepSecondDiffCoord (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) : 𝕜 :=
  (u (x + Pi.single i h) - 2 * u x + u (x - Pi.single i h)) / h ^ 2

/-- Mesh-stepped discrete Laplacian on `Fin d → 𝕜` with uniform step `h`. -/
def stepLaplacian (h : 𝕜) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) : 𝕜 :=
  ∑ i : Fin d, stepSecondDiffCoord h i u x

/-- Function-level defining formula for `stepFwdDiffCoord`. -/
theorem stepFwdDiffCoord_def (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) :
    stepFwdDiffCoord h i u = fun x ↦ (u (x + Pi.single i h) - u x) / h := by rfl

/-- Pointwise evaluation of `stepFwdDiffCoord`. -/
@[simp, grind =]
theorem stepFwdDiffCoord_apply (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepFwdDiffCoord h i u x = (u (x + Pi.single i h) - u x) / h := by rfl

/-- Function-level defining formula for `stepBwdDiffCoord`. -/
theorem stepBwdDiffCoord_def (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) :
    stepBwdDiffCoord h i u = fun x ↦ (u x - u (x - Pi.single i h)) / h := by rfl

/-- Pointwise evaluation of `stepBwdDiffCoord`. -/
@[simp, grind =]
theorem stepBwdDiffCoord_apply (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepBwdDiffCoord h i u x = (u x - u (x - Pi.single i h)) / h := by rfl

/-- Function-level defining formula for `stepCentralDiffCoord`. -/
theorem stepCentralDiffCoord_def (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) :
    stepCentralDiffCoord h i u =
      fun x ↦ (u (x + Pi.single i h) - u (x - Pi.single i h)) / (2 * h) := by rfl

/-- Pointwise evaluation of `stepCentralDiffCoord`. -/
@[simp, grind =]
theorem stepCentralDiffCoord_apply (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i u x =
      (u (x + Pi.single i h) - u (x - Pi.single i h)) / (2 * h) := by rfl

/-- Function-level defining formula for `stepSecondDiffCoord`. -/
theorem stepSecondDiffCoord_def (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) :
    stepSecondDiffCoord h i u =
      fun x ↦ (u (x + Pi.single i h) - 2 * u x + u (x - Pi.single i h)) / h ^ 2 := by rfl

/-- Pointwise evaluation of `stepSecondDiffCoord`. -/
@[simp, grind =]
theorem stepSecondDiffCoord_apply (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i u x =
      (u (x + Pi.single i h) - 2 * u x + u (x - Pi.single i h)) / h ^ 2 := by rfl

/-- Function-level defining formula for `stepLaplacian`. -/
theorem stepLaplacian_def (h : 𝕜) (u : (Fin d → 𝕜) → 𝕜) :
    stepLaplacian h u = fun x ↦ ∑ i : Fin d, stepSecondDiffCoord h i u x := by rfl

/-- Pointwise evaluation of `stepLaplacian`. -/
@[simp, grind =]
theorem stepLaplacian_apply (h : 𝕜) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h u x = ∑ i : Fin d, stepSecondDiffCoord h i u x := by rfl

/-- `stepFwdDiffCoord` vanishes on constant functions. -/
theorem stepFwdDiffCoord_const (h c : 𝕜) (i : Fin d) (x : Fin d → 𝕜) :
    stepFwdDiffCoord h i (fun _ ↦ c) x = 0 := by simp [stepFwdDiffCoord_apply]

/-- Additivity of `stepFwdDiffCoord`. -/
theorem stepFwdDiffCoord_add (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepFwdDiffCoord h i (fun t ↦ u t + v t) x =
      stepFwdDiffCoord h i u x + stepFwdDiffCoord h i v x := by
  simp only [stepFwdDiffCoord_apply]; rw [← add_div]; ring

/-- `stepFwdDiffCoord` preserves subtraction. -/
theorem stepFwdDiffCoord_sub (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepFwdDiffCoord h i (fun t ↦ u t - v t) x =
      stepFwdDiffCoord h i u x - stepFwdDiffCoord h i v x := by
  simp only [stepFwdDiffCoord_apply]; rw [← sub_div]; ring

/-- Homogeneity of `stepFwdDiffCoord`. -/
theorem stepFwdDiffCoord_const_mul (h c : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepFwdDiffCoord h i (fun t ↦ c * u t) x = c * stepFwdDiffCoord h i u x := by
  simp only [stepFwdDiffCoord_apply]; rw [← mul_sub, mul_div_assoc]

/-- `stepBwdDiffCoord` vanishes on constant functions. -/
theorem stepBwdDiffCoord_const (h c : 𝕜) (i : Fin d) (x : Fin d → 𝕜) :
    stepBwdDiffCoord h i (fun _ ↦ c) x = 0 := by simp [stepBwdDiffCoord_apply]

/-- Additivity of `stepBwdDiffCoord`. -/
theorem stepBwdDiffCoord_add (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepBwdDiffCoord h i (fun t ↦ u t + v t) x =
      stepBwdDiffCoord h i u x + stepBwdDiffCoord h i v x := by
  simp only [stepBwdDiffCoord_apply]; rw [← add_div]; ring

/-- `stepBwdDiffCoord` preserves subtraction. -/
theorem stepBwdDiffCoord_sub (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepBwdDiffCoord h i (fun t ↦ u t - v t) x =
      stepBwdDiffCoord h i u x - stepBwdDiffCoord h i v x := by
  simp only [stepBwdDiffCoord_apply]; rw [← sub_div]; ring

/-- Homogeneity of `stepBwdDiffCoord`. -/
theorem stepBwdDiffCoord_const_mul (h c : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepBwdDiffCoord h i (fun t ↦ c * u t) x = c * stepBwdDiffCoord h i u x := by
  simp only [stepBwdDiffCoord_apply]; rw [← mul_sub, mul_div_assoc]

/-- `stepCentralDiffCoord` vanishes on constant functions. -/
theorem stepCentralDiffCoord_const (h c : 𝕜) (i : Fin d) (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i (fun _ ↦ c) x = 0 := by simp [stepCentralDiffCoord_apply]

/-- Additivity of `stepCentralDiffCoord`. -/
theorem stepCentralDiffCoord_add (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i (fun t ↦ u t + v t) x =
      stepCentralDiffCoord h i u x + stepCentralDiffCoord h i v x := by
  simp only [stepCentralDiffCoord_apply]; rw [← add_div]; ring

/-- `stepCentralDiffCoord` preserves subtraction. -/
theorem stepCentralDiffCoord_sub (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i (fun t ↦ u t - v t) x =
      stepCentralDiffCoord h i u x - stepCentralDiffCoord h i v x := by
  simp only [stepCentralDiffCoord_apply]; rw [← sub_div]; ring

/-- Homogeneity of `stepCentralDiffCoord`. -/
theorem stepCentralDiffCoord_const_mul (h c : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i (fun t ↦ c * u t) x = c * stepCentralDiffCoord h i u x := by
  simp only [stepCentralDiffCoord_apply]; rw [← mul_sub, mul_div_assoc]

/-- `stepSecondDiffCoord` vanishes on constant functions. -/
theorem stepSecondDiffCoord_const (h c : 𝕜) (i : Fin d) (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i (fun _ ↦ c) x = 0 := by
  simp only [stepSecondDiffCoord_apply]; rw [show c - 2 * c + c = 0 by ring, zero_div]

/-- Additivity of `stepSecondDiffCoord`. -/
theorem stepSecondDiffCoord_add (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i (fun t ↦ u t + v t) x =
      stepSecondDiffCoord h i u x + stepSecondDiffCoord h i v x := by
  simp only [stepSecondDiffCoord_apply]; rw [← add_div]; ring

/-- `stepSecondDiffCoord` preserves subtraction. -/
theorem stepSecondDiffCoord_sub (h : 𝕜) (i : Fin d) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i (fun t ↦ u t - v t) x =
      stepSecondDiffCoord h i u x - stepSecondDiffCoord h i v x := by
  simp only [stepSecondDiffCoord_apply]; rw [← sub_div]; ring

/-- Homogeneity of `stepSecondDiffCoord`. -/
theorem stepSecondDiffCoord_const_mul (h c : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i (fun t ↦ c * u t) x = c * stepSecondDiffCoord h i u x := by
  simp only [stepSecondDiffCoord_apply]
  rw [show c * u (x + Pi.single i h) - 2 * (c * u x) + c * u (x - Pi.single i h) =
    c * (u (x + Pi.single i h) - 2 * u x + u (x - Pi.single i h)) by ring, mul_div_assoc]

/-- `stepLaplacian` vanishes on constant functions. -/
theorem stepLaplacian_const (h c : 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h (fun _ ↦ c) x = 0 := by
  simp only [stepLaplacian_apply, stepSecondDiffCoord_const, sum_const_zero]

/-- Additivity of `stepLaplacian`. -/
theorem stepLaplacian_add (h : 𝕜) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h (fun t ↦ u t + v t) x = stepLaplacian h u x + stepLaplacian h v x := by
  simp only [stepLaplacian_apply, stepSecondDiffCoord_add, sum_add_distrib]

/-- `stepLaplacian` preserves subtraction. -/
theorem stepLaplacian_sub (h : 𝕜) (u v : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h (fun t ↦ u t - v t) x = stepLaplacian h u x - stepLaplacian h v x := by
  simp only [stepLaplacian_apply, stepSecondDiffCoord_sub, sum_sub_distrib]

/-- Homogeneity of `stepLaplacian`. -/
theorem stepLaplacian_const_mul (h c : 𝕜) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h (fun t ↦ c * u t) x = c * stepLaplacian h u x := by
  simp only [stepLaplacian_apply, stepSecondDiffCoord_const_mul, ← mul_sum]

/-- Coordinate central difference equals the average of coordinate forward and backward
differences. -/
theorem stepCentralDiffCoord_eq_avg (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepCentralDiffCoord h i u x =
      (stepFwdDiffCoord h i u x + stepBwdDiffCoord h i u x) / 2 := by
  simp only [stepCentralDiffCoord_apply, stepFwdDiffCoord_apply, stepBwdDiffCoord_apply]
  rw [← add_div, div_div, mul_comm h 2]; congr 1; ring

/-- Coordinate second difference equals backward difference of coordinate forward difference. -/
theorem stepSecondDiffCoord_eq_bwd_fwd (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i u x = stepBwdDiffCoord h i (stepFwdDiffCoord h i u) x := by
  simp only [stepSecondDiffCoord_apply, stepBwdDiffCoord_apply, stepFwdDiffCoord_apply,
    sub_add_cancel]
  rw [← sub_div, div_div, ← sq]; congr 1; ring

/-- Coordinate second difference equals forward difference of coordinate backward difference. -/
theorem stepSecondDiffCoord_eq_fwd_bwd (h : 𝕜) (i : Fin d) (u : (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) :
    stepSecondDiffCoord h i u x = stepFwdDiffCoord h i (stepBwdDiffCoord h i u) x := by
  simp only [stepSecondDiffCoord_apply, stepFwdDiffCoord_apply, stepBwdDiffCoord_apply,
    add_sub_cancel_right]
  rw [← sub_div, div_div, ← sq]; congr 1; ring

/-- The discrete Laplacian equals the sum of backward-of-forward coordinate differences. -/
theorem stepLaplacian_eq_sum_bwd_fwd (h : 𝕜) (u : (Fin d → 𝕜) → 𝕜) (x : Fin d → 𝕜) :
    stepLaplacian h u x = ∑ i : Fin d, stepBwdDiffCoord h i (stepFwdDiffCoord h i u) x := by
  simp only [stepLaplacian_apply, stepSecondDiffCoord_eq_bwd_fwd]

/-- In dimension `1`, `stepLaplacian` coincides with the 1D centered second difference. -/
theorem stepLaplacian_fin_one (h : 𝕜) (u : (Fin 1 → 𝕜) → 𝕜) (x : Fin 1 → 𝕜) :
    stepLaplacian h u x = stepSecondDiff h (fun t ↦ u (fun _ ↦ t)) (x 0) := by
  have hx0 : (fun _ : Fin 1 ↦ x 0) = x := by funext i; fin_cases i; rfl
  have hxp : (fun _ : Fin 1 ↦ x 0 + h) = x + Pi.single 0 h := by funext i; fin_cases i; simp
  have hxm : (fun _ : Fin 1 ↦ x 0 - h) = x - Pi.single 0 h := by funext i; fin_cases i; simp
  simp [stepLaplacian_apply, stepSecondDiffCoord_apply, stepSecondDiff_apply, hx0, hxp, hxm]

end StepND

/-! ### Section 3: 1D Grid Operators and Discrete Green Identities -/

section Grid1D

variable {𝕜 : Type*} [Field 𝕜]

/-- Forward finite difference on a 1D uniform grid with spacing `h`. -/
def gridFwdDiff (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) : 𝕜 :=
  (u (j + 1) - u j) / h

/-- Centered second-order finite difference on a 1D uniform grid with spacing `h`. -/
def gridSecondDiff (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) : 𝕜 :=
  (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2

/-- Function-level defining formula for `gridFwdDiff`. -/
theorem gridFwdDiff_def (h : 𝕜) (u : ℕ → 𝕜) :
    gridFwdDiff h u = fun j ↦ (u (j + 1) - u j) / h := by rfl

/-- Pointwise evaluation of `gridFwdDiff`. -/
@[simp, grind =]
theorem gridFwdDiff_apply (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridFwdDiff h u j = (u (j + 1) - u j) / h := by rfl

/-- Function-level defining formula for `gridSecondDiff`. -/
theorem gridSecondDiff_def (h : 𝕜) (u : ℕ → 𝕜) :
    gridSecondDiff h u = fun j ↦ (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2 := by rfl

/-- Pointwise evaluation of `gridSecondDiff`. -/
@[simp, grind =]
theorem gridSecondDiff_apply (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridSecondDiff h u j = (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2 := by rfl

/-- `gridFwdDiff` vanishes on constant grid functions. -/
theorem gridFwdDiff_const (h c : 𝕜) (j : ℕ) : gridFwdDiff h (fun _ ↦ c) j = 0 := by
  simp [gridFwdDiff_apply]

/-- Additivity of `gridFwdDiff`. -/
theorem gridFwdDiff_add (h : 𝕜) (u v : ℕ → 𝕜) (j : ℕ) :
    gridFwdDiff h (fun k ↦ u k + v k) j = gridFwdDiff h u j + gridFwdDiff h v j := by
  simp only [gridFwdDiff_apply]; rw [← add_div]; ring

/-- `gridFwdDiff` preserves subtraction. -/
theorem gridFwdDiff_sub (h : 𝕜) (u v : ℕ → 𝕜) (j : ℕ) :
    gridFwdDiff h (fun k ↦ u k - v k) j = gridFwdDiff h u j - gridFwdDiff h v j := by
  simp only [gridFwdDiff_apply]; rw [← sub_div]; ring

/-- `gridFwdDiff` commutes with negation. -/
theorem gridFwdDiff_neg (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridFwdDiff h (fun k ↦ -u k) j = -gridFwdDiff h u j := by
  simp only [gridFwdDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `gridFwdDiff`. -/
theorem gridFwdDiff_const_mul (h c : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridFwdDiff h (fun k ↦ c * u k) j = c * gridFwdDiff h u j := by
  simp only [gridFwdDiff_apply]; rw [← mul_sub, mul_div_assoc]

/-- `gridSecondDiff` vanishes on constant grid functions. -/
theorem gridSecondDiff_const (h c : 𝕜) (j : ℕ) : gridSecondDiff h (fun _ ↦ c) j = 0 := by
  simp only [gridSecondDiff_apply]; rw [show c - 2 * c + c = 0 by ring, zero_div]

/-- Additivity of `gridSecondDiff`. -/
theorem gridSecondDiff_add (h : 𝕜) (u v : ℕ → 𝕜) (j : ℕ) :
    gridSecondDiff h (fun k ↦ u k + v k) j = gridSecondDiff h u j + gridSecondDiff h v j := by
  simp only [gridSecondDiff_apply]; rw [← add_div]; ring

/-- `gridSecondDiff` preserves subtraction. -/
theorem gridSecondDiff_sub (h : 𝕜) (u v : ℕ → 𝕜) (j : ℕ) :
    gridSecondDiff h (fun k ↦ u k - v k) j = gridSecondDiff h u j - gridSecondDiff h v j := by
  simp only [gridSecondDiff_apply]; rw [← sub_div]; ring

/-- `gridSecondDiff` commutes with negation. -/
theorem gridSecondDiff_neg (h : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridSecondDiff h (fun k ↦ -u k) j = -gridSecondDiff h u j := by
  simp only [gridSecondDiff_apply]; rw [← neg_div]; ring

/-- Homogeneity of `gridSecondDiff`. -/
theorem gridSecondDiff_const_mul (h c : 𝕜) (u : ℕ → 𝕜) (j : ℕ) :
    gridSecondDiff h (fun k ↦ c * u k) j = c * gridSecondDiff h u j := by
  simp only [gridSecondDiff_apply]
  rw [show c * u (j + 1) - 2 * (c * u j) + c * u (j - 1) =
    c * (u (j + 1) - 2 * u j + u (j - 1)) by ring, mul_div_assoc]

/-- Bridge between `gridFwdDiff` on a sampled function and `stepFwdDiff`. -/
theorem gridFwdDiff_sample (h x₀ : 𝕜) (u : 𝕜 → 𝕜) (j : ℕ) :
    gridFwdDiff h (fun k ↦ u (x₀ + (k : 𝕜) * h)) j = stepFwdDiff h u (x₀ + (j : 𝕜) * h) := by
  simp only [gridFwdDiff_apply, stepFwdDiff_apply, Nat.cast_add, Nat.cast_one]
  congr 3; ring

/-- Bridge between `gridSecondDiff` on a sampled function and `stepSecondDiff` for `1 ≤ j`. -/
theorem gridSecondDiff_sample (h x₀ : 𝕜) (u : 𝕜 → 𝕜) {j : ℕ} (hj : 1 ≤ j) :
    gridSecondDiff h (fun k ↦ u (x₀ + (k : 𝕜) * h)) j =
      stepSecondDiff h u (x₀ + (j : 𝕜) * h) := by
  simp only [gridSecondDiff_apply, stepSecondDiff_apply, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hj]
  rw [show x₀ + ((j : 𝕜) + 1) * h = x₀ + (j : 𝕜) * h + h by ring,
    show x₀ + ((j : 𝕜) - 1) * h = x₀ + (j : 𝕜) * h - h by ring]

/-- At interior indices `1 ≤ j`, `gridSecondDiff` factors as a difference of `gridFwdDiff`. -/
theorem gridSecondDiff_eq_sub_gridFwdDiff (h : 𝕜) (u : ℕ → 𝕜) {j : ℕ} (hj : 1 ≤ j) :
    gridSecondDiff h u j = (gridFwdDiff h u j - gridFwdDiff h u (j - 1)) / h := by
  simp only [gridSecondDiff_apply, gridFwdDiff_apply, Nat.sub_add_cancel hj]
  rw [← sub_div, div_div, ← sq]; congr 1; ring

/-- Discrete Green's first identity (summation by parts) on a 1D uniform grid. -/
theorem discreteGreen_1d {h : 𝕜} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) (u v : ℕ → 𝕜) :
    ∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h v j) =
      ∑ j ∈ Finset.range N, gridFwdDiff h u j * gridFwdDiff h v j +
        (u 0 * gridFwdDiff h v 0 - u N * gridFwdDiff h v (N - 1)) / h := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_range_one, Nat.sub_self,
      gridFwdDiff_apply, Nat.zero_add]
    field_simp [hh]; ring
  | succ n hn ih =>
    have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, Nat.add_sub_cancel,
      gridSecondDiff_eq_sub_gridFwdDiff h v hn, gridFwdDiff_apply h u n]
    field_simp [hh]; ring

/-- Weighted form of discrete Green's first identity, multiplied by the mesh size `h`. -/
theorem discreteGreen_1d_weighted {h : 𝕜} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) (u v : ℕ → 𝕜) :
    h * ∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h v j) =
      h * ∑ j ∈ Finset.range N, gridFwdDiff h u j * gridFwdDiff h v j +
        (u 0 * gridFwdDiff h v 0 - u N * gridFwdDiff h v (N - 1)) := by
  rw [discreteGreen_1d hh hN u v, mul_add, mul_div_cancel₀ _ hh]

/-- Discrete Green's first identity under homogeneous Dirichlet boundary conditions on `u`. -/
theorem discreteGreen_1d_dirichlet {h : 𝕜} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → 𝕜}
    (v : ℕ → 𝕜) (hu0 : u 0 = 0) (huN : u N = 0) :
    ∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h v j) =
      ∑ j ∈ Finset.range N, gridFwdDiff h u j * gridFwdDiff h v j := by
  rw [discreteGreen_1d hh hN u v, hu0, huN]; simp

/-- Discrete Green's second identity on a 1D uniform grid. -/
theorem discreteGreen_second_1d {h : 𝕜} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) (u v : ℕ → 𝕜) :
    ∑ j ∈ Finset.Ico 1 N, (u j * gridSecondDiff h v j - v j * gridSecondDiff h u j) =
      ((u N * gridFwdDiff h v (N - 1) - v N * gridFwdDiff h u (N - 1)) -
        (u 0 * gridFwdDiff h v 0 - v 0 * gridFwdDiff h u 0)) / h := by
  have h1 := discreteGreen_1d hh hN u v
  have h2 := discreteGreen_1d hh hN v u
  have hcomm : ∑ j ∈ Finset.range N, gridFwdDiff h u j * gridFwdDiff h v j =
      ∑ j ∈ Finset.range N, gridFwdDiff h v j * gridFwdDiff h u j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsum : ∑ j ∈ Finset.Ico 1 N, (u j * gridSecondDiff h v j - v j * gridSecondDiff h u j) =
      (∑ j ∈ Finset.Ico 1 N, v j * (-gridSecondDiff h u j)) -
        (∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h v j)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, h1, h2, hcomm]; ring

/-- Nonnegativity of the discrete Dirichlet energy `∑ u_j (-D²_h u_j)` under zero boundary
conditions. -/
theorem discreteEnergy_nonneg {h : ℝ} (hh : h ≠ 0) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) :
    0 ≤ ∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h u j) := by
  rw [discreteGreen_1d_dirichlet hh hN u hu0 huN]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

end Grid1D

/-! ### Section 4: Discrete `L^∞` Sobolev and Poincaré Inequalities -/

section Poincare

private lemma sum_Ico_gridFwdDiff {h : ℝ} (hh : h ≠ 0) (u : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    h * ∑ j ∈ Finset.Ico m n, gridFwdDiff h u j = u n - u m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hIco : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), mul_add, ih, gridFwdDiff_apply, mul_div_cancel₀ _ hh]
    ring

private lemma sum_range_nat_cast (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Ico_mul_sub (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (k : ℝ) * ((N : ℝ) - k) = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 6 := by
  have hrange : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (k : ℝ) * ((M : ℝ) - k) = (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 6 := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range n, (k : ℝ) * ((↑(n + 1) : ℝ) - k) =
          ∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - k) + ∑ k ∈ Finset.range n, (k : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [hsplit, ih, sum_range_nat_cast]; push_cast; ring
  cases N with
  | zero => simp
  | succ n =>
    have hIco : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h := hrange (n + 1)
    rw [hIco, Finset.sum_insert (by simp)] at h
    simpa using h

/-- Pointwise discrete 1D Sobolev inequality with the sharp Green's-function weight
`k (N - k) / N`. -/
theorem discreteSobolev_pointwise_1d {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) {k : ℕ} (hk : k ≤ N) :
    u k ^ 2 ≤ ((k : ℝ) * ((N : ℝ) - k) / (N : ℝ)) * h ^ 2 *
      ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt hh
  have hleft_id : u k = h * ∑ j ∈ Finset.range k, gridFwdDiff h u j := by
    have h0 := sum_Ico_gridFwdDiff hne u (Nat.zero_le k)
    rw [Nat.Ico_zero_eq_range, hu0, sub_zero] at h0; exact h0.symm
  have hright_id : -u k = h * ∑ j ∈ Finset.Ico k N, gridFwdDiff h u j := by
    have h1 := sum_Ico_gridFwdDiff hne u hk
    rw [huN, zero_sub] at h1; exact h1.symm
  have hcs_left : u k ^ 2 ≤ (k : ℝ) * h ^ 2 * ∑ j ∈ Finset.range k, gridFwdDiff h u j ^ 2 := by
    rw [hleft_id, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun j ↦ gridFwdDiff h u j)
    simp only [Finset.card_range] at hcs
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg h)]
  have hcs_right :
      u k ^ 2 ≤ ((N : ℝ) - k) * h ^ 2 * ∑ j ∈ Finset.Ico k N, gridFwdDiff h u j ^ 2 := by
    rw [show u k ^ 2 = (-u k) ^ 2 by ring, hright_id, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico k N) (f := fun j ↦ gridFwdDiff h u j)
    rw [Nat.card_Ico, Nat.cast_sub hk] at hcs
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg h)]
  have hNk_nn : (0 : ℝ) ≤ (N : ℝ) - k := by linarith [Nat.cast_le (α := ℝ).mpr hk]
  have h12 := add_le_add (mul_le_mul_of_nonneg_left hcs_left hNk_nn)
    (mul_le_mul_of_nonneg_left hcs_right (Nat.cast_nonneg k))
  have hsplit :
      ∑ j ∈ Finset.range k, gridFwdDiff h u j ^ 2 +
        ∑ j ∈ Finset.Ico k N, gridFwdDiff h u j ^ 2 =
      ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 :=
    Finset.sum_range_add_sum_Ico _ hk
  have hcomb : (N : ℝ) * u k ^ 2 ≤
      (k : ℝ) * ((N : ℝ) - k) * h ^ 2 * ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
    calc (N : ℝ) * u k ^ 2
        = ((N : ℝ) - k) * u k ^ 2 + (k : ℝ) * u k ^ 2 := by ring
      _ ≤ ((N : ℝ) - k) * ((k : ℝ) * h ^ 2 * ∑ j ∈ Finset.range k, gridFwdDiff h u j ^ 2) +
          (k : ℝ) * (((N : ℝ) - k) * h ^ 2 *
            ∑ j ∈ Finset.Ico k N, gridFwdDiff h u j ^ 2) := h12
      _ = (k : ℝ) * ((N : ℝ) - k) * h ^ 2 *
          (∑ j ∈ Finset.range k, gridFwdDiff h u j ^ 2 +
            ∑ j ∈ Finset.Ico k N, gridFwdDiff h u j ^ 2) := by ring
      _ = (k : ℝ) * ((N : ℝ) - k) * h ^ 2 * ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
          rw [hsplit]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNpos]
  linarith

/-- Discrete 1D `L^∞` Sobolev inequality:
`u_k² ≤ (N h² / 4) ∑_{j=0}^{N-1} (D⁺_h u_j)²`. -/
theorem discreteSobolev_linfty_1d {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) {k : ℕ} (hk : k ≤ N) :
    u k ^ 2 ≤ ((N : ℝ) * h ^ 2 / 4) * ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad : (k : ℝ) * ((N : ℝ) - k) / (N : ℝ) ≤ (N : ℝ) / 4 := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith [sq_nonneg (2 * (k : ℝ) - (N : ℝ))]
  have hcoef : ((k : ℝ) * ((N : ℝ) - k) / (N : ℝ)) * h ^ 2 ≤ (N : ℝ) * h ^ 2 / 4 := by
    linarith [mul_le_mul_of_nonneg_right hquad (sq_nonneg h)]
  exact (discreteSobolev_pointwise_1d hh hN hu0 huN hk).trans
    (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

/-- Discrete 1D Poincaré inequality with the sharp constant `(N² - 1) / 6` (attained at `N = 2`). -/
theorem discretePoincare_1d {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) :
    ∑ k ∈ Finset.Ico 1 N, u k ^ 2 ≤
      (((N : ℝ) ^ 2 - 1) / 6) * h ^ 2 * ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
  have hsum_le : ∑ k ∈ Finset.Ico 1 N, u k ^ 2 ≤
      ∑ k ∈ Finset.Ico 1 N, ((k : ℝ) * ((N : ℝ) - k) / (N : ℝ)) * h ^ 2 *
        ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 :=
    Finset.sum_le_sum fun k hk ↦
      discreteSobolev_pointwise_1d hh hN hu0 huN (le_of_lt (Finset.mem_Ico.mp hk).2)
  have hfactor : ∑ k ∈ Finset.Ico 1 N, ((k : ℝ) * ((N : ℝ) - k) / (N : ℝ)) * h ^ 2 *
        ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 =
      ((∑ k ∈ Finset.Ico 1 N, (k : ℝ) * ((N : ℝ) - k)) / (N : ℝ)) * h ^ 2 *
        ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_div]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfactor, sum_Ico_mul_sub] at hsum_le
  rwa [show (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 6 / (N : ℝ) = ((N : ℝ) ^ 2 - 1) / 6 by
    field_simp [hNne]] at hsum_le

/-- Domain-length form of the discrete 1D Poincaré inequality:
`∑_{k=1}^{N-1} u_k² ≤ ((N h)² / 6) ∑_{j=0}^{N-1} (D⁺_h u_j)²`. -/
theorem discretePoincare_1d_domain {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) :
    ∑ k ∈ Finset.Ico 1 N, u k ^ 2 ≤
      ((N : ℝ) * h) ^ 2 / 6 * ∑ j ∈ Finset.range N, gridFwdDiff h u j ^ 2 := by
  have hcoef : (((N : ℝ) ^ 2 - 1) / 6) * h ^ 2 ≤ ((N : ℝ) * h) ^ 2 / 6 := by
    nlinarith [sq_nonneg h]
  exact (discretePoincare_1d hh hN hu0 huN).trans
    (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

/-- Discrete 1D Poincaré inequality expressed in terms of the discrete Laplacian energy via
Green's first identity. -/
theorem discretePoincare_1d_laplacian {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (huN : u N = 0) :
    ∑ k ∈ Finset.Ico 1 N, u k ^ 2 ≤
      (((N : ℝ) ^ 2 - 1) / 6) * h ^ 2 *
        ∑ j ∈ Finset.Ico 1 N, u j * (-gridSecondDiff h u j) := by
  have hgreen := discreteGreen_1d_dirichlet (ne_of_gt hh) hN u hu0 huN
  rw [hgreen, Finset.sum_congr rfl fun j _ ↦ (sq _).symm]
  exact discretePoincare_1d hh hN hu0 huN

end Poincare

/-! ### Section 5: Discrete Maximum and Minimum Principles -/

section MaxMin1D

/-- Discrete 1D minimum principle for `-D²_h u + c u ≥ 0` with `c ≥ 0`. -/
theorem discreteMinPrinciple_1d {h : ℝ} (hh : 0 < h) {N : ℕ} {u c : ℕ → ℝ}
    (hc : ∀ j ∈ Finset.Ico 1 N, 0 ≤ c j)
    (hL : ∀ j ∈ Finset.Ico 1 N, 0 ≤ -gridSecondDiff h u j + c j * u j)
    (hu0 : 0 ≤ u 0) (huN : 0 ≤ u N) :
    ∀ j ∈ Finset.Icc 0 N, 0 ≤ u j := by
  by_contra hneg
  push Not at hneg
  obtain ⟨j₀, hj₀, hlt0⟩ := hneg
  let S : Finset ℕ := Finset.Icc 0 N
  have hS : S.Nonempty := ⟨j₀, hj₀⟩
  let m : ℝ := S.inf' hS u
  have hm_le : ∀ j ∈ S, m ≤ u j := fun j hj ↦ Finset.inf'_le u hj
  have hm_neg : m < 0 := lt_of_le_of_lt (hm_le j₀ hj₀) hlt0
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hS u
  let T : Finset ℕ := S.filter (fun j ↦ u j = m)
  have hT : T.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hj₁_eq.symm⟩⟩
  let k : ℕ := T.min' hT
  have hkT : k ∈ T := Finset.min'_mem T hT
  have hkS : k ∈ S := (Finset.mem_filter.mp hkT).1
  have huk : u k = m := (Finset.mem_filter.mp hkT).2
  have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0] at huk; linarith
  have hkN : k ≠ N := fun hN' ↦ by rw [hN'] at huk; linarith
  have hkIco : k ∈ Finset.Ico 1 N := by
    rw [Finset.mem_Icc] at hkS; rw [Finset.mem_Ico]; omega
  have hkpredS : k - 1 ∈ S := by rw [Finset.mem_Ico] at hkIco; rw [Finset.mem_Icc]; omega
  have hksuccS : k + 1 ∈ S := by rw [Finset.mem_Ico] at hkIco; rw [Finset.mem_Icc]; omega
  have hpred_notT : k - 1 ∉ T := fun hmem ↦ by
    have hle := Finset.min'_le T (k - 1) hmem; rw [Finset.mem_Ico] at hkIco; omega
  have hpred_gt : m < u (k - 1) :=
    lt_of_le_of_ne (hm_le (k - 1) hkpredS) fun heq ↦
      hpred_notT (Finset.mem_filter.mpr ⟨hkpredS, heq.symm⟩)
  have hsucc_ge : m ≤ u (k + 1) := hm_le (k + 1) hksuccS
  have hD2_pos : 0 < gridSecondDiff h u k := by
    rw [gridSecondDiff_apply]; exact div_pos (by linarith) (sq_pos_of_pos hh)
  have hck_nonpos : c k * u k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc k hkIco) (by linarith)
  linarith [hL k hkIco]

/-- Discrete 1D maximum principle for `-D²_h u + c u ≤ 0` with `c ≥ 0`. -/
theorem discreteMaxPrinciple_1d {h : ℝ} (hh : 0 < h) {N : ℕ} {u c : ℕ → ℝ}
    (hc : ∀ j ∈ Finset.Ico 1 N, 0 ≤ c j)
    (hL : ∀ j ∈ Finset.Ico 1 N, -gridSecondDiff h u j + c j * u j ≤ 0) :
    ∀ j ∈ Finset.Icc 0 N, u j ≤ max (max (u 0) (u N)) 0 := by
  let M : ℝ := max (max (u 0) (u N)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hmin := discreteMinPrinciple_1d hh (u := fun j ↦ M - u j) (c := c) hc
    (fun j hj ↦ by
      rw [gridSecondDiff_sub, gridSecondDiff_const, zero_sub, neg_neg]
      linarith [hL j hj, mul_nonneg (hc j hj) hM0])
    (sub_nonneg.mpr ((le_max_left _ _).trans (le_max_left _ _)))
    (sub_nonneg.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  intro j hj; linarith [hmin j hj]

/-- Discrete 1D maximum principle for subharmonic grid functions (`-D²_h u ≤ 0`). -/
theorem discreteMaxPrinciple_1d_harmonic {h : ℝ} (hh : 0 < h) {N : ℕ} {u : ℕ → ℝ}
    (hL : ∀ j ∈ Finset.Ico 1 N, -gridSecondDiff h u j ≤ 0) :
    ∀ j ∈ Finset.Icc 0 N, u j ≤ max (u 0) (u N) := by
  let M : ℝ := max (u 0) (u N)
  have hmin := discreteMinPrinciple_1d hh (u := fun j ↦ M - u j) (c := fun _ ↦ 0)
    (fun _ _ ↦ le_rfl)
    (fun j hj ↦ by
      rw [gridSecondDiff_sub, gridSecondDiff_const, zero_sub, neg_neg, zero_mul, add_zero]
      linarith [hL j hj])
    (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr (le_max_right _ _))
  intro j hj; linarith [hmin j hj]

/-- Discrete 1D comparison principle for `-D²_h + c` with `c ≥ 0`. -/
theorem discreteComparison_1d {h : ℝ} (hh : 0 < h) {N : ℕ} {u v c : ℕ → ℝ}
    (hc : ∀ j ∈ Finset.Ico 1 N, 0 ≤ c j)
    (hL : ∀ j ∈ Finset.Ico 1 N,
      -gridSecondDiff h u j + c j * u j ≤ -gridSecondDiff h v j + c j * v j)
    (hb0 : u 0 ≤ v 0) (hbN : u N ≤ v N) :
    ∀ j ∈ Finset.Icc 0 N, u j ≤ v j := by
  have hmin := discreteMinPrinciple_1d hh (u := fun j ↦ v j - u j) (c := c) hc
    (fun j hj ↦ by rw [gridSecondDiff_sub]; linarith [hL j hj])
    (sub_nonneg.mpr hb0) (sub_nonneg.mpr hbN)
  intro j hj; linarith [hmin j hj]

end MaxMin1D

section BoxGrid

variable {d : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- Coordinate centered second-order finite difference on an integer grid `Fin d → ℕ`. -/
def gridSecondDiffCoord (h : 𝕜) (i : Fin d) (u : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) : 𝕜 :=
  (u (Function.update x i (x i + 1)) - 2 * u x + u (Function.update x i (x i - 1))) / h ^ 2

/-- Discrete Laplacian on an integer grid `Fin d → ℕ` with uniform mesh size `h`. -/
def gridLaplacian (h : 𝕜) (u : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) : 𝕜 :=
  ∑ i : Fin d, gridSecondDiffCoord h i u x

/-- Function-level defining formula for `gridSecondDiffCoord`. -/
theorem gridSecondDiffCoord_def (h : 𝕜) (i : Fin d) (u : (Fin d → ℕ) → 𝕜) :
    gridSecondDiffCoord h i u = fun x ↦
      (u (Function.update x i (x i + 1)) - 2 * u x + u (Function.update x i (x i - 1))) /
        h ^ 2 := by rfl

/-- Pointwise evaluation of `gridSecondDiffCoord`. -/
@[simp, grind =]
theorem gridSecondDiffCoord_apply (h : 𝕜) (i : Fin d) (u : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) :
    gridSecondDiffCoord h i u x =
      (u (Function.update x i (x i + 1)) - 2 * u x + u (Function.update x i (x i - 1))) /
        h ^ 2 := by rfl

/-- Function-level defining formula for `gridLaplacian`. -/
theorem gridLaplacian_def (h : 𝕜) (u : (Fin d → ℕ) → 𝕜) :
    gridLaplacian h u = fun x ↦ ∑ i : Fin d, gridSecondDiffCoord h i u x := by rfl

/-- Pointwise evaluation of `gridLaplacian`. -/
@[simp, grind =]
theorem gridLaplacian_apply (h : 𝕜) (u : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) :
    gridLaplacian h u x = ∑ i : Fin d, gridSecondDiffCoord h i u x := by rfl

/-- `gridLaplacian` vanishes on constant grid functions. -/
theorem gridLaplacian_const (h c : 𝕜) (x : Fin d → ℕ) :
    gridLaplacian h (fun _ ↦ c) x = 0 := by
  simp only [gridLaplacian_apply, gridSecondDiffCoord_apply,
    show c - 2 * c + c = 0 by ring, zero_div, sum_const_zero]

/-- Additivity of `gridLaplacian`. -/
theorem gridLaplacian_add (h : 𝕜) (u v : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) :
    gridLaplacian h (fun t ↦ u t + v t) x = gridLaplacian h u x + gridLaplacian h v x := by
  simp only [gridLaplacian_apply, gridSecondDiffCoord_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_div]; ring

/-- `gridLaplacian` preserves subtraction. -/
theorem gridLaplacian_sub (h : 𝕜) (u v : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) :
    gridLaplacian h (fun t ↦ u t - v t) x = gridLaplacian h u x - gridLaplacian h v x := by
  simp only [gridLaplacian_apply, gridSecondDiffCoord_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_div]; ring

/-- Homogeneity of `gridLaplacian`. -/
theorem gridLaplacian_const_mul (h c : 𝕜) (u : (Fin d → ℕ) → 𝕜) (x : Fin d → ℕ) :
    gridLaplacian h (fun t ↦ c * u t) x = c * gridLaplacian h u x := by
  simp only [gridLaplacian_apply, gridSecondDiffCoord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show c * u (Function.update x i (x i + 1)) - 2 * (c * u x) +
    c * u (Function.update x i (x i - 1)) =
    c * (u (Function.update x i (x i + 1)) - 2 * u x +
      u (Function.update x i (x i - 1))) by ring, mul_div_assoc]

/-- Discrete minimum principle on a `d`-dimensional grid box `{x | ∀ i, x i ≤ N i}`. -/
theorem discreteMinPrinciple_box [NeZero d] {h : ℝ} (hh : 0 < h)
    {N : Fin d → ℕ} {u c : (Fin d → ℕ) → ℝ}
    (hc : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ c x)
    (hL : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ -gridLaplacian h u x + c x * u x)
    (hb : ∀ x, (∀ i, x i ≤ N i) → (∃ i, x i = 0 ∨ x i = N i) → 0 ≤ u x) :
    ∀ x, (∀ i, x i ≤ N i) → 0 ≤ u x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₀, hx₀, hlt0⟩ := hneg
  let B : Finset (Fin d → ℕ) := Fintype.piFinset (fun i ↦ Finset.Icc 0 (N i))
  have memB : ∀ x, x ∈ B ↔ ∀ i, x i ≤ N i := fun x ↦ by simp [B]
  have hB : B.Nonempty := ⟨x₀, (memB x₀).mpr hx₀⟩
  let m : ℝ := B.inf' hB u
  have hm_le : ∀ x ∈ B, m ≤ u x := fun x hx ↦ Finset.inf'_le u hx
  have hm_neg : m < 0 := lt_of_le_of_lt (hm_le x₀ ((memB x₀).mpr hx₀)) hlt0
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.exists_mem_eq_inf' hB u
  let T : Finset (Fin d → ℕ) := B.filter (fun x ↦ u x = m)
  have hT : T.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, hx₁_eq.symm⟩⟩
  obtain ⟨x, hxT, hx_min⟩ := T.exists_min_image (fun y : Fin d → ℕ ↦ ∑ i : Fin d, y i) hT
  have hxB : x ∈ B := (Finset.mem_filter.mp hxT).1
  have hux : u x = m := (Finset.mem_filter.mp hxT).2
  have hx_le : ∀ i, x i ≤ N i := (memB x).mp hxB
  have hx_int : ∀ i, 1 ≤ x i ∧ x i < N i := fun i ↦ by
    have hnotb : ¬ (x i = 0 ∨ x i = N i) := fun hbd ↦ by linarith [hb x hx_le ⟨i, hbd⟩]
    have hle := hx_le i; omega
  have hcoord_pos : ∀ i : Fin d, 0 < gridSecondDiffCoord h i u x := fun i ↦ by
    have hi := hx_int i
    let xp := Function.update x i (x i + 1)
    let xm := Function.update x i (x i - 1)
    have hxpB : xp ∈ B := (memB xp).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [xp, Function.update_self]; omega
      · simp only [xp, Function.update_of_ne hji]; exact hx_le j
    have hxmB : xm ∈ B := (memB xm).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [xm, Function.update_self]; omega
      · simp only [xm, Function.update_of_ne hji]; exact hx_le j
    have hxm_sum : ∑ j : Fin d, xm j < ∑ j : Fin d, x j :=
      Finset.sum_lt_sum (fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simp only [xm, Function.update_self]; omega
        · simp only [xm, Function.update_of_ne hji]; exact le_rfl)
        ⟨i, Finset.mem_univ i, by simp only [xm, Function.update_self]; omega⟩
    have hxm_gt : m < u xm :=
      lt_of_le_of_ne (hm_le xm hxmB) fun heq ↦
        not_le.mpr hxm_sum (hx_min xm (Finset.mem_filter.mpr ⟨hxmB, heq.symm⟩))
    have hxp_ge : m ≤ u xp := hm_le xp hxpB
    rw [gridSecondDiffCoord_apply]
    exact div_pos (by linarith) (sq_pos_of_pos hh)
  have hLap_pos : 0 < gridLaplacian h u x := by
    rw [gridLaplacian_apply]
    exact Finset.sum_pos (fun i _ ↦ hcoord_pos i) Finset.univ_nonempty
  have hcx_nonpos : c x * u x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc x hx_int) (by linarith)
  linarith [hL x hx_int]

/-- Discrete maximum principle on a `d`-dimensional grid box `{x | ∀ i, x i ≤ N i}`. -/
theorem discreteMaxPrinciple_box [NeZero d] {h : ℝ} (hh : 0 < h)
    {N : Fin d → ℕ} {u c : (Fin d → ℕ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ c x)
    (hL : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → -gridLaplacian h u x + c x * u x ≤ 0)
    (hb : ∀ x, (∀ i, x i ≤ N i) → (∃ i, x i = 0 ∨ x i = N i) → u x ≤ M) :
    ∀ x, (∀ i, x i ≤ N i) → u x ≤ M := by
  have hmin := discreteMinPrinciple_box hh (N := N) (u := fun x ↦ M - u x) (c := c) hc
    (fun x hx ↦ by
      rw [gridLaplacian_sub, gridLaplacian_const, zero_sub, neg_neg]
      linarith [hL x hx, mul_nonneg (hc x hx) hM])
    (fun x hx hbd ↦ sub_nonneg.mpr (hb x hx hbd))
  intro x hx; linarith [hmin x hx]

/-- Discrete comparison principle on a `d`-dimensional grid box `{x | ∀ i, x i ≤ N i}`. -/
theorem discreteComparison_box [NeZero d] {h : ℝ} (hh : 0 < h)
    {N : Fin d → ℕ} {u v c : (Fin d → ℕ) → ℝ}
    (hc : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ c x)
    (hL : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) →
      -gridLaplacian h u x + c x * u x ≤ -gridLaplacian h v x + c x * v x)
    (hb : ∀ x, (∀ i, x i ≤ N i) → (∃ i, x i = 0 ∨ x i = N i) → u x ≤ v x) :
    ∀ x, (∀ i, x i ≤ N i) → u x ≤ v x := by
  have hmin := discreteMinPrinciple_box hh (N := N) (u := fun x ↦ v x - u x) (c := c) hc
    (fun x hx ↦ by rw [gridLaplacian_sub]; linarith [hL x hx])
    (fun x hx hbd ↦ sub_nonneg.mpr (hb x hx hbd))
  intro x hx; linarith [hmin x hx]

end BoxGrid

/-! ### Section 6: Sharp Quantitative Taylor Consistency Error Bounds -/

section TaylorBounds

private lemma iteratedDerivWithin_uIcc_eq {f : ℝ → ℝ} {n k : ℕ} {x₀ x : ℝ} (hx : x₀ ≠ x)
    (hf : ContDiff ℝ n f) (hkn : k ≤ n) :
    iteratedDerivWithin k f (Set.uIcc x₀ x) x₀ = iteratedDeriv k f x₀ := by
  have hcd : ContDiffAt ℝ k f x₀ := (hf.of_le (by exact_mod_cast hkn)).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx) hcd Set.left_mem_uIcc]

private lemma taylorWithinEval_eq_sum_iteratedDeriv {f : ℝ → ℝ} {n : ℕ} {x₀ x : ℝ} (hx : x₀ ≠ x)
    (hf : ContDiff ℝ (n + 1) f) :
    taylorWithinEval f n (Set.uIcc x₀ x) x₀ x =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_eq_mul, iteratedDerivWithin_uIcc_eq hx hf (Nat.le_of_lt (Finset.mem_range.mp hk))]

/-- Sharp `O(h)` Taylor consistency bound for the forward difference quotient:
`|D⁺_h f(x) - f'(x)| ≤ (M₂ / 2) h`. -/
theorem abs_stepFwdDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₂ : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 2 f) (hM : ∀ t ∈ Set.Icc x (x + h), |iteratedDeriv 2 f t| ≤ M₂) :
    |stepFwdDiff h f x - deriv f x| ≤ M₂ / 2 * h := by
  have hx : x ≠ x + h := by linarith
  obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx
    (hf.contDiffOn (s := Set.uIcc x (x + h)))
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 1) hx hf] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one, add_sub_cancel_left] at hrem
  have hdiff : stepFwdDiff h f x - deriv f x = iteratedDeriv 2 f c * h / 2 := by
    rw [stepFwdDiff_apply]
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [show (1 + 1 : ℕ) = 2 by rfl, hfac] at hrem
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp [hne]; linarith
  have hcIcc : c ∈ Set.Icc x (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hc; exact Set.Ioo_subset_Icc_self hc
  rw [hdiff, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right (hM c hcIcc) (le_of_lt hh)]

/-- Sharp `O(h)` Taylor consistency bound for the backward difference quotient:
`|D⁻_h f(x) - f'(x)| ≤ (M₂ / 2) h`. -/
theorem abs_stepBwdDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₂ : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 2 f) (hM : ∀ t ∈ Set.Icc (x - h) x, |iteratedDeriv 2 f t| ≤ M₂) :
    |stepBwdDiff h f x - deriv f x| ≤ M₂ / 2 * h := by
  have hx : x ≠ x - h := by linarith
  obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx
    (hf.contDiffOn (s := Set.uIcc x (x - h)))
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 1) hx hf] at hrem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one, sub_sub_cancel_left] at hrem
  have hdiff : stepBwdDiff h f x - deriv f x = -(iteratedDeriv 2 f c * h / 2) := by
    rw [stepBwdDiff_apply]
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [show (1 + 1 : ℕ) = 2 by rfl, hfac] at hrem
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp [hne]; linarith
  have hcIcc : c ∈ Set.Icc (x - h) x := by
    rw [Set.uIoo_of_ge (by linarith)] at hc; exact Set.Ioo_subset_Icc_self hc
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right (hM c hcIcc) (le_of_lt hh)]

/-- Sharp `O(h²)` Taylor consistency bound for the central difference quotient:
`|D⁰_h f(x) - f'(x)| ≤ (M₃ / 6) h²`. -/
theorem abs_stepCentralDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 3 f) (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M₃) :
    |stepCentralDiff h f x - deriv f x| ≤ M₃ / 6 * h ^ 2 := by
  have hxp : x ≠ x + h := by linarith
  have hxm : x ≠ x - h := by linarith
  obtain ⟨c₁, hc₁, hrem₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxp
    (hf.contDiffOn (s := Set.uIcc x (x + h)))
  obtain ⟨c₂, hc₂, hrem₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxm
    (hf.contDiffOn (s := Set.uIcc x (x - h)))
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 2) hxp hf] at hrem₁
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 2) hxm hf] at hrem₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one, add_sub_cancel_left, sub_sub_cancel_left] at hrem₁ hrem₂
  norm_num [Nat.factorial] at hrem₁ hrem₂
  have hdiff : stepCentralDiff h f x - deriv f x =
      (iteratedDeriv 3 f c₁ + iteratedDeriv 3 f c₂) / 12 * h ^ 2 := by
    rw [stepCentralDiff_apply]
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp [hne]; linarith
  have hc₁Icc : c₁ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hc₁; exact ⟨by linarith [hc₁.1], le_of_lt hc₁.2⟩
  have hc₂Icc : c₂ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hc₂; exact ⟨le_of_lt hc₂.1, by linarith [hc₂.2]⟩
  rw [hdiff, abs_mul, abs_div, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have htri : |iteratedDeriv 3 f c₁ + iteratedDeriv 3 f c₂| ≤ M₃ + M₃ :=
    (abs_add_le _ _).trans (add_le_add (hM c₁ hc₁Icc) (hM c₂ hc₂Icc))
  nlinarith [sq_nonneg h]

/-- Sharp `O(h²)` Taylor consistency bound for the centered second-order difference quotient:
`|D²_h f(x) - f''(x)| ≤ (M₄ / 12) h²`. -/
theorem abs_stepSecondDiff_sub_iteratedDeriv_two_le {f : ℝ → ℝ} {x h M₄ : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 4 f) (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 4 f t| ≤ M₄) :
    |stepSecondDiff h f x - iteratedDeriv 2 f x| ≤ M₄ / 12 * h ^ 2 := by
  have hxp : x ≠ x + h := by linarith
  have hxm : x ≠ x - h := by linarith
  obtain ⟨c₁, hc₁, hrem₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxp
    (hf.contDiffOn (s := Set.uIcc x (x + h)))
  obtain ⟨c₂, hc₂, hrem₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxm
    (hf.contDiffOn (s := Set.uIcc x (x - h)))
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 3) hxp hf] at hrem₁
  rw [taylorWithinEval_eq_sum_iteratedDeriv (n := 3) hxm hf] at hrem₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one, add_sub_cancel_left, sub_sub_cancel_left] at hrem₁ hrem₂
  norm_num [Nat.factorial] at hrem₁ hrem₂
  have hdiff : stepSecondDiff h f x - iteratedDeriv 2 f x =
      (iteratedDeriv 4 f c₁ + iteratedDeriv 4 f c₂) / 24 * h ^ 2 := by
    rw [stepSecondDiff_apply]
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp [hne]; linarith
  have hc₁Icc : c₁ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hc₁; exact ⟨by linarith [hc₁.1], le_of_lt hc₁.2⟩
  have hc₂Icc : c₂ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hc₂; exact ⟨le_of_lt hc₂.1, by linarith [hc₂.2]⟩
  rw [hdiff, abs_mul, abs_div, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have htri : |iteratedDeriv 4 f c₁ + iteratedDeriv 4 f c₂| ≤ M₄ + M₄ :=
    (abs_add_le _ _).trans (add_le_add (hM c₁ hc₁Icc) (hM c₂ hc₂Icc))
  nlinarith [sq_nonneg h]

end TaylorBounds

/-! ### Section 7: Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness witness for `discretePoincare_1d` at `N = 2`, showing exact equality. -/
theorem discretePoincare_1d_two_eq_witness {h : ℝ} (hh : h ≠ 0) :
    let u : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
    u 0 = 0 ∧ u 2 = 0 ∧
      ∑ k ∈ Finset.Ico 1 2, u k ^ 2 =
        (((2 : ℝ) ^ 2 - 1) / 6) * h ^ 2 * ∑ j ∈ Finset.range 2, gridFwdDiff h u j ^ 2 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [Finset.sum_Ico_succ_top (by omega : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty,
    Finset.sum_range_succ, Finset.sum_range_zero, gridFwdDiff_apply]
  norm_num; field_simp [hh]; ring

/-- Sharpness witness for `abs_stepFwdDiff_sub_deriv_le` on `t ↦ t ^ 2 / 2`, where `M₂ = 1`
and the error equals `h / 2` identically. -/
theorem stepFwdDiff_quadratic_sharp_witness (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |stepFwdDiff h (fun t : ℝ ↦ t ^ 2 / 2) x - deriv (fun t : ℝ ↦ t ^ 2 / 2) x| =
      1 / 2 * h := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  rw [hd.deriv, stepFwdDiff_apply]
  have hne : h ≠ 0 := ne_of_gt hh
  rw [show ((x + h) ^ 2 / 2 - x ^ 2 / 2) / h - x = h / 2 by field_simp [hne]; ring,
    abs_of_pos (by linarith)]
  ring

/-- Sharpness witness for `abs_stepCentralDiff_sub_deriv_le` on `t ↦ t ^ 3 / 6`, where `M₃ = 1`
and the error equals `h ^ 2 / 6` identically. -/
theorem stepCentralDiff_cubic_sharp_witness (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |stepCentralDiff h (fun t : ℝ ↦ t ^ 3 / 6) x - deriv (fun t : ℝ ↦ t ^ 3 / 6) x| =
      1 / 6 * h ^ 2 := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
    convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
  rw [hd.deriv, stepCentralDiff_apply]
  have hne : h ≠ 0 := ne_of_gt hh
  rw [show ((x + h) ^ 3 / 6 - (x - h) ^ 3 / 6) / (2 * h) - x ^ 2 / 2 = h ^ 2 / 6 by
    field_simp [hne]; ring, abs_of_pos (by positivity)]
  ring

/-- Sharpness witness for `abs_stepSecondDiff_sub_iteratedDeriv_two_le` on `t ↦ t ^ 4 / 24`,
where `M₄ = 1` and the error equals `h ^ 2 / 12` identically. -/
theorem stepSecondDiff_quartic_sharp_witness (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |stepSecondDiff h (fun t : ℝ ↦ t ^ 4 / 24) x -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4 / 24) x| =
      1 / 12 * h ^ 2 := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 4 / 24) = fun t : ℝ ↦ t ^ 3 / 6 := by
    funext t
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4 / 24) x = x ^ 2 / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (show HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (x ^ 2 / 2) x by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring).deriv
  rw [hd2, stepSecondDiff_apply]
  have hne : h ≠ 0 := ne_of_gt hh
  rw [show ((x + h) ^ 4 / 24 - 2 * (x ^ 4 / 24) + (x - h) ^ 4 / 24) / h ^ 2 - x ^ 2 / 2 =
    h ^ 2 / 12 by field_simp [hne]; ring, abs_of_pos (by positivity)]
  ring

/-- Concrete non-vacuity witness for `discreteGreen_1d_dirichlet` on a 3-interval unit grid. -/
theorem discreteGreen_1d_witness :
    let u : ℕ → ℝ := fun j ↦ (j : ℝ) * (3 - (j : ℝ))
    u 0 = 0 ∧ u 3 = 0 ∧
      ∑ j ∈ Finset.Ico 1 3, u j * (-gridSecondDiff 1 u j) = 8 ∧
      ∑ j ∈ Finset.range 3, gridFwdDiff 1 u j * gridFwdDiff 1 u j = 8 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco]; simp [gridSecondDiff_apply]; norm_num
  · simp [Finset.sum_range_succ, gridFwdDiff_apply]; norm_num

/-- Concrete 2D non-vacuity witness for `discreteMinPrinciple_box` on the box `[0, 2]²` with
unit step `h = 1`, zero-order coefficient `c ≡ 4`, and interior point `(1, 1)` attaining
`-Δ₁ u(1, 1) + 4 u(1, 1) = 0`. -/
theorem discreteMinPrinciple_box_witness :
    let N : Fin 2 → ℕ := fun _ ↦ 2
    let u : (Fin 2 → ℕ) → ℝ := fun x ↦ if x 0 = 1 ∧ x 1 = 1 then 1 else 2
    let c : (Fin 2 → ℕ) → ℝ := fun _ ↦ 4
    (∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ -gridLaplacian 1 u x + c x * u x) ∧
      (∀ x, (∀ i, x i ≤ N i) → (∃ i, x i = 0 ∨ x i = N i) → 0 ≤ u x) ∧
      (∀ x, (∀ i, x i ≤ N i) → 0 ≤ u x) := by
  intro N u c
  have hint : ∀ x, (∀ i, 1 ≤ x i ∧ x i < N i) → 0 ≤ -gridLaplacian 1 u x + c x * u x := by
    intro x hx
    have hx0 : x 0 = 1 := by have := hx 0; simp only [N] at this; omega
    have hx1 : x 1 = 1 := by have := hx 1; simp only [N] at this; omega
    simp only [gridLaplacian_apply, gridSecondDiffCoord_apply, Fin.sum_univ_two, c, u,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hx0, hx1]
    norm_num
  have hbd : ∀ x, (∀ i, x i ≤ N i) → (∃ i, x i = 0 ∨ x i = N i) → 0 ≤ u x := by
    intro x _ _; dsimp only [u]; split_ifs <;> norm_num
  refine ⟨hint, hbd, ?_⟩
  exact discreteMinPrinciple_box (h := 1) one_pos (fun _ _ ↦ by norm_num) hint hbd

end Witnesses

end DiscreteCalculus
