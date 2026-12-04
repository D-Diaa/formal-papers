/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Piecewise-Linear Calculus of the Leaky ReLU Activation Function

Extends `Real.leakyRelu` (from `PaperLib.Analysis.Approximation.ActivationLipschitz`) and
`Real.relu` (from `PaperLib.Analysis.Approximation.BarronRidge`) with its piecewise-linear
decomposition, positive homogeneity, continuity, measurability, weak/piecewise derivative
`Real.leakyReluDeriv`, and classical differentiability away from the origin.

## Main declarations

* Piecewise-linear decomposition and regularity: `Real.leakyRelu_eq_linear_add_max`,
  `Real.leakyRelu_zero_eq_relu`, `Real.leakyRelu_of_nonneg`, `Real.leakyRelu_of_nonpos`,
  `Real.leakyRelu_mul_nonneg`, `Real.abs_leakyRelu_le_max`,
  `Real.abs_leakyRelu_le_of_abs_le_one`, `Real.abs_leakyRelu_le`, `Real.continuous_leakyRelu`,
  `Real.measurable_leakyRelu`.
* Piecewise derivative: `Real.leakyReluDeriv`, `Real.leakyReluDeriv_def`,
  `Real.leakyReluDeriv_of_pos`, `Real.leakyReluDeriv_of_nonpos`,
  `Real.leakyReluDeriv_eq_add_indicator`, `Real.leakyReluDeriv_mul_self`,
  `Real.leakyReluDeriv_mem_Icc`, `Real.abs_leakyReluDeriv_le_max`,
  `Real.abs_leakyReluDeriv_le_of_abs_le_one`, `Real.abs_leakyReluDeriv_le`,
  `Real.measurable_leakyReluDeriv`.
* Differentiability away from zero: `Real.hasDerivAt_leakyRelu_of_pos`,
  `Real.hasDerivAt_leakyRelu_of_neg`, `Real.hasDerivAt_leakyRelu_of_ne_zero`,
  `Real.deriv_leakyRelu_of_ne_zero`.

## Axioms

All proofs use only standard Lean axioms.
-/

public section

namespace Real

/-! ### 1. Piecewise-Linear Structure and Regularity of `Real.leakyRelu` -/

/-- For `α ≤ 1`, `Real.leakyRelu α` agrees with the identity on `[0, ∞)`. -/
theorem leakyRelu_of_nonneg {α x : ℝ} (hα : α ≤ 1) (hx : 0 ≤ x) : leakyRelu α x = x := by
  rw [leakyRelu_def]
  exact max_eq_left (by nlinarith)

/-- For `α ≤ 1`, `Real.leakyRelu α` equals `α * x` on `(-∞, 0]`. -/
theorem leakyRelu_of_nonpos {α x : ℝ} (hα : α ≤ 1) (hx : x ≤ 0) : leakyRelu α x = α * x := by
  rw [leakyRelu_def]
  exact max_eq_right (by nlinarith)

/-- Linear-plus-ReLU decomposition `leakyRelu α x = α * x + (1 - α) * max x 0` for `α ≤ 1`. -/
theorem leakyRelu_eq_linear_add_max {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    leakyRelu α x = α * x + (1 - α) * max x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [leakyRelu_of_nonneg hα hx, max_eq_left hx]
    ring
  · rw [leakyRelu_of_nonpos hα hx, max_eq_right hx]
    ring

/-- At slope `α = 0`, `Real.leakyRelu 0` coincides with `Real.relu`. -/
theorem leakyRelu_zero_eq_relu (x : ℝ) : leakyRelu 0 x = relu x := by
  rw [leakyRelu_def, relu_def, zero_mul, max_comm]

/-- Positive homogeneity of `Real.leakyRelu α` for any slope `α : ℝ` and scalar `c ≥ 0`. -/
theorem leakyRelu_mul_nonneg {α c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyRelu α (c * x) = c * leakyRelu α x := by
  rw [leakyRelu_def, leakyRelu_def, mul_max_of_nonneg x (α * x) hc, mul_left_comm]

/-- General pointwise magnitude bound `|leakyRelu α x| ≤ max 1 |α| * |x|` for any `α : ℝ`. -/
theorem abs_leakyRelu_le_max (α x : ℝ) : |leakyRelu α x| ≤ max 1 |α| * |x| := by
  rw [leakyRelu_def]
  rcases le_total (α * x) x with h | h
  · rw [max_eq_left h]
    calc |x| = 1 * |x| := (one_mul |x|).symm
      _ ≤ max 1 |α| * |x| := mul_le_mul_of_nonneg_right (le_max_left 1 |α|) (abs_nonneg x)
  · rw [max_eq_right h, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 |α|) (abs_nonneg x)

/-- Pointwise magnitude bound `|leakyRelu α x| ≤ |x|` for `|α| ≤ 1`. -/
theorem abs_leakyRelu_le_of_abs_le_one {α : ℝ} (hα : |α| ≤ 1) (x : ℝ) :
    |leakyRelu α x| ≤ |x| := by
  have h := abs_leakyRelu_le_max α x
  rwa [max_eq_left hα, one_mul] at h

/-- Pointwise magnitude bound `|leakyRelu α x| ≤ |x|` for `0 ≤ α ≤ 1`. -/
theorem abs_leakyRelu_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    |leakyRelu α x| ≤ |x| :=
  abs_leakyRelu_le_of_abs_le_one (abs_le.mpr ⟨by linarith, hα1⟩) x

/-- `Real.leakyRelu α` is continuous on `ℝ` for every slope `α : ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  have heq : leakyRelu α = fun x ↦ max x (α * x) := funext (leakyRelu_def α)
  rw [heq]
  exact continuous_id.max (continuous_const.mul continuous_id)

/-- `Real.leakyRelu α` is Borel measurable on `ℝ` for every slope `α : ℝ`. -/
theorem measurable_leakyRelu (α : ℝ) : Measurable (leakyRelu α) :=
  (continuous_leakyRelu α).measurable

/-! ### 2. Piecewise Derivative of `Real.leakyRelu` -/

/-- The piecewise derivative of `Real.leakyRelu α`, taking the value `1` on `(0, ∞)` and `α`
on `(-∞, 0]`. -/
noncomputable def leakyReluDeriv (α x : ℝ) : ℝ :=
  if 0 < x then 1 else α

/-- Definitional unfolding of `Real.leakyReluDeriv`. -/
theorem leakyReluDeriv_def (α x : ℝ) : leakyReluDeriv α x = if 0 < x then 1 else α := by
  rfl

/-- Evaluation of `Real.leakyReluDeriv` on positive inputs. -/
@[simp]
theorem leakyReluDeriv_of_pos {α x : ℝ} (hx : 0 < x) : leakyReluDeriv α x = 1 := by
  rw [leakyReluDeriv_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- Evaluation of `Real.leakyReluDeriv` on nonpositive inputs. -/
@[simp]
theorem leakyReluDeriv_of_nonpos {α x : ℝ} (hx : x ≤ 0) : leakyReluDeriv α x = α := by
  rw [leakyReluDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))]

/-- Indicator representation
`leakyReluDeriv α x = α + (1 - α) * (Set.Ioi 0).indicator (fun _ ↦ 1) x`. -/
theorem leakyReluDeriv_eq_add_indicator (α x : ℝ) :
    leakyReluDeriv α x = α + (1 - α) * (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : 0 < x
  · rw [leakyReluDeriv_of_pos hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    ring
  · rw [leakyReluDeriv_of_nonpos (not_lt.mp hx), Set.indicator_of_notMem (by simpa using hx)]
    ring

/-- Euler identity `x * leakyReluDeriv α x = leakyRelu α x` for `α ≤ 1`. -/
theorem leakyReluDeriv_mul_self {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    x * leakyReluDeriv α x = leakyRelu α x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [leakyReluDeriv_of_pos hx, leakyRelu_of_nonneg hα hx.le, mul_one]
  · rw [leakyReluDeriv_of_nonpos hx, leakyRelu_of_nonpos hα hx, mul_comm]

/-- For `α ≤ 1`, `Real.leakyReluDeriv α x` lies in `[α, 1]`. -/
theorem leakyReluDeriv_mem_Icc {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    leakyReluDeriv α x ∈ Set.Icc α 1 := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [leakyReluDeriv_of_pos hx]
    exact ⟨hα, le_rfl⟩
  · rw [leakyReluDeriv_of_nonpos hx]
    exact ⟨le_rfl, hα⟩

/-- General pointwise bound `|leakyReluDeriv α x| ≤ max 1 |α|` for any `α : ℝ`. -/
theorem abs_leakyReluDeriv_le_max (α x : ℝ) : |leakyReluDeriv α x| ≤ max 1 |α| := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [leakyReluDeriv_of_pos hx, abs_one]
    exact le_max_left 1 |α|
  · rw [leakyReluDeriv_of_nonpos hx]
    exact le_max_right 1 |α|

/-- For `|α| ≤ 1`, `|leakyReluDeriv α x| ≤ 1` everywhere on `ℝ`. -/
theorem abs_leakyReluDeriv_le_of_abs_le_one {α : ℝ} (hα : |α| ≤ 1) (x : ℝ) :
    |leakyReluDeriv α x| ≤ 1 := by
  have h := abs_leakyReluDeriv_le_max α x
  rwa [max_eq_left hα] at h

/-- For `0 ≤ α ≤ 1`, `|leakyReluDeriv α x| ≤ 1` everywhere on `ℝ`. -/
theorem abs_leakyReluDeriv_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    |leakyReluDeriv α x| ≤ 1 :=
  abs_leakyReluDeriv_le_of_abs_le_one (abs_le.mpr ⟨by linarith, hα1⟩) x

/-- `Real.leakyReluDeriv α` is Borel measurable on `ℝ` for every slope `α : ℝ`. -/
theorem measurable_leakyReluDeriv (α : ℝ) : Measurable (leakyReluDeriv α) := by
  have heq : leakyReluDeriv α = fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then (1 : ℝ) else α := by
    ext x
    simp [leakyReluDeriv_def]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-! ### 3. Classical Differentiability Away from the Origin -/

/-- For `α ≤ 1`, `Real.leakyRelu α` has derivative `1` at every positive point `x > 0`. -/
theorem hasDerivAt_leakyRelu_of_pos {α x : ℝ} (hα : α ≤ 1) (hx : 0 < x) :
    HasDerivAt (leakyRelu α) 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact leakyRelu_of_nonneg hα (Set.mem_Ioi.mp hy).le

/-- For `α ≤ 1`, `Real.leakyRelu α` has derivative `α` at every negative point `x < 0`. -/
theorem hasDerivAt_leakyRelu_of_neg {α x : ℝ} (hα : α ≤ 1) (hx : x < 0) :
    HasDerivAt (leakyRelu α) α x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact leakyRelu_of_nonpos hα (Set.mem_Iio.mp hy).le

/-- For `α ≤ 1`, `Real.leakyRelu α` has derivative `leakyReluDeriv α x` at every nonzero
point `x ≠ 0`. -/
theorem hasDerivAt_leakyRelu_of_ne_zero {α x : ℝ} (hα : α ≤ 1) (hx : x ≠ 0) :
    HasDerivAt (leakyRelu α) (leakyReluDeriv α x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [leakyReluDeriv_of_nonpos hneg.le]
    exact hasDerivAt_leakyRelu_of_neg hα hneg
  · rw [leakyReluDeriv_of_pos hpos]
    exact hasDerivAt_leakyRelu_of_pos hα hpos

/-- For `α ≤ 1`, `deriv (Real.leakyRelu α) x = leakyReluDeriv α x` for every `x ≠ 0`. -/
theorem deriv_leakyRelu_of_ne_zero {α x : ℝ} (hα : α ≤ 1) (hx : x ≠ 0) :
    deriv (leakyRelu α) x = leakyReluDeriv α x :=
  (hasDerivAt_leakyRelu_of_ne_zero hα hx).deriv

end Real
