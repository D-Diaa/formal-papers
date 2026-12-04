module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered Half-Grid Operators, Smoothness, Product Rules, and Uniform Nodes

This module defines the fundamental 1D staggered half-grid operators on `ℝ → ℝ` at uniform step
size `h`:

1. Half-step coordinate shifts `halfShiftPos`, `halfShiftNeg` and translation operators
   `staggeredShiftPos`, `staggeredShiftNeg`.
2. Staggered midpoint average `staggeredAvg` ($A_h u(x) = \frac{1}{2}(u(x+h/2)+u(x-h/2))$) and
   central divided difference `staggeredDiff` ($D_h u(x) = (u(x+h/2)-u(x-h/2))/h$).
3. Linearity (`add`, `sub`, `const_mul`, `const` and iterated linearity), commutation, `ContDiff`
   and `iteratedDeriv` commutation, product rules (`staggeredAvg_mul`, `staggeredDiff_mul`,
   `staggeredDiff_mul_shiftNeg`, `staggeredDiff_mul_shiftPos`), quadratic identities, double-average
   vs. second-difference identity, and pointwise Jensen square inequality `sq_staggeredAvg_le`.
4. Uniform primal nodes `uniformStaggeredNode`, dual midpoints `uniformStaggeredMid`, and finite
   uniform grid sets `uniformStaggeredPrimal` and `uniformStaggeredDual`.

## Main declarations

* `NumericalAnalysis.halfShiftPos`, `NumericalAnalysis.halfShiftNeg`,
  `NumericalAnalysis.staggeredShiftPos`, `NumericalAnalysis.staggeredShiftNeg`,
  `NumericalAnalysis.staggeredAvg`, `NumericalAnalysis.staggeredDiff`.
* `NumericalAnalysis.staggeredAvg_mul`, `NumericalAnalysis.staggeredDiff_mul`,
  `NumericalAnalysis.staggeredAvg_sq_sub_staggeredDiff_sq`, `NumericalAnalysis.sq_staggeredAvg_le`,
  `NumericalAnalysis.staggeredDiff_mul_shiftNeg`, `NumericalAnalysis.staggeredDiff_mul_shiftPos`,
  `NumericalAnalysis.two_mul_staggeredShiftPos_mul_staggeredDiff`,
  `NumericalAnalysis.two_mul_staggeredShiftNeg_mul_staggeredDiff`.
* `NumericalAnalysis.uniformStaggeredNode`, `NumericalAnalysis.uniformStaggeredMid`,
  `NumericalAnalysis.uniformStaggeredPrimal`, `NumericalAnalysis.uniformStaggeredDual`.
-/

@[expose] public section

open Finset

namespace NumericalAnalysis

/-! ### 1. Half-Grid Shifts, Averaging, and Divided-Difference Operators -/

section StaggeredOperators

/-- Forward half-step coordinate shift $x \mapsto x + h/2$. -/
noncomputable def halfShiftPos (h x : ℝ) : ℝ := x + h / 2

theorem halfShiftPos_def (h : ℝ) : halfShiftPos h = fun x ↦ x + h / 2 := rfl

@[simp, grind =]
theorem halfShiftPos_apply (h x : ℝ) : halfShiftPos h x = x + h / 2 := rfl

/-- Backward half-step coordinate shift $x \mapsto x - h/2$. -/
noncomputable def halfShiftNeg (h x : ℝ) : ℝ := x - h / 2

theorem halfShiftNeg_def (h : ℝ) : halfShiftNeg h = fun x ↦ x - h / 2 := rfl

@[simp, grind =]
theorem halfShiftNeg_apply (h x : ℝ) : halfShiftNeg h x = x - h / 2 := rfl

theorem halfShiftPos_halfShiftNeg (h x : ℝ) : halfShiftPos h (halfShiftNeg h x) = x := by
  simp only [halfShiftPos_apply, halfShiftNeg_apply]; ring

theorem halfShiftNeg_halfShiftPos (h x : ℝ) : halfShiftNeg h (halfShiftPos h x) = x := by
  simp only [halfShiftPos_apply, halfShiftNeg_apply]; ring

theorem halfShiftPos_injective (h : ℝ) : Function.Injective (halfShiftPos h) :=
  fun x₁ x₂ hab ↦ by linarith [halfShiftPos_apply h x₁, halfShiftPos_apply h x₂, hab]

theorem halfShiftNeg_injective (h : ℝ) : Function.Injective (halfShiftNeg h) :=
  fun x₁ x₂ hab ↦ by linarith [halfShiftNeg_apply h x₁, halfShiftNeg_apply h x₂, hab]

/-- Forward half-step translation operator $(s_+ u)(x) = u(x + h/2)$. -/
noncomputable def staggeredShiftPos (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u (x + h / 2)

theorem staggeredShiftPos_def (h : ℝ) (u : ℝ → ℝ) :
    staggeredShiftPos h u = fun x ↦ u (x + h / 2) := rfl

@[simp, grind =]
theorem staggeredShiftPos_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredShiftPos h u x = u (x + h / 2) := rfl

/-- Backward half-step translation operator $(s_- u)(x) = u(x - h/2)$. -/
noncomputable def staggeredShiftNeg (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u (x - h / 2)

theorem staggeredShiftNeg_def (h : ℝ) (u : ℝ → ℝ) :
    staggeredShiftNeg h u = fun x ↦ u (x - h / 2) := rfl

@[simp, grind =]
theorem staggeredShiftNeg_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredShiftNeg h u x = u (x - h / 2) := rfl

/-- Staggered midpoint average operator $(A_h u)(x) = \frac{1}{2}(u(x + h/2) + u(x - h/2))$. -/
noncomputable def staggeredAvg (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x + h / 2) + u (x - h / 2)) / 2

theorem staggeredAvg_def (h : ℝ) (u : ℝ → ℝ) :
    staggeredAvg h u = fun x ↦ (u (x + h / 2) + u (x - h / 2)) / 2 := rfl

@[simp, grind =]
theorem staggeredAvg_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h u x = (u (x + h / 2) + u (x - h / 2)) / 2 := rfl

/-- Staggered central divided difference operator
$(D_h u)(x) = \frac{u(x + h/2) - u(x - h/2)}{h}$. -/
noncomputable def staggeredDiff (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x + h / 2) - u (x - h / 2)) / h

theorem staggeredDiff_def (h : ℝ) (u : ℝ → ℝ) :
    staggeredDiff h u = fun x ↦ (u (x + h / 2) - u (x - h / 2)) / h := rfl

@[simp, grind =]
theorem staggeredDiff_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h u x = (u (x + h / 2) - u (x - h / 2)) / h := rfl

theorem staggeredAvg_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h (fun y ↦ u y + v y) x = staggeredAvg h u x + staggeredAvg h v x := by
  simp only [staggeredAvg_apply]; ring

theorem staggeredAvg_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h (fun y ↦ u y - v y) x = staggeredAvg h u x - staggeredAvg h v x := by
  simp only [staggeredAvg_apply]; ring

theorem staggeredAvg_const_mul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h (fun y ↦ c * u y) x = c * staggeredAvg h u x := by
  simp only [staggeredAvg_apply]; ring

theorem staggeredAvg_const (h c x : ℝ) : staggeredAvg h (fun _ ↦ c) x = c := by
  simp only [staggeredAvg_apply]; ring

theorem staggeredDiff_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ u y + v y) x = staggeredDiff h u x + staggeredDiff h v x := by
  simp only [staggeredDiff_apply]; ring

theorem staggeredDiff_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ u y - v y) x = staggeredDiff h u x - staggeredDiff h v x := by
  simp only [staggeredDiff_apply]; ring

theorem staggeredDiff_const_mul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ c * u y) x = c * staggeredDiff h u x := by
  simp only [staggeredDiff_apply]; ring

theorem staggeredDiff_const (h c x : ℝ) : staggeredDiff h (fun _ ↦ c) x = 0 := by
  simp only [staggeredDiff_apply, sub_self, zero_div]

theorem staggeredShiftPos_staggeredShiftNeg (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredShiftPos h (staggeredShiftNeg h u) x = u x := by
  simp only [staggeredShiftPos_apply, staggeredShiftNeg_apply, add_sub_cancel_right]

theorem staggeredShiftNeg_staggeredShiftPos (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredShiftNeg h (staggeredShiftPos h u) x = u x := by
  simp only [staggeredShiftNeg_apply, staggeredShiftPos_apply, sub_add_cancel]

theorem staggeredAvg_iterate_sub (m : ℕ) (h : ℝ) (u v : ℝ → ℝ) :
    (staggeredAvg h)^[m] (fun y ↦ u y - v y) =
      fun y ↦ (staggeredAvg h)^[m] u y - (staggeredAvg h)^[m] v y := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    have hfun : staggeredAvg h (fun y ↦ u y - v y) =
        fun y ↦ staggeredAvg h u y - staggeredAvg h v y := funext (staggeredAvg_sub h u v)
    rw [hfun]
    exact ih (staggeredAvg h u) (staggeredAvg h v)

theorem staggeredDiff_iterate_sub (n : ℕ) (h : ℝ) (u v : ℝ → ℝ) :
    (staggeredDiff h)^[n] (fun y ↦ u y - v y) =
      fun y ↦ (staggeredDiff h)^[n] u y - (staggeredDiff h)^[n] v y := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have hfun : staggeredDiff h (fun y ↦ u y - v y) =
        fun y ↦ staggeredDiff h u y - staggeredDiff h v y := funext (staggeredDiff_sub h u v)
    rw [hfun]
    exact ih (staggeredDiff h u) (staggeredDiff h v)

theorem staggeredAvg_staggeredDiff (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h (staggeredDiff h u) x = staggeredDiff h (staggeredAvg h u) x := by
  simp only [staggeredAvg_apply, staggeredDiff_apply]
  rw [show x + h / 2 - h / 2 = x by ring, show x - h / 2 + h / 2 = x by ring,
    show x - h / 2 - h / 2 = x - h by ring, show x + h / 2 + h / 2 = x + h by ring]
  ring

theorem contDiff_staggeredShiftPos {n : ℕ} (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (staggeredShiftPos h u) := by
  rw [staggeredShiftPos_def]
  exact hu.comp (contDiff_id.add contDiff_const)

theorem contDiff_staggeredShiftNeg {n : ℕ} (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (staggeredShiftNeg h u) := by
  rw [staggeredShiftNeg_def]
  exact hu.comp (contDiff_id.sub contDiff_const)

theorem contDiff_staggeredAvg {n : ℕ} (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (staggeredAvg h u) := by
  rw [staggeredAvg_def]
  simp_rw [div_eq_mul_inv]
  exact ((hu.comp (contDiff_id.add contDiff_const)).add
    (hu.comp (contDiff_id.sub contDiff_const))).mul contDiff_const

theorem contDiff_staggeredDiff {n : ℕ} (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (staggeredDiff h u) := by
  rw [staggeredDiff_def]
  simp_rw [div_eq_mul_inv]
  exact ((hu.comp (contDiff_id.add contDiff_const)).sub
    (hu.comp (contDiff_id.sub contDiff_const))).mul contDiff_const

theorem contDiff_staggeredAvg_iterate {n : ℕ} (m : ℕ) (h : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n ((staggeredAvg h)^[m] u) := by
  induction m generalizing u with
  | zero => exact hu
  | succ m ih => exact ih (contDiff_staggeredAvg h hu)

theorem contDiff_staggeredDiff_iterate {n : ℕ} (k : ℕ) (h : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n ((staggeredDiff h)^[k] u) := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih => exact ih (contDiff_staggeredDiff h hu)

theorem iteratedDeriv_staggeredShiftPos (k : ℕ) (h : ℝ) (u : ℝ → ℝ) :
    iteratedDeriv k (staggeredShiftPos h u) = staggeredShiftPos h (iteratedDeriv k u) := by
  rw [staggeredShiftPos_def, iteratedDeriv_comp_add_const]; rfl

theorem iteratedDeriv_staggeredShiftNeg (k : ℕ) (h : ℝ) (u : ℝ → ℝ) :
    iteratedDeriv k (staggeredShiftNeg h u) = staggeredShiftNeg h (iteratedDeriv k u) := by
  rw [staggeredShiftNeg_def, iteratedDeriv_comp_sub_const]; rfl

theorem iteratedDeriv_staggeredAvg (k : ℕ) (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    iteratedDeriv k (staggeredAvg h u) = staggeredAvg h (iteratedDeriv k u) := by
  ext x
  rw [staggeredAvg_def, iteratedDeriv_div_const]
  have h1 : ContDiffAt ℝ k (fun y ↦ u (y + h / 2)) x :=
    (hu.comp (contDiff_id.add contDiff_const)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun y ↦ u (y - h / 2)) x :=
    (hu.comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
  rfl

theorem iteratedDeriv_staggeredDiff (k : ℕ) (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    iteratedDeriv k (staggeredDiff h u) = staggeredDiff h (iteratedDeriv k u) := by
  ext x
  rw [staggeredDiff_def, iteratedDeriv_div_const]
  have h1 : ContDiffAt ℝ k (fun y ↦ u (y + h / 2)) x :=
    (hu.comp (contDiff_id.add contDiff_const)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun y ↦ u (y - h / 2)) x :=
    (hu.comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
  rfl

theorem iteratedDeriv_staggeredAvg_iterate (k m : ℕ) (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    iteratedDeriv k ((staggeredAvg h)^[m] u) = (staggeredAvg h)^[m] (iteratedDeriv k u) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih (contDiff_staggeredAvg h hu), iteratedDeriv_staggeredAvg k h hu]

theorem iteratedDeriv_staggeredDiff_iterate (k n : ℕ) (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    iteratedDeriv k ((staggeredDiff h)^[n] u) = (staggeredDiff h)^[n] (iteratedDeriv k u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih (contDiff_staggeredDiff h hu), iteratedDeriv_staggeredDiff k h hu]

/-- Staggered product rule for the averaging operator:
$A_h(uv) = (A_h u)(A_h v) + \frac{h^2}{4} (D_h u)(D_h v)$. -/
theorem staggeredAvg_mul {h : ℝ} (hh : h ≠ 0) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredAvg h (fun y ↦ u y * v y) x =
      staggeredAvg h u x * staggeredAvg h v x +
        (h ^ 2 / 4) * staggeredDiff h u x * staggeredDiff h v x := by
  simp only [staggeredAvg_apply, staggeredDiff_apply]
  field_simp [hh]; ring

/-- Staggered symmetric Leibniz product rule for the difference operator:
$D_h(uv) = (D_h u)(A_h v) + (A_h u)(D_h v)$. -/
theorem staggeredDiff_mul (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ u y * v y) x =
      staggeredDiff h u x * staggeredAvg h v x + staggeredAvg h u x * staggeredDiff h v x := by
  simp only [staggeredAvg_apply, staggeredDiff_apply]; ring

/-- Relation between double average and second difference:
$A_h^2 u - \frac{h^2}{4} D_h^2 u = u$. -/
theorem staggeredAvg_sq_sub_staggeredDiff_sq {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) (x : ℝ) :
    (staggeredAvg h)^[2] u x - (h ^ 2 / 4) * (staggeredDiff h)^[2] u x = u x := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    staggeredAvg_apply, staggeredDiff_apply]
  rw [show x + h / 2 - h / 2 = x by ring, show x - h / 2 + h / 2 = x by ring,
    show x - h / 2 - h / 2 = x - h by ring, show x + h / 2 + h / 2 = x + h by ring]
  field_simp [hh]; ring

/-- Pointwise quadratic Jensen inequality for the staggered average operator:
$(A_h u)^2 \le A_h(u^2)$. -/
theorem sq_staggeredAvg_le (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    (staggeredAvg h u x) ^ 2 ≤ staggeredAvg h (fun y ↦ u y ^ 2) x := by
  simp only [staggeredAvg_apply]
  nlinarith [sq_nonneg (u (x + h / 2) - u (x - h / 2))]

/-- Asymmetric staggered Leibniz rule with trailing negative shift:
$D_h(uv) = (D_h u)(s_- v) + (s_+ u)(D_h v)$. -/
theorem staggeredDiff_mul_shiftNeg (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ u y * v y) x =
      staggeredDiff h u x * staggeredShiftNeg h v x +
        staggeredShiftPos h u x * staggeredDiff h v x := by
  simp only [staggeredDiff_apply, staggeredShiftNeg_apply, staggeredShiftPos_apply]; ring

/-- Asymmetric staggered Leibniz rule with leading positive shift:
$D_h(uv) = (D_h u)(s_+ v) + (s_- u)(D_h v)$. -/
theorem staggeredDiff_mul_shiftPos (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff h (fun y ↦ u y * v y) x =
      staggeredDiff h u x * staggeredShiftPos h v x +
        staggeredShiftNeg h u x * staggeredDiff h v x := by
  simp only [staggeredDiff_apply, staggeredShiftNeg_apply, staggeredShiftPos_apply]; ring

/-- Quadratic forward-shift identity $2 (s_+ u)(D_h u) = D_h(u^2) + h (D_h u)^2$. -/
theorem two_mul_staggeredShiftPos_mul_staggeredDiff {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) (x : ℝ) :
    2 * staggeredShiftPos h u x * staggeredDiff h u x =
      staggeredDiff h (fun y ↦ u y ^ 2) x + h * staggeredDiff h u x ^ 2 := by
  simp only [staggeredShiftPos_apply, staggeredDiff_apply]
  field_simp [hh]; ring

/-- Quadratic backward-shift identity $2 (s_- u)(D_h u) = D_h(u^2) - h (D_h u)^2$. -/
theorem two_mul_staggeredShiftNeg_mul_staggeredDiff {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ) (x : ℝ) :
    2 * staggeredShiftNeg h u x * staggeredDiff h u x =
      staggeredDiff h (fun y ↦ u y ^ 2) x - h * staggeredDiff h u x ^ 2 := by
  simp only [staggeredShiftNeg_apply, staggeredDiff_apply]
  field_simp [hh]; ring

end StaggeredOperators

/-! ### 2. Uniform Primal Nodes and Dual Midpoints -/

section UniformNodes

/-- Uniform primal grid node $x_0 + n h$. -/
noncomputable def uniformStaggeredNode (x₀ h : ℝ) (n : ℕ) : ℝ := x₀ + (n : ℝ) * h

theorem uniformStaggeredNode_def (x₀ h : ℝ) :
    uniformStaggeredNode x₀ h = fun n : ℕ ↦ x₀ + (n : ℝ) * h := rfl

@[simp, grind =]
theorem uniformStaggeredNode_apply (x₀ h : ℝ) (n : ℕ) :
    uniformStaggeredNode x₀ h n = x₀ + (n : ℝ) * h := rfl

/-- Uniform dual midpoint $x_0 + (n + 1/2) h$. -/
noncomputable def uniformStaggeredMid (x₀ h : ℝ) (n : ℕ) : ℝ := x₀ + ((n : ℝ) + 1 / 2) * h

theorem uniformStaggeredMid_def (x₀ h : ℝ) :
    uniformStaggeredMid x₀ h = fun n : ℕ ↦ x₀ + ((n : ℝ) + 1 / 2) * h := rfl

@[simp, grind =]
theorem uniformStaggeredMid_apply (x₀ h : ℝ) (n : ℕ) :
    uniformStaggeredMid x₀ h n = x₀ + ((n : ℝ) + 1 / 2) * h := rfl

theorem uniformStaggeredNode_injective (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (uniformStaggeredNode x₀ h) := by
  intro a b hab
  simp only [uniformStaggeredNode_apply, add_right_inj] at hab
  exact Nat.cast_injective (mul_right_cancel₀ hh hab)

theorem uniformStaggeredMid_injective (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (uniformStaggeredMid x₀ h) := by
  intro a b hab
  simp only [uniformStaggeredMid_apply, add_right_inj] at hab
  have hcast : (a : ℝ) = b := by linarith [mul_right_cancel₀ hh hab]
  exact Nat.cast_injective hcast

/-- Finite uniform primal grid $\{x_0 + j h : a \le j \le b\}$. -/
noncomputable def uniformStaggeredPrimal (x₀ h : ℝ) (a b : ℕ) : Finset ℝ :=
  (Finset.Icc a b).image (uniformStaggeredNode x₀ h)

theorem uniformStaggeredPrimal_def (x₀ h : ℝ) (a b : ℕ) :
    uniformStaggeredPrimal x₀ h a b = (Finset.Icc a b).image (uniformStaggeredNode x₀ h) := rfl

@[simp, grind =]
theorem mem_uniformStaggeredPrimal_iff {x₀ h : ℝ} {a b : ℕ} {x : ℝ} :
    x ∈ uniformStaggeredPrimal x₀ h a b ↔ ∃ j ∈ Finset.Icc a b, uniformStaggeredNode x₀ h j = x :=
  Finset.mem_image

/-- Finite uniform dual grid $\{x_0 + (j + 1/2) h : a \le j \le b\}$. -/
noncomputable def uniformStaggeredDual (x₀ h : ℝ) (a b : ℕ) : Finset ℝ :=
  (Finset.Icc a b).image (uniformStaggeredMid x₀ h)

theorem uniformStaggeredDual_def (x₀ h : ℝ) (a b : ℕ) :
    uniformStaggeredDual x₀ h a b = (Finset.Icc a b).image (uniformStaggeredMid x₀ h) := rfl

@[simp, grind =]
theorem mem_uniformStaggeredDual_iff {x₀ h : ℝ} {a b : ℕ} {y : ℝ} :
    y ∈ uniformStaggeredDual x₀ h a b ↔ ∃ j ∈ Finset.Icc a b, uniformStaggeredMid x₀ h j = y :=
  Finset.mem_image

theorem sum_uniformStaggeredPrimal (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (a b : ℕ) (f : ℝ → ℝ) :
    ∑ x ∈ uniformStaggeredPrimal x₀ h a b, f x =
      ∑ j ∈ Finset.Icc a b, f (uniformStaggeredNode x₀ h j) := by
  rw [uniformStaggeredPrimal_def]
  exact Finset.sum_image fun _ _ _ _ hab ↦ uniformStaggeredNode_injective x₀ hh hab

theorem sum_uniformStaggeredDual (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (a b : ℕ) (f : ℝ → ℝ) :
    ∑ y ∈ uniformStaggeredDual x₀ h a b, f y =
      ∑ j ∈ Finset.Icc a b, f (uniformStaggeredMid x₀ h j) := by
  rw [uniformStaggeredDual_def]
  exact Finset.sum_image fun _ _ _ _ hab ↦ uniformStaggeredMid_injective x₀ hh hab

end UniformNodes

end NumericalAnalysis
