/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Smooth Squared Softplus Penalty Functions

Calculus and convexity preservation for the smooth squared softplus penalty kernel
`t ↦ (Real.softplus t) ^ 2` applied to scalar and vector-valued convex inequality constraints,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar squared softplus kernel**: strict positivity (`PaperLib.Optimization.softplus_sq_pos`),
   exact derivative (`PaperLib.Optimization.hasDerivAt_softplus_sq`), strict monotonicity
   (`PaperLib.Optimization.strictMono_softplus_sq`), and global convexity on `ℝ`
   (`PaperLib.Optimization.convexOn_softplus_sq`).
2. **Convexity under composition and finite sums**: convexity of `x ↦ Real.softplus (φ x)` and
   `x ↦ (Real.softplus (φ x)) ^ 2` for convex `φ`
   (`PaperLib.Optimization.convexOn_softplus_comp`,
   `PaperLib.Optimization.convexOn_softplus_sq_comp`), finite-sum penalties over arbitrary
   `Finset` index sets (`PaperLib.Optimization.convexOn_finset_sum_softplus_sq`), and
   `EuclideanSpace ℝ ι` vector-valued convex constraints
   (`PaperLib.Optimization.convexOn_sum_softplus_sq`).
3. **Fréchet derivative chain rules**: exact Fréchet derivatives for single squared softplus
   compositions (`PaperLib.Optimization.hasFDerivAt_softplus_sq_comp`) and finite sums
   (`PaperLib.Optimization.hasFDerivAt_finset_sum_softplus_sq`).

## Main results

* `PaperLib.Optimization.softplus_sq_pos`: `(Real.softplus t) ^ 2 > 0` for all `t : ℝ`.
* `PaperLib.Optimization.hasDerivAt_softplus_sq`: derivative
  `2 * Real.softplus t * (Real.exp t / (1 + Real.exp t))`.
* `PaperLib.Optimization.strictMono_softplus_sq`: strict monotonicity of
  `t ↦ (Real.softplus t) ^ 2`.
* `PaperLib.Optimization.convexOn_softplus_sq`: global convexity of `t ↦ (Real.softplus t) ^ 2`.
* `PaperLib.Optimization.convexOn_softplus_comp`: convexity of `x ↦ Real.softplus (φ x)`.
* `PaperLib.Optimization.convexOn_softplus_sq_comp`: convexity of
  `x ↦ (Real.softplus (φ x)) ^ 2`.
* `PaperLib.Optimization.convexOn_finset_sum_softplus_sq`: convexity of finite sums of squared
  softplus penalties over a `Finset`.
* `PaperLib.Optimization.convexOn_sum_softplus_sq`: convexity of `EuclideanSpace ℝ ι` squared
  softplus sums.
* `PaperLib.Optimization.hasFDerivAt_softplus_sq_comp`: Fréchet derivative chain rule for
  `y ↦ (Real.softplus (φ y)) ^ 2`.
* `PaperLib.Optimization.hasFDerivAt_finset_sum_softplus_sq`: Fréchet derivative chain rule for
  finite sums `y ↦ ∑ i ∈ s, (Real.softplus (g i y)) ^ 2`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  `doi:10.1007/978-1-4419-8853-9`.
-/

public section

noncomputable section

namespace PaperLib.Optimization

/-! ### Scalar Squared Softplus Kernel -/

section ScalarKernel

/-- The squared softplus kernel `(Real.softplus t) ^ 2` is strictly positive everywhere on `ℝ`. -/
theorem softplus_sq_pos (t : ℝ) : 0 < (Real.softplus t) ^ 2 :=
  sq_pos_of_pos (Real.softplus_pos t)

/-- Derivative of `t ↦ (Real.softplus t) ^ 2`:
`d/dt (Real.softplus t) ^ 2 = 2 * Real.softplus t * (Real.exp t / (1 + Real.exp t))`. -/
theorem hasDerivAt_softplus_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.softplus s) ^ 2)
      (2 * Real.softplus t * (Real.exp t / (1 + Real.exp t))) t := by
  convert (Real.hasDerivAt_softplus t).pow 2 using 1
  ring

/-- The squared softplus kernel `t ↦ (Real.softplus t) ^ 2` is strictly increasing on `ℝ`. -/
theorem strictMono_softplus_sq : StrictMono (fun t : ℝ ↦ (Real.softplus t) ^ 2) := by
  intro a b hab
  have hlt : Real.softplus a < Real.softplus b := Real.strictMono_softplus hab
  have hpos : 0 < Real.softplus a := Real.softplus_pos a
  exact sq_lt_sq' (by linarith) hlt

/-- The squared softplus kernel `t ↦ (Real.softplus t) ^ 2` is convex on `ℝ`. -/
theorem convexOn_softplus_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (Real.softplus t) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := Real.convexOn_softplus.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hsq : (Real.softplus (a * x + b * y)) ^ 2 ≤
      (a * Real.softplus x + b * Real.softplus y) ^ 2 :=
    pow_le_pow_left₀ (Real.softplus_nonneg _) hconv 2
  have hquad : (a * Real.softplus x + b * Real.softplus y) ^ 2 ≤
      a * (Real.softplus x) ^ 2 + b * (Real.softplus y) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.softplus x - Real.softplus y))]
  exact hsq.trans hquad

end ScalarKernel

/-! ### Convexity Under Composition and Finite Sums -/

section Convexity

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- Composition of `Real.softplus` with a convex function `φ` on `C` is convex on `C`. -/
theorem convexOn_softplus_comp {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) :
    ConvexOn ℝ C (fun x ↦ Real.softplus (φ x)) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmono : Real.softplus (φ (a • x + b • y)) ≤ Real.softplus (a * φ x + b * φ y) :=
    Real.strictMono_softplus.monotone (by simpa only [smul_eq_mul] using hφ.2 hx hy ha hb hab)
  have hconv := Real.convexOn_softplus.2 (Set.mem_univ (φ x)) (Set.mem_univ (φ y)) ha hb hab
  simpa only [smul_eq_mul] using hmono.trans hconv

/-- Composition of `t ↦ (Real.softplus t) ^ 2` with a convex function `φ` on `C` is convex on
`C`. -/
theorem convexOn_softplus_sq_comp {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) :
    ConvexOn ℝ C (fun x ↦ (Real.softplus (φ x)) ^ 2) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomp := (convexOn_softplus_comp hφ).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hcomp ⊢
  have hsq : (Real.softplus (φ (a • x + b • y))) ^ 2 ≤
      (a * Real.softplus (φ x) + b * Real.softplus (φ y)) ^ 2 :=
    pow_le_pow_left₀ (Real.softplus_nonneg _) hcomp 2
  have hquad : (a * Real.softplus (φ x) + b * Real.softplus (φ y)) ^ 2 ≤
      a * (Real.softplus (φ x)) ^ 2 + b * (Real.softplus (φ y)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (Real.softplus (φ x) - Real.softplus (φ y)))]
  exact hsq.trans hquad

/-- Finite sum of squared softplus penalties `x ↦ ∑ i ∈ s, (Real.softplus (g i x)) ^ 2` is
convex on any convex set `C` on which each constraint `g i` (`i ∈ s`) is convex. -/
theorem convexOn_finset_sum_softplus_sq {ι : Type*} (s : Finset ι) {C : Set E}
    {g : ι → E → ℝ} (hC : Convex ℝ C) (hg : ∀ i ∈ s, ConvexOn ℝ C (g i)) :
    ConvexOn ℝ C (fun x ↦ ∑ i ∈ s, (Real.softplus (g i x)) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hC
  | @insert a s ha ih =>
    have hterm : ConvexOn ℝ C (fun x ↦ (Real.softplus (g a x)) ^ 2) :=
      convexOn_softplus_sq_comp (hg a (Finset.mem_insert_self a s))
    have hrest : ConvexOn ℝ C (fun x ↦ ∑ i ∈ s, (Real.softplus (g i x)) ^ 2) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert hterm.add hrest using 1
    ext x
    rw [Pi.add_apply, Finset.sum_insert ha]

/-- Sum of squared softplus penalties `x ↦ ∑ i, (Real.softplus (g x i)) ^ 2` is convex on any
convex set `C` on which each coordinate `x ↦ g x i` is convex. -/
theorem convexOn_sum_softplus_sq {ι : Type*} [Fintype ι] {C : Set E}
    {g : E → EuclideanSpace ℝ ι} (hC : Convex ℝ C)
    (hg : ∀ i : ι, ConvexOn ℝ C (fun x ↦ g x i)) :
    ConvexOn ℝ C (fun x ↦ ∑ i : ι, (Real.softplus (g x i)) ^ 2) :=
  convexOn_finset_sum_softplus_sq Finset.univ hC fun i _ ↦ hg i

end Convexity

/-! ### Fréchet Derivative Chain Rules -/

section FDeriv

/-- Exact Fréchet derivative of `y ↦ (Real.softplus (φ y)) ^ 2` at `x` when `φ` has Fréchet
derivative `φ'` at `x`. -/
theorem hasFDerivAt_softplus_sq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x : E} (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (fun y ↦ (Real.softplus (φ y)) ^ 2)
      ((2 * Real.softplus (φ x) * (Real.exp (φ x) / (1 + Real.exp (φ x)))) • φ') x :=
  HasDerivAt.comp_hasFDerivAt x (hasDerivAt_softplus_sq (φ x)) hφ

/-- Exact Fréchet derivative of the finite-sum squared softplus penalty
`y ↦ ∑ i ∈ s, (Real.softplus (g i y)) ^ 2` at `x` when each `g i` (`i ∈ s`) has Fréchet
derivative `g' i` at `x`. -/
theorem hasFDerivAt_finset_sum_softplus_sq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, (Real.softplus (g i y)) ^ 2)
      (∑ i ∈ s, (2 * Real.softplus (g i x) * (Real.exp (g i x) / (1 + Real.exp (g i x)))) •
        g' i) x :=
  HasFDerivAt.fun_sum fun i hi ↦ hasFDerivAt_softplus_sq_comp (hg i hi)

end FDeriv

end PaperLib.Optimization
