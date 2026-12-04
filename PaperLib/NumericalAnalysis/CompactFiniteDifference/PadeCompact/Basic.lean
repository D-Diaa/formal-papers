module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Padé Compact Operators and Exact Polynomial Reproduction

This module defines the 1D and 2D fourth-order Padé / compact finite-difference operators,
third-order one-sided boundary closures, and symmetric tridiagonal Padé matrices, and proves
their linearity, symmetries, stencil identities, and exactness on polynomials:

1. **Compact and one-sided difference operators**: `centeredDiff1D`, `centeredDiff2D1D`,
   `compactSecondDeriv`, `padeCompactOp`, `centeredDiffX`, `centeredDiffY`, `compactMixedDeriv`,
   `oneSidedFirstDeriv3`, `oneSidedSecondDeriv3`, `padeTridiagMatrix`, and
   `padeSecondDerivMatrix`.
2. **Exact polynomial annihilation and reproduction**: exactness of `padeCompactOp` on
   polynomials of degree $\le 4$, `compactSecondDeriv` on polynomials of degree $\le 5$,
   `compactMixedDeriv` on bivariate monomials $x^a y^b$ with $a \le 2$ or $b \le 2$ (covering all
   bivariate polynomials of total degree $\le 5$), and `oneSidedFirstDeriv3` /
   `oneSidedSecondDeriv3` on polynomials of degrees $\le 3$ and $\le 4$.

## Main declarations

* `NumericalAnalysis.centeredDiff1D`, `NumericalAnalysis.centeredDiff2D1D`,
  `NumericalAnalysis.compactSecondDeriv`, `NumericalAnalysis.padeCompactOp`,
  `NumericalAnalysis.centeredDiffX`, `NumericalAnalysis.centeredDiffY`,
  `NumericalAnalysis.compactMixedDeriv`, `NumericalAnalysis.oneSidedFirstDeriv3`,
  `NumericalAnalysis.oneSidedSecondDeriv3`, `NumericalAnalysis.padeTridiagMatrix`,
  `NumericalAnalysis.padeSecondDerivMatrix`.
* `NumericalAnalysis.padeCompactOp_polynomial`, `NumericalAnalysis.compactSecondDeriv_polynomial`,
  `NumericalAnalysis.compactMixedDeriv_monomial`,
  `NumericalAnalysis.compactMixedDeriv_bivariatePoly`,
  `NumericalAnalysis.oneSidedFirstDeriv3_polynomial`,
  `NumericalAnalysis.oneSidedSecondDeriv3_polynomial`.
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Compact and One-Sided Finite-Difference Operators -/

section Operators

/-- Second-order 1D centered first-difference quotient `(u (x + h) - u (x - h)) / (2 * h)`. -/
noncomputable def centeredDiff1D (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x + h) - u (x - h)) / (2 * h)

theorem centeredDiff1D_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h u x = (u (x + h) - u (x - h)) / (2 * h) := rfl

@[simp, grind =]
theorem centeredDiff1D_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h u x = (u (x + h) - u (x - h)) / (2 * h) := rfl

/-- Step-reflection symmetry of `centeredDiff1D`. -/
theorem centeredDiff1D_neg_step (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D (-h) u x = centeredDiff1D h u x := by
  simp only [centeredDiff1D_apply, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Relation between `centeredDiff1D` and `oddAvgDiff`. -/
theorem centeredDiff1D_eq_oddAvgDiff_div (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h u x = oddAvgDiff h u x / h := by
  rw [centeredDiff1D_def, oddAvgDiff_def, smul_eq_mul]
  ring

/-- Additivity of `centeredDiff1D`. -/
theorem centeredDiff1D_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h (fun y ↦ u y + v y) x = centeredDiff1D h u x + centeredDiff1D h v x := by
  simp only [centeredDiff1D_apply]
  ring

/-- Subtractivity of `centeredDiff1D`. -/
theorem centeredDiff1D_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h (fun y ↦ u y - v y) x = centeredDiff1D h u x - centeredDiff1D h v x := by
  simp only [centeredDiff1D_apply]
  ring

/-- Scalar homogeneity of `centeredDiff1D`. -/
theorem centeredDiff1D_smul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff1D h (fun y ↦ c * u y) x = c * centeredDiff1D h u x := by
  simp only [centeredDiff1D_apply]
  ring

/-- Annihilation of constants by `centeredDiff1D`. -/
theorem centeredDiff1D_const (h c x : ℝ) :
    centeredDiff1D h (fun _ ↦ c) x = 0 := by
  simp only [centeredDiff1D_apply]
  ring

/-- Second-order 1D centered second-difference quotient
`(u (x + h) - 2 * u x + u (x - h)) / h ^ 2`. -/
noncomputable def centeredDiff2D1D (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x + h) - 2 * u x + u (x - h)) / h ^ 2

theorem centeredDiff2D1D_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h u x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := rfl

@[simp, grind =]
theorem centeredDiff2D1D_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h u x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := rfl

/-- Step-reflection symmetry of `centeredDiff2D1D`. -/
theorem centeredDiff2D1D_neg_step (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D (-h) u x = centeredDiff2D1D h u x := by
  simp only [centeredDiff2D1D_apply, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Relation between `centeredDiff2D1D` and `evenCenteredDiff 1`. -/
theorem centeredDiff2D1D_eq_evenCenteredDiff_div (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h u x = evenCenteredDiff 1 h u x / h ^ 2 := by
  rw [centeredDiff2D1D_def, evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat]

/-- Additivity of `centeredDiff2D1D`. -/
theorem centeredDiff2D1D_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h (fun y ↦ u y + v y) x = centeredDiff2D1D h u x + centeredDiff2D1D h v x := by
  simp only [centeredDiff2D1D_apply]
  ring

/-- Subtractivity of `centeredDiff2D1D`. -/
theorem centeredDiff2D1D_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h (fun y ↦ u y - v y) x = centeredDiff2D1D h u x - centeredDiff2D1D h v x := by
  simp only [centeredDiff2D1D_apply]
  ring

/-- Scalar homogeneity of `centeredDiff2D1D`. -/
theorem centeredDiff2D1D_smul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredDiff2D1D h (fun y ↦ c * u y) x = c * centeredDiff2D1D h u x := by
  simp only [centeredDiff2D1D_apply]
  ring

/-- Annihilation of constants by `centeredDiff2D1D`. -/
theorem centeredDiff2D1D_const (h c x : ℝ) :
    centeredDiff2D1D h (fun _ ↦ c) x = 0 := by
  simp only [centeredDiff2D1D_apply]
  ring

/-- Fourth-order compact second-derivative operator
`2 * centeredDiff2D1D h u x - centeredDiff1D h u' x`. -/
noncomputable def compactSecondDeriv (h : ℝ) (u u' : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * centeredDiff2D1D h u x - centeredDiff1D h u' x

theorem compactSecondDeriv_def (h : ℝ) (u u' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv h u u' x = 2 * centeredDiff2D1D h u x - centeredDiff1D h u' x := rfl

@[simp, grind =]
theorem compactSecondDeriv_apply (h : ℝ) (u u' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv h u u' x =
      2 * ((u (x + h) - 2 * u x + u (x - h)) / h ^ 2) -
        (u' (x + h) - u' (x - h)) / (2 * h) := rfl

/-- Step-reflection symmetry of `compactSecondDeriv`. -/
theorem compactSecondDeriv_neg_step (h : ℝ) (u u' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv (-h) u u' x = compactSecondDeriv h u u' x := by
  rw [compactSecondDeriv_def, compactSecondDeriv_def,
    centeredDiff2D1D_neg_step, centeredDiff1D_neg_step]

/-- Additivity of `compactSecondDeriv`. -/
theorem compactSecondDeriv_add (h : ℝ) (u₁ u₂ u₁' u₂' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv h (fun y ↦ u₁ y + u₂ y) (fun y ↦ u₁' y + u₂' y) x =
      compactSecondDeriv h u₁ u₁' x + compactSecondDeriv h u₂ u₂' x := by
  simp only [compactSecondDeriv_apply]
  ring

/-- Subtractivity of `compactSecondDeriv`. -/
theorem compactSecondDeriv_sub (h : ℝ) (u₁ u₂ u₁' u₂' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv h (fun y ↦ u₁ y - u₂ y) (fun y ↦ u₁' y - u₂' y) x =
      compactSecondDeriv h u₁ u₁' x - compactSecondDeriv h u₂ u₂' x := by
  simp only [compactSecondDeriv_apply]
  ring

/-- Scalar homogeneity of `compactSecondDeriv`. -/
theorem compactSecondDeriv_smul (h c : ℝ) (u u' : ℝ → ℝ) (x : ℝ) :
    compactSecondDeriv h (fun y ↦ c * u y) (fun y ↦ c * u' y) x =
      c * compactSecondDeriv h u u' x := by
  simp only [compactSecondDeriv_apply]
  ring

/-- Annihilation of constants by `compactSecondDeriv`. -/
theorem compactSecondDeriv_const (h c x : ℝ) :
    compactSecondDeriv h (fun _ ↦ c) (fun _ ↦ 0) x = 0 := by
  simp only [compactSecondDeriv_apply]
  ring

/-- Fourth-order Padé tridiagonal averaging operator
`w x + (h ^ 2 / 6) * centeredDiff2D1D h w x`. -/
noncomputable def padeCompactOp (h : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x + (h ^ 2 / 6) * centeredDiff2D1D h w x

theorem padeCompactOp_def (h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h w x = w x + (h ^ 2 / 6) * centeredDiff2D1D h w x := rfl

@[simp, grind =]
theorem padeCompactOp_apply (h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h w x =
      w x + (h ^ 2 / 6) * ((w (x + h) - 2 * w x + w (x - h)) / h ^ 2) := rfl

/-- Three-point `(1/6, 2/3, 1/6)` stencil form of `padeCompactOp` for `h ≠ 0`. -/
theorem padeCompactOp_eq_stencil {h : ℝ} (hh : h ≠ 0) (w : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h w x = (1 / 6) * w (x - h) + (2 / 3) * w x + (1 / 6) * w (x + h) := by
  simp only [padeCompactOp_apply]
  field_simp [hh]
  ring

/-- Step-reflection symmetry of `padeCompactOp`. -/
theorem padeCompactOp_neg_step (h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    padeCompactOp (-h) w x = padeCompactOp h w x := by
  simp only [padeCompactOp_apply, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Additivity of `padeCompactOp`. -/
theorem padeCompactOp_add (h : ℝ) (w₁ w₂ : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h (fun y ↦ w₁ y + w₂ y) x = padeCompactOp h w₁ x + padeCompactOp h w₂ x := by
  simp only [padeCompactOp_apply]
  ring

/-- Subtractivity of `padeCompactOp`. -/
theorem padeCompactOp_sub (h : ℝ) (w₁ w₂ : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h (fun y ↦ w₁ y - w₂ y) x = padeCompactOp h w₁ x - padeCompactOp h w₂ x := by
  simp only [padeCompactOp_apply]
  ring

/-- Scalar homogeneity of `padeCompactOp`. -/
theorem padeCompactOp_smul (h c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    padeCompactOp h (fun y ↦ c * w y) x = c * padeCompactOp h w x := by
  simp only [padeCompactOp_apply]
  ring

/-- Reproduction of constants by `padeCompactOp`. -/
theorem padeCompactOp_const (h c x : ℝ) :
    padeCompactOp h (fun _ ↦ c) x = c := by
  simp only [padeCompactOp_apply]
  ring

/-- Second-order centered difference in the first variable on `ℝ → ℝ → ℝ`. -/
noncomputable def centeredDiffX (hx : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (u (x + hx) y - u (x - hx) y) / (2 * hx)

theorem centeredDiffX_def (hx : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx u x y = (u (x + hx) y - u (x - hx) y) / (2 * hx) := rfl

@[simp, grind =]
theorem centeredDiffX_apply (hx : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx u x y = (u (x + hx) y - u (x - hx) y) / (2 * hx) := rfl

/-- Additivity of `centeredDiffX`. -/
theorem centeredDiffX_add (hx : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx (fun s t ↦ u s t + v s t) x y =
      centeredDiffX hx u x y + centeredDiffX hx v x y := by
  simp only [centeredDiffX_apply]
  ring

/-- Subtractivity of `centeredDiffX`. -/
theorem centeredDiffX_sub (hx : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx (fun s t ↦ u s t - v s t) x y =
      centeredDiffX hx u x y - centeredDiffX hx v x y := by
  simp only [centeredDiffX_apply]
  ring

/-- Scalar homogeneity of `centeredDiffX`. -/
theorem centeredDiffX_smul (hx c : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx (fun s t ↦ c * u s t) x y = c * centeredDiffX hx u x y := by
  simp only [centeredDiffX_apply]
  ring

/-- Annihilation of constants by `centeredDiffX`. -/
theorem centeredDiffX_const (hx c x y : ℝ) :
    centeredDiffX hx (fun _ _ ↦ c) x y = 0 := by
  simp only [centeredDiffX_apply]
  ring

/-- Second-order centered difference in the second variable on `ℝ → ℝ → ℝ`. -/
noncomputable def centeredDiffY (hy : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (u x (y + hy) - u x (y - hy)) / (2 * hy)

theorem centeredDiffY_def (hy : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffY hy u x y = (u x (y + hy) - u x (y - hy)) / (2 * hy) := rfl

@[simp, grind =]
theorem centeredDiffY_apply (hy : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffY hy u x y = (u x (y + hy) - u x (y - hy)) / (2 * hy) := rfl

/-- Additivity of `centeredDiffY`. -/
theorem centeredDiffY_add (hy : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffY hy (fun s t ↦ u s t + v s t) x y =
      centeredDiffY hy u x y + centeredDiffY hy v x y := by
  simp only [centeredDiffY_apply]
  ring

/-- Subtractivity of `centeredDiffY`. -/
theorem centeredDiffY_sub (hy : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffY hy (fun s t ↦ u s t - v s t) x y =
      centeredDiffY hy u x y - centeredDiffY hy v x y := by
  simp only [centeredDiffY_apply]
  ring

/-- Scalar homogeneity of `centeredDiffY`. -/
theorem centeredDiffY_smul (hy c : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffY hy (fun s t ↦ c * u s t) x y = c * centeredDiffY hy u x y := by
  simp only [centeredDiffY_apply]
  ring

/-- Annihilation of constants by `centeredDiffY`. -/
theorem centeredDiffY_const (hy c x y : ℝ) :
    centeredDiffY hy (fun _ _ ↦ c) x y = 0 := by
  simp only [centeredDiffY_apply]
  ring

/-- Commutativity of `centeredDiffX` and `centeredDiffY`. -/
theorem centeredDiffX_centeredDiffY_comm (hx hy : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    centeredDiffX hx (centeredDiffY hy u) x y = centeredDiffY hy (centeredDiffX hx u) x y := by
  simp only [centeredDiffX_apply, centeredDiffY_apply]
  ring

/-- Fourth-order compact mixed-derivative operator
`centeredDiffX hx uy x y + centeredDiffY hy ux x y - centeredDiffX hx (centeredDiffY hy u) x y`. -/
noncomputable def compactMixedDeriv (hx hy : ℝ) (u ux uy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  centeredDiffX hx uy x y + centeredDiffY hy ux x y - centeredDiffX hx (centeredDiffY hy u) x y

theorem compactMixedDeriv_def (hx hy : ℝ) (u ux uy : ℝ → ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy u ux uy x y =
      centeredDiffX hx uy x y + centeredDiffY hy ux x y -
        centeredDiffX hx (centeredDiffY hy u) x y := rfl

@[simp, grind =]
theorem compactMixedDeriv_apply (hx hy : ℝ) (u ux uy : ℝ → ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy u ux uy x y =
      (uy (x + hx) y - uy (x - hx) y) / (2 * hx) +
        (ux x (y + hy) - ux x (y - hy)) / (2 * hy) -
        ((u (x + hx) (y + hy) - u (x + hx) (y - hy)) / (2 * hy) -
          (u (x - hx) (y + hy) - u (x - hx) (y - hy)) / (2 * hy)) / (2 * hx) := rfl

/-- Additivity of `compactMixedDeriv`. -/
theorem compactMixedDeriv_add (hx hy : ℝ) (u₁ u₂ ux₁ ux₂ uy₁ uy₂ : ℝ → ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy (fun s t ↦ u₁ s t + u₂ s t) (fun s t ↦ ux₁ s t + ux₂ s t)
        (fun s t ↦ uy₁ s t + uy₂ s t) x y =
      compactMixedDeriv hx hy u₁ ux₁ uy₁ x y + compactMixedDeriv hx hy u₂ ux₂ uy₂ x y := by
  simp only [compactMixedDeriv_apply]
  ring

/-- Subtractivity of `compactMixedDeriv`. -/
theorem compactMixedDeriv_sub (hx hy : ℝ) (u₁ u₂ ux₁ ux₂ uy₁ uy₂ : ℝ → ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy (fun s t ↦ u₁ s t - u₂ s t) (fun s t ↦ ux₁ s t - ux₂ s t)
        (fun s t ↦ uy₁ s t - uy₂ s t) x y =
      compactMixedDeriv hx hy u₁ ux₁ uy₁ x y - compactMixedDeriv hx hy u₂ ux₂ uy₂ x y := by
  simp only [compactMixedDeriv_apply]
  ring

/-- Scalar homogeneity of `compactMixedDeriv`. -/
theorem compactMixedDeriv_smul (hx hy c : ℝ) (u ux uy : ℝ → ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy (fun s t ↦ c * u s t) (fun s t ↦ c * ux s t)
        (fun s t ↦ c * uy s t) x y =
      c * compactMixedDeriv hx hy u ux uy x y := by
  simp only [compactMixedDeriv_apply]
  ring

/-- Annihilation of constants by `compactMixedDeriv`. -/
theorem compactMixedDeriv_const (hx hy c x y : ℝ) :
    compactMixedDeriv hx hy (fun _ _ ↦ c) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y = 0 := by
  simp only [compactMixedDeriv_apply]
  ring

/-- Exact error factorization of `compactMixedDeriv` on separable functions `f s * g t`. -/
theorem compactMixedDeriv_separable_error (hx hy : ℝ) (f f' g g' : ℝ → ℝ) (x y : ℝ) :
    compactMixedDeriv hx hy (fun s t ↦ f s * g t) (fun s t ↦ f' s * g t)
        (fun s t ↦ f s * g' t) x y - f' x * g' y =
      -((centeredDiff1D hx f x - f' x) * (centeredDiff1D hy g y - g' y)) := by
  simp only [compactMixedDeriv_apply, centeredDiff1D_apply]
  ring

/-- Third-order four-point one-sided first-derivative boundary operator. -/
noncomputable def oneSidedFirstDeriv3 (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-11 * u x + 18 * u (x + h) - 9 * u (x + 2 * h) + 2 * u (x + 3 * h)) / (6 * h)

theorem oneSidedFirstDeriv3_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedFirstDeriv3 h u x =
      (-11 * u x + 18 * u (x + h) - 9 * u (x + 2 * h) + 2 * u (x + 3 * h)) / (6 * h) := rfl

@[simp, grind =]
theorem oneSidedFirstDeriv3_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedFirstDeriv3 h u x =
      (-11 * u x + 18 * u (x + h) - 9 * u (x + 2 * h) + 2 * u (x + 3 * h)) / (6 * h) := rfl

/-- Additivity of `oneSidedFirstDeriv3`. -/
theorem oneSidedFirstDeriv3_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    oneSidedFirstDeriv3 h (fun y ↦ u y + v y) x =
      oneSidedFirstDeriv3 h u x + oneSidedFirstDeriv3 h v x := by
  simp only [oneSidedFirstDeriv3_apply]
  ring

/-- Subtractivity of `oneSidedFirstDeriv3`. -/
theorem oneSidedFirstDeriv3_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    oneSidedFirstDeriv3 h (fun y ↦ u y - v y) x =
      oneSidedFirstDeriv3 h u x - oneSidedFirstDeriv3 h v x := by
  simp only [oneSidedFirstDeriv3_apply]
  ring

/-- Scalar homogeneity of `oneSidedFirstDeriv3`. -/
theorem oneSidedFirstDeriv3_smul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedFirstDeriv3 h (fun y ↦ c * u y) x = c * oneSidedFirstDeriv3 h u x := by
  simp only [oneSidedFirstDeriv3_apply]
  ring

/-- Annihilation of constants by `oneSidedFirstDeriv3`. -/
theorem oneSidedFirstDeriv3_const (h c x : ℝ) :
    oneSidedFirstDeriv3 h (fun _ ↦ c) x = 0 := by
  simp only [oneSidedFirstDeriv3_apply]
  ring

/-- Third-order five-point one-sided second-derivative boundary operator. -/
noncomputable def oneSidedSecondDeriv3 (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (35 * u x - 104 * u (x + h) + 114 * u (x + 2 * h) - 56 * u (x + 3 * h) +
    11 * u (x + 4 * h)) / (12 * h ^ 2)

theorem oneSidedSecondDeriv3_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedSecondDeriv3 h u x =
      (35 * u x - 104 * u (x + h) + 114 * u (x + 2 * h) - 56 * u (x + 3 * h) +
        11 * u (x + 4 * h)) / (12 * h ^ 2) := rfl

@[simp, grind =]
theorem oneSidedSecondDeriv3_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedSecondDeriv3 h u x =
      (35 * u x - 104 * u (x + h) + 114 * u (x + 2 * h) - 56 * u (x + 3 * h) +
        11 * u (x + 4 * h)) / (12 * h ^ 2) := rfl

/-- Additivity of `oneSidedSecondDeriv3`. -/
theorem oneSidedSecondDeriv3_add (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    oneSidedSecondDeriv3 h (fun y ↦ u y + v y) x =
      oneSidedSecondDeriv3 h u x + oneSidedSecondDeriv3 h v x := by
  simp only [oneSidedSecondDeriv3_apply]
  ring

/-- Subtractivity of `oneSidedSecondDeriv3`. -/
theorem oneSidedSecondDeriv3_sub (h : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    oneSidedSecondDeriv3 h (fun y ↦ u y - v y) x =
      oneSidedSecondDeriv3 h u x - oneSidedSecondDeriv3 h v x := by
  simp only [oneSidedSecondDeriv3_apply]
  ring

/-- Scalar homogeneity of `oneSidedSecondDeriv3`. -/
theorem oneSidedSecondDeriv3_smul (h c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    oneSidedSecondDeriv3 h (fun y ↦ c * u y) x = c * oneSidedSecondDeriv3 h u x := by
  simp only [oneSidedSecondDeriv3_apply]
  ring

/-- Annihilation of constants by `oneSidedSecondDeriv3`. -/
theorem oneSidedSecondDeriv3_const (h c x : ℝ) :
    oneSidedSecondDeriv3 h (fun _ ↦ c) x = 0 := by
  simp only [oneSidedSecondDeriv3_apply]
  ring

/-- Symmetric tridiagonal Padé matrix on `Fin N` with `2 / 3` on the main diagonal and `1 / 6` on
the super- and sub-diagonals. -/
noncomputable def padeTridiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 / 3 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 6 else 0

theorem padeTridiagMatrix_def (N : ℕ) :
    padeTridiagMatrix N = Matrix.of fun i j ↦
      if i = j then 2 / 3 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 6 else 0 := rfl

@[simp, grind =]
theorem padeTridiagMatrix_apply (N : ℕ) (i j : Fin N) :
    padeTridiagMatrix N i j =
      if i = j then 2 / 3 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 6 else 0 := rfl

/-- Symmetry of `padeTridiagMatrix`. -/
theorem isSymm_padeTridiagMatrix (N : ℕ) : (padeTridiagMatrix N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [padeTridiagMatrix_apply]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | omega

/-- Symmetric tridiagonal fourth-order Padé second-derivative matrix on `Fin N` with `5 / 6` on
the main diagonal and `1 / 12` on the super- and sub-diagonals. -/
noncomputable def padeSecondDerivMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 5 / 6 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 12 else 0

theorem padeSecondDerivMatrix_def (N : ℕ) :
    padeSecondDerivMatrix N = Matrix.of fun i j ↦
      if i = j then 5 / 6 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 12 else 0 := rfl

@[simp, grind =]
theorem padeSecondDerivMatrix_apply (N : ℕ) (i j : Fin N) :
    padeSecondDerivMatrix N i j =
      if i = j then 5 / 6 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 12 else 0 := rfl

/-- Symmetry of `padeSecondDerivMatrix`. -/
theorem isSymm_padeSecondDerivMatrix (N : ℕ) : (padeSecondDerivMatrix N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [padeSecondDerivMatrix_apply]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | omega

end Operators

/-! ### 2. Exact Polynomial Annihilation and Reproduction -/

section PolynomialExactness

private theorem deriv_monomial_eq (d : ℕ) :
    deriv (fun t : ℝ ↦ t ^ d) = fun t : ℝ ↦ (d : ℝ) * t ^ (d - 1) := by
  ext t
  exact (hasDerivAt_pow d t).deriv

private theorem iteratedDeriv_two_monomial_eq (d : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) x = (d : ℝ) * ((d : ℝ) - 1) * x ^ (d - 2) := by
  rw [iteratedDeriv_pow]
  rcases d with _ | _ | d
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial]
    push_cast
    ring

/-- Monomial exactness of `padeCompactOp` on `t ^ d` for `d ≤ 4`. -/
theorem padeCompactOp_monomial {d : ℕ} (hd : d ≤ 4) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    padeCompactOp h (deriv (fun t : ℝ ↦ t ^ d)) x = centeredDiff1D h (fun t : ℝ ↦ t ^ d) x := by
  rw [deriv_monomial_eq]
  simp only [padeCompactOp_apply, centeredDiff1D_apply]
  rcases d with _ | _ | _ | _ | _ | d
  · norm_num
  · simp only [Nat.sub_self, pow_zero]; push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · omega

/-- Polynomial exactness of `padeCompactOp` on all real polynomials of degree `≤ 4`. -/
theorem padeCompactOp_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 4)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    padeCompactOp h (deriv (fun t ↦ p.eval t)) x = centeredDiff1D h (fun t ↦ p.eval t) x := by
  have hp_sum : (fun t ↦ p.eval t) = fun t ↦ ∑ k ∈ Finset.range 5, p.coeff k * t ^ k :=
    funext fun t ↦ p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t
  have hderiv : deriv (fun t ↦ p.eval t) =
      fun t ↦ ∑ k ∈ Finset.range 5, p.coeff k * deriv (fun s : ℝ ↦ s ^ k) t := by
    rw [hp_sum]
    ext t
    rw [deriv_fun_sum (fun k _ ↦ (differentiableAt_pow k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ ↦ deriv_const_mul _ (differentiableAt_pow k)
  rw [hderiv, hp_sum]
  have hind : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ 4) →
      padeCompactOp h (fun t ↦ ∑ k ∈ s, p.coeff k * deriv (fun r : ℝ ↦ r ^ k) t) x =
        centeredDiff1D h (fun t ↦ ∑ k ∈ s, p.coeff k * t ^ k) x := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [padeCompactOp_add, centeredDiff1D_add, padeCompactOp_smul, centeredDiff1D_smul,
        padeCompactOp_monomial (hs k (Finset.mem_insert_self k s)) hh x,
        ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))]
  exact hind (Finset.range 5) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- Monomial exactness of `compactSecondDeriv` on `t ^ d` for `d ≤ 5`. -/
theorem compactSecondDeriv_monomial {d : ℕ} (hd : d ≤ 5) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    compactSecondDeriv h (fun t : ℝ ↦ t ^ d) (deriv (fun t : ℝ ↦ t ^ d)) x =
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) x := by
  rw [deriv_monomial_eq, iteratedDeriv_two_monomial_eq]
  simp only [compactSecondDeriv_apply]
  rcases d with _ | _ | _ | _ | _ | _ | d
  · norm_num
  · simp only [Nat.sub_self, pow_zero]; push_cast; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · omega

/-- Polynomial exactness of `compactSecondDeriv` on all real polynomials of degree `≤ 5`. -/
theorem compactSecondDeriv_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 5)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    compactSecondDeriv h (fun t ↦ p.eval t) (deriv (fun t ↦ p.eval t)) x =
      iteratedDeriv 2 (fun t ↦ p.eval t) x := by
  have hp_sum : (fun t ↦ p.eval t) = fun t ↦ ∑ k ∈ Finset.range 6, p.coeff k * t ^ k :=
    funext fun t ↦ p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t
  have hderiv : deriv (fun t ↦ p.eval t) =
      fun t ↦ ∑ k ∈ Finset.range 6, p.coeff k * deriv (fun s : ℝ ↦ s ^ k) t := by
    rw [hp_sum]
    ext t
    rw [deriv_fun_sum (fun k _ ↦ (differentiableAt_pow k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ ↦ deriv_const_mul _ (differentiableAt_pow k)
  have hid2 : iteratedDeriv 2 (fun t ↦ p.eval t) x =
      ∑ k ∈ Finset.range 6, p.coeff k * iteratedDeriv 2 (fun s : ℝ ↦ s ^ k) x := by
    rw [hp_sum, iteratedDeriv_fun_sum (fun k _ ↦
      (contDiff_const.mul (contDiff_id.pow k)).contDiffAt)]
    exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field _ _
  rw [hid2, hderiv, hp_sum]
  have hind : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ 5) →
      compactSecondDeriv h (fun t ↦ ∑ k ∈ s, p.coeff k * t ^ k)
          (fun t ↦ ∑ k ∈ s, p.coeff k * deriv (fun r : ℝ ↦ r ^ k) t) x =
        ∑ k ∈ s, p.coeff k * iteratedDeriv 2 (fun r : ℝ ↦ r ^ k) x := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [compactSecondDeriv_add, compactSecondDeriv_smul,
        compactSecondDeriv_monomial (hs k (Finset.mem_insert_self k s)) hh x,
        ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))]
  exact hind (Finset.range 6) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

private theorem centeredDiff1D_monomial_le_two {d : ℕ} (hd : d ≤ 2) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centeredDiff1D h (fun t : ℝ ↦ t ^ d) x = (d : ℝ) * x ^ (d - 1) := by
  simp only [centeredDiff1D_apply]
  rcases d with _ | _ | _ | d
  · norm_num
  · simp only [Nat.sub_self, pow_zero]; push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · omega

/-- Bivariate monomial exactness of `compactMixedDeriv` on `s ^ a * t ^ b` whenever `a ≤ 2` or
`b ≤ 2` (in particular for all monomials of total degree `a + b ≤ 5`). -/
theorem compactMixedDeriv_monomial {a b : ℕ} (hab : a ≤ 2 ∨ b ≤ 2)
    {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (x y : ℝ) :
    compactMixedDeriv hx hy (fun s t : ℝ ↦ s ^ a * t ^ b)
        (fun s t ↦ (a : ℝ) * s ^ (a - 1) * t ^ b)
        (fun s t ↦ s ^ a * ((b : ℝ) * t ^ (b - 1))) x y =
      (a : ℝ) * x ^ (a - 1) * ((b : ℝ) * y ^ (b - 1)) := by
  have hsep := compactMixedDeriv_separable_error hx hy (fun s : ℝ ↦ s ^ a)
    (fun s : ℝ ↦ (a : ℝ) * s ^ (a - 1)) (fun t : ℝ ↦ t ^ b)
    (fun t : ℝ ↦ (b : ℝ) * t ^ (b - 1)) x y
  rcases hab with ha | hb
  · rw [centeredDiff1D_monomial_le_two ha hhx x, sub_self, zero_mul, neg_zero, sub_eq_zero] at hsep
    exact hsep
  · rw [centeredDiff1D_monomial_le_two hb hhy y, sub_self, mul_zero, neg_zero, sub_eq_zero] at hsep
    exact hsep

/-- Exactness of `compactMixedDeriv` on arbitrary bivariate polynomials of total degree `≤ 5`. -/
theorem compactMixedDeriv_bivariatePoly {ι : Type*} (s : Finset ι) (deg : ι → ℕ × ℕ)
    (c : ι → ℝ) (hdeg : ∀ m ∈ s, (deg m).1 + (deg m).2 ≤ 5)
    {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (x y : ℝ) :
    compactMixedDeriv hx hy
        (fun ξ η ↦ ∑ m ∈ s, c m * (ξ ^ (deg m).1 * η ^ (deg m).2))
        (fun ξ η ↦ ∑ m ∈ s, c m * ((deg m).1 : ℝ) * ξ ^ ((deg m).1 - 1) * η ^ (deg m).2)
        (fun ξ η ↦ ∑ m ∈ s, c m * (ξ ^ (deg m).1 * (((deg m).2 : ℝ) * η ^ ((deg m).2 - 1))))
        x y =
      ∑ m ∈ s, c m * ((deg m).1 : ℝ) * x ^ ((deg m).1 - 1) *
        (((deg m).2 : ℝ) * y ^ ((deg m).2 - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    simp only [Finset.sum_insert hm, mul_assoc]
    rw [compactMixedDeriv_add, compactMixedDeriv_smul]
    have hab : (deg m).1 ≤ 2 ∨ (deg m).2 ≤ 2 := by
      have h5 := hdeg m (Finset.mem_insert_self m s)
      omega
    have hm_eq := compactMixedDeriv_monomial hab hhx hhy x y
    simp only [mul_assoc] at hm_eq
    have ih_eq := ih (fun m' hm' ↦ hdeg m' (Finset.mem_insert_of_mem hm'))
    simp only [mul_assoc] at ih_eq
    rw [hm_eq, ih_eq]

/-- Monomial exactness of `oneSidedFirstDeriv3` on `t ^ d` for `d ≤ 3`. -/
theorem oneSidedFirstDeriv3_monomial {d : ℕ} (hd : d ≤ 3) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    oneSidedFirstDeriv3 h (fun t : ℝ ↦ t ^ d) x = deriv (fun t : ℝ ↦ t ^ d) x := by
  rw [deriv_monomial_eq]
  simp only [oneSidedFirstDeriv3_apply]
  rcases d with _ | _ | _ | _ | d
  · norm_num
  · simp only [Nat.sub_self, pow_zero]; push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · omega

/-- Polynomial exactness of `oneSidedFirstDeriv3` on all real polynomials of degree `≤ 3`. -/
theorem oneSidedFirstDeriv3_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    oneSidedFirstDeriv3 h (fun t ↦ p.eval t) x = deriv (fun t ↦ p.eval t) x := by
  have hp_sum : (fun t ↦ p.eval t) = fun t ↦ ∑ k ∈ Finset.range 4, p.coeff k * t ^ k :=
    funext fun t ↦ p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t
  rw [hp_sum, deriv_fun_sum (fun k _ ↦ (differentiableAt_pow k).const_mul _)]
  have hind : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ 3) →
      oneSidedFirstDeriv3 h (fun t ↦ ∑ k ∈ s, p.coeff k * t ^ k) x =
        ∑ k ∈ s, deriv (fun t ↦ p.coeff k * t ^ k) x := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [oneSidedFirstDeriv3_add, oneSidedFirstDeriv3_smul,
        oneSidedFirstDeriv3_monomial (hs k (Finset.mem_insert_self k s)) hh x,
        deriv_const_mul _ (differentiableAt_pow k),
        ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))]
  exact hind (Finset.range 4) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- Monomial exactness of `oneSidedSecondDeriv3` on `t ^ d` for `d ≤ 4`. -/
theorem oneSidedSecondDeriv3_monomial {d : ℕ} (hd : d ≤ 4) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    oneSidedSecondDeriv3 h (fun t : ℝ ↦ t ^ d) x = iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) x := by
  rw [iteratedDeriv_two_monomial_eq]
  simp only [oneSidedSecondDeriv3_apply]
  rcases d with _ | _ | _ | _ | _ | d
  · norm_num
  · norm_num; left; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · push_cast; field_simp [hh]; ring
  · omega

/-- Polynomial exactness of `oneSidedSecondDeriv3` on all real polynomials of degree `≤ 4`. -/
theorem oneSidedSecondDeriv3_polynomial (p : Polynomial ℝ) (hp : p.natDegree ≤ 4)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    oneSidedSecondDeriv3 h (fun t ↦ p.eval t) x = iteratedDeriv 2 (fun t ↦ p.eval t) x := by
  have hp_sum : (fun t ↦ p.eval t) = fun t ↦ ∑ k ∈ Finset.range 5, p.coeff k * t ^ k :=
    funext fun t ↦ p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t
  rw [hp_sum, iteratedDeriv_fun_sum (fun k _ ↦
    (contDiff_const.mul (contDiff_id.pow k)).contDiffAt)]
  have hind : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ 4) →
      oneSidedSecondDeriv3 h (fun t ↦ ∑ k ∈ s, p.coeff k * t ^ k) x =
        ∑ k ∈ s, iteratedDeriv 2 (fun t ↦ p.coeff k * t ^ k) x := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [oneSidedSecondDeriv3_add, oneSidedSecondDeriv3_smul,
        oneSidedSecondDeriv3_monomial (hs k (Finset.mem_insert_self k s)) hh x,
        iteratedDeriv_const_mul_field,
        ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))]
  exact hind (Finset.range 5) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

end PolynomialExactness

end NumericalAnalysis
