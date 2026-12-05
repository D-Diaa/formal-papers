module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered and One-Sided Second-Order Finite-Difference Operators

This module develops the algebraic and analytic theory of one-dimensional and directional
second-order finite-difference approximations to first derivatives:

1. **1D finite-difference operators and algebraic identities**: `centeredFirstDiff`,
   `forwardSecondOrderDiff`, and `backwardSecondOrderDiff` on arbitrary real vector spaces,
   with complete `_def`, `_apply`, `_const`, `_zero_step`, `_add`, `_sub`, `_smul`, `_fun_neg`,
   `_neg`, `_shift`, and stencil-congruence `_congr` APIs, plus the step-reflection identity
   `backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg`.
2. **Exactness on affine and quadratic polynomials**: exact derivative recovery for `h ≠ 0` on
   vector-valued and scalar affine and quadratic functions.
3. **Localized `C³` and `C²` Taylor error bounds and `IsBigO` rates**: sharp Peano integral
   remainder bounds on Banach spaces `[CompleteSpace E]`, giving `(M₃ / 6) * h ^ 2` for
   `centeredFirstDiff`, `(M₃ / 3) * s ^ 2` for `forwardSecondOrderDiff` and
   `backwardSecondOrderDiff` (both `derivWithin` and `deriv`), `C²` bounds `M₂ * (h / 2 + d)`
   for shifted centered differences, and asymptotic `=O[𝓝[>] 0]` rates.
4. **Directional Euclidean specializations**: `dirCenteredFirstDiff`,
   `dirForwardSecondOrderDiff`, and `dirBackwardSecondOrderDiff` on `EuclideanSpace ℝ (Fin d)`,
   gradient identification, and `C³` error bounds along coordinate segments.
5. **Non-vacuity and sharpness witnesses**: exact attainment of `(6 / 3) * h ^ 2` on `t ↦ t ^ 3`,
   quadratic exactness at `t = 2`, and `h = 0` totalized degeneracy.

## Main declarations

* `NumericalAnalysis.centeredFirstDiff`, `NumericalAnalysis.forwardSecondOrderDiff`,
  `NumericalAnalysis.backwardSecondOrderDiff`,
  `NumericalAnalysis.backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg`.
* `NumericalAnalysis.centeredFirstDiff_affine`, `NumericalAnalysis.forwardSecondOrderDiff_affine`,
  `NumericalAnalysis.backwardSecondOrderDiff_affine`,
  `NumericalAnalysis.centeredFirstDiff_quadratic`,
  `NumericalAnalysis.forwardSecondOrderDiff_quadratic`,
  `NumericalAnalysis.backwardSecondOrderDiff_quadratic`.
* `NumericalAnalysis.norm_centeredFirstDiff_sub_deriv_le`,
  `NumericalAnalysis.norm_forwardSecondOrderDiff_sub_derivWithin_le`,
  `NumericalAnalysis.norm_forwardSecondOrderDiff_sub_deriv_le`,
  `NumericalAnalysis.norm_backwardSecondOrderDiff_sub_derivWithin_le`,
  `NumericalAnalysis.norm_backwardSecondOrderDiff_sub_deriv_le`,
  `NumericalAnalysis.norm_centeredFirstDiff_sub_deriv_le_of_contDiffOn_two`,
  `NumericalAnalysis.norm_shiftedCenteredFirstDiff_sub_derivWithin_le`,
  `NumericalAnalysis.norm_shiftedCenteredFirstDiff_sub_deriv_le`.
* `NumericalAnalysis.centeredFirstDiff_sub_deriv_isBigO`,
  `NumericalAnalysis.forwardSecondOrderDiff_sub_deriv_isBigO`,
  `NumericalAnalysis.backwardSecondOrderDiff_sub_deriv_isBigO`,
  `NumericalAnalysis.shiftedCenteredFirstDiff_sub_deriv_isBigO`.
* `NumericalAnalysis.dirCenteredFirstDiff`, `NumericalAnalysis.dirForwardSecondOrderDiff`,
  `NumericalAnalysis.dirBackwardSecondOrderDiff`, `NumericalAnalysis.deriv_line_eq_gradient_coord`,
  `NumericalAnalysis.abs_dirCenteredFirstDiff_sub_gradient_le`,
  `NumericalAnalysis.abs_dirForwardSecondOrderDiff_sub_gradient_le`,
  `NumericalAnalysis.abs_dirBackwardSecondOrderDiff_sub_gradient_le`.
* `NumericalAnalysis.forwardSecondOrderDiff_cube_zero`,
  `NumericalAnalysis.forwardSecondOrderDiff_quadratic_exact_witness`,
  `NumericalAnalysis.forwardSecondOrderDiff_zero_step_witness`.
-/

public section

open Filter Set
open scoped Asymptotics ContDiff Interval Nat Topology

namespace NumericalAnalysis

/-! ### 1. One-Dimensional Finite-Difference Operators and Algebraic Identities -/

section Operators1D

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Second-order centered first-derivative finite-difference operator
`(2 * h)⁻¹ • (f (x + h) - f (x - h))`. -/
@[expose] noncomputable def centeredFirstDiff (h : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (2 * h)⁻¹ • (f (x + h) - f (x - h))

theorem centeredFirstDiff_def (h : ℝ) (f : ℝ → E) :
    centeredFirstDiff h f = fun x ↦ (2 * h)⁻¹ • (f (x + h) - f (x - h)) := rfl

@[grind =]
theorem centeredFirstDiff_apply (h : ℝ) (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff h f x = (2 * h)⁻¹ • (f (x + h) - f (x - h)) := rfl

/-- Three-point second-order forward one-sided finite-difference operator
`(2 * h)⁻¹ • ((-3 : ℝ) • f x + (4 : ℝ) • f (x + h) - f (x + 2 * h))`. -/
@[expose] noncomputable def forwardSecondOrderDiff (h : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (2 * h)⁻¹ • ((-3 : ℝ) • f x + (4 : ℝ) • f (x + h) - f (x + 2 * h))

theorem forwardSecondOrderDiff_def (h : ℝ) (f : ℝ → E) :
    forwardSecondOrderDiff h f =
      fun x ↦ (2 * h)⁻¹ • ((-3 : ℝ) • f x + (4 : ℝ) • f (x + h) - f (x + 2 * h)) := rfl

@[grind =]
theorem forwardSecondOrderDiff_apply (h : ℝ) (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h f x =
      (2 * h)⁻¹ • ((-3 : ℝ) • f x + (4 : ℝ) • f (x + h) - f (x + 2 * h)) := rfl

/-- Three-point second-order backward one-sided finite-difference operator
`(2 * h)⁻¹ • ((3 : ℝ) • f x - (4 : ℝ) • f (x - h) + f (x - 2 * h))`. -/
@[expose] noncomputable def backwardSecondOrderDiff (h : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (2 * h)⁻¹ • ((3 : ℝ) • f x - (4 : ℝ) • f (x - h) + f (x - 2 * h))

theorem backwardSecondOrderDiff_def (h : ℝ) (f : ℝ → E) :
    backwardSecondOrderDiff h f =
      fun x ↦ (2 * h)⁻¹ • ((3 : ℝ) • f x - (4 : ℝ) • f (x - h) + f (x - 2 * h)) := rfl

@[grind =]
theorem backwardSecondOrderDiff_apply (h : ℝ) (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h f x =
      (2 * h)⁻¹ • ((3 : ℝ) • f x - (4 : ℝ) • f (x - h) + f (x - 2 * h)) := rfl

/-- Step-reflection identity: `backwardSecondOrderDiff h f x = forwardSecondOrderDiff (-h) f x`. -/
theorem backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h f x = forwardSecondOrderDiff (-h) f x := by
  simp only [backwardSecondOrderDiff_apply, forwardSecondOrderDiff_apply]
  rw [show (2 * (-h))⁻¹ = -(2 * h)⁻¹ by rw [mul_neg, inv_neg],
    show x + (-h) = x - h by ring, show x + 2 * (-h) = x - 2 * h by ring]
  module

/-- Forward-backward step-reflection identity:
`forwardSecondOrderDiff h f x = backwardSecondOrderDiff (-h) f x`. -/
theorem forwardSecondOrderDiff_eq_backwardSecondOrderDiff_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h f x = backwardSecondOrderDiff (-h) f x := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg, neg_neg]

@[simp] theorem centeredFirstDiff_const (h : ℝ) (c : E) (x : ℝ) :
    centeredFirstDiff h (fun _ ↦ c) x = 0 := by simp [centeredFirstDiff_apply]

@[simp] theorem forwardSecondOrderDiff_const (h : ℝ) (c : E) (x : ℝ) :
    forwardSecondOrderDiff h (fun _ ↦ c) x = 0 := by
  rw [forwardSecondOrderDiff_apply, show (-3 : ℝ) • c + (4 : ℝ) • c - c = 0 by module, smul_zero]

@[simp] theorem backwardSecondOrderDiff_const (h : ℝ) (c : E) (x : ℝ) :
    backwardSecondOrderDiff h (fun _ ↦ c) x = 0 := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg]
  exact forwardSecondOrderDiff_const _ _ _

@[simp] theorem centeredFirstDiff_zero_step (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff 0 f x = 0 := by simp [centeredFirstDiff_apply]

@[simp] theorem forwardSecondOrderDiff_zero_step (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff 0 f x = 0 := by simp [forwardSecondOrderDiff_apply]

@[simp] theorem backwardSecondOrderDiff_zero_step (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff 0 f x = 0 := by simp [backwardSecondOrderDiff_apply]

@[simp] theorem centeredFirstDiff_add (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    centeredFirstDiff h (fun y ↦ f y + g y) x =
      centeredFirstDiff h f x + centeredFirstDiff h g x := by
  simp only [centeredFirstDiff_apply]; module

@[simp] theorem centeredFirstDiff_sub (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    centeredFirstDiff h (fun y ↦ f y - g y) x =
      centeredFirstDiff h f x - centeredFirstDiff h g x := by
  simp only [centeredFirstDiff_apply]; module

@[simp] theorem centeredFirstDiff_smul (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff h (fun y ↦ a • f y) x = a • centeredFirstDiff h f x := by
  simp only [centeredFirstDiff_apply]; module

@[simp] theorem centeredFirstDiff_fun_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff h (fun y ↦ -f y) x = -centeredFirstDiff h f x := by
  simp only [centeredFirstDiff_apply]; module

/-- Negating the step `h` leaves `centeredFirstDiff` invariant. -/
@[simp] theorem centeredFirstDiff_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff (-h) f x = centeredFirstDiff h f x := by
  simp only [centeredFirstDiff_apply]
  rw [show (2 * (-h))⁻¹ = -(2 * h)⁻¹ by rw [mul_neg, inv_neg],
    show x + (-h) = x - h by ring, show x - (-h) = x + h by ring]
  module

@[simp] theorem forwardSecondOrderDiff_add (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h (fun y ↦ f y + g y) x =
      forwardSecondOrderDiff h f x + forwardSecondOrderDiff h g x := by
  simp only [forwardSecondOrderDiff_apply]; module

@[simp] theorem forwardSecondOrderDiff_sub (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h (fun y ↦ f y - g y) x =
      forwardSecondOrderDiff h f x - forwardSecondOrderDiff h g x := by
  simp only [forwardSecondOrderDiff_apply]; module

@[simp] theorem forwardSecondOrderDiff_smul (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h (fun y ↦ a • f y) x = a • forwardSecondOrderDiff h f x := by
  simp only [forwardSecondOrderDiff_apply]; module

@[simp] theorem forwardSecondOrderDiff_fun_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h (fun y ↦ -f y) x = -forwardSecondOrderDiff h f x := by
  simp only [forwardSecondOrderDiff_apply]; module

@[simp] theorem backwardSecondOrderDiff_add (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h (fun y ↦ f y + g y) x =
      backwardSecondOrderDiff h f x + backwardSecondOrderDiff h g x := by
  simp only [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg, forwardSecondOrderDiff_add]

@[simp] theorem backwardSecondOrderDiff_sub (h : ℝ) (f g : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h (fun y ↦ f y - g y) x =
      backwardSecondOrderDiff h f x - backwardSecondOrderDiff h g x := by
  simp only [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg, forwardSecondOrderDiff_sub]

@[simp] theorem backwardSecondOrderDiff_smul (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h (fun y ↦ a • f y) x = a • backwardSecondOrderDiff h f x := by
  simp only [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg, forwardSecondOrderDiff_smul]

@[simp] theorem backwardSecondOrderDiff_fun_neg (h : ℝ) (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h (fun y ↦ -f y) x = -backwardSecondOrderDiff h f x := by
  simp only [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg,
    forwardSecondOrderDiff_fun_neg]

/-- Stencil congruence for `centeredFirstDiff`. -/
theorem centeredFirstDiff_congr {h : ℝ} {f g : ℝ → E} {x : ℝ}
    (h1 : f (x + h) = g (x + h)) (h2 : f (x - h) = g (x - h)) :
    centeredFirstDiff h f x = centeredFirstDiff h g x := by
  simp only [centeredFirstDiff_apply, h1, h2]

/-- Stencil congruence for `forwardSecondOrderDiff`. -/
theorem forwardSecondOrderDiff_congr {h : ℝ} {f g : ℝ → E} {x : ℝ}
    (h0 : f x = g x) (h1 : f (x + h) = g (x + h)) (h2 : f (x + 2 * h) = g (x + 2 * h)) :
    forwardSecondOrderDiff h f x = forwardSecondOrderDiff h g x := by
  simp only [forwardSecondOrderDiff_apply, h0, h1, h2]

/-- Stencil congruence for `backwardSecondOrderDiff`. -/
theorem backwardSecondOrderDiff_congr {h : ℝ} {f g : ℝ → E} {x : ℝ}
    (h0 : f x = g x) (h1 : f (x - h) = g (x - h)) (h2 : f (x - 2 * h) = g (x - 2 * h)) :
    backwardSecondOrderDiff h f x = backwardSecondOrderDiff h g x := by
  simp only [backwardSecondOrderDiff_apply, h0, h1, h2]

/-- Translation equivariance of `centeredFirstDiff`. -/
theorem centeredFirstDiff_shift (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    centeredFirstDiff h (fun y ↦ f (y + a)) x = centeredFirstDiff h f (x + a) := by
  simp only [centeredFirstDiff_apply, add_right_comm, sub_add_eq_add_sub]

/-- Translation equivariance of `forwardSecondOrderDiff`. -/
theorem forwardSecondOrderDiff_shift (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    forwardSecondOrderDiff h (fun y ↦ f (y + a)) x = forwardSecondOrderDiff h f (x + a) := by
  simp only [forwardSecondOrderDiff_apply, add_right_comm]

/-- Translation equivariance of `backwardSecondOrderDiff`. -/
theorem backwardSecondOrderDiff_shift (h a : ℝ) (f : ℝ → E) (x : ℝ) :
    backwardSecondOrderDiff h (fun y ↦ f (y + a)) x = backwardSecondOrderDiff h f (x + a) := by
  simp only [backwardSecondOrderDiff_apply, sub_add_eq_add_sub]

end Operators1D

/-! ### 2. Exactness on Affine and Quadratic Polynomials -/

section PolynomialExactness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `centeredFirstDiff` differentiates `t ↦ c + t • v` exactly whenever `h ≠ 0`. -/
theorem centeredFirstDiff_affine {h : ℝ} (hh : h ≠ 0) (c v : E) (x : ℝ) :
    centeredFirstDiff h (fun t ↦ c + t • v) x = v := by
  simp only [centeredFirstDiff_apply]
  rw [show (c + (x + h) • v) - (c + (x - h) • v) = (2 * h) • v by module,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh), one_smul]

/-- `forwardSecondOrderDiff` differentiates `t ↦ c + t • v` exactly whenever `h ≠ 0`. -/
theorem forwardSecondOrderDiff_affine {h : ℝ} (hh : h ≠ 0) (c v : E) (x : ℝ) :
    forwardSecondOrderDiff h (fun t ↦ c + t • v) x = v := by
  simp only [forwardSecondOrderDiff_apply]
  rw [show (-3 : ℝ) • (c + x • v) + (4 : ℝ) • (c + (x + h) • v) - (c + (x + 2 * h) • v) =
      (2 * h) • v by module, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh), one_smul]

/-- `backwardSecondOrderDiff` differentiates `t ↦ c + t • v` exactly whenever `h ≠ 0`. -/
theorem backwardSecondOrderDiff_affine {h : ℝ} (hh : h ≠ 0) (c v : E) (x : ℝ) :
    backwardSecondOrderDiff h (fun t ↦ c + t • v) x = v := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg]
  exact forwardSecondOrderDiff_affine (neg_ne_zero.mpr hh) c v x

/-- `centeredFirstDiff` differentiates `t ↦ c + t • v₁ + (t ^ 2) • v₂` exactly when `h ≠ 0`. -/
theorem centeredFirstDiff_quadratic {h : ℝ} (hh : h ≠ 0) (c v₁ v₂ : E) (x : ℝ) :
    centeredFirstDiff h (fun t ↦ c + t • v₁ + (t ^ 2) • v₂) x = v₁ + (2 * x) • v₂ := by
  rw [centeredFirstDiff_add, centeredFirstDiff_affine hh c v₁ x]
  congr 1; simp only [centeredFirstDiff_apply, ← sub_smul, smul_smul]
  rw [show (2 * h)⁻¹ * ((x + h) ^ 2 - (x - h) ^ 2) = 2 * x by field_simp [hh]; ring]

/-- `forwardSecondOrderDiff` differentiates `t ↦ c + t • v₁ + (t ^ 2) • v₂` exactly when
`h ≠ 0`. -/
theorem forwardSecondOrderDiff_quadratic {h : ℝ} (hh : h ≠ 0) (c v₁ v₂ : E) (x : ℝ) :
    forwardSecondOrderDiff h (fun t ↦ c + t • v₁ + (t ^ 2) • v₂) x = v₁ + (2 * x) • v₂ := by
  rw [forwardSecondOrderDiff_add, forwardSecondOrderDiff_affine hh c v₁ x]
  congr 1; simp only [forwardSecondOrderDiff_apply]
  rw [show (-3 : ℝ) • ((x ^ 2) • v₂) + (4 : ℝ) • (((x + h) ^ 2) • v₂) - ((x + 2 * h) ^ 2) • v₂ =
      (-3 * x ^ 2 + 4 * (x + h) ^ 2 - (x + 2 * h) ^ 2) • v₂ by module, smul_smul,
    show (2 * h)⁻¹ * (-3 * x ^ 2 + 4 * (x + h) ^ 2 - (x + 2 * h) ^ 2) = 2 * x by
      field_simp [hh]; ring]

/-- `backwardSecondOrderDiff` differentiates `t ↦ c + t • v₁ + (t ^ 2) • v₂` exactly when
`h ≠ 0`. -/
theorem backwardSecondOrderDiff_quadratic {h : ℝ} (hh : h ≠ 0) (c v₁ v₂ : E) (x : ℝ) :
    backwardSecondOrderDiff h (fun t ↦ c + t • v₁ + (t ^ 2) • v₂) x = v₁ + (2 * x) • v₂ := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg]
  exact forwardSecondOrderDiff_quadratic (neg_ne_zero.mpr hh) c v₁ v₂ x

/-- Scalar affine exactness of `centeredFirstDiff` on `t ↦ a + b * t`. -/
theorem centeredFirstDiff_affine_real {h : ℝ} (hh : h ≠ 0) (a b x : ℝ) :
    centeredFirstDiff h (fun t : ℝ ↦ a + b * t) x = b := by
  simpa only [smul_eq_mul, mul_comm b] using centeredFirstDiff_affine hh a b x

/-- Scalar affine exactness of `forwardSecondOrderDiff` on `t ↦ a + b * t`. -/
theorem forwardSecondOrderDiff_affine_real {h : ℝ} (hh : h ≠ 0) (a b x : ℝ) :
    forwardSecondOrderDiff h (fun t : ℝ ↦ a + b * t) x = b := by
  simpa only [smul_eq_mul, mul_comm b] using forwardSecondOrderDiff_affine hh a b x

/-- Scalar affine exactness of `backwardSecondOrderDiff` on `t ↦ a + b * t`. -/
theorem backwardSecondOrderDiff_affine_real {h : ℝ} (hh : h ≠ 0) (a b x : ℝ) :
    backwardSecondOrderDiff h (fun t : ℝ ↦ a + b * t) x = b := by
  simpa only [smul_eq_mul, mul_comm b] using backwardSecondOrderDiff_affine hh a b x

/-- Scalar quadratic exactness of `centeredFirstDiff` on `t ↦ a + b * t + c * t ^ 2`. -/
theorem centeredFirstDiff_quadratic_real {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    centeredFirstDiff h (fun t : ℝ ↦ a + b * t + c * t ^ 2) x = b + 2 * c * x := by
  simpa only [smul_eq_mul, mul_comm b, mul_comm c, mul_assoc, mul_left_comm] using
    centeredFirstDiff_quadratic hh a b c x

/-- Scalar quadratic exactness of `forwardSecondOrderDiff` on `t ↦ a + b * t + c * t ^ 2`. -/
theorem forwardSecondOrderDiff_quadratic_real {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    forwardSecondOrderDiff h (fun t : ℝ ↦ a + b * t + c * t ^ 2) x = b + 2 * c * x := by
  simpa only [smul_eq_mul, mul_comm b, mul_comm c, mul_assoc, mul_left_comm] using
    forwardSecondOrderDiff_quadratic hh a b c x

/-- Scalar quadratic exactness of `backwardSecondOrderDiff` on `t ↦ a + b * t + c * t ^ 2`. -/
theorem backwardSecondOrderDiff_quadratic_real {h : ℝ} (hh : h ≠ 0) (a b c x : ℝ) :
    backwardSecondOrderDiff h (fun t : ℝ ↦ a + b * t + c * t ^ 2) x = b + 2 * c * x := by
  simpa only [smul_eq_mul, mul_comm b, mul_comm c, mul_assoc, mul_left_comm] using
    backwardSecondOrderDiff_quadratic hh a b c x

end PolynomialExactness

/-! ### 3. Localized `C³` and `C²` Taylor Error Bounds and `IsBigO` Rates -/

section LocalizedBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma derivWithin_eq_deriv_of_differentiableAt {f : ℝ → E} {s : Set ℝ} {x : ℝ}
    (hsx : UniqueDiffWithinAt ℝ s x) (hfx : DifferentiableAt ℝ f x) :
    derivWithin f s x = deriv f x := hfx.hasDerivAt.hasDerivWithinAt.derivWithin hsx

private lemma iteratedDerivWithin_eq_iteratedDeriv_of_mem_uIoo {f : ℝ → E} {a b t : ℝ}
    (n : ℕ) (ht : t ∈ Set.uIoo a b) :
    iteratedDerivWithin n f (Set.uIcc a b) t = iteratedDeriv n f t := by
  have ht' : t ∈ Set.Ioo (min a b) (max a b) := ht
  have heq : Set.uIcc a b =ᶠ[𝓝 t] Set.univ := Filter.eventuallyEqSet_univ.mpr
    (mem_of_superset (isOpen_Ioo.mem_nhds ht') Set.Ioo_subset_Icc_self)
  rw [iteratedDerivWithin, iteratedDeriv, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_congr_set heq n]

private lemma iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo {f : ℝ → E} {a b t : ℝ}
    (n : ℕ) (ht : t ∈ Set.Ioo a b) :
    iteratedDerivWithin n f (Set.Icc a b) t = iteratedDeriv n f t := by
  have heq : Set.Icc a b =ᶠ[𝓝 t] Set.univ :=
    Filter.eventuallyEqSet_univ.mpr (Icc_mem_nhds ht.1 ht.2)
  rw [iteratedDerivWithin, iteratedDeriv, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_congr_set heq n]

private lemma iteratedDerivWithin_subset_uIcc {f : ℝ → E} {s : Set ℝ} {a b : ℝ} {k n : ℕ}
    (hsub : Set.uIcc a b ⊆ s) (hab : a ≠ b) (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ n f s)
    (hk : (k : ℕ∞ω) ≤ n) {x : ℝ} (hx : x ∈ Set.uIcc a b) :
    iteratedDerivWithin k f (Set.uIcc a b) x = iteratedDerivWithin k f s x := by
  rw [iteratedDerivWithin, iteratedDerivWithin]; congr 1
  exact iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc hab) hs (hf.of_le hk) hx

private lemma derivWithin_subset_uIcc {f : ℝ → E} {s : Set ℝ} {a b : ℝ} {n : ℕ}
    (hsub : Set.uIcc a b ⊆ s) (hab : a ≠ b) (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ n f s)
    (hn : (1 : ℕ∞ω) ≤ n) {x : ℝ} (hx : x ∈ Set.uIcc a b) :
    derivWithin f (Set.uIcc a b) x = derivWithin f s x := by
  rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
  exact iteratedDerivWithin_subset_uIcc hsub hab hs hf hn hx

private lemma taylorWithinEval_two_apply {f : ℝ → E} {s : Set ℝ} {x y : ℝ} :
    taylorWithinEval f 2 s x y =
      f x + (y - x) • derivWithin f s x +
        ((1 / 2 : ℝ) * (y - x) ^ 2) • iteratedDerivWithin 2 f s x := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one, one_mul, iteratedDerivWithin_zero,
    iteratedDerivWithin_one, one_smul]
  norm_num [one_div]

private lemma taylorWithinEval_one_apply {f : ℝ → E} {s : Set ℝ} {x y : ℝ} :
    taylorWithinEval f 1 s x y = f x + (y - x) • derivWithin f s x := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, inv_one,
    mul_one, one_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one, one_smul]

private lemma affine_mem_uIoo_two_of_mem_Ioo {x s r : ℝ} (hs : s ≠ 0)
    (hr : r ∈ Set.Ioo (0 : ℝ) 2) : x + s * r ∈ Set.uIoo x (x + 2 * s) := by
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · rw [Set.uIoo_of_ge (by linarith)]; exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  · rw [Set.uIoo_of_le (by linarith)]; exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩

private lemma exists_closedBall_contDiffOn_and_iteratedDeriv_bound {f : ℝ → E} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ δ > 0, ContDiffOn ℝ n f (Set.Icc (x - δ) (x + δ)) ∧
      ∀ t ∈ Set.Icc (x - δ) (x + δ), ‖iteratedDeriv n f t‖ ≤ ‖iteratedDeriv n f x‖ + 1 := by
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hf.contDiffOn le_rfl (by simp)
  have hcont_at : ContinuousAt (fun t ↦ ‖iteratedDeriv n f t‖) x := by
    have hnorm : (fun t ↦ ‖iteratedDeriv n f t‖) = fun t ↦ ‖iteratedFDeriv ℝ n f t‖ := by
      ext t; rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hnorm]; exact (hf.continuousAt_iteratedFDeriv le_rfl).norm
  have hU₂_nhds : {t : ℝ | ‖iteratedDeriv n f t‖ ≤ ‖iteratedDeriv n f x‖ + 1} ∈ 𝓝 x :=
    hcont_at.eventually (ge_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hU₂_nhds)
  refine ⟨r / 2, half_pos hr_pos, hU₁_cd.mono fun t ht ↦ (hr_sub ?_).1,
      fun t ht ↦ (hr_sub ?_).2⟩ <;>
    (rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)

private lemma intervalIntegrable_smul_line {I : Set ℝ} {g : ℝ → E} (hg : ContinuousOn g I)
    {x s a b : ℝ} (hab : a ≤ b) (hmap : ∀ r ∈ Set.Icc a b, x + s * r ∈ I)
    (k : ℝ → ℝ) (hk : Continuous k) :
    IntervalIntegrable (fun r : ℝ ↦ k r • g (x + s * r)) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hk.continuousOn.smul (hg.comp (by fun_prop) hmap))

private lemma intervalIntegral_iteratedDerivWithin_uIcc_eq {f : ℝ → E} {I : Set ℝ} {x s : ℝ}
    (m : ℕ) (hsub : Set.uIcc x (x + s) ⊆ I) (k : ℝ → ℝ) :
    (∫ t in x..(x + s), k t • iteratedDerivWithin m f (Set.uIcc x (x + s)) t) =
      ∫ t in x..(x + s), k t • iteratedDerivWithin m f I t := by
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have ht_ord : t ∈ Set.Ioo (min x (x + s)) (max x (x + s)) := ht
  have heqI : I =ᶠ[𝓝 t] Set.univ := Filter.eventuallyEqSet_univ.mpr
    (mem_of_superset (mem_of_superset (isOpen_Ioo.mem_nhds ht_ord) Set.Ioo_subset_Icc_self) hsub)
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_uIoo m ht,
    iteratedDerivWithin, iteratedDeriv, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_congr_set heqI m]

section CompleteSpaceBounds

variable [CompleteSpace E]

private lemma integral_taylor_rem_two_comp {f : ℝ → E} {I : Set ℝ} {x s : ℝ} (hs : s ≠ 0)
    (hI_ud : UniqueDiffOn ℝ I) (hsub : Set.uIcc x (x + s) ⊆ I) (hf : ContDiffOn ℝ 3 f I) :
    f (x + s) - (f x + s • derivWithin f I x +
        ((1 / 2 : ℝ) * s ^ 2) • iteratedDerivWithin 2 f I x) =
      ∫ r in (0 : ℝ)..1, (s ^ 3 * (1 - r) ^ 2 / 2) • iteratedDerivWithin 3 f I (x + s * r) := by
  have hne : x ≠ x + s := by intro h; apply hs; linarith
  have hrem := taylor_integral_remainder (n := 2) (hf.mono hsub)
  rw [taylorWithinEval_two_apply,
    derivWithin_subset_uIcc hsub hne hI_ud hf (by norm_num) Set.left_mem_uIcc,
    iteratedDerivWithin_subset_uIcc hsub hne hI_ud hf (by norm_num) Set.left_mem_uIcc,
    add_sub_cancel_left] at hrem
  rw [hrem, intervalIntegral_iteratedDerivWithin_uIcc_eq 3 hsub]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun t ↦ ((x + s - t) ^ 2 / (2 ! : ℝ)) • iteratedDerivWithin 3 f I t)
    s x (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, add_zero, mul_one] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hfac : (2 ! : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [smul_smul, hfac]; congr 1; ring

private lemma integral_taylor_rem_one_comp {f : ℝ → E} {I : Set ℝ} {x s : ℝ} (hs : s ≠ 0)
    (hI_ud : UniqueDiffOn ℝ I) (hsub : Set.uIcc x (x + s) ⊆ I) (hf : ContDiffOn ℝ 2 f I) :
    f (x + s) - (f x + s • derivWithin f I x) =
      ∫ r in (0 : ℝ)..1, (s ^ 2 * (1 - r)) • iteratedDerivWithin 2 f I (x + s * r) := by
  have hne : x ≠ x + s := by intro h; apply hs; linarith
  have hrem := taylor_integral_remainder (n := 1) (hf.mono hsub)
  rw [taylorWithinEval_one_apply,
    derivWithin_subset_uIcc hsub hne hI_ud hf (by norm_num) Set.left_mem_uIcc,
    add_sub_cancel_left] at hrem
  rw [hrem, intervalIntegral_iteratedDerivWithin_uIcc_eq 2 hsub]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun t ↦ ((x + s - t) ^ 1 / (1 ! : ℝ)) • iteratedDerivWithin 2 f I t)
    s x (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, add_zero, mul_one] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [smul_smul, pow_one, Nat.factorial_one, Nat.cast_one, div_one]; congr 1; ring

/-- **Sharp localized `C³` truncation bound for `centeredFirstDiff`**:
if `0 < h`, `ContDiffOn ℝ 3 f (Set.Icc (x - h) (x + h))`, and
`‖iteratedDeriv 3 f t‖ ≤ M₃` for all `t ∈ Set.Icc (x - h) (x + h)`, then
`‖centeredFirstDiff h f x - deriv f x‖ ≤ (M₃ / 6) * h ^ 2`. -/
theorem norm_centeredFirstDiff_sub_deriv_le {f : ℝ → E} {x h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x - h) (x + h)))
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖centeredFirstDiff h f x - deriv f x‖ ≤ (M₃ / 6) * h ^ 2 := by
  set I : Set ℝ := Set.Icc (x - h) (x + h)
  have hh_ne : h ≠ 0 := hh.ne'
  have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hdx : derivWithin f I x = deriv f x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc x (x + h) ⊆ I :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hsub_m : Set.uIcc x (x - h) ⊆ I :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hrem_p := integral_taylor_rem_two_comp hh_ne hI_ud hsub_p hf
  have hrem_m := integral_taylor_rem_two_comp (neg_ne_zero.mpr hh_ne) hI_ud
    (by simpa only [← sub_eq_add_neg] using hsub_m) hf
  simp only [← sub_eq_add_neg] at hrem_m
  let g : ℝ → E := iteratedDerivWithin 3 f I
  have hg_cont : ContinuousOn g I := hf.continuousOn_iteratedDerivWithin le_rfl hI_ud
  have hint1 := intervalIntegrable_smul_line (x := x) (s := h) hg_cont (by norm_num : (0 : ℝ) ≤ 1)
    (fun r hr ↦ ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)
    (fun r ↦ h ^ 3 * (1 - r) ^ 2 / 2) (by fun_prop)
  have hint2 := intervalIntegrable_smul_line (x := x) (s := -h) hg_cont (by norm_num : (0 : ℝ) ≤ 1)
    (fun r hr ↦ ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)
    (fun r ↦ (-h) ^ 3 * (1 - r) ^ 2 / 2) (by fun_prop)
  have herr : centeredFirstDiff h f x - deriv f x =
      ∫ r in (0 : ℝ)..1, (h ^ 2 * (1 - r) ^ 2 / 4) • (g (x + h * r) + g (x + (-h) * r)) := by
    have hderiv_eq : deriv f x = (2 * h)⁻¹ • ((2 * h) • deriv f x) := by
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh_ne), one_smul]
    have hf_sub : f (x + h) - f (x - h) - (2 * h) • deriv f x =
        (f (x + h) - (f x + h • derivWithin f I x +
            ((1 / 2 : ℝ) * h ^ 2) • iteratedDerivWithin 2 f I x)) -
          (f (x - h) - (f x + (-h) • derivWithin f I x +
            ((1 / 2 : ℝ) * (-h) ^ 2) • iteratedDerivWithin 2 f I x)) := by rw [hdx]; module
    rw [centeredFirstDiff_apply]; nth_rw 1 [hderiv_eq]
    rw [← smul_sub, hf_sub, hrem_p, hrem_m, ← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [show (-h) ^ 3 = -(h ^ 3) by ring, neg_mul, neg_div, neg_smul, sub_neg_eq_add,
      ← smul_add, smul_smul]; congr 1; field_simp [hh_ne]; ring
  have hM_nonneg : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM x ⟨by linarith, by linarith⟩)
  have hbd : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ‖(h ^ 2 * (1 - r) ^ 2 / 4) • (g (x + h * r) + g (x + (-h) * r))‖ ≤
        (M₃ / 2) * h ^ 2 * (1 - r) ^ 2 := by
    intro r hr; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases hr.2.eq_or_lt with rfl | hr_lt
    · simp
    · have hp : x + h * r ∈ Set.Ioo (x - h) (x + h) :=
        ⟨by nlinarith [hr.1, hr_lt], by nlinarith [hr.1, hr_lt]⟩
      have hm : x + (-h) * r ∈ Set.Ioo (x - h) (x + h) :=
        ⟨by nlinarith [hr.1, hr_lt], by nlinarith [hr.1, hr_lt]⟩
      have hnorm : ‖g (x + h * r) + g (x + (-h) * r)‖ ≤ 2 * M₃ := by
        dsimp only [g]; rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 3 hp,
          iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 3 hm]
        exact (norm_add_le _ _).trans (by
          linarith [hM _ (Set.Ioo_subset_Icc_self hp), hM _ (Set.Ioo_subset_Icc_self hm)])
      calc (h ^ 2 * (1 - r) ^ 2 / 4) * ‖g (x + h * r) + g (x + (-h) * r)‖
          ≤ (h ^ 2 * (1 - r) ^ 2 / 4) * (2 * M₃) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (M₃ / 2) * h ^ 2 * (1 - r) ^ 2 := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
  rw [herr]; refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (1 : ℝ), integral_pow]
  norm_num; ring

private theorem forwardSecondOrderDiff_integral_rep {f : ℝ → E} {x s : ℝ} (hs : s ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.uIcc x (x + 2 * s))) :
    forwardSecondOrderDiff s f x - derivWithin f (Set.uIcc x (x + 2 * s)) x =
      (∫ r in (0 : ℝ)..1, (s ^ 2 / 4 * (3 * r ^ 2 - 4 * r)) •
          iteratedDerivWithin 3 f (Set.uIcc x (x + 2 * s)) (x + s * r)) +
        (∫ r in (1 : ℝ)..2, (-(s ^ 2 / 4) * (2 - r) ^ 2) •
          iteratedDerivWithin 3 f (Set.uIcc x (x + 2 * s)) (x + s * r)) := by
  set I₂ : Set ℝ := Set.uIcc x (x + 2 * s)
  have hI₂_ud : UniqueDiffOn ℝ I₂ := uniqueDiffOn_uIcc (by intro h; apply hs; linarith)
  have hsub₁ : Set.uIcc x (x + s) ⊆ I₂ := Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
    rcases le_total 0 s with h | h
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩)
  have hrem₁ := integral_taylor_rem_two_comp hs hI₂_ud hsub₁ hf
  have hrem₂ := integral_taylor_rem_two_comp (mul_ne_zero two_ne_zero hs) hI₂_ud Subset.rfl hf
  have hrem₂' : f (x + 2 * s) - (f x + (2 * s) • derivWithin f I₂ x +
      ((1 / 2 : ℝ) * (2 * s) ^ 2) • iteratedDerivWithin 2 f I₂ x) =
      ∫ r in (0 : ℝ)..2, (s ^ 3 * (2 - r) ^ 2 / 2) • iteratedDerivWithin 3 f I₂ (x + s * r) := by
    rw [hrem₂]
    have hcomp' := intervalIntegral.smul_integral_comp_mul_left
      (fun r ↦ (s ^ 3 * (2 - r) ^ 2 / 2) • iteratedDerivWithin 3 f I₂ (x + s * r))
      (2 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one] at hcomp'; rw [← hcomp', ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_smul]; congr 2 <;> ring
  have hg_cont : ContinuousOn (iteratedDerivWithin 3 f I₂) I₂ :=
    hf.continuousOn_iteratedDerivWithin le_rfl hI₂_ud
  have hmem_seg : ∀ r ∈ Set.Icc (0 : ℝ) 2, x + s * r ∈ I₂ := by
    intro r hr; rcases le_total 0 s with h | h
    · rw [show I₂ = Set.Icc x (x + 2 * s) from Set.uIcc_of_le (by linarith)]
      exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
    · rw [show I₂ = Set.Icc (x + 2 * s) x from Set.uIcc_of_ge (by linarith)]
      exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have hI_01_a4 := intervalIntegrable_smul_line (x := x) (s := s) hg_cont
    (by norm_num : (0 : ℝ) ≤ 1) (fun r hr ↦ hmem_seg r ⟨hr.1, hr.2.trans (by norm_num)⟩)
    (fun r ↦ 4 * (s ^ 3 * (1 - r) ^ 2 / 2)) (by fun_prop)
  have hI_01_b := intervalIntegrable_smul_line (x := x) (s := s) hg_cont (by norm_num : (0 : ℝ) ≤ 1)
    (fun r hr ↦ hmem_seg r ⟨hr.1, hr.2.trans (by norm_num)⟩)
    (fun r ↦ s ^ 3 * (2 - r) ^ 2 / 2) (by fun_prop)
  have hI_12_b := intervalIntegrable_smul_line (x := x) (s := s) hg_cont (by norm_num : (1 : ℝ) ≤ 2)
    (fun r hr ↦ hmem_seg r ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hr.1, hr.2⟩)
    (fun r ↦ s ^ 3 * (2 - r) ^ 2 / 2) (by fun_prop)
  have h4_eq : (4 : ℝ) • ∫ r in (0 : ℝ)..1,
        (s ^ 3 * (1 - r) ^ 2 / 2) • iteratedDerivWithin 3 f I₂ (x + s * r) =
      ∫ r in (0 : ℝ)..1,
        (4 * (s ^ 3 * (1 - r) ^ 2 / 2)) • iteratedDerivWithin 3 f I₂ (x + s * r) := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun r _ ↦ smul_smul _ _ _
  have hcomb_alg : (-3 : ℝ) • f x + (4 : ℝ) • f (x + s) - f (x + 2 * s) -
      (2 * s) • derivWithin f I₂ x = (4 : ℝ) • (f (x + s) - (f x + s • derivWithin f I₂ x +
          ((1 / 2 : ℝ) * s ^ 2) • iteratedDerivWithin 2 f I₂ x)) -
        (f (x + 2 * s) - (f x + (2 * s) • derivWithin f I₂ x +
          ((1 / 2 : ℝ) * (2 * s) ^ 2) • iteratedDerivWithin 2 f I₂ x)) := by
    have h4 : (4 : ℝ) • (((1 / 2 : ℝ) * s ^ 2) • iteratedDerivWithin 2 f I₂ x) =
        ((1 / 2 : ℝ) * (2 * s) ^ 2) • iteratedDerivWithin 2 f I₂ x := by
      rw [smul_smul]; congr 1; ring
    module
  have hderiv_eq : derivWithin f I₂ x = (2 * s)⁻¹ • ((2 * s) • derivWithin f I₂ x) := by
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs), one_smul]
  rw [forwardSecondOrderDiff_apply]; nth_rw 1 [hderiv_eq]
  rw [← smul_sub, hcomb_alg, hrem₁, hrem₂', h4_eq,
    ← intervalIntegral.integral_add_adjacent_intervals hI_01_b hI_12_b,
    sub_add_eq_sub_sub, ← intervalIntegral.integral_sub hI_01_a4 hI_01_b, smul_sub, sub_eq_add_neg,
    ← intervalIntegral.integral_smul, ← neg_smul, ← intervalIntegral.integral_smul]
  congr 1
  · refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← sub_smul, smul_smul]; congr 1; field_simp [hs]; ring
  · refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [smul_smul]; congr 1; field_simp [hs]; ring

/-- **Sharp localized `C³` truncation bound for `forwardSecondOrderDiff` (within-interval
derivative)**: for `s ≠ 0`, if `ContDiffOn ℝ 3 f (Set.uIcc x (x + 2 * s))` and
`‖iteratedDeriv 3 f t‖ ≤ M₃` on `Set.uIcc x (x + 2 * s)`, then
`‖forwardSecondOrderDiff s f x - derivWithin f (Set.uIcc x (x + 2 * s)) x‖ ≤ (M₃ / 3) * s ^ 2`.
Attains the sharp Peano constant `1 / 3` on `t ↦ t ^ 3`. -/
theorem norm_forwardSecondOrderDiff_sub_derivWithin_le {f : ℝ → E} {x s M₃ : ℝ} (hs : s ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.uIcc x (x + 2 * s)))
    (hM : ∀ t ∈ Set.uIcc x (x + 2 * s), ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖forwardSecondOrderDiff s f x - derivWithin f (Set.uIcc x (x + 2 * s)) x‖ ≤
      (M₃ / 3) * s ^ 2 := by
  set I₂ : Set ℝ := Set.uIcc x (x + 2 * s)
  have hrep := forwardSecondOrderDiff_integral_rep hs hf
  have hM_nonneg : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM x Set.left_mem_uIcc)
  have hbd1 : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ‖(s ^ 2 / 4 * (3 * r ^ 2 - 4 * r)) • iteratedDerivWithin 3 f I₂ (x + s * r)‖ ≤
        (M₃ * s ^ 2 / 4) * (4 * r - 3 * r ^ 2) := by
    intro r hr
    have hmem := affine_mem_uIoo_two_of_mem_Ioo (x := x) hs ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonpos (by nlinarith [hr.1, hr.2]),
      iteratedDerivWithin_eq_iteratedDeriv_of_mem_uIoo 3 hmem]
    calc (s ^ 2 / 4 * -(3 * r ^ 2 - 4 * r)) * ‖iteratedDeriv 3 f (x + s * r)‖
        ≤ (s ^ 2 / 4 * -(3 * r ^ 2 - 4 * r)) * M₃ := mul_le_mul_of_nonneg_left
          (hM _ (Set.uIoo_subset_uIcc_self hmem)) (mul_nonneg (by positivity)
            (by nlinarith [hr.1, hr.2]))
      _ = (M₃ * s ^ 2 / 4) * (4 * r - 3 * r ^ 2) := by ring
  have hbd2 : ∀ r ∈ Set.Ioc (1 : ℝ) 2,
      ‖(-(s ^ 2 / 4) * (2 - r) ^ 2) • iteratedDerivWithin 3 f I₂ (x + s * r)‖ ≤
        (M₃ * s ^ 2 / 4) * (2 - r) ^ 2 := by
    intro r hr
    have habs : |-(s ^ 2 / 4) * (2 - r) ^ 2| = s ^ 2 / 4 * (2 - r) ^ 2 := by
      rw [abs_of_nonpos (by nlinarith [sq_nonneg s, sq_nonneg (2 - r)])]; ring
    rw [norm_smul, Real.norm_eq_abs, habs]
    rcases hr.2.eq_or_lt with rfl | hr_lt
    · simp
    · have hmem := affine_mem_uIoo_two_of_mem_Ioo (x := x) hs
        ⟨(by norm_num : (0 : ℝ) < 1).trans hr.1, hr_lt⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_uIoo 3 hmem]
      calc (s ^ 2 / 4 * (2 - r) ^ 2) * ‖iteratedDeriv 3 f (x + s * r)‖
          ≤ (s ^ 2 / 4 * (2 - r) ^ 2) * M₃ :=
            mul_le_mul_of_nonneg_left (hM _ (Set.uIoo_subset_uIcc_self hmem)) (by positivity)
        _ = (M₃ * s ^ 2 / 4) * (2 - r) ^ 2 := by ring
  have hle1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd1)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
  have hle2 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1 : ℝ) ≤ 2)
    (Eventually.of_forall hbd2)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 1 2)
  have hint1 : ∫ r in (0 : ℝ)..1, (M₃ * s ^ 2 / 4) * (4 * r - 3 * r ^ 2) = (M₃ / 4) * s ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num; ring
  have hint2 : ∫ r in (1 : ℝ)..2, (M₃ * s ^ 2 / 4) * (2 - r) ^ 2 = (M₃ / 12) * s ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (2 : ℝ), integral_pow]
    norm_num; ring
  rw [hrep]
  exact (norm_add_le _ _).trans ((add_le_add (hle1.trans_eq hint1) (hle2.trans_eq hint2)).trans_eq
    (by ring))

/-- **Sharp localized `C³` truncation bound for `forwardSecondOrderDiff`**:
if `s ≠ 0`, `ContDiffOn ℝ 3 f (Set.uIcc x (x + 2 * s))`, `DifferentiableAt ℝ f x`, and
`‖iteratedDeriv 3 f t‖ ≤ M₃` on `Set.uIcc x (x + 2 * s)`, then
`‖forwardSecondOrderDiff s f x - deriv f x‖ ≤ (M₃ / 3) * s ^ 2`. -/
theorem norm_forwardSecondOrderDiff_sub_deriv_le {f : ℝ → E} {x s M₃ : ℝ} (hs : s ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.uIcc x (x + 2 * s))) (hfx : DifferentiableAt ℝ f x)
    (hM : ∀ t ∈ Set.uIcc x (x + 2 * s), ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖forwardSecondOrderDiff s f x - deriv f x‖ ≤ (M₃ / 3) * s ^ 2 := by
  have hud : UniqueDiffWithinAt ℝ (Set.uIcc x (x + 2 * s)) x :=
    uniqueDiffOn_uIcc (by intro h; apply hs; linarith) x Set.left_mem_uIcc
  rw [← derivWithin_eq_deriv_of_differentiableAt hud hfx]
  exact norm_forwardSecondOrderDiff_sub_derivWithin_le hs hf hM

/-- **Sharp localized `C³` truncation bound for `backwardSecondOrderDiff` (within-interval
derivative)**: for `h ≠ 0`, if `ContDiffOn ℝ 3 f (Set.uIcc x (x - 2 * h))` and
`‖iteratedDeriv 3 f t‖ ≤ M₃` on `Set.uIcc x (x - 2 * h)`, then
`‖backwardSecondOrderDiff h f x - derivWithin f (Set.uIcc x (x - 2 * h)) x‖ ≤ (M₃ / 3) * h ^ 2`. -/
theorem norm_backwardSecondOrderDiff_sub_derivWithin_le {f : ℝ → E} {x h M₃ : ℝ} (hh : h ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.uIcc x (x - 2 * h)))
    (hM : ∀ t ∈ Set.uIcc x (x - 2 * h), ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖backwardSecondOrderDiff h f x - derivWithin f (Set.uIcc x (x - 2 * h)) x‖ ≤
      (M₃ / 3) * h ^ 2 := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg]
  have heq : x + 2 * (-h) = x - 2 * h := by ring
  rw [← heq] at hf hM ⊢
  simpa only [neg_sq] using norm_forwardSecondOrderDiff_sub_derivWithin_le
    (neg_ne_zero.mpr hh) hf hM

/-- **Sharp localized `C³` truncation bound for `backwardSecondOrderDiff`**:
if `h ≠ 0`, `ContDiffOn ℝ 3 f (Set.uIcc x (x - 2 * h))`, `DifferentiableAt ℝ f x`, and
`‖iteratedDeriv 3 f t‖ ≤ M₃` on `Set.uIcc x (x - 2 * h)`, then
`‖backwardSecondOrderDiff h f x - deriv f x‖ ≤ (M₃ / 3) * h ^ 2`. -/
theorem norm_backwardSecondOrderDiff_sub_deriv_le {f : ℝ → E} {x h M₃ : ℝ} (hh : h ≠ 0)
    (hf : ContDiffOn ℝ 3 f (Set.uIcc x (x - 2 * h))) (hfx : DifferentiableAt ℝ f x)
    (hM : ∀ t ∈ Set.uIcc x (x - 2 * h), ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖backwardSecondOrderDiff h f x - deriv f x‖ ≤ (M₃ / 3) * h ^ 2 := by
  have hud : UniqueDiffWithinAt ℝ (Set.uIcc x (x - 2 * h)) x :=
    uniqueDiffOn_uIcc (by intro h0; apply hh; linarith) x Set.left_mem_uIcc
  rw [← derivWithin_eq_deriv_of_differentiableAt hud hfx]
  exact norm_backwardSecondOrderDiff_sub_derivWithin_le hh hf hM

/-- **Positive-step `Icc` specialization of `norm_backwardSecondOrderDiff_sub_deriv_le`**:
for `0 < h` on `Set.Icc (x - 2 * h) x`. -/
theorem norm_backwardSecondOrderDiff_sub_deriv_le_Icc {f : ℝ → E} {x h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x - 2 * h) x)) (hfx : DifferentiableAt ℝ f x)
    (hM : ∀ t ∈ Set.Icc (x - 2 * h) x, ‖iteratedDeriv 3 f t‖ ≤ M₃) :
    ‖backwardSecondOrderDiff h f x - deriv f x‖ ≤ (M₃ / 3) * h ^ 2 := by
  rw [← Set.uIcc_of_ge (by linarith : x - 2 * h ≤ x)] at hf hM
  exact norm_backwardSecondOrderDiff_sub_deriv_le hh.ne' hf hfx hM

/-- **Localized `C²` truncation bound for `centeredFirstDiff`**:
if `0 < h`, `ContDiffOn ℝ 2 f (Set.Icc (y - h) (y + h))`, and
`‖iteratedDeriv 2 f t‖ ≤ M₂` on `Set.Icc (y - h) (y + h)`, then
`‖centeredFirstDiff h f y - deriv f y‖ ≤ (M₂ / 2) * h`. -/
theorem norm_centeredFirstDiff_sub_deriv_le_of_contDiffOn_two {f : ℝ → E} {y h M₂ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 2 f (Set.Icc (y - h) (y + h)))
    (hM : ∀ t ∈ Set.Icc (y - h) (y + h), ‖iteratedDeriv 2 f t‖ ≤ M₂) :
    ‖centeredFirstDiff h f y - deriv f y‖ ≤ (M₂ / 2) * h := by
  set I : Set ℝ := Set.Icc (y - h) (y + h)
  have hh_ne : h ≠ 0 := hh.ne'
  have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hdy : derivWithin f I y = deriv f y :=
    derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc y (y + h) ⊆ I :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hsub_m : Set.uIcc y (y - h) ⊆ I :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hrem_p := integral_taylor_rem_one_comp hh_ne hI_ud hsub_p hf
  have hrem_m := integral_taylor_rem_one_comp (neg_ne_zero.mpr hh_ne) hI_ud
    (by simpa only [← sub_eq_add_neg] using hsub_m) hf
  simp only [← sub_eq_add_neg] at hrem_m
  let g : ℝ → E := iteratedDerivWithin 2 f I
  have hg_cont : ContinuousOn g I := hf.continuousOn_iteratedDerivWithin le_rfl hI_ud
  have hint1 := intervalIntegrable_smul_line (x := y) (s := h) hg_cont (by norm_num : (0 : ℝ) ≤ 1)
    (fun r hr ↦ ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)
    (fun r ↦ h ^ 2 * (1 - r)) (by fun_prop)
  have hint2 := intervalIntegrable_smul_line (x := y) (s := -h) hg_cont (by norm_num : (0 : ℝ) ≤ 1)
    (fun r hr ↦ ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)
    (fun r ↦ (-h) ^ 2 * (1 - r)) (by fun_prop)
  have herr : centeredFirstDiff h f y - deriv f y =
      ∫ r in (0 : ℝ)..1, (h * (1 - r) / 2) • (g (y + h * r) - g (y + (-h) * r)) := by
    have hderiv_eq : deriv f y = (2 * h)⁻¹ • ((2 * h) • deriv f y) := by
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh_ne), one_smul]
    have hf_sub : f (y + h) - f (y - h) - (2 * h) • deriv f y =
        (f (y + h) - (f y + h • derivWithin f I y)) -
          (f (y - h) - (f y + (-h) • derivWithin f I y)) := by rw [hdy]; module
    rw [centeredFirstDiff_apply]; nth_rw 1 [hderiv_eq]
    rw [← smul_sub, hf_sub, hrem_p, hrem_m, ← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [neg_sq, ← smul_sub, smul_smul]; congr 1; field_simp [hh_ne]
  have hM_nonneg : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM y ⟨by linarith, by linarith⟩)
  have hbd : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ‖(h * (1 - r) / 2) • (g (y + h * r) - g (y + (-h) * r))‖ ≤ M₂ * h * (1 - r) := by
    intro r hr; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hr.1, hr.2, hh])]
    rcases hr.2.eq_or_lt with rfl | hr_lt
    · simp
    · have hp : y + h * r ∈ Set.Ioo (y - h) (y + h) :=
        ⟨by nlinarith [hr.1, hr_lt], by nlinarith [hr.1, hr_lt]⟩
      have hm : y + (-h) * r ∈ Set.Ioo (y - h) (y + h) :=
        ⟨by nlinarith [hr.1, hr_lt], by nlinarith [hr.1, hr_lt]⟩
      have hnorm : ‖g (y + h * r) - g (y + (-h) * r)‖ ≤ 2 * M₂ := by
        dsimp only [g]; rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 2 hp,
          iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 2 hm]
        exact (norm_sub_le _ _).trans (by
          linarith [hM _ (Set.Ioo_subset_Icc_self hp), hM _ (Set.Ioo_subset_Icc_self hm)])
      calc (h * (1 - r) / 2) * ‖g (y + h * r) - g (y + (-h) * r)‖
          ≤ (h * (1 - r) / 2) * (2 * M₂) :=
            mul_le_mul_of_nonneg_left hnorm (by nlinarith [hr.1, hr_lt, hh])
        _ = M₂ * h * (1 - r) := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
  rw [herr]; refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) (1 : ℝ), integral_id]
  norm_num; ring

private lemma norm_derivWithin_sub_le_of_contDiffOn_two {f : ℝ → E} {a b x y M₂ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDeriv 2 f t‖ ≤ M₂) :
    ‖derivWithin f (Set.Icc a b) y - derivWithin f (Set.Icc a b) x‖ ≤ M₂ * |y - x| := by
  set I : Set ℝ := Set.Icc a b
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hsub : Set.uIcc x y ⊆ I := Set.uIcc_subset_Icc hx hy
  have hg_cd : ContDiffOn ℝ 1 (derivWithin f I) I := by
    rw [← iteratedDerivWithin_one]
    exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI_ud).mp hf).2
  have hrem := taylor_integral_remainder (n := 0) (hg_cd.mono hsub)
  rw [taylor_within_zero_eval] at hrem
  have hcongr :
      (∫ t in x..y, ((y - t) ^ 0 / (0 ! : ℝ)) •
          iteratedDerivWithin (0 + 1) (derivWithin f I) (Set.uIcc x y) t) =
        ∫ t in x..y, iteratedDeriv 2 f t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add,
      iteratedDerivWithin_one]
    have ht' : t ∈ Set.Ioo (min x y) (max x y) := ht
    have hu_nhds : Set.uIcc x y ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht') Set.Ioo_subset_Icc_self
    have ht_Ioo : t ∈ Set.Ioo a b :=
      ⟨(le_min hx.1 hy.1).trans_lt ht'.1, ht'.2.trans_le (max_le hx.2 hy.2)⟩
    have hfun : derivWithin f I =ᶠ[𝓝 t] deriv f :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    rw [derivWithin_of_mem_nhds hu_nhds, hfun.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hcongr] at hrem; rw [hrem]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hM t (hsub (Set.uIoc_subset_uIcc ht))

/-- **Shifted centered-difference `C²` truncation bound (within-interval derivative)**:
if `0 < h`, `ContDiffOn ℝ 2 f (Set.Icc (min (y - h) x) (max (y + h) x))`, `|y - x| ≤ d`, and
`‖iteratedDeriv 2 f t‖ ≤ M₂` on `Set.Icc (min (y - h) x) (max (y + h) x)`, then
`‖centeredFirstDiff h f y - derivWithin f (Set.Icc (min (y - h) x) (max (y + h) x)) x‖ ≤
M₂ * (h / 2 + d)`. -/
theorem norm_shiftedCenteredFirstDiff_sub_derivWithin_le {f : ℝ → E} {x y h d M₂ : ℝ}
    (hh : 0 < h)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (min (y - h) x) (max (y + h) x)))
    (hdist : |y - x| ≤ d)
    (hM : ∀ t ∈ Set.Icc (min (y - h) x) (max (y + h) x), ‖iteratedDeriv 2 f t‖ ≤ M₂) :
    ‖centeredFirstDiff h f y -
        derivWithin f (Set.Icc (min (y - h) x) (max (y + h) x)) x‖ ≤
      M₂ * (h / 2 + d) := by
  set I : Set ℝ := Set.Icc (min (y - h) x) (max (y + h) x)
  have hab : min (y - h) x < max (y + h) x :=
    (min_le_left _ _).trans_lt ((by linarith : y - h < y + h).trans_le (le_max_left _ _))
  have hy_sub : Set.Icc (y - h) (y + h) ⊆ I :=
    Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hx_mem : x ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
  have hy_mem : y ∈ I := hy_sub ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM y hy_mem)
  have h1 := norm_centeredFirstDiff_sub_deriv_le_of_contDiffOn_two hh (hf.mono hy_sub)
    fun t ht ↦ hM t (hy_sub ht)
  have hdy : derivWithin f I y = deriv f y :=
    derivWithin_of_mem_nhds (mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hy_sub)
  have h2 : ‖deriv f y - derivWithin f I x‖ ≤ M₂ * |y - x| := by
    rw [← hdy]; exact norm_derivWithin_sub_le_of_contDiffOn_two hab hf hx_mem hy_mem hM
  calc ‖centeredFirstDiff h f y - derivWithin f I x‖
      = ‖(centeredFirstDiff h f y - deriv f y) + (deriv f y - derivWithin f I x)‖ := by
        congr 1; abel
    _ ≤ ‖centeredFirstDiff h f y - deriv f y‖ + ‖deriv f y - derivWithin f I x‖ :=
        norm_add_le _ _
    _ ≤ (M₂ / 2) * h + M₂ * |y - x| := add_le_add h1 h2
    _ ≤ (M₂ / 2) * h + M₂ * d := by gcongr
    _ = M₂ * (h / 2 + d) := by ring

/-- **Shifted centered-difference `C²` truncation bound**:
if `0 < h`, `ContDiffOn ℝ 2 f (Set.Icc (min (y - h) x) (max (y + h) x))`, `DifferentiableAt ℝ f x`,
`|y - x| ≤ d`, and `‖iteratedDeriv 2 f t‖ ≤ M₂` on `Set.Icc (min (y - h) x) (max (y + h) x)`,
then `‖centeredFirstDiff h f y - deriv f x‖ ≤ M₂ * (h / 2 + d)`. -/
theorem norm_shiftedCenteredFirstDiff_sub_deriv_le {f : ℝ → E} {x y h d M₂ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (min (y - h) x) (max (y + h) x)))
    (hfx : DifferentiableAt ℝ f x) (hdist : |y - x| ≤ d)
    (hM : ∀ t ∈ Set.Icc (min (y - h) x) (max (y + h) x), ‖iteratedDeriv 2 f t‖ ≤ M₂) :
    ‖centeredFirstDiff h f y - deriv f x‖ ≤ M₂ * (h / 2 + d) := by
  have hab : min (y - h) x < max (y + h) x :=
    (min_le_left _ _).trans_lt ((by linarith : y - h < y + h).trans_le (le_max_left _ _))
  rw [← derivWithin_eq_deriv_of_differentiableAt
    (uniqueDiffOn_Icc hab x ⟨min_le_right _ _, le_max_right _ _⟩) hfx]
  exact norm_shiftedCenteredFirstDiff_sub_derivWithin_le hh hf hdist hM

/-- Asymptotic `O(h ^ 2)` truncation consistency of `centeredFirstDiff` at `𝓝[≠] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem centeredFirstDiff_sub_deriv_isBigO_nhdsNE {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    (fun h ↦ centeredFirstDiff h f x - deriv f x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, hcd, hM⟩ := exists_closedBall_contDiffOn_and_iteratedDeriv_bound hf
  set M₃ : ℝ := ‖iteratedDeriv 3 f x‖ + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨M₃ / 6, Filter.mem_of_superset (mem_nhdsWithin.mpr ⟨Set.Ioo (-δ) δ, isOpen_Ioo,
    ⟨by linarith, hδ⟩, fun _ ht ↦ ht⟩) fun h hh ↦ ?_⟩
  have hsub : Set.Icc (x - |h|) (x + |h|) ⊆ Set.Icc (x - δ) (x + δ) := by
    have habs : |h| < δ := abs_lt.mpr hh.1
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hbd := norm_centeredFirstDiff_sub_deriv_le (abs_pos.mpr hh.2) (hcd.mono hsub)
    fun t ht ↦ hM t (hsub ht)
  change ‖centeredFirstDiff h f x - deriv f x‖ ≤ (M₃ / 6) * ‖h ^ 2‖
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  rcases lt_or_gt_of_ne hh.2 with hh_neg | hh_pos
  · rw [abs_of_neg hh_neg, centeredFirstDiff_neg, neg_sq] at hbd; exact hbd
  · rw [abs_of_pos hh_pos] at hbd; exact hbd

/-- Asymptotic `O(h ^ 2)` truncation consistency of `centeredFirstDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem centeredFirstDiff_sub_deriv_isBigO {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    (fun h ↦ centeredFirstDiff h f x - deriv f x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
  (centeredFirstDiff_sub_deriv_isBigO_nhdsNE hf).mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Asymptotic `O(s ^ 2)` truncation consistency of `forwardSecondOrderDiff` at `𝓝[≠] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem forwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) :
    (fun s ↦ forwardSecondOrderDiff s f x - deriv f x) =O[𝓝[≠] 0] (fun s ↦ s ^ 2) := by
  obtain ⟨δ, hδ, hcd, hM⟩ := exists_closedBall_contDiffOn_and_iteratedDeriv_bound hf
  have hfx : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  set M₃ : ℝ := ‖iteratedDeriv 3 f x‖ + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨M₃ / 3, Filter.mem_of_superset (mem_nhdsWithin.mpr ⟨Set.Ioo (-(δ / 2)) (δ / 2),
    isOpen_Ioo, ⟨by linarith, by linarith⟩, fun _ ht ↦ ht⟩) fun s hs ↦ ?_⟩
  have hsub : Set.uIcc x (x + 2 * s) ⊆ Set.Icc (x - δ) (x + δ) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have hbd := norm_forwardSecondOrderDiff_sub_deriv_le hs.2 (hcd.mono hsub) hfx
    fun t ht ↦ hM t (hsub ht)
  change ‖forwardSecondOrderDiff s f x - deriv f x‖ ≤ (M₃ / 3) * ‖s ^ 2‖
  rw [Real.norm_eq_abs, abs_pow, sq_abs]; exact hbd

/-- Asymptotic `O(h ^ 2)` truncation consistency of `forwardSecondOrderDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem forwardSecondOrderDiff_sub_deriv_isBigO {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    (fun h ↦ forwardSecondOrderDiff h f x - deriv f x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
  (forwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE hf).mono
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Asymptotic `O(h ^ 2)` truncation consistency of `backwardSecondOrderDiff` at `𝓝[≠] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem backwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) :
    (fun h ↦ backwardSecondOrderDiff h f x - deriv f x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  have htend : Filter.Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with h hh; exact neg_ne_zero.mpr hh)
  refine ((forwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE hf).comp_tendsto htend).congr'
    (Eventually.of_forall fun h ↦ by simp [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg])
    (Eventually.of_forall fun h ↦ by simp)

/-- Asymptotic `O(h ^ 2)` truncation consistency of `backwardSecondOrderDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 f x`. -/
theorem backwardSecondOrderDiff_sub_deriv_isBigO {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    (fun h ↦ backwardSecondOrderDiff h f x - deriv f x) =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
  (backwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE hf).mono
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Asymptotic `O(h)` truncation consistency of shifted `centeredFirstDiff h f (y h)` at
`𝓝[>] 0` when `ContDiffAt ℝ 2 f x` and `(fun h ↦ y h - x) =O[𝓝[>] 0] id`. -/
theorem shiftedCenteredFirstDiff_sub_deriv_isBigO {f : ℝ → E} {x : ℝ} {y : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hy : (fun h ↦ y h - x) =O[𝓝[>] 0] id) :
    (fun h ↦ centeredFirstDiff h f (y h) - deriv f x) =O[𝓝[>] 0] id := by
  obtain ⟨δ, hδ, hcd, hM⟩ := exists_closedBall_contDiffOn_and_iteratedDeriv_bound hf
  have hfx : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  set M₂ : ℝ := ‖iteratedDeriv 2 f x‖ + 1
  rw [Asymptotics.isBigO_iff] at hy ⊢; obtain ⟨C, hC⟩ := hy
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hmem_pos : Set.Ioo 0 (δ / (C' + 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos hδ (by linarith))
  refine ⟨M₂ * (1 / 2 + C'), Filter.mem_of_superset (Filter.inter_mem hmem_pos hC)
    fun h ⟨hh_mem, hyh⟩ ↦ ?_⟩
  have hh_pos : 0 < h := hh_mem.1
  change ‖y h - x‖ ≤ C * ‖id h‖ at hyh
  have hyh_abs : |y h - x| ≤ C' * h := by
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hh_pos] at hyh
    exact hyh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le)
  have hbound_h : (C' + 1) * h ≤ δ := by
    have hlt : h * (C' + 2) < δ := (lt_div_iff₀ (by linarith : 0 < C' + 2)).mp hh_mem.2; nlinarith
  have hsub : Set.Icc (min (y h - h) x) (max (y h + h) x) ⊆ Set.Icc (x - δ) (x + δ) :=
    Set.Icc_subset_Icc (le_min (by linarith [(abs_le.mp hyh_abs).1]) (by linarith))
      (max_le (by linarith [(abs_le.mp hyh_abs).2]) (by linarith))
  have hbd := norm_shiftedCenteredFirstDiff_sub_deriv_le hh_pos (hcd.mono hsub) hfx hyh_abs
    fun t ht ↦ hM t (hsub ht)
  refine hbd.trans_eq ?_; rw [id_eq, Real.norm_eq_abs, abs_of_pos hh_pos]; ring

end CompleteSpaceBounds

end LocalizedBounds

/-! ### 4. Directional / Multivariable Euclidean Specializations -/

section DirectionalEuclidean

variable {d : ℕ}

/-- Directional second-order centered first-difference operator along coordinate axis `k : Fin d`
on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def dirCenteredFirstDiff (k : Fin d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  centeredFirstDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0

theorem dirCenteredFirstDiff_def (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirCenteredFirstDiff k h u =
      fun x ↦ centeredFirstDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0 := rfl

@[grind =]
theorem dirCenteredFirstDiff_apply (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k h u x =
      (2 * h)⁻¹ * (u (x + h • EuclideanSpace.single k 1) -
        u (x - h • EuclideanSpace.single k 1)) := by
  simp only [dirCenteredFirstDiff, centeredFirstDiff_apply, zero_add, zero_sub, neg_smul,
    ← sub_eq_add_neg, smul_eq_mul]

/-- Directional three-point second-order forward difference operator along coordinate axis
`k : Fin d` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def dirForwardSecondOrderDiff (k : Fin d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  forwardSecondOrderDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0

theorem dirForwardSecondOrderDiff_def (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirForwardSecondOrderDiff k h u =
      fun x ↦ forwardSecondOrderDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0 := rfl

@[grind =]
theorem dirForwardSecondOrderDiff_apply (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirForwardSecondOrderDiff k h u x =
      (2 * h)⁻¹ * ((-3 : ℝ) * u x + 4 * u (x + h • EuclideanSpace.single k 1) -
        u (x + (2 * h) • EuclideanSpace.single k 1)) := by
  simp only [dirForwardSecondOrderDiff, forwardSecondOrderDiff_apply, zero_smul, add_zero,
    zero_add, smul_eq_mul]

/-- Directional three-point second-order backward difference operator along coordinate axis
`k : Fin d` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def dirBackwardSecondOrderDiff (k : Fin d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  backwardSecondOrderDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0

theorem dirBackwardSecondOrderDiff_def (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirBackwardSecondOrderDiff k h u =
      fun x ↦ backwardSecondOrderDiff h (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0 := rfl

@[grind =]
theorem dirBackwardSecondOrderDiff_apply (k : Fin d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h u x =
      (2 * h)⁻¹ * ((3 : ℝ) * u x - 4 * u (x - h • EuclideanSpace.single k 1) +
        u (x - (2 * h) • EuclideanSpace.single k 1)) := by
  simp only [dirBackwardSecondOrderDiff, backwardSecondOrderDiff_apply, zero_smul, add_zero,
    zero_sub, neg_smul, ← sub_eq_add_neg, smul_eq_mul]

theorem dirBackwardSecondOrderDiff_eq_dirForwardSecondOrderDiff_neg (k : Fin d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h u x = dirForwardSecondOrderDiff k (-h) u x :=
  backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg h _ 0

@[simp] theorem dirCenteredFirstDiff_const (k : Fin d) (h c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k h (fun _ ↦ c) x = 0 := centeredFirstDiff_const h c 0

@[simp] theorem dirForwardSecondOrderDiff_const (k : Fin d) (h c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirForwardSecondOrderDiff k h (fun _ ↦ c) x = 0 := forwardSecondOrderDiff_const h c 0

@[simp] theorem dirBackwardSecondOrderDiff_const (k : Fin d) (h c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h (fun _ ↦ c) x = 0 := backwardSecondOrderDiff_const h c 0

@[simp] theorem dirCenteredFirstDiff_neg (k : Fin d) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k (-h) u x = dirCenteredFirstDiff k h u x := centeredFirstDiff_neg h _ 0

@[simp] theorem dirCenteredFirstDiff_add (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k h (fun y ↦ u y + v y) x =
      dirCenteredFirstDiff k h u x + dirCenteredFirstDiff k h v x := centeredFirstDiff_add h _ _ 0

@[simp] theorem dirCenteredFirstDiff_sub (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k h (fun y ↦ u y - v y) x =
      dirCenteredFirstDiff k h u x - dirCenteredFirstDiff k h v x := centeredFirstDiff_sub h _ _ 0

@[simp] theorem dirCenteredFirstDiff_smul (k : Fin d) (h a : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirCenteredFirstDiff k h (fun y ↦ a * u y) x = a * dirCenteredFirstDiff k h u x :=
  centeredFirstDiff_smul h a _ 0

@[simp] theorem dirForwardSecondOrderDiff_add (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirForwardSecondOrderDiff k h (fun y ↦ u y + v y) x =
      dirForwardSecondOrderDiff k h u x + dirForwardSecondOrderDiff k h v x :=
  forwardSecondOrderDiff_add h _ _ 0

@[simp] theorem dirForwardSecondOrderDiff_sub (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirForwardSecondOrderDiff k h (fun y ↦ u y - v y) x =
      dirForwardSecondOrderDiff k h u x - dirForwardSecondOrderDiff k h v x :=
  forwardSecondOrderDiff_sub h _ _ 0

@[simp] theorem dirForwardSecondOrderDiff_smul (k : Fin d) (h a : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirForwardSecondOrderDiff k h (fun y ↦ a * u y) x = a * dirForwardSecondOrderDiff k h u x :=
  forwardSecondOrderDiff_smul h a _ 0

@[simp] theorem dirBackwardSecondOrderDiff_add (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h (fun y ↦ u y + v y) x =
      dirBackwardSecondOrderDiff k h u x + dirBackwardSecondOrderDiff k h v x :=
  backwardSecondOrderDiff_add h _ _ 0

@[simp] theorem dirBackwardSecondOrderDiff_sub (k : Fin d) (h : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h (fun y ↦ u y - v y) x =
      dirBackwardSecondOrderDiff k h u x - dirBackwardSecondOrderDiff k h v x :=
  backwardSecondOrderDiff_sub h _ _ 0

@[simp] theorem dirBackwardSecondOrderDiff_smul (k : Fin d) (h a : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirBackwardSecondOrderDiff k h (fun y ↦ a * u y) x = a * dirBackwardSecondOrderDiff k h u x :=
  backwardSecondOrderDiff_smul h a _ 0

/-- Unconditional identification of `fderiv ℝ u x (EuclideanSpace.single k 1)` with the `k`-th
coordinate `gradient u x k` of the Euclidean gradient. -/
theorem fderiv_single_eq_gradient_coord (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fderiv ℝ u x (EuclideanSpace.single k 1) = gradient u x k := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial]

/-- Directional derivative along coordinate axis `k : Fin d`: when `DifferentiableAt ℝ u x`,
`deriv (fun t ↦ u (x + t • EuclideanSpace.single k 1)) 0 = fderiv ℝ u x (single k 1)`. -/
theorem deriv_line_eq_fderiv (k : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    deriv (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0 =
      fderiv ℝ u x (EuclideanSpace.single k 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hfx : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hu.hasFDerivAt
  exact (hfx.comp_hasDerivAt 0 hline).deriv

/-- Directional derivative along coordinate axis `k : Fin d` equals `gradient u x k` when
`DifferentiableAt ℝ u x`. -/
theorem deriv_line_eq_gradient_coord (k : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    deriv (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0 = gradient u x k :=
  (deriv_line_eq_fderiv k hu).trans (fderiv_single_eq_gradient_coord u x k)

private lemma mem_segment_centered_of_mem_Icc {k : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (-h) h) :
    x + t • EuclideanSpace.single k 1 ∈
      segment ℝ (x - h • EuclideanSpace.single k 1) (x + h • EuclideanSpace.single k 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  refine ⟨(h - t) / (2 * h), (h + t) / (2 * h),
    div_nonneg (by linarith [ht.2]) (by linarith), div_nonneg (by linarith [ht.1]) (by linarith),
    by field_simp [hh.ne']; ring, ?_⟩
  have h1 : (h - t) / (2 * h) + (h + t) / (2 * h) = 1 := by field_simp [hh.ne']; ring
  have h2 : -((h - t) / (2 * h)) * h + (h + t) / (2 * h) * h = t := by field_simp [hh.ne']; ring
  calc ((h - t) / (2 * h)) • (x - h • e) + ((h + t) / (2 * h)) • (x + h • e)
      = ((h - t) / (2 * h) + (h + t) / (2 * h)) • x +
          (-((h - t) / (2 * h)) * h + (h + t) / (2 * h) * h) • e := by module
    _ = x + t • e := by rw [h1, h2, one_smul]

private lemma mem_segment_two_step_of_mem_uIcc {k : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    {s t : ℝ} (hs : s ≠ 0) (ht : t ∈ Set.uIcc 0 (2 * s)) :
    x + t • EuclideanSpace.single k 1 ∈
      segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hratio : t / (2 * s) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · rw [Set.uIcc_of_ge (by linarith)] at ht
      refine ⟨div_nonneg_of_nonpos ht.2 (by linarith), ?_⟩
      rw [div_le_one_of_neg (by linarith)]; linarith [ht.1]
    · rw [Set.uIcc_of_le (by linarith)] at ht
      exact ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).mpr ht.2⟩
  refine ⟨1 - t / (2 * s), t / (2 * s), sub_nonneg.mpr hratio.2, hratio.1, sub_add_cancel _ _, ?_⟩
  have hcoeff : (t / (2 * s)) * (2 * s) = t := div_mul_cancel₀ t (mul_ne_zero two_ne_zero hs)
  calc (1 - t / (2 * s)) • x + (t / (2 * s)) • (x + (2 * s) • e)
      = ((1 - t / (2 * s)) + t / (2 * s)) • x + ((t / (2 * s)) * (2 * s)) • e := by module
    _ = x + t • e := by rw [sub_add_cancel, one_smul, hcoeff]

private lemma iteratedDeriv_three_line_eq {k : Fin d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u (x + t • EuclideanSpace.single k 1)) :
    iteratedDeriv 3 (fun r : ℝ ↦ u (x + r • EuclideanSpace.single k 1)) t =
      iteratedFDeriv ℝ 3 u (x + t • EuclideanSpace.single k 1)
        (fun _ ↦ EuclideanSpace.single k 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x + r • e
  have h1_fun : deriv γ = fun _ ↦ e := by
    funext r
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const e).const_add x).deriv
  have h2 : iteratedDeriv 2 γ t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1_fun, deriv_const]
  have h3 : iteratedDeriv 3 γ t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1_fun]; simp [deriv_const]
  change iteratedDeriv 3 (u ∘ γ) t = iteratedFDeriv ℝ 3 u (γ t) (fun _ ↦ e)
  rw [iteratedDeriv_vcomp_three hu
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt, congrFun h1_fun t, h2, h3]
  have hz1 : iteratedFDeriv ℝ 2 u (γ t) ![0, e] = 0 :=
    (iteratedFDeriv ℝ 2 u (γ t)).map_coord_zero (0 : Fin 2) rfl
  have hz2 : iteratedFDeriv ℝ 2 u (γ t) ![e, 0] = 0 :=
    (iteratedFDeriv ℝ 2 u (γ t)).map_coord_zero (1 : Fin 2) rfl
  rw [hz1, hz2, smul_zero, map_zero, add_zero, add_zero, add_zero]

private lemma norm_iteratedDeriv_three_line_le {k : Fin d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t M₃ : ℝ}
    (hu : ContDiffAt ℝ 3 u (x + t • EuclideanSpace.single k 1))
    (hM : ‖iteratedFDeriv ℝ 3 u (x + t • EuclideanSpace.single k 1)‖ ≤ M₃) :
    ‖iteratedDeriv 3 (fun r : ℝ ↦ u (x + r • EuclideanSpace.single k 1)) t‖ ≤ M₃ := by
  rw [iteratedDeriv_three_line_eq hu]
  have hop := (iteratedFDeriv ℝ 3 u (x + t • EuclideanSpace.single k 1)).le_opNorm
    (fun _ : Fin 3 ↦ EuclideanSpace.single k 1)
  have he : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
  simp only [he, Finset.prod_const_one, mul_one] at hop
  exact hop.trans hM

private lemma contDiffAt_line_zero {k : Fin d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 3 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0 := by
  have hu0 : ContDiffAt ℝ 3 u (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa only [zero_smul, add_zero] using hu
  exact hu0.comp 0 (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt

private lemma contDiffOn_line_of_contDiffAt {k : Fin d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hu : ∀ t ∈ s, ContDiffAt ℝ 3 u (x + t • EuclideanSpace.single k 1)) :
    ContDiffOn ℝ 3 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) s := fun t ht ↦
  ((hu t ht).comp t (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)
    |>.contDiffWithinAt

/-- **Coordinate-wise `C³` truncation error bound for `dirCenteredFirstDiff`** along the line
segment `[x - h e_k, x + h e_k]`. -/
theorem abs_dirCenteredFirstDiff_sub_gradient_le (k : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ} (hh : 0 < h)
    (hu : ∀ y ∈ segment ℝ (x - h • EuclideanSpace.single k 1)
        (x + h • EuclideanSpace.single k 1), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ segment ℝ (x - h • EuclideanSpace.single k 1)
        (x + h • EuclideanSpace.single k 1), ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirCenteredFirstDiff k h u x - gradient u x k| ≤ (M₃ / 6) * h ^ 2 := by
  have hx_mem : x ∈ segment ℝ (x - h • EuclideanSpace.single k 1)
      (x + h • EuclideanSpace.single k 1) := by
    have hm := mem_segment_centered_of_mem_Icc (k := k) (x := x) (t := 0) hh
      ⟨by linarith, by linarith⟩
    simpa only [zero_smul, add_zero] using hm
  have hx_diff : DifferentiableAt ℝ u x := (hu x hx_mem).differentiableAt (by norm_num)
  rw [dirCenteredFirstDiff, ← deriv_line_eq_gradient_coord k hx_diff, ← Real.norm_eq_abs]
  have hline_cd : ContDiffOn ℝ 3 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1))
      (Set.Icc (0 - h) (0 + h)) := by
    rw [zero_sub, zero_add]
    exact contDiffOn_line_of_contDiffAt fun t ht ↦ hu _ (mem_segment_centered_of_mem_Icc hh ht)
  refine norm_centeredFirstDiff_sub_deriv_le hh hline_cd fun t ht ↦ ?_
  rw [zero_sub, zero_add] at ht
  exact norm_iteratedDeriv_three_line_le (hu _ (mem_segment_centered_of_mem_Icc hh ht))
    (hM _ (mem_segment_centered_of_mem_Icc hh ht))

/-- **Coordinate-wise `C³` truncation error bound for `dirForwardSecondOrderDiff`** along the
line segment `[x, x + 2s e_k]`. Attains the sharp Peano constant `1 / 3`. -/
theorem abs_dirForwardSecondOrderDiff_sub_gradient_le (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {s M₃ : ℝ} (hs : s ≠ 0)
    (hu : ∀ y ∈ segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1),
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirForwardSecondOrderDiff k s u x - gradient u x k| ≤ (M₃ / 3) * s ^ 2 := by
  have hx_mem : x ∈ segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1) := left_mem_segment _ _ _
  have hx_diff : DifferentiableAt ℝ u x := (hu x hx_mem).differentiableAt (by norm_num)
  have hline_diff_0 : DifferentiableAt ℝ (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1)) 0 :=
    (contDiffAt_line_zero (k := k) (hu x hx_mem)).differentiableAt (by norm_num)
  rw [dirForwardSecondOrderDiff, ← deriv_line_eq_gradient_coord k hx_diff, ← Real.norm_eq_abs]
  have hline_cd : ContDiffOn ℝ 3 (fun t : ℝ ↦ u (x + t • EuclideanSpace.single k 1))
      (Set.uIcc 0 (0 + 2 * s)) := by
    rw [zero_add]
    exact contDiffOn_line_of_contDiffAt fun t ht ↦ hu _ (mem_segment_two_step_of_mem_uIcc hs ht)
  refine norm_forwardSecondOrderDiff_sub_deriv_le hs hline_cd hline_diff_0 fun t ht ↦ ?_
  rw [zero_add] at ht
  exact norm_iteratedDeriv_three_line_le (hu _ (mem_segment_two_step_of_mem_uIcc hs ht))
    (hM _ (mem_segment_two_step_of_mem_uIcc hs ht))

/-- **Coordinate-wise `C³` truncation error bound for `dirBackwardSecondOrderDiff`** along the
line segment `[x, x - 2h e_k]`. Attains the sharp Peano constant `1 / 3`. -/
theorem abs_dirBackwardSecondOrderDiff_sub_gradient_le (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ} (hh : h ≠ 0)
    (hu : ∀ y ∈ segment ℝ x (x - (2 * h) • EuclideanSpace.single k 1), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ segment ℝ x (x - (2 * h) • EuclideanSpace.single k 1),
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirBackwardSecondOrderDiff k h u x - gradient u x k| ≤ (M₃ / 3) * h ^ 2 := by
  rw [dirBackwardSecondOrderDiff_eq_dirForwardSecondOrderDiff_neg]
  have heq : x + (2 * (-h)) • EuclideanSpace.single k 1 =
      x - (2 * h) • EuclideanSpace.single k 1 := by rw [mul_neg, neg_smul, ← sub_eq_add_neg]
  rw [← heq] at hu hM
  simpa only [neg_sq] using
    abs_dirForwardSecondOrderDiff_sub_gradient_le k (neg_ne_zero.mpr hh) hu hM

/-- Open-set convenience corollary of `abs_dirCenteredFirstDiff_sub_gradient_le`. -/
theorem abs_dirCenteredFirstDiff_sub_gradient_le_of_contDiffOn (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 3 u U) {x : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ} (hh : 0 < h)
    (hseg : segment ℝ (x - h • EuclideanSpace.single k 1)
      (x + h • EuclideanSpace.single k 1) ⊆ U)
    (hM : ∀ y ∈ segment ℝ (x - h • EuclideanSpace.single k 1)
      (x + h • EuclideanSpace.single k 1), ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirCenteredFirstDiff k h u x - gradient u x k| ≤ (M₃ / 6) * h ^ 2 :=
  abs_dirCenteredFirstDiff_sub_gradient_le k hh
    (fun _ hy ↦ hu.contDiffAt (hU.mem_nhds (hseg hy))) hM

/-- Open-set convenience corollary of `abs_dirForwardSecondOrderDiff_sub_gradient_le`. -/
theorem abs_dirForwardSecondOrderDiff_sub_gradient_le_of_contDiffOn (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 3 u U) {x : EuclideanSpace ℝ (Fin d)} {s M₃ : ℝ} (hs : s ≠ 0)
    (hseg : segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1) ⊆ U)
    (hM : ∀ y ∈ segment ℝ x (x + (2 * s) • EuclideanSpace.single k 1),
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirForwardSecondOrderDiff k s u x - gradient u x k| ≤ (M₃ / 3) * s ^ 2 :=
  abs_dirForwardSecondOrderDiff_sub_gradient_le k hs
    (fun _ hy ↦ hu.contDiffAt (hU.mem_nhds (hseg hy))) hM

/-- Open-set convenience corollary of `abs_dirBackwardSecondOrderDiff_sub_gradient_le`. -/
theorem abs_dirBackwardSecondOrderDiff_sub_gradient_le_of_contDiffOn (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 3 u U) {x : EuclideanSpace ℝ (Fin d)} {h M₃ : ℝ} (hh : h ≠ 0)
    (hseg : segment ℝ x (x - (2 * h) • EuclideanSpace.single k 1) ⊆ U)
    (hM : ∀ y ∈ segment ℝ x (x - (2 * h) • EuclideanSpace.single k 1),
      ‖iteratedFDeriv ℝ 3 u y‖ ≤ M₃) :
    |dirBackwardSecondOrderDiff k h u x - gradient u x k| ≤ (M₃ / 3) * h ^ 2 :=
  abs_dirBackwardSecondOrderDiff_sub_gradient_le k hh
    (fun _ hy ↦ hu.contDiffAt (hU.mem_nhds (hseg hy))) hM

/-- Asymptotic `O(h ^ 2)` consistency of `dirCenteredFirstDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 u x`. -/
theorem dirCenteredFirstDiff_sub_gradient_isBigO (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ dirCenteredFirstDiff k h u x - gradient u x k) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  have hx_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  simpa only [dirCenteredFirstDiff, deriv_line_eq_gradient_coord k hx_diff] using
    centeredFirstDiff_sub_deriv_isBigO (contDiffAt_line_zero (k := k) hu)

/-- Asymptotic `O(h ^ 2)` consistency of `dirForwardSecondOrderDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 u x`. -/
theorem dirForwardSecondOrderDiff_sub_gradient_isBigO (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ dirForwardSecondOrderDiff k h u x - gradient u x k) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  have hx_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  simpa only [dirForwardSecondOrderDiff, deriv_line_eq_gradient_coord k hx_diff] using
    forwardSecondOrderDiff_sub_deriv_isBigO (contDiffAt_line_zero (k := k) hu)

/-- Asymptotic `O(h ^ 2)` consistency of `dirBackwardSecondOrderDiff` at `𝓝[>] 0` when
`ContDiffAt ℝ 3 u x`. -/
theorem dirBackwardSecondOrderDiff_sub_gradient_isBigO (k : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    (fun h ↦ dirBackwardSecondOrderDiff k h u x - gradient u x k) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  have hx_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  simpa only [dirBackwardSecondOrderDiff, deriv_line_eq_gradient_coord k hx_diff] using
    backwardSecondOrderDiff_sub_deriv_isBigO (contDiffAt_line_zero (k := k) hu)

end DirectionalEuclidean

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma deriv_cube_zero : deriv (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
    simpa only [Nat.cast_ofNat] using hasDerivAt_pow 3 (0 : ℝ)
  simp [hd.deriv]

private lemma iteratedDeriv_three_cube (t : ℝ) :
    iteratedDeriv 3 (fun r : ℝ ↦ r ^ 3) t = 6 := by
  have hd1 : iteratedDeriv 1 (fun r : ℝ ↦ r ^ 3) = fun r ↦ 3 * r ^ 2 := by
    ext r; rw [iteratedDeriv_one]; exact (hasDerivAt_pow 3 r).deriv
  have hd2 : iteratedDeriv 2 (fun r : ℝ ↦ r ^ 3) = fun r ↦ 6 * r := by
    ext r; rw [iteratedDeriv_succ, hd1]
    exact (by convert (hasDerivAt_pow 2 r).const_mul (3 : ℝ) using 1; ring :
      HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2) (6 * r) r).deriv
  rw [iteratedDeriv_succ, hd2]
  exact (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (6 : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 6 * r) 6 t).deriv

/-- **Sharp Peano-constant witness on `t ↦ t ^ 3` at `0`**: for every `h ≠ 0`,
`forwardSecondOrderDiff h (fun t ↦ t ^ 3) 0 - deriv (fun t ↦ t ^ 3) 0 = -2 * h ^ 2`, attaining
exact equality `‖error‖ = (M₃ / 3) * h ^ 2` with `M₃ = 6`. -/
theorem forwardSecondOrderDiff_cube_zero {h : ℝ} (hh : h ≠ 0) :
    forwardSecondOrderDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t ↦ t ^ 3) 0 = -2 * h ^ 2 ∧
      ‖forwardSecondOrderDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t ↦ t ^ 3) 0‖ =
        ((6 : ℝ) / 3) * h ^ 2 ∧
      ∀ t : ℝ, ‖iteratedDeriv 3 (fun r : ℝ ↦ r ^ 3) t‖ = 6 := by
  have hval : forwardSecondOrderDiff h (fun t : ℝ ↦ t ^ 3) 0 = -2 * h ^ 2 := by
    simp only [forwardSecondOrderDiff_apply, smul_eq_mul, zero_add]; field_simp [hh]; ring
  rw [hval, deriv_cube_zero, sub_zero]
  refine ⟨rfl, ?_, fun t ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg h)]; ring
  · rw [iteratedDeriv_three_cube, Real.norm_eq_abs, abs_of_pos (by norm_num)]

/-- **Sharp Peano-constant witness for `centeredFirstDiff` on `t ↦ t ^ 3` at `0`**:
attains exact equality `‖error‖ = (6 / 6) * h ^ 2 = h ^ 2`. -/
theorem centeredFirstDiff_cube_zero {h : ℝ} (hh : h ≠ 0) :
    centeredFirstDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t : ℝ ↦ t ^ 3) 0 = h ^ 2 ∧
      ‖centeredFirstDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t : ℝ ↦ t ^ 3) 0‖ =
        ((6 : ℝ) / 6) * h ^ 2 := by
  have hval : centeredFirstDiff h (fun t : ℝ ↦ t ^ 3) 0 = h ^ 2 := by
    simp only [centeredFirstDiff_apply, smul_eq_mul, zero_add, zero_sub]; field_simp [hh]; ring
  rw [hval, deriv_cube_zero, sub_zero]
  refine ⟨rfl, ?_⟩; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]; ring

/-- **Sharp Peano-constant witness for `backwardSecondOrderDiff` on `t ↦ t ^ 3` at `0`**:
attains exact equality `‖error‖ = (6 / 3) * h ^ 2 = 2 * h ^ 2`. -/
theorem backwardSecondOrderDiff_cube_zero {h : ℝ} (hh : h ≠ 0) :
    backwardSecondOrderDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t : ℝ ↦ t ^ 3) 0 =
        -2 * h ^ 2 ∧
      ‖backwardSecondOrderDiff h (fun t : ℝ ↦ t ^ 3) 0 - deriv (fun t : ℝ ↦ t ^ 3) 0‖ =
        ((6 : ℝ) / 3) * h ^ 2 := by
  rw [backwardSecondOrderDiff_eq_forwardSecondOrderDiff_neg]
  have h := forwardSecondOrderDiff_cube_zero (neg_ne_zero.mpr hh)
  simpa only [neg_sq] using And.intro h.1 h.2.1

/-- **Quadratic exactness witness**: for every `h ≠ 0`, `forwardSecondOrderDiff` recovers the
exact derivative `7` of `t ↦ 3 * t ^ 2 - 5 * t + 7` at `t = 2` with zero truncation error. -/
theorem forwardSecondOrderDiff_quadratic_exact_witness {h : ℝ} (hh : h ≠ 0) :
    forwardSecondOrderDiff h (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 2 = 7 ∧
      forwardSecondOrderDiff h (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 2 =
        deriv (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 2 := by
  have hf_eq : (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) = fun t : ℝ ↦ 7 + (-5) * t + 3 * t ^ 2 := by
    ext t; ring
  have hval : forwardSecondOrderDiff h (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 2 = 7 := by
    rw [hf_eq, forwardSecondOrderDiff_quadratic_real hh]; norm_num
  have hderiv : deriv (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 2 = 7 := by
    have h1 := (hasDerivAt_pow 2 (2 : ℝ)).const_mul 3
    have h2 := (hasDerivAt_id' (2 : ℝ)).const_mul 5
    exact (by convert (h1.sub h2).add_const 7 using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 5 * t + 7) 7 2).deriv
  exact ⟨hval, hval.trans hderiv.symm⟩

/-- **Totalized zero-step degeneracy witness**: at `h = 0`, `forwardSecondOrderDiff 0 id 0 = 0`,
which disagrees with `deriv id 0 = 1`. -/
theorem forwardSecondOrderDiff_zero_step_witness :
    forwardSecondOrderDiff 0 (id : ℝ → ℝ) 0 = 0 ∧
      deriv (id : ℝ → ℝ) 0 = 1 ∧
      forwardSecondOrderDiff 0 (id : ℝ → ℝ) 0 ≠ deriv (id : ℝ → ℝ) 0 := by
  have hderiv : deriv (id : ℝ → ℝ) 0 = 1 := deriv_id 0
  refine ⟨forwardSecondOrderDiff_zero_step id 0, hderiv, ?_⟩
  rw [forwardSecondOrderDiff_zero_step, hderiv]; norm_num

/-- **2D Euclidean directional Peano-constant witness**: for `u (x) = (x 0) ^ 3` on
`EuclideanSpace ℝ (Fin 2)` at `x = 0` along axis `0`, `dirForwardSecondOrderDiff` attains the
sharp error `2 * h ^ 2 = (6 / 3) * h ^ 2` for every `h ≠ 0`. -/
theorem dirForwardSecondOrderDiff_cube_witness {h : ℝ} (hh : h ≠ 0) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3
    dirForwardSecondOrderDiff 0 h u 0 - gradient u 0 0 = -2 * h ^ 2 ∧
      |dirForwardSecondOrderDiff 0 h u 0 - gradient u 0 0| = ((6 : ℝ) / 3) * h ^ 2 := by
  intro u
  have he : (fun t : ℝ ↦ u (0 + t • EuclideanSpace.single (0 : Fin 2) 1)) =
      fun t : ℝ ↦ t ^ 3 := by ext t; simp [u]
  have hu_diff : DifferentiableAt ℝ u 0 := by
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact (hproj.differentiableAt).pow 3
  have hgrad : gradient u 0 0 = 0 := by
    rw [← deriv_line_eq_gradient_coord 0 hu_diff, he, deriv_cube_zero]
  have hfwd : dirForwardSecondOrderDiff 0 h u 0 = -2 * h ^ 2 := by
    rw [dirForwardSecondOrderDiff, he]
    have hc := (forwardSecondOrderDiff_cube_zero hh).1
    rwa [deriv_cube_zero, sub_zero] at hc
  rw [hfwd, hgrad, sub_zero]
  refine ⟨rfl, ?_⟩
  rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg h)]; ring

end Witnesses

end NumericalAnalysis
