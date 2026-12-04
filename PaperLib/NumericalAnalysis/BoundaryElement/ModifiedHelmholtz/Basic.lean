/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Modified Helmholtz Green's Convolution Operators and Calculus

This module develops the continuous analytical theory of one-dimensional screened Poisson
(modified Helmholtz) Green's convolution operators on compact intervals `Set.Icc a b`
(`0 < α`, `a < b`), including directional forward/backward sweeps, positivity and `L^∞`
contraction bounds, relative endpoint Robin relations, and second-order fundamental-calculus
identities via `HasDerivWithinAt` and `derivWithin`.

## Main definitions

- `PaperLib.BoundaryElement.modifiedHelmholtzRight`: forward one-dimensional modified Helmholtz
  sweep `α * ∫ y in a..x, Real.exp (-α * (x - y)) * f y`.
- `PaperLib.BoundaryElement.modifiedHelmholtzLeft`: backward one-dimensional modified Helmholtz
  sweep `α * ∫ y in x..b, Real.exp (-α * (y - x)) * f y`.
- `PaperLib.BoundaryElement.modifiedHelmholtzConv`: symmetric one-dimensional modified Helmholtz
  Green's convolution.
- `PaperLib.BoundaryElement.modifiedHelmholtzGenSol`: general classical modified Helmholtz
  superposition on `[a, b]` with boundary-layer amplitudes `A` and `B`.

## Main results

- `PaperLib.BoundaryElement.modifiedHelmholtzConv_eq_integral_abs`,
  `PaperLib.BoundaryElement.modifiedHelmholtzRight_const`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLeft_const`,
  `PaperLib.BoundaryElement.modifiedHelmholtzConv_const`,
  `PaperLib.BoundaryElement.modifiedHelmholtzConv_nonneg`,
  `PaperLib.BoundaryElement.modifiedHelmholtzConv_mono`,
  `PaperLib.BoundaryElement.abs_modifiedHelmholtzConv_le_mul`,
  `PaperLib.BoundaryElement.abs_modifiedHelmholtzConv_le`: kernel representation, linearity,
  monotonicity, constant-source evaluation, and `L^∞` contraction bounds.
- `PaperLib.BoundaryElement.hasDerivWithinAt_modifiedHelmholtzRight`,
  `PaperLib.BoundaryElement.hasDerivWithinAt_modifiedHelmholtzLeft`,
  `PaperLib.BoundaryElement.hasDerivWithinAt_modifiedHelmholtzConv`,
  `PaperLib.BoundaryElement.hasDerivWithinAt_modifiedHelmholtzGenSol`,
  `PaperLib.BoundaryElement.derivWithin_modifiedHelmholtzConv_left`,
  `PaperLib.BoundaryElement.derivWithin_modifiedHelmholtzConv_right`,
  `PaperLib.BoundaryElement.derivWithin_derivWithin_modifiedHelmholtzConv`,
  `PaperLib.BoundaryElement.derivWithin_derivWithin_modifiedHelmholtzGenSol`,
  `PaperLib.BoundaryElement.modifiedHelmholtzConv_sub_inv_sq_derivWithin_eq`,
  `PaperLib.BoundaryElement.modifiedHelmholtzGenSol_sub_inv_sq_derivWithin_eq`,
  `PaperLib.BoundaryElement.deriv_deriv_modifiedHelmholtzConv_of_mem_Ioo`,
  `PaperLib.BoundaryElement.deriv_deriv_modifiedHelmholtzGenSol_of_mem_Ioo`: first- and
  second-order differential equations, endpoint Robin identities, and interior two-sided
  derivatives.

## Implementation notes

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Derivatives on `[a, b]` are formulated via `HasDerivWithinAt`
and `derivWithin` relative to `Set.Icc a b` so that interior points and boundary endpoints are
treated uniformly without unguarded derivatives outside `[a, b]`.

## References

* H. Cheng, J. Huang, and T. J. Leiterman, *An adaptive fast solver for the modified Helmholtz
  equation in two dimensions*, J. Comput. Phys. (2005), DOI `10.1016/j.jcp.2005.06.006`.
* A. S. Fokas, *A spectral collocation method for the Laplace and modified Helmholtz equations in
  a convex polygon*, IMA J. Numer. Anal. (2009), DOI `10.1093/imanum/drn079`.

## Tags

boundary element method, modified Helmholtz equation, screened Poisson equation, Green's function,
exponential sweep, fundamental theorem of calculus
-/

public section

namespace PaperLib.BoundaryElement

section OperatorsAndBounds

/-- Forward one-dimensional modified Helmholtz sweep `α * ∫ y in a..x, exp (-α * (x - y)) * f y`. -/
@[expose] noncomputable def modifiedHelmholtzRight (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * ∫ y in a..x, Real.exp (-α * (x - y)) * f y

lemma modifiedHelmholtzRight_def (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzRight α a f x = α * ∫ y in a..x, Real.exp (-α * (x - y)) * f y := rfl

/-- Backward one-dimensional modified Helmholtz sweep
`α * ∫ y in x..b, exp (-α * (y - x)) * f y`. -/
@[expose] noncomputable def modifiedHelmholtzLeft (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * ∫ y in x..b, Real.exp (-α * (y - x)) * f y

lemma modifiedHelmholtzLeft_def (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzLeft α b f x = α * ∫ y in x..b, Real.exp (-α * (y - x)) * f y := rfl

/-- Symmetric one-dimensional modified Helmholtz Green's convolution. -/
@[expose] noncomputable def modifiedHelmholtzConv (α a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) / 2

lemma modifiedHelmholtzConv_def (α a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzConv α a b f x =
      (modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) / 2 := rfl

/-- General classical modified Helmholtz superposition on `[a, b]` with boundary-layer amplitudes
`A` and `B`. -/
@[expose] noncomputable def modifiedHelmholtzGenSol (α a b : ℝ) (f : ℝ → ℝ) (A B x : ℝ) : ℝ :=
  modifiedHelmholtzConv α a b f x + A * Real.exp (-α * (x - a)) + B * Real.exp (-α * (b - x))

lemma modifiedHelmholtzGenSol_def (α a b : ℝ) (f : ℝ → ℝ) (A B x : ℝ) :
    modifiedHelmholtzGenSol α a b f A B x =
      modifiedHelmholtzConv α a b f x +
        A * Real.exp (-α * (x - a)) + B * Real.exp (-α * (b - x)) := rfl

@[simp, grind =]
theorem modifiedHelmholtzRight_self (α a : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzRight α a f a = 0 := by simp [modifiedHelmholtzRight]

@[simp, grind =]
theorem modifiedHelmholtzLeft_self (α b : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLeft α b f b = 0 := by simp [modifiedHelmholtzLeft]

@[simp, grind =]
theorem modifiedHelmholtzRight_zero_param (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzRight 0 a f x = 0 := by simp [modifiedHelmholtzRight]

@[simp, grind =]
theorem modifiedHelmholtzLeft_zero_param (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzLeft 0 b f x = 0 := by simp [modifiedHelmholtzLeft]

@[simp, grind =]
theorem modifiedHelmholtzConv_zero_param (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzConv 0 a b f x = 0 := by simp [modifiedHelmholtzConv]

/-- At `x = a`, `modifiedHelmholtzConv` equals half the backward sweep. -/
theorem modifiedHelmholtzConv_left (α a b : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzConv α a b f a = modifiedHelmholtzLeft α b f a / 2 := by
  simp [modifiedHelmholtzConv]

/-- At `x = b`, `modifiedHelmholtzConv` equals half the forward sweep. -/
theorem modifiedHelmholtzConv_right (α a b : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzConv α a b f b = modifiedHelmholtzRight α a f b / 2 := by
  simp [modifiedHelmholtzConv]

@[simp, grind =]
theorem modifiedHelmholtzGenSol_zero_zero (α a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzGenSol α a b f 0 0 x = modifiedHelmholtzConv α a b f x := by
  simp [modifiedHelmholtzGenSol]

/-- Endpoint value of `modifiedHelmholtzGenSol` at `x = a`. -/
theorem modifiedHelmholtzGenSol_left (α a b : ℝ) (f : ℝ → ℝ) (A B : ℝ) :
    modifiedHelmholtzGenSol α a b f A B a =
      modifiedHelmholtzConv α a b f a + A + B * Real.exp (-α * (b - a)) := by
  simp [modifiedHelmholtzGenSol]

/-- Endpoint value of `modifiedHelmholtzGenSol` at `x = b`. -/
theorem modifiedHelmholtzGenSol_right (α a b : ℝ) (f : ℝ → ℝ) (A B : ℝ) :
    modifiedHelmholtzGenSol α a b f A B b =
      modifiedHelmholtzConv α a b f b + A * Real.exp (-α * (b - a)) + B := by
  simp [modifiedHelmholtzGenSol]

/-- Factorization pulling `exp (-α * x)` out of the forward sweep integral. -/
theorem modifiedHelmholtzRight_eq_mul_integral (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzRight α a f x =
      α * Real.exp (-α * x) * ∫ y in a..x, Real.exp (α * y) * f y := by
  rw [modifiedHelmholtzRight, mul_assoc,
    ← intervalIntegral.integral_const_mul (Real.exp (-α * x))]
  refine congrArg (α * ·) (intervalIntegral.integral_congr fun y _ ↦ ?_)
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- Factorization pulling `exp (α * x)` out of the backward sweep integral. -/
theorem modifiedHelmholtzLeft_eq_mul_integral (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzLeft α b f x =
      α * Real.exp (α * x) * ∫ y in x..b, Real.exp (-α * y) * f y := by
  rw [modifiedHelmholtzLeft, mul_assoc,
    ← intervalIntegral.integral_const_mul (Real.exp (α * x))]
  refine congrArg (α * ·) (intervalIntegral.integral_congr fun y _ ↦ ?_)
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

private lemma intervalIntegrable_exp_right {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    IntervalIntegrable (fun y ↦ Real.exp (-α * (x - y)) * f y) MeasureTheory.volume a x := by
  have hexp : Continuous (fun y ↦ Real.exp (-α * (x - y))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  exact (hexp.continuousOn.mul (hf.mono (Set.Icc_subset_Icc le_rfl hx.2))).intervalIntegrable_of_Icc
    hx.1

private lemma intervalIntegrable_exp_left {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    IntervalIntegrable (fun y ↦ Real.exp (-α * (y - x)) * f y) MeasureTheory.volume x b := by
  have hexp : Continuous (fun y ↦ Real.exp (-α * (y - x))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  exact (hexp.continuousOn.mul (hf.mono (Set.Icc_subset_Icc hx.1 le_rfl))).intervalIntegrable_of_Icc
    hx.2

/-- Full-interval symmetric Green's kernel representation on `[a, b]`. -/
theorem modifiedHelmholtzConv_eq_integral_abs {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzConv α a b f x =
      (α / 2) * ∫ y in a..b, Real.exp (-α * |x - y|) * f y := by
  have hcont_abs : ContinuousOn (fun y ↦ Real.exp (-α * |x - y|) * f y) (Set.Icc a b) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn).mul hf
  have hint_ax := (hcont_abs.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hx.1
  have hint_xb := (hcont_abs.mono (Set.Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xb]
  have h1 : (∫ y in a..x, Real.exp (-α * |x - y|) * f y) =
      ∫ y in a..x, Real.exp (-α * (x - y)) * f y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have h2 : (∫ y in x..b, Real.exp (-α * |x - y|) * f y) =
      ∫ y in x..b, Real.exp (-α * (y - x)) * f y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.2] at hy; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  rw [h1, h2, modifiedHelmholtzConv, modifiedHelmholtzRight, modifiedHelmholtzLeft]; ring

@[simp, grind =]
theorem modifiedHelmholtzRight_zero (α a : ℝ) (x : ℝ) :
    modifiedHelmholtzRight α a 0 x = 0 := by simp [modifiedHelmholtzRight]

@[simp, grind =]
theorem modifiedHelmholtzLeft_zero (α b : ℝ) (x : ℝ) :
    modifiedHelmholtzLeft α b 0 x = 0 := by simp [modifiedHelmholtzLeft]

@[simp, grind =]
theorem modifiedHelmholtzConv_zero (α a b : ℝ) (x : ℝ) :
    modifiedHelmholtzConv α a b 0 x = 0 := by simp [modifiedHelmholtzConv]

/-- Scalar homogeneity of `modifiedHelmholtzRight`. -/
theorem modifiedHelmholtzRight_const_mul (α a c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzRight α a (fun y ↦ c * f y) x = c * modifiedHelmholtzRight α a f x := by
  simp only [modifiedHelmholtzRight]
  have h : (fun y ↦ Real.exp (-α * (x - y)) * (c * f y)) =
      fun y ↦ c * (Real.exp (-α * (x - y)) * f y) := by ext y; ring
  rw [h, intervalIntegral.integral_const_mul]; ring

@[simp, grind =]
theorem modifiedHelmholtzRight_smul (α a c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzRight α a (c • f) x = c * modifiedHelmholtzRight α a f x :=
  modifiedHelmholtzRight_const_mul α a c f x

/-- Scalar homogeneity of `modifiedHelmholtzLeft`. -/
theorem modifiedHelmholtzLeft_const_mul (α b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzLeft α b (fun y ↦ c * f y) x = c * modifiedHelmholtzLeft α b f x := by
  simp only [modifiedHelmholtzLeft]
  have h : (fun y ↦ Real.exp (-α * (y - x)) * (c * f y)) =
      fun y ↦ c * (Real.exp (-α * (y - x)) * f y) := by ext y; ring
  rw [h, intervalIntegral.integral_const_mul]; ring

@[simp, grind =]
theorem modifiedHelmholtzLeft_smul (α b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzLeft α b (c • f) x = c * modifiedHelmholtzLeft α b f x :=
  modifiedHelmholtzLeft_const_mul α b c f x

/-- Scalar homogeneity of `modifiedHelmholtzConv`. -/
theorem modifiedHelmholtzConv_const_mul (α a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzConv α a b (fun y ↦ c * f y) x = c * modifiedHelmholtzConv α a b f x := by
  rw [modifiedHelmholtzConv, modifiedHelmholtzRight_const_mul, modifiedHelmholtzLeft_const_mul,
    modifiedHelmholtzConv]; ring

@[simp, grind =]
theorem modifiedHelmholtzConv_smul (α a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzConv α a b (c • f) x = c * modifiedHelmholtzConv α a b f x :=
  modifiedHelmholtzConv_const_mul α a b c f x

/-- Additivity of `modifiedHelmholtzRight` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzRight_add {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzRight α a (f + g) x =
      modifiedHelmholtzRight α a f x + modifiedHelmholtzRight α a g x := by
  simp only [modifiedHelmholtzRight, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_exp_right hf hx)
    (intervalIntegrable_exp_right hg hx), mul_add]

/-- Additivity of `modifiedHelmholtzLeft` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzLeft_add {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzLeft α b (f + g) x =
      modifiedHelmholtzLeft α b f x + modifiedHelmholtzLeft α b g x := by
  simp only [modifiedHelmholtzLeft, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_exp_left hf hx)
    (intervalIntegrable_exp_left hg hx), mul_add]

/-- Additivity of `modifiedHelmholtzConv` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzConv_add {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzConv α a b (f + g) x =
      modifiedHelmholtzConv α a b f x + modifiedHelmholtzConv α a b g x := by
  rw [modifiedHelmholtzConv, modifiedHelmholtzRight_add hf hg hx,
    modifiedHelmholtzLeft_add hf hg hx, modifiedHelmholtzConv, modifiedHelmholtzConv]; ring

/-- Subtractivity of `modifiedHelmholtzRight` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzRight_sub {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzRight α a (f - g) x =
      modifiedHelmholtzRight α a f x - modifiedHelmholtzRight α a g x := by
  have hfg : f - g = f + fun y ↦ (-1 : ℝ) * g y := by ext y; simp [sub_eq_add_neg]
  rw [hfg, modifiedHelmholtzRight_add hf (hg.const_mul (-1)) hx,
    modifiedHelmholtzRight_const_mul]; ring

/-- Subtractivity of `modifiedHelmholtzLeft` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzLeft_sub {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzLeft α b (f - g) x =
      modifiedHelmholtzLeft α b f x - modifiedHelmholtzLeft α b g x := by
  have hfg : f - g = f + fun y ↦ (-1 : ℝ) * g y := by ext y; simp [sub_eq_add_neg]
  rw [hfg, modifiedHelmholtzLeft_add hf (hg.const_mul (-1)) hx,
    modifiedHelmholtzLeft_const_mul]; ring

/-- Subtractivity of `modifiedHelmholtzConv` on `[a, b]` for continuous sources. -/
theorem modifiedHelmholtzConv_sub {α a b x : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzConv α a b (f - g) x =
      modifiedHelmholtzConv α a b f x - modifiedHelmholtzConv α a b g x := by
  rw [modifiedHelmholtzConv, modifiedHelmholtzRight_sub hf hg hx,
    modifiedHelmholtzLeft_sub hf hg hx, modifiedHelmholtzConv, modifiedHelmholtzConv]; ring

/-- Nonnegativity of `modifiedHelmholtzRight` on `[a, b]` when `0 ≤ α` and `0 ≤ f`. -/
theorem modifiedHelmholtzRight_nonneg {α a b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b) (hf : ∀ y ∈ Set.Icc a b, 0 ≤ f y) :
    0 ≤ modifiedHelmholtzRight α a f x :=
  mul_nonneg hα (intervalIntegral.integral_nonneg hx.1 fun y hy ↦
    mul_nonneg (Real.exp_nonneg _) (hf y ⟨hy.1, hy.2.trans hx.2⟩))

/-- Nonnegativity of `modifiedHelmholtzLeft` on `[a, b]` when `0 ≤ α` and `0 ≤ f`. -/
theorem modifiedHelmholtzLeft_nonneg {α a b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b) (hf : ∀ y ∈ Set.Icc a b, 0 ≤ f y) :
    0 ≤ modifiedHelmholtzLeft α b f x :=
  mul_nonneg hα (intervalIntegral.integral_nonneg hx.2 fun y hy ↦
    mul_nonneg (Real.exp_nonneg _) (hf y ⟨hx.1.trans hy.1, hy.2⟩))

/-- Nonnegativity of `modifiedHelmholtzConv` on `[a, b]` when `0 ≤ α` and `0 ≤ f`. -/
theorem modifiedHelmholtzConv_nonneg {α a b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b) (hf : ∀ y ∈ Set.Icc a b, 0 ≤ f y) :
    0 ≤ modifiedHelmholtzConv α a b f x :=
  div_nonneg (add_nonneg (modifiedHelmholtzRight_nonneg hα hx hf)
    (modifiedHelmholtzLeft_nonneg hα hx hf)) zero_le_two

/-- Monotonicity of `modifiedHelmholtzRight` on `[a, b]` for `0 ≤ α` and continuous `f ≤ g`. -/
theorem modifiedHelmholtzRight_mono {α a b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ y ∈ Set.Icc a b, f y ≤ g y) :
    modifiedHelmholtzRight α a f x ≤ modifiedHelmholtzRight α a g x := by
  rw [← sub_nonneg, ← modifiedHelmholtzRight_sub hg hf hx]
  exact modifiedHelmholtzRight_nonneg hα hx fun y hy ↦ sub_nonneg.mpr (hfg y hy)

/-- Monotonicity of `modifiedHelmholtzLeft` on `[a, b]` for `0 ≤ α` and continuous `f ≤ g`. -/
theorem modifiedHelmholtzLeft_mono {α a b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ y ∈ Set.Icc a b, f y ≤ g y) :
    modifiedHelmholtzLeft α b f x ≤ modifiedHelmholtzLeft α b g x := by
  rw [← sub_nonneg, ← modifiedHelmholtzLeft_sub hg hf hx]
  exact modifiedHelmholtzLeft_nonneg hα hx fun y hy ↦ sub_nonneg.mpr (hfg y hy)

/-- Monotonicity of `modifiedHelmholtzConv` on `[a, b]` for `0 ≤ α` and continuous `f ≤ g`. -/
theorem modifiedHelmholtzConv_mono {α a b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ y ∈ Set.Icc a b, f y ≤ g y) :
    modifiedHelmholtzConv α a b f x ≤ modifiedHelmholtzConv α a b g x :=
  div_le_div_of_nonneg_right
    (add_le_add (modifiedHelmholtzRight_mono hα hx hf hg hfg)
      (modifiedHelmholtzLeft_mono hα hx hf hg hfg))
    zero_le_two

/-- Exact evaluation of `modifiedHelmholtzRight` on any constant source `c`. -/
theorem modifiedHelmholtzRight_const (α a c x : ℝ) :
    modifiedHelmholtzRight α a (fun _ ↦ c) x = c * (1 - Real.exp (-α * (x - a))) := by
  rw [modifiedHelmholtzRight, ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ Set.uIcc a x, HasDerivAt (fun y ↦ c * Real.exp (-α * (x - y)))
      (α * (Real.exp (-α * (x - y)) * c)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y ↦ -α * (x - y)) α y := by
      simpa using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (-α)
    convert h1.exp.const_mul c using 1; ring
  have hint : IntervalIntegrable (fun y ↦ α * (Real.exp (-α * (x - y)) * c))
      MeasureTheory.volume a x :=
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).const_mul α).intervalIntegrable a x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [sub_self]; ring

/-- Exact evaluation of `modifiedHelmholtzLeft` on any constant source `c`. -/
theorem modifiedHelmholtzLeft_const (α b c x : ℝ) :
    modifiedHelmholtzLeft α b (fun _ ↦ c) x = c * (1 - Real.exp (-α * (b - x))) := by
  rw [modifiedHelmholtzLeft, ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ Set.uIcc x b, HasDerivAt (fun y ↦ -c * Real.exp (-α * (y - x)))
      (α * (Real.exp (-α * (y - x)) * c)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y ↦ -α * (y - x)) (-α) y := by
      simpa using ((hasDerivAt_id y).sub (hasDerivAt_const y x)).const_mul (-α)
    convert h1.exp.const_mul (-c) using 1; ring
  have hint : IntervalIntegrable (fun y ↦ α * (Real.exp (-α * (y - x)) * c))
      MeasureTheory.volume x b :=
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const).const_mul α).intervalIntegrable x b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [sub_self]; ring

/-- Exact evaluation of `modifiedHelmholtzConv` on any constant source `c`. -/
theorem modifiedHelmholtzConv_const (α a b c x : ℝ) :
    modifiedHelmholtzConv α a b (fun _ ↦ c) x =
      c * (1 - (Real.exp (-α * (x - a)) + Real.exp (-α * (b - x))) / 2) := by
  rw [modifiedHelmholtzConv, modifiedHelmholtzRight_const, modifiedHelmholtzLeft_const]; ring

/-- Pointwise sharp `L^∞` bound for `modifiedHelmholtzConv` on `[a, b]` when `0 ≤ α`. -/
theorem abs_modifiedHelmholtzConv_le_mul {α a b M x : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hx : x ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b))
    (hM : ∀ y ∈ Set.Icc a b, |f y| ≤ M) :
    |modifiedHelmholtzConv α a b f x| ≤
      M * (1 - (Real.exp (-α * (x - a)) + Real.exp (-α * (b - x))) / 2) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlow := modifiedHelmholtzConv_mono hα hx continuousOn_const hf
      fun y hy ↦ (abs_le.mp (hM y hy)).1
    rw [modifiedHelmholtzConv_const] at hlow; linarith
  · have hhigh := modifiedHelmholtzConv_mono hα hx hf continuousOn_const
      fun y hy ↦ (abs_le.mp (hM y hy)).2
    rw [modifiedHelmholtzConv_const] at hhigh; exact hhigh

/-- `L^∞` contraction of `modifiedHelmholtzConv` on `[a, b]` for `0 < α`. -/
theorem abs_modifiedHelmholtzConv_le {α a b M x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hx : x ∈ Set.Icc a b) (hf : ContinuousOn f (Set.Icc a b))
    (hM : ∀ y ∈ Set.Icc a b, |f y| ≤ M) :
    |modifiedHelmholtzConv α a b f x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hM x hx)
  have h1 := abs_modifiedHelmholtzConv_le_mul hα.le hx hf hM
  have hexp : 0 < (Real.exp (-α * (x - a)) + Real.exp (-α * (b - x))) / 2 :=
    half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
  nlinarith

end OperatorsAndBounds

section FundamentalCalculus

private lemma hasDerivAt_boundary_left (α a A x : ℝ) :
    HasDerivAt (fun u ↦ A * Real.exp (-α * (u - a))) (-α * A * Real.exp (-α * (x - a))) x := by
  have hlin : HasDerivAt (fun u ↦ -α * (u - a)) (-α) x := by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x a)).const_mul (-α)
  convert hlin.exp.const_mul A using 1; ring

private lemma hasDerivAt_boundary_right (α b B x : ℝ) :
    HasDerivAt (fun u ↦ B * Real.exp (-α * (b - u))) (α * B * Real.exp (-α * (b - x))) x := by
  have hlin : HasDerivAt (fun u ↦ -α * (b - u)) α x := by
    simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-α)
  convert hlin.exp.const_mul B using 1; ring

/-- First-order ODE of the forward sweep within `Set.Icc a b`. -/
theorem hasDerivWithinAt_modifiedHelmholtzRight {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (modifiedHelmholtzRight α a f)
      (-α * modifiedHelmholtzRight α a f x + α * f x) (Set.Icc a b) x := by
  have hfun : modifiedHelmholtzRight α a f =
      (fun u ↦ α * Real.exp (-α * u)) * fun u ↦ ∫ y in a..u, Real.exp (α * y) * f y := by
    ext u; exact modifiedHelmholtzRight_eq_mul_integral α a f u
  have hg : ContinuousOn (fun y ↦ Real.exp (α * y) * f y) (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf
  have hfact : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
  have hint : HasDerivWithinAt (fun u ↦ ∫ y in a..u, Real.exp (α * y) * f y)
      (Real.exp (α * x) * f x) (Set.Icc a b) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hg.continuousWithinAt hx)
  have hexp : HasDerivWithinAt (fun u ↦ α * Real.exp (-α * u))
      (-α * α * Real.exp (-α * x)) (Set.Icc a b) x := by
    simpa using (hasDerivAt_boundary_left α 0 α x).hasDerivWithinAt
  have hprod := hexp.mul hint
  rw [← hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [modifiedHelmholtzRight_eq_mul_integral]
  have hexp_cancel : Real.exp (-α * x) * Real.exp (α * x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination α * f x * hexp_cancel

/-- First-order ODE of the backward sweep within `Set.Icc a b`. -/
theorem hasDerivWithinAt_modifiedHelmholtzLeft {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (modifiedHelmholtzLeft α b f)
      (α * modifiedHelmholtzLeft α b f x - α * f x) (Set.Icc a b) x := by
  have hfun : modifiedHelmholtzLeft α b f =
      (fun u ↦ α * Real.exp (α * u)) * fun u ↦ ∫ y in u..b, Real.exp (-α * y) * f y := by
    ext u; exact modifiedHelmholtzLeft_eq_mul_integral α b f u
  have hg : ContinuousOn (fun y ↦ Real.exp (-α * y) * f y) (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf
  have hfact : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
  have hint : HasDerivWithinAt (fun u ↦ ∫ y in u..b, Real.exp (-α * y) * f y)
      (-(Real.exp (-α * x) * f x)) (Set.Icc a b) x :=
    intervalIntegral.integral_hasDerivWithinAt_left
      ((hg.mono (Set.Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hg.continuousWithinAt hx)
  have hexp : HasDerivWithinAt (fun u ↦ α * Real.exp (α * u))
      (α * α * Real.exp (α * x)) (Set.Icc a b) x := by
    simpa [mul_neg] using (hasDerivAt_boundary_right α 0 α x).hasDerivWithinAt
  have hprod := hexp.mul hint
  rw [← hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [modifiedHelmholtzLeft_eq_mul_integral]
  have hexp_cancel : Real.exp (α * x) * Real.exp (-α * x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -α * f x * hexp_cancel

/-- First derivative of `modifiedHelmholtzConv` within `Set.Icc a b`. -/
theorem hasDerivWithinAt_modifiedHelmholtzConv {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (modifiedHelmholtzConv α a b f)
      ((α / 2) * (-modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x))
      (Set.Icc a b) x :=
  (((hasDerivWithinAt_modifiedHelmholtzRight (α := α) hf hx).add
    (hasDerivWithinAt_modifiedHelmholtzLeft (α := α) hf hx)).div_const 2).congr_deriv (by ring)

/-- First derivative of `modifiedHelmholtzGenSol` within `Set.Icc a b`. -/
theorem hasDerivWithinAt_modifiedHelmholtzGenSol {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (modifiedHelmholtzGenSol α a b f A B)
      ((α / 2) * (-modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) -
        α * A * Real.exp (-α * (x - a)) + α * B * Real.exp (-α * (b - x)))
      (Set.Icc a b) x :=
  (((hasDerivWithinAt_modifiedHelmholtzConv (α := α) hf hx).add
    (hasDerivAt_boundary_left α a A x).hasDerivWithinAt).add
    (hasDerivAt_boundary_right α b B x).hasDerivWithinAt).congr_deriv (by ring)

/-- `modifiedHelmholtzRight` is differentiable on `Set.Icc a b` for continuous `f`. -/
theorem differentiableOn_modifiedHelmholtzRight {α a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (modifiedHelmholtzRight α a f) (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_modifiedHelmholtzRight hf hx).differentiableWithinAt

/-- `modifiedHelmholtzLeft` is differentiable on `Set.Icc a b` for continuous `f`. -/
theorem differentiableOn_modifiedHelmholtzLeft {α a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (modifiedHelmholtzLeft α b f) (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_modifiedHelmholtzLeft hf hx).differentiableWithinAt

/-- `modifiedHelmholtzConv` is differentiable on `Set.Icc a b` for continuous `f`. -/
theorem differentiableOn_modifiedHelmholtzConv {α a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (modifiedHelmholtzConv α a b f) (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_modifiedHelmholtzConv hf hx).differentiableWithinAt

/-- `modifiedHelmholtzGenSol` is differentiable on `Set.Icc a b` for continuous `f`. -/
theorem differentiableOn_modifiedHelmholtzGenSol {α a b : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_modifiedHelmholtzGenSol A B hf hx).differentiableWithinAt

/-- Formula for `derivWithin (modifiedHelmholtzRight α a f) (Set.Icc a b) x` when `a < b`. -/
theorem derivWithin_modifiedHelmholtzRight {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (modifiedHelmholtzRight α a f) (Set.Icc a b) x =
      -α * modifiedHelmholtzRight α a f x + α * f x :=
  (hasDerivWithinAt_modifiedHelmholtzRight hf hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Formula for `derivWithin (modifiedHelmholtzLeft α b f) (Set.Icc a b) x` when `a < b`. -/
theorem derivWithin_modifiedHelmholtzLeft {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (modifiedHelmholtzLeft α b f) (Set.Icc a b) x =
      α * modifiedHelmholtzLeft α b f x - α * f x :=
  (hasDerivWithinAt_modifiedHelmholtzLeft hf hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Formula for `derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) x` when `a < b`. -/
theorem derivWithin_modifiedHelmholtzConv {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) x =
      (α / 2) * (-modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) :=
  (hasDerivWithinAt_modifiedHelmholtzConv hf hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Formula for `derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) x` when `a < b`. -/
theorem derivWithin_modifiedHelmholtzGenSol {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) x =
      derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) x -
        α * A * Real.exp (-α * (x - a)) + α * B * Real.exp (-α * (b - x)) := by
  rw [(hasDerivWithinAt_modifiedHelmholtzGenSol A B hf hx).derivWithin (uniqueDiffOn_Icc hab x hx),
    derivWithin_modifiedHelmholtzConv hab hf hx]

/-- Endpoint Robin identity `(I_α[f])'(a) = α * I_α[f](a)` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzConv_left {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) a =
      α * modifiedHelmholtzConv α a b f a := by
  rw [derivWithin_modifiedHelmholtzConv hab hf (Set.left_mem_Icc.mpr hab.le),
    modifiedHelmholtzRight_self, modifiedHelmholtzConv_left]; ring

/-- Endpoint Robin identity `(I_α[f])'(b) = -α * I_α[f](b)` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzConv_right {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) b =
      -α * modifiedHelmholtzConv α a b f b := by
  rw [derivWithin_modifiedHelmholtzConv hab hf (Set.right_mem_Icc.mpr hab.le),
    modifiedHelmholtzLeft_self, modifiedHelmholtzConv_right]; ring

/-- Left endpoint derivative of `modifiedHelmholtzGenSol` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzGenSol_left {α a b : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) a =
      α * (modifiedHelmholtzConv α a b f a - A + Real.exp (-α * (b - a)) * B) := by
  rw [derivWithin_modifiedHelmholtzGenSol A B hab hf (Set.left_mem_Icc.mpr hab.le),
    derivWithin_modifiedHelmholtzConv_left hab hf]; simp [sub_self]; ring

/-- Right endpoint derivative of `modifiedHelmholtzGenSol` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzGenSol_right {α a b : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) b =
      α * (-modifiedHelmholtzConv α a b f b - Real.exp (-α * (b - a)) * A + B) := by
  rw [derivWithin_modifiedHelmholtzGenSol A B hab hf (Set.right_mem_Icc.mpr hab.le),
    derivWithin_modifiedHelmholtzConv_right hab hf]; simp [sub_self]; ring

/-- Second derivative of `modifiedHelmholtzConv` within `Set.Icc a b` as a `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_derivWithin_modifiedHelmholtzConv {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b))
      (α ^ 2 * modifiedHelmholtzConv α a b f x - α ^ 2 * f x) (Set.Icc a b) x := by
  have heq : Set.EqOn (derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b))
      (fun u ↦ (α / 2) * (-modifiedHelmholtzRight α a f u + modifiedHelmholtzLeft α b f u))
      (Set.Icc a b) := fun _ hu ↦ derivWithin_modifiedHelmholtzConv hab hf hu
  have h1 := (((hasDerivWithinAt_modifiedHelmholtzRight (α := α) hf hx).neg).add
    (hasDerivWithinAt_modifiedHelmholtzLeft (α := α) hf hx)).const_mul (α / 2)
  refine (h1.congr heq (heq hx)).congr_deriv ?_
  rw [modifiedHelmholtzConv]; ring

/-- The relative first derivative of `modifiedHelmholtzConv` is differentiable on `Set.Icc a b`. -/
theorem differentiableOn_derivWithin_modifiedHelmholtzConv {α a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b))
      (Set.Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_derivWithin_modifiedHelmholtzConv hab hf hx).differentiableWithinAt

/-- Formula for the relative second derivative of `modifiedHelmholtzConv` on `Set.Icc a b`. -/
theorem derivWithin_derivWithin_modifiedHelmholtzConv {α a b x : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b)) (Set.Icc a b) x =
      α ^ 2 * modifiedHelmholtzConv α a b f x - α ^ 2 * f x :=
  (hasDerivWithinAt_derivWithin_modifiedHelmholtzConv hab hf hx).derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Second derivative of `modifiedHelmholtzGenSol` within `Set.Icc a b` as a `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_derivWithin_modifiedHelmholtzGenSol {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b))
      (α ^ 2 * modifiedHelmholtzGenSol α a b f A B x - α ^ 2 * f x) (Set.Icc a b) x := by
  have heq : Set.EqOn (derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b))
      (fun u ↦ derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) u +
        (-α * A) * Real.exp (-α * (u - a)) + (α * B) * Real.exp (-α * (b - u)))
      (Set.Icc a b) := fun u hu ↦ by
    rw [derivWithin_modifiedHelmholtzGenSol A B hab hf hu]; ring
  have h1 := ((hasDerivWithinAt_derivWithin_modifiedHelmholtzConv (α := α) hab hf hx).add
    (hasDerivAt_boundary_left α a (-α * A) x).hasDerivWithinAt).add
    (hasDerivAt_boundary_right α b (α * B) x).hasDerivWithinAt
  refine (h1.congr heq (heq hx)).congr_deriv ?_
  rw [modifiedHelmholtzGenSol]; ring

/-- The relative first derivative of `modifiedHelmholtzGenSol` is differentiable on
`Set.Icc a b`. -/
theorem differentiableOn_derivWithin_modifiedHelmholtzGenSol {α a b : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    DifferentiableOn ℝ (derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b))
      (Set.Icc a b) :=
  fun _ hx ↦
    (hasDerivWithinAt_derivWithin_modifiedHelmholtzGenSol A B hab hf hx).differentiableWithinAt

/-- Formula for the relative second derivative of `modifiedHelmholtzGenSol` on `Set.Icc a b`. -/
theorem derivWithin_derivWithin_modifiedHelmholtzGenSol {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    derivWithin (derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b)) (Set.Icc a b) x =
      α ^ 2 * modifiedHelmholtzGenSol α a b f A B x - α ^ 2 * f x :=
  (hasDerivWithinAt_derivWithin_modifiedHelmholtzGenSol A B hab hf hx).derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Pointwise modified Helmholtz PDE identity for `modifiedHelmholtzConv` on `[a, b]`. -/
theorem modifiedHelmholtzConv_sub_inv_sq_derivWithin_eq {α a b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzConv α a b f x -
      (1 / α ^ 2) *
        derivWithin (derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b)) (Set.Icc a b) x =
      f x := by
  rw [derivWithin_derivWithin_modifiedHelmholtzConv hab hf hx]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  field_simp [hα2]; ring

/-- Pointwise modified Helmholtz PDE identity for `modifiedHelmholtzGenSol` on `[a, b]`. -/
theorem modifiedHelmholtzGenSol_sub_inv_sq_derivWithin_eq {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzGenSol α a b f A B x -
      (1 / α ^ 2) *
        derivWithin (derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b))
          (Set.Icc a b) x =
      f x := by
  rw [derivWithin_derivWithin_modifiedHelmholtzGenSol A B hab hf hx]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  field_simp [hα2]; ring

/-- Two-sided `deriv` of `modifiedHelmholtzRight` on `Set.Ioo a b`. -/
theorem deriv_modifiedHelmholtzRight_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (modifiedHelmholtzRight α a f) x = -α * modifiedHelmholtzRight α a f x + α * f x :=
  ((hasDerivWithinAt_modifiedHelmholtzRight hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Two-sided `deriv` of `modifiedHelmholtzLeft` on `Set.Ioo a b`. -/
theorem deriv_modifiedHelmholtzLeft_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (modifiedHelmholtzLeft α b f) x = α * modifiedHelmholtzLeft α b f x - α * f x :=
  ((hasDerivWithinAt_modifiedHelmholtzLeft hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Two-sided `deriv` of `modifiedHelmholtzConv` on `Set.Ioo a b`. -/
theorem deriv_modifiedHelmholtzConv_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (modifiedHelmholtzConv α a b f) x =
      (α / 2) * (-modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) :=
  ((hasDerivWithinAt_modifiedHelmholtzConv hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Two-sided `deriv` of `modifiedHelmholtzGenSol` on `Set.Ioo a b`. -/
theorem deriv_modifiedHelmholtzGenSol_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (modifiedHelmholtzGenSol α a b f A B) x =
      (α / 2) * (-modifiedHelmholtzRight α a f x + modifiedHelmholtzLeft α b f x) -
        α * A * Real.exp (-α * (x - a)) + α * B * Real.exp (-α * (b - x)) :=
  ((hasDerivWithinAt_modifiedHelmholtzGenSol A B hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Two-sided second derivative `deriv (deriv ...)` of `modifiedHelmholtzConv` on `Set.Ioo a b`. -/
theorem deriv_deriv_modifiedHelmholtzConv_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (deriv (modifiedHelmholtzConv α a b f)) x =
      α ^ 2 * modifiedHelmholtzConv α a b f x - α ^ 2 * f x := by
  have hab : a < b := hx.1.trans hx.2
  have heq : deriv (modifiedHelmholtzConv α a b f) =ᶠ[nhds x]
      derivWithin (modifiedHelmholtzConv α a b f) (Set.Icc a b) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [deriv_modifiedHelmholtzConv_of_mem_Ioo hf hy,
      derivWithin_modifiedHelmholtzConv hab hf (Set.Ioo_subset_Icc_self hy)]
  rw [heq.deriv_eq]
  exact ((hasDerivWithinAt_derivWithin_modifiedHelmholtzConv hab hf
    (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Two-sided second derivative `deriv (deriv ...)` of `modifiedHelmholtzGenSol` on
`Set.Ioo a b`. -/
theorem deriv_deriv_modifiedHelmholtzGenSol_of_mem_Ioo {α a b x : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    deriv (deriv (modifiedHelmholtzGenSol α a b f A B)) x =
      α ^ 2 * modifiedHelmholtzGenSol α a b f A B x - α ^ 2 * f x := by
  have hab : a < b := hx.1.trans hx.2
  have heq : deriv (modifiedHelmholtzGenSol α a b f A B) =ᶠ[nhds x]
      derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [deriv_modifiedHelmholtzGenSol_of_mem_Ioo A B hf hy,
      derivWithin_modifiedHelmholtzGenSol A B hab hf (Set.Ioo_subset_Icc_self hy),
      derivWithin_modifiedHelmholtzConv hab hf (Set.Ioo_subset_Icc_self hy)]
  rw [heq.deriv_eq]
  exact ((hasDerivWithinAt_derivWithin_modifiedHelmholtzGenSol A B hab hf
    (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

end FundamentalCalculus

end PaperLib.BoundaryElement
