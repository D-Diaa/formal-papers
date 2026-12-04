/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Coordinate Partial Derivatives and Rectangle Integrals on `ℝ × ℝ`

This module develops iterated coordinate partial derivatives on `ℝ × ℝ` together with iterated and
product-set rectangle integrals, supplying the calculus and Fubini foundation for rectangle
integration by parts and fourth-order orthotropic Green identities.

## Main declarations

* `PDE.partialX1`, `PDE.partialX2`, `PDE.iterPartial`: coordinate partial
  derivatives on `ℝ × ℝ` and iterated mixed partials `∂_{x₁}^i ∂_{x₂}^j`, with linearity,
  conjugation commutation (`partialX1_conj`, `partialX2_conj`, `iterPartial_conj`), regularity
  preservation (`ContDiffAt.partialX1`, `ContDiffAt.partialX2`, `ContDiffAt.iterPartial`,
  `ContDiff.iterPartial`), Schwarz–Clairaut commutation
  (`partialX1_partialX2_eq_partialX2_partialX1`, `partialX2_iterPartial_eq`, `iterPartial_comm`,
  `iterPartial_iterPartial`), and separable product differentiation (`iterPartial_mul_sep`).
* `PDE.rectIntegral`: iterated rectangle integral
  `∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, f (x₁, x₂)`, with linearity, conjugation
  (`star_rectIntegral`), parametric continuity (`continuousOn_intervalIntegral_param`), Fubini swap
  (`rectIntegral_swap`), set-integral identification (`rectIntegral_eq_setIntegral_Icc`), and
  separable factorization (`rectIntegral_mul_sep`).
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval ComplexConjugate

/-! ### 1. Coordinate Partial Derivatives on `ℝ × ℝ` -/

section CoordinatePartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First coordinate partial derivative $\partial_{x_1} f(x_1, x_2)$ of $f : \mathbb{R} \times
\mathbb{R} \to E$. -/
def partialX1 (f : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  deriv (fun s ↦ f (s, x.2)) x.1

/-- Second coordinate partial derivative $\partial_{x_2} f(x_1, x_2)$ of $f : \mathbb{R} \times
\mathbb{R} \to E$. -/
def partialX2 (f : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  deriv (fun t ↦ f (x.1, t)) x.2

/-- Iterated coordinate partial derivative $\partial_{x_1}^i \partial_{x_2}^j f$ on
$\mathbb{R} \times \mathbb{R}$. -/
def iterPartial (i j : ℕ) (f : ℝ × ℝ → E) : ℝ × ℝ → E :=
  partialX1^[i] (partialX2^[j] f)

/-- Definitional expansion of `PDE.partialX1`. -/
theorem partialX1_def (f : ℝ × ℝ → E) :
    partialX1 f = fun x ↦ deriv (fun s ↦ f (s, x.2)) x.1 := rfl

/-- Definitional expansion of `PDE.partialX2`. -/
theorem partialX2_def (f : ℝ × ℝ → E) :
    partialX2 f = fun x ↦ deriv (fun t ↦ f (x.1, t)) x.2 := rfl

/-- Definitional expansion of `PDE.iterPartial`. -/
theorem iterPartial_def (i j : ℕ) (f : ℝ × ℝ → E) :
    iterPartial i j f = partialX1^[i] (partialX2^[j] f) := rfl

/-- Pointwise evaluation of `PDE.partialX1`. -/
@[grind =]
theorem partialX1_apply (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX1 f x = deriv (fun s ↦ f (s, x.2)) x.1 := rfl

/-- Pointwise evaluation of `PDE.partialX2`. -/
@[grind =]
theorem partialX2_apply (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX2 f x = deriv (fun t ↦ f (x.1, t)) x.2 := rfl

/-- Zero-order evaluation of `PDE.iterPartial`. -/
@[simp, grind =]
theorem iterPartial_zero_zero (f : ℝ × ℝ → E) :
    iterPartial 0 0 f = f := rfl

/-- Order `(1, 0)` evaluation of `PDE.iterPartial`. -/
@[simp, grind =]
theorem iterPartial_one_zero (f : ℝ × ℝ → E) :
    iterPartial 1 0 f = partialX1 f := rfl

/-- Order `(0, 1)` evaluation of `PDE.iterPartial`. -/
@[simp, grind =]
theorem iterPartial_zero_one (f : ℝ × ℝ → E) :
    iterPartial 0 1 f = partialX2 f := rfl

/-- Step law in the first index for `PDE.iterPartial`. -/
theorem iterPartial_succ_left (i j : ℕ) (f : ℝ × ℝ → E) :
    iterPartial (i + 1) j f = partialX1 (iterPartial i j f) :=
  Function.iterate_succ_apply' partialX1 i (partialX2^[j] f)

/-- Step law in the second index when `i = 0` for `PDE.iterPartial`. -/
theorem iterPartial_zero_succ (j : ℕ) (f : ℝ × ℝ → E) :
    iterPartial 0 (j + 1) f = partialX2 (iterPartial 0 j f) :=
  Function.iterate_succ_apply' partialX2 j f

/-- `PDE.partialX1` of zero is zero. -/
@[simp]
theorem partialX1_zero (x : ℝ × ℝ) : partialX1 (0 : ℝ × ℝ → E) x = 0 := by
  simp [partialX1]

/-- `PDE.partialX2` of zero is zero. -/
@[simp]
theorem partialX2_zero (x : ℝ × ℝ) : partialX2 (0 : ℝ × ℝ → E) x = 0 := by
  simp [partialX2]

/-- `PDE.partialX1` of zero as a function. -/
@[simp]
theorem partialX1_zero' : partialX1 (0 : ℝ × ℝ → E) = 0 := by
  ext x; exact partialX1_zero x

/-- `PDE.partialX2` of zero as a function. -/
@[simp]
theorem partialX2_zero' : partialX2 (0 : ℝ × ℝ → E) = 0 := by
  ext x; exact partialX2_zero x

/-- `PDE.partialX1` of a constant function is zero. -/
@[simp]
theorem partialX1_const (c : E) (x : ℝ × ℝ) : partialX1 (fun _ ↦ c) x = 0 := by
  simp [partialX1]

/-- `PDE.partialX2` of a constant function is zero. -/
@[simp]
theorem partialX2_const (c : E) (x : ℝ × ℝ) : partialX2 (fun _ ↦ c) x = 0 := by
  simp [partialX2]

/-- `PDE.iterPartial` of zero is zero. -/
@[simp]
theorem iterPartial_zero (i j : ℕ) : iterPartial i j (0 : ℝ × ℝ → E) = 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [iterPartial_zero_succ, ih, partialX2_zero']
  | succ i ih => rw [iterPartial_succ_left, ih, partialX1_zero']

/-- `PDE.partialX1` commutes with negation without regularity assumptions. -/
@[simp]
theorem partialX1_neg (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX1 (fun p ↦ -f p) x = -partialX1 f x := by
  simp [partialX1]

/-- `PDE.partialX2` commutes with negation without regularity assumptions. -/
@[simp]
theorem partialX2_neg (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX2 (fun p ↦ -f p) x = -partialX2 f x := by
  simp [partialX2]

/-- `PDE.partialX1` commutes with negation as functions. -/
@[simp]
theorem partialX1_neg' (f : ℝ × ℝ → E) :
    partialX1 (-f) = -partialX1 f := by
  ext x; exact partialX1_neg f x

/-- `PDE.partialX2` commutes with negation as functions. -/
@[simp]
theorem partialX2_neg' (f : ℝ × ℝ → E) :
    partialX2 (-f) = -partialX2 f := by
  ext x; exact partialX2_neg f x

/-- `PDE.iterPartial` commutes with negation without regularity assumptions. -/
@[simp]
theorem iterPartial_neg (i j : ℕ) (f : ℝ × ℝ → E) :
    iterPartial i j (-f) = -iterPartial i j f := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [iterPartial_zero_succ, ih, partialX2_neg', iterPartial_zero_succ]
  | succ i ih => rw [iterPartial_succ_left, ih, partialX1_neg', iterPartial_succ_left]

/-- `PDE.partialX1` commutes with scalar multiplication by a field element. -/
@[simp]
theorem partialX1_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX1 (fun p ↦ c • f p) x = c • partialX1 f x :=
  deriv_const_smul_field c (fun s ↦ f (s, x.2))

/-- `PDE.partialX2` commutes with scalar multiplication by a field element. -/
@[simp]
theorem partialX2_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : ℝ × ℝ → E) (x : ℝ × ℝ) :
    partialX2 (fun p ↦ c • f p) x = c • partialX2 f x :=
  deriv_const_smul_field c (fun t ↦ f (x.1, t))

/-- `PDE.partialX1` commutes with constant scalar multiplication as functions. -/
@[simp]
theorem partialX1_const_smul' {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : ℝ × ℝ → E) :
    partialX1 (c • f) = c • partialX1 f := by
  ext x; exact partialX1_const_smul c f x

/-- `PDE.partialX2` commutes with constant scalar multiplication as functions. -/
@[simp]
theorem partialX2_const_smul' {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : ℝ × ℝ → E) :
    partialX2 (c • f) = c • partialX2 f := by
  ext x; exact partialX2_const_smul c f x

/-- `PDE.iterPartial` commutes with constant scalar multiplication by a field element. -/
@[simp]
theorem iterPartial_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [ContinuousConstSMul 𝕜 E] (i j : ℕ) (c : 𝕜) (f : ℝ × ℝ → E) :
    iterPartial i j (c • f) = c • iterPartial i j f := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterPartial_zero_succ, ih, partialX2_const_smul', iterPartial_zero_succ]
  | succ i ih =>
    rw [iterPartial_succ_left, ih, partialX1_const_smul', iterPartial_succ_left]

/-- `PDE.partialX1` commutes with constant left multiplication in a normed division algebra.
-/
@[simp]
theorem partialX1_const_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : 𝕜) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    partialX1 (fun p ↦ c * f p) x = c * partialX1 f x :=
  partialX1_const_smul c f x

/-- `PDE.partialX2` commutes with constant left multiplication in a normed division algebra.
-/
@[simp]
theorem partialX2_const_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (c : 𝕜) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    partialX2 (fun p ↦ c * f p) x = c * partialX2 f x :=
  partialX2_const_smul c f x

/-- `PDE.iterPartial` commutes with constant left multiplication in a normed division
algebra. -/
@[simp]
theorem iterPartial_const_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (i j : ℕ) (c : 𝕜) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    iterPartial i j (fun p ↦ c * f p) x = c * iterPartial i j f x := by
  change iterPartial i j (c • f) x = c * iterPartial i j f x
  rw [iterPartial_const_smul]
  rfl

/-- `PDE.partialX1` is additive on functions differentiable along the first slice. -/
theorem partialX1_add {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (s, x.2)) x.1)
    (hg : DifferentiableAt ℝ (fun s ↦ g (s, x.2)) x.1) :
    partialX1 (fun p ↦ f p + g p) x = partialX1 f x + partialX1 g x :=
  deriv_fun_add hf hg

/-- `PDE.partialX2` is additive on functions differentiable along the second slice. -/
theorem partialX2_add {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun t ↦ f (x.1, t)) x.2)
    (hg : DifferentiableAt ℝ (fun t ↦ g (x.1, t)) x.2) :
    partialX2 (fun p ↦ f p + g p) x = partialX2 f x + partialX2 g x :=
  deriv_fun_add hf hg

/-- `PDE.partialX1` preserves subtraction along differentiable first slices. -/
theorem partialX1_sub {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (s, x.2)) x.1)
    (hg : DifferentiableAt ℝ (fun s ↦ g (s, x.2)) x.1) :
    partialX1 (fun p ↦ f p - g p) x = partialX1 f x - partialX1 g x :=
  deriv_fun_sub hf hg

/-- `PDE.partialX2` preserves subtraction along differentiable second slices. -/
theorem partialX2_sub {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun t ↦ f (x.1, t)) x.2)
    (hg : DifferentiableAt ℝ (fun t ↦ g (x.1, t)) x.2) :
    partialX2 (fun p ↦ f p - g p) x = partialX2 f x - partialX2 g x :=
  deriv_fun_sub hf hg

/-- `PDE.partialX1` commutes with finite sums of differentiable first slices. -/
theorem partialX1_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun r ↦ f k (r, x.2)) x.1) :
    partialX1 (fun p ↦ ∑ k ∈ s, f k p) x = ∑ k ∈ s, partialX1 (f k) x :=
  deriv_fun_sum hf

/-- `PDE.partialX2` commutes with finite sums of differentiable second slices. -/
theorem partialX2_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun t ↦ f k (x.1, t)) x.2) :
    partialX2 (fun p ↦ ∑ k ∈ s, f k p) x = ∑ k ∈ s, partialX2 (f k) x :=
  deriv_fun_sum hf

/-- Local agreement on a neighborhood implies equality of `PDE.partialX1`. -/
theorem partialX1_congr_nhds {f g : ℝ × ℝ → E} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialX1 f x = partialX1 g x :=
  Filter.EventuallyEq.deriv_eq
    ((continuousAt_id.prodMk continuousAt_const).tendsto h :
      (fun s ↦ f (s, x.2)) =ᶠ[𝓝 x.1] fun s ↦ g (s, x.2))

/-- Local agreement on a neighborhood implies equality of `PDE.partialX2`. -/
theorem partialX2_congr_nhds {f g : ℝ × ℝ → E} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialX2 f x = partialX2 g x :=
  Filter.EventuallyEq.deriv_eq
    ((continuousAt_const.prodMk continuousAt_id).tendsto h :
      (fun t ↦ f (x.1, t)) =ᶠ[𝓝 x.2] fun t ↦ g (x.1, t))

/-- Local agreement on a neighborhood implies equality of `PDE.iterPartial`. -/
theorem iterPartial_congr_nhds {i j : ℕ} {f g : ℝ × ℝ → E} {x : ℝ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    iterPartial i j f =ᶠ[𝓝 x] iterPartial i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => exact h
    | succ j ih =>
      filter_upwards [ih.eventuallyEq_nhds] with y hy
      rw [iterPartial_zero_succ, iterPartial_zero_succ]
      exact partialX2_congr_nhds hy
  | succ i ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [iterPartial_succ_left, iterPartial_succ_left]
    exact partialX1_congr_nhds hy

/-- Conjugation commutes with `PDE.partialX1` for `𝕜`-valued functions (`[RCLike 𝕜]`). -/
@[simp]
theorem partialX1_conj {𝕜 : Type*} [RCLike 𝕜] (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    partialX1 (fun p ↦ conj (f p)) x = conj (partialX1 f x) :=
  deriv.star

/-- Conjugation commutes with `PDE.partialX2` for `𝕜`-valued functions (`[RCLike 𝕜]`). -/
@[simp]
theorem partialX2_conj {𝕜 : Type*} [RCLike 𝕜] (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    partialX2 (fun p ↦ conj (f p)) x = conj (partialX2 f x) :=
  deriv.star

/-- Conjugation commutes with `PDE.iterPartial` for `𝕜`-valued functions
(`[RCLike 𝕜]`). -/
@[simp]
theorem iterPartial_conj {𝕜 : Type*} [RCLike 𝕜] (i j : ℕ) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    iterPartial i j (fun p ↦ conj (f p)) x = conj (iterPartial i j f x) := by
  induction i generalizing x with
  | zero =>
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [iterPartial_zero_succ]
      change partialX2 (fun p ↦ iterPartial 0 j (fun q ↦ conj (f q)) p) x = _
      simp_rw [ih]
      rw [partialX2_conj, iterPartial_zero_succ]
  | succ i ih =>
    rw [iterPartial_succ_left]
    change partialX1 (fun p ↦ iterPartial i j (fun q ↦ conj (f q)) p) x = _
    simp_rw [ih]
    rw [partialX1_conj, iterPartial_succ_left]

/-! #### Fréchet bridges and `ContDiffAt` / `ContDiff` preservation -/

/-- Where `f` is Fréchet differentiable at `x`, the first-coordinate slice has derivative
`partialX1 f x`. -/
theorem hasDerivAt_partialX1_of_differentiableAt {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s ↦ f (s, x.2)) (partialX1 f x) x.1 := by
  have h := TauCeti.hasDerivAt_slice_left hf
  rwa [← h.deriv] at h

/-- Where `f` is Fréchet differentiable at `x`, the second-coordinate slice has derivative
`partialX2 f x`. -/
theorem hasDerivAt_partialX2_of_differentiableAt {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t ↦ f (x.1, t)) (partialX2 f x) x.2 := by
  have h := TauCeti.hasDerivAt_slice_right hf
  rwa [← h.deriv] at h

/-- Where `f` is Fréchet differentiable at `x`, `partialX1 f x = fderiv ℝ f x (1, 0)`. -/
theorem partialX1_eq_fderiv {f : ℝ × ℝ → E} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    partialX1 f x = fderiv ℝ f x (1, 0) :=
  (TauCeti.hasDerivAt_slice_left hf).deriv

/-- Where `f` is Fréchet differentiable at `x`, `partialX2 f x = fderiv ℝ f x (0, 1)`. -/
theorem partialX2_eq_fderiv {f : ℝ × ℝ → E} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    partialX2 f x = fderiv ℝ f x (0, 1) :=
  (TauCeti.hasDerivAt_slice_right hf).deriv

/-- Locally near a `C^n` point (`1 ≤ n`), `partialX1 f` equals `y ↦ fderiv ℝ f y (1, 0)`. -/
private lemma partialX1_eventuallyEq_fderiv {n : WithTop ℕ∞} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) :
    partialX1 f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (1, 0) := by
  obtain ⟨u, hu, hfu⟩ := (hf.of_le hn).contDiffOn (m := 1) le_rfl (by simp)
  filter_upwards [(hfu.differentiableOn one_ne_zero).eventually_differentiableAt hu] with y hy
  exact partialX1_eq_fderiv hy

/-- Locally near a `C^n` point (`1 ≤ n`), `partialX2 f` equals `y ↦ fderiv ℝ f y (0, 1)`. -/
private lemma partialX2_eventuallyEq_fderiv {n : WithTop ℕ∞} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) :
    partialX2 f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (0, 1) := by
  obtain ⟨u, hu, hfu⟩ := (hf.of_le hn).contDiffOn (m := 1) le_rfl (by simp)
  filter_upwards [(hfu.differentiableOn one_ne_zero).eventually_differentiableAt hu] with y hy
  exact partialX2_eq_fderiv hy

/-- `PDE.partialX1` lowers `ContDiffAt` regularity by one order. -/
theorem _root_.ContDiffAt.partialX1 {n m : WithTop ℕ∞} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialX1 f) x := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (le_add_of_nonneg_left zero_le) hm
  have hclm : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y (1, 0)) x :=
    (hf.fderiv_right hm).clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq (partialX1_eventuallyEq_fderiv hf hn1)

/-- `PDE.partialX2` lowers `ContDiffAt` regularity by one order. -/
theorem _root_.ContDiffAt.partialX2 {n m : WithTop ℕ∞} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialX2 f) x := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (le_add_of_nonneg_left zero_le) hm
  have hclm : ContDiffAt ℝ m (fun y ↦ fderiv ℝ f y (0, 1)) x :=
    (hf.fderiv_right hm).clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq (partialX2_eventuallyEq_fderiv hf hn1)

/-- `PDE.partialX1` lowers global `ContDiff` regularity by one order. -/
theorem _root_.ContDiff.partialX1 {n m : WithTop ℕ∞} {f : ℝ × ℝ → E}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (partialX1 f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.partialX1 hm

/-- `PDE.partialX2` lowers global `ContDiff` regularity by one order. -/
theorem _root_.ContDiff.partialX2 {n m : WithTop ℕ∞} {f : ℝ × ℝ → E}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (partialX2 f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.partialX2 hm

/-- `PDE.iterPartial i j` lowers `ContDiffAt` regularity by `i + j` orders. -/
theorem _root_.ContDiffAt.iterPartial {n m : WithTop ℕ∞} {i j : ℕ} {f : ℝ × ℝ → E}
    {x : ℝ × ℝ} (hf : ContDiffAt ℝ n f x) (hm : m + ((i + j : ℕ) : WithTop ℕ∞) ≤ n) :
    ContDiffAt ℝ m (iterPartial i j f) x := by
  induction i generalizing m with
  | zero =>
    induction j generalizing m with
    | zero => exact hf.of_le (by simpa using hm)
    | succ j ih =>
      rw [iterPartial_zero_succ]
      refine (ih (m := m + 1) ?_).partialX2 le_rfl
      have hcast : (m + 1) + ((0 + j : ℕ) : WithTop ℕ∞) =
          m + ((0 + (j + 1) : ℕ) : WithTop ℕ∞) := by
        simp only [zero_add, Nat.cast_add, Nat.cast_one]
        ac_rfl
      exact hcast.symm ▸ hm
  | succ i ih =>
    rw [iterPartial_succ_left]
    refine (ih (m := m + 1) ?_).partialX1 le_rfl
    have hcast : (m + 1) + ((i + j : ℕ) : WithTop ℕ∞) =
        m + (((i + 1) + j : ℕ) : WithTop ℕ∞) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl
    exact hcast.symm ▸ hm

/-- `PDE.iterPartial i j` lowers global `ContDiff` regularity by `i + j` orders. -/
theorem _root_.ContDiff.iterPartial {n m : WithTop ℕ∞} {i j : ℕ} {f : ℝ × ℝ → E}
    (hf : ContDiff ℝ n f) (hm : m + ((i + j : ℕ) : WithTop ℕ∞) ≤ n) :
    ContDiff ℝ m (iterPartial i j f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hf.contDiffAt.iterPartial hm

/-- A `C^k` function at `x` (`k : ℕ`) is `C^k` at every point in a neighborhood of `x`. -/
private lemma contDiffAt_eventually_of_nat {k : ℕ} {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {x : X}
    (hf : ContDiffAt ℝ k f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y :=
  hf.eventually (by simp)

/-- Linearity of `PDE.iterPartial` for addition near a `C^{i+j}` point. -/
private lemma iterPartial_add_eventuallyEq {i j : ℕ} {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + j : ℕ) f x) (hg : ContDiffAt ℝ (i + j : ℕ) g x) :
    iterPartial i j (f + g) =ᶠ[𝓝 x] iterPartial i j f + iterPartial i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => exact EventuallyEq.rfl
    | succ j ih =>
      have hf' : ContDiffAt ℝ (j + 1 : ℕ) f x := by simpa using hf
      have hg' : ContDiffAt ℝ (j + 1 : ℕ) g x := by simpa using hg
      have hloc := ih (hf'.of_le (by norm_cast; omega)) (hg'.of_le (by norm_cast; omega))
      filter_upwards [hloc.eventuallyEq_nhds, contDiffAt_eventually_of_nat hf',
        contDiffAt_eventually_of_nat hg'] with y hy hfy hgy
      have h1f : DifferentiableAt ℝ (iterPartial 0 j f) y :=
        (hfy.iterPartial (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
      have h1g : DifferentiableAt ℝ (iterPartial 0 j g) y :=
        (hgy.iterPartial (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
      rw [iterPartial_zero_succ, partialX2_congr_nhds hy, Pi.add_apply, iterPartial_zero_succ,
        iterPartial_zero_succ]
      exact partialX2_add (hasDerivAt_partialX2_of_differentiableAt h1f).differentiableAt
        (hasDerivAt_partialX2_of_differentiableAt h1g).differentiableAt
  | succ i ih =>
    have hf' : ContDiffAt ℝ ((i + j : ℕ) + 1 : ℕ) f x := by
      convert hf using 2; omega
    have hg' : ContDiffAt ℝ ((i + j : ℕ) + 1 : ℕ) g x := by
      convert hg using 2; omega
    have hloc := ih (hf'.of_le (by norm_cast; omega)) (hg'.of_le (by norm_cast; omega))
    filter_upwards [hloc.eventuallyEq_nhds, contDiffAt_eventually_of_nat hf',
      contDiffAt_eventually_of_nat hg'] with y hy hfy hgy
    have h1f : DifferentiableAt ℝ (iterPartial i j f) y :=
      (hfy.iterPartial (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
    have h1g : DifferentiableAt ℝ (iterPartial i j g) y :=
      (hgy.iterPartial (m := 1) (by simp [add_comm])).differentiableAt one_ne_zero
    rw [iterPartial_succ_left, partialX1_congr_nhds hy, Pi.add_apply, iterPartial_succ_left,
      iterPartial_succ_left]
    exact partialX1_add (hasDerivAt_partialX1_of_differentiableAt h1f).differentiableAt
      (hasDerivAt_partialX1_of_differentiableAt h1g).differentiableAt

/-- Additivity of `PDE.iterPartial` at a `C^{i+j}` point. -/
theorem iterPartial_add {i j : ℕ} {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + j : ℕ) f x) (hg : ContDiffAt ℝ (i + j : ℕ) g x) :
    iterPartial i j (f + g) x = iterPartial i j f x + iterPartial i j g x :=
  (iterPartial_add_eventuallyEq hf hg).eq_of_nhds

/-- Linearity of `PDE.iterPartial` for subtraction at a `C^{i+j}` point. -/
theorem iterPartial_sub {i j : ℕ} {f g : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + j : ℕ) f x) (hg : ContDiffAt ℝ (i + j : ℕ) g x) :
    iterPartial i j (f - g) x = iterPartial i j f x - iterPartial i j g x := by
  have hneg : iterPartial i j (f + -g) x = iterPartial i j f x + iterPartial i j (-g) x :=
    iterPartial_add hf hg.neg
  simpa only [sub_eq_add_neg, iterPartial_neg, Pi.neg_apply] using hneg

/-- `PDE.iterPartial` commutes with finite sums of `C^{i+j}` functions at `x`. -/
theorem iterPartial_sum {ι : Type*} (s : Finset ι) {i j : ℕ} {f : ι → ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ∀ k ∈ s, ContDiffAt ℝ (i + j : ℕ) (f k) x) :
    iterPartial i j (∑ k ∈ s, f k) x = ∑ k ∈ s, iterPartial i j (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hfk : ContDiffAt ℝ (i + j : ℕ) (f k) x := hf k (Finset.mem_insert_self k s)
    have hfs : ContDiffAt ℝ (i + j : ℕ) (∑ m ∈ s, f m) x := by
      have hfun : (∑ m ∈ s, f m) = fun y ↦ ∑ m ∈ s, f m y := by ext y; simp
      rw [hfun]
      exact ContDiffAt.sum fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [iterPartial_add hfk hfs, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-! #### Schwarz–Clairaut symmetry and iterated commutation -/

/-- **Schwarz's symmetry theorem** at a point `x` where `f` is `C²`:
$\partial_{x_1} \partial_{x_2} f(x) = \partial_{x_2} \partial_{x_1} f(x)$. -/
theorem partialX1_partialX2_eq_partialX2_partialX1 {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialX1 (partialX2 f) x = partialX2 (partialX1 f) x := by
  simpa [partialX1_def, partialX2_def] using
    (deriv_deriv_comm (g := f) (t := x.1) (x := x.2) (by simpa using hf))

/-- Commuting `partialX2` past `partialX1^[i]` when `f` is `C^{i+1}` at `x`. -/
private lemma partialX2_iterate_partialX1 {i : ℕ} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + 1 : ℕ) f x) :
    partialX2 (partialX1^[i] f) x = partialX1^[i] (partialX2 f) x := by
  induction i generalizing f x with
  | zero => rfl
  | succ i ih =>
    have hf1 : ContDiffAt ℝ (i + 1 : ℕ) (partialX1 f) x :=
      hf.partialX1 (by norm_cast)
    have hloc : partialX1^[i + 1] f = fun y ↦ partialX1^[i] (partialX1 f) y := by
      ext y; rw [Function.iterate_succ_apply]
    rw [hloc, ih hf1, Function.iterate_succ_apply]
    have hcd2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_cast; omega)
    have hcomm_nhds : partialX2 (partialX1 f) =ᶠ[𝓝 x] partialX1 (partialX2 f) := by
      filter_upwards [contDiffAt_eventually_of_nat hcd2] with y hy
      exact (partialX1_partialX2_eq_partialX2_partialX1 hy).symm
    have heq_it : partialX1^[i] (partialX2 (partialX1 f)) =ᶠ[𝓝 x]
        partialX1^[i] (partialX1 (partialX2 f)) := by
      simpa [iterPartial_def] using iterPartial_congr_nhds (i := i) (j := 0) hcomm_nhds
    exact heq_it.eq_of_nhds

/-- Commuting `partialX2` past `iterPartial i j`:
$\partial_{x_2} (\partial_{x_1}^i \partial_{x_2}^j f)(x)
  = \partial_{x_1}^i \partial_{x_2}^{j+1} f(x)$. -/
theorem partialX2_iterPartial_eq {i j : ℕ} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + j + 1 : ℕ) f x) :
    partialX2 (iterPartial i j f) x = iterPartial i (j + 1) f x := by
  rw [iterPartial_def, iterPartial_def, Function.iterate_succ_apply']
  have h0j : ContDiffAt ℝ (i + 1 : ℕ) (partialX2^[j] f) x := by
    have h := hf.iterPartial (i := 0) (j := j) (m := (i + 1 : ℕ)) (by norm_cast; omega)
    simpa [iterPartial_def] using h
  exact partialX2_iterate_partialX1 h0j

/-- Iterated Schwarz commutation: `partialX1^[i]` and `partialX2^[j]` commute at `C^{i+j}` points:
`iterPartial i j f x = partialX2^[j] (partialX1^[i] f) x`. -/
theorem iterPartial_comm {i j : ℕ} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i + j : ℕ) f x) :
    iterPartial i j f x = partialX2^[j] (partialX1^[i] f) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hf_ij : ContDiffAt ℝ (i + j + 1 : ℕ) f x := by convert hf using 2
    have hloc : iterPartial i j f =ᶠ[𝓝 x] partialX2^[j] (partialX1^[i] f) := by
      have hcd : ContDiffAt ℝ (i + j : ℕ) f x := hf_ij.of_le (by norm_cast; omega)
      filter_upwards [contDiffAt_eventually_of_nat hcd] with y hy
      exact ih hy
    rw [← partialX2_iterPartial_eq hf_ij, partialX2_congr_nhds hloc, Function.iterate_succ_apply']

/-- General composition rule for `PDE.iterPartial` at a `C^{i₁+i₂+j₁+j₂}` point. -/
theorem iterPartial_iterPartial {i₁ j₁ i₂ j₂ : ℕ} {f : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ (i₁ + i₂ + j₁ + j₂ : ℕ) f x) :
    iterPartial i₁ j₁ (iterPartial i₂ j₂ f) x = iterPartial (i₁ + i₂) (j₁ + j₂) f x := by
  induction j₁ generalizing i₁ x with
  | zero =>
    rw [iterPartial_def, Function.iterate_zero_apply, iterPartial_def, iterPartial_def,
      ← Function.iterate_add_apply, zero_add]
  | succ j₁ ih =>
    have hf1 : ContDiffAt ℝ (i₁ + i₂ + (j₁ + 1) + j₂ : ℕ) f x := hf
    have hcomm1 : iterPartial i₁ (j₁ + 1) (iterPartial i₂ j₂ f) x =
        partialX2 (iterPartial i₁ j₁ (iterPartial i₂ j₂ f)) x := by
      have hcd_i₂j₂ : ContDiffAt ℝ (i₁ + j₁ + 1 : ℕ) (iterPartial i₂ j₂ f) x := by
        refine hf.iterPartial (m := (i₁ + j₁ + 1 : ℕ)) ?_
        norm_cast
        omega
      exact (partialX2_iterPartial_eq hcd_i₂j₂).symm
    have hloc : iterPartial i₁ j₁ (iterPartial i₂ j₂ f) =ᶠ[𝓝 x]
        iterPartial (i₁ + i₂) (j₁ + j₂) f := by
      have hcd : ContDiffAt ℝ (i₁ + i₂ + j₁ + j₂ : ℕ) f x := hf1.of_le (by norm_cast; omega)
      filter_upwards [contDiffAt_eventually_of_nat hcd] with y hy
      exact ih hy
    rw [hcomm1, partialX2_congr_nhds hloc, partialX2_iterPartial_eq (by
      convert hf1 using 2; omega)]
    rw [show j₁ + j₂ + 1 = j₁ + 1 + j₂ by omega]

/-! #### Separable product formula -/

/-- `PDE.partialX1` of a separable product `(x₁, x₂) ↦ g x₁ * h x₂`. -/
theorem partialX1_mul_sep {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {g h : ℝ → 𝕜} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x.1) :
    partialX1 (fun p ↦ g p.1 * h p.2) x = deriv g x.1 * h x.2 := by
  rw [partialX1_apply]
  exact (hg.hasDerivAt.mul_const (h x.2)).deriv

/-- `PDE.partialX2` of a separable product `(x₁, x₂) ↦ g x₁ * h x₂`. -/
theorem partialX2_mul_sep {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {g h : ℝ → 𝕜} {x : ℝ × ℝ} (hh : DifferentiableAt ℝ h x.2) :
    partialX2 (fun p ↦ g p.1 * h p.2) x = g x.1 * deriv h x.2 := by
  rw [partialX2_apply]
  exact (hh.hasDerivAt.const_mul (g x.1)).deriv

/-- Helper: `partialX2^[j] (fun p ↦ g p.1 * h p.2) y = g y.1 * iteratedDeriv j h y.2`. -/
private lemma iterate_partialX2_mul_sep {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {j : ℕ} {g h : ℝ → 𝕜} {y : ℝ × ℝ} (hh : ContDiffAt ℝ j h y.2) :
    partialX2^[j] (fun p ↦ g p.1 * h p.2) y = g y.1 * iteratedDeriv j h y.2 := by
  induction j generalizing h y with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hdiff_h : ∀ᶠ t in 𝓝 y.2, DifferentiableAt ℝ h t := by
      have hh1 : ContDiffAt ℝ 1 h y.2 := hh.of_le (by norm_cast; omega)
      obtain ⟨u, hu, hhu⟩ := hh1.contDiffOn (m := 1) le_rfl (by simp)
      exact (hhu.differentiableOn one_ne_zero).eventually_differentiableAt hu
    have hslice : partialX2 (fun p ↦ g p.1 * h p.2) =ᶠ[𝓝 y]
        fun p ↦ g p.1 * deriv h p.2 := by
      filter_upwards [continuousAt_snd.tendsto hdiff_h] with p hp
      exact partialX2_mul_sep hp
    have hcongr : partialX2^[j] (partialX2 (fun p ↦ g p.1 * h p.2)) =ᶠ[𝓝 y]
        partialX2^[j] (fun p ↦ g p.1 * deriv h p.2) := by
      simpa [iterPartial_def] using iterPartial_congr_nhds (i := 0) (j := j) hslice
    rw [hcongr.eq_of_nhds]
    exact ih (hh.derivWithin (m := (j : WithTop ℕ∞)) (by norm_cast))

/-- Iterated partial derivative of a separable product:
`iterPartial i j (fun p ↦ g p.1 * h p.2) x = iteratedDeriv i g x.1 * iteratedDeriv j h x.2`. -/
theorem iterPartial_mul_sep {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {i j : ℕ} {g h : ℝ → 𝕜} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ i g x.1) (hh : ContDiffAt ℝ j h x.2) :
    iterPartial i j (fun p ↦ g p.1 * h p.2) x =
      iteratedDeriv i g x.1 * iteratedDeriv j h x.2 := by
  have h0j : partialX2^[j] (fun p ↦ g p.1 * h p.2) =ᶠ[𝓝 x]
      fun p ↦ g p.1 * iteratedDeriv j h p.2 := by
    filter_upwards [continuousAt_snd.tendsto (contDiffAt_eventually_of_nat hh)] with y hy
    exact iterate_partialX2_mul_sep hy
  have hcongr : iterPartial i j (fun p ↦ g p.1 * h p.2) =ᶠ[𝓝 x]
      partialX1^[i] (fun p ↦ g p.1 * iteratedDeriv j h p.2) := by
    simpa [iterPartial_def] using iterPartial_congr_nhds (i := i) (j := 0) h0j
  rw [hcongr.eq_of_nhds]
  clear h0j hcongr hh
  induction i generalizing g x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hdiff_g : ∀ᶠ s in 𝓝 x.1, DifferentiableAt ℝ g s := by
      have hg1 : ContDiffAt ℝ 1 g x.1 := hg.of_le (by norm_cast; omega)
      obtain ⟨u, hu, hgu⟩ := hg1.contDiffOn (m := 1) le_rfl (by simp)
      exact (hgu.differentiableOn one_ne_zero).eventually_differentiableAt hu
    have hslice : partialX1 (fun p : ℝ × ℝ ↦ g p.1 * iteratedDeriv j h p.2) =ᶠ[𝓝 x]
        fun p : ℝ × ℝ ↦ deriv g p.1 * iteratedDeriv j h p.2 := by
      filter_upwards [continuousAt_fst.tendsto hdiff_g] with p hp
      exact partialX1_mul_sep hp
    have hcongr2 : partialX1^[i] (partialX1 (fun p : ℝ × ℝ ↦ g p.1 * iteratedDeriv j h p.2)) =ᶠ[𝓝 x]
        partialX1^[i] (fun p : ℝ × ℝ ↦ deriv g p.1 * iteratedDeriv j h p.2) := by
      simpa [iterPartial_def] using iterPartial_congr_nhds (i := i) (j := 0) hslice
    rw [hcongr2.eq_of_nhds]
    exact ih (hg.derivWithin (m := (i : WithTop ℕ∞)) (by norm_cast))

end CoordinatePartials

/-! ### 2. Rectangle Integrals and Fubini / Set-Integral Bridge -/

section RectangleIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated rectangle integral $\int_{a_1}^{b_1} \int_{a_2}^{b_2} f(x_1, x_2)\,dx_2\,dx_1$. -/
def rectIntegral (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → E) : E :=
  ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, f (x₁, x₂)

/-- Definitional expansion of `PDE.rectIntegral`. -/
theorem rectIntegral_def (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → E) :
    rectIntegral a₁ b₁ a₂ b₂ f = ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, f (x₁, x₂) := rfl

/-- `PDE.rectIntegral` of zero is zero. -/
@[simp]
theorem rectIntegral_zero (a₁ b₁ a₂ b₂ : ℝ) :
    rectIntegral a₁ b₁ a₂ b₂ (0 : ℝ × ℝ → E) = 0 := by
  simp [rectIntegral_def]

/-- `PDE.rectIntegral` commutes with negation. -/
@[simp]
theorem rectIntegral_neg (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → E) :
    rectIntegral a₁ b₁ a₂ b₂ (-f) = -rectIntegral a₁ b₁ a₂ b₂ f := by
  simp [rectIntegral_def]

/-- `PDE.rectIntegral` commutes with scalar multiplication by a normed division ring. -/
@[simp]
theorem rectIntegral_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (a₁ b₁ a₂ b₂ : ℝ) (c : 𝕜) (f : ℝ × ℝ → E) :
    rectIntegral a₁ b₁ a₂ b₂ (fun p ↦ c • f p) = c • rectIntegral a₁ b₁ a₂ b₂ f := by
  simp [rectIntegral_def]

/-- `PDE.rectIntegral` commutes with constant left multiplication in a normed division
algebra. -/
@[simp]
theorem rectIntegral_const_mul {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]
    (a₁ b₁ a₂ b₂ : ℝ) (c : 𝕜) (f : ℝ × ℝ → 𝕜) :
    rectIntegral a₁ b₁ a₂ b₂ (fun p ↦ c * f p) = c * rectIntegral a₁ b₁ a₂ b₂ f := by
  simp [rectIntegral_def]

/-- `PDE.rectIntegral` commutes with constant right multiplication in an `[RCLike 𝕜]`
field. -/
@[simp]
theorem rectIntegral_mul_const {𝕜 : Type*} [RCLike 𝕜] (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → 𝕜) (c : 𝕜) :
    rectIntegral a₁ b₁ a₂ b₂ (fun p ↦ f p * c) = rectIntegral a₁ b₁ a₂ b₂ f * c := by
  simp [rectIntegral_def]

/-- `PDE.rectIntegral` commutes with conjugation (`star` / `RCLike.conj`) over
`[RCLike 𝕜]`. -/
@[simp]
theorem star_rectIntegral {𝕜 : Type*} [RCLike 𝕜] (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → 𝕜) :
    conj (rectIntegral a₁ b₁ a₂ b₂ f) = rectIntegral a₁ b₁ a₂ b₂ (fun p ↦ conj (f p)) := by
  simp only [rectIntegral_def, intervalIntegral.intervalIntegral_conj]

/-- Parametric continuity of an interval integral `p ↦ ∫ y in a..b, F (p, y)` over a compact
parameter set `K` when `F` is jointly continuous on `K ×ˢ [[a, b]]`. -/
theorem continuousOn_intervalIntegral_param {P : Type*} [PseudoMetricSpace P]
    {K : Set P} (hK : IsCompact K) {a b : ℝ} {F : P × ℝ → E}
    (hF : ContinuousOn F (K ×ˢ [[a, b]])) :
    ContinuousOn (fun p ↦ ∫ y in a..b, F (p, y)) K := by
  have hunif : UniformContinuousOn F (K ×ˢ [[a, b]]) :=
    (hK.prod isCompact_uIcc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (|b - a| + 1)) (by positivity)
  refine ⟨δ, hδ, fun q hq hqp ↦ ?_⟩
  have hFp : IntervalIntegrable (fun y ↦ F (p, y)) volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hp, ht⟩).intervalIntegrable
  have hFq : IntervalIntegrable (fun y ↦ F (q, y)) volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hq, ht⟩).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hFq hFp]
  have hbd : ∀ y ∈ Ι a b, ‖F (q, y) - F (p, y)‖ ≤ ε / (|b - a| + 1) := by
    intro y hy
    have hy' : y ∈ [[a, b]] := uIoc_subset_uIcc hy
    rw [← dist_eq_norm]
    refine (hdist (q, y) ⟨hq, hy'⟩ (p, y) ⟨hp, hy'⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hqp, hδ⟩
  calc
    ‖∫ y in a..b, F (q, y) - F (p, y)‖ ≤ (ε / (|b - a| + 1)) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) hε

/-- Continuity on `[[a₁, b₁]] ×ˢ [[a₂, b₂]]` implies `IntervalIntegrable` for the inner integral
in `x₂`. -/
theorem intervalIntegrable_integral_snd_of_continuousOn {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → E}
    (hf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    IntervalIntegrable (fun x₁ ↦ ∫ x₂ in a₂..b₂, f (x₁, x₂)) volume a₁ b₁ :=
  (continuousOn_intervalIntegral_param isCompact_uIcc hf).intervalIntegrable

/-- Additivity of `PDE.rectIntegral` for continuous functions on `[[a₁, b₁]] ×ˢ [[a₂, b₂]]`.
-/
theorem rectIntegral_add {a₁ b₁ a₂ b₂ : ℝ} {f g : ℝ × ℝ → E}
    (hf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (hg : ContinuousOn g ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    rectIntegral a₁ b₁ a₂ b₂ (f + g) =
      rectIntegral a₁ b₁ a₂ b₂ f + rectIntegral a₁ b₁ a₂ b₂ g := by
  simp only [rectIntegral_def, Pi.add_apply]
  have hinner : ∀ x₁ ∈ [[a₁, b₁]],
      (∫ x₂ in a₂..b₂, f (x₁, x₂) + g (x₁, x₂)) =
        (∫ x₂ in a₂..b₂, f (x₁, x₂)) + ∫ x₂ in a₂..b₂, g (x₁, x₂) := fun x₁ hx₁ ↦ by
    refine intervalIntegral.integral_add ?_ ?_
    · exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx₁, ht⟩).intervalIntegrable
    · exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx₁, ht⟩).intervalIntegrable
  rw [intervalIntegral.integral_congr hinner]
  exact intervalIntegral.integral_add
    (intervalIntegrable_integral_snd_of_continuousOn hf)
    (intervalIntegrable_integral_snd_of_continuousOn hg)

/-- Subtraction linearity of `PDE.rectIntegral` for continuous functions on
`[[a₁, b₁]] ×ˢ [[a₂, b₂]]`. -/
theorem rectIntegral_sub {a₁ b₁ a₂ b₂ : ℝ} {f g : ℝ × ℝ → E}
    (hf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))
    (hg : ContinuousOn g ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    rectIntegral a₁ b₁ a₂ b₂ (f - g) =
      rectIntegral a₁ b₁ a₂ b₂ f - rectIntegral a₁ b₁ a₂ b₂ g := by
  rw [sub_eq_add_neg, rectIntegral_add hf hg.neg, rectIntegral_neg, sub_eq_add_neg]

/-- Finite sum linearity of `PDE.rectIntegral`. -/
theorem rectIntegral_sum {ι : Type*} (s : Finset ι) {a₁ b₁ a₂ b₂ : ℝ} {f : ι → ℝ × ℝ → E}
    (hf : ∀ k ∈ s, ContinuousOn (f k) ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    rectIntegral a₁ b₁ a₂ b₂ (fun p ↦ ∑ k ∈ s, f k p) =
      ∑ k ∈ s, rectIntegral a₁ b₁ a₂ b₂ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change rectIntegral a₁ b₁ a₂ b₂ (0 : ℝ × ℝ → E) = 0
    exact rectIntegral_zero a₁ b₁ a₂ b₂
  | insert k s hk ih =>
    have hfun : (fun p ↦ ∑ m ∈ insert k s, f m p) =
        f k + fun p ↦ ∑ m ∈ s, f m p := by
      ext p; exact Finset.sum_insert hk
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs : ContinuousOn (fun p ↦ ∑ m ∈ s, f m p) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
      continuousOn_finsetSum s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [hfun, rectIntegral_add hfk hfs, Finset.sum_insert hk,
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-- Congruence of `PDE.rectIntegral` under equality on `[[a₁, b₁]] ×ˢ [[a₂, b₂]]`. -/
theorem rectIntegral_congr {a₁ b₁ a₂ b₂ : ℝ} {f g : ℝ × ℝ → E}
    (h : EqOn f g ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    rectIntegral a₁ b₁ a₂ b₂ f = rectIntegral a₁ b₁ a₂ b₂ g := by
  refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
  exact intervalIntegral.integral_congr fun x₂ hx₂ ↦ h ⟨hx₁, hx₂⟩

/-- **Fubini swap** for continuous functions on `[[a₁, b₁]] ×ˢ [[a₂, b₂]]`:
$\int_{a_1}^{b_1} \int_{a_2}^{b_2} f(x_1, x_2)\,dx_2\,dx_1 =
\int_{a_2}^{b_2} \int_{a_1}^{b_1} f(x_1, x_2)\,dx_1\,dx_2$. -/
theorem rectIntegral_swap {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → E}
    (hf : ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]])) :
    rectIntegral a₁ b₁ a₂ b₂ f = ∫ x₂ in a₂..b₂, ∫ x₁ in a₁..b₁, f (x₁, x₂) := by
  have hcomp : IsCompact ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) := isCompact_uIcc.prod isCompact_uIcc
  have hint : IntegrableOn (Function.uncurry (fun x₁ x₂ ↦ f (x₁, x₂))) (Ι a₁ b₁ ×ˢ Ι a₂ b₂)
      volume := by
    change IntegrableOn f (Ι a₁ b₁ ×ˢ Ι a₂ b₂) volume
    rw [Measure.volume_eq_prod]
    exact (hf.integrableOn_compact hcomp).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint

/-- Identification of `PDE.rectIntegral` with the 2D Lebesgue set integral over
`Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂` when `a₁ ≤ b₁` and `a₂ ≤ b₂`. -/
theorem rectIntegral_eq_setIntegral_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {f : ℝ × ℝ → E} (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    rectIntegral a₁ b₁ a₂ b₂ f = ∫ x in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f x := by
  have hint : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂) (volume.prod volume) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod f hint]
  simp only [rectIntegral_def, intervalIntegral.integral_of_le h₁,
    intervalIntegral.integral_of_le h₂]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x₁ _ ↦ ?_
  rw [setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Factorization of `PDE.rectIntegral` for separable products `(x₁, x₂) ↦ g x₁ * h x₂`. -/
theorem rectIntegral_mul_sep {𝕜 : Type*} [RCLike 𝕜] (a₁ b₁ a₂ b₂ : ℝ) (g h : ℝ → 𝕜) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ g x.1 * h x.2) =
      (∫ x₁ in a₁..b₁, g x₁) * (∫ x₂ in a₂..b₂, h x₂) := by
  simp only [rectIntegral_def, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

end RectangleIntegrals

end PDE

end
