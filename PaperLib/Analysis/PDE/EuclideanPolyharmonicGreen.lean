/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Geometry.Riemannian.ExponentialKernelAlgebra
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Euclidean Shifted Polyharmonic Operators, Bessel–K Green Kernels, and Scaling

Develops the non-negative Euclidean Laplacian `-\Delta`, its iterated polyharmonic powers
`(-\Delta)^m`, the shifted Euclidean polyharmonic operator `(-\Delta + \alpha)^k`, the Euclidean
poly-Laplacian fundamental solution constant and power-law kernel, the small-distance error
function, Macdonald's modified Bessel Green kernel `H_1^{(1)}`, its iterated volume convolutions
`H_1^{(k)}`, the rescaled Green kernel `H_\alpha^{(k)}`, the distributional fundamental-solution
predicate with its exact dilation-scaling equivalence, the Green-function decay and regularity
class, and zero-axiom positive and negative carrier witnesses.

All results are proved under standard Lean axioms (`0` `sorry`, `0` custom axioms).

## Main declarations

* `Analysis.PDE.euclideanNegLaplacian`, `Analysis.PDE.iteratedEuclideanNegLaplacian`:
  the non-negative Euclidean Laplacian `-\Delta f` and its `m`-fold iterate `(-\Delta)^m f`, with
  linearity, dilation covariance, `ContDiff` regularity, and `(-1)^m \Delta^m f` bridge.
* `Analysis.PDE.shiftedEuclideanLaplacian`, `Analysis.PDE.polyShiftedEuclideanLaplacian`:
  the shifted operator `-\Delta + \alpha` and its `k`-th iterate `(-\Delta + \alpha)^k`, with
  linearity on `C^\infty`, binomial expansion, and the exact `\sqrt{\alpha}` scaling identity.
* `Analysis.PDE.polyLaplacianConst`, `Analysis.PDE.polyLaplacianKernel`,
  `Analysis.PDE.polyharmonicAsymptoticError`: the Euclidean poly-Laplacian fundamental-solution
  constant, power-law kernel, and piecewise small-distance error function.
* `Analysis.PDE.besselGreenKernel`, `Analysis.PDE.iteratedBesselGreenKernel`,
  `Analysis.PDE.scaledPolyharmonicGreenKernel`: the `Bessel-K` fundamental solution kernel
  `H_1^{(1)}`, its `k`-fold volume convolution `H_1^{(k)}`, and the rescaled kernel
  `H_\alpha^{(k)}`.
* `Analysis.PDE.IsEuclideanFundamentalSolution`,
  `Analysis.PDE.isEuclideanFundamentalSolution_scaled_iff`, `Analysis.PDE.InGreenDecayClass`:
  distributional fundamental-solution predicate, exact scaling equivalence between `(\Delta_\xi +
  1)^k` and `(\Delta_\xi + \alpha)^k`, and off-diagonal regularity and decay class.
* `Analysis.PDE.inGreenDecayClass_zero`, `Analysis.PDE.not_inGreenDecayClass_const_one`,
  `Analysis.PDE.not_isEuclideanFundamentalSolution_zero`: zero-axiom positive and negative carrier
  witnesses.
-/

public noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Analysis.PDE

/-! ### 1. Non-Negative Euclidean Laplacian and Shifted Polyharmonic Operators -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The non-negative (geometer's) Euclidean Laplacian `-\Delta f` on a finite-dimensional real
inner product space `E`. -/
def euclideanNegLaplacian (f : E → ℝ) (x : E) : ℝ :=
  -Laplacian.laplacian f x

/-- Definitional unfolding of `Analysis.PDE.euclideanNegLaplacian`. -/
theorem euclideanNegLaplacian_def (f : E → ℝ) (x : E) :
    euclideanNegLaplacian f x = -Laplacian.laplacian f x := by rfl

/-- The non-negative Euclidean Laplacian annihilates the zero function. -/
@[simp]
theorem euclideanNegLaplacian_zero (x : E) :
    euclideanNegLaplacian (0 : E → ℝ) x = 0 := by
  rw [euclideanNegLaplacian_def, show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl, laplacian_const,
    Pi.zero_apply, neg_zero]

/-- The non-negative Euclidean Laplacian annihilates constant functions. -/
@[simp]
theorem euclideanNegLaplacian_const (c : ℝ) (x : E) :
    euclideanNegLaplacian (fun _ : E ↦ c) x = 0 := by
  rw [euclideanNegLaplacian_def, laplacian_const, Pi.zero_apply, neg_zero]

/-- Negation commutes globally with `euclideanNegLaplacian`. -/
@[simp]
theorem euclideanNegLaplacian_neg (f : E → ℝ) (x : E) :
    euclideanNegLaplacian (-f) x = -euclideanNegLaplacian f x := by
  rw [euclideanNegLaplacian_def, euclideanNegLaplacian_def, laplacian_neg, Pi.neg_apply]

/-- Additivity of `euclideanNegLaplacian` at a `C^2` point. -/
theorem euclideanNegLaplacian_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanNegLaplacian (f + g) x =
      euclideanNegLaplacian f x + euclideanNegLaplacian g x := by
  rw [euclideanNegLaplacian_def, euclideanNegLaplacian_def, euclideanNegLaplacian_def,
    hf.laplacian_add hg, neg_add]

/-- Subtractivity of `euclideanNegLaplacian` at a `C^2` point. -/
theorem euclideanNegLaplacian_sub {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanNegLaplacian (f - g) x =
      euclideanNegLaplacian f x - euclideanNegLaplacian g x := by
  rw [euclideanNegLaplacian_def, euclideanNegLaplacian_def, euclideanNegLaplacian_def,
    hf.laplacian_sub hg, neg_sub, sub_eq_add_neg]
  ring

/-- Scalar homogeneity of `euclideanNegLaplacian` at a `C^2` point. -/
theorem euclideanNegLaplacian_smul (c : ℝ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    euclideanNegLaplacian (c • f) x = c * euclideanNegLaplacian f x := by
  rw [euclideanNegLaplacian_def, euclideanNegLaplacian_def, laplacian_smul c hf, smul_eq_mul,
    mul_neg]

/-- Origin-centered dilation covariance of `euclideanNegLaplacian`: scaling the input by `c`
multiplies `-\Delta` by `c ^ 2`. -/
theorem euclideanNegLaplacian_comp_smul_right (c : ℝ) (f : E → ℝ) (x : E) :
    euclideanNegLaplacian (fun y ↦ f (c • y)) x =
      c ^ 2 * euclideanNegLaplacian f (c • x) := by
  rw [euclideanNegLaplacian_def, euclideanNegLaplacian_def, TauCeti.laplacian_comp_smul_right]
  dsimp only
  rw [smul_eq_mul, mul_neg]

/-- Finite-order global regularity transfer: `-\Delta` maps `C^n` functions to `C^k` functions
whenever `k + 2 ≤ n`. -/
theorem ContDiff.euclideanNegLaplacian_of_le {n k : WithTop ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hk : k + 2 ≤ n) :
    ContDiff ℝ k (euclideanNegLaplacian f) := by
  have hfun : euclideanNegLaplacian f = fun x ↦ -Laplacian.laplacian f x := by
    funext x
    exact euclideanNegLaplacian_def f x
  rw [hfun]
  exact (hf.laplacian hk).neg

/-- Smoothness preservation for `euclideanNegLaplacian` on `C^\infty(E)`. -/
theorem ContDiff.euclideanNegLaplacian {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (euclideanNegLaplacian f) :=
  ContDiff.euclideanNegLaplacian_of_le hf (by simp)

/-- The `m`-fold iterate `(-\Delta)^m f` of the non-negative Euclidean Laplacian. -/
def iteratedEuclideanNegLaplacian (m : ℕ) (f : E → ℝ) : E → ℝ :=
  (euclideanNegLaplacian)^[m] f

/-- Definitional unfolding of `Analysis.PDE.iteratedEuclideanNegLaplacian`. -/
theorem iteratedEuclideanNegLaplacian_def (m : ℕ) (f : E → ℝ) :
    iteratedEuclideanNegLaplacian m f = (euclideanNegLaplacian)^[m] f := by rfl

/-- Zero-th iterate of `(-\Delta)` is the identity operator. -/
@[simp]
theorem iteratedEuclideanNegLaplacian_zero (f : E → ℝ) :
    iteratedEuclideanNegLaplacian 0 f = f := by rfl

/-- First iterate of `(-\Delta)` is `euclideanNegLaplacian`. -/
@[simp]
theorem iteratedEuclideanNegLaplacian_one (f : E → ℝ) :
    iteratedEuclideanNegLaplacian 1 f = euclideanNegLaplacian f := by rfl

/-- Outer stepping law `(-\Delta)^{m + 1} f = -\Delta ((-\Delta)^m f)`. -/
theorem iteratedEuclideanNegLaplacian_succ (m : ℕ) (f : E → ℝ) :
    iteratedEuclideanNegLaplacian (m + 1) f =
      euclideanNegLaplacian (iteratedEuclideanNegLaplacian m f) :=
  Function.iterate_succ_apply' euclideanNegLaplacian m f

/-- Inner stepping law `(-\Delta)^{m + 1} f = (-\Delta)^m (-\Delta f)`. -/
theorem iteratedEuclideanNegLaplacian_succ' (m : ℕ) (f : E → ℝ) :
    iteratedEuclideanNegLaplacian (m + 1) f =
      iteratedEuclideanNegLaplacian m (euclideanNegLaplacian f) :=
  Function.iterate_succ_apply euclideanNegLaplacian m f

/-- Additive semigroup law `(-\Delta)^{m + k} f = (-\Delta)^m ((-\Delta)^k f)`. -/
theorem iteratedEuclideanNegLaplacian_add_order (m k : ℕ) (f : E → ℝ) :
    iteratedEuclideanNegLaplacian (m + k) f =
      iteratedEuclideanNegLaplacian m (iteratedEuclideanNegLaplacian k f) :=
  Function.iterate_add_apply euclideanNegLaplacian m k f

/-- Every iterate of `(-\Delta)` annihilates the zero function. -/
@[simp]
theorem iteratedEuclideanNegLaplacian_zero_fun (m : ℕ) :
    iteratedEuclideanNegLaplacian m (0 : E → ℝ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedEuclideanNegLaplacian_succ, ih]
    funext x
    exact euclideanNegLaplacian_zero x

/-- Bridge between `iteratedEuclideanNegLaplacian` and `InnerProductSpace.iteratedLaplacian`:
`(-\Delta)^m f(x) = (-1)^m \Delta^m f(x)`. -/
theorem iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian
    (m : ℕ) (f : E → ℝ) (x : E) :
    iteratedEuclideanNegLaplacian m f x =
      (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m f x := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [iteratedEuclideanNegLaplacian_succ', ih (euclideanNegLaplacian f)]
    have hneg : euclideanNegLaplacian f = -Laplacian.laplacian f := by
      funext y
      exact euclideanNegLaplacian_def f y
    rw [hneg, InnerProductSpace.iteratedLaplacian_neg, Pi.neg_apply,
      ← InnerProductSpace.iteratedLaplacian_succ', pow_succ]
    ring

/-- Negation commutes globally with `iteratedEuclideanNegLaplacian`. -/
@[simp]
theorem iteratedEuclideanNegLaplacian_neg (m : ℕ) (f : E → ℝ) :
    iteratedEuclideanNegLaplacian m (-f) = -iteratedEuclideanNegLaplacian m f := by
  funext x
  rw [iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian,
    InnerProductSpace.iteratedLaplacian_neg, Pi.neg_apply, Pi.neg_apply,
    iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian]
  ring

/-- Origin-centered dilation covariance of `(-\Delta)^m`: scaling the input by `c` multiplies
`(-\Delta)^m` by `c ^ (2 * m)`. -/
theorem iteratedEuclideanNegLaplacian_comp_smul_right
    (m : ℕ) (c : ℝ) (f : E → ℝ) (x : E) :
    iteratedEuclideanNegLaplacian m (fun y ↦ f (c • y)) x =
      c ^ (2 * m) * iteratedEuclideanNegLaplacian m f (c • x) := by
  rw [iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian,
    InnerProductSpace.iteratedLaplacian_comp_smul_right,
    iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian]
  dsimp only
  rw [smul_eq_mul]
  ring

/-- Finite-order global regularity transfer: `(-\Delta)^m` maps `C^n` functions to `C^k`
functions whenever `k + 2 * m ≤ n`. -/
theorem ContDiff.iteratedEuclideanNegLaplacian_of_le {n k : WithTop ℕ∞} {m : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hk : k + (2 * m : ℕ) ≤ n) :
    ContDiff ℝ k (iteratedEuclideanNegLaplacian m f) := by
  have hfun : iteratedEuclideanNegLaplacian m f =
      fun x ↦ (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m f x := by
    funext x
    exact iteratedEuclideanNegLaplacian_eq_neg_one_pow_mul_iteratedLaplacian m f x
  rw [hfun]
  exact contDiff_const.mul (hf.iteratedLaplacian hk)

/-- Smoothness preservation for `iteratedEuclideanNegLaplacian` on `C^\infty(E)`. -/
theorem ContDiff.iteratedEuclideanNegLaplacian {m : ℕ} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedEuclideanNegLaplacian m f) := by
  refine ContDiff.iteratedEuclideanNegLaplacian_of_le hf ?_
  rw [← WithTop.coe_natCast, show (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) from rfl,
    ← WithTop.coe_add, top_add]

/-- The shifted Euclidean Laplacian `(-\Delta + \alpha) f(x) = -\Delta f(x) + \alpha f(x)`. -/
def shiftedEuclideanLaplacian (α : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  euclideanNegLaplacian f x + α * f x

/-- Definitional unfolding of `Analysis.PDE.shiftedEuclideanLaplacian`. -/
theorem shiftedEuclideanLaplacian_def (α : ℝ) (f : E → ℝ) (x : E) :
    shiftedEuclideanLaplacian α f x = euclideanNegLaplacian f x + α * f x := by rfl

/-- The shifted Euclidean Laplacian annihilates the zero function. -/
@[simp]
theorem shiftedEuclideanLaplacian_zero (α : ℝ) (x : E) :
    shiftedEuclideanLaplacian α (0 : E → ℝ) x = 0 := by
  rw [shiftedEuclideanLaplacian_def, euclideanNegLaplacian_zero, Pi.zero_apply, mul_zero,
    add_zero]

/-- Negation commutes globally with `shiftedEuclideanLaplacian`. -/
@[simp]
theorem shiftedEuclideanLaplacian_neg (α : ℝ) (f : E → ℝ) (x : E) :
    shiftedEuclideanLaplacian α (-f) x = -shiftedEuclideanLaplacian α f x := by
  rw [shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def, euclideanNegLaplacian_neg,
    Pi.neg_apply]
  ring

/-- Additivity of `shiftedEuclideanLaplacian` at a `C^2` point. -/
theorem shiftedEuclideanLaplacian_add (α : ℝ) {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    shiftedEuclideanLaplacian α (f + g) x =
      shiftedEuclideanLaplacian α f x + shiftedEuclideanLaplacian α g x := by
  rw [shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def,
    euclideanNegLaplacian_add hf hg, Pi.add_apply]
  ring

/-- Subtractivity of `shiftedEuclideanLaplacian` at a `C^2` point. -/
theorem shiftedEuclideanLaplacian_sub (α : ℝ) {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    shiftedEuclideanLaplacian α (f - g) x =
      shiftedEuclideanLaplacian α f x - shiftedEuclideanLaplacian α g x := by
  rw [shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def,
    euclideanNegLaplacian_sub hf hg, Pi.sub_apply]
  ring

/-- Scalar homogeneity of `shiftedEuclideanLaplacian` at a `C^2` point. -/
theorem shiftedEuclideanLaplacian_smul (α c : ℝ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    shiftedEuclideanLaplacian α (c • f) x = c * shiftedEuclideanLaplacian α f x := by
  rw [shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def, euclideanNegLaplacian_smul c hf,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Finite-order global regularity transfer for `shiftedEuclideanLaplacian`. -/
theorem ContDiff.shiftedEuclideanLaplacian_of_le {n k : WithTop ℕ∞} (α : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ n f) (hk : k + 2 ≤ n) :
    ContDiff ℝ k (shiftedEuclideanLaplacian α f) := by
  have hfun : shiftedEuclideanLaplacian α f =
      fun x ↦ Analysis.PDE.euclideanNegLaplacian f x + α * f x := by
    funext x
    exact shiftedEuclideanLaplacian_def α f x
  rw [hfun]
  exact (ContDiff.euclideanNegLaplacian_of_le hf hk).add
    (contDiff_const.mul (hf.of_le (le_trans le_self_add hk)))

/-- Smoothness preservation for `shiftedEuclideanLaplacian` on `C^\infty(E)`. -/
theorem ContDiff.shiftedEuclideanLaplacian (α : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shiftedEuclideanLaplacian α f) :=
  ContDiff.shiftedEuclideanLaplacian_of_le α hf (by simp)

/-- Exact scaling identity for `shiftedEuclideanLaplacian` under `y ↦ \sqrt{\alpha} y`
(`0 < \alpha`):
`(-\Delta + \alpha)(f(\sqrt{\alpha} \cdot))(x) = \alpha ((-\Delta + 1) f)(\sqrt{\alpha} x)`. -/
theorem shiftedEuclideanLaplacian_comp_sqrt_smul {α : ℝ} (hα : 0 < α) (f : E → ℝ) (x : E) :
    shiftedEuclideanLaplacian α (fun y ↦ f (Real.sqrt α • y)) x =
      α * shiftedEuclideanLaplacian 1 f (Real.sqrt α • x) := by
  rw [shiftedEuclideanLaplacian_def, shiftedEuclideanLaplacian_def,
    euclideanNegLaplacian_comp_smul_right, Real.sq_sqrt hα.le]
  ring

/-- The `k`-th shifted Euclidean polyharmonic operator `(-\Delta + \alpha)^k f`. -/
def polyShiftedEuclideanLaplacian (k : ℕ) (α : ℝ) (f : E → ℝ) : E → ℝ :=
  (shiftedEuclideanLaplacian α)^[k] f

/-- Definitional unfolding of `Analysis.PDE.polyShiftedEuclideanLaplacian`. -/
theorem polyShiftedEuclideanLaplacian_def (k : ℕ) (α : ℝ) (f : E → ℝ) :
    polyShiftedEuclideanLaplacian k α f = (shiftedEuclideanLaplacian α)^[k] f := by rfl

/-- Zero-th power `(-\Delta + \alpha)^0 f = f`. -/
@[simp]
theorem polyShiftedEuclideanLaplacian_zero (α : ℝ) (f : E → ℝ) :
    polyShiftedEuclideanLaplacian 0 α f = f := by rfl

/-- First power `(-\Delta + \alpha)^1 f = (-\Delta + \alpha) f`. -/
@[simp]
theorem polyShiftedEuclideanLaplacian_one (α : ℝ) (f : E → ℝ) :
    polyShiftedEuclideanLaplacian 1 α f = shiftedEuclideanLaplacian α f := by rfl

/-- Outer stepping law
`(-\Delta + \alpha)^{k + 1} f = (-\Delta + \alpha)((-\Delta + \alpha)^k f)`. -/
theorem polyShiftedEuclideanLaplacian_succ (k : ℕ) (α : ℝ) (f : E → ℝ) :
    polyShiftedEuclideanLaplacian (k + 1) α f =
      shiftedEuclideanLaplacian α (polyShiftedEuclideanLaplacian k α f) :=
  Function.iterate_succ_apply' (shiftedEuclideanLaplacian α) k f

/-- Inner stepping law
`(-\Delta + \alpha)^{k + 1} f = (-\Delta + \alpha)^k ((-\Delta + \alpha) f)`. -/
theorem polyShiftedEuclideanLaplacian_succ' (k : ℕ) (α : ℝ) (f : E → ℝ) :
    polyShiftedEuclideanLaplacian (k + 1) α f =
      polyShiftedEuclideanLaplacian k α (shiftedEuclideanLaplacian α f) :=
  Function.iterate_succ_apply (shiftedEuclideanLaplacian α) k f

/-- Every power `(-\Delta + \alpha)^k` annihilates the zero function. -/
@[simp]
theorem polyShiftedEuclideanLaplacian_zero_fun (k : ℕ) (α : ℝ) :
    polyShiftedEuclideanLaplacian k α (0 : E → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedEuclideanLaplacian_succ, ih]
    funext x
    exact shiftedEuclideanLaplacian_zero α x

/-- Smoothness preservation for `(-\Delta + \alpha)^k` on `C^\infty(E)`. -/
theorem ContDiff.polyShiftedEuclideanLaplacian (k : ℕ) (α : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (polyShiftedEuclideanLaplacian k α f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [polyShiftedEuclideanLaplacian_succ]
    exact ContDiff.shiftedEuclideanLaplacian α ih

/-- Additivity of `(-\Delta + \alpha)^k` on `C^\infty(E)`. -/
theorem polyShiftedEuclideanLaplacian_add (k : ℕ) (α : ℝ) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    polyShiftedEuclideanLaplacian k α (f + g) =
      polyShiftedEuclideanLaplacian k α f + polyShiftedEuclideanLaplacian k α g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedEuclideanLaplacian_succ, polyShiftedEuclideanLaplacian_succ,
      polyShiftedEuclideanLaplacian_succ, ih]
    funext x
    exact shiftedEuclideanLaplacian_add α
      ((ContDiff.polyShiftedEuclideanLaplacian k α hf).contDiffAt.of_le (by simp))
      ((ContDiff.polyShiftedEuclideanLaplacian k α hg).contDiffAt.of_le (by simp))

/-- Scalar homogeneity of `(-\Delta + \alpha)^k` on `C^\infty(E)`. -/
theorem polyShiftedEuclideanLaplacian_smul (k : ℕ) (α c : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    polyShiftedEuclideanLaplacian k α (c • f) = c • polyShiftedEuclideanLaplacian k α f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polyShiftedEuclideanLaplacian_succ, polyShiftedEuclideanLaplacian_succ, ih]
    funext x
    exact shiftedEuclideanLaplacian_smul α c
      ((ContDiff.polyShiftedEuclideanLaplacian k α hf).contDiffAt.of_le (by simp))

/-- Negation law for `(-\Delta + \alpha)^k` on `C^\infty(E)`. -/
theorem polyShiftedEuclideanLaplacian_neg (k : ℕ) (α : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    polyShiftedEuclideanLaplacian k α (-f) = -polyShiftedEuclideanLaplacian k α f := by
  have h := polyShiftedEuclideanLaplacian_smul k α (-1 : ℝ) hf
  simpa only [neg_one_smul] using h

/-- Subtractivity of `(-\Delta + \alpha)^k` on `C^\infty(E)`. -/
theorem polyShiftedEuclideanLaplacian_sub (k : ℕ) (α : ℝ) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    polyShiftedEuclideanLaplacian k α (f - g) =
      polyShiftedEuclideanLaplacian k α f - polyShiftedEuclideanLaplacian k α g := by
  have hneg : ContDiff ℝ ∞ (-g) := hg.neg
  rw [sub_eq_add_neg, polyShiftedEuclideanLaplacian_add k α hf hneg,
    polyShiftedEuclideanLaplacian_neg k α hg, sub_eq_add_neg]

/-- **Binomial expansion** of the shifted Euclidean polyharmonic operator on `C^\infty(E)`:
`((-\Delta + \alpha)^k f)(x) = \sum_{l=0}^k \binom{k}{l} \alpha^{k-l} ((-\Delta)^l f)(x)`. -/
theorem polyShiftedEuclideanLaplacian_eq_sum (k : ℕ) (α : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    polyShiftedEuclideanLaplacian k α f x =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * α ^ (k - l) * iteratedEuclideanNegLaplacian l f x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiff ℝ ∞ (euclideanNegLaplacian f) := ContDiff.euclideanNegLaplacian hf
    have hfa : ContDiff ℝ ∞ (α • f) := hf.const_smul α
    have hshift : shiftedEuclideanLaplacian α f = euclideanNegLaplacian f + α • f := by
      funext y
      simp [shiftedEuclideanLaplacian_def]
    rw [polyShiftedEuclideanLaplacian_succ', hshift,
      polyShiftedEuclideanLaplacian_add k α hf1 hfa,
      polyShiftedEuclideanLaplacian_smul k α α hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ih hf1, ih hf]
    have hstep1 :
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) *
            iteratedEuclideanNegLaplacian l (euclideanNegLaplacian f) x =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) *
            iteratedEuclideanNegLaplacian (l + 1) f x := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [iteratedEuclideanNegLaplacian_succ']
    have hstep2 :
        α * ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) * iteratedEuclideanNegLaplacian l f x =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k + 1 - l) * iteratedEuclideanNegLaplacian l f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsub : k + 1 - l = (k - l) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hstep1, hstep2]
    symm
    rw [Finset.sum_range_succ']
    have hpascal :
        ∑ l ∈ Finset.range (k + 1),
          ((k + 1).choose (l + 1) : ℝ) * α ^ (k + 1 - (l + 1)) *
            iteratedEuclideanNegLaplacian (l + 1) f x =
        (∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * α ^ (k - l) * iteratedEuclideanNegLaplacian (l + 1) f x) +
        (∑ l ∈ Finset.range (k + 1),
          (k.choose (l + 1) : ℝ) * α ^ (k - l) * iteratedEuclideanNegLaplacian (l + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hch : ((k + 1).choose (l + 1) : ℝ) = (k.choose l : ℝ) + (k.choose (l + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ k l
      have hsub : k + 1 - (l + 1) = k - l := by omega
      rw [hch, hsub]
      ring
    rw [hpascal, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    have h0 : ((k + 1).choose 0 : ℝ) = (k.choose 0 : ℝ) := by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsub : k + 1 - (l + 1) = k - l := by omega
    rw [hsub]

/-- Exact scaling identity for the shifted Euclidean polyharmonic operator:
for `0 < \alpha` and `f \in C^\infty(E)`,
`((-\Delta + \alpha)^k (y \mapsto f(\sqrt{\alpha} y)))(x) =
  \alpha^k ((-\Delta + 1)^k f)(\sqrt{\alpha} x)`. -/
theorem polyShiftedEuclideanLaplacian_comp_sqrt_smul (k : ℕ) {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    polyShiftedEuclideanLaplacian k α (fun y ↦ f (Real.sqrt α • y)) x =
      α ^ k * polyShiftedEuclideanLaplacian k 1 f (Real.sqrt α • x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : polyShiftedEuclideanLaplacian k α (fun y ↦ f (Real.sqrt α • y)) =
        α ^ k • (fun y ↦ polyShiftedEuclideanLaplacian k 1 f (Real.sqrt α • y)) := by
      funext y
      exact ih y
    have hg : ContDiff ℝ ∞ (polyShiftedEuclideanLaplacian k 1 f) :=
      ContDiff.polyShiftedEuclideanLaplacian k 1 hf
    have hgc : ContDiff ℝ ∞ (fun y : E ↦ polyShiftedEuclideanLaplacian k 1 f (Real.sqrt α • y)) :=
      hg.comp (contDiff_id.const_smul (Real.sqrt α))
    rw [polyShiftedEuclideanLaplacian_succ, hfun,
      shiftedEuclideanLaplacian_smul α (α ^ k) (hgc.contDiffAt.of_le (by simp)),
      shiftedEuclideanLaplacian_comp_sqrt_smul hα, ← polyShiftedEuclideanLaplacian_succ, pow_succ']
    ring

end Operators

/-! ### 2. Poly-Laplacian Fundamental Solution Constant, Kernel, and Error Function -/

section PolyLaplacianKernel

/-- Normalization constant for the fundamental solution of `(-\Delta)^k` in `ℝ^n`:
`c_{n,k} = \Gamma((n - 2k)/2) / (4^k \pi^{n/2} (k - 1)!)`. -/
def polyLaplacianConst (n k : ℕ) : ℝ :=
  (4 ^ k * Real.pi ^ ((n : ℝ) / 2) * (Nat.factorial (k - 1) : ℝ))⁻¹ *
    Real.Gamma (((n : ℝ) - 2 * k) / 2)

/-- Definitional unfolding of `Analysis.PDE.polyLaplacianConst`. -/
theorem polyLaplacianConst_def (n k : ℕ) :
    polyLaplacianConst n k =
      (4 ^ k * Real.pi ^ ((n : ℝ) / 2) * (Nat.factorial (k - 1) : ℝ))⁻¹ *
        Real.Gamma (((n : ℝ) - 2 * k) / 2) := by rfl

/-- Strict positivity of `polyLaplacianConst n k` whenever `1 ≤ k` and `2 * k < n`. -/
theorem polyLaplacianConst_pos {n k : ℕ} (_hk : 1 ≤ k) (hnk : 2 * k < n) :
    0 < polyLaplacianConst n k := by
  rw [polyLaplacianConst_def]
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hfac : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have harg : (0 : ℝ) < ((n : ℝ) - 2 * k) / 2 := by
    have hnk' : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
    linarith
  exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (pow_pos (by norm_num) k) hpi) hfac))
    (Real.Gamma_pos_of_pos harg)

/-- Explicit Newtonian normalization witness: `polyLaplacianConst 3 1 = (4 * \pi)^{-1}`. -/
@[simp]
theorem polyLaplacianConst_three_one : polyLaplacianConst 3 1 = (4 * Real.pi)⁻¹ := by
  rw [polyLaplacianConst_def]
  have harg : (((3 : ℕ) : ℝ) - 2 * (1 : ℕ)) / 2 = 1 / 2 := by norm_num
  have hpi3 : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
    have hexp : (((3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [hexp, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [harg, Real.Gamma_one_half_eq, hpi3]
  simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne, hsq_ne]

/-- The Euclidean poly-Laplacian fundamental-solution kernel
`K_{n,k}(x, y) = c_{n,k} ‖x - y‖^{2k - n}`. -/
def polyLaplacianKernel (n k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  polyLaplacianConst n k * ‖x - y‖ ^ ((2 * k : ℝ) - n)

/-- Definitional unfolding of `Analysis.PDE.polyLaplacianKernel`. -/
theorem polyLaplacianKernel_def (n k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    polyLaplacianKernel n k x y =
      polyLaplacianConst n k * ‖x - y‖ ^ ((2 * k : ℝ) - n) := by rfl

/-- Symmetry of `polyLaplacianKernel` under swapping arguments. -/
theorem polyLaplacianKernel_symm (n k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    polyLaplacianKernel n k x y = polyLaplacianKernel n k y x := by
  rw [polyLaplacianKernel_def, polyLaplacianKernel_def, norm_sub_rev]

/-- Radiality of `polyLaplacianKernel`: equal separation norms give equal kernel values. -/
theorem polyLaplacianKernel_eq_of_norm_sub_eq {n k : ℕ}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)} (h : ‖x₁ - y₁‖ = ‖x₂ - y₂‖) :
    polyLaplacianKernel n k x₁ y₁ = polyLaplacianKernel n k x₂ y₂ := by
  rw [polyLaplacianKernel_def, polyLaplacianKernel_def, h]

/-- Non-negativity of `polyLaplacianKernel` when `1 ≤ k` and `2 * k < n`. -/
theorem polyLaplacianKernel_nonneg {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyLaplacianKernel n k x y := by
  rw [polyLaplacianKernel_def]
  exact mul_nonneg (polyLaplacianConst_pos hk hnk).le (Real.rpow_nonneg (norm_nonneg _) _)

/-- Strict off-diagonal positivity of `polyLaplacianKernel` when `1 ≤ k` and `2 * k < n`. -/
theorem polyLaplacianKernel_pos {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    0 < polyLaplacianKernel n k x y := by
  rw [polyLaplacianKernel_def]
  exact mul_pos (polyLaplacianConst_pos hk hnk)
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _)

/-- Small-distance asymptotic error function for the shifted polyharmonic Green kernel:
`t` if `n = 2k + 1`, `t^2 (1 + |log t|)` if `n = 2k + 2`, and `t^2` otherwise. -/
def polyharmonicAsymptoticError (n k : ℕ) (t : ℝ) : ℝ :=
  if n = 2 * k + 1 then t
  else if n = 2 * k + 2 then t ^ 2 * (1 + |Real.log t|)
  else t ^ 2

/-- Definitional unfolding of `Analysis.PDE.polyharmonicAsymptoticError`. -/
theorem polyharmonicAsymptoticError_def (n k : ℕ) (t : ℝ) :
    polyharmonicAsymptoticError n k t =
      if n = 2 * k + 1 then t
      else if n = 2 * k + 2 then t ^ 2 * (1 + |Real.log t|)
      else t ^ 2 := by rfl

/-- Exact formula for `polyharmonicAsymptoticError` in dimension `n = 2 * k + 1`. -/
theorem polyharmonicAsymptoticError_of_eq_add_one {n k : ℕ} (hn : n = 2 * k + 1) (t : ℝ) :
    polyharmonicAsymptoticError n k t = t := by
  rw [polyharmonicAsymptoticError_def, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]

/-- Exact formula for `polyharmonicAsymptoticError` in dimension `n = 2 * k + 2`. -/
theorem polyharmonicAsymptoticError_of_eq_add_two {n k : ℕ} (hn : n = 2 * k + 2) (t : ℝ) :
    polyharmonicAsymptoticError n k t = t ^ 2 * (1 + |Real.log t|) := by
  have hne : n ≠ 2 * k + 1 := by omega
  rw [polyharmonicAsymptoticError_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]

/-- Exact formula for `polyharmonicAsymptoticError` in dimensions `n ≥ 2 * k + 3`. -/
theorem polyharmonicAsymptoticError_of_ge_add_three {n k : ℕ} (hn : 2 * k + 3 ≤ n) (t : ℝ) :
    polyharmonicAsymptoticError n k t = t ^ 2 := by
  have hne1 : n ≠ 2 * k + 1 := by omega
  have hne2 : n ≠ 2 * k + 2 := by omega
  rw [polyharmonicAsymptoticError_def, ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim)]

/-- Non-negativity of `polyharmonicAsymptoticError` for `0 ≤ t`. -/
theorem polyharmonicAsymptoticError_nonneg (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ polyharmonicAsymptoticError n k t := by
  rw [polyharmonicAsymptoticError_def]
  split_ifs
  · exact ht
  · exact mul_nonneg (sq_nonneg t) (by linarith [abs_nonneg (Real.log t)])
  · exact sq_nonneg t

/-- Strict positivity of `polyharmonicAsymptoticError` for `0 < t`. -/
theorem polyharmonicAsymptoticError_pos (n k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < polyharmonicAsymptoticError n k t := by
  rw [polyharmonicAsymptoticError_def]
  split_ifs
  · exact ht
  · exact mul_pos (sq_pos_of_pos ht) (by linarith [abs_nonneg (Real.log t)])
  · exact sq_pos_of_pos ht

end PolyLaplacianKernel

/-! ### 3. Bessel–K Green Kernel, Iterated Convolutions, and Rescaled Kernels -/

section BesselGreen

/-- Macdonald Bessel–K fundamental-solution kernel `H_1^{(1)}(x, y)` for `-\Delta + 1` on `ℝ^n`:
`(2\pi)^{-n/2} ‖x - y‖^{-(n-2)/2} K_{(n-2)/2}(‖x - y‖)`. -/
def besselGreenKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ‖x - y‖ ^ (-(((n : ℝ) - 2) / 2)) *
    Real.besselK (((n : ℝ) - 2) / 2) ‖x - y‖

/-- Definitional unfolding of `Analysis.PDE.besselGreenKernel`. -/
theorem besselGreenKernel_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    besselGreenKernel n x y =
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ‖x - y‖ ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselK (((n : ℝ) - 2) / 2) ‖x - y‖ := by rfl

/-- Diagonal vanishing of `besselGreenKernel`, coming from the Bochner totalization
`K_\nu(0) = 0`. -/
@[simp]
theorem besselGreenKernel_self (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    besselGreenKernel n x x = 0 := by
  rw [besselGreenKernel_def, sub_self, norm_zero, Real.besselK_def]
  have hnot : ¬ IntegrableOn
      (fun t : ℝ ↦ Real.exp (-0 * Real.cosh t) * Real.cosh ((((n : ℝ) - 2) / 2) * t))
      (Ioi 0) :=
    Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos _ le_rfl
  rw [MeasureTheory.integral_undef hnot, mul_zero]

/-- Symmetry of `besselGreenKernel` under swapping arguments. -/
theorem besselGreenKernel_symm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    besselGreenKernel n x y = besselGreenKernel n y x := by
  rw [besselGreenKernel_def, besselGreenKernel_def, norm_sub_rev]

/-- Radiality of `besselGreenKernel`: equal separation norms give equal kernel values. -/
theorem besselGreenKernel_eq_of_norm_sub_eq {n : ℕ}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)} (h : ‖x₁ - y₁‖ = ‖x₂ - y₂‖) :
    besselGreenKernel n x₁ y₁ = besselGreenKernel n x₂ y₂ := by
  rw [besselGreenKernel_def, besselGreenKernel_def, h]

/-- Strict off-diagonal positivity of `besselGreenKernel`. -/
theorem besselGreenKernel_pos {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    0 < besselGreenKernel n x y := by
  rw [besselGreenKernel_def]
  have hpi : 0 < (2 * Real.pi) ^ (-((n : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (mul_pos zero_lt_two Real.pi_pos) _
  have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  exact mul_pos (mul_pos hpi (Real.rpow_pos_of_pos hnorm _)) (Real.besselK_pos _ hnorm)

/-- Global non-negativity of `besselGreenKernel`. -/
theorem besselGreenKernel_nonneg (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ besselGreenKernel n x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · exact (besselGreenKernel_pos hxy).le

/-- Off-diagonal `C^\infty` smoothness of `(x, y) \mapsto besselGreenKernel n x y` on
`{p | p.1 ≠ p.2}`. -/
theorem contDiffOn_besselGreenKernel (n : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (besselGreenKernel n))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ≠ p.2} := by
  intro p (hp : p.1 ≠ p.2)
  have hfun : Function.uncurry (besselGreenKernel n) =
      fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ‖q.1 - q.2‖ ^ (-(((n : ℝ) - 2) / 2)) *
          Real.besselK (((n : ℝ) - 2) / 2) ‖q.1 - q.2‖ := by
    funext q
    exact besselGreenKernel_def n q.1 q.2
  rw [hfun]
  have hsub_ne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hd : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_fst.sub contDiffAt_snd).norm ℝ hsub_ne
  have hnorm_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr hsub_ne
  have hrpow : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖q.1 - q.2‖ ^ (-(((n : ℝ) - 2) / 2))) p :=
    hd.rpow_const_of_ne hnorm_pos.ne'
  have hbes : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.besselK (((n : ℝ) - 2) / 2) ‖q.1 - q.2‖) p :=
    ((Real.contDiffOn_besselK_Ioi (((n : ℝ) - 2) / 2)).contDiffAt
      (isOpen_Ioi.mem_nhds hnorm_pos)).comp p hd
  exact ((contDiffAt_const.mul hrpow).mul hbes).contDiffWithinAt

/-- Iterated convolution Bessel–K Green kernel `H_1^{(k)}` on `ℝ^n`:
`0` at `k = 0`, `H_1^{(1)}` at `k = 1`, and `H_1^{(k + 1)} * H_1^{(1)}` at `k + 2`. -/
def iteratedBesselGreenKernel (n : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => 0
  | 1 => besselGreenKernel n
  | k + 2 =>
    MeasureTheory.kernelComp MeasureTheory.volume
      (iteratedBesselGreenKernel n (k + 1)) (besselGreenKernel n)

/-- Unfolding of `iteratedBesselGreenKernel` at order `0`. -/
@[simp]
theorem iteratedBesselGreenKernel_zero (n : ℕ) :
    iteratedBesselGreenKernel n 0 = 0 := by rfl

/-- Unfolding of `iteratedBesselGreenKernel` at order `1`. -/
@[simp]
theorem iteratedBesselGreenKernel_one (n : ℕ) :
    iteratedBesselGreenKernel n 1 = besselGreenKernel n := by rfl

/-- Recursive convolution unfolding of `iteratedBesselGreenKernel` at order `k + 2`. -/
@[simp]
theorem iteratedBesselGreenKernel_succ_succ (n k : ℕ) :
    iteratedBesselGreenKernel n (k + 2) =
      MeasureTheory.kernelComp MeasureTheory.volume
        (iteratedBesselGreenKernel n (k + 1)) (besselGreenKernel n) := by rfl

/-- Global non-negativity of `iteratedBesselGreenKernel`. -/
theorem iteratedBesselGreenKernel_nonneg (n k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ iteratedBesselGreenKernel n k x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => exact besselGreenKernel_nonneg n x y
    | succ k =>
      rw [iteratedBesselGreenKernel_succ_succ, MeasureTheory.kernelComp_apply]
      exact integral_nonneg fun z ↦ mul_nonneg (ih x z) (besselGreenKernel_nonneg n z y)

/-- The rescaled Euclidean polyharmonic Green kernel
`H_\alpha^{(k)}(x, y) = \alpha^{(n - 2k)/2} H_1^{(k)}(\sqrt{\alpha} x, \sqrt{\alpha} y)`. -/
def scaledPolyharmonicGreenKernel (n k : ℕ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α ^ (((n : ℝ) - 2 * k) / 2) *
    iteratedBesselGreenKernel n k (Real.sqrt α • x) (Real.sqrt α • y)

/-- Definitional unfolding of `Analysis.PDE.scaledPolyharmonicGreenKernel`. -/
theorem scaledPolyharmonicGreenKernel_def (n k : ℕ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    scaledPolyharmonicGreenKernel n k α x y =
      α ^ (((n : ℝ) - 2 * k) / 2) *
        iteratedBesselGreenKernel n k (Real.sqrt α • x) (Real.sqrt α • y) := by rfl

/-- Normalization at parameter `\alpha = 1`: `H_1^{(k)}` recovers `iteratedBesselGreenKernel`. -/
@[simp]
theorem scaledPolyharmonicGreenKernel_one_param (n k : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    scaledPolyharmonicGreenKernel n k 1 x y = iteratedBesselGreenKernel n k x y := by
  rw [scaledPolyharmonicGreenKernel_def, Real.one_rpow, Real.sqrt_one, one_smul, one_smul,
    one_mul]

/-- Global non-negativity of `scaledPolyharmonicGreenKernel` for `0 ≤ \alpha`. -/
theorem scaledPolyharmonicGreenKernel_nonneg (n k : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledPolyharmonicGreenKernel n k α x y := by
  rw [scaledPolyharmonicGreenKernel_def]
  exact mul_nonneg (Real.rpow_nonneg hα _) (iteratedBesselGreenKernel_nonneg n k _ _)

end BesselGreen

/-! ### 4. Fundamental Solution Predicate, Scaling Equivalence, and Decay Class -/

section FundamentalSolutionAndDecay

/-- A kernel `H : ℝ^n → ℝ^n → ℝ` is a Euclidean fundamental solution for `(-\Delta + \alpha)^k`
if every slice `H x` is locally integrable with respect to Lebesgue measure and
`\int H(x, y) ((-\Delta + \alpha)^k \varphi)(y) dy = \varphi(x)` for all `x` and all
`\varphi \in C_c^\infty(\mathbb{R}^n)`. -/
def IsEuclideanFundamentalSolution (n k : ℕ) (α : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, MeasureTheory.LocallyIntegrable (H x) MeasureTheory.volume) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, H x y * polyShiftedEuclideanLaplacian k α φ y = φ x)

/-- Definitional equality for `Analysis.PDE.IsEuclideanFundamentalSolution`. -/
theorem isEuclideanFundamentalSolution_def (n k : ℕ) (α : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEuclideanFundamentalSolution n k α H =
      ((∀ x, MeasureTheory.LocallyIntegrable (H x) MeasureTheory.volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ y, H x y * polyShiftedEuclideanLaplacian k α φ y = φ x)) := by rfl

/-- Logical characterization of `Analysis.PDE.IsEuclideanFundamentalSolution`. -/
@[simp]
theorem isEuclideanFundamentalSolution_iff (n k : ℕ) (α : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEuclideanFundamentalSolution n k α H ↔
      (∀ x, MeasureTheory.LocallyIntegrable (H x) MeasureTheory.volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ y, H x y * polyShiftedEuclideanLaplacian k α φ y = φ x) := by rfl

private lemma locallyIntegrable_comp_smul_iff {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    MeasureTheory.LocallyIntegrable (fun y ↦ g (c • y)) MeasureTheory.volume ↔
      MeasureTheory.LocallyIntegrable g MeasureTheory.volume := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 c hc)
  have hcomp : (fun y ↦ g (c • y)) = g ∘ e := rfl
  rw [hcomp, ← MeasureTheory.locallyIntegrable_map_homeomorph e,
    show (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = (c • ·) from rfl,
    Measure.map_addHaar_smul MeasureTheory.volume hc]
  set r : ENNReal := ENNReal.ofReal |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹|
  have hr0 : r ≠ 0 := by simp [r, hc]
  have hrtop : r ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor <;> intro h x <;> obtain ⟨s, hs, hints⟩ := h x
  · refine ⟨s, hs, ?_⟩
    rwa [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hr0 hrtop] at hints
  · refine ⟨s, hs, ?_⟩
    rwa [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hr0 hrtop]

private lemma scaling_exponent_cancel {n k : ℕ} {α : ℝ} (hα : 0 < α) :
    α ^ (((n : ℝ) - 2 * k) / 2) * α ^ k *
        ((Real.sqrt α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ = 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hsq : Real.sqrt α ^ n = α ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hα.le]
    congr 1
    ring
  rw [hfin, hsq, ← Real.rpow_natCast α k, ← Real.rpow_neg hα.le, ← Real.rpow_add hα,
    ← Real.rpow_add hα]
  have hexp : (((n : ℝ) - 2 * k) / 2) + (k : ℝ) + -((n : ℝ) / 2) = 0 := by ring
  rw [hexp, Real.rpow_zero]

private lemma integral_scaled_pairing_eq {n k : ℕ} {α : ℝ} (hα : 0 < α)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    ∫ y, (α ^ (((n : ℝ) - 2 * k) / 2) * H (Real.sqrt α • x) (Real.sqrt α • y)) *
        polyShiftedEuclideanLaplacian k α (fun z ↦ ψ (Real.sqrt α • z)) y =
      ∫ z, H (Real.sqrt α • x) z * polyShiftedEuclideanLaplacian k 1 ψ z := by
  have hc : 0 ≤ Real.sqrt α := (Real.sqrt_pos.mpr hα).le
  have hrew :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (α ^ (((n : ℝ) - 2 * k) / 2) * H (Real.sqrt α • x) (Real.sqrt α • y)) *
          polyShiftedEuclideanLaplacian k α (fun z ↦ ψ (Real.sqrt α • z)) y) =
      fun y ↦ (α ^ (((n : ℝ) - 2 * k) / 2) * α ^ k) *
        (H (Real.sqrt α • x) (Real.sqrt α • y) *
          polyShiftedEuclideanLaplacian k 1 ψ (Real.sqrt α • y)) := by
    funext y
    rw [polyShiftedEuclideanLaplacian_comp_sqrt_smul k hα hψ y]
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg MeasureTheory.volume
      (fun z ↦ H (Real.sqrt α • x) z * polyShiftedEuclideanLaplacian k 1 ψ z) (Real.sqrt α)
      (hR := hc),
    smul_eq_mul, ← mul_assoc, scaling_exponent_cancel hα, one_mul]

/-- **Dilation-scaling equivalence for Euclidean fundamental solutions**:
for `0 < \alpha`, `H` is a fundamental solution for `(-\Delta_\xi + 1)^k` if and only if
`(x, y) \mapsto \alpha^{(n - 2k)/2} H(\sqrt{\alpha} x, \sqrt{\alpha} y)` is a fundamental
solution for `(-\Delta_\xi + \alpha)^k`. -/
theorem isEuclideanFundamentalSolution_scaled_iff {n k : ℕ} {α : ℝ} (hα : 0 < α)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEuclideanFundamentalSolution n k 1 H ↔
      IsEuclideanFundamentalSolution n k α
        (fun x y ↦ α ^ (((n : ℝ) - 2 * k) / 2) *
          H (Real.sqrt α • x) (Real.sqrt α • y)) := by
  set c : ℝ := Real.sqrt α
  have hc : 0 < c := Real.sqrt_pos.mpr hα
  have hc_ne : c ≠ 0 := hc.ne'
  have hpow_ne : α ^ (((n : ℝ) - 2 * k) / 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have hloc_iff :
      (∀ x, MeasureTheory.LocallyIntegrable (H x) MeasureTheory.volume) ↔
        (∀ x, MeasureTheory.LocallyIntegrable
          (fun y ↦ α ^ (((n : ℝ) - 2 * k) / 2) * H (c • x) (c • y))
          MeasureTheory.volume) := by
    have hsmul_iff : ∀ x,
        MeasureTheory.LocallyIntegrable
          (fun y ↦ α ^ (((n : ℝ) - 2 * k) / 2) * H (c • x) (c • y))
          MeasureTheory.volume ↔
        MeasureTheory.LocallyIntegrable (H (c • x)) MeasureTheory.volume := by
      intro x
      have hfun : (fun y ↦ α ^ (((n : ℝ) - 2 * k) / 2) * H (c • x) (c • y)) =
          α ^ (((n : ℝ) - 2 * k) / 2) • (fun y ↦ H (c • x) (c • y)) := rfl
      rw [hfun, locallyIntegrable_smul_iff, or_iff_right hpow_ne,
        locallyIntegrable_comp_smul_iff hc_ne]
    constructor <;> intro h x
    · exact (hsmul_iff x).mpr (h (c • x))
    · have hx := (hsmul_iff (c⁻¹ • x)).mp (h (c⁻¹ • x))
      rwa [smul_smul, mul_inv_cancel₀ hc_ne, one_smul] at hx
  rw [isEuclideanFundamentalSolution_iff, isEuclideanFundamentalSolution_iff]
  constructor
  · rintro ⟨hloc, hint⟩
    refine ⟨hloc_iff.mp hloc, fun x φ hφ hsupp ↦ ?_⟩
    let eInv : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      Homeomorph.smul (Units.mk0 c⁻¹ (inv_ne_zero hc_ne))
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (c⁻¹ • z)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul c⁻¹)
    have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph eInv
    have hφ_eq : φ = fun z ↦ ψ (c • z) := by
      funext z
      simp [ψ, smul_smul, inv_mul_cancel₀ hc_ne]
    conv_lhs =>
      arg 2
      ext y
      rw [hφ_eq]
    rw [integral_scaled_pairing_eq hα H x hψ_cd, hint (c • x) ψ hψ_cd hψ_supp]
    simp [ψ, smul_smul, inv_mul_cancel₀ hc_ne]
  · rintro ⟨hloc, hint⟩
    refine ⟨hloc_iff.mpr hloc, fun x ψ hψ hsupp ↦ ?_⟩
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      Homeomorph.smul (Units.mk0 c hc_ne)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ψ (c • z)
    have hφ_cd : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.const_smul c)
    have hφ_supp : HasCompactSupport φ := hsupp.comp_homeomorph e
    have h1 := hint (c⁻¹ • x) φ hφ_cd hφ_supp
    have hcx : c • (c⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    have h2 : ∫ z, H x z * polyShiftedEuclideanLaplacian k 1 ψ z =
        ∫ y, (α ^ (((n : ℝ) - 2 * k) / 2) * H (c • (c⁻¹ • x)) (c • y)) *
          polyShiftedEuclideanLaplacian k α (fun z ↦ ψ (c • z)) y := by
      rw [integral_scaled_pairing_eq hα H (c⁻¹ • x) hψ, hcx]
    rw [h2]
    calc
      ∫ y, (α ^ (((n : ℝ) - 2 * k) / 2) * H (c • (c⁻¹ • x)) (c • y)) *
          polyShiftedEuclideanLaplacian k α (fun z ↦ ψ (c • z)) y
        = φ (c⁻¹ • x) := h1
      _ = ψ x := by simp [φ, hcx]

/-- The Green-function regularity, small-distance power-law bound, and rapid large-distance
decay class for `(-\Delta + \alpha)^k` on `ℝ^n`. -/
def InGreenDecayClass (n k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ (2 * k : ℕ) (Function.uncurry u) {p | p.1 ≠ p.2} ∧
    (∃ C > 0, ∀ x y, x ≠ y → ‖x - y‖ ≤ 1 → |u x y| ≤ C * ‖x - y‖ ^ ((2 * k : ℝ) - n)) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ l : ℕ, l ≤ 2 * k → ∀ x y, 1 ≤ ‖x - y‖ →
      ‖iteratedFDeriv ℝ l (Function.uncurry u) (x, y)‖ ≤ C * ‖x - y‖ ^ (-p))

/-- Definitional equality for `Analysis.PDE.InGreenDecayClass`. -/
theorem inGreenDecayClass_def (n k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    InGreenDecayClass n k u =
      (ContDiffOn ℝ (2 * k : ℕ) (Function.uncurry u) {p | p.1 ≠ p.2} ∧
        (∃ C > 0, ∀ x y, x ≠ y → ‖x - y‖ ≤ 1 → |u x y| ≤ C * ‖x - y‖ ^ ((2 * k : ℝ) - n)) ∧
        (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ l : ℕ, l ≤ 2 * k → ∀ x y, 1 ≤ ‖x - y‖ →
          ‖iteratedFDeriv ℝ l (Function.uncurry u) (x, y)‖ ≤ C * ‖x - y‖ ^ (-p))) := by rfl

/-- Logical characterization of `Analysis.PDE.InGreenDecayClass`. -/
@[simp]
theorem inGreenDecayClass_iff (n k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    InGreenDecayClass n k u ↔
      ContDiffOn ℝ (2 * k : ℕ) (Function.uncurry u) {p | p.1 ≠ p.2} ∧
        (∃ C > 0, ∀ x y, x ≠ y → ‖x - y‖ ≤ 1 → |u x y| ≤ C * ‖x - y‖ ^ ((2 * k : ℝ) - n)) ∧
        (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ l : ℕ, l ≤ 2 * k → ∀ x y, 1 ≤ ‖x - y‖ →
          ‖iteratedFDeriv ℝ l (Function.uncurry u) (x, y)‖ ≤ C * ‖x - y‖ ^ (-p)) := by rfl

end FundamentalSolutionAndDecay

/-! ### 5. Positive and Negative Carrier Witnesses -/

section Witnesses

/-- Positive witness: the zero kernel lies in `InGreenDecayClass n k` for every `n, k`. -/
theorem inGreenDecayClass_zero (n k : ℕ) :
    InGreenDecayClass n k (fun _ _ ↦ 0) := by
  rw [inGreenDecayClass_iff]
  have hfun :
      Function.uncurry (fun (_ _ : EuclideanSpace ℝ (Fin n)) ↦ (0 : ℝ)) = fun _ ↦ 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact contDiffOn_const
  · refine ⟨1, zero_lt_one, fun x y _ _ ↦ ?_⟩
    simp only [abs_zero, one_mul]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · refine fun p _ ↦ ⟨1, zero_lt_one, fun l _ x y _ ↦ ?_⟩
    rw [hfun]
    have h0 : ‖iteratedFDeriv ℝ l
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) (x, y)‖ = 0 := by
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · rw [iteratedFDeriv_const_of_ne hl, Pi.zero_apply, norm_zero]
    rw [h0, one_mul]
    exact Real.rpow_nonneg (norm_nonneg _) _

/-- Negative witness: for `1 ≤ n`, the constant kernel `1` does not belong to
`InGreenDecayClass n k`. -/
theorem not_inGreenDecayClass_const_one (n k : ℕ) (hn : 1 ≤ n) :
    ¬ InGreenDecayClass n k (fun _ _ ↦ 1) := by
  rw [inGreenDecayClass_iff]
  rintro ⟨_, _, hfar⟩
  obtain ⟨C, hC, hbd⟩ := hfar 1 le_rfl
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  let R : ℝ := max 1 (C + 1)
  have hR1 : 1 ≤ R := le_max_left 1 (C + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hnorm : ‖R • e₀ - 0‖ = R := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he₀, mul_one]
  have hle := hbd 0 (Nat.zero_le _) (R • e₀) 0 (by rwa [hnorm])
  have hfun :
      Function.uncurry (fun (_ _ : EuclideanSpace ℝ (Fin n)) ↦ (1 : ℝ)) = fun _ ↦ 1 := rfl
  rw [hfun, norm_iteratedFDeriv_zero, norm_one, hnorm, Real.rpow_neg_one, ← div_eq_mul_inv,
    le_div_iff₀ hR_pos, one_mul] at hle
  linarith [le_max_right (1 : ℝ) (C + 1)]

/-- Negative witness: the zero kernel is never a Euclidean fundamental solution for
`(-\Delta + \alpha)^k`. -/
theorem not_isEuclideanFundamentalSolution_zero (n k : ℕ) (α : ℝ) :
    ¬ IsEuclideanFundamentalSolution n k α (fun _ _ ↦ 0) := by
  rw [isEuclideanFundamentalSolution_iff]
  rintro ⟨_, hint⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have heq := hint 0 b b.contDiff b.hasCompactSupport
  have h1 : (b : EuclideanSpace ℝ (Fin n) → ℝ) 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [h1] at heq

end Witnesses

end Analysis.PDE
