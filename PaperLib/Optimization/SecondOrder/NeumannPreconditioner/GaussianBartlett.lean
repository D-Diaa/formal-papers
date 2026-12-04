/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Gauss–Newton Curvature Decompositions and Gaussian Bartlett Identities

Reusable optimization and stochastic calculus infrastructure for per-sample and mini-batch
squared-error objectives on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`:

* **Per-sample squared-error loss & Gauss–Newton Gram matrix**:
  `PaperLib.Optimization.sqErrorLoss`, `PaperLib.Optimization.gaussNewtonGram`,
  `PaperLib.Optimization.sampleJacobian`, symmetry and positive semidefiniteness
  (`PaperLib.Optimization.isSymm_gaussNewtonGram`,
  `PaperLib.Optimization.isHermitian_gaussNewtonGram`,
  `PaperLib.Optimization.posSemidef_gaussNewtonGram`), exact gradient
  (`PaperLib.Optimization.hasGradientAt_sqErrorLoss`,
  `PaperLib.Optimization.gradient_sqErrorLoss`), and second-order Fréchet derivative decomposition
  into the Gauss–Newton outer product and the residual second-derivative term
  (`PaperLib.Optimization.fderiv_gradient_sqErrorLoss`,
  `PaperLib.Optimization.fderiv_gradient_sqErrorLoss_eq_gaussNewton`,
  `PaperLib.Optimization.fderiv_gradient_sqErrorLoss_of_eq`,
  `PaperLib.Optimization.fderiv_gradient_sqErrorLoss_nonneg_of_eq`).
* **Bartlett's second identity under Gaussian predictive resampling**:
  second centered moment `PaperLib.Optimization.integral_sub_sq_gaussianReal`, outer-product
  expectation `PaperLib.Optimization.integral_sqErrorLoss_grad_mul_gaussianReal`, diagonal variance
  identity `PaperLib.Optimization.integral_sqErrorLoss_grad_sq_gaussianReal`, unit-variance
  specialization `PaperLib.Optimization.integral_sqErrorLoss_grad_sq_gaussianReal_one`, and
  bilinear-form identity `PaperLib.Optimization.integral_inner_sqErrorLoss_grad_mul_gaussianReal`.
* **Mini-batch independent Gaussian resampling Bartlett identities**:
  mini-batch MSE objectives `PaperLib.Optimization.minibatchMSE` and
  `PaperLib.Optimization.halfMinibatchMSE`, gradients `PaperLib.Optimization.batchGrad` and
  `PaperLib.Optimization.halfBatchGrad`, gradient theorems
  `PaperLib.Optimization.hasGradientAt_minibatchMSE` and
  `PaperLib.Optimization.hasGradientAt_halfMinibatchMSE`, average per-sample expectation
  `PaperLib.Optimization.integral_sum_sqErrorLoss_grad_sq_pi_gaussianReal`, and product-Gaussian
  Bartlett identities (`PaperLib.Optimization.integral_minibatchMSE_grad_sq_pi_gaussianReal`,
  `PaperLib.Optimization.integral_minibatchMSE_grad_sq_pi_gaussianReal_eq_sum`,
  `PaperLib.Optimization.integral_halfMinibatchMSE_grad_sq_pi_gaussianReal`,
  `PaperLib.Optimization.integral_halfMinibatchMSE_grad_sq_pi_gaussianReal_eq_sum`, together with
  full off-diagonal `(i, j)` covariance versions).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace

namespace PaperLib.Optimization

/-! ### Section 1: Per-Sample Squared-Error Loss and Gauss–Newton Decomposition -/

section GaussNewton

/-- Per-sample half-squared-error loss `(1 / 2) * (ℓ x - y) ^ 2` for a scalar predictor
`ℓ : EuclideanSpace ℝ (Fin n) → ℝ` and target `y : ℝ`. -/
def sqErrorLoss {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (ℓ x - y) ^ 2

theorem sqErrorLoss_def {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ) :
    sqErrorLoss ℓ y = fun x ↦ (1 / 2 : ℝ) * (ℓ x - y) ^ 2 := by
  rfl

@[simp, grind =]
theorem sqErrorLoss_apply {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sqErrorLoss ℓ y x = (1 / 2 : ℝ) * (ℓ x - y) ^ 2 := by
  rfl

/-- Nonnegativity of `sqErrorLoss`. -/
theorem sqErrorLoss_nonneg {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sqErrorLoss ℓ y x := by
  rw [sqErrorLoss_apply]
  positivity

/-- Vanishing of `sqErrorLoss` at exact prediction `y = ℓ x`. -/
theorem sqErrorLoss_self {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sqErrorLoss ℓ (ℓ x) x = 0 := by
  simp [sqErrorLoss_apply]

/-- Characterization of zero per-sample squared error. -/
theorem sqErrorLoss_eq_zero_iff {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sqErrorLoss ℓ y x = 0 ↔ ℓ x = y := by
  rw [sqErrorLoss_apply, mul_eq_zero]
  simp [sub_eq_zero]

/-- Gauss–Newton Gram matrix `Jᵀ * J` associated with a Jacobian matrix
`J : Matrix (Fin m) (Fin n) ℝ`. -/
def gaussNewtonGram {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Jᵀ * J

theorem gaussNewtonGram_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    gaussNewtonGram J = Jᵀ * J := by
  rfl

@[simp, grind =]
theorem gaussNewtonGram_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    gaussNewtonGram J i j = ∑ k : Fin m, J k i * J k j := by
  simp [gaussNewtonGram, Matrix.mul_apply]

/-- Symmetry of the Gauss–Newton Gram matrix `Jᵀ * J`. -/
theorem isSymm_gaussNewtonGram {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    (gaussNewtonGram J).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Hermiticity of the real Gauss–Newton Gram matrix `Jᵀ * J`. -/
theorem isHermitian_gaussNewtonGram {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    (gaussNewtonGram J).IsHermitian :=
  isSymm_gaussNewtonGram J

/-- Positive semidefiniteness of the Gauss–Newton Gram matrix `Jᵀ * J`. -/
theorem posSemidef_gaussNewtonGram {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    (gaussNewtonGram J).PosSemidef := by
  simpa [gaussNewtonGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self J

/-- Row-stacked Jacobian matrix of a family of per-sample gradients
`g : Fin m → EuclideanSpace ℝ (Fin n)`. -/
def sampleJacobian {m n : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k i ↦ g k i

theorem sampleJacobian_def {m n : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n)) :
    sampleJacobian g = Matrix.of fun k i ↦ g k i := by
  rfl

@[simp, grind =]
theorem sampleJacobian_apply {m n : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin n))
    (k : Fin m) (i : Fin n) :
    sampleJacobian g k i = g k i := by
  rfl

/-- Entrywise expansion of `gaussNewtonGram (sampleJacobian g)` as a sum of outer products. -/
theorem gaussNewtonGram_sampleJacobian_apply {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    gaussNewtonGram (sampleJacobian g) i j = ∑ k : Fin m, g k i * g k j := by
  simp [gaussNewtonGram_apply]

/-- Bilinear-form expansion of `gaussNewtonGram (sampleJacobian g)` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem inner_gaussNewtonGram_sampleJacobian {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u ((gaussNewtonGram (sampleJacobian g)).toEuclideanLin v) =
      ∑ k : Fin m, inner ℝ (g k) u * inner ℝ (g k) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, gaussNewtonGram_sampleJacobian_apply, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Gradient of the per-sample squared-error loss `sqErrorLoss ℓ y` at `x`:
if `HasGradientAt ℓ g x`, then `HasGradientAt (sqErrorLoss ℓ y) ((ℓ x - y) • g) x`. -/
theorem hasGradientAt_sqErrorLoss {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (y : ℝ) (hℓ : HasGradientAt ℓ g x) :
    HasGradientAt (sqErrorLoss ℓ y) ((ℓ x - y) • g) x := by
  have houter : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - y) ^ 2) (ℓ x - y) (ℓ x) := by
    convert ((hasDerivAt_id' (ℓ x)).sub_const y).pow 2 |>.const_mul (1 / 2 : ℝ) using 1
    ring
  have hfderiv : HasFDerivAt (sqErrorLoss ℓ y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((ℓ x - y) • g)) x := by
    rw [map_smul]
    exact houter.comp_hasFDerivAt x hℓ.hasFDerivAt
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv

/-- Explicit gradient value of `sqErrorLoss ℓ y` at `x` when `HasGradientAt ℓ g x`. -/
theorem gradient_sqErrorLoss {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (y : ℝ) (hℓ : HasGradientAt ℓ g x) :
    ∇ (sqErrorLoss ℓ y) x = (ℓ x - y) • g :=
  (hasGradientAt_sqErrorLoss y hℓ).gradient

/-- Second-order Gauss–Newton decomposition of the Fréchet derivative of the per-sample gradient
map `z ↦ (ℓ z - y) • g z` at `x`:
`⟪D(∇ sqErrorLoss ℓ y)(x) u, v⟫ = ⟪g x, u⟫ ⟪g x, v⟫ + (ℓ x - y) ⟪Dg(x) u, v⟫`. -/
theorem fderiv_gradient_sqErrorLoss {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (y : ℝ)
    (hℓ : HasGradientAt ℓ (g x) x) (hdℓ : DifferentiableAt ℝ ℓ x)
    (hdg : DifferentiableAt ℝ g x) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (fun z ↦ (ℓ z - y) • g z) x u) v =
      inner ℝ (g x) u * inner ℝ (g x) v + (ℓ x - y) * inner ℝ (fderiv ℝ g x u) v := by
  rw [fderiv_fun_smul (hdℓ.sub_const y) hdg]
  simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
    fderiv_sub_const, hℓ.fderiv_apply, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Matrix form of the second-order Gauss–Newton decomposition in terms of the rank-one Jacobian
`sampleJacobian (fun (_ : Fin 1) ↦ g x)`. -/
theorem fderiv_gradient_sqErrorLoss_eq_gaussNewton {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (y : ℝ)
    (hℓ : HasGradientAt ℓ (g x) x) (hdℓ : DifferentiableAt ℝ ℓ x)
    (hdg : DifferentiableAt ℝ g x) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (fun z ↦ (ℓ z - y) • g z) x u) v =
      inner ℝ u ((gaussNewtonGram (sampleJacobian (fun (_ : Fin 1) ↦ g x))).toEuclideanLin v) +
        (ℓ x - y) * inner ℝ (fderiv ℝ g x u) v := by
  rw [fderiv_gradient_sqErrorLoss y hℓ hdℓ hdg u v, inner_gaussNewtonGram_sampleJacobian]
  simp

/-- At zero residual (`ℓ x = y`), the residual second-derivative term vanishes and the Hessian
bilinear form equals the exact Gauss–Newton outer product `⟪g x, u⟫ * ⟪g x, v⟫`. -/
theorem fderiv_gradient_sqErrorLoss_of_eq {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ} (hres : ℓ x = y)
    (hℓ : HasGradientAt ℓ (g x) x) (hdℓ : DifferentiableAt ℝ ℓ x)
    (hdg : DifferentiableAt ℝ g x) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (fun z ↦ (ℓ z - y) • g z) x u) v =
      inner ℝ (g x) u * inner ℝ (g x) v := by
  rw [fderiv_gradient_sqErrorLoss y hℓ hdℓ hdg u v, hres, sub_self, zero_mul, add_zero]

/-- At zero residual (`ℓ x = y`), the Hessian quadratic form is nonnegative. -/
theorem fderiv_gradient_sqErrorLoss_nonneg_of_eq {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {y : ℝ} (hres : ℓ x = y)
    (hℓ : HasGradientAt ℓ (g x) x) (hdℓ : DifferentiableAt ℝ ℓ x)
    (hdg : DifferentiableAt ℝ g x) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ (fderiv ℝ (fun z ↦ (ℓ z - y) • g z) x u) u := by
  rw [fderiv_gradient_sqErrorLoss_of_eq hres hℓ hdℓ hdg u u, ← sq]
  exact sq_nonneg _

end GaussNewton

/-! ### Section 2: Bartlett's Second Identity under Gaussian Predictive Resampling -/

section SingleSampleBartlett

/-- Integrability of `y ↦ μ - y` under `ProbabilityTheory.gaussianReal μ v`. -/
theorem integrable_sub_gaussianReal (μ : ℝ) (v : NNReal) :
    Integrable (fun y : ℝ ↦ μ - y) (ProbabilityTheory.gaussianReal μ v) :=
  (integrable_const μ).sub
    ((ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl)

/-- Integrability of `y ↦ (μ - y) ^ 2` under `ProbabilityTheory.gaussianReal μ v`. -/
theorem integrable_sub_sq_gaussianReal (μ : ℝ) (v : NNReal) :
    Integrable (fun y : ℝ ↦ (μ - y) ^ 2) (ProbabilityTheory.gaussianReal μ v) := by
  have hid1 := (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
  have hid2 := (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2).integrable_sq
  have hpoly : (fun y : ℝ ↦ (μ - y) ^ 2) = fun y ↦ μ ^ 2 + (-2 * μ) * y + y ^ 2 :=
    funext fun y ↦ by ring
  rw [hpoly]
  exact ((integrable_const (μ ^ 2)).add (hid1.const_mul (-2 * μ))).add hid2

/-- First centered moment of `ProbabilityTheory.gaussianReal μ v`: `∫ y, (μ - y) ∂𝓝(μ, v) = 0`. -/
theorem integral_sub_gaussianReal (μ : ℝ) (v : NNReal) :
    ∫ y, (μ - y) ∂(ProbabilityTheory.gaussianReal μ v) = 0 := by
  have hid : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal μ v) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
  rw [integral_sub (integrable_const μ) hid, integral_const,
    ProbabilityTheory.integral_id_gaussianReal]
  simp

/-- Second centered moment of `ProbabilityTheory.gaussianReal μ v`:
`∫ y, (μ - y) ^ 2 ∂𝓝(μ, v) = v`. -/
theorem integral_sub_sq_gaussianReal (μ : ℝ) (v : NNReal) :
    ∫ y, (μ - y) ^ 2 ∂(ProbabilityTheory.gaussianReal μ v) = (v : ℝ) := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  have hsq : (fun y : ℝ ↦ (μ - y) ^ 2) = fun y : ℝ ↦ (y - μ) ^ 2 :=
    funext fun y ↦ by ring
  rw [hsq, hvar]

/-- Integrability of the outer-product entry `y ↦ (((μ - y) • g) i) * (((μ - y) • g) j)` under
`ProbabilityTheory.gaussianReal μ v`. -/
theorem integrable_sqErrorLoss_grad_mul_gaussianReal {n : ℕ} (μ : ℝ) (v : NNReal)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Integrable (fun y ↦ (((μ - y) • g) i) * (((μ - y) • g) j))
      (ProbabilityTheory.gaussianReal μ v) := by
  have hfn : (fun y : ℝ ↦ (((μ - y) • g) i) * (((μ - y) • g) j)) =
      fun y : ℝ ↦ (μ - y) ^ 2 * (g i * g j) :=
    funext fun y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  exact hfn ▸ (integrable_sub_sq_gaussianReal μ v).mul_const (g i * g j)

/-- Bartlett's second identity for per-sample squared error under Gaussian predictive resampling:
`∫ y, (((μ - y) • g) i) * (((μ - y) • g) j) ∂𝓝(μ, v) = v * (g i * g j)`. -/
theorem integral_sqErrorLoss_grad_mul_gaussianReal {n : ℕ} (μ : ℝ) (v : NNReal)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (((μ - y) • g) i) * (((μ - y) • g) j) ∂(ProbabilityTheory.gaussianReal μ v) =
      (v : ℝ) * (g i * g j) := by
  have hfn : (fun y : ℝ ↦ (((μ - y) • g) i) * (((μ - y) • g) j)) =
      fun y : ℝ ↦ (μ - y) ^ 2 * (g i * g j) :=
    funext fun y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_mul_const, integral_sub_sq_gaussianReal]

/-- Matrix form of Bartlett's second identity for a single sample: the expected gradient outer
product under `𝓝(μ, v)` equals `v` times the rank-one Gauss–Newton Gram matrix. -/
theorem integral_sqErrorLoss_grad_mul_gaussianReal_eq_gaussNewton {n : ℕ} (μ : ℝ) (v : NNReal)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (((μ - y) • g) i) * (((μ - y) • g) j) ∂(ProbabilityTheory.gaussianReal μ v) =
      (v : ℝ) * gaussNewtonGram (sampleJacobian (fun (_ : Fin 1) ↦ g)) i j := by
  rw [integral_sqErrorLoss_grad_mul_gaussianReal]
  simp

/-- Diagonal Bartlett identity at variance `v`:
`∫ y, (((μ - y) • g) i) ^ 2 ∂𝓝(μ, v) = v * (g i) ^ 2`. -/
theorem integral_sqErrorLoss_grad_sq_gaussianReal {n : ℕ} (μ : ℝ) (v : NNReal)
    (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (((μ - y) • g) i) ^ 2 ∂(ProbabilityTheory.gaussianReal μ v) = (v : ℝ) * (g i) ^ 2 := by
  simpa only [sq] using integral_sqErrorLoss_grad_mul_gaussianReal μ v g i i

/-- Unit-variance Bartlett diagonal identity under Gaussian predictive resampling:
`∫ y, (((μ - y) • g) i) ^ 2 ∂𝓝(μ, 1) = (g i) ^ 2`. -/
theorem integral_sqErrorLoss_grad_sq_gaussianReal_one {n : ℕ} (μ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (((μ - y) • g) i) ^ 2 ∂(ProbabilityTheory.gaussianReal μ 1) = (g i) ^ 2 := by
  simpa using integral_sqErrorLoss_grad_sq_gaussianReal μ 1 g i

/-- Bilinear-form Bartlett second identity under Gaussian predictive resampling:
for any directions `u, w : EuclideanSpace ℝ (Fin n)`,
`∫ y, ⟪(μ - y) • g, u⟫ * ⟪(μ - y) • g, w⟫ ∂𝓝(μ, v) = v * (⟪g, u⟫ * ⟪g, w⟫)`. -/
theorem integral_inner_sqErrorLoss_grad_mul_gaussianReal {n : ℕ} (μ : ℝ) (v : NNReal)
    (g u w : EuclideanSpace ℝ (Fin n)) :
    ∫ y, inner ℝ ((μ - y) • g) u * inner ℝ ((μ - y) • g) w
        ∂(ProbabilityTheory.gaussianReal μ v) =
      (v : ℝ) * (inner ℝ g u * inner ℝ g w) := by
  have hfn : (fun y : ℝ ↦ inner ℝ ((μ - y) • g) u * inner ℝ ((μ - y) • g) w) =
      fun y : ℝ ↦ (μ - y) ^ 2 * (inner ℝ g u * inner ℝ g w) :=
    funext fun y ↦ by simp only [inner_smul_left, conj_trivial]; ring
  rw [hfn, integral_mul_const, integral_sub_sq_gaussianReal]

end SingleSampleBartlett

/-! ### Section 3: Mini-Batch Independent Gaussian Resampling Bartlett Identity -/

section MiniBatchBartlett

/-- Mini-batch mean-squared-error objective `(1 / N) * ∑ k, (ℓ k x - y k) ^ 2`. -/
def minibatchMSE {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, (ℓ k x - y k) ^ 2

theorem minibatchMSE_def {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin N → ℝ) :
    minibatchMSE ℓ y = fun x ↦ (1 / (N : ℝ)) * ∑ k : Fin N, (ℓ k x - y k) ^ 2 := by
  rfl

@[simp, grind =]
theorem minibatchMSE_apply {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minibatchMSE ℓ y x = (1 / (N : ℝ)) * ∑ k : Fin N, (ℓ k x - y k) ^ 2 := by
  rfl

/-- Half-scaled mini-batch mean-squared-error objective
`(1 / (2 * N)) * ∑ k, (ℓ k x - y k) ^ 2`. -/
def halfMinibatchMSE {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ k : Fin N, (ℓ k x - y k) ^ 2

theorem halfMinibatchMSE_def {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin N → ℝ) :
    halfMinibatchMSE ℓ y = fun x ↦ (1 / (2 * (N : ℝ))) * ∑ k : Fin N, (ℓ k x - y k) ^ 2 := by
  rfl

@[simp, grind =]
theorem halfMinibatchMSE_apply {N n : ℕ} (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfMinibatchMSE ℓ y x = (1 / (2 * (N : ℝ))) * ∑ k : Fin N, (ℓ k x - y k) ^ 2 := by
  rfl

/-- Mini-batch MSE gradient `(2 / N) • ∑ k, (ℓ k - y k) • g k` for predictor values `ℓ`,
target vector `y`, and per-sample predictor gradients `g`. -/
def batchGrad {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (2 / (N : ℝ)) • ∑ k : Fin N, (ℓ k - y k) • g k

theorem batchGrad_def {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n)) :
    batchGrad ℓ g = fun y ↦ (2 / (N : ℝ)) • ∑ k : Fin N, (ℓ k - y k) • g k := by
  rfl

@[simp, grind =]
theorem batchGrad_apply {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) (i : Fin n) :
    batchGrad ℓ g y i = (2 / (N : ℝ)) * ∑ k : Fin N, (ℓ k - y k) * g k i := by
  simp [batchGrad, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-- Half-scaled mini-batch MSE gradient `(1 / N) • ∑ k, (ℓ k - y k) • g k` corresponding to
`(1 / (2 * N)) * ∑ k, (ℓ k - y k) ^ 2`. -/
def halfBatchGrad {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (1 / (N : ℝ)) • ∑ k : Fin N, (ℓ k - y k) • g k

theorem halfBatchGrad_def {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n)) :
    halfBatchGrad ℓ g = fun y ↦ (1 / (N : ℝ)) • ∑ k : Fin N, (ℓ k - y k) • g k := by
  rfl

@[simp, grind =]
theorem halfBatchGrad_apply {N n : ℕ} (ℓ : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) (i : Fin n) :
    halfBatchGrad ℓ g y i = (1 / (N : ℝ)) * ∑ k : Fin N, (ℓ k - y k) * g k i := by
  simp [halfBatchGrad, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-- Relation `batchGrad ℓ g y = (2 : ℝ) • halfBatchGrad ℓ g y`. -/
theorem batchGrad_eq_two_smul_halfBatchGrad {N n : ℕ} (ℓ : Fin N → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) :
    batchGrad ℓ g y = (2 : ℝ) • halfBatchGrad ℓ g y := by
  rw [batchGrad, halfBatchGrad, smul_smul]
  congr 1
  ring

private lemma hasGradientAt_scaled_sum_sq_sub {N n : ℕ} (c : ℝ)
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (y : Fin N → ℝ)
    (hℓ : ∀ k : Fin N, HasGradientAt (ℓ k) (g k) x) :
    HasGradientAt (fun z ↦ c * ∑ k : Fin N, (ℓ k z - y k) ^ 2)
      ((2 * c) • ∑ k : Fin N, (ℓ k x - y k) • g k) x := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun z ↦ (ℓ k z - y k) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((2 * (ℓ k x - y k)) • g k)) x := by
    intro k _
    have houter : HasDerivAt (fun t : ℝ ↦ (t - y k) ^ 2) (2 * (ℓ k x - y k)) (ℓ k x) := by
      convert ((hasDerivAt_id' (ℓ k x)).sub_const (y k)).pow 2 using 1
      ring
    rw [map_smul]
    exact houter.comp_hasFDerivAt x (hℓ k).hasFDerivAt
  have hdual : (∑ k : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      ((2 * (ℓ k x - y k)) • g k)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 : ℝ) • ∑ k : Fin N, (ℓ k x - y k) • g k) := by
    rw [← map_sum, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin N, (ℓ k z - y k) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 : ℝ) • ∑ k : Fin N, (ℓ k x - y k) • g k)) x := by
    simpa only [Finset.sum_fn, hdual] using HasFDerivAt.sum hterm
  have hmul := hsum.const_mul c
  have hdual' : c • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      ((2 : ℝ) • ∑ k : Fin N, (ℓ k x - y k) • g k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((2 * c) • ∑ k : Fin N, (ℓ k x - y k) • g k) := by
    rw [← map_smul, smul_smul, mul_comm c 2]
  rw [hdual'] at hmul
  exact hasGradientAt_iff_hasFDerivAt.mpr hmul

/-- Exact gradient of the mini-batch MSE objective `minibatchMSE ℓ y`:
when `∀ k, HasGradientAt (ℓ k) (g k) x`, `minibatchMSE ℓ y` has gradient
`batchGrad (fun k ↦ ℓ k x) g y` at `x`. -/
theorem hasGradientAt_minibatchMSE {N n : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (y : Fin N → ℝ)
    (hℓ : ∀ k : Fin N, HasGradientAt (ℓ k) (g k) x) :
    HasGradientAt (minibatchMSE ℓ y) (batchGrad (fun k ↦ ℓ k x) g y) x := by
  have h := hasGradientAt_scaled_sum_sq_sub (1 / (N : ℝ)) ℓ g y hℓ
  have hgrad : (2 * (1 / (N : ℝ))) • ∑ k : Fin N, (ℓ k x - y k) • g k =
      batchGrad (fun k ↦ ℓ k x) g y := by
    rw [batchGrad_def]; congr 1; ring
  rwa [hgrad] at h

/-- Exact gradient of the half-scaled mini-batch MSE objective `halfMinibatchMSE ℓ y`:
when `∀ k, HasGradientAt (ℓ k) (g k) x`, `halfMinibatchMSE ℓ y` has gradient
`halfBatchGrad (fun k ↦ ℓ k x) g y` at `x`. -/
theorem hasGradientAt_halfMinibatchMSE {N n : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (y : Fin N → ℝ)
    (hℓ : ∀ k : Fin N, HasGradientAt (ℓ k) (g k) x) :
    HasGradientAt (halfMinibatchMSE ℓ y) (halfBatchGrad (fun k ↦ ℓ k x) g y) x := by
  have h := hasGradientAt_scaled_sum_sq_sub (1 / (2 * (N : ℝ))) ℓ g y hℓ
  have hgrad : (2 * (1 / (2 * (N : ℝ)))) • ∑ k : Fin N, (ℓ k x - y k) • g k =
      halfBatchGrad (fun k ↦ ℓ k x) g y := by
    rw [halfBatchGrad_def]; congr 1; ring
  rwa [hgrad] at h

private lemma integrable_eval_pi_gaussianReal {N : ℕ} (ℓ : Fin N → ℝ) (v : NNReal)
    (k : Fin N) {f : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.gaussianReal (ℓ k) v)) :
    Integrable (fun y : Fin N → ℝ ↦ f (y k))
      (MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) :=
  MeasureTheory.integrable_comp_eval
    (μ := fun r : Fin N ↦ ProbabilityTheory.gaussianReal (ℓ r) v) hf

private lemma integral_eval_pi_gaussianReal {N : ℕ} (ℓ : Fin N → ℝ) (v : NNReal)
    (k : Fin N) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (ProbabilityTheory.gaussianReal (ℓ k) v)) :
    ∫ y : Fin N → ℝ, f (y k)
        ∂(MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) =
      ∫ t : ℝ, f t ∂(ProbabilityTheory.gaussianReal (ℓ k) v) :=
  MeasureTheory.integral_comp_eval
    (μ := fun r : Fin N ↦ ProbabilityTheory.gaussianReal (ℓ r) v) hf

private lemma integrable_centered_coord_mul_pi_gaussianReal {N : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (k m : Fin N) :
    Integrable (fun y : Fin N → ℝ ↦ (ℓ k - y k) * (ℓ m - y m))
      (MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) := by
  by_cases hkm : k = m
  · subst m
    have hsq : (fun y : Fin N → ℝ ↦ (ℓ k - y k) * (ℓ k - y k)) =
        fun y : Fin N → ℝ ↦ (ℓ k - y k) ^ 2 := funext fun y ↦ by ring
    exact hsq ▸ integrable_eval_pi_gaussianReal ℓ v k (integrable_sub_sq_gaussianReal (ℓ k) v)
  · have hindep : IndepFun (fun y : Fin N → ℝ ↦ ℓ k - y k) (fun y : Fin N → ℝ ↦ ℓ m - y m)
        (MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) :=
      (ProbabilityTheory.iIndepFun_pi (X := fun r t ↦ ℓ r - t)
        (fun _ ↦ by fun_prop)).indepFun hkm
    exact hindep.integrable_mul
      (integrable_eval_pi_gaussianReal ℓ v k (integrable_sub_gaussianReal (ℓ k) v))
      (integrable_eval_pi_gaussianReal ℓ v m (integrable_sub_gaussianReal (ℓ m) v))

private lemma integral_centered_coord_mul_pi_gaussianReal {N : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (k m : Fin N) :
    ∫ y : Fin N → ℝ, (ℓ k - y k) * (ℓ m - y m)
        ∂(MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) =
      if k = m then (v : ℝ) else 0 := by
  split_ifs with hkm
  · subst m
    have hsq : (fun y : Fin N → ℝ ↦ (ℓ k - y k) * (ℓ k - y k)) =
        fun y : Fin N → ℝ ↦ (ℓ k - y k) ^ 2 := funext fun y ↦ by ring
    rw [hsq, integral_eval_pi_gaussianReal ℓ v k (f := fun t : ℝ ↦ (ℓ k - t) ^ 2) (by fun_prop),
      integral_sub_sq_gaussianReal]
  · have hindep : IndepFun (fun y : Fin N → ℝ ↦ ℓ k - y k) (fun y : Fin N → ℝ ↦ ℓ m - y m)
        (MeasureTheory.Measure.pi fun r ↦ ProbabilityTheory.gaussianReal (ℓ r) v) :=
      (ProbabilityTheory.iIndepFun_pi (X := fun r t ↦ ℓ r - t)
        (fun _ ↦ by fun_prop)).indepFun hkm
    have haek := (integrable_eval_pi_gaussianReal ℓ v k
      (integrable_sub_gaussianReal (ℓ k) v)).aestronglyMeasurable
    have haem := (integrable_eval_pi_gaussianReal ℓ v m
      (integrable_sub_gaussianReal (ℓ m) v)).aestronglyMeasurable
    rw [hindep.integral_fun_mul_eq_mul_integral haek haem,
      integral_eval_pi_gaussianReal ℓ v k (f := fun t : ℝ ↦ ℓ k - t) (by fun_prop),
      integral_eval_pi_gaussianReal ℓ v m (f := fun t : ℝ ↦ ℓ m - t) (by fun_prop),
      integral_sub_gaussianReal, integral_sub_gaussianReal, mul_zero]

/-- Expected average per-sample gradient outer-product entry under independent Gaussian predictive
resampling `Measure.pi (fun k ↦ gaussianReal (ℓ k) v)`:
`∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j) ∂P =`
`(v / N) * ∑ k, g k i * g k j`. -/
theorem integral_sum_sqErrorLoss_grad_mul_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ) (v : NNReal)
    (g : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ((v : ℝ) / (N : ℝ)) * ∑ k : Fin N, g k i * g k j := by
  let P := MeasureTheory.Measure.pi fun k : Fin N ↦ ProbabilityTheory.gaussianReal (ℓ k) v
  have hterm : ∀ k : Fin N,
      (fun y : Fin N → ℝ ↦ (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j)) =
        fun y : Fin N → ℝ ↦ ((ℓ k - y k) * (ℓ k - y k)) * (g k i * g k j) :=
    fun k ↦ funext fun y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hterm k) ▸
    (integrable_centered_coord_mul_pi_gaussianReal ℓ v k k).mul_const (g k i * g k j)]
  have hsum : (∑ k : Fin N,
      ∫ y : Fin N → ℝ, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j) ∂P) =
      ∑ k : Fin N, (v : ℝ) * (g k i * g k j) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hterm k, integral_mul_const, integral_centered_coord_mul_pi_gaussianReal]; simp
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Expected average per-sample squared gradient entry under independent Gaussian predictive
resampling:
`∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) ^ 2 ∂P = (v / N) * ∑ k, (g k i) ^ 2`. -/
theorem integral_sum_sqErrorLoss_grad_sq_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ) (v : NNReal)
    (g : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ((v : ℝ) / (N : ℝ)) * ∑ k : Fin N, (g k i) ^ 2 := by
  simpa only [sq] using integral_sum_sqErrorLoss_grad_mul_pi_gaussianReal ℓ v g i i

private lemma integral_halfBatchGrad_mul_pi_gaussianReal_aux {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (N : ℝ) * (halfBatchGrad ℓ g y i * halfBatchGrad ℓ g y j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ((v : ℝ) / (N : ℝ)) * ∑ k : Fin N, g k i * g k j := by
  let P := MeasureTheory.Measure.pi fun k : Fin N ↦ ProbabilityTheory.gaussianReal (ℓ k) v
  have hexpand : ∀ y : Fin N → ℝ,
      (N : ℝ) * (halfBatchGrad ℓ g y i * halfBatchGrad ℓ g y j) =
        (1 / (N : ℝ)) * ∑ k : Fin N, ∑ m : Fin N,
          (g k i * g m j) * ((ℓ k - y k) * (ℓ m - y m)) := by
    intro y
    rw [halfBatchGrad_apply, halfBatchGrad_apply]
    have hcoeff : (N : ℝ) * (((1 / (N : ℝ)) * ∑ k : Fin N, (ℓ k - y k) * g k i) *
        ((1 / (N : ℝ)) * ∑ m : Fin N, (ℓ m - y m) * g m j)) =
        (1 / (N : ℝ)) * ((∑ k : Fin N, (ℓ k - y k) * g k i) *
          (∑ m : Fin N, (ℓ m - y m) * g m j)) := by
      by_cases hN : (N : ℝ) = 0
      · simp [hN]
      · field_simp [hN]
    rw [hcoeff, Finset.sum_mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring)
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
    (integrable_centered_coord_mul_pi_gaussianReal ℓ v k m).const_mul (g k i * g m j)]
  have hdouble : (∑ k : Fin N, ∫ y : Fin N → ℝ,
      ∑ m : Fin N, (g k i * g m j) * ((ℓ k - y k) * (ℓ m - y m)) ∂P) =
      ∑ k : Fin N, (g k i * g k j) * (v : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦
      (integrable_centered_coord_mul_pi_gaussianReal ℓ v k m).const_mul (g k i * g m j)]
    have hinner : (∑ m : Fin N, ∫ y : Fin N → ℝ,
        (g k i * g m j) * ((ℓ k - y k) * (ℓ m - y m)) ∂P) =
        ∑ m : Fin N, if k = m then (g k i * g m j) * (v : ℝ) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [integral_const_mul, integral_centered_coord_mul_pi_gaussianReal]
        split_ifs <;> simp
    rw [hinner, Finset.sum_ite_eq Finset.univ k]
    simp
  rw [hdouble, ← Finset.sum_mul]
  ring

/-- Off-diagonal mini-batch Bartlett identity for `halfBatchGrad`:
`∫ y, N * (halfBatchGrad ℓ g y i * halfBatchGrad ℓ g y j) ∂P =`
`∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j) ∂P`. -/
theorem integral_halfMinibatchMSE_grad_mul_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (N : ℝ) * (halfBatchGrad ℓ g y i * halfBatchGrad ℓ g y j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) := by
  rw [integral_halfBatchGrad_mul_pi_gaussianReal_aux,
    integral_sum_sqErrorLoss_grad_mul_pi_gaussianReal]

/-- Mini-batch Bartlett identity for the half-scaled MSE gradient `halfBatchGrad` (factor `1`):
`∫ y, N * (halfBatchGrad ℓ g y i) ^ 2 ∂P = ∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) ^ 2 ∂P`. -/
theorem integral_halfMinibatchMSE_grad_sq_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (N : ℝ) * (halfBatchGrad ℓ g y i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) := by
  simpa only [sq] using integral_halfMinibatchMSE_grad_mul_pi_gaussianReal ℓ v g i i

/-- Closed-form sum formula for the half-scaled mini-batch Bartlett identity:
`∫ y, N * (halfBatchGrad ℓ g y i) ^ 2 ∂P = (v / N) * ∑ k, (g k i) ^ 2`. -/
theorem integral_halfMinibatchMSE_grad_sq_pi_gaussianReal_eq_sum {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (N : ℝ) * (halfBatchGrad ℓ g y i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      ((v : ℝ) / (N : ℝ)) * ∑ k : Fin N, (g k i) ^ 2 := by
  rw [integral_halfMinibatchMSE_grad_sq_pi_gaussianReal,
    integral_sum_sqErrorLoss_grad_sq_pi_gaussianReal]

/-- Off-diagonal mini-batch Bartlett identity for `batchGrad` (factor `4`):
`∫ y, N * (batchGrad ℓ g y i * batchGrad ℓ g y j) ∂P =`
`4 * ∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j) ∂P`. -/
theorem integral_minibatchMSE_grad_mul_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ y, (N : ℝ) * (batchGrad ℓ g y i * batchGrad ℓ g y j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      4 * ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) * (((ℓ k - y k) • g k) j)
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) := by
  have hrel : (fun y : Fin N → ℝ ↦ (N : ℝ) * (batchGrad ℓ g y i * batchGrad ℓ g y j)) =
      fun y : Fin N → ℝ ↦ 4 * ((N : ℝ) * (halfBatchGrad ℓ g y i * halfBatchGrad ℓ g y j)) :=
    funext fun y ↦ by
      simp only [batchGrad_eq_two_smul_halfBatchGrad, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hrel, integral_const_mul, integral_halfMinibatchMSE_grad_mul_pi_gaussianReal]

/-- Mini-batch Bartlett second identity for the MSE gradient `batchGrad`:
`∫ y, N * (batchGrad ℓ g y i) ^ 2 ∂P = 4 * ∫ y, (1 / N) * ∑ k, (((ℓ k - y k) • g k) i) ^ 2 ∂P`. -/
theorem integral_minibatchMSE_grad_sq_pi_gaussianReal {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (N : ℝ) * (batchGrad ℓ g y i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      4 * ∫ y, (1 / (N : ℝ)) * ∑ k : Fin N, (((ℓ k - y k) • g k) i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) := by
  simpa only [sq] using integral_minibatchMSE_grad_mul_pi_gaussianReal ℓ v g i i

/-- Closed-form sum formula for the mini-batch MSE Bartlett identity:
`∫ y, N * (batchGrad ℓ g y i) ^ 2 ∂P = (4 * v / N) * ∑ k, (g k i) ^ 2`. -/
theorem integral_minibatchMSE_grad_sq_pi_gaussianReal_eq_sum {N n : ℕ} (ℓ : Fin N → ℝ)
    (v : NNReal) (g : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ y, (N : ℝ) * (batchGrad ℓ g y i) ^ 2
        ∂(MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (ℓ k) v) =
      (4 * (v : ℝ) / (N : ℝ)) * ∑ k : Fin N, (g k i) ^ 2 := by
  rw [integral_minibatchMSE_grad_sq_pi_gaussianReal,
    integral_sum_sqErrorLoss_grad_sq_pi_gaussianReal]
  ring

end MiniBatchBartlett

end PaperLib.Optimization
