/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Zeroth-Order Hessian Estimators and Multivariate Isserlis Identities

Second-order Gaussian zeroth-order derivative (Hessian) estimators on `EuclideanSpace ℝ (Fin d)`
together with multivariate standard Gaussian coordinate moment, Stein, and Isserlis identities
under `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))`:

1. **Definitions and algebraic properties**: the Gaussian Hessian kernel
   `gaussianHessKernel z = z zᵀ - I`, the uncentered one-point gradient estimator
   `gaussianRawOnePointGradEst`, the one-point Hessian estimator `gaussianOnePointHessEst`, and
   the symmetric three-point Hessian estimator `gaussianThreePointHessEst`, together with symmetry,
   evenness, trace, and squared Frobenius norm formulas.
2. **Coordinate moments and Stein/Isserlis identities**: first through fourth coordinate moments
   under `stdGaussian (EuclideanSpace ℝ (Fin d))`, zero-mean property of `gaussianHessKernel`,
   expected squared Frobenius norm `d ^ 2 + d`, the vector Stein identity
   `∫ z, ⟪v, z⟫_ℝ • z = v`, and the quadratic-form Stein/Isserlis identity
   `∫ z, (zᵀ A z) * (z zᵀ - I)ᵢⱼ = Aᵢⱼ + Aⱼᵢ` (simplifying to `2 * Aᵢⱼ` for symmetric `A`).
3. **Mean equivalence of one-point and multi-point estimators**: equality in expectation between
   `gaussianOnePointEst`, `gaussianTwoPointEst`, and `gaussianRawOnePointGradEst`, and between
   `gaussianThreePointHessEst` and `gaussianOnePointHessEst`.
4. **Quadratic unbiasedness witnesses**: exact Hessian recovery for both the three-point and
   one-point Gaussian Hessian estimators on symmetric quadratic functions
   `y ↦ (1 / 2) * ∑ p, ∑ q, A p q * y p * y q`.

## Main declarations

* `NonsmoothOptimization.gaussianHessKernel`,
  `NonsmoothOptimization.gaussianRawOnePointGradEst`,
  `NonsmoothOptimization.gaussianOnePointHessEst`,
  `NonsmoothOptimization.gaussianThreePointHessEst`.
* `NonsmoothOptimization.gaussianHessKernel_isSymm`,
  `NonsmoothOptimization.gaussianHessKernel_neg`,
  `NonsmoothOptimization.trace_gaussianHessKernel`,
  `NonsmoothOptimization.sum_sq_gaussianHessKernel`,
  `NonsmoothOptimization.gaussianThreePointHessEst_neg_dir`,
  `NonsmoothOptimization.gaussianOnePointHessEst_isSymm`,
  `NonsmoothOptimization.gaussianThreePointHessEst_isSymm`.
* `NonsmoothOptimization.integral_coord_stdGaussian`,
  `NonsmoothOptimization.integral_coord_mul_stdGaussian`,
  `NonsmoothOptimization.integral_gaussianHessKernel_apply_stdGaussian`,
  `NonsmoothOptimization.integral_coord_mul_three_stdGaussian`,
  `NonsmoothOptimization.integral_coord_mul_four_stdGaussian`,
  `NonsmoothOptimization.integral_inner_smul_stdGaussian`,
  `NonsmoothOptimization.integral_quadForm_mul_gaussianHessKernel_stdGaussian`,
  `NonsmoothOptimization.integral_quadForm_mul_gaussianHessKernel_stdGaussian_of_isSymm`,
  `NonsmoothOptimization.integral_sum_sq_gaussianHessKernel_stdGaussian`.
* `NonsmoothOptimization.integral_gaussianOnePointEst_eq_rawOnePoint`,
  `NonsmoothOptimization.integral_gaussianTwoPointEst_eq_rawOnePoint`,
  `NonsmoothOptimization.integral_gaussianThreePointHessEst_eq_onePoint`.
* `NonsmoothOptimization.integral_gaussianThreePointHessEst_quadratic`,
  `NonsmoothOptimization.integral_gaussianOnePointHessEst_quadratic`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Definitions and Algebraic Properties -/

section EstimatorDefs

/-- The second-order Gaussian Stein / Hermite Hessian kernel `z zᵀ - I_d` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianHessKernel {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec z.ofLp z.ofLp - 1

/-- Matrix-level unfolding of `gaussianHessKernel`. -/
theorem gaussianHessKernel_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    gaussianHessKernel z = Matrix.vecMulVec z.ofLp z.ofLp - 1 := (rfl)

/-- Entrywise formula for `gaussianHessKernel`. -/
@[simp, grind =]
theorem gaussianHessKernel_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    gaussianHessKernel z i j = z i * z j - if i = j then 1 else 0 := by
  simp [gaussianHessKernel_def, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- Uncentered one-point Gaussian zeroth-order gradient estimator
`(ε⁻¹ * f (x + ε • z)) • z` (evaluating to `0` at `ε = 0`). -/
def gaussianRawOnePointGradEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ε⁻¹ * f (x + ε • z)) • z

/-- Function-level unfolding of `gaussianRawOnePointGradEst`. -/
theorem gaussianRawOnePointGradEst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRawOnePointGradEst f ε x = fun z ↦ (ε⁻¹ * f (x + ε • z)) • z := (rfl)

/-- Pointwise evaluation formula for `gaussianRawOnePointGradEst`. -/
@[simp, grind =]
theorem gaussianRawOnePointGradEst_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    gaussianRawOnePointGradEst f ε x z = (ε⁻¹ * f (x + ε • z)) • z := (rfl)

/-- One-point Gaussian zeroth-order Hessian estimator
`((ε ^ 2)⁻¹ * f (x + ε • z)) • gaussianHessKernel z` (evaluating to `0` at `ε = 0`). -/
def gaussianOnePointHessEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((ε ^ 2)⁻¹ * f (x + ε • z)) • gaussianHessKernel z

/-- Function-level unfolding of `gaussianOnePointHessEst`. -/
theorem gaussianOnePointHessEst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianOnePointHessEst f ε x =
      fun z ↦ ((ε ^ 2)⁻¹ * f (x + ε • z)) • gaussianHessKernel z := (rfl)

/-- Pointwise evaluation formula for `gaussianOnePointHessEst`. -/
@[simp, grind =]
theorem gaussianOnePointHessEst_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    gaussianOnePointHessEst f ε x z =
      ((ε ^ 2)⁻¹ * f (x + ε • z)) • gaussianHessKernel z := (rfl)

/-- Symmetric three-point Gaussian zeroth-order Hessian estimator
`((2 * ε ^ 2)⁻¹ * (f (x + ε • z) - 2 * f x + f (x - ε • z))) • gaussianHessKernel z`
(evaluating to `0` at `ε = 0`). -/
def gaussianThreePointHessEst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((2 * ε ^ 2)⁻¹ * (f (x + ε • z) - 2 * f x + f (x - ε • z))) • gaussianHessKernel z

/-- Function-level unfolding of `gaussianThreePointHessEst`. -/
theorem gaussianThreePointHessEst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianThreePointHessEst f ε x =
      fun z ↦ ((2 * ε ^ 2)⁻¹ * (f (x + ε • z) - 2 * f x + f (x - ε • z))) •
        gaussianHessKernel z := (rfl)

/-- Pointwise evaluation formula for `gaussianThreePointHessEst`. -/
@[simp, grind =]
theorem gaussianThreePointHessEst_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    gaussianThreePointHessEst f ε x z =
      ((2 * ε ^ 2)⁻¹ * (f (x + ε • z) - 2 * f x + f (x - ε • z))) •
        gaussianHessKernel z := (rfl)

/-- The Gaussian Hessian kernel `z zᵀ - I_d` is a symmetric matrix. -/
theorem gaussianHessKernel_isSymm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (gaussianHessKernel z).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm, eq_comm]

/-- The Gaussian Hessian kernel `z zᵀ - I_d` is even in `z`. -/
theorem gaussianHessKernel_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    gaussianHessKernel (-z) = gaussianHessKernel z := by
  ext i j
  simp

/-- The trace of `gaussianHessKernel z` equals `‖z‖ ^ 2 - d`. -/
theorem trace_gaussianHessKernel {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (gaussianHessKernel z).trace = ‖z‖ ^ 2 - (d : ℝ) := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  simp [Matrix.diag_apply, gaussianHessKernel_apply, Real.norm_eq_abs, sq_abs, ← sq]

/-- The squared Frobenius norm of `gaussianHessKernel z` equals `‖z‖ ^ 4 - 2 * ‖z‖ ^ 2 + d`. -/
theorem sum_sq_gaussianHessKernel {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, (gaussianHessKernel z i j) ^ 2 =
      ‖z‖ ^ 4 - 2 * ‖z‖ ^ 2 + (d : ℝ) := by
  have hnorm : ∑ i : Fin d, z i ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i j : Fin d,
      (gaussianHessKernel z i j) ^ 2 =
        z i ^ 2 * z j ^ 2 - 2 * (if i = j then z i ^ 2 else 0) + (if i = j then 1 else 0) := by
    intro i j
    rw [gaussianHessKernel_apply]
    split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin d, ∑ j : Fin d, z i ^ 2 * z j ^ 2 = ‖z‖ ^ 4 := by
    rw [← Finset.sum_mul_sum, hnorm]
    ring
  have h2 : ∑ i : Fin d, ∑ j : Fin d, 2 * (if i = j then z i ^ 2 else 0) = 2 * ‖z‖ ^ 2 := by
    simp [← Finset.mul_sum, hnorm]
  have h3 : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) = (d : ℝ) := by
    simp
  rw [h1, h2, h3]

/-- The symmetric three-point Gaussian Hessian estimator is even in the direction `z`. -/
theorem gaussianThreePointHessEst_neg_dir {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    gaussianThreePointHessEst f ε x (-z) = gaussianThreePointHessEst f ε x z := by
  rw [gaussianThreePointHessEst_apply, gaussianThreePointHessEst_apply, gaussianHessKernel_neg]
  congr 1
  simp only [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- The one-point Gaussian Hessian estimator produces a symmetric matrix. -/
theorem gaussianOnePointHessEst_isSymm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    (gaussianOnePointHessEst f ε x z).IsSymm := by
  rw [gaussianOnePointHessEst_apply]
  exact (gaussianHessKernel_isSymm z).smul _

/-- The three-point Gaussian Hessian estimator produces a symmetric matrix. -/
theorem gaussianThreePointHessEst_isSymm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    (gaussianThreePointHessEst f ε x z).IsSymm := by
  rw [gaussianThreePointHessEst_apply]
  exact (gaussianHessKernel_isSymm z).smul _

/-- Each entry of `gaussianHessKernel` is continuous in `z`. -/
@[fun_prop]
theorem continuous_gaussianHessKernel_apply {d : ℕ} (i j : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianHessKernel z i j) := by
  simp_rw [gaussianHessKernel_apply]
  fun_prop

end EstimatorDefs

/-! ### 2. Coordinate Moments and Multivariate Stein / Isserlis Identities -/

section MomentsAndIsserlis

private lemma integral_neg_stdGaussian_euclidean {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : EuclideanSpace ℝ (Fin d) → G) :
    ∫ z : EuclideanSpace ℝ (Fin d), g (-z) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z : EuclideanSpace ℝ (Fin d), g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map e =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  conv_rhs => rw [← hmap, integral_map_equiv]
  rfl

private lemma integrable_comp_neg_stdGaussian_euclidean {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {g : EuclideanSpace ℝ (Fin d) → G}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ g (-z))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map e =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  have h : Integrable (g ∘ e) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← integrable_map_equiv e g, hmap]
    exact hg
  exact h

private lemma abs_coord_le_norm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

/-- Every coordinate projection `z ↦ z i` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_coord_stdGaussian {d : ℕ} (i : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 1).mono'
    (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  simpa [Real.norm_eq_abs, pow_one] using abs_coord_le_norm z i

/-- Every product of two coordinates `z ↦ z i * z j` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_coord_mul_stdGaussian {d : ℕ} (i j : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 2).mono'
    (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (abs_coord_le_norm z i) (abs_coord_le_norm z j) (abs_nonneg _) (norm_nonneg _)

/-- Every product of three coordinates `z ↦ z i * z j * z k` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_coord_mul_three_stdGaussian {d : ℕ} (i j k : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j * z k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 3).mono'
    (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_succ, sq]
  refine mul_le_mul ?_ (abs_coord_le_norm z k) (abs_nonneg _) (by positivity)
  exact mul_le_mul (abs_coord_le_norm z i) (abs_coord_le_norm z j) (abs_nonneg _) (norm_nonneg _)

/-- Every product of four coordinates `z ↦ z i * z j * z k * z l` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_coord_mul_four_stdGaussian {d : ℕ} (i j k l : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j * z k * z l)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 4).mono'
    (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, show ‖z‖ ^ 4 = ‖z‖ * ‖z‖ * ‖z‖ * ‖z‖ by ring]
  refine mul_le_mul ?_ (abs_coord_le_norm z l) (abs_nonneg _) (by positivity)
  refine mul_le_mul ?_ (abs_coord_le_norm z k) (abs_nonneg _) (by positivity)
  exact mul_le_mul (abs_coord_le_norm z i) (abs_coord_le_norm z j) (abs_nonneg _) (norm_nonneg _)

/-- Every entry `z ↦ gaussianHessKernel z i j` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_gaussianHessKernel_apply_stdGaussian {d : ℕ} (i j : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianHessKernel z i j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [gaussianHessKernel_apply]
  exact (integrable_coord_mul_stdGaussian i j).sub (integrable_const _)

/-- First coordinate moment of `stdGaussian (EuclideanSpace ℝ (Fin d))`: `E[zᵢ] = 0`. -/
theorem integral_coord_stdGaussian {d : ℕ} (i : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [← ProbabilityTheory.multivariateGaussian_zero_one]
  simpa using TauCeti.Probability.integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (1 : Matrix (Fin d) (Fin d) ℝ) i

/-- Second coordinate moment of `stdGaussian (EuclideanSpace ℝ (Fin d))`: `E[zᵢ zⱼ] = δᵢⱼ`. -/
theorem integral_coord_mul_stdGaussian {d : ℕ} (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      if i = j then 1 else 0 := by
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z i, fun z ↦ z j;
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)] =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
    ProbabilityTheory.covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j
  rw [ProbabilityTheory.multivariateGaussian_zero_one, Matrix.one_apply] at hcov
  have hmem : ∀ k : Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun k ↦ by simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
  rw [covariance_eq_sub (hmem i) (hmem j), integral_coord_stdGaussian i,
    integral_coord_stdGaussian j, mul_zero, sub_zero] at hcov
  simpa only [Pi.mul_apply] using hcov

/-- The Gaussian Hessian kernel `z zᵀ - I_d` has zero expectation entrywise under
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integral_gaussianHessKernel_apply_stdGaussian {d : ℕ} (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianHessKernel z i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  simp_rw [gaussianHessKernel_apply]
  rw [integral_sub (integrable_coord_mul_stdGaussian i j) (integrable_const _),
    integral_coord_mul_stdGaussian i j, integral_const, probReal_univ, one_smul, sub_self]

/-- Third coordinate moment of `stdGaussian (EuclideanSpace ℝ (Fin d))`: `E[zᵢ zⱼ zₖ] = 0`. -/
theorem integral_coord_mul_three_stdGaussian {d : ℕ} (i j k : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * z j * z k
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  have hodd : Function.Odd (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j * z k) := by
    intro z
    simp only [PiLp.neg_apply]
    ring
  have h := ProbabilityTheory.IsGaussian.integral_comp_sub_eq_zero_of_odd
    (stdGaussian (EuclideanSpace ℝ (Fin d))) hodd
  simpa [integral_id_stdGaussian] using h

/-- Fourth coordinate moment (Isserlis / Wick identity) of
`stdGaussian (EuclideanSpace ℝ (Fin d))`:
`E[zᵢ zⱼ zₖ zₗ] = δᵢⱼ δₖₗ + δᵢₖ δⱼₗ + δᵢₗ δⱼₖ`. -/
theorem integral_coord_mul_four_stdGaussian {d : ℕ} (i j k l : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z i * z j * z k * z l
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian Matrix.PosSemidef.one i j k l]
  simp [Matrix.one_apply]

/-- Vector Stein identity under `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`E[⟪v, z⟫ z] = v`. -/
theorem integral_inner_smul_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫_ℝ • z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = v := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫_ℝ • z)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ((integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 2).const_mul
      ‖v‖).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, sq]
    calc |⟪v, z⟫_ℝ| * ‖z‖ ≤ (‖v‖ * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (norm_nonneg z)
      _ = ‖v‖ * (‖z‖ * ‖z‖) := by ring
  ext i
  have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint
  change ∫ z : EuclideanSpace ℝ (Fin d), (⟪v, z⟫_ℝ • z) i
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫_ℝ • z
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) i at hcomm
  simp only [PiLp.smul_apply, smul_eq_mul] at hcomm
  rw [← hcomm]
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫_ℝ * z i) =
      fun z ↦ ∑ j : Fin d, v j * (z j * z i) := by
    ext z
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm, mul_left_comm]
  rw [hrew, integral_finsetSum _ (fun j _ ↦ (integrable_coord_mul_stdGaussian j i).const_mul (v j))]
  simp_rw [integral_const_mul, integral_coord_mul_stdGaussian]
  simp

/-- Quadratic-form Stein / Isserlis identity under `stdGaussian (EuclideanSpace ℝ (Fin d))`:
`E[(zᵀ A z) (z zᵀ - I)ᵢⱼ] = Aᵢⱼ + Aⱼᵢ`. -/
theorem integral_quadForm_mul_gaussianHessKernel_stdGaussian {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      (∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q) * gaussianHessKernel z i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = A i j + A j i := by
  have hterm_int : ∀ p q : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        A p q * (z p * z q * z i * z j - (if i = j then 1 else 0) * (z p * z q)))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun p q ↦
    ((integrable_coord_mul_four_stdGaussian p q i j).sub
      ((integrable_coord_mul_stdGaussian p q).const_mul _)).const_mul (A p q)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
      (∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q) * gaussianHessKernel z i j) =
      fun z ↦ ∑ p : Fin d, ∑ q : Fin d,
        A p q * (z p * z q * z i * z j - (if i = j then 1 else 0) * (z p * z q)) := by
    ext z
    simp_rw [Finset.sum_mul, gaussianHessKernel_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrew, integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hterm_int p q)]
  have hinner : ∀ p : Fin d,
      (∫ z : EuclideanSpace ℝ (Fin d), ∑ q : Fin d,
        A p q * (z p * z q * z i * z j - (if i = j then 1 else 0) * (z p * z q))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ q : Fin d, A p q *
        ((if p = i then (1 : ℝ) else 0) * (if q = j then 1 else 0) +
         (if p = j then 1 else 0) * (if q = i then 1 else 0)) := by
    intro p
    rw [integral_finsetSum _ fun q _ ↦ hterm_int p q]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (integrable_coord_mul_four_stdGaussian p q i j)
        ((integrable_coord_mul_stdGaussian p q).const_mul _),
      integral_const_mul, integral_coord_mul_four_stdGaussian p q i j,
      integral_coord_mul_stdGaussian p q]
    ring
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ p : Fin d, ∑ q : Fin d,
      A p q * ((if p = i then (1 : ℝ) else 0) * (if q = j then 1 else 0)) = A i j := by
    simp [mul_ite]
  have hs2 : ∑ p : Fin d, ∑ q : Fin d,
      A p q * ((if p = j then (1 : ℝ) else 0) * (if q = i then 1 else 0)) = A j i := by
    simp [mul_ite]
  rw [hs1, hs2]

/-- Symmetric quadratic-form Stein / Isserlis identity under
`stdGaussian (EuclideanSpace ℝ (Fin d))`: if `A.IsSymm`, then
`E[(zᵀ A z) (z zᵀ - I)ᵢⱼ] = 2 * Aᵢⱼ`. -/
theorem integral_quadForm_mul_gaussianHessKernel_stdGaussian_of_isSymm {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      (∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q) * gaussianHessKernel z i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 * A i j := by
  rw [integral_quadForm_mul_gaussianHessKernel_stdGaussian A i j, hA.apply j i, two_mul]

/-- The expected squared Frobenius norm of `gaussianHessKernel z` under
`stdGaussian (EuclideanSpace ℝ (Fin d))` equals `d ^ 2 + d`. -/
theorem integral_sum_sq_gaussianHessKernel_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, ∑ j : Fin d, (gaussianHessKernel z i j) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) ^ 2 + (d : ℝ) := by
  simp_rw [sum_sq_gaussianHessKernel]
  have h4 := integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 4
  have h2 := integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 2
  have h42 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4 - 2 * ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := h4.sub (h2.const_mul 2)
  rw [integral_add h42 (integrable_const _),
    integral_sub h4 (h2.const_mul 2), integral_const_mul,
    integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian,
    integral_const, probReal_univ, one_smul, finrank_euclideanSpace_fin]
  ring

end MomentsAndIsserlis

/-! ### 3. Mean Equivalence of One-Point and Multi-Point Estimators -/

section MeanEquivalence

/-- The centered one-point gradient estimator `gaussianOnePointEst` and the uncentered one-point
gradient estimator `gaussianRawOnePointGradEst` have identical expectations under `stdGaussian`. -/
theorem integral_gaussianOnePointEst_eq_rawOnePoint {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x + ε • z) • z)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianOnePointEst f ε x z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianRawOnePointGradEst f ε x z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianOnePointEst f ε x z) =
      fun z ↦ ε⁻¹ • (f (x + ε • z) • z - f x • z) := by
    ext z
    rw [gaussianOnePointEst_apply, sub_smul]
  have hraw : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianRawOnePointGradEst f ε x z) =
      fun z ↦ ε⁻¹ • (f (x + ε • z) • z) := by
    ext z
    rw [gaussianRawOnePointGradEst_apply, mul_smul]
  have hid : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f x • z)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).smul (f x)
  rw [hrew, hraw, integral_smul, integral_smul, integral_sub hf hid, integral_smul,
    integral_id_stdGaussian, smul_zero, sub_zero]

/-- The symmetric two-point gradient estimator `gaussianTwoPointEst` and the uncentered one-point
gradient estimator `gaussianRawOnePointGradEst` have identical expectations under `stdGaussian`. -/
theorem integral_gaussianTwoPointEst_eq_rawOnePoint {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x + ε • z) • z)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianTwoPointEst f ε x z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianRawOnePointGradEst f ε x z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [gaussianTwoPointEst_apply, gaussianRawOnePointGradEst_apply]
  · have hneg_int :
        ∫ z : EuclideanSpace ℝ (Fin d), f (x - ε • z) • z
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        -∫ z : EuclideanSpace ℝ (Fin d), f (x + ε • z) • z
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [← integral_neg_stdGaussian_euclidean (fun z ↦ f (x - ε • z) • z)]
      simp only [smul_neg, sub_neg_eq_add, integral_neg]
    have hminus : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x - ε • z) • z)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have h := (integrable_comp_neg_stdGaussian_euclidean hf).neg
      refine h.congr (Eventually.of_forall fun z ↦ ?_)
      simp [sub_eq_add_neg, smul_neg]
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianTwoPointEst f ε x z) =
        fun z ↦ (2 * ε)⁻¹ • (f (x + ε • z) • z - f (x - ε • z) • z) := by
      ext z
      rw [gaussianTwoPointEst_apply, sub_smul]
    have hraw : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianRawOnePointGradEst f ε x z) =
        fun z ↦ ε⁻¹ • (f (x + ε • z) • z) := by
      ext z
      rw [gaussianRawOnePointGradEst_apply, mul_smul]
    rw [hrew, hraw, integral_smul, integral_smul, integral_sub hf hminus, hneg_int, sub_neg_eq_add,
      ← two_smul ℝ, smul_smul]
    congr 1
    field_simp [hε]

/-- Entrywise mean equivalence between the symmetric three-point Hessian estimator
`gaussianThreePointHessEst` and the one-point Hessian estimator `gaussianOnePointHessEst`
under `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integral_gaussianThreePointHessEst_eq_onePoint {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {i j : Fin d}
    (hf : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x + ε • z) * gaussianHessKernel z i j)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianThreePointHessEst f ε x z i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianOnePointHessEst f ε x z i j
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [gaussianThreePointHessEst_apply, gaussianOnePointHessEst_apply]
  · have hneg_int :
        ∫ z : EuclideanSpace ℝ (Fin d), f (x - ε • z) * gaussianHessKernel z i j
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫ z : EuclideanSpace ℝ (Fin d), f (x + ε • z) * gaussianHessKernel z i j
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [← integral_neg_stdGaussian_euclidean (fun z ↦ f (x - ε • z) * gaussianHessKernel z i j)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [smul_neg, sub_neg_eq_add, gaussianHessKernel_neg]
    have hminus : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x - ε • z) * gaussianHessKernel z i j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine (integrable_comp_neg_stdGaussian_euclidean hf).congr (Eventually.of_forall fun z ↦ ?_)
      simp [sub_eq_add_neg, smul_neg]
    have hmid : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (2 * f x) * gaussianHessKernel z i j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      (integrable_gaussianHessKernel_apply_stdGaussian i j).const_mul (2 * f x)
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianThreePointHessEst f ε x z i j) =
        fun z ↦ (2 * ε ^ 2)⁻¹ *
          ((f (x + ε • z) * gaussianHessKernel z i j - (2 * f x) * gaussianHessKernel z i j) +
            f (x - ε • z) * gaussianHessKernel z i j) := by
      ext z
      rw [gaussianThreePointHessEst_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hone : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianOnePointHessEst f ε x z i j) =
        fun z ↦ (ε ^ 2)⁻¹ * (f (x + ε • z) * gaussianHessKernel z i j) := by
      ext z
      rw [gaussianOnePointHessEst_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hfm : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          f (x + ε • z) * gaussianHessKernel z i j - (2 * f x) * gaussianHessKernel z i j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := hf.sub hmid
    rw [hrew, hone, integral_const_mul, integral_const_mul, integral_add hfm hminus,
      integral_sub hf hmid, integral_const_mul, integral_gaussianHessKernel_apply_stdGaussian i j,
      mul_zero, sub_zero, hneg_int]
    field_simp [hε]
    ring

end MeanEquivalence

/-! ### 4. Quadratic Unbiasedness Witnesses -/

section QuadraticWitness

/-- Exact unbiasedness of `gaussianThreePointHessEst` on any symmetric quadratic function
`y ↦ (1 / 2) * ∑ p, ∑ q, A p q * y p * y q` for any nonzero smoothing scale `ε ≠ 0`. -/
theorem integral_gaussianThreePointHessEst_quadratic {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      gaussianThreePointHessEst
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ∑ p, ∑ q, A p q * y p * y q)
        ε x z i j ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = A i j := by
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
      gaussianThreePointHessEst
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ∑ p, ∑ q, A p q * y p * y q)
        ε x z i j) =
      fun z ↦ (1 / 2 : ℝ) *
        ((∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q) * gaussianHessKernel z i j) := by
    ext z
    rw [gaussianThreePointHessEst_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiff :
        (1 / 2 : ℝ) * (∑ p : Fin d, ∑ q : Fin d, A p q * (x + ε • z) p * (x + ε • z) q) -
          2 * ((1 / 2 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, A p q * x p * x q) +
          (1 / 2 : ℝ) * (∑ p : Fin d, ∑ q : Fin d, A p q * (x - ε • z) p * (x - ε • z) q) =
        ε ^ 2 * ∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q := by
      have hterm : ∀ p q : Fin d,
          (1 / 2 : ℝ) * (A p q * (x + ε • z) p * (x + ε • z) q) -
            A p q * x p * x q +
            (1 / 2 : ℝ) * (A p q * (x - ε • z) p * (x - ε • z) q) =
          ε ^ 2 * (A p q * z p * z q) := fun p q ↦ by
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      calc (1 / 2 : ℝ) * (∑ p, ∑ q, A p q * (x + ε • z) p * (x + ε • z) q) -
              2 * ((1 / 2 : ℝ) * ∑ p, ∑ q, A p q * x p * x q) +
              (1 / 2 : ℝ) * (∑ p, ∑ q, A p q * (x - ε • z) p * (x - ε • z) q)
          = ∑ p : Fin d, ∑ q : Fin d,
              ((1 / 2 : ℝ) * (A p q * (x + ε • z) p * (x + ε • z) q) -
                A p q * x p * x q +
                (1 / 2 : ℝ) * (A p q * (x - ε • z) p * (x - ε • z) q)) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ p : Fin d, ∑ q : Fin d, ε ^ 2 * (A p q * z p * z q) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm p q
        _ = ε ^ 2 * ∑ p : Fin d, ∑ q : Fin d, A p q * z p * z q := by
            simp_rw [← Finset.mul_sum]
    rw [hdiff]
    field_simp [hε]
  rw [hrew, integral_const_mul,
    integral_quadForm_mul_gaussianHessKernel_stdGaussian_of_isSymm hA i j]
  ring

/-- Exact unbiasedness of `gaussianOnePointHessEst` on any symmetric quadratic function
`y ↦ (1 / 2) * ∑ p, ∑ q, A p q * y p * y q` for any nonzero smoothing scale `ε ≠ 0`. -/
theorem integral_gaussianOnePointHessEst_quadratic {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      gaussianOnePointHessEst
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ∑ p, ∑ q, A p q * y p * y q)
        ε x z i j ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = A i j := by
  have hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((1 / 2 : ℝ) * ∑ p, ∑ q, A p q * (x + ε • z) p * (x + ε • z) q) *
          gaussianHessKernel z i j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ((1 / 2 : ℝ) * ∑ p, ∑ q, A p q * (x + ε • z) p * (x + ε • z) q) *
          gaussianHessKernel z i j) =
        fun z ↦ ∑ p : Fin d, ∑ q : Fin d,
          ((1 / 2 : ℝ) * A p q * (x p * x q) * gaussianHessKernel z i j +
           ((1 / 2 : ℝ) * A p q * (x p * ε) * (z q * gaussianHessKernel z i j) +
           ((1 / 2 : ℝ) * A p q * (ε * x q) * (z p * gaussianHessKernel z i j) +
            (1 / 2 : ℝ) * A p q * ε ^ 2 * (z p * z q * gaussianHessKernel z i j)))) := by
      ext z
      simp_rw [Finset.mul_sum, Finset.sum_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hrew]
    refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
    have hk : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianHessKernel z i j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integrable_gaussianHessKernel_apply_stdGaussian i j
    have hzk : ∀ r : Fin d,
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z r * gaussianHessKernel z i j)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun r ↦ by
      have h : (fun z : EuclideanSpace ℝ (Fin d) ↦ z r * gaussianHessKernel z i j) =
          fun z ↦ z r * z i * z j - (if i = j then 1 else 0) * z r := by
        ext z; rw [gaussianHessKernel_apply]; ring
      rw [h]
      exact (integrable_coord_mul_three_stdGaussian r i j).sub
        ((integrable_coord_stdGaussian r).const_mul _)
    have hzzk : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ z p * z q * gaussianHessKernel z i j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have h : (fun z : EuclideanSpace ℝ (Fin d) ↦ z p * z q * gaussianHessKernel z i j) =
          fun z ↦ z p * z q * z i * z j - (if i = j then 1 else 0) * (z p * z q) := by
        ext z; rw [gaussianHessKernel_apply]; ring
      rw [h]
      exact (integrable_coord_mul_four_stdGaussian p q i j).sub
        ((integrable_coord_mul_stdGaussian p q).const_mul _)
    exact (hk.const_mul _).fun_add
      (((hzk q).const_mul _).fun_add (((hzk p).const_mul _).fun_add (hzzk.const_mul _)))
  rw [← integral_gaussianThreePointHessEst_eq_onePoint hint]
  exact integral_gaussianThreePointHessEst_quadratic hA hε x i j

end QuadraticWitness

end NonsmoothOptimization
