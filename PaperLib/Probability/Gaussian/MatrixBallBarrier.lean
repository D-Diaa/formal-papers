/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Matrix Small-Ball Barrier Densities and Fisher Information

Reusable theory (under standard Lean axioms) for the matrix small-ball barrier density and its
Fisher information matrix:

1. **Matrix small-ball barrier potential and normalized density**:
   `PaperLib.ProbabilityTheory.matrixBarrierPotential`,
   `PaperLib.ProbabilityTheory.unnormMatrixBarrierDensity`,
   `PaperLib.ProbabilityTheory.matrixBarrierDensity`, positive definiteness of `I - H^2` and
   determinant/trace bounds for symmetric contractions `‖H‖_op < 1`, Gaussian tail domination,
   integrability, strict positivity of the partition integral, and exact identification with the
   centered Gaussian `N(0, t^2 I_r)` when `B = 0`.
2. **Fisher information matrix and centered Gaussian calculation**:
   `PaperLib.ProbabilityTheory.densityFisherInfoMatrix` and exact calculation `t⁻¹ ^ 2 • 1` at
   `B = 0`.

## Main definitions

* `PaperLib.ProbabilityTheory.matrixBarrierPotential`,
  `PaperLib.ProbabilityTheory.unnormMatrixBarrierDensity`,
  `PaperLib.ProbabilityTheory.matrixBarrierDensity`: log-determinant spectral barrier potential,
  unnormalized barrier weight, and normalized probability density.
* `PaperLib.ProbabilityTheory.densityFisherInfoMatrix`: Fisher information matrix of a multivariate
  density on `EuclideanSpace ℝ (Fin r)`.

## Main results

* `PaperLib.ProbabilityTheory.posDef_one_sub_mul_self`,
  `PaperLib.ProbabilityTheory.det_one_sub_mul_self_pos`,
  `PaperLib.ProbabilityTheory.det_one_sub_mul_self_le_one`,
  `PaperLib.ProbabilityTheory.matrixBarrierPotential_nonneg`,
  `PaperLib.ProbabilityTheory.trace_sq_le_card`: spectral positivity, determinant, barrier, and
  trace bounds for symmetric contractions.
* `PaperLib.ProbabilityTheory.unnormMatrixBarrierDensity_le_exp_mul_gaussian`,
  `PaperLib.ProbabilityTheory.integrable_exp_neg_norm_sq_div`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_norm_sq_div`,
  `PaperLib.ProbabilityTheory.integrable_unnormMatrixBarrierDensity`,
  `PaperLib.ProbabilityTheory.integral_unnormMatrixBarrierDensity_pos`,
  `PaperLib.ProbabilityTheory.integrable_matrixBarrierDensity`,
  `PaperLib.ProbabilityTheory.integral_matrixBarrierDensity`: Gaussian tail domination,
  integrability, partition positivity, and unit mass.
* `PaperLib.ProbabilityTheory.matrixBarrierDensity_zero`,
  `PaperLib.ProbabilityTheory.contDiff_matrixBarrierDensity_zero`,
  `PaperLib.ProbabilityTheory.integrable_fderiv_matrixBarrierDensity_zero`,
  `PaperLib.ProbabilityTheory.integrableOn_fisher_matrixBarrierDensity_zero`,
  `PaperLib.ProbabilityTheory.densityFisherInfoMatrix_matrixBarrierDensity_zero`: centered
  Gaussian identification, `C^2` regularity, and exact Fisher matrix at `B = 0`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021], 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  doi:10.1007/978-3-642-20212-4.

## Tags

Gaussian measure, matrix barrier, Fisher information
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory _root_.ProbabilityTheory Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Barrier Potential, Unnormalized Weight, and Normalized Density -/

section BarrierDensity

/-- The log-determinant barrier potential `Φ(H) = -log det (I - H^2)` for a square real matrix
`H`. -/
def matrixBarrierPotential {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -Real.log (1 - H * H).det

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.matrixBarrierPotential`. -/
lemma matrixBarrierPotential_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    matrixBarrierPotential H = -Real.log (1 - H * H).det := by
  rfl

@[simp, grind =]
lemma matrixBarrierPotential_zero (d : ℕ) :
    matrixBarrierPotential (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [matrixBarrierPotential_def]

/-- Unnormalized barrier density for a symmetric linear combination `H(x) = ∑ i, x_i B_i` on
`EuclideanSpace ℝ (Fin r)` at scale `t`. Supported on `{x | ‖H(x)‖_op < 1}`. -/
def unnormMatrixBarrierDensity (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  if ‖(∑ i, x i • B i).toEuclideanLin.toContinuousLinearMap‖ < 1 then
    Real.exp
      (-‖x‖ ^ 2 / (2 * t ^ 2) - 32 * matrixBarrierPotential (∑ i, x i • B i) +
        28 * ((∑ i, x i • B i) ^ 2).trace)
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.unnormMatrixBarrierDensity`. -/
lemma unnormMatrixBarrierDensity_def (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    unnormMatrixBarrierDensity r d t B = fun x ↦
      if ‖(∑ i, x i • B i).toEuclideanLin.toContinuousLinearMap‖ < 1 then
        Real.exp
          (-‖x‖ ^ 2 / (2 * t ^ 2) - 32 * matrixBarrierPotential (∑ i, x i • B i) +
            28 * ((∑ i, x i • B i) ^ 2).trace)
      else 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.unnormMatrixBarrierDensity`. -/
lemma unnormMatrixBarrierDensity_apply (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    unnormMatrixBarrierDensity r d t B x =
      if ‖(∑ i, x i • B i).toEuclideanLin.toContinuousLinearMap‖ < 1 then
        Real.exp
          (-‖x‖ ^ 2 / (2 * t ^ 2) - 32 * matrixBarrierPotential (∑ i, x i • B i) +
            28 * ((∑ i, x i • B i) ^ 2).trace)
      else 0 := by
  rfl

/-- Normalized matrix barrier probability density on `EuclideanSpace ℝ (Fin r)`. -/
def matrixBarrierDensity (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  unnormMatrixBarrierDensity r d t B x / ∫ y, unnormMatrixBarrierDensity r d t B y

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.matrixBarrierDensity`. -/
lemma matrixBarrierDensity_def (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    matrixBarrierDensity r d t B = fun x ↦
      unnormMatrixBarrierDensity r d t B x / ∫ y, unnormMatrixBarrierDensity r d t B y := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.matrixBarrierDensity`. -/
lemma matrixBarrierDensity_apply (r d : ℕ) (t : ℝ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    matrixBarrierDensity r d t B x =
      unnormMatrixBarrierDensity r d t B x / ∫ y, unnormMatrixBarrierDensity r d t B y := by
  rfl

lemma unnormMatrixBarrierDensity_nonneg (r d : ℕ) (t : ℝ)
    (B : Fin r → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    0 ≤ unnormMatrixBarrierDensity r d t B x := by
  rw [unnormMatrixBarrierDensity_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma matrixBarrierDensity_nonneg (r d : ℕ) (t : ℝ)
    (B : Fin r → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    0 ≤ matrixBarrierDensity r d t B x := by
  rw [matrixBarrierDensity_apply]
  exact div_nonneg (unnormMatrixBarrierDensity_nonneg r d t B x)
    (integral_nonneg (unnormMatrixBarrierDensity_nonneg r d t B))

private lemma abs_eigenvalue_lt_one {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) (j : Fin d) :
    |hH.eigenvalues j| < 1 := by
  have heig := hH.toEuclideanLin_eigenvectorBasis j
  have hunit : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have h1 : |hH.eigenvalues j| =
      ‖H.toEuclideanLin.toContinuousLinearMap (hH.eigenvectorBasis j)‖ := by
    change |hH.eigenvalues j| = ‖H.toEuclideanLin (hH.eigenvectorBasis j)‖
    rw [heig, norm_smul, Real.norm_eq_abs, hunit, mul_one]
    simp
  rw [h1]
  have hle := H.toEuclideanLin.toContinuousLinearMap.le_opNorm (hH.eigenvectorBasis j)
  rw [hunit, mul_one] at hle
  exact hle.trans_lt hnorm

private lemma one_sub_mul_self_eq_conj_diagonal {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hHer : H.IsHermitian) :
    1 - H * H = Unitary.conjStarAlgAut ℝ _ hHer.eigenvectorUnitary
      (diagonal fun j ↦ 1 - (hHer.eigenvalues j) ^ 2) := by
  have hd : (diagonal fun j ↦ 1 - (hHer.eigenvalues j) ^ 2) =
      1 - diagonal hHer.eigenvalues * diagonal hHer.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sq]
  have hspec : H = Unitary.conjStarAlgAut ℝ _ hHer.eigenvectorUnitary
      (diagonal hHer.eigenvalues) := by
    simpa using hHer.spectral_theorem
  rw [hd, map_sub, map_one, map_mul, ← hspec]

/-- If `H` is real symmetric with Euclidean operator norm strictly less than `1`, then `I - H^2`
is positive definite. -/
theorem posDef_one_sub_mul_self {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    (1 - H * H).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hHer : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [one_sub_mul_self_eq_conj_diagonal hHer, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
  intro j
  have hj := abs_lt.mp (abs_eigenvalue_lt_one hHer hnorm j)
  nlinarith

/-- For symmetric `H` with `‖H‖_op < 1`, `(I - H^2).det > 0`. -/
theorem det_one_sub_mul_self_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    0 < (1 - H * H).det :=
  (posDef_one_sub_mul_self hH hnorm).det_pos

/-- For symmetric `H` with `‖H‖_op < 1`, `(I - H^2).det ≤ 1`. -/
theorem det_one_sub_mul_self_le_one {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    (1 - H * H).det ≤ 1 := by
  have hHer : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [one_sub_mul_self_eq_conj_diagonal hHer, Unitary.conjStarAlgAut_apply,
    det_mul, det_mul, mul_right_comm, ← det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self,
    det_one, one_mul, det_diagonal]
  refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have hj := abs_lt.mp (abs_eigenvalue_lt_one hHer hnorm j)
    nlinarith
  · linarith [sq_nonneg (hHer.eigenvalues j)]

/-- On symmetric contractions `‖H‖_op < 1`, the barrier potential `matrixBarrierPotential H` is
nonnegative. -/
theorem matrixBarrierPotential_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    0 ≤ matrixBarrierPotential H := by
  rw [matrixBarrierPotential_def, neg_nonneg]
  exact Real.log_nonpos (det_one_sub_mul_self_pos hH hnorm).le
    (det_one_sub_mul_self_le_one hH hnorm)

/-- On symmetric contractions `‖H‖_op < 1`, `(H ^ 2).trace ≤ d`. -/
theorem trace_sq_le_card {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (hnorm : ‖H.toEuclideanLin.toContinuousLinearMap‖ < 1) :
    (H ^ 2).trace ≤ (d : ℝ) := by
  have hHer : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [hHer.trace_pow_eq_sum_eigenvalues_pow 2]
  have hle : ∑ j : Fin d, (hHer.eigenvalues j) ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := abs_lt.mp (abs_eigenvalue_lt_one hHer hnorm j)
    nlinarith
  simpa using hle

private lemma isSymm_sum_smul {r d : ℕ} {B : Fin r → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).IsSymm) (x : EuclideanSpace ℝ (Fin r)) :
    (∑ i, x i • B i).IsSymm := by
  rw [Matrix.IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_smul, (hB i).eq]

/-- Pointwise Gaussian domination of `unnormMatrixBarrierDensity` for symmetric coefficient
matrices `B_i`. -/
theorem unnormMatrixBarrierDensity_le_exp_mul_gaussian (r d : ℕ) (t : ℝ)
    {B : Fin r → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsSymm)
    (x : EuclideanSpace ℝ (Fin r)) :
    unnormMatrixBarrierDensity r d t B x ≤
      Real.exp (28 * (d : ℝ)) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)) := by
  rw [unnormMatrixBarrierDensity_apply]
  split_ifs with hnorm
  · let H : Matrix (Fin d) (Fin d) ℝ := ∑ i, x i • B i
    have hH : H.IsSymm := isSymm_sum_smul hB x
    have hpot : 0 ≤ matrixBarrierPotential H := matrixBarrierPotential_nonneg hH hnorm
    have htr : (H ^ 2).trace ≤ (d : ℝ) := trace_sq_le_card hH hnorm
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · positivity

private lemma continuous_sum_smul_matrix (r d : ℕ) (B : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦ ∑ i, x i • B i) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).smul continuous_const

private lemma linearMap_sum_matrix_continuous (r d : ℕ)
    (B : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦
      (∑ i, x i • B i).toEuclideanLin.toContinuousLinearMap) := by
  let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ (∑ i, x i • B i).toEuclideanLin.toContinuousLinearMap
      map_add' := fun x y ↦ by
        ext v i
        simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c x ↦ by
        ext v i
        simp [smul_smul, Finset.smul_sum, map_smul] }
  exact L.continuous_of_finiteDimensional

private lemma measurable_unnormMatrixBarrierDensity (r d : ℕ) (t : ℝ)
    (B : Fin r → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (unnormMatrixBarrierDensity r d t B) := by
  let f : EuclideanSpace ℝ (Fin r) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ ∑ i, x i • B i
  have hf_cont : Continuous f := continuous_sum_smul_matrix r d B
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦
      ‖(f x).toEuclideanLin.toContinuousLinearMap‖) :=
    (linearMap_sum_matrix_continuous r d B).norm
  have hs : MeasurableSet
      {x : EuclideanSpace ℝ (Fin r) | ‖(f x).toEuclideanLin.toContinuousLinearMap‖ < 1} :=
    (isOpen_lt hnorm_cont continuous_const).measurableSet
  refine Measurable.ite hs ?_ measurable_const
  refine Measurable.exp ?_
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin r) ↦ -‖x‖ ^ 2 / (2 * t ^ 2)) := by
    fun_prop
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin r) ↦
      32 * matrixBarrierPotential (f x)) := by
    have hdet : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦ (1 - f x * f x).det) :=
      (continuous_const.sub (hf_cont.mul hf_cont)).matrix_det
    exact measurable_const.mul hdet.measurable.log.neg
  have h3 : Measurable (fun x : EuclideanSpace ℝ (Fin r) ↦ 28 * ((f x) ^ 2).trace) := by
    have htr : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦ ((f x) ^ 2).trace) :=
      (hf_cont.pow 2).matrix_trace
    exact measurable_const.mul htr.measurable
  exact (h1.sub h2).add h3

private lemma measurableEquiv_toLp_symm_apply (r : ℕ) (x : EuclideanSpace ℝ (Fin r))
    (i : Fin r) :
    (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm x i = x i := rfl

private lemma exp_neg_norm_sq_div_eq_prod (r : ℕ) (t : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin r) ↦ Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2))) =
      (fun y : Fin r → ℝ ↦ ∏ i : Fin r, Real.exp (-(y i) ^ 2 / (2 * t ^ 2))) ∘
        (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm := by
  ext x
  simp only [Function.comp_apply, ← Real.exp_sum]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_neg_distrib, ← Finset.sum_div,
    measurableEquiv_toLp_symm_apply]

private lemma gaussian_scale_factor_integral {t : ℝ} (ht : 0 < t) :
    ∫ u : ℝ, Real.exp (-(u ^ 2) / (2 * t ^ 2)) = Real.sqrt (2 * Real.pi) * t := by
  have heq : (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * t ^ 2))) =
      fun u : ℝ ↦ Real.exp (-(1 / (2 * t ^ 2)) * u ^ 2) := by
    ext u; congr 1; ring
  rw [heq, integral_gaussian]
  have hpi : Real.pi / (1 / (2 * t ^ 2)) = 2 * Real.pi * t ^ 2 := by
    field_simp
  rw [hpi, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

/-- Integrability of `x ↦ exp (-‖x‖^2 / (2 t^2))` on `EuclideanSpace ℝ (Fin r)` for `t > 0`. -/
theorem integrable_exp_neg_norm_sq_div (r : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦ Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2))) := by
  have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)
  rw [exp_neg_norm_sq_div_eq_prod r t]
  refine he.integrable_comp_of_integrable ?_
  have h1d : ∀ _i : Fin r, Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * t ^ 2))) :=
    fun _ ↦ by
      have hb : (0 : ℝ) < 1 / (2 * t ^ 2) := by positivity
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_div] using
        integrable_exp_neg_mul_sq hb
  exact Integrable.fintype_prod h1d

/-- Exact value `∫ exp (-‖x‖^2 / (2 t^2)) = (√(2π) t)^r` on `EuclideanSpace ℝ (Fin r)`. -/
theorem integral_exp_neg_norm_sq_div (r : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin r), Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)) =
      (Real.sqrt (2 * Real.pi) * t) ^ r := by
  have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)
  let g : (Fin r → ℝ) → ℝ := fun y ↦ ∏ i : Fin r, Real.exp (-(y i) ^ 2 / (2 * t ^ 2))
  rw [exp_neg_norm_sq_div_eq_prod r t]
  change ∫ x, g ((MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm x) = _
  rw [he.integral_comp' g]
  have hpi : (volume : Measure (Fin r → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  rw [hpi, integral_fintype_prod_eq_prod (f := fun _ u ↦ Real.exp (-(u ^ 2) / (2 * t ^ 2)))]
  simp only [gaussian_scale_factor_integral ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- For `t > 0` and symmetric `B_i`, `unnormMatrixBarrierDensity r d t B` is Lebesgue integrable. -/
@[fun_prop]
theorem integrable_unnormMatrixBarrierDensity (r d : ℕ) {t : ℝ} (ht : 0 < t)
    {B : Fin r → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsSymm) :
    Integrable (unnormMatrixBarrierDensity r d t B) := by
  refine Integrable.mono'
    ((integrable_exp_neg_norm_sq_div r ht).const_mul (Real.exp (28 * (d : ℝ))))
    (measurable_unnormMatrixBarrierDensity r d t B).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (unnormMatrixBarrierDensity_nonneg r d t B x)]
  exact unnormMatrixBarrierDensity_le_exp_mul_gaussian r d t hB x

/-- For `t > 0` and symmetric `B_i`, the normalizing integral of `unnormMatrixBarrierDensity` is
strictly positive. -/
theorem integral_unnormMatrixBarrierDensity_pos (r d : ℕ) {t : ℝ} (ht : 0 < t)
    {B : Fin r → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsSymm) :
    0 < ∫ x, unnormMatrixBarrierDensity r d t B x := by
  let f : EuclideanSpace ℝ (Fin r) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ ∑ i, x i • B i
  have hf_cont : Continuous f := continuous_sum_smul_matrix r d B
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦
      ‖(f x).toEuclideanLin.toContinuousLinearMap‖) :=
    (linearMap_sum_matrix_continuous r d B).norm
  let U : Set (EuclideanSpace ℝ (Fin r)) :=
    {x | ‖(f x).toEuclideanLin.toContinuousLinearMap‖ < 1}
  have hU_open : IsOpen U := isOpen_lt hnorm_cont continuous_const
  have h0U : (0 : EuclideanSpace ℝ (Fin r)) ∈ U := by
    have h0f : f 0 = 0 := by simp [f]
    simp [U, h0f]
  have hcont_on : ContinuousOn (unnormMatrixBarrierDensity r d t B) U := by
    have hdet_cont : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦ (1 - f x * f x).det) :=
      (continuous_const.sub (hf_cont.mul hf_cont)).matrix_det
    have htr_cont : Continuous (fun x : EuclideanSpace ℝ (Fin r) ↦ ((f x) ^ 2).trace) :=
      (hf_cont.pow 2).matrix_trace
    have hdet_pos : ∀ x ∈ U, (1 - f x * f x).det ≠ 0 := fun x hx ↦
      (det_one_sub_mul_self_pos (isSymm_sum_smul hB x) hx).ne'
    have hpot_cont : ContinuousOn (fun x ↦ matrixBarrierPotential (f x)) U :=
      ContinuousOn.neg (ContinuousOn.log hdet_cont.continuousOn hdet_pos)
    have hexp_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin r) ↦
        Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2) - 32 * matrixBarrierPotential (f x) +
          28 * ((f x) ^ 2).trace)) U :=
      Real.continuous_exp.comp_continuousOn
        ((((continuous_norm.pow 2).neg.div_const (2 * t ^ 2)).continuousOn.sub
          (continuousOn_const.mul hpot_cont)).add (continuousOn_const.mul htr_cont.continuousOn))
    refine hexp_cont.congr fun x hx ↦ ?_
    rw [unnormMatrixBarrierDensity_apply]
    split_ifs with h
    · rfl
    · exact absurd hx h
  obtain ⟨δ, hδ_pos, _hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hcont0 : ContinuousAt (unnormMatrixBarrierDensity r d t B) 0 :=
    hcont_on.continuousAt (hU_open.mem_nhds h0U)
  have hval0 : unnormMatrixBarrierDensity r d t B 0 = 1 := by
    rw [unnormMatrixBarrierDensity_apply]
    have h0norm :
        ‖(∑ i, (0 : EuclideanSpace ℝ (Fin r)) i • B i).toEuclideanLin.toContinuousLinearMap‖ < 1 :=
      by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0norm h]
    simp
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
  let ρ := min δ ε
  have hρ_pos : 0 < ρ := lt_min hδ_pos hε_pos
  have hball_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ,
      1 / 2 ≤ unnormMatrixBarrierDensity r d t B x := fun x hx ↦ by
    have hxε : dist x 0 < ε := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hd := hε hxε
    rw [hval0, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ) := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top.ne)
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hρ_pos)).ne'
  have hint_ball : IntegrableOn (unnormMatrixBarrierDensity r d t B) (Metric.ball 0 ρ) :=
    (integrable_unnormMatrixBarrierDensity r d ht hB).integrableOn
  have hset_le : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ,
        unnormMatrixBarrierDensity r d t B x := by
    calc (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ)
        = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ, (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ,
            unnormMatrixBarrierDensity r d t B x :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            hint_ball measurableSet_ball hball_pos
  have hle_univ : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) ρ,
        unnormMatrixBarrierDensity r d t B x ≤
      ∫ x, unnormMatrixBarrierDensity r d t B x :=
    setIntegral_le_integral (integrable_unnormMatrixBarrierDensity r d ht hB)
      (.of_forall (unnormMatrixBarrierDensity_nonneg r d t B))
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hvol_pos]

/-- For `t > 0` and symmetric `B_i`, `matrixBarrierDensity r d t B` is integrable. -/
@[fun_prop]
theorem integrable_matrixBarrierDensity (r d : ℕ) {t : ℝ} (ht : 0 < t)
    {B : Fin r → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsSymm) :
    Integrable (matrixBarrierDensity r d t B) := by
  rw [matrixBarrierDensity_def]
  exact (integrable_unnormMatrixBarrierDensity r d ht hB).div_const _

/-- For `t > 0` and symmetric `B_i`, `matrixBarrierDensity r d t B` integrates to `1`. -/
theorem integral_matrixBarrierDensity (r d : ℕ) {t : ℝ} (ht : 0 < t)
    {B : Fin r → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).IsSymm) :
    ∫ x, matrixBarrierDensity r d t B x = 1 := by
  have hpos := integral_unnormMatrixBarrierDensity_pos r d ht hB
  rw [matrixBarrierDensity_def, integral_div]
  exact div_self hpos.ne'

end BarrierDensity

/-! ### Fisher Information Matrix and Centered Gaussian Witness (`B = 0`) -/

section FisherInfoAndGaussian

/-- Canonical Fisher information matrix of a density `p : EuclideanSpace ℝ (Fin r) → ℝ` with
entries `I_{ij}(p) = ∫_{p > 0} (∂_i p(x) ∂_j p(x)) / p(x) dx`. -/
def densityFisherInfoMatrix {r : ℕ} (p : EuclideanSpace ℝ (Fin r) → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in {x | 0 < p x},
      (fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ i) *
        fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ j)) / p x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityFisherInfoMatrix`. -/
lemma densityFisherInfoMatrix_def {r : ℕ} (p : EuclideanSpace ℝ (Fin r) → ℝ) :
    densityFisherInfoMatrix p =
      Matrix.of fun i j ↦
        ∫ x in {x | 0 < p x},
          (fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ i) *
            fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ j)) / p x := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.densityFisherInfoMatrix`. -/
lemma densityFisherInfoMatrix_apply {r : ℕ} (p : EuclideanSpace ℝ (Fin r) → ℝ) (i j : Fin r) :
    densityFisherInfoMatrix p i j =
      ∫ x in {x | 0 < p x},
        (fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ i) *
          fderiv ℝ p x (EuclideanSpace.basisFun (Fin r) ℝ j)) / p x := by
  rfl

/-- When `B = 0` and `t > 0`, `matrixBarrierDensity r d t 0` equals the centered Gaussian
`N(0, t^2 I_r)` Lebesgue density. -/
theorem matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin r)) :
    matrixBarrierDensity r d t 0 x =
      (Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)) := by
  have hunnorm : ∀ y : EuclideanSpace ℝ (Fin r),
      unnormMatrixBarrierDensity r d t 0 y = Real.exp (-‖y‖ ^ 2 / (2 * t ^ 2)) := fun y ↦ by
    rw [unnormMatrixBarrierDensity_apply]
    simp
  rw [matrixBarrierDensity_apply, hunnorm x]
  simp_rw [hunnorm]
  rw [integral_exp_neg_norm_sq_div r ht, div_eq_inv_mul, _root_.zpow_neg, _root_.zpow_natCast]

private lemma contDiff_matrixBarrierDensity_zero_top (r d : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (matrixBarrierDensity r d t 0) := by
  have h : matrixBarrierDensity r d t 0 =
      fun x ↦ (Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)) :=
    funext (matrixBarrierDensity_zero r d ht)
  rw [h]
  have hnorm : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin r) ↦ ‖x‖ ^ 2) :=
    _root_.contDiff_norm_sq ℝ
  exact contDiff_const.mul ((hnorm.neg.div_const (2 * t ^ 2)).exp)

/-- When `B = 0` and `t > 0`, `matrixBarrierDensity r d t 0` is `C^2` smooth. -/
@[fun_prop]
theorem contDiff_matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (matrixBarrierDensity r d t 0) :=
  contDiff_matrixBarrierDensity_zero_top r d ht

private lemma hasFDerivAt_matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin r)) :
    HasFDerivAt (matrixBarrierDensity r d t 0)
      ((-(matrixBarrierDensity r d t 0 x) / t ^ 2) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin r) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin r) ↦ -(‖y‖ ^ 2) / (2 * t ^ 2))
      (-(1 / t ^ 2) • innerSL ℝ x) x := by
    have hnorm : (fun y : EuclideanSpace ℝ (Fin r) ↦ -(‖y‖ ^ 2) / (2 * t ^ 2)) =
        fun y ↦ (-(1 / (2 * t ^ 2))) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [hnorm]
    have hsm := h1.const_mul (-(1 / (2 * t ^ 2)))
    convert hsm using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    ring
  have hexp := h2.exp
  have hmul := hexp.const_mul ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ))
  have hfn : (fun y ↦ (Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) *
      Real.exp (-(‖y‖ ^ 2) / (2 * t ^ 2))) = matrixBarrierDensity r d t 0 := by
    ext y
    exact (matrixBarrierDensity_zero r d ht y).symm
  rw [hfn] at hmul
  convert hmul using 1
  ext v
  rw [matrixBarrierDensity_zero r d ht x]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma fderiv_matrixBarrierDensity_zero_apply_basis (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    fderiv ℝ (matrixBarrierDensity r d t 0) x (EuclideanSpace.basisFun (Fin r) ℝ i) =
      -(x i / t ^ 2) * matrixBarrierDensity r d t 0 x := by
  rw [(hasFDerivAt_matrixBarrierDensity_zero r d ht x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.basisFun_apply]
  have hin : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hin]
  ring

private lemma matrixBarrierDensity_zero_pos (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin r)) :
    0 < matrixBarrierDensity r d t 0 x := by
  rw [matrixBarrierDensity_zero r d ht x]
  positivity

private lemma gaussianPDFReal_zero_sq_eq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    gaussianPDFReal 0 (t ^ 2).toNNReal u =
      (Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(u ^ 2) / (2 * t ^ 2)) := by
  rw [gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ (sq_nonneg t), sub_zero]
  have hsq : Real.sqrt (2 * Real.pi * t ^ 2) = Real.sqrt (2 * Real.pi) * t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  rw [hsq]

private lemma prod_gaussianPDFReal_eq (r : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin r)) :
    ∏ k : Fin r, gaussianPDFReal 0 (t ^ 2).toNNReal
        ((MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm x k) =
      (Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)) := by
  simp_rw [gaussianPDFReal_zero_sq_eq ht, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  have hpow : (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ r = (Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) := by
    rw [inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  rw [hpow]
  congr 2
  rw [EuclideanSpace.norm_sq_eq x]
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_neg_distrib, ← Finset.sum_div,
    measurableEquiv_toLp_symm_apply]

private lemma sq_toNNReal_ne_zero {t : ℝ} (ht : 0 < t) : (t ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (sq_pos_of_pos ht)).ne'

private lemma integrable_gaussianPDFReal_one {t : ℝ} (ht : 0 < t) :
    Integrable (gaussianPDFReal 0 (t ^ 2).toNNReal) := by
  have hmem : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 (t ^ 2).toNNReal) :=
    integrable_const _
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (sq_toNNReal_ne_zero ht)] at hmem
  simpa [smul_eq_mul] using hmem

private lemma integrable_abs_mul_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : ℝ ↦ |u| * gaussianPDFReal 0 (t ^ 2).toNNReal u) := by
  have hmem := TauCeti.Probability.integrable_abs_gaussianReal 0 (t ^ 2).toNNReal
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (sq_toNNReal_ne_zero ht)] at hmem
  simpa [smul_eq_mul, mul_comm] using hmem

private lemma integrable_u_mul_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 (t ^ 2).toNNReal u) := by
  have hmem : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 (t ^ 2).toNNReal) :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (sq_toNNReal_ne_zero ht)] at hmem
  simpa [smul_eq_mul, mul_comm] using hmem

private lemma integrable_sq_mul_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : ℝ ↦ u ^ 2 * gaussianPDFReal 0 (t ^ 2).toNNReal u) := by
  have hmem : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 (t ^ 2).toNNReal) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (sq_toNNReal_ne_zero ht)] at hmem
  simpa [smul_eq_mul, mul_comm] using hmem

private lemma integral_sq_mul_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 (t ^ 2).toNNReal u = t ^ 2 := by
  have h := TauCeti.Probability.integral_sq_gaussianReal 0 (t ^ 2).toNNReal
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (sq_toNNReal_ne_zero ht)] at h
  simpa [Real.coe_toNNReal _ (sq_nonneg t), smul_eq_mul, mul_comm] using h

private lemma integral_u_mul_gaussianPDFReal (t : ℝ) :
    ∫ u : ℝ, u * gaussianPDFReal 0 (t ^ 2).toNNReal u = 0 := by
  have hneg : (fun u : ℝ ↦ (-u) * gaussianPDFReal 0 (t ^ 2).toNNReal (-u)) =
      fun u ↦ -(u * gaussianPDFReal 0 (t ^ 2).toNNReal u) := funext fun u ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg (t ^ 2).toNNReal u]
    ring
  have hself := integral_neg_eq_self
    (f := fun u : ℝ ↦ u * gaussianPDFReal 0 (t ^ 2).toNNReal u) volume
  have heq0 : (∫ u : ℝ, u * gaussianPDFReal 0 (t ^ 2).toNNReal u) =
      -(∫ u : ℝ, u * gaussianPDFReal 0 (t ^ 2).toNNReal u) := by
    calc ∫ u : ℝ, u * gaussianPDFReal 0 (t ^ 2).toNNReal u
        = ∫ u : ℝ, (-u) * gaussianPDFReal 0 (t ^ 2).toNNReal (-u) := hself.symm
      _ = ∫ u : ℝ, -(u * gaussianPDFReal 0 (t ^ 2).toNNReal u) := by simp_rw [hneg]
      _ = -(∫ u : ℝ, u * gaussianPDFReal 0 (t ^ 2).toNNReal u) := integral_neg _
  linarith

private lemma integrable_coord_mul_gaussian (r : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦
      |x i| * ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 (t ^ 2).toNNReal
  let e := (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm
  let F : Fin r → ℝ → ℝ := fun k u ↦ if k = i then |u| * φ u else φ u
  have hcomp : (fun x : EuclideanSpace ℝ (Fin r) ↦
      |x i| * ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) =
      (fun y : Fin r → ℝ ↦ ∏ k : Fin r, F k (y k)) ∘ e := by
    ext x
    rw [← prod_gaussianPDFReal_eq r ht x]
    have hsplit : ∀ k : Fin r, F k (e x k) = (if k = i then |x k| else 1) * φ (e x k) :=
      fun k ↦ by dsimp [F, e]; split_ifs <;> simp [φ]
    change |x.ofLp i| * ∏ k : Fin r, φ (e x k) = ∏ k : Fin r, F k (e x k)
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hcomp]
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin r)).integrable_comp_of_integrable (Integrable.fintype_prod fun k ↦ ?_)
  by_cases hk : k = i
  · simp only [F, hk, ↓reduceIte]
    exact integrable_abs_mul_gaussianPDFReal ht
  · simp only [F, hk, ↓reduceIte]
    exact integrable_gaussianPDFReal_one ht

/-- For `B = 0` and `t > 0`, `fderiv ℝ (matrixBarrierDensity r d t 0)` is integrable. -/
@[fun_prop]
theorem integrable_fderiv_matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ fderiv ℝ (matrixBarrierDensity r d t 0) x) := by
  refine Integrable.mono'
    (g := fun x : EuclideanSpace ℝ (Fin r) ↦
      (∑ i : Fin r, |x i| / t ^ 2) * matrixBarrierDensity r d t 0 x)
    ?_
    ((contDiff_matrixBarrierDensity_zero r d ht).continuous_fderiv
      (by norm_num)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  · have heq : (fun x : EuclideanSpace ℝ (Fin r) ↦
        (∑ i : Fin r, |x i| / t ^ 2) * matrixBarrierDensity r d t 0 x) =
        fun x ↦ ∑ i : Fin r, (t ^ 2)⁻¹ * (|x i| *
          ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) * Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) := by
      ext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matrixBarrierDensity_zero r d ht x, div_eq_inv_mul]
      ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_gaussian r ht i).const_mul _
  · rw [(hasFDerivAt_matrixBarrierDensity_zero r d ht x).fderiv, norm_smul, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_nonneg (matrixBarrierDensity_nonneg r d t 0 x),
      abs_of_pos (sq_pos_of_pos ht), innerSL_apply_norm]
    have hnorm_le : ‖x‖ ≤ ∑ i : Fin r, |x i| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      simpa [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin r ↦ |x i|)
          fun _ _ ↦ abs_nonneg _
    have hdiv_le : ‖x‖ / t ^ 2 ≤ ∑ i : Fin r, |x i| / t ^ 2 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hnorm_le (sq_nonneg t)
    have hfac := mul_le_mul_of_nonneg_right hdiv_le (matrixBarrierDensity_nonneg r d t 0 x)
    linarith [show matrixBarrierDensity r d t 0 x / t ^ 2 * ‖x‖ =
      ‖x‖ / t ^ 2 * matrixBarrierDensity r d t 0 x by ring]

private lemma coord_sq_mul_gaussian_eq_prod (r : ℕ) {t : ℝ} (ht : 0 < t) (i j : Fin r) :
    let v : ℝ≥0 := (t ^ 2).toNNReal
    let φ : ℝ → ℝ := gaussianPDFReal 0 v
    let F : Fin r → ℝ → ℝ := fun k u ↦
      if i = j then (if k = i then u ^ 2 * φ u else φ u)
      else (if k = i ∨ k = j then u * φ u else φ u)
    (fun x : EuclideanSpace ℝ (Fin r) ↦
      (x i * x j) * ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) *
        Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) =
      fun x ↦ ∏ k : Fin r, F k ((MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm x k) := by
  intro v φ F
  ext x
  rw [← prod_gaussianPDFReal_eq r ht x]
  let e := (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm
  by_cases hij : i = j
  · subst hij
    have hsplit : ∀ k : Fin r, F k (e x k) = (if k = i then x k ^ 2 else 1) * φ (e x k) :=
      fun k ↦ by
        dsimp [F, e]
        simp only [↓reduceIte]
        split_ifs <;> simp [φ, v]
    change x.ofLp i * x.ofLp i * ∏ k : Fin r, φ (e x k) = ∏ k : Fin r, F k (e x k)
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, sq]
  · have hsplit : ∀ k : Fin r,
        F k (e x k) = (if k = i then x k else 1) * (if k = j then x k else 1) * φ (e x k) :=
      fun k ↦ by
        dsimp [F, e]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · simp [hki, hij]
        · simp [hkj, Ne.symm hij]
        · simp [hki, hkj]
    change x.ofLp i * x.ofLp j * ∏ k : Fin r, φ (e x k) = ∏ k : Fin r, F k (e x k)
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private lemma integrable_coord_sq_mul_gaussian (r : ℕ) {t : ℝ} (ht : 0 < t) (i j : Fin r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦
      (x i * x j) * ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) *
        Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 (t ^ 2).toNNReal
  let F : Fin r → ℝ → ℝ := fun k u ↦
    if i = j then (if k = i then u ^ 2 * φ u else φ u)
    else (if k = i ∨ k = j then u * φ u else φ u)
  rw [coord_sq_mul_gaussian_eq_prod r ht i j]
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin r)).integrable_comp_of_integrable (Integrable.fintype_prod (f := F) fun k ↦ ?_)
  by_cases hij : i = j
  · simp only [F, hij, ↓reduceIte]
    split_ifs
    · exact integrable_sq_mul_gaussianPDFReal ht
    · exact integrable_gaussianPDFReal_one ht
  · simp only [F, hij, ↓reduceIte]
    split_ifs
    · exact integrable_u_mul_gaussianPDFReal ht
    · exact integrable_gaussianPDFReal_one ht

private lemma fisher_integrand_matrixBarrierDensity_zero_eq (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (i j : Fin r) :
    (fun x : EuclideanSpace ℝ (Fin r) ↦
      (fderiv ℝ (matrixBarrierDensity r d t 0) x (EuclideanSpace.basisFun (Fin r) ℝ i) *
        fderiv ℝ (matrixBarrierDensity r d t 0) x (EuclideanSpace.basisFun (Fin r) ℝ j)) /
          matrixBarrierDensity r d t 0 x) =
      fun x ↦ (t ^ 4)⁻¹ * ((x i * x j) * ((Real.sqrt (2 * Real.pi) * t) ^ (-r : ℤ) *
        Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2)))) := by
  ext x
  have hpos := (matrixBarrierDensity_zero_pos r d ht x).ne'
  rw [fderiv_matrixBarrierDensity_zero_apply_basis r d ht x i,
    fderiv_matrixBarrierDensity_zero_apply_basis r d ht x j]
  have hcalc : (-(x i / t ^ 2) * matrixBarrierDensity r d t 0 x *
      (-(x j / t ^ 2) * matrixBarrierDensity r d t 0 x)) / matrixBarrierDensity r d t 0 x =
      (t ^ 4)⁻¹ * (x i * x j * matrixBarrierDensity r d t 0 x) := by
    field_simp [hpos, ht.ne']
  rw [hcalc, matrixBarrierDensity_zero r d ht x]

/-- For `B = 0` and `t > 0`, the `(i, j)` Fisher-information integrand for
`matrixBarrierDensity r d t 0` is integrable on `{x | 0 < p x}`. -/
theorem integrableOn_fisher_matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t)
    (i j : Fin r) :
    IntegrableOn
      (fun x ↦ (fderiv ℝ (matrixBarrierDensity r d t 0) x (EuclideanSpace.basisFun (Fin r) ℝ i) *
        fderiv ℝ (matrixBarrierDensity r d t 0) x (EuclideanSpace.basisFun (Fin r) ℝ j)) /
          matrixBarrierDensity r d t 0 x)
      {x | 0 < matrixBarrierDensity r d t 0 x} := by
  rw [fisher_integrand_matrixBarrierDensity_zero_eq r d ht i j]
  exact ((integrable_coord_sq_mul_gaussian r ht i j).const_mul _).integrableOn

/-- When `B = 0` and `t > 0`, the Fisher information matrix of `matrixBarrierDensity r d t 0`
equals `(t⁻¹ ^ 2) • 1`. -/
theorem densityFisherInfoMatrix_matrixBarrierDensity_zero (r d : ℕ) {t : ℝ} (ht : 0 < t) :
    densityFisherInfoMatrix (matrixBarrierDensity r d t 0) =
      (t⁻¹ ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  rw [densityFisherInfoMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have huniv : {x : EuclideanSpace ℝ (Fin r) | 0 < matrixBarrierDensity r d t 0 x} = Set.univ :=
    Set.eq_univ_iff_forall.mpr (matrixBarrierDensity_zero_pos r d ht)
  rw [huniv, Measure.restrict_univ, fisher_integrand_matrixBarrierDensity_zero_eq r d ht i j,
    integral_const_mul]
  let φ : ℝ → ℝ := gaussianPDFReal 0 (t ^ 2).toNNReal
  let e := (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm
  let F : Fin r → ℝ → ℝ := fun k u ↦
    if i = j then (if k = i then u ^ 2 * φ u else φ u)
    else (if k = i ∨ k = j then u * φ u else φ u)
  rw [coord_sq_mul_gaussian_eq_prod r ht i j]
  change (t ^ 4)⁻¹ * ∫ x, (fun y : Fin r → ℝ ↦ ∏ k : Fin r, F k (y k)) (e x) =
    t⁻¹ ^ 2 * if i = j then 1 else 0
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)).integral_comp'
    (fun y : Fin r → ℝ ↦ ∏ k : Fin r, F k (y k))]
  have hpi : (volume : Measure (Fin r → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  rw [hpi, integral_fintype_prod_eq_prod (f := F)]
  split_ifs with hij
  · subst hij
    simp only [F, ↓reduceIte]
    have hprod : (∏ k : Fin r, ∫ u : ℝ, if k = i then u ^ 2 * φ u else φ u) = t ^ 2 := by
      have hterm : ∀ k : Fin r, (∫ u : ℝ, if k = i then u ^ 2 * φ u else φ u) =
          if k = i then t ^ 2 else 1 := fun k ↦ by
        split_ifs
        · exact integral_sq_mul_gaussianPDFReal ht
        · exact integral_gaussianPDFReal_eq_one 0 (sq_toNNReal_ne_zero ht)
      simp only [hterm, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hprod]
    field_simp [ht.ne']
  · simp only [F, hij, ↓reduceIte]
    have hzero : (∏ k : Fin r, ∫ u : ℝ, if k = i ∨ k = j then u * φ u else φ u) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [true_or, ↓reduceIte]
      exact integral_u_mul_gaussianPDFReal t
    rw [hzero, mul_zero, mul_zero]

end FisherInfoAndGaussian

end PaperLib.ProbabilityTheory
