/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.LargeDeviations.MultivariateCramer

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Closed-Form Cramér Rate and Large Deviation Principle for Multivariate Gaussians

This module establishes the exponential integrability domain (`mvIntegrableExpSet`), explicit
quadratic cumulant-generating function (`mvCgf`), closed-form Mahalanobis quadratic rate function
(`mvCramerRate`), and Cramér's large deviation principle (`hasLDP_mvEmpiricalMean`) for
multivariate Gaussian laws `multivariateGaussian m S` on `EuclideanSpace ℝ (Fin d)` when the
covariance matrix `S` is positive semidefinite or positive definite.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `ProbabilityTheory.integrable_exp_inner_multivariateGaussian`,
  `ProbabilityTheory.mvIntegrableExpSet_multivariateGaussian`: full-space exponential
  integrability for `multivariateGaussian m S` when `S.PosSemidef`.
* `ProbabilityTheory.integral_exp_inner_multivariateGaussian`,
  `ProbabilityTheory.mvCgf_multivariateGaussian`: explicit quadratic moment-generating integral
  and cumulant-generating function `⟪θ, m⟫_ℝ + ⟪θ, S.toEuclideanLin θ⟫_ℝ / 2`.
* `ProbabilityTheory.mvCramerRate_multivariateGaussian`,
  `ProbabilityTheory.isGoodRateFunction_mvCramerRate_multivariateGaussian`,
  `ProbabilityTheory.mvCramerRate_multivariateGaussian_eq_zero_iff`: closed-form Mahalanobis rate
  `ENNReal.ofReal (⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2)`, goodness, and unique zero at `m`
  for `S.PosDef`.
* `ProbabilityTheory.hasLDP_mvEmpiricalMean_multivariateGaussian`: Cramér's large deviation
  principle for empirical means of i.i.d. multivariate Gaussian vectors with closed-form
  Mahalanobis rate.
* `ProbabilityTheory.multivariateGaussian_posDef_witness`: concrete non-degenerate 2D correlated
  positive-definite Gaussian witness.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, `doi:10.1007/978-1-4612-5320-4`.
* F. Rassoul-Agha and T. Seppäläinen, *A Course on Large Deviations with an Introduction to Gibbs
  Measures*, Graduate Studies in Mathematics 162, American Mathematical Society, 2015,
  `doi:10.1090/gsm/162`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MatrixOrder Matrix

namespace ProbabilityTheory

/-! ### Exponential integrability and cumulant-generating function -/

section CGF

private lemma inner_toEuclideanLin_posSemidef_nonneg {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪θ, S.toEuclideanLin θ⟫_ℝ := by
  have h1 : S.toEuclideanLin θ =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (S.mulVec θ.ofLp) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h2 : ⟪θ, S.toEuclideanLin θ⟫_ℝ = star θ.ofLp ⬝ᵥ S.mulVec θ.ofLp := by
    rw [h1, PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  rw [h2]
  exact hS.dotProduct_mulVec_nonneg θ.ofLp

private lemma continuous_toLp_euclidean {d : ℕ} :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
  fun_prop

private lemma exp_inner_toLp_eq_prod {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
    Real.exp ⟪v, WithLp.toLp 2 x⟫_ℝ = ∏ i : Fin d, Real.exp (v i * x i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, Real.exp_sum]

private lemma integrable_exp_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪v, z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [← map_pi_eq_stdGaussian,
    integrable_map_measure (by fun_prop) continuous_toLp_euclidean.measurable.aemeasurable]
  have heq : ((fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪v, z⟫_ℝ) ∘
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (v i * x i) :=
    funext (exp_inner_toLp_eq_prod v)
  rw [heq]
  exact Integrable.fintype_prod fun i ↦ integrable_exp_mul_gaussianReal (v i)

private lemma integral_exp_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp ⟪v, z⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      Real.exp (‖v‖ ^ 2 / 2) := by
  rw [← map_pi_eq_stdGaussian,
    integral_map continuous_toLp_euclidean.measurable.aemeasurable (by fun_prop)]
  simp_rw [exp_inner_toLp_eq_prod v]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ Real.exp (v i * t))]
  have hcoord (i : Fin d) :
      ∫ t : ℝ, Real.exp (v i * t) ∂gaussianReal 0 1 = Real.exp ((v i) ^ 2 / 2) := by
    have hmgf := mgf_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      (X := id) (p := gaussianReal 0 1) (by simp) (v i)
    simpa [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] using hmgf
  simp_rw [hcoord, ← Real.exp_sum, ← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]

private lemma mv_gaussian_affine_eq {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    multivariateGaussian m S =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ m + (CFC.sqrt S).toEuclideanLin z) := rfl

private lemma inner_sqrt_adjoint_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (θ z : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, (CFC.sqrt S).toEuclideanLin z⟫_ℝ = ⟪(CFC.sqrt S).toEuclideanLin θ, z⟫_ℝ := by
  have hsym : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsym]

private lemma exp_inner_affine_sqrt {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    Real.exp ⟪θ, m + (CFC.sqrt S).toEuclideanLin z⟫_ℝ =
      Real.exp ⟪θ, m⟫_ℝ * Real.exp ⟪(CFC.sqrt S).toEuclideanLin θ, z⟫_ℝ := by
  rw [inner_add_right, Real.exp_add, inner_sqrt_adjoint_apply]

private lemma norm_sq_sqrt_toEuclideanLin {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt S).toEuclideanLin θ‖ ^ 2 = ⟪θ, S.toEuclideanLin θ⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sqrt_adjoint_apply]
  have hcomp : (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S).toEuclideanLin θ) =
      S.toEuclideanLin θ := by
    change (Matrix.toLpLin 2 2 (CFC.sqrt S) ∘ₗ Matrix.toLpLin 2 2 (CFC.sqrt S)) θ =
      Matrix.toLpLin 2 2 S θ
    rw [← Matrix.toLpLin_mul_same, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [hcomp, real_inner_comm]

/-- Every exponential linear functional `x ↦ exp ⟪θ, x⟫_ℝ` is integrable under
`multivariateGaussian m S` when `S.PosSemidef`. -/
theorem integrable_exp_inner_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (_hS : S.PosSemidef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ) (multivariateGaussian m S) := by
  rw [mv_gaussian_affine_eq m S, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun z ↦ Real.exp ⟪θ, m + (CFC.sqrt S).toEuclideanLin z⟫_ℝ)
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
  simp_rw [exp_inner_affine_sqrt m S θ]
  exact (integrable_exp_inner_stdGaussian ((CFC.sqrt S).toEuclideanLin θ)).const_mul _

/-- For positive-semidefinite covariance `S`, the multivariate Gaussian exponential integrability
domain equals `Set.univ`. -/
@[simp]
theorem mvIntegrableExpSet_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    mvIntegrableExpSet (multivariateGaussian m S) = Set.univ :=
  eq_univ_of_forall fun θ ↦ integrable_exp_inner_multivariateGaussian m hS θ

/-- Moment-generating integral of `exp ⟪θ, x⟫_ℝ` under `multivariateGaussian m S` when
`S.PosSemidef`. -/
theorem integral_exp_inner_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂multivariateGaussian m S =
      Real.exp (⟪θ, m⟫_ℝ + ⟪θ, S.toEuclideanLin θ⟫_ℝ / 2) := by
  rw [mv_gaussian_affine_eq m S, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [exp_inner_affine_sqrt m S θ]
  rw [integral_const_mul, integral_exp_inner_stdGaussian, norm_sq_sqrt_toEuclideanLin hS,
    ← Real.exp_add]

/-- Closed-form cumulant-generating function of `multivariateGaussian m S` when `S.PosSemidef`:
`mvCgf (multivariateGaussian m S) θ = ⟪θ, m⟫_ℝ + ⟪θ, S.toEuclideanLin θ⟫_ℝ / 2`. -/
@[simp]
theorem mvCgf_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    mvCgf (multivariateGaussian m S) θ = ⟪θ, m⟫_ℝ + ⟪θ, S.toEuclideanLin θ⟫_ℝ / 2 := by
  rw [mvCgf_def, integral_exp_inner_multivariateGaussian m hS θ, Real.log_exp]

end CGF

/-! ### Closed-form Mahalanobis rate function and multivariate Gaussian Cramér LDP -/

section RateAndLDP

private lemma toEuclideanLin_inv_mul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := by
  change (Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 S⁻¹) v = v
  rw [← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  simp

private lemma toEuclideanLin_mul_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v := by
  change (Matrix.toLpLin 2 2 S⁻¹ ∘ₗ Matrix.toLpLin 2 2 S) v = v
  rw [← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  simp

private lemma quadratic_completion_posDef {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x θ : EuclideanSpace ℝ (Fin d)) :
    ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2 -
        (⟪θ, x⟫_ℝ - (⟪θ, m⟫_ℝ + ⟪θ, S.toEuclideanLin θ⟫_ℝ / 2)) =
      ⟪S.toEuclideanLin θ - (x - m),
        S⁻¹.toEuclideanLin (S.toEuclideanLin θ - (x - m))⟫_ℝ / 2 := by
  have h1 : S⁻¹.toEuclideanLin (S.toEuclideanLin θ - (x - m)) = θ - S⁻¹.toEuclideanLin (x - m) := by
    rw [map_sub, toEuclideanLin_mul_inv hS θ]
  have h2 : ⟪S.toEuclideanLin θ, S⁻¹.toEuclideanLin (x - m)⟫_ℝ = ⟪θ, x⟫_ℝ - ⟪θ, m⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.isHermitian.eq, toEuclideanLin_inv_mul hS (x - m), inner_sub_right]
  have h3 : ⟪S.toEuclideanLin θ, θ⟫_ℝ = ⟪θ, S.toEuclideanLin θ⟫_ℝ := real_inner_comm _ _
  have h4 : ⟪x - m, θ⟫_ℝ = ⟪θ, x⟫_ℝ - ⟪θ, m⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm x θ, real_inner_comm m θ]
  rw [h1, inner_sub_right, inner_sub_left (S.toEuclideanLin θ),
    inner_sub_left (S.toEuclideanLin θ), h2, h3, h4]
  ring

private lemma zero_mem_interior_mvIntegrableExpSet_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (mvIntegrableExpSet (multivariateGaussian m S)) := by
  rw [mvIntegrableExpSet_multivariateGaussian m hS, interior_univ]
  trivial

/-- Closed-form Mahalanobis Cramér rate function for a nondegenerate multivariate Gaussian
`multivariateGaussian m S` (`S.PosDef`). -/
@[simp]
theorem mvCramerRate_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mvCramerRate (multivariateGaussian m S) x =
      ENNReal.ofReal (⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2) := by
  let θ_opt : EuclideanSpace ℝ (Fin d) := S⁻¹.toEuclideanLin (x - m)
  have hS_psd : S.PosSemidef := hS.posSemidef
  have hopt_val :
      ⟪θ_opt, x⟫_ℝ - mvCgf (multivariateGaussian m S) θ_opt =
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2 := by
    rw [mvCgf_multivariateGaussian m hS_psd θ_opt, toEuclideanLin_inv_mul hS (x - m),
      real_inner_comm θ_opt (x - m), inner_sub_right]
    dsimp only [θ_opt]
    ring
  rw [mvCramerRate_def, mvIntegrableExpSet_multivariateGaussian m hS_psd]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨θ_opt, mem_univ _, by simp only [hopt_val]⟩)
  rintro _ ⟨θ, -, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mvCgf_multivariateGaussian m hS_psd θ]
  have hdiff := quadratic_completion_posDef m hS x θ
  have hnonneg :
      0 ≤ ⟪S.toEuclideanLin θ - (x - m),
        S⁻¹.toEuclideanLin (S.toEuclideanLin θ - (x - m))⟫_ℝ :=
    inner_toEuclideanLin_posSemidef_nonneg hS.inv.posSemidef _
  linarith

/-- For positive-definite `S`, the multivariate Gaussian Cramér rate is a good rate function. -/
theorem isGoodRateFunction_mvCramerRate_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsGoodRateFunction (mvCramerRate (multivariateGaussian m S)) :=
  isGoodRateFunction_mvCramerRate (μ := multivariateGaussian m S)
    (zero_mem_interior_mvIntegrableExpSet_multivariateGaussian m hS.posSemidef)

/-- For positive-definite `S`, the multivariate Gaussian Cramér rate vanishes if and only if
`x = m`. -/
theorem mvCramerRate_multivariateGaussian_eq_zero_iff {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mvCramerRate (multivariateGaussian m S) x = 0 ↔ x = m := by
  rw [mvCramerRate_eq_zero_iff
      (zero_mem_interior_mvIntegrableExpSet_multivariateGaussian m hS.posSemidef),
    integral_id_multivariateGaussian]

/-- Cramér's large deviation principle for empirical means of i.i.d. multivariate Gaussian vectors
`multivariateGaussian m S` with `S.PosDef`, in closed Mahalanobis form. -/
theorem hasLDP_mvEmpiricalMean_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian m S).map (mvSampleMean n))
      (fun x ↦ ENNReal.ofReal (⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2)) := by
  have hldp := hasLDP_mvEmpiricalMean (μ := multivariateGaussian m S)
    (zero_mem_interior_mvIntegrableExpSet_multivariateGaussian m hS.posSemidef)
  have hrate : mvCramerRate (multivariateGaussian m S) =
      fun x ↦ ENNReal.ofReal (⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2) := by
    ext x
    exact mvCramerRate_multivariateGaussian m hS x
  rwa [hrate] at hldp

end RateAndLDP

/-! ### Non-degenerate 2D correlated Gaussian witness -/

section Witnesses

/-- Concrete 2D correlated positive-definite Gaussian witness: the symmetric `2 × 2` covariance
matrix `S` with diagonal `2` and off-diagonal `1` is positive definite, satisfies Cramér's LDP
with good Mahalanobis rate, has rate `0` at `m`, and has strictly positive finite rate `1` at
`m + (e₀ - e₁)`. -/
theorem multivariateGaussian_posDef_witness (m : EuclideanSpace ℝ (Fin 2)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let x : EuclideanSpace ℝ (Fin 2) := m + EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    S.PosDef ∧
      IsGoodRateFunction (mvCramerRate (multivariateGaussian m S)) ∧
      mvCramerRate (multivariateGaussian m S) m = 0 ∧
      mvCramerRate (multivariateGaussian m S) x = ENNReal.ofReal 1 ∧
      0 < mvCramerRate (multivariateGaussian m S) x ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian m S).map
          (mvSampleMean n))
        (fun y ↦ ENNReal.ofReal (⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let x : EuclideanSpace ℝ (Fin 2) := m + EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  have hsym : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hpos : S.PosDef := by
    refine ⟨hsym, fun v hv ↦ ?_⟩
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Finsupp.ext fun i ↦ by fin_cases i <;> tauto)
    have hq : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * S i j * xj) =
        (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [S, Finsupp.sum_fintype, Fin.sum_univ_two]
      ring
    rw [hq]
    rcases hv' with h0 | h1 <;> positivity
  have hx_sub : x - m = EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 := by
    dsimp only [x]; abel
  have hSinv : S⁻¹ = Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ = 2 := by
    rw [hx_sub, hSinv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.single_apply, Fin.isValue, Matrix.of_apply]
    norm_num
  have hrate_x : mvCramerRate (multivariateGaussian m S) x = ENNReal.ofReal 1 := by
    rw [mvCramerRate_multivariateGaussian m hpos x, hquad]
    norm_num
  refine ⟨hpos, isGoodRateFunction_mvCramerRate_multivariateGaussian m hpos,
    (mvCramerRate_multivariateGaussian_eq_zero_iff m hpos m).mpr rfl,
    hrate_x, ?_, hasLDP_mvEmpiricalMean_multivariateGaussian m hpos⟩
  rw [hrate_x]; simp

end Witnesses

end ProbabilityTheory
