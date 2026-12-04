/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Centered Gaussian Covariance MLE and Inverse-Wishart--Gaussian Conjugacy

This module develops multivariate normal covariance maximum-likelihood estimation via the
positive-definite trace--log-determinant inequality and exact Bayesian conjugacy and marginalization
for centered multivariate Gaussian samples with an Inverse-Wishart covariance prior. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.centeredGaussianLogLik`: summed centered Gaussian log-density
  $\sum_{i \in \kappa} \log \varphi_{0, \Sigma}(x_i)$.
* `ProbabilityTheory.inverseWishartGaussianMarginalReal`: exact normalizing constant of the
  Inverse-Wishart--Gaussian marginal matrix-$t$ density.

## Main results

* `ProbabilityTheory.sum_inner_toEuclideanLin_eq_card_mul_trace_sampleSecondMoment`,
  `ProbabilityTheory.centeredGaussianLogLik_eq`, `ProbabilityTheory.exp_centeredGaussianLogLik`:
  closed-form log-likelihood in terms of $\log \det \Sigma$ and
  $\mathrm{tr}(\Sigma^{-1} \widehat{\Sigma})$ via `TauCeti.sampleSecondMoment`.
* `ProbabilityTheory.trace_sub_log_det_sub_card_nonneg`,
  `ProbabilityTheory.trace_sub_log_det_sub_card_eq_zero_iff`: for positive-definite real matrices,
  $\mathrm{tr}(M) - \log \det M - |\iota| \ge 0$ with equality if and only if $M = I$.
* `ProbabilityTheory.centeredGaussianLogLik_le_sampleSecondMoment`,
  `ProbabilityTheory.centeredGaussianLogLik_eq_sampleSecondMoment_iff`,
  `ProbabilityTheory.centeredGaussianLogLik_lt_sampleSecondMoment`,
  `ProbabilityTheory.prod_multivariateGaussianPDFReal_le_sampleSecondMoment`,
  `ProbabilityTheory.prod_multivariateGaussianPDFReal_eq_sampleSecondMoment_iff`,
  `ProbabilityTheory.prod_multivariateGaussianPDFReal_lt_sampleSecondMoment`: global optimality and
  uniqueness of the empirical second-moment matrix $\widehat{\Sigma}$ among positive-definite
  covariances.
* `ProbabilityTheory.inverseWishartGaussianMarginalReal_pos`,
  `ProbabilityTheory.inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal`,
  `ProbabilityTheory.integral_inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal`:
  pointwise density factorization on the symmetric matrix space and Bochner marginalization over
  `TauCeti.symmetricLebesgue`.
* `ProbabilityTheory.withDensity_inverseWishartMeasure_prod_multivariateGaussianPDF`,
  `ProbabilityTheory.lintegral_inverseWishartMeasure_prod_multivariateGaussianPDF`,
  `ProbabilityTheory.posterior_inverseWishartMeasure`,
  `ProbabilityTheory.inv_lintegral_smul_withDensity_inverseWishartMeasure`,
  `ProbabilityTheory.integral_id_posterior_inverseWishartMeasure`: measure-level posterior
  conjugacy $\Sigma \mid x \sim \mathcal{W}^{-1}(\nu + m, \Phi + \sum_{i=1}^m x_i x_i^\top)$ and
  posterior mean formula.
* `ProbabilityTheory.exists_fin_two_centeredGaussian_mle_and_inverseWishart_witness`,
  `ProbabilityTheory.not_centeredGaussianLogLik_le_of_neg_one_fin_two`: concrete two-dimensional
  non-vacuity and positive-definiteness sharpness witnesses.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., John Wiley &
  Sons, 2003 (ISBN `978-0-471-36091-9`).
* A. Gelman, J. B. Carlin, H. S. Stern, and D. B. Rubin, *Bayesian Data Analysis*, Chapman &
  Hall/CRC, 1995 (DOI `10.1201/9780429258411`).
* C. P. Robert, *The Bayesian Choice*, Springer, 1994 (DOI `10.1007/978-1-4757-4314-2`).
* J. O. Berger, *Statistical Decision Theory and Bayesian Analysis*, Springer, 1985
  (DOI `10.1007/978-1-4757-4286-2`).
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Centered Multivariate Gaussian Log-Likelihood and Covariance MLE -/

section CenteredGaussianMLE

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Centered multivariate Gaussian log-likelihood
$\sum_{i \in \kappa} \log \varphi_{0, S}(x_i)$ for a finite sample
`x : κ → EuclideanSpace ℝ ι` and covariance matrix `S : Matrix ι ι ℝ`. -/
noncomputable def centeredGaussianLogLik (S : Matrix ι ι ℝ)
    (x : κ → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, Real.log (multivariateGaussianPDFReal 0 S (x i))

/-- Definitional unfolding of `ProbabilityTheory.centeredGaussianLogLik`. -/
theorem centeredGaussianLogLik_def (S : Matrix ι ι ℝ) (x : κ → EuclideanSpace ℝ ι) :
    centeredGaussianLogLik S x =
      ∑ i, Real.log (multivariateGaussianPDFReal 0 S (x i)) := by
  rw [centeredGaussianLogLik]

/-- For an empty sample type `κ`, the centered Gaussian log-likelihood is `0`. -/
@[simp]
theorem centeredGaussianLogLik_of_isEmpty [IsEmpty κ] (S : Matrix ι ι ℝ)
    (x : κ → EuclideanSpace ℝ ι) : centeredGaussianLogLik S x = 0 := by
  simp [centeredGaussianLogLik_def]

/-- In dimension zero, each Gaussian density factor equals `1`, so the centered Gaussian
log-likelihood is `0`. -/
@[simp]
theorem centeredGaussianLogLik_of_isEmpty_dim [IsEmpty ι] (S : Matrix ι ι ℝ)
    (x : κ → EuclideanSpace ℝ ι) : centeredGaussianLogLik S x = 0 := by
  have hx0 : ∀ i, x i = 0 := fun i ↦ Subsingleton.elim _ _
  simp [centeredGaussianLogLik_def, multivariateGaussianPDFReal_def, Matrix.det_isEmpty, hx0]

private lemma inner_toEuclideanLin_eq_trace_mul_vecMulVec (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = (A * Matrix.vecMulVec v.ofLp v.ofLp).trace := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [PiLp.inner_apply, Matrix.toLin'_apply, dotProduct]

/-- The sum of the quadratic forms `⟪x i, A (x i)⟫` equals the sample cardinality times
`trace (A * sampleSecondMoment (fun i ↦ (x i).ofLp))`. -/
theorem sum_inner_toEuclideanLin_eq_card_mul_trace_sampleSecondMoment (A : Matrix ι ι ℝ)
    (x : κ → EuclideanSpace ℝ ι) :
    ∑ i, ⟪x i, A.toEuclideanLin (x i)⟫ =
      (Fintype.card κ : ℝ) *
        (A * sampleSecondMoment (fun i ↦ (x i).ofLp)).trace := by
  have hsum : ∑ i : κ, Matrix.vecMulVec (x i).ofLp (x i).ofLp =
      (Fintype.card κ : ℝ) • sampleSecondMoment (fun i ↦ (x i).ofLp) := by
    rw [sampleSecondMoment_def]
    simpa [star_trivial] using
      sum_eq_card_smul_finiteMean (R := ℝ)
        (fun i ↦ Matrix.vecMulVec (x i).ofLp (star (x i).ofLp))
  simp_rw [inner_toEuclideanLin_eq_trace_mul_vecMulVec]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

/-- Closed-form expression for `ProbabilityTheory.centeredGaussianLogLik` when `0 < S.det` in terms
of `Real.log S.det` and `(S⁻¹ * sampleSecondMoment (fun i ↦ (x i).ofLp)).trace`. -/
theorem centeredGaussianLogLik_eq {S : Matrix ι ι ℝ} (hdet : 0 < S.det)
    (x : κ → EuclideanSpace ℝ ι) :
    centeredGaussianLogLik S x =
      -((Fintype.card κ : ℝ) / 2) *
        ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
          (S⁻¹ * sampleSecondMoment (fun i ↦ (x i).ofLp)).trace) := by
  have hterm (v : EuclideanSpace ℝ ι) :
      Real.log (multivariateGaussianPDFReal 0 S v) =
        -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
          ⟪v, S⁻¹.toEuclideanLin v⟫ / 2 := by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero]
    have h1 : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
    have h2 : (0 : ℝ) < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
    have h3 : (0 : ℝ) < Real.exp (-⟪v, S⁻¹.toEuclideanLin v⟫ / 2) := Real.exp_pos _
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
    ring
  rw [centeredGaussianLogLik_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, sum_inner_toEuclideanLin_eq_card_mul_trace_sampleSecondMoment]
  ring

/-- Exponentiating `ProbabilityTheory.centeredGaussianLogLik` recovers the product Gaussian
likelihood when `0 < S.det`. -/
theorem exp_centeredGaussianLogLik {S : Matrix ι ι ℝ} (hdet : 0 < S.det)
    (x : κ → EuclideanSpace ℝ ι) :
    Real.exp (centeredGaussianLogLik S x) =
      ∏ i, multivariateGaussianPDFReal 0 S (x i) := by
  rw [centeredGaussianLogLik_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.exp_log (multivariateGaussianPDFReal_pos hdet 0 (x i))

/-- The positive-definite trace--log-determinant inequality:
$\mathrm{tr}(M) - \log \det M - |\iota| \ge 0$ for every positive-definite real matrix `M`. -/
theorem trace_sub_log_det_sub_card_nonneg {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 ≤ M.trace - Real.log M.det - Fintype.card ι := by
  linarith [Matrix.log_det_le_trace_sub_card hM]

/-- Equality in `ProbabilityTheory.trace_sub_log_det_sub_card_nonneg` holds if and only if
`M = 1`. -/
theorem trace_sub_log_det_sub_card_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M.trace - Real.log M.det - Fintype.card ι = 0 ↔ M = 1 := by
  rw [← Matrix.log_det_eq_trace_sub_card_iff hM]
  constructor <;> intro h <;> linarith

private lemma posDef_sqrt_mul_inv_mul_sqrt {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) : (CFC.sqrt B * A⁻¹ * CFC.sqrt B).PosDef := by
  have hunit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hstar : star (CFC.sqrt B) = CFC.sqrt B := (CFC.sqrt_nonneg B).star_eq
  nth_rw 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).2 hA.inv

private lemma sqrt_mul_inv_mul_sqrt_eq_one_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) : CFC.sqrt B * A⁻¹ * CFC.sqrt B = 1 ↔ A = B := by
  set R := CFC.sqrt B
  have hsq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hRdet : R.det ≠ 0 := fun h ↦ by
    have hpos := hB.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact hpos.false
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hRdet
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  constructor
  · intro hM
    have h1 : B * A⁻¹ = 1 := by
      calc B * A⁻¹ = (R * R) * A⁻¹ * (R * R⁻¹) := by
            rw [hsq, Matrix.mul_nonsing_inv R hRu, Matrix.mul_one]
        _ = R * (R * A⁻¹ * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R * 1 * R⁻¹ := by rw [hM]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv R hRu]
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (B * A⁻¹) * A := by rw [h1]
      _ = B * (A⁻¹ * A) := Matrix.mul_assoc _ _ _
      _ = B := by rw [Matrix.nonsing_inv_mul A hAu, Matrix.mul_one]
  · intro hAB
    subst hAB
    have hinv : A⁻¹ = R⁻¹ * R⁻¹ := by
      rw [← hsq, Matrix.mul_inv_rev]
    calc R * A⁻¹ * R = (R * R⁻¹) * (R⁻¹ * R) := by
          rw [hinv]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv R hRu, Matrix.nonsing_inv_mul R hRu, Matrix.one_mul]

/-- Exact log-likelihood difference between the sample second-moment matrix $\widehat{\Sigma}$ and
any positive-definite covariance matrix $S$, expressed via the congruent sandwich
$M = \widehat{\Sigma}^{1/2} S^{-1} \widehat{\Sigma}^{1/2}$. -/
theorem centeredGaussianLogLik_sub_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef) :
    let Shat := sampleSecondMoment (fun i ↦ (x i).ofLp)
    let M := CFC.sqrt Shat * S⁻¹ * CFC.sqrt Shat
    M.PosDef ∧
      centeredGaussianLogLik Shat x - centeredGaussianLogLik S x =
        ((Fintype.card κ : ℝ) / 2) * (M.trace - Real.log M.det - Fintype.card ι) := by
  intro Shat M
  have hM : M.PosDef := posDef_sqrt_mul_inv_mul_sqrt hS hShat
  have htr_self : (Shat⁻¹ * Shat).trace = Fintype.card ι := by
    rw [Matrix.nonsing_inv_mul Shat (isUnit_iff_ne_zero.2 hShat.det_pos.ne'), Matrix.trace_one]
  have hM_tr : M.trace = (S⁻¹ * Shat).trace :=
    hShat.posSemidef.trace_sqrt_mul_mul_sqrt S⁻¹
  have hM_det : Real.log M.det = Real.log Shat.det - Real.log S.det := by
    have hsq : CFC.sqrt Shat * CFC.sqrt Shat = Shat :=
      CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg
    have hdet : M.det = Shat.det * S.det⁻¹ := by
      calc M.det = (CFC.sqrt Shat).det * S⁻¹.det * (CFC.sqrt Shat).det := by
            simp [M, Matrix.det_mul]
        _ = (CFC.sqrt Shat * CFC.sqrt Shat).det * S.det⁻¹ := by
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring
        _ = Shat.det * S.det⁻¹ := by rw [hsq]
    rw [hdet, Real.log_mul hShat.det_pos.ne' (inv_ne_zero hS.det_pos.ne'), Real.log_inv]
    ring
  refine ⟨hM, ?_⟩
  rw [centeredGaussianLogLik_eq hShat.det_pos, centeredGaussianLogLik_eq hS.det_pos,
    htr_self, hM_tr, hM_det]
  ring

/-- **Global MLE optimality of the sample second-moment matrix**: among all positive-definite
covariances $S$, the empirical second-moment matrix $\widehat{\Sigma}$ maximizes the centered
multivariate Gaussian log-likelihood whenever $\widehat{\Sigma}$ is positive definite. -/
theorem centeredGaussianLogLik_le_sampleSecondMoment {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef) :
    centeredGaussianLogLik S x ≤
      centeredGaussianLogLik (sampleSecondMoment (fun i ↦ (x i).ofLp)) x := by
  set Shat := sampleSecondMoment (fun i ↦ (x i).ofLp)
  set M := CFC.sqrt Shat * S⁻¹ * CFC.sqrt Shat
  obtain ⟨hM, hdiff⟩ := centeredGaussianLogLik_sub_eq hS hShat
  have hnn : 0 ≤ ((Fintype.card κ : ℝ) / 2) * (M.trace - Real.log M.det - Fintype.card ι) :=
    mul_nonneg (by positivity) (trace_sub_log_det_sub_card_nonneg hM)
  linarith

/-- **Uniqueness of the Gaussian covariance MLE**: when $\widehat{\Sigma}$ is positive definite,
a positive-definite covariance $S$ achieves the maximum centered Gaussian log-likelihood if and
only if $S = \widehat{\Sigma}$. -/
theorem centeredGaussianLogLik_eq_sampleSecondMoment_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef) :
    centeredGaussianLogLik S x =
        centeredGaussianLogLik (sampleSecondMoment (fun i ↦ (x i).ofLp)) x ↔
      S = sampleSecondMoment (fun i ↦ (x i).ofLp) := by
  set Shat := sampleSecondMoment (fun i ↦ (x i).ofLp)
  set M := CFC.sqrt Shat * S⁻¹ * CFC.sqrt Shat
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · simp [Subsingleton.elim S Shat]
    · exfalso
      have hzero : Shat i₀ i₀ = 0 := by simp [Shat]
      exact hShat.diag_pos.ne' hzero
  · obtain ⟨hM, hdiff⟩ := centeredGaussianLogLik_sub_eq hS hShat
    have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) / 2 := by
      have : 0 < Fintype.card κ := Fintype.card_pos
      positivity
    constructor
    · intro heq
      have h0 : ((Fintype.card κ : ℝ) / 2) *
          (M.trace - Real.log M.det - Fintype.card ι) = 0 := by
        linarith
      have hM0 : M.trace - Real.log M.det - Fintype.card ι = 0 :=
        (mul_eq_zero.mp h0).resolve_left hcard.ne'
      have hM1 := (trace_sub_log_det_sub_card_eq_zero_iff hM).mp hM0
      exact (sqrt_mul_inv_mul_sqrt_eq_one_iff hS hShat).mp hM1
    · rintro rfl
      rfl

/-- Strict log-likelihood suboptimality away from the sample second-moment matrix. -/
theorem centeredGaussianLogLik_lt_sampleSecondMoment {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef)
    (hne : S ≠ sampleSecondMoment (fun i ↦ (x i).ofLp)) :
    centeredGaussianLogLik S x <
      centeredGaussianLogLik (sampleSecondMoment (fun i ↦ (x i).ofLp)) x :=
  lt_of_le_of_ne (centeredGaussianLogLik_le_sampleSecondMoment hS hShat)
    ((centeredGaussianLogLik_eq_sampleSecondMoment_iff hS hShat).not.mpr hne)

/-- **Product-density MLE optimality**: among positive-definite covariances $S$, the empirical
second-moment matrix $\widehat{\Sigma}$ maximizes the centered multivariate Gaussian product
density $\prod_{i \in \kappa} \varphi_{0, S}(x_i)$. -/
theorem prod_multivariateGaussianPDFReal_le_sampleSecondMoment {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef) :
    ∏ i, multivariateGaussianPDFReal 0 S (x i) ≤
      ∏ i, multivariateGaussianPDFReal 0 (sampleSecondMoment (fun i ↦ (x i).ofLp)) (x i) := by
  rw [← exp_centeredGaussianLogLik hS.det_pos, ← exp_centeredGaussianLogLik hShat.det_pos]
  exact Real.exp_le_exp.mpr (centeredGaussianLogLik_le_sampleSecondMoment hS hShat)

/-- **Product-density MLE uniqueness**: among positive-definite covariances $S$, equality in
the centered multivariate Gaussian product likelihood holds if and only if
$S = \widehat{\Sigma}$. -/
theorem prod_multivariateGaussianPDFReal_eq_sampleSecondMoment_iff {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef) :
    ∏ i, multivariateGaussianPDFReal 0 S (x i) =
        ∏ i, multivariateGaussianPDFReal 0 (sampleSecondMoment (fun i ↦ (x i).ofLp)) (x i) ↔
      S = sampleSecondMoment (fun i ↦ (x i).ofLp) := by
  rw [← exp_centeredGaussianLogLik hS.det_pos, ← exp_centeredGaussianLogLik hShat.det_pos,
    Real.exp_eq_exp]
  exact centeredGaussianLogLik_eq_sampleSecondMoment_iff hS hShat

/-- Strict product-density suboptimality away from the sample second-moment matrix. -/
theorem prod_multivariateGaussianPDFReal_lt_sampleSecondMoment {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {x : κ → EuclideanSpace ℝ ι}
    (hShat : (sampleSecondMoment (fun i ↦ (x i).ofLp)).PosDef)
    (hne : S ≠ sampleSecondMoment (fun i ↦ (x i).ofLp)) :
    ∏ i, multivariateGaussianPDFReal 0 S (x i) <
      ∏ i, multivariateGaussianPDFReal 0 (sampleSecondMoment (fun i ↦ (x i).ofLp)) (x i) :=
  lt_of_le_of_ne (prod_multivariateGaussianPDFReal_le_sampleSecondMoment hS hShat)
    ((prod_multivariateGaussianPDFReal_eq_sampleSecondMoment_iff hS hShat).not.mpr hne)

end CenteredGaussianMLE

/-! ### Inverse-Wishart--Gaussian Conjugacy and Marginalization -/

section InverseWishartGaussianConjugacy

/-- Exact marginal normalizing density for $m$ centered `Fin p`-dimensional Gaussian observations
under an Inverse-Wishart prior $\mathcal{W}^{-1}(\nu, \Phi)$:
$$\pi^{-mp/2} \frac{\Gamma_p((\nu + m)/2)}{\Gamma_p(\nu / 2)}
  \frac{(\det \Phi)^{\nu/2}}{(\det(\Phi + \sum_{i=1}^m x_i x_i^\top))^{(\nu + m)/2}}.$$ -/
noncomputable def inverseWishartGaussianMarginalReal {p : ℕ} (ν : ℝ)
    (Φ : Matrix (Fin p) (Fin p) ℝ) (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) *
    (multivariateGamma p ((ν + (m : ℝ)) / 2) / multivariateGamma p (ν / 2)) *
    (Φ.det ^ (ν / 2) /
      (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).det ^ ((ν + (m : ℝ)) / 2))

/-- Definitional unfolding of `ProbabilityTheory.inverseWishartGaussianMarginalReal`. -/
theorem inverseWishartGaussianMarginalReal_def {p : ℕ} (ν : ℝ)
    (Φ : Matrix (Fin p) (Fin p) ℝ) (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    inverseWishartGaussianMarginalReal ν Φ m x =
      Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) *
        (multivariateGamma p ((ν + (m : ℝ)) / 2) / multivariateGamma p (ν / 2)) *
        (Φ.det ^ (ν / 2) /
          (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).det ^ ((ν + (m : ℝ)) / 2)) := by
  rw [inverseWishartGaussianMarginalReal]

/-- In dimension zero, `ProbabilityTheory.inverseWishartGaussianMarginalReal` equals `1`. -/
@[simp]
theorem inverseWishartGaussianMarginalReal_zero_dim (ν : ℝ)
    (Φ : Matrix (Fin 0) (Fin 0) ℝ) (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin 0)) :
    inverseWishartGaussianMarginalReal ν Φ m x = 1 := by
  simp [inverseWishartGaussianMarginalReal_def, Matrix.det_isEmpty]

/-- For an empty observation sample (`m = 0`), `inverseWishartGaussianMarginalReal` equals `1`
whenever the prior parameters lie in the valid range (`Φ.PosDef`, `(p : ℝ) - 1 < ν`). -/
theorem inverseWishartGaussianMarginalReal_zero_samples {p : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    inverseWishartGaussianMarginalReal ν Φ 0 x = 1 := by
  have hG : multivariateGamma p (ν / 2) ≠ 0 := multivariateGamma_ne_zero (by linarith)
  have hF : Φ.det ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos hΦ.det_pos _).ne'
  simp [inverseWishartGaussianMarginalReal_def, div_self hG, div_self hF]

/-- Positivity of `ProbabilityTheory.inverseWishartGaussianMarginalReal` under `Φ.PosDef` and
`(p : ℝ) - 1 < ν`. -/
theorem inverseWishartGaussianMarginalReal_pos {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    0 < inverseWishartGaussianMarginalReal ν Φ m x := by
  have hΦ' : (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
  rw [inverseWishartGaussianMarginalReal_def]
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (div_pos ?_ ?_)) (div_pos ?_ ?_)
  · exact multivariateGamma_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · exact multivariateGamma_pos (by linarith)
  · exact Real.rpow_pos_of_pos hΦ.det_pos _
  · exact Real.rpow_pos_of_pos hΦ'.det_pos _

/-- **Pointwise Inverse-Wishart--Gaussian density factorization** on the entire symmetric matrix
subspace `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`: for every `B`,
$f_{\mathcal{W}^{-1}}(\nu, \Phi; B) \prod_{i=1}^m \varphi_{0, B}(x_i)
  = p_{\mathrm{marg}}(\nu, \Phi; x)\, f_{\mathcal{W}^{-1}}(\nu + m, \Phi + S; B)$
where $S = \sum_{i=1}^m x_i x_i^\top$. -/
theorem inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p))
    (B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    inverseWishartPDFReal ν Φ B *
        ∏ i : Fin m, multivariateGaussianPDFReal 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i) =
      inverseWishartGaussianMarginalReal ν Φ m x *
        inverseWishartPDFReal (ν + m)
          (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)) B := by
  by_cases hB : (B : Matrix (Fin p) (Fin p) ℝ).PosDef
  · set Bm : Matrix (Fin p) (Fin p) ℝ := (B : Matrix (Fin p) (Fin p) ℝ)
    set S : Matrix (Fin p) (Fin p) ℝ := (wishartGram x : Matrix (Fin p) (Fin p) ℝ)
    have hΦ' : (Φ + S).PosDef := hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
    have hG1 : multivariateGamma p (ν / 2) ≠ 0 := multivariateGamma_ne_zero (by linarith)
    have hG2 : multivariateGamma p ((ν + (m : ℝ)) / 2) ≠ 0 :=
      multivariateGamma_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hpow2_2 : (2 : ℝ) ^ ((ν + (m : ℝ)) * (p : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    have hdetΦ' : (Φ + S).det ^ ((ν + (m : ℝ)) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hΦ'.det_pos _).ne'
    have hprod_gauss :
        ∏ i : Fin m, multivariateGaussianPDFReal 0 Bm (x i) =
          (2 * Real.pi) ^ (-((m : ℝ) * (p : ℝ) / 2)) * Bm.det ^ (-((m : ℝ) / 2)) *
            Real.exp (-Matrix.trace (S * Bm⁻¹) / 2) := by
      simp_rw [multivariateGaussianPDFReal_def, sub_zero, Fintype.card_fin]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_fin, ← Real.exp_sum]
      have h2π : ((2 * Real.pi) ^ (-(p : ℝ) / 2)) ^ m =
          (2 * Real.pi) ^ (-((m : ℝ) * (p : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hBdet : (Bm.det ^ (-(1 : ℝ) / 2)) ^ m = Bm.det ^ (-((m : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB.det_pos.le]
        congr 1; ring
      have hexp : ∑ i : Fin m, -⟪x i, Bm⁻¹.toEuclideanLin (x i)⟫ / 2 =
          -Matrix.trace (S * Bm⁻¹) / 2 := by
        rw [← Finset.sum_div, Matrix.trace_mul_comm S Bm⁻¹,
          trace_mul_coe_wishartGram Bm⁻¹ x, Finset.sum_neg_distrib]
      rw [h2π, hBdet, hexp]
    have hBdet_comb :
        Bm.det ^ (-((ν + (p : ℝ) + 1) / 2)) * Bm.det ^ (-((m : ℝ) / 2)) =
          Bm.det ^ (-((ν + (m : ℝ) + (p : ℝ) + 1) / 2)) := by
      rw [← Real.rpow_add hB.det_pos]
      congr 1; ring
    have h2π_split :
        (2 * Real.pi) ^ (-((m : ℝ) * (p : ℝ) / 2)) =
          (2 : ℝ) ^ (-((m : ℝ) * (p : ℝ) / 2)) * Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) :=
      Real.mul_rpow two_pos.le Real.pi_pos.le
    have h2_comb :
        (2 : ℝ) ^ (-((m : ℝ) * (p : ℝ) / 2)) / (2 : ℝ) ^ (ν * (p : ℝ) / 2) =
          ((2 : ℝ) ^ ((ν + (m : ℝ)) * (p : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_sub two_pos, ← Real.rpow_neg two_pos.le]
      congr 1; ring
    have hexp_comb :
        Real.exp (-Matrix.trace (Φ * Bm⁻¹) / 2) * Real.exp (-Matrix.trace (S * Bm⁻¹) / 2) =
          Real.exp (-Matrix.trace ((Φ + S) * Bm⁻¹) / 2) := by
      rw [← Real.exp_add, Matrix.add_mul, Matrix.trace_add]
      congr 1; ring
    rw [inverseWishartPDFReal_of_posDef ν Φ hB,
      inverseWishartPDFReal_of_posDef (ν + m) (Φ + S) hB,
      inverseWishartGaussianMarginalReal_def, hprod_gauss, h2π_split]
    calc (Φ.det ^ (ν / 2) * Bm.det ^ (-((ν + (p : ℝ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Φ * Bm⁻¹) / 2) /
          ((2 : ℝ) ^ (ν * (p : ℝ) / 2) * multivariateGamma p (ν / 2))) *
          ((2 : ℝ) ^ (-((m : ℝ) * (p : ℝ) / 2)) * Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) *
            Bm.det ^ (-((m : ℝ) / 2)) * Real.exp (-Matrix.trace (S * Bm⁻¹) / 2))
        = (Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) * Φ.det ^ (ν / 2) /
              multivariateGamma p (ν / 2)) *
            ((2 : ℝ) ^ (-((m : ℝ) * (p : ℝ) / 2)) / (2 : ℝ) ^ (ν * (p : ℝ) / 2)) *
            (Bm.det ^ (-((ν + (p : ℝ) + 1) / 2)) * Bm.det ^ (-((m : ℝ) / 2))) *
            (Real.exp (-Matrix.trace (Φ * Bm⁻¹) / 2) *
              Real.exp (-Matrix.trace (S * Bm⁻¹) / 2)) := by ring
      _ = (Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) * Φ.det ^ (ν / 2) /
              multivariateGamma p (ν / 2)) *
            ((2 : ℝ) ^ ((ν + (m : ℝ)) * (p : ℝ) / 2))⁻¹ *
            Bm.det ^ (-((ν + (m : ℝ) + (p : ℝ) + 1) / 2)) *
            Real.exp (-Matrix.trace ((Φ + S) * Bm⁻¹) / 2) := by
          rw [h2_comb, hBdet_comb, hexp_comb]
      _ = Real.pi ^ (-((m : ℝ) * (p : ℝ) / 2)) *
            (multivariateGamma p ((ν + (m : ℝ)) / 2) / multivariateGamma p (ν / 2)) *
            (Φ.det ^ (ν / 2) / (Φ + S).det ^ ((ν + (m : ℝ)) / 2)) *
            ((Φ + S).det ^ ((ν + (m : ℝ)) / 2) *
              Bm.det ^ (-((ν + (m : ℝ) + (p : ℝ) + 1) / 2)) *
              Real.exp (-Matrix.trace ((Φ + S) * Bm⁻¹) / 2) /
            ((2 : ℝ) ^ ((ν + (m : ℝ)) * (p : ℝ) / 2) *
              multivariateGamma p ((ν + (m : ℝ)) / 2))) := by
          field_simp [hG1, hG2, hpow2_2, hdetΦ']
  · simp [hB]

/-- Every valid Inverse-Wishart density integrates to `1` against `TauCeti.symmetricLebesgue`. -/
private theorem integral_inverseWishartPDFReal_eq_one {p : ℕ} {ν : ℝ} {Φ : Matrix (Fin p) (Fin p) ℝ}
    (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        inverseWishartPDFReal ν Φ B ∂symmetricLebesgue p = 1 := by
  have : IsProbabilityMeasure (inverseWishartMeasure ν Φ) :=
    isProbabilityMeasure_inverseWishartMeasure hΦ hν
  have hlint : ∫⁻ B, inverseWishartPDF ν Φ B ∂symmetricLebesgue p = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← inverseWishartMeasure_of_posDef hΦ hν, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (inverseWishartPDFReal_nonneg hΦ hν))
      (measurable_inverseWishartPDFReal ν Φ).aestronglyMeasurable]
  simp_rw [← inverseWishartPDF_def]
  rw [hlint, ENNReal.toReal_one]

/-- **Bochner marginalization of the Inverse-Wishart--Gaussian joint density**: integrating against
`TauCeti.symmetricLebesgue` gives the exact marginal matrix-$t$ density
`ProbabilityTheory.inverseWishartGaussianMarginalReal`. -/
theorem integral_inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        inverseWishartPDFReal ν Φ B *
          ∏ i : Fin m, multivariateGaussianPDFReal 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)
        ∂symmetricLebesgue p =
      inverseWishartGaussianMarginalReal ν Φ m x := by
  have hΦ' : (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
  have hν' : (p : ℝ) - 1 < ν + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simp_rw [inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal hΦ hν]
  rw [integral_const_mul, integral_inverseWishartPDFReal_eq_one hΦ' hν', mul_one]

/-- Measurability of `B ↦ multivariateGaussianPDFReal μ B x` on the symmetric matrix subspace. -/
theorem measurable_multivariateGaussianPDFReal_selfAdjoint {p : ℕ}
    (μ x : EuclideanSpace ℝ (Fin p)) :
    Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      multivariateGaussianPDFReal μ (B : Matrix (Fin p) (Fin p) ℝ) x := by
  have hB : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) := measurable_subtype_coe
  have hdet : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hB
  have hinv : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
    measurable_matrix_inv.comp hB
  have hquad : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪x - μ, (B : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (x - μ)⟫ := by
    have heq : ∀ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        ⟪x - μ, (B : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (x - μ)⟫ =
          ∑ a : Fin p, ∑ b : Fin p,
            (B : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b * (x - μ) b * (x - μ) a := by
      intro B
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp_rw [heq]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      ((hinv.eval_matrix (i := a) (j := b)).mul measurable_const).mul measurable_const
  simp_rw [multivariateGaussianPDFReal_def]
  have hrpow : Measurable fun z : ℝ × ℝ ↦ z.1 ^ z.2 := by fun_prop
  exact (measurable_const.mul (hrpow.comp (hdet.prodMk measurable_const))).mul
    (Real.measurable_exp.comp ((hquad.neg).div_const 2))

/-- Measurability of `B ↦ multivariateGaussianPDF μ B x` on the symmetric matrix subspace. -/
theorem measurable_multivariateGaussianPDF_selfAdjoint {p : ℕ}
    (μ x : EuclideanSpace ℝ (Fin p)) :
    Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      multivariateGaussianPDF μ (B : Matrix (Fin p) (Fin p) ℝ) x := by
  simp_rw [multivariateGaussianPDF_def]
  exact (measurable_multivariateGaussianPDFReal_selfAdjoint μ x).ennreal_ofReal

private lemma prod_multivariateGaussianPDF_eq_ofReal {p m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin p))
    (B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i) =
      ENNReal.ofReal
        (∏ i : Fin m, multivariateGaussianPDFReal 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)) := by
  simp_rw [multivariateGaussianPDF_def]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    multivariateGaussianPDFReal_nonneg 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)]

/-- **Unnormalized Inverse-Wishart--Gaussian posterior density identity**: weighting the prior
$\mathcal{W}^{-1}(\nu, \Phi)$ by the centered Gaussian product likelihood yields the marginal
constant times $\mathcal{W}^{-1}(\nu + m, \Phi + \sum_{i=1}^m x_i x_i^\top)$. -/
theorem withDensity_inverseWishartMeasure_prod_multivariateGaussianPDF {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    (inverseWishartMeasure ν Φ).withDensity
        (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)) =
      ENNReal.ofReal (inverseWishartGaussianMarginalReal ν Φ m x) •
        inverseWishartMeasure (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)) := by
  have hΦ' : (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
  have hν' : (p : ℝ) - 1 < ν + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmarg_nn : 0 ≤ inverseWishartGaussianMarginalReal ν Φ m x :=
    (inverseWishartGaussianMarginalReal_pos hΦ hν x).le
  have hmeas_prod : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i) :=
    Finset.measurable_prod _ fun i _ ↦ measurable_multivariateGaussianPDF_selfAdjoint 0 (x i)
  have hmeas_post : Measurable
      (inverseWishartPDF (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ))) :=
    measurable_inverseWishartPDF _ _
  have hfac :
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          inverseWishartPDF ν Φ B *
            ∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)) =
        inverseWishartPDF (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)) *
          fun _ ↦ ENNReal.ofReal (inverseWishartGaussianMarginalReal ν Φ m x) := by
    funext B
    rw [Pi.mul_apply, prod_multivariateGaussianPDF_eq_ofReal, inverseWishartPDF_def,
      ← ENNReal.ofReal_mul (inverseWishartPDFReal_nonneg hΦ hν B),
      inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal hΦ hν x B,
      ENNReal.ofReal_mul hmarg_nn, mul_comm, inverseWishartPDF_def]
  rw [inverseWishartMeasure_of_posDef hΦ hν, inverseWishartMeasure_of_posDef hΦ' hν',
    ← withDensity_mul _ (measurable_inverseWishartPDF ν Φ) hmeas_prod]
  change (symmetricLebesgue p).withDensity
      (fun B ↦ inverseWishartPDF ν Φ B *
        ∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i)) = _
  rw [hfac, withDensity_mul _ hmeas_post measurable_const, withDensity_const]

/-- **Lebesgue integral of the Gaussian product likelihood against the Inverse-Wishart prior**:
equals `ENNReal.ofReal (inverseWishartGaussianMarginalReal ν Φ m x)`. -/
theorem lintegral_inverseWishartMeasure_prod_multivariateGaussianPDF {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    ∫⁻ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i))
      ∂inverseWishartMeasure ν Φ =
      ENNReal.ofReal (inverseWishartGaussianMarginalReal ν Φ m x) := by
  have hΦ' : (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
  have hν' : (p : ℝ) - 1 < ν + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have : IsProbabilityMeasure
      (inverseWishartMeasure (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ))) :=
    isProbabilityMeasure_inverseWishartMeasure hΦ' hν'
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_inverseWishartMeasure_prod_multivariateGaussianPDF hΦ hν x,
    smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- **Measure-level Inverse-Wishart--Gaussian posterior conjugacy**: normalizing the likelihood-
weighted Inverse-Wishart prior yields $\mathcal{W}^{-1}(\nu + m, \Phi + \sum_{i=1}^m x_i x_i^\top)$.
-/
theorem posterior_inverseWishartMeasure {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    (((inverseWishartMeasure ν Φ).withDensity
        (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0
          (B : Matrix (Fin p) (Fin p) ℝ) (x i))) Set.univ)⁻¹ •
      (inverseWishartMeasure ν Φ).withDensity
        (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0
          (B : Matrix (Fin p) (Fin p) ℝ) (x i)) =
      inverseWishartMeasure (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)) := by
  have hΦ' : (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    hΦ.add_posSemidef (posSemidef_coe_wishartGram x)
  have hν' : (p : ℝ) - 1 < ν + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have : IsProbabilityMeasure
      (inverseWishartMeasure (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ))) :=
    isProbabilityMeasure_inverseWishartMeasure hΦ' hν'
  have hc0 : ENNReal.ofReal (inverseWishartGaussianMarginalReal ν Φ m x) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inverseWishartGaussianMarginalReal_pos hΦ hν x)).ne'
  rw [withDensity_inverseWishartMeasure_prod_multivariateGaussianPDF hΦ hν x,
    smul_apply, smul_eq_mul, measure_univ, mul_one, ← smul_assoc, smul_eq_mul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

/-- Alternate posterior normalization identity stated with the inverse marginal `lintegral`. -/
theorem inv_lintegral_smul_withDensity_inverseWishartMeasure {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    (∫⁻ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (∏ i : Fin m, multivariateGaussianPDF 0 (B : Matrix (Fin p) (Fin p) ℝ) (x i))
      ∂inverseWishartMeasure ν Φ)⁻¹ •
      (inverseWishartMeasure ν Φ).withDensity
        (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0
          (B : Matrix (Fin p) (Fin p) ℝ) (x i)) =
      inverseWishartMeasure (ν + m) (Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ)) := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact posterior_inverseWishartMeasure hΦ hν x

/-- **Posterior mean of the Inverse-Wishart--Gaussian model**: when $\nu + m > p + 1$, the
posterior expectation of the covariance matrix is $(\nu + m - p - 1)^{-1}(\Phi + S)$. -/
theorem integral_id_posterior_inverseWishartMeasure {p m : ℕ} {ν : ℝ}
    {Φ : Matrix (Fin p) (Fin p) ℝ} (hΦ : Φ.PosDef) (hν : (p : ℝ) - 1 < ν)
    (hνm : (p : ℝ) + 1 < ν + (m : ℝ)) (x : Fin m → EuclideanSpace ℝ (Fin p)) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ), B
      ∂((((inverseWishartMeasure ν Φ).withDensity
          (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0
            (B : Matrix (Fin p) (Fin p) ℝ) (x i))) Set.univ)⁻¹ •
        (inverseWishartMeasure ν Φ).withDensity
          (fun B ↦ ∏ i : Fin m, multivariateGaussianPDF 0
            (B : Matrix (Fin p) (Fin p) ℝ) (x i))) =
      (ν + (m : ℝ) - (p : ℝ) - 1)⁻¹ •
        (⟨Φ + (wishartGram x : Matrix (Fin p) (Fin p) ℝ),
          Matrix.isHermitian_iff_isSelfAdjoint.1
            (hΦ.add_posSemidef (posSemidef_coe_wishartGram x)).1⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) := by
  rw [posterior_inverseWishartMeasure hΦ hν x]
  exact integral_id_inverseWishartMeasure (hΦ.add_posSemidef (posSemidef_coe_wishartGram x)) hνm

end InverseWishartGaussianConjugacy

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NontrivialWitnesses

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` with two orthonormal sample vectors
$x_0 = (1, 0)$, $x_1 = (0, 1)$, prior parameters $\nu = 3$, $\Phi = I_2$, and evaluation point
$B_1 = I_2$: verifies $\widehat{\Sigma} = \frac{1}{2} I_2 \succ 0$, strict Gaussian MLE
suboptimality of $I_2$, exact marginal constant $3 / (64 \pi^2)$, pointwise density factorization,
conjugate posterior $\mathcal{W}^{-1}(5, 2 I_2)$, and posterior mean $I_2$. -/
theorem exists_fin_two_centeredGaussian_mle_and_inverseWishart_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let Shat := sampleSecondMoment (fun i ↦ (x i).ofLp)
    let B₁ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
    Shat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      Shat.PosDef ∧
      centeredGaussianLogLik (1 : Matrix (Fin 2) (Fin 2) ℝ) x <
        centeredGaussianLogLik Shat x ∧
      (∏ i : Fin 2, multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) (x i) <
        ∏ i : Fin 2, multivariateGaussianPDFReal 0 Shat (x i)) ∧
      inverseWishartGaussianMarginalReal 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 x =
        3 / (64 * Real.pi ^ 2) ∧
      inverseWishartPDFReal 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁ *
          ∏ i : Fin 2, multivariateGaussianPDFReal 0 (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (x i) =
        (3 / (64 * Real.pi ^ 2)) *
          inverseWishartPDFReal 5 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) B₁ ∧
      ((((inverseWishartMeasure 3 (1 : Matrix (Fin 2) (Fin 2) ℝ)).withDensity
          (fun B ↦ ∏ i : Fin 2, multivariateGaussianPDF 0
            (B : Matrix (Fin 2) (Fin 2) ℝ) (x i))) Set.univ)⁻¹ •
        (inverseWishartMeasure 3 (1 : Matrix (Fin 2) (Fin 2) ℝ)).withDensity
          (fun B ↦ ∏ i : Fin 2, multivariateGaussianPDF 0
            (B : Matrix (Fin 2) (Fin 2) ℝ) (x i)) =
        inverseWishartMeasure 5 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      ∫ B, B ∂inverseWishartMeasure 5 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = B₁ := by
  intro x Shat B₁
  have hShat_eq : Shat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Shat, sampleSecondMoment_apply, finiteMean_eq_inv_smul_sum, x, Fin.sum_univ_two]
  have hShat_pd : Shat.PosDef := by
    rw [hShat_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Shat := by
    intro h
    have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Shat 0 0 := congrFun (congrFun h 0) 0
    rw [hShat_eq] at h00
    norm_num at h00
  have hgram : (wishartGram x : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_wishartGram, Fin.sum_univ_two, x]
  have hΦsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (wishartGram x : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram, two_smul]
  have hmarg : inverseWishartGaussianMarginalReal 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 x =
      3 / (64 * Real.pi ^ 2) := by
    rw [inverseWishartGaussianMarginalReal_def, hΦsum]
    push_cast
    have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
      have h := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
      norm_num at h ⊢
      exact h
    have hG32_ne : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hdet2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      norm_num
    have h4pow : (4 : ℝ) ^ ((3 + (2 : ℝ)) / 2) = 32 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hdet2, Matrix.det_one, Real.one_rpow, h4pow]
    simp only [multivariateGamma_def, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    norm_num [Real.Gamma_one, Real.Gamma_two]
    rw [hG52]
    have hpi : (Real.pi ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    field_simp [hpi, hpi2, hG32_ne]
    norm_num
  have hfac := inverseWishartPDFReal_mul_prod_multivariateGaussianPDFReal
    (p := 2) (m := 2) (ν := 3) Matrix.PosDef.one (by norm_num) x B₁
  have hpost := posterior_inverseWishartMeasure (p := 2) (m := 2) (ν := 3)
    Matrix.PosDef.one (by norm_num) x
  have hmean := integral_id_inverseWishartMeasure (p := 2) (n := 5)
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)) (by norm_num)
  rw [hΦsum] at hfac hpost
  rw [show (3 : ℝ) + ((2 : ℕ) : ℝ) = 5 by norm_num] at hpost
  norm_num at hfac hmean
  refine ⟨hShat_eq, hShat_pd,
    centeredGaussianLogLik_lt_sampleSecondMoment Matrix.PosDef.one hShat_pd hne,
    prod_multivariateGaussianPDFReal_lt_sampleSecondMoment Matrix.PosDef.one hShat_pd hne,
    hmarg, ?_, ?_, ?_⟩
  · simpa [hmarg] using hfac
  · simpa using hpost
  · rw [hmean]
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁]

/-- Sharpness witness for `S.PosDef` in
`ProbabilityTheory.centeredGaussianLogLik_le_sampleSecondMoment`: at `S = -1` on
`EuclideanSpace ℝ (Fin 2)`, `0 < S.det` holds (since `(-1 : ℝ) ^ 2 = 1`), yet `S` is not positive
definite and `centeredGaussianLogLik (-1) x` strictly exceeds `centeredGaussianLogLik Shat x`. -/
theorem not_centeredGaussianLogLik_le_of_neg_one_fin_two :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let Shat := sampleSecondMoment (fun i ↦ (x i).ofLp)
    let Sneg : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    0 < Sneg.det ∧ ¬ Sneg.PosDef ∧
      centeredGaussianLogLik Shat x < centeredGaussianLogLik Sneg x := by
  intro x Shat Sneg
  have hShat_eq : Shat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Shat, sampleSecondMoment_apply, finiteMean_eq_inv_smul_sum, x, Fin.sum_univ_two]
  have hdet_neg : Sneg.det = 1 := by
    simp [Sneg, Matrix.det_neg]
  have hnot_pd : ¬ Sneg.PosDef := by
    intro h
    have h00 : 0 < Sneg 0 0 := h.diag_pos
    simp only [Sneg, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    linarith
  have hdet_hat : Shat.det = 1 / 4 := by
    rw [hShat_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have htr_hat : (Shat⁻¹ * Shat).trace = 2 := by
    have hpd : Shat.PosDef := by rw [hShat_eq]; exact Matrix.PosDef.one.smul (by norm_num)
    rw [Matrix.nonsing_inv_mul Shat (isUnit_iff_ne_zero.2 hpd.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr_neg : (Sneg⁻¹ * Shat).trace = -1 := by
    have hinv : Sneg⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp [Sneg])
    rw [hinv, neg_mul, Matrix.trace_neg, hShat_eq, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hlik_hat : centeredGaussianLogLik Shat x =
      -(2 * Real.log (2 * Real.pi)) + Real.log 4 - 2 := by
    rw [centeredGaussianLogLik_eq (by rw [hdet_hat]; norm_num), hdet_hat, htr_hat]
    simp only [Fintype.card_fin, Nat.cast_ofNat,
      Real.log_div one_ne_zero (by norm_num : (4 : ℝ) ≠ 0), Real.log_one]
    ring
  have hlik_neg : centeredGaussianLogLik Sneg x = -(2 * Real.log (2 * Real.pi)) + 1 := by
    rw [centeredGaussianLogLik_eq (by rw [hdet_neg]; norm_num), hdet_neg, htr_neg]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Real.log_one]
    ring
  have hlog4 : Real.log 4 < 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (2 : ℕ) := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  refine ⟨by rw [hdet_neg]; norm_num, hnot_pd, ?_⟩
  rw [hlik_hat, hlik_neg]
  linarith

end NontrivialWitnesses

end ProbabilityTheory
