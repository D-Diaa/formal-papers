/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Moments.Covariance

/-!
# Deviance Targets, Optimism Penalties, and Euclidean Nearest-Point Projections

This module formalizes the expected deviance target, Cavanaugh's oracle unbiased criterion,
generalized Akaike information criteria (covariance optimism penalties), whitening invariance,
Euclidean nearest-point projection optimism inequalities, exact finite-sample Gaussian unbiasedness,
and orthogonal affine subspace projection recovery:

1. **Expected deviance, Akaike target, Cavanaugh's unbiased criterion, and classical AIC**:
   `expectedDeviance`, `aicTarget`, `cavanaughUnbiasedIC`, `classicalAIC`, and exact oracle
   unbiasedness `integral_cavanaughUnbiasedIC_eq_aicTarget`.
2. **Generalized AIC, effective parameters, and whitening invariance**:
   `aicgBiasCorrection`, `effectiveParamCount`, `generalizedAIC`, `whitenedBiasCorrection`,
   `whitenedAIC`, the difference-of-quadratics representation `generalizedAIC_eq_sub_quadForm`,
   and whitening invariance `aicgBiasCorrection_eq_whitenedBiasCorrection` with Mahalanobis norm
   identity `norm_whitened_sub_sq_eq_quadForm`.
3. **Euclidean nearest-point projection optimism inequality**:
   `IsNearestPointOn`, pointwise lower bounds `half_norm_sub_sq_le_inner_of_isNearestPointOn` and
   `inner_nonneg_of_isNearestPointOn`, and integral consequences
   `whitenedBiasCorrection_nonneg_of_ae_isNearestPointOn` and
   `integral_norm_sub_sq_le_whitenedBiasCorrection`.
4. **Exact finite-sample Gaussian unbiasedness and affine subspace recovery**:
   `integral_generalizedAIC_eq_aicTarget_of_quadratic`,
   `integral_generalizedAIC_eq_aicTarget_multivariateGaussian`,
   `isNearestPointOn_affineSubspace_starProjection`,
   `whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank`,
   `effectiveParamCount_affineSubspace_eq_finrank`, and specializations to `⊥` and `⊤`.

## Main definitions

* `PaperLib.ProbabilityTheory.expectedDeviance`, `PaperLib.ProbabilityTheory.aicTarget`,
  `PaperLib.ProbabilityTheory.cavanaughUnbiasedIC`, `PaperLib.ProbabilityTheory.classicalAIC`.
* `PaperLib.ProbabilityTheory.aicgBiasCorrection`, `PaperLib.ProbabilityTheory.effectiveParamCount`,
  `PaperLib.ProbabilityTheory.generalizedAIC`, `PaperLib.ProbabilityTheory.whitenedBiasCorrection`,
  `PaperLib.ProbabilityTheory.whitenedAIC`.
* `PaperLib.ProbabilityTheory.IsNearestPointOn`.

## Main results

* `PaperLib.ProbabilityTheory.integral_cavanaughUnbiasedIC_eq_aicTarget`.
* `PaperLib.ProbabilityTheory.generalizedAIC_eq_sub_quadForm`,
  `PaperLib.ProbabilityTheory.aicgBiasCorrection_eq_whitenedBiasCorrection`,
  `PaperLib.ProbabilityTheory.norm_whitened_sub_sq_eq_quadForm`.
* `PaperLib.ProbabilityTheory.half_norm_sub_sq_le_inner_of_isNearestPointOn`,
  `PaperLib.ProbabilityTheory.inner_nonneg_of_isNearestPointOn`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_nonneg_of_ae_isNearestPointOn`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_sq_le_whitenedBiasCorrection`.
* `PaperLib.ProbabilityTheory.integral_generalizedAIC_eq_aicTarget_of_quadratic`,
  `PaperLib.ProbabilityTheory.integral_generalizedAIC_eq_aicTarget_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.isNearestPointOn_affineSubspace_starProjection`,
  `PaperLib.ProbabilityTheory.eq_affineSubspace_starProjection_of_isNearestPointOn`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank`,
  `PaperLib.ProbabilityTheory.generalizedAIC_affineSubspace_eq_classicalAIC`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_affineSubspace_bot`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_affineSubspace_top`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_const_eq_zero`,
  `PaperLib.ProbabilityTheory.whitenedBiasCorrection_id_eq_two_mul_card`,
  `PaperLib.ProbabilityTheory.exists_whitenedBiasCorrection_affineSubspace_fin2`.

## References

* H. Akaike, *A new look at the statistical model identification*, IEEE Trans. Automat. Control
  19 (1974), 716–723, DOI 10.1109/tac.1974.1100705.
* J. E. Cavanaugh, *Unifying the derivations for the Akaike and corrected Akaike information
  criteria*, Statist. Probab. Lett. 33 (1997), 201–208, DOI 10.1016/s0167-7152(96)00128-9.
* B. Efron, *The estimation of prediction error: covariance penalties and cross-validation*,
  J. Amer. Statist. Assoc. 99 (2004), 619–632, DOI 10.1198/016214504000000692.
* S. Konishi and G. Kitagawa, *Information Criteria and Statistical Modeling*, Springer, 2008,
  DOI 10.1007/978-0-387-71887-3.
* J. Ye, *On measuring and correcting the effects of data mining and model selection*,
  J. Amer. Statist. Assoc. 93 (1998), 120–131, DOI 10.1080/01621459.1998.10474094.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped MatrixOrder NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Expected Deviance, Akaike Target, Cavanaugh's Criterion, and Classical AIC -/

section DevianceAndTargets

variable {Θ Ω : Type*}

/-- Classical Akaike information criterion `-2 * logLik (θHat ω) ω + 2 * d` for nominal model
dimension `d : ℕ`. -/
def classicalAIC (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) (d : ℕ) (ω : Ω) : ℝ :=
  -2 * logLik (θHat ω) ω + 2 * (d : ℝ)

/-- Definitional unfolding of `classicalAIC`. -/
theorem classicalAIC_def (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) (d : ℕ) :
    classicalAIC logLik θHat d = fun ω ↦ -2 * logLik (θHat ω) ω + 2 * (d : ℝ) := by rfl

@[simp, grind =]
theorem classicalAIC_apply (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) (d : ℕ) (ω : Ω) :
    classicalAIC logLik θHat d ω = -2 * logLik (θHat ω) ω + 2 * (d : ℝ) := by rfl

section MeasurableOmega

variable [MeasurableSpace Ω]

/-- Expected deviance `∫ ω, -2 * logLik θ ω ∂P₀` of a fixed parameter `θ : Θ` under `P₀`. -/
def expectedDeviance (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θ : Θ) : ℝ :=
  ∫ ω, -2 * logLik θ ω ∂P₀

/-- Definitional unfolding of `expectedDeviance`. -/
theorem expectedDeviance_def (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) :
    expectedDeviance P₀ logLik = fun θ ↦ ∫ ω, -2 * logLik θ ω ∂P₀ := by rfl

@[simp, grind =]
theorem expectedDeviance_apply (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θ : Θ) :
    expectedDeviance P₀ logLik θ = ∫ ω, -2 * logLik θ ω ∂P₀ := by rfl

/-- Akaike target `∫ ω, expectedDeviance P₀ logLik (θHat ω) ∂P₀`: the expected out-of-sample
deviance evaluated at the estimator `θHat`. -/
def aicTarget (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) : ℝ :=
  ∫ ω, expectedDeviance P₀ logLik (θHat ω) ∂P₀

/-- Definitional unfolding of `aicTarget` as a function of `θHat`. -/
theorem aicTarget_def (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) :
    aicTarget P₀ logLik = fun θHat ↦ ∫ ω, expectedDeviance P₀ logLik (θHat ω) ∂P₀ := by rfl

@[simp, grind =]
theorem aicTarget_apply (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) :
    aicTarget P₀ logLik θHat = ∫ ω, expectedDeviance P₀ logLik (θHat ω) ∂P₀ := by rfl

/-- Cavanaugh's oracle unbiased information criterion
`-2 * logLik (θHat ω) ω + aicTarget P₀ logLik θHat - ∫ ω', -2 * logLik (θHat ω') ω' ∂P₀`. -/
def cavanaughUnbiasedIC (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) (ω : Ω) : ℝ :=
  -2 * logLik (θHat ω) ω + aicTarget P₀ logLik θHat - ∫ ω', -2 * logLik (θHat ω') ω' ∂P₀

/-- Definitional unfolding of `cavanaughUnbiasedIC`. -/
theorem cavanaughUnbiasedIC_def (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) :
    cavanaughUnbiasedIC P₀ logLik θHat = fun ω ↦
      -2 * logLik (θHat ω) ω + aicTarget P₀ logLik θHat -
        ∫ ω', -2 * logLik (θHat ω') ω' ∂P₀ := by rfl

@[simp, grind =]
theorem cavanaughUnbiasedIC_apply (P₀ : Measure Ω) (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ) (ω : Ω) :
    cavanaughUnbiasedIC P₀ logLik θHat ω =
      -2 * logLik (θHat ω) ω + aicTarget P₀ logLik θHat -
        ∫ ω', -2 * logLik (θHat ω') ω' ∂P₀ := by rfl

/-- Oracle unbiasedness of Cavanaugh's criterion: when `P₀` is a probability measure and the
in-sample log-likelihood `ω ↦ logLik (θHat ω) ω` is `P₀`-integrable, the expectation of
`cavanaughUnbiasedIC` under `P₀` equals `aicTarget P₀ logLik θHat`. -/
theorem integral_cavanaughUnbiasedIC_eq_aicTarget (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (logLik : Θ → Ω → ℝ) (θHat : Ω → Θ)
    (hint : Integrable (fun ω ↦ logLik (θHat ω) ω) P₀) :
    ∫ ω, cavanaughUnbiasedIC P₀ logLik θHat ω ∂P₀ = aicTarget P₀ logLik θHat := by
  have hdev : Integrable (fun ω ↦ -2 * logLik (θHat ω) ω) P₀ := hint.const_mul (-2)
  have hadd : Integrable (fun ω ↦ -2 * logLik (θHat ω) ω + aicTarget P₀ logLik θHat) P₀ :=
    hdev.add (integrable_const _)
  simp_rw [cavanaughUnbiasedIC_apply]
  rw [integral_sub hadd (integrable_const _), integral_add hdev (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul]
  ring

end MeasurableOmega

end DevianceAndTargets

/-! ### 2. Generalized AIC, Effective Parameters, and Whitening Invariance -/

section GeneralizedAICAndWhitening

section Whitened

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- Whitened covariance bias correction `2 * ∫ ω, ⟪zBar ω - μ₀, μHat ω - μ₀⟫ ∂P₀` in an inner
product space `E`. -/
def whitenedBiasCorrection (P₀ : Measure Ω) (zBar μHat : Ω → E) (μ₀ : E) : ℝ :=
  2 * ∫ ω, ⟪zBar ω - μ₀, μHat ω - μ₀⟫ ∂P₀

/-- Definitional unfolding of `whitenedBiasCorrection`. -/
theorem whitenedBiasCorrection_def (P₀ : Measure Ω) (zBar μHat : Ω → E) :
    whitenedBiasCorrection P₀ zBar μHat =
      fun μ₀ ↦ 2 * ∫ ω, ⟪zBar ω - μ₀, μHat ω - μ₀⟫ ∂P₀ := by rfl

@[simp, grind =]
theorem whitenedBiasCorrection_apply (P₀ : Measure Ω) (zBar μHat : Ω → E) (μ₀ : E) :
    whitenedBiasCorrection P₀ zBar μHat μ₀ =
      2 * ∫ ω, ⟪zBar ω - μ₀, μHat ω - μ₀⟫ ∂P₀ := by rfl

/-- Whitened Akaike information criterion `-2 * logLik ω + whitenedBiasCorrection P₀ zBar μHat μ₀`.
-/
def whitenedAIC (P₀ : Measure Ω) (logLik : Ω → ℝ) (zBar μHat : Ω → E) (μ₀ : E) (ω : Ω) : ℝ :=
  -2 * logLik ω + whitenedBiasCorrection P₀ zBar μHat μ₀

/-- Definitional unfolding of `whitenedAIC`. -/
theorem whitenedAIC_def (P₀ : Measure Ω) (logLik : Ω → ℝ) (zBar μHat : Ω → E) (μ₀ : E) :
    whitenedAIC P₀ logLik zBar μHat μ₀ =
      fun ω ↦ -2 * logLik ω + whitenedBiasCorrection P₀ zBar μHat μ₀ := by rfl

@[simp, grind =]
theorem whitenedAIC_apply (P₀ : Measure Ω) (logLik : Ω → ℝ) (zBar μHat : Ω → E) (μ₀ : E) (ω : Ω) :
    whitenedAIC P₀ logLik zBar μHat μ₀ ω =
      -2 * logLik ω + whitenedBiasCorrection P₀ zBar μHat μ₀ := by rfl

end Whitened

section Euclidean

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Generalized AIC covariance optimism penalty
`2 * ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀`. -/
def aicgBiasCorrection (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) : ℝ :=
  2 * ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀

/-- Definitional unfolding of `aicgBiasCorrection`. -/
theorem aicgBiasCorrection_def (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) :
    aicgBiasCorrection P₀ n zBar θHat θ₀ = fun I₀ : Matrix ι ι ℝ ↦
      2 * ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀ := by rfl

@[simp, grind =]
theorem aicgBiasCorrection_apply (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) :
    aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ =
      2 * ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀ := by rfl

/-- Effective number of parameters `aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ / 2`. -/
def effectiveParamCount (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) : ℝ :=
  aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ / 2

/-- Definitional unfolding of `effectiveParamCount`. -/
theorem effectiveParamCount_def (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) :
    effectiveParamCount P₀ n zBar θHat θ₀ =
      fun I₀ : Matrix ι ι ℝ ↦ aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ / 2 := by rfl

@[simp, grind =]
theorem effectiveParamCount_apply (P₀ : Measure Ω) (n : ℕ) (zBar θHat : Ω → EuclideanSpace ℝ ι)
    (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) :
    effectiveParamCount P₀ n zBar θHat θ₀ I₀ =
      aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ / 2 := by rfl

/-- Generalized Akaike information criterion
`-2 * logLik (θHat ω) ω + aicgBiasCorrection P₀ n zBar θHat θ₀ I₀`. -/
def generalizedAIC (P₀ : Measure Ω) (logLik : EuclideanSpace ℝ ι → Ω → ℝ) (n : ℕ)
    (zBar θHat : Ω → EuclideanSpace ℝ ι) (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ)
    (ω : Ω) : ℝ :=
  -2 * logLik (θHat ω) ω + aicgBiasCorrection P₀ n zBar θHat θ₀ I₀

/-- Definitional unfolding of `generalizedAIC`. -/
theorem generalizedAIC_def (P₀ : Measure Ω) (logLik : EuclideanSpace ℝ ι → Ω → ℝ) (n : ℕ)
    (zBar θHat : Ω → EuclideanSpace ℝ ι) (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) :
    generalizedAIC P₀ logLik n zBar θHat θ₀ I₀ =
      fun ω ↦ -2 * logLik (θHat ω) ω + aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ := by rfl

@[simp, grind =]
theorem generalizedAIC_apply (P₀ : Measure Ω) (logLik : EuclideanSpace ℝ ι → Ω → ℝ) (n : ℕ)
    (zBar θHat : Ω → EuclideanSpace ℝ ι) (θ₀ : EuclideanSpace ℝ ι) (I₀ : Matrix ι ι ℝ) (ω : Ω) :
    generalizedAIC P₀ logLik n zBar θHat θ₀ I₀ ω =
      -2 * logLik (θHat ω) ω + aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ := by rfl

/-- Symmetric bilinear expansion of `⟪u - v, I₀ (u - v)⟫` for `I₀.IsSymm`. -/
private lemma inner_sub_toEuclideanLin_sub_of_isSymm {I₀ : Matrix ι ι ℝ} (hI : I₀.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, I₀.toEuclideanLin (u - v)⟫ =
      ⟪u, I₀.toEuclideanLin u⟫ - 2 * ⟪u, I₀.toEuclideanLin v⟫ +
        ⟪v, I₀.toEuclideanLin v⟫ := by
  have hsymm : ⟪v, I₀.toEuclideanLin u⟫ = ⟪u, I₀.toEuclideanLin v⟫ := by
    calc
      ⟪v, I₀.toEuclideanLin u⟫
          = ⟪I₀.transpose.toEuclideanLin v, u⟫ := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪I₀.toEuclideanLin v, u⟫ := by rw [hI.eq]
      _ = ⟪u, I₀.toEuclideanLin v⟫ := real_inner_comm _ _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]
  ring

/-- Difference-of-quadratics representation of `generalizedAIC`: when `I₀` is symmetric, the
scaled Fisher quadratic form of `zBar - θ₀` integrates to `Fintype.card ι`, and the quadratic and
cross inner products are `P₀`-integrable, `generalizedAIC` splits into the ambient dimension plus
the estimation quadratic risk minus the expected residual quadratic form. -/
theorem generalizedAIC_eq_sub_quadForm (P₀ : Measure Ω)
    (logLik : EuclideanSpace ℝ ι → Ω → ℝ) (n : ℕ)
    (zBar θHat : Ω → EuclideanSpace ℝ ι) (θ₀ : EuclideanSpace ℝ ι)
    {I₀ : Matrix ι ι ℝ} (hI : I₀.IsSymm)
    (htr : ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ ∂P₀ =
      (Fintype.card ι : ℝ))
    (hz : Integrable (fun ω ↦ ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫) P₀)
    (hc : Integrable (fun ω ↦ ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀)
    (hθ : Integrable (fun ω ↦ ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀) (ω : Ω) :
    generalizedAIC P₀ logLik n zBar θHat θ₀ I₀ ω =
      -2 * logLik (θHat ω) ω + (Fintype.card ι : ℝ) +
        (∫ ω', (n : ℝ) * ⟪θHat ω' - θ₀, I₀.toEuclideanLin (θHat ω' - θ₀)⟫ ∂P₀) -
        (∫ ω', (n : ℝ) * ⟪zBar ω' - θHat ω', I₀.toEuclideanLin (zBar ω' - θHat ω')⟫ ∂P₀) := by
  have hz' : Integrable (fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫) P₀ :=
    hz.const_mul (n : ℝ)
  have hc' : Integrable (fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀ :=
    hc.const_mul (n : ℝ)
  have hθ' : Integrable (fun ω ↦ (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀ :=
    hθ.const_mul (n : ℝ)
  have hpt : ∀ ω', (n : ℝ) * ⟪zBar ω' - θHat ω', I₀.toEuclideanLin (zBar ω' - θHat ω')⟫ =
      ((n : ℝ) * ⟪zBar ω' - θ₀, I₀.toEuclideanLin (zBar ω' - θ₀)⟫ -
        2 * ((n : ℝ) * ⟪zBar ω' - θ₀, I₀.toEuclideanLin (θHat ω' - θ₀)⟫)) +
        (n : ℝ) * ⟪θHat ω' - θ₀, I₀.toEuclideanLin (θHat ω' - θ₀)⟫ := fun ω' ↦ by
    have hsub : zBar ω' - θHat ω' = (zBar ω' - θ₀) - (θHat ω' - θ₀) := by abel
    rw [hsub, inner_sub_toEuclideanLin_sub_of_isSymm hI]
    ring
  have hres : ∫ ω', (n : ℝ) * ⟪zBar ω' - θHat ω', I₀.toEuclideanLin (zBar ω' - θHat ω')⟫ ∂P₀ =
      (Fintype.card ι : ℝ) - aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ +
        ∫ ω', (n : ℝ) * ⟪θHat ω' - θ₀, I₀.toEuclideanLin (θHat ω' - θ₀)⟫ ∂P₀ := by
    simp_rw [hpt]
    rw [integral_add (f := fun ω' ↦ (n : ℝ) * ⟪zBar ω' - θ₀, I₀.toEuclideanLin (zBar ω' - θ₀)⟫ -
        2 * ((n : ℝ) * ⟪zBar ω' - θ₀, I₀.toEuclideanLin (θHat ω' - θ₀)⟫))
        (hz'.sub (hc'.const_mul 2)) hθ',
      integral_sub (f := fun ω' ↦ (n : ℝ) * ⟪zBar ω' - θ₀, I₀.toEuclideanLin (zBar ω' - θ₀)⟫)
        hz' (hc'.const_mul 2),
      htr, integral_const_mul, ← aicgBiasCorrection_apply]
  rw [generalizedAIC_apply, hres]
  ring

private lemma inner_whitened_eq {R I₀ : Matrix ι ι ℝ} (hR : R.transpose * R = I₀) (n : ℕ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪√(n : ℝ) • R.toEuclideanLin u, √(n : ℝ) • R.toEuclideanLin v⟫ =
      (n : ℝ) * ⟪u, I₀.toEuclideanLin v⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  congr 1
  calc
    ⟪R.toEuclideanLin u, R.toEuclideanLin v⟫
        = ⟪u, R.transpose.toEuclideanLin (R.toEuclideanLin v)⟫ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial R,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    _ = ⟪u, (R.transpose * R).toEuclideanLin v⟫ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = ⟪u, I₀.toEuclideanLin v⟫ := by rw [hR]

/-- Whitening invariance of the generalized AIC bias correction: if `Rᵀ * R = I₀` and
`w x = √n • R x`, then `aicgBiasCorrection` in parameter coordinates coincides with
`whitenedBiasCorrection` in whitened coordinates. -/
theorem aicgBiasCorrection_eq_whitenedBiasCorrection (P₀ : Measure Ω) (n : ℕ)
    (zBar θHat : Ω → EuclideanSpace ℝ ι) (θ₀ : EuclideanSpace ℝ ι)
    {R I₀ : Matrix ι ι ℝ} (hR : R.transpose * R = I₀) :
    aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ =
      whitenedBiasCorrection P₀ (fun ω ↦ √(n : ℝ) • R.toEuclideanLin (zBar ω))
        (fun ω ↦ √(n : ℝ) • R.toEuclideanLin (θHat ω)) (√(n : ℝ) • R.toEuclideanLin θ₀) := by
  rw [aicgBiasCorrection_apply, whitenedBiasCorrection_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← smul_sub, ← smul_sub, ← map_sub, ← map_sub, inner_whitened_eq hR]

/-- Mahalanobis norm identity under whitening: if `Rᵀ * R = I₀`, then
`‖√n • R θ - √n • R s‖ ^ 2 = n * ⟪θ - s, I₀ (θ - s)⟫`. -/
theorem norm_whitened_sub_sq_eq_quadForm (n : ℕ) {R I₀ : Matrix ι ι ℝ}
    (hR : R.transpose * R = I₀) (θ s : EuclideanSpace ℝ ι) :
    ‖√(n : ℝ) • R.toEuclideanLin θ - √(n : ℝ) • R.toEuclideanLin s‖ ^ 2 =
      (n : ℝ) * ⟪θ - s, I₀.toEuclideanLin (θ - s)⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← smul_sub, ← map_sub, inner_whitened_eq hR]

end Euclidean

end GeneralizedAICAndWhitening

/-! ### 3. Euclidean Nearest-Point Projection Optimism Inequality -/

section NearestPointOptimism

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `m₀` is a nearest point on `M₀ ⊆ E` to `z : E` if `m₀ ∈ M₀` and `‖z - m₀‖ ≤ ‖z - m‖` for
all `m ∈ M₀`. -/
def IsNearestPointOn (M₀ : Set E) (z m₀ : E) : Prop :=
  m₀ ∈ M₀ ∧ ∀ m ∈ M₀, ‖z - m₀‖ ≤ ‖z - m‖

/-- Definitional unfolding of `IsNearestPointOn`. -/
theorem isNearestPointOn_def (M₀ : Set E) (z m₀ : E) :
    IsNearestPointOn M₀ z m₀ = (m₀ ∈ M₀ ∧ ∀ m ∈ M₀, ‖z - m₀‖ ≤ ‖z - m‖) := by rfl

@[grind =]
theorem isNearestPointOn_iff {M₀ : Set E} {z m₀ : E} :
    IsNearestPointOn M₀ z m₀ ↔ m₀ ∈ M₀ ∧ ∀ m ∈ M₀, ‖z - m₀‖ ≤ ‖z - m‖ := by rfl

end Seminormed

section InnerProduct

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- Pointwise Euclidean nearest-point optimism inequality: if `μ₀ ∈ M₀` and `m₀` is a nearest point
on `M₀` to `z` (without convexity assumptions on `M₀`), then
`(1 / 2) * ‖m₀ - μ₀‖ ^ 2 ≤ ⟪z - μ₀, m₀ - μ₀⟫`. -/
theorem half_norm_sub_sq_le_inner_of_isNearestPointOn {M₀ : Set E} {z m₀ μ₀ : E}
    (hμ : μ₀ ∈ M₀) (hm : IsNearestPointOn M₀ z m₀) :
    (1 / 2 : ℝ) * ‖m₀ - μ₀‖ ^ 2 ≤ ⟪z - μ₀, m₀ - μ₀⟫ := by
  have hle : ‖z - m₀‖ ≤ ‖z - μ₀‖ := hm.2 μ₀ hμ
  have hsq : ‖z - m₀‖ ^ 2 ≤ ‖z - μ₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsub : z - m₀ = (z - μ₀) - (m₀ - μ₀) := by abel
  rw [hsub, norm_sub_sq_real] at hsq
  linarith

/-- Pointwise nonnegativity of the optimism inner product `0 ≤ ⟪z - μ₀, m₀ - μ₀⟫` whenever
`μ₀ ∈ M₀` and `m₀` is a nearest point on `M₀` to `z`. -/
theorem inner_nonneg_of_isNearestPointOn {M₀ : Set E} {z m₀ μ₀ : E}
    (hμ : μ₀ ∈ M₀) (hm : IsNearestPointOn M₀ z m₀) :
    0 ≤ ⟪z - μ₀, m₀ - μ₀⟫ :=
  le_trans (by positivity) (half_norm_sub_sq_le_inner_of_isNearestPointOn hμ hm)

/-- Expected nonnegativity of `whitenedBiasCorrection` whenever `μ₀ ∈ M₀` and `μHat ω` is `P₀`-a.e.
a nearest point on `M₀` to `zBar ω`. -/
theorem whitenedBiasCorrection_nonneg_of_ae_isNearestPointOn (P₀ : Measure Ω)
    {M₀ : Set E} {zBar μHat : Ω → E} {μ₀ : E} (hμ : μ₀ ∈ M₀)
    (hae : ∀ᵐ ω ∂P₀, IsNearestPointOn M₀ (zBar ω) (μHat ω)) :
    0 ≤ whitenedBiasCorrection P₀ zBar μHat μ₀ := by
  rw [whitenedBiasCorrection_apply]
  exact mul_nonneg zero_le_two
    (integral_nonneg_of_ae (hae.mono fun _ hω ↦ inner_nonneg_of_isNearestPointOn hμ hω))

/-- Expected squared estimation error is bounded above by `whitenedBiasCorrection` when `μ₀ ∈ M₀`,
`μHat ω` is `P₀`-a.e. a nearest point on `M₀` to `zBar ω`, and both integrands are `P₀`-integrable.
-/
theorem integral_norm_sub_sq_le_whitenedBiasCorrection (P₀ : Measure Ω)
    {M₀ : Set E} {zBar μHat : Ω → E} {μ₀ : E} (hμ : μ₀ ∈ M₀)
    (hae : ∀ᵐ ω ∂P₀, IsNearestPointOn M₀ (zBar ω) (μHat ω))
    (hsq : Integrable (fun ω ↦ ‖μHat ω - μ₀‖ ^ 2) P₀)
    (hinn : Integrable (fun ω ↦ ⟪zBar ω - μ₀, μHat ω - μ₀⟫) P₀) :
    ∫ ω, ‖μHat ω - μ₀‖ ^ 2 ∂P₀ ≤ whitenedBiasCorrection P₀ zBar μHat μ₀ := by
  have hle : (fun ω ↦ ‖μHat ω - μ₀‖ ^ 2) ≤ᵐ[P₀] fun ω ↦ 2 * ⟪zBar ω - μ₀, μHat ω - μ₀⟫ := by
    filter_upwards [hae] with ω hω
    linarith [half_norm_sub_sq_le_inner_of_isNearestPointOn hμ hω]
  calc
    ∫ ω, ‖μHat ω - μ₀‖ ^ 2 ∂P₀
        ≤ ∫ ω, 2 * ⟪zBar ω - μ₀, μHat ω - μ₀⟫ ∂P₀ := integral_mono_ae hsq (hinn.const_mul 2) hle
    _ = whitenedBiasCorrection P₀ zBar μHat μ₀ := by
        rw [integral_const_mul, whitenedBiasCorrection_apply]

end InnerProduct

end NearestPointOptimism

/-! ### 4. Exact Gaussian Unbiasedness and Orthogonal Affine Subspace Projection Formula -/

section GaussianUnbiasednessAndSubspace

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Exact finite-sample unbiasedness of `generalizedAIC` for quadratic-deviance likelihoods:
if `P₀` is a probability measure, `I₀` is symmetric, `zBar` has expectation `θ₀` and scaled Fisher
quadratic moment `Fintype.card ι`, and `-2 * logLik θ ω = n * ⟪zBar ω - θ, I₀ (zBar ω - θ)⟫ + c ω`
with integrable remainder `c` and integrable quadratic/cross terms in `θHat`, then
`∫ ω, generalizedAIC P₀ logLik n zBar θHat θ₀ I₀ ω ∂P₀ = aicTarget P₀ logLik θHat`. -/
theorem integral_generalizedAIC_eq_aicTarget_of_quadratic (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {logLik : EuclideanSpace ℝ ι → Ω → ℝ} {n : ℕ}
    {zBar θHat : Ω → EuclideanSpace ℝ ι} {θ₀ : EuclideanSpace ℝ ι} {I₀ : Matrix ι ι ℝ}
    {c : Ω → ℝ} (hI : I₀.IsSymm) (hz_int : Integrable zBar P₀)
    (hmean : ∫ ω, zBar ω ∂P₀ = θ₀)
    (hz_quad : Integrable (fun ω ↦ ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫) P₀)
    (htr : ∫ ω, (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ ∂P₀ =
      (Fintype.card ι : ℝ))
    (hquad : ∀ θ ω, -2 * logLik θ ω =
      (n : ℝ) * ⟪zBar ω - θ, I₀.toEuclideanLin (zBar ω - θ)⟫ + c ω)
    (hc_int : Integrable c P₀)
    (hcross : Integrable (fun ω ↦ ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀)
    (hθ_quad : Integrable (fun ω ↦ ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀) :
    ∫ ω, generalizedAIC P₀ logLik n zBar θHat θ₀ I₀ ω ∂P₀ = aicTarget P₀ logLik θHat := by
  have hz_sub : Integrable (fun ω ↦ zBar ω - θ₀) P₀ := hz_int.sub (integrable_const θ₀)
  have hz_zero : ∫ ω, (zBar ω - θ₀) ∂P₀ = 0 := by
    rw [integral_sub hz_int (integrable_const θ₀), hmean, integral_const, probReal_univ, one_smul,
      sub_self]
  have hdev_θ : ∀ θ : EuclideanSpace ℝ ι, expectedDeviance P₀ logLik θ =
      (Fintype.card ι : ℝ) + (n : ℝ) * ⟪θ - θ₀, I₀.toEuclideanLin (θ - θ₀)⟫ +
        ∫ ω', c ω' ∂P₀ := fun θ ↦ by
    let v : EuclideanSpace ℝ ι := I₀.toEuclideanLin (θ - θ₀)
    have hlin_int : Integrable (fun ω ↦ ⟪zBar ω - θ₀, v⟫) P₀ := hz_sub.inner_const v
    have hlin_zero : ∫ ω, ⟪zBar ω - θ₀, v⟫ ∂P₀ = 0 := by
      simp_rw [real_inner_comm v]
      rw [integral_inner hz_sub, hz_zero, inner_zero_right]
    have hpt : ∀ ω, -2 * logLik θ ω =
        (((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
          2 * (n : ℝ) * ⟪zBar ω - θ₀, v⟫) +
          (n : ℝ) * ⟪θ - θ₀, I₀.toEuclideanLin (θ - θ₀)⟫) + c ω := fun ω ↦ by
      have hsub : zBar ω - θ = (zBar ω - θ₀) - (θ - θ₀) := by abel
      rw [hquad θ ω, hsub, inner_sub_toEuclideanLin_sub_of_isSymm hI]
      dsimp only [v]
      ring
    have hz_n : Integrable (fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫) P₀ :=
      hz_quad.const_mul (n : ℝ)
    have hl_n : Integrable (fun ω ↦ 2 * (n : ℝ) * ⟪zBar ω - θ₀, v⟫) P₀ :=
      hlin_int.const_mul (2 * (n : ℝ))
    rw [expectedDeviance_apply]
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
          2 * (n : ℝ) * ⟪zBar ω - θ₀, v⟫) + (n : ℝ) * ⟪θ - θ₀, I₀.toEuclideanLin (θ - θ₀)⟫)
          ((hz_n.sub hl_n).add (integrable_const _)) hc_int,
      integral_add (f := fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
          2 * (n : ℝ) * ⟪zBar ω - θ₀, v⟫) (hz_n.sub hl_n) (integrable_const _),
      integral_sub (f := fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫)
        hz_n hl_n,
      htr, integral_const_mul (2 * (n : ℝ)), hlin_zero, integral_const, probReal_univ, one_smul]
    ring
  have htarget : aicTarget P₀ logLik θHat =
      (Fintype.card ι : ℝ) +
        (∫ ω, (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀) +
        ∫ ω', c ω' ∂P₀ := by
    rw [aicTarget_apply]
    simp_rw [hdev_θ]
    have hθ_n : Integrable (fun ω ↦ (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀ :=
      hθ_quad.const_mul (n : ℝ)
    rw [integral_add (f := fun ω ↦ (Fintype.card ι : ℝ) +
          (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫)
          ((integrable_const _).add hθ_n) (integrable_const _),
      integral_add (f := fun _ ↦ (Fintype.card ι : ℝ)) (integrable_const _) hθ_n,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
  have hsample_pt : ∀ ω, -2 * logLik (θHat ω) ω =
      (((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
        2 * ((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫)) +
        (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) + c ω := fun ω ↦ by
    have hsub : zBar ω - θHat ω = (zBar ω - θ₀) - (θHat ω - θ₀) := by abel
    rw [hquad (θHat ω) ω, hsub, inner_sub_toEuclideanLin_sub_of_isSymm hI]
    ring
  have hz_n : Integrable (fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫) P₀ :=
    hz_quad.const_mul (n : ℝ)
  have hc_n : Integrable (fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀ :=
    hcross.const_mul (n : ℝ)
  have hθ_n : Integrable (fun ω ↦ (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫) P₀ :=
    hθ_quad.const_mul (n : ℝ)
  have hsample_int : Integrable (fun ω ↦ -2 * logLik (θHat ω) ω) P₀ := by
    simp_rw [hsample_pt]
    exact (((hz_n.sub (hc_n.const_mul 2)).add hθ_n).add hc_int)
  have hsample_val : ∫ ω, -2 * logLik (θHat ω) ω ∂P₀ =
      (Fintype.card ι : ℝ) - aicgBiasCorrection P₀ n zBar θHat θ₀ I₀ +
        (∫ ω, (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫ ∂P₀) +
        ∫ ω', c ω' ∂P₀ := by
    simp_rw [hsample_pt]
    rw [integral_add (f := fun ω ↦ ((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
          2 * ((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫)) +
          (n : ℝ) * ⟪θHat ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫)
          ((hz_n.sub (hc_n.const_mul 2)).add hθ_n) hc_int,
      integral_add (f := fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫ -
          2 * ((n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (θHat ω - θ₀)⟫))
          (hz_n.sub (hc_n.const_mul 2)) hθ_n,
      integral_sub (f := fun ω ↦ (n : ℝ) * ⟪zBar ω - θ₀, I₀.toEuclideanLin (zBar ω - θ₀)⟫)
        hz_n (hc_n.const_mul 2),
      htr, integral_const_mul, ← aicgBiasCorrection_apply]
  simp_rw [generalizedAIC_apply]
  rw [integral_add hsample_int (integrable_const _), hsample_val, integral_const, probReal_univ,
    one_smul, htarget]
  ring

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : Ω → E} {P : Measure Ω} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω; rw [hfω, hgω])

end GaussianUnbiasednessAndSubspace

section GaussianShiftUnbiasedness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact finite-sample Gaussian unbiasedness of `generalizedAIC`: on the canonical Gaussian shift
space `P₀ = multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹)` with `I₀.PosDef` and `0 < n`, any
estimator `θHat ∈ L²(P₀)` under a quadratic-deviance log-likelihood satisfies
`∫ z, generalizedAIC P₀ logLik n id θHat θ₀ I₀ z ∂P₀ = aicTarget P₀ logLik θHat`. -/
theorem integral_generalizedAIC_eq_aicTarget_multivariateGaussian
    {θ₀ : EuclideanSpace ℝ ι} {I₀ : Matrix ι ι ℝ} {n : ℕ} (hI : I₀.PosDef) (hn : 0 < n)
    {logLik : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ}
    {θHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hquad : ∀ θ z, -2 * logLik θ z = (n : ℝ) * ⟪z - θ, I₀.toEuclideanLin (z - θ)⟫ + c z)
    (hc_int : Integrable c (multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹)))
    (hθHat : MemLp θHat 2 (multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹))) :
    ∫ z, generalizedAIC (multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹))
        logLik n id θHat θ₀ I₀ z ∂(multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹)) =
      aicTarget (multivariateGaussian θ₀ ((n : ℝ)⁻¹ • I₀⁻¹)) logLik θHat := by
  set S : Matrix ι ι ℝ := (n : ℝ)⁻¹ • I₀⁻¹
  set P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian θ₀ S
  have hI_symm : I₀.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hI.isHermitian.eq
  have hS_psd : S.PosSemidef := hI.inv.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hid_lp : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 P₀ :=
    IsGaussian.memLp_two_id
  have hz_sub : MemLp (fun z : EuclideanSpace ℝ ι ↦ z - θ₀) 2 P₀ := hid_lp.sub (memLp_const θ₀)
  have hθ_sub : MemLp (fun z : EuclideanSpace ℝ ι ↦ θHat z - θ₀) 2 P₀ := hθHat.sub (memLp_const θ₀)
  let L_I : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    I₀.toEuclideanLin.toContinuousLinearMap
  have hz_quad : Integrable (fun z ↦ ⟪z - θ₀, I₀.toEuclideanLin (z - θ₀)⟫) P₀ :=
    integrable_inner_of_memLp_two hz_sub (L_I.comp_memLp' hz_sub)
  have hcross : Integrable (fun z ↦ ⟪z - θ₀, I₀.toEuclideanLin (θHat z - θ₀)⟫) P₀ :=
    integrable_inner_of_memLp_two hz_sub (L_I.comp_memLp' hθ_sub)
  have hθ_quad : Integrable (fun z ↦ ⟪θHat z - θ₀, I₀.toEuclideanLin (θHat z - θ₀)⟫) P₀ :=
    integrable_inner_of_memLp_two hθ_sub (L_I.comp_memLp' hθ_sub)
  have hmean : ∫ z, z ∂P₀ = θ₀ := integral_id_multivariateGaussian
  have htr : ∫ z, (n : ℝ) * ⟪z - θ₀, I₀.toEuclideanLin (z - θ₀)⟫ ∂P₀ = (Fintype.card ι : ℝ) := by
    have h1 := integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P₀ hid_lp I₀
    rw [hmean, covMatrix_multivariateGaussian θ₀ hS_psd] at h1
    simp_rw [show ∀ z, ⟪z - θ₀, I₀.toEuclideanLin (z - θ₀)⟫ =
        ⟪I₀.toEuclideanLin (z - θ₀), z - θ₀⟫ from fun _ ↦ real_inner_comm _ _]
    rw [integral_const_mul, h1]
    have hu : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
    have hmul : I₀ * S = (n : ℝ)⁻¹ • (1 : Matrix ι ι ℝ) := by
      dsimp only [S]; rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hmul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne,
      one_mul]
  exact integral_generalizedAIC_eq_aicTarget_of_quadratic P₀ hI_symm
    IsGaussian.integrable_id hmean hz_quad htr hquad hc_int hcross hθ_quad

end GaussianShiftUnbiasedness

section AffineSubspaceNearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_affine_starProjection_sq (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {μ₀ z v : E} (hv : v ∈ V) :
    ‖z - (μ₀ + v)‖ ^ 2 =
      ‖z - (μ₀ + V.starProjection (z - μ₀))‖ ^ 2 + ‖V.starProjection (z - μ₀) - v‖ ^ 2 := by
  have hsub : z - (μ₀ + v) = (z - μ₀ - V.starProjection (z - μ₀)) +
      (V.starProjection (z - μ₀) - v) := by abel
  have hortho : ⟪z - μ₀ - V.starProjection (z - μ₀), V.starProjection (z - μ₀) - v⟫ = 0 := by
    rw [real_inner_comm]
    exact (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal (z - μ₀)) _
      (V.sub_mem (V.starProjection_apply_mem (z - μ₀)) hv)
  have hsub0 : z - (μ₀ + V.starProjection (z - μ₀)) = z - μ₀ - V.starProjection (z - μ₀) := by
    abel
  rw [hsub, norm_add_sq_real, hortho, hsub0]
  ring

/-- Orthogonal projection `z ↦ μ₀ + V.starProjection (z - μ₀)` is a nearest point on the affine
subspace `(μ₀ + ·) '' (V : Set E)` to `z`. -/
theorem isNearestPointOn_affineSubspace_starProjection (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (μ₀ z : E) :
    IsNearestPointOn ((μ₀ + ·) '' (V : Set E)) z (μ₀ + V.starProjection (z - μ₀)) := by
  refine ⟨⟨V.starProjection (z - μ₀), V.starProjection_apply_mem (z - μ₀), rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hsq : ‖z - (μ₀ + V.starProjection (z - μ₀))‖ ^ 2 ≤ ‖z - (μ₀ + v)‖ ^ 2 := by
    rw [norm_sub_affine_starProjection_sq V hv]
    linarith [sq_nonneg ‖V.starProjection (z - μ₀) - v‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- Uniqueness of the nearest point on the affine subspace `(μ₀ + ·) '' (V : Set E)`: every
nearest point `m₀` to `z` equals `μ₀ + V.starProjection (z - μ₀)`. -/
theorem eq_affineSubspace_starProjection_of_isNearestPointOn (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] {μ₀ z m₀ : E}
    (hm : IsNearestPointOn ((μ₀ + ·) '' (V : Set E)) z m₀) :
    m₀ = μ₀ + V.starProjection (z - μ₀) := by
  rcases hm.1 with ⟨v, hv, rfl⟩
  have hproj := isNearestPointOn_affineSubspace_starProjection V μ₀ z
  have hsq : ‖z - (μ₀ + v)‖ ^ 2 ≤ ‖z - (μ₀ + V.starProjection (z - μ₀))‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hm.2 _ hproj.1) 2
  have hv0 : ‖V.starProjection (z - μ₀) - v‖ ^ 2 ≤ 0 := by
    linarith [norm_sub_affine_starProjection_sq (μ₀ := μ₀) (z := z) V hv]
  have h0 : ‖V.starProjection (z - μ₀) - v‖ ^ 2 = 0 := le_antisymm hv0 (sq_nonneg _)
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))]

end AffineSubspaceNearestPoint

section AffineSubspaceGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the isotropic Gaussian law `multivariateGaussian μ₀ 1` on `EuclideanSpace ℝ ι`, the
whitened bias correction of orthogonal projection `z ↦ μ₀ + V.starProjection (z - μ₀)` onto the
affine subspace `μ₀ + V` equals `2 * Module.finrank ℝ V`. -/
theorem whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (μ₀ : EuclideanSpace ℝ ι) :
    whitenedBiasCorrection (multivariateGaussian μ₀ 1) id
        (fun z ↦ μ₀ + V.starProjection (z - μ₀)) μ₀ =
      2 * (Module.finrank ℝ V : ℝ) := by
  rw [whitenedBiasCorrection_apply]
  congr 1
  have hpt : ∀ z : EuclideanSpace ℝ ι,
      ⟪z - μ₀, (μ₀ + V.starProjection (z - μ₀)) - μ₀⟫ = ‖V.starProjection (z - μ₀)‖ ^ 2 := by
    intro z
    let u := z - μ₀
    let pv := V.starProjection u
    have hsplit : u = pv + Vᗮ.starProjection u :=
      (V.starProjection_add_starProjection_orthogonal u).symm
    have hortho : ⟪Vᗮ.starProjection u, pv⟫ = 0 := by
      rw [real_inner_comm]
      exact (V.mem_orthogonal _).mp (Vᗮ.starProjection_apply_mem u) _
        (V.starProjection_apply_mem u)
    change ⟪u, (μ₀ + pv) - μ₀⟫ = ‖pv‖ ^ 2
    rw [add_sub_cancel_left, hsplit, inner_add_left, hortho, add_zero, real_inner_self_eq_norm_sq]
  simp_rw [id_eq, hpt]
  have hshift : (multivariateGaussian μ₀ (1 : Matrix ι ι ℝ)).map (fun z ↦ z - μ₀) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    have hmap := map_affine_multivariateGaussian μ₀ Matrix.PosSemidef.one (1 : Matrix ι ι ℝ) (-μ₀)
    have hlin : (fun z : EuclideanSpace ℝ ι ↦ (1 : Matrix ι ι ℝ).toEuclideanLin z + -μ₀) =
        fun z ↦ z - μ₀ := by
      funext z
      simp [sub_eq_add_neg]
    rw [hlin] at hmap
    simpa [multivariateGaussian_zero_eq_map_stdGaussian_sqrt] using hmap
  have hchi : ((stdGaussian (EuclideanSpace ℝ ι)).map (fun u ↦ ‖V.starProjection u‖ ^ 2)) =
      chiSquaredMeasure (Module.finrank ℝ V) :=
    V.map_norm_sq_starProjection_stdGaussian
  calc
    ∫ z, ‖V.starProjection (z - μ₀)‖ ^ 2 ∂(multivariateGaussian μ₀ 1)
        = ∫ u, ‖V.starProjection u‖ ^ 2
            ∂((multivariateGaussian μ₀ (1 : Matrix ι ι ℝ)).map (fun z ↦ z - μ₀)) := by
          symm
          exact integral_map (Measurable.aemeasurable (by fun_prop))
            (Continuous.aestronglyMeasurable (by fun_prop))
    _ = ∫ u, ‖V.starProjection u‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) := by rw [hshift]
    _ = ∫ t, t ∂((stdGaussian (EuclideanSpace ℝ ι)).map (fun u ↦ ‖V.starProjection u‖ ^ 2)) := by
          symm
          exact integral_map (Measurable.aemeasurable (by fun_prop)) aestronglyMeasurable_id
    _ = ∫ t, t ∂(chiSquaredMeasure (Module.finrank ℝ V)) := by rw [hchi]
    _ = (Module.finrank ℝ V : ℝ) := integral_id_chiSquaredMeasure (Nat.cast_nonneg _)

/-- Under `multivariateGaussian μ₀ 1` with unit sample size `n = 1` and identity Fisher matrix
`I₀ = 1`, `generalizedAIC` for orthogonal projection onto `μ₀ + V` coincides identically with
`classicalAIC` of dimension `Module.finrank ℝ V`. -/
theorem generalizedAIC_affineSubspace_eq_classicalAIC
    (logLik : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (μ₀ z : EuclideanSpace ℝ ι) :
    generalizedAIC (multivariateGaussian μ₀ 1) logLik 1 id
        (fun w ↦ μ₀ + V.starProjection (w - μ₀)) μ₀ 1 z =
      classicalAIC logLik (fun w ↦ μ₀ + V.starProjection (w - μ₀)) (Module.finrank ℝ V) z := by
  have hbias : aicgBiasCorrection (multivariateGaussian μ₀ 1) 1 id
      (fun w ↦ μ₀ + V.starProjection (w - μ₀)) μ₀ 1 =
      whitenedBiasCorrection (multivariateGaussian μ₀ 1) id
        (fun w ↦ μ₀ + V.starProjection (w - μ₀)) μ₀ := by
    rw [aicgBiasCorrection_apply, whitenedBiasCorrection_apply]
    simp
  rw [generalizedAIC_apply, hbias, whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank,
    classicalAIC_apply]

/-- Specialization of `whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank` to `V = ⊥`
(singleton model `{μ₀}`): the bias correction vanishes (`0`). -/
theorem whitenedBiasCorrection_affineSubspace_bot (μ₀ : EuclideanSpace ℝ ι) :
    whitenedBiasCorrection (multivariateGaussian μ₀ 1) id
        (fun z ↦ μ₀ + (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)).starProjection (z - μ₀)) μ₀ = 0 := by
  rw [whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank]
  simp

/-- Specialization of `whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank` to `V = ⊤`
(unconstrained model `Set.univ`): the bias correction equals `2 * Fintype.card ι`. -/
theorem whitenedBiasCorrection_affineSubspace_top (μ₀ : EuclideanSpace ℝ ι) :
    whitenedBiasCorrection (multivariateGaussian μ₀ 1) id
        (fun z ↦ μ₀ + (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)).starProjection (z - μ₀)) μ₀ =
      2 * (Fintype.card ι : ℝ) := by
  rw [whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank, finrank_top,
    finrank_euclideanSpace]

/-- Nearest-point projection onto the singleton `{μ₀}` is the constant map `fun _ ↦ μ₀`, with
whitened bias correction `0` under `multivariateGaussian μ₀ 1`. -/
theorem whitenedBiasCorrection_const_eq_zero (μ₀ : EuclideanSpace ℝ ι) :
    (∀ z, IsNearestPointOn ({μ₀} : Set (EuclideanSpace ℝ ι)) z μ₀) ∧
      whitenedBiasCorrection (multivariateGaussian μ₀ 1) id (fun _ ↦ μ₀) μ₀ = 0 := by
  refine ⟨fun z ↦ ⟨Set.mem_singleton μ₀, fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩, ?_⟩
  have hfun : (fun z : EuclideanSpace ℝ ι ↦
      μ₀ + (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)).starProjection (z - μ₀)) = fun _ ↦ μ₀ := by
    funext z
    simp
  simpa only [hfun] using whitenedBiasCorrection_affineSubspace_bot μ₀

/-- Nearest-point projection onto `Set.univ` is the identity map `id`, with whitened bias
correction `2 * Fintype.card ι` under `multivariateGaussian μ₀ 1`. -/
theorem whitenedBiasCorrection_id_eq_two_mul_card (μ₀ : EuclideanSpace ℝ ι) :
    (∀ z, IsNearestPointOn (Set.univ : Set (EuclideanSpace ℝ ι)) z z) ∧
      whitenedBiasCorrection (multivariateGaussian μ₀ 1) id id μ₀ = 2 * (Fintype.card ι : ℝ) := by
  refine ⟨fun z ↦ ⟨Set.mem_univ z, fun m _ ↦ by simp⟩, ?_⟩
  have hfun : (fun z : EuclideanSpace ℝ ι ↦
      μ₀ + (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)).starProjection (z - μ₀)) = id := by
    funext z
    rw [Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top, add_sub_cancel, id_eq]
  simpa only [hfun] using whitenedBiasCorrection_affineSubspace_top μ₀

end AffineSubspaceGaussian

/-- Concrete `[Nontrivial]` two-dimensional witness on `EuclideanSpace ℝ (Fin 2)`: for the line
`V = ℝ ∙ μ₀` through a nonzero mean `μ₀`, orthogonal affine projection achieves exact bias
correction `2` (strictly between the `⊥` value `0` and the `⊤` value `4`), while `generalizedAIC`
with unit sample size is finite-sample unbiased for `aicTarget`. -/
theorem exists_whitenedBiasCorrection_affineSubspace_fin2 :
    ∃ (μ₀ : EuclideanSpace ℝ (Fin 2)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      μ₀ ≠ 0 ∧ Module.finrank ℝ V = 1 ∧
      (∀ z, IsNearestPointOn ((μ₀ + ·) '' (V : Set (EuclideanSpace ℝ (Fin 2)))) z
        (μ₀ + V.starProjection (z - μ₀))) ∧
      whitenedBiasCorrection (multivariateGaussian μ₀ 1) id
        (fun z ↦ μ₀ + V.starProjection (z - μ₀)) μ₀ = 2 ∧
      ∫ z, generalizedAIC (multivariateGaussian μ₀ 1)
          (fun θ ω ↦ -(‖ω - θ‖ ^ 2) / 2) 1 id
          (fun z ↦ μ₀ + V.starProjection (z - μ₀)) μ₀ 1 z ∂(multivariateGaussian μ₀ 1) =
        aicTarget (multivariateGaussian μ₀ 1) (fun θ ω ↦ -(‖ω - θ‖ ^ 2) / 2)
          (fun z ↦ μ₀ + V.starProjection (z - μ₀)) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ μ₀
  have hμ₀ : μ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [μ₀] at h0
  have hfin : Module.finrank ℝ V = 1 := finrank_span_singleton hμ₀
  refine ⟨μ₀, V, hμ₀, hfin, isNearestPointOn_affineSubspace_starProjection V μ₀,
    by rw [whitenedBiasCorrection_affineSubspace_eq_two_mul_finrank, hfin]; norm_num, ?_⟩
  have hS : ((1 : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
  have hθHat : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ μ₀ + V.starProjection (z - μ₀)) 2
      (multivariateGaussian μ₀ 1) :=
    (memLp_const μ₀).add (V.starProjection.comp_memLp'
      (IsGaussian.memLp_two_id.sub (memLp_const μ₀)))
  have hquad : ∀ θ z : EuclideanSpace ℝ (Fin 2),
      -2 * (-(‖z - θ‖ ^ 2) / 2) =
        ((1 : ℕ) : ℝ) * ⟪z - θ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (z - θ)⟫ +
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) z := fun θ z ↦ by
    have h1 : ⟪z - θ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (z - θ)⟫ = ‖z - θ‖ ^ 2 := by
      simp
    rw [h1]; ring
  have hunb := integral_generalizedAIC_eq_aicTarget_multivariateGaussian
    (θ₀ := μ₀) (I₀ := 1) (n := 1)
    (θHat := fun z ↦ μ₀ + V.starProjection (z - μ₀)) Matrix.PosDef.one Nat.one_pos hquad
    (by simp) (by simpa only [hS] using hθHat)
  simpa only [hS] using hunb

end PaperLib.ProbabilityTheory

end
