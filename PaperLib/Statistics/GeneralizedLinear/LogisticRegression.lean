module

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Bayesian Binary Logistic Regression, Gaussian Generative Classification, and Softmax Regression

This module extends `PaperLib.Statistics.GeneralizedLinear.BinaryChoice` on `EuclideanSpace ℝ ι`:
1. **Bayesian binary logistic regression and Laplace MAP approximation**: `logisticFeatureMatrix`,
   `logisticProb`, `logisticInnovation`, `logisticVarMatrix`, `logisticDataNLL`, `logisticHessian`,
   `gaussianPriorPotential`, `logisticPostPotential`, Fréchet derivatives, operator-norm bounds,
   strong convexity, unique MAP `logisticMAP`, and positive-definite `logisticLaplaceCov`.
2. **Shared-covariance Gaussian generative classification and logistic discriminant**:
   `gaussianBayesPosterior = σ(⟪w, x⟫ + b)` for `multivariateGaussianPDFReal` under `Sx.PosDef`,
   equal-prior bias, and unique MLE optimality of empirical moments for `gaussianGenerativeLogLik`.
3. **Multinomial (softmax) logistic regression and binary reduction**: `multinomialLogisticProb`,
   `multinomialLogisticNLL`, log-sum-exp identity, general/normalized partial gradients,
   `multinomialHessianBlock`, softmax-variance PSD identity, joint convexity, `Fin 2` reduction to
   `logisticDataNLL`, and `Fin 2` witnesses/counterexamples.

## Main definitions

- `PaperLib.ProbabilityTheory.logisticFeatureMatrix`, `PaperLib.ProbabilityTheory.logisticProb`,
  `PaperLib.ProbabilityTheory.logisticInnovation`, `PaperLib.ProbabilityTheory.logisticVarMatrix`,
  `PaperLib.ProbabilityTheory.logisticDataNLL`, `PaperLib.ProbabilityTheory.logisticHessian`,
  `PaperLib.ProbabilityTheory.gaussianPriorPotential`,
  `PaperLib.ProbabilityTheory.logisticPostPotential`, `PaperLib.ProbabilityTheory.logisticMAP`,
  `PaperLib.ProbabilityTheory.logisticLaplaceCov`
- `PaperLib.ProbabilityTheory.empiricalLogisticPrior`,
  `PaperLib.ProbabilityTheory.empiricalClassOneMean`,
  `PaperLib.ProbabilityTheory.empiricalClassZeroMean`,
  `PaperLib.ProbabilityTheory.gaussianDiscriminantWeight`,
  `PaperLib.ProbabilityTheory.gaussianDiscriminantBias`,
  `PaperLib.ProbabilityTheory.gaussianBayesPosterior`,
  `PaperLib.ProbabilityTheory.gaussianGenerativeLogLik`
- `PaperLib.ProbabilityTheory.multinomialLogisticProb`,
  `PaperLib.ProbabilityTheory.multinomialLogisticNLL`,
  `PaperLib.ProbabilityTheory.multinomialHessianBlock`

## Main results

- `PaperLib.ProbabilityTheory.existsUnique_isMinOn_univ_logisticPostPotential`,
  `PaperLib.ProbabilityTheory.eq_logisticMAP_iff_stationarity`,
  `PaperLib.ProbabilityTheory.posDef_logisticLaplaceCov`
- `PaperLib.ProbabilityTheory.gaussianBayesPosterior_eq_sigmoid`,
  `PaperLib.ProbabilityTheory.existsUnique_isMaxOn_gaussianGenerativeLogLik`
- `PaperLib.ProbabilityTheory.hasGradientAt_multinomialLogisticNLL_update`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_gradient_multinomialLogisticNLL_update`,
  `PaperLib.ProbabilityTheory.sum_inner_multinomialHessianBlock_nonneg`,
  `PaperLib.ProbabilityTheory.convexOn_univ_multinomialLogisticNLL`,
  `PaperLib.ProbabilityTheory.multinomialLogisticNLL_fin2_eq_logisticDataNLL`

## References

- C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006.
- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer, New York, 2009, `doi:10.1007/978-0-387-84858-7`, `ISBN 978-0-387-84857-0`.
- P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  `ISBN 978-0-412-31760-6`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, `ISBN 978-0-521-83378-3`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

private lemma toEuclideanLin_outerProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℝ ι) :
    (Matrix.of fun d₁ d₂ ↦ u.ofLp d₁ * u.ofLp d₂).toEuclideanLin v = ⟪u, v⟫ • u := by
  ext d
  change ∑ k : ι, (u.ofLp d * u.ofLp k) * v.ofLp k = (∑ k : ι, v.ofLp k * u.ofLp k) * u.ofLp d
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_eq_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_symm_of_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial, dotProduct_comm] using hA.star_dotProduct_mulVec_comm u.ofLp v.ofLp

private lemma inner_toEuclideanLin_nonneg_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ κ) : 0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_eq_zero_iff_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ κ) :
    ⟪v, A.toEuclideanLin v⟫ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv]⟩; by_contra hv
  have hpos : 0 < ⟪v, A.toEuclideanLin v⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using
      hA.dotProduct_mulVec_pos fun h ↦ hv ((WithLp.ofLp_injective 2) h)
  linarith

private lemma hasFDerivAt_toEuclideanLin_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m₀ θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun v ↦ A.toEuclideanLin (v - m₀)) A.toEuclideanLin.toContinuousLinearMap θ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  rw [show (fun v ↦ A.toEuclideanLin (v - m₀)) = fun v ↦ L v - L m₀ by ext v d; simp [L, map_sub]]
  exact L.hasFDerivAt.sub_const (L m₀)

private lemma hasFDerivAt_inner_const_left {ι : Type*} [Fintype ι] (a w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ⟪a, u⟫) (innerSL ℝ a) w :=
  (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_exp_inner {ι : Type*} [Fintype ι] (a w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ Real.exp ⟪a, u⟫) (Real.exp ⟪a, w⟫ • innerSL ℝ a) w :=
  ((Real.hasDerivAt_exp ⟪a, w⟫).comp_hasFDerivAt w
    (hasFDerivAt_inner_const_left a w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### Bayesian binary logistic regression, Fisher Hessian, and Laplace MAP approximation -/

/-- Stacked feature matrix `Φ : Matrix ι ν ℝ` with entries `Φ d n = (φ n).ofLp d`. -/
def logisticFeatureMatrix {ι ν : Type*} (φ : ν → EuclideanSpace ℝ ι) : Matrix ι ν ℝ :=
  Matrix.of fun d n ↦ (φ n).ofLp d

theorem logisticFeatureMatrix_def {ι ν : Type*} (φ : ν → EuclideanSpace ℝ ι) :
    logisticFeatureMatrix φ = Matrix.of fun d n ↦ (φ n).ofLp d := by rfl

@[simp, grind =]
theorem logisticFeatureMatrix_apply {ι ν : Type*} (φ : ν → EuclideanSpace ℝ ι) (d : ι) (n : ν) :
    logisticFeatureMatrix φ d n = (φ n).ofLp d := by rfl

section LogisticDataAndHessian
variable {ι ν : Type*} [Fintype ι]

/-- Predicted binary logistic probability `σ ⟪φ, θ⟫` on `EuclideanSpace ℝ ι`. -/
noncomputable def logisticProb (φ θ : EuclideanSpace ℝ ι) : ℝ := Real.sigmoid ⟪φ, θ⟫

theorem logisticProb_def (φ θ :
    EuclideanSpace ℝ ι) : logisticProb φ θ = Real.sigmoid ⟪φ, θ⟫ := by rfl

@[simp, grind =]
theorem logisticProb_zero_right (φ : EuclideanSpace ℝ ι) : logisticProb φ 0 = (2 : ℝ)⁻¹ := by
  simp [logisticProb_def]

private lemma logisticProb_var_pos (φ θ : EuclideanSpace ℝ ι) :
    0 < logisticProb φ θ * (1 - logisticProb φ θ) :=
  mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))

private lemma logisticProb_var_le (φ θ : EuclideanSpace ℝ ι) :
    logisticProb φ θ * (1 - logisticProb φ θ) ≤ (1 / 4 : ℝ) := by
  nlinarith [sq_nonneg (logisticProb φ θ - 1 / 2)]

/-- Sample innovation (residual) vector `n ↦ logisticProb (φ n) θ - t n`. -/
noncomputable def logisticInnovation (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (θ : EuclideanSpace ℝ ι) : ν → ℝ := fun n ↦ logisticProb (φ n) θ - t n

theorem logisticInnovation_def (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) (θ : EuclideanSpace ℝ ι) :
    logisticInnovation φ t θ = fun n ↦ logisticProb (φ n) θ - t n := by rfl

@[simp, grind =]
theorem logisticInnovation_apply (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (θ : EuclideanSpace ℝ ι) (n : ν) :
    logisticInnovation φ t θ n = logisticProb (φ n) θ - t n := by rfl

/-- Diagonal Bernoulli variance matrix `R(θ) = diag (y_n(θ) * (1 - y_n(θ)))`. -/
noncomputable def logisticVarMatrix [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : Matrix ν ν ℝ :=
  Matrix.diagonal fun n ↦ logisticProb (φ n) θ * (1 - logisticProb (φ n) θ)

theorem logisticVarMatrix_def [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : logisticVarMatrix φ θ =
      Matrix.diagonal fun n ↦ logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) := by rfl

@[simp, grind =]
theorem logisticVarMatrix_apply_same [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (n : ν) :
    logisticVarMatrix φ θ n n = logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) := by
  simp [logisticVarMatrix_def]

/-- Positive definiteness of `logisticVarMatrix φ θ`. -/
theorem posDef_logisticVarMatrix [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : (logisticVarMatrix φ θ).PosDef :=
  Matrix.PosDef.diagonal fun n ↦ logisticProb_var_pos (φ n) θ

/-- Loewner upper bound `(1 / 4) • 1 - logisticVarMatrix φ θ ≽ 0`. -/
theorem posSemidef_quarter_smul_one_sub_logisticVarMatrix [DecidableEq ν]
    (φ : ν → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    ((1 / 4 : ℝ) • (1 : Matrix ν ν ℝ) - logisticVarMatrix φ θ).PosSemidef := by
  rw [show (1 / 4 : ℝ) • (1 : Matrix ν ν ℝ) - logisticVarMatrix φ θ =
      Matrix.diagonal fun n ↦ (1 / 4 : ℝ) - logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) by
    ext m n; by_cases hmn : m = n
    · subst hmn; simp [logisticVarMatrix_def]
    · simp [logisticVarMatrix_def, hmn, Matrix.one_apply_ne hmn]]
  exact Matrix.PosSemidef.diagonal fun n ↦ sub_nonneg.mpr (logisticProb_var_le (φ n) θ)

variable [Fintype ν]

/-- Empirical binary logistic negative log-likelihood `∑ n : ν, bernoulliNLL (t n) ⟪φ n, θ⟫`. -/
noncomputable def logisticDataNLL (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ := ∑ n : ν, bernoulliNLL (t n) ⟪φ n, θ⟫

theorem logisticDataNLL_def (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) (θ : EuclideanSpace ℝ ι) :
    logisticDataNLL φ t θ = ∑ n : ν, bernoulliNLL (t n) ⟪φ n, θ⟫ := by rfl

/-- Nonnegativity of `logisticDataNLL φ t θ` when `t n ∈ Set.Icc 0 1` for all `n`. -/
theorem logisticDataNLL_nonneg (φ : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (θ : EuclideanSpace ℝ ι) : 0 ≤ logisticDataNLL φ t θ := by
  simpa [logisticDataNLL_def, ridgeSumBernoulliNLL_def] using
    ridgeSumBernoulliNLL_nonneg Finset.univ (fun n _ ↦ ht n) φ le_rfl θ

/-- Continuity of `logisticDataNLL φ t`. -/
@[fun_prop]
theorem continuous_logisticDataNLL (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) :
    Continuous (logisticDataNLL φ t) := by
  rw [show logisticDataNLL φ t = ridgeSumBernoulliNLL Finset.univ t φ 0 by
    ext u; simp [logisticDataNLL_def, ridgeSumBernoulliNLL_def]]
  exact continuous_ridgeSumBernoulliNLL Finset.univ t φ 0

/-- Global convexity of `logisticDataNLL φ t`. -/
theorem convexOn_univ_logisticDataNLL (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) :
    ConvexOn ℝ Set.univ (logisticDataNLL φ t) := convexOn_univ_sum_bernoulliNLL Finset.univ t φ

/-- Exact gradient of `logisticDataNLL φ t` as an innovation-weighted covariate sum. -/
theorem hasGradientAt_logisticDataNLL (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (logisticDataNLL φ t) (∑ n : ν, (logisticProb (φ n) θ - t n) • φ n) θ := by
  rw [show logisticDataNLL φ t = ridgeSumBernoulliNLL Finset.univ t φ 0 by
    ext u; simp [logisticDataNLL_def, ridgeSumBernoulliNLL_def]]
  simpa only [logisticProb_def, zero_smul, add_zero] using
    hasGradientAt_ridgeSumBernoulliNLL Finset.univ t φ 0 θ

/-- Matrix-vector bridge `Φ (y(θ) - t) = ∑ n : ν, (logisticProb (φ n) θ - t n) • φ n`. -/
theorem toEuclideanLin_logisticFeatureMatrix_innovation [DecidableEq ν]
    (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) (θ : EuclideanSpace ℝ ι) :
    (logisticFeatureMatrix φ).toEuclideanLin (WithLp.toLp 2 (logisticInnovation φ t θ)) =
      ∑ n : ν, (logisticProb (φ n) θ - t n) • φ n := by
  ext d; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Empirical Fisher Hessian matrix `Φ * R(θ) * Φᵀ` of `logisticDataNLL`. -/
noncomputable def logisticHessian [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  logisticFeatureMatrix φ * logisticVarMatrix φ θ * (logisticFeatureMatrix φ)ᵀ

theorem logisticHessian_def [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : logisticHessian φ θ =
      logisticFeatureMatrix φ * logisticVarMatrix φ θ * (logisticFeatureMatrix φ)ᵀ := by rfl

/-- Sum-of-rank-one outer-product expansion of `logisticHessian φ θ`. -/
theorem logisticHessian_eq_sum [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : logisticHessian φ θ =
      ∑ n : ν, (logisticProb (φ n) θ * (1 - logisticProb (φ n) θ)) •
        Matrix.of fun d₁ d₂ ↦ (φ n).ofLp d₁ * (φ n).ofLp d₂ := by
  ext d₁ d₂
  have hmul : logisticFeatureMatrix φ * logisticVarMatrix φ θ =
      Matrix.of fun i n ↦ (φ n).ofLp i * (logisticProb (φ n) θ * (1 - logisticProb (φ n) θ)) := by
    ext i n; simp [logisticVarMatrix_def]
  simp only [logisticHessian_def, hmul, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    logisticFeatureMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `logisticHessian φ θ`. -/
theorem posSemidef_logisticHessian [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : (logisticHessian φ θ).PosSemidef := by
  rw [logisticHessian_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_logisticVarMatrix φ θ).posSemidef.mul_mul_conjTranspose_same
    (logisticFeatureMatrix φ)

/-- Loewner curvature bound `(1 / 4) • (Φ * Φᵀ) - logisticHessian φ θ ≽ 0`. -/
theorem posSemidef_quarter_smul_featureGram_sub_logisticHessian [DecidableEq ν]
    (φ : ν → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    ((1 / 4 : ℝ) • (logisticFeatureMatrix φ * (logisticFeatureMatrix φ)ᵀ) -
      logisticHessian φ θ).PosSemidef := by
  rw [show (1 / 4 : ℝ) • (logisticFeatureMatrix φ * (logisticFeatureMatrix φ)ᵀ) -
      logisticHessian φ θ = logisticFeatureMatrix φ *
        ((1 / 4 : ℝ) • (1 : Matrix ν ν ℝ) - logisticVarMatrix φ θ) *
        (logisticFeatureMatrix φ)ᵀ by
    rw [logisticHessian_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul], ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_quarter_smul_one_sub_logisticVarMatrix φ θ).mul_mul_conjTranspose_same
    (logisticFeatureMatrix φ)

private lemma toEuclideanLin_logisticHessian [DecidableEq ι] [DecidableEq ν]
    (φ : ν → EuclideanSpace ℝ ι) (θ v : EuclideanSpace ℝ ι) :
    (logisticHessian φ θ).toEuclideanLin v =
      ∑ n : ν, (logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) * ⟪φ n, v⟫) • φ n := by
  rw [logisticHessian_eq_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd, smul_smul]

/-- Exact Fréchet derivative of `gradient (logisticDataNLL φ t)` at `θ`. -/
theorem hasFDerivAt_gradient_logisticDataNLL [DecidableEq ι] [DecidableEq ν]
    (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (gradient (logisticDataNLL φ t))
      (logisticHessian φ θ).toEuclideanLin.toContinuousLinearMap θ := by
  rw [funext fun u ↦ (hasGradientAt_logisticDataNLL φ t u).gradient]
  refine (HasFDerivAt.fun_sum fun n _ ↦
    ((((Real.hasDerivAt_sigmoid ⟪φ n, θ⟫).sub_const (t n)).comp_hasFDerivAt θ
      (innerSL ℝ (φ n)).hasFDerivAt).smul_const (φ n))).congr_fderiv ?_
  ext v d; simp [toEuclideanLin_logisticHessian, logisticProb_def]

/-- Uniform operator-norm bound `‖fderiv ℝ (gradient (logisticDataNLL φ t)) θ‖ ≤ (1/4) ∑ ‖φ n‖²`. -/
theorem norm_fderiv_gradient_logisticDataNLL_le (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (gradient (logisticDataNLL φ t)) θ‖ ≤ (1 / 4 : ℝ) * ∑ n : ν, ‖φ n‖ ^ 2 := by
  classical
  rw [(hasFDerivAt_gradient_logisticDataNLL φ t θ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(logisticHessian φ θ).toEuclideanLin v‖ ≤ ((1 / 4 : ℝ) * ∑ n : ν, ‖φ n‖ ^ 2) * ‖v‖
  rw [toEuclideanLin_logisticHessian]
  have hsum : ∑ n : ν, ‖(logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) * ⟪φ n, v⟫) • φ n‖ ≤
      ∑ n : ν, (1 / 4 : ℝ) * ‖φ n‖ ^ 2 * ‖v‖ := Finset.sum_le_sum fun n _ ↦ by
    have hr0 := (logisticProb_var_pos (φ n) θ).le; have hr := logisticProb_var_le (φ n) θ
    have hcs : |⟪φ n, v⟫| ≤ ‖φ n‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (φ n) v
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0]
    calc logisticProb (φ n) θ * (1 - logisticProb (φ n) θ) * |⟪φ n, v⟫| * ‖φ n‖
      _ ≤ (1 / 4 : ℝ) * (‖φ n‖ * ‖v‖) * ‖φ n‖ := by gcongr
      _ = (1 / 4 : ℝ) * ‖φ n‖ ^ 2 * ‖v‖ := by ring
  refine (norm_sum_le _ _).trans (hsum.trans_eq ?_); rw [← Finset.sum_mul, ← Finset.mul_sum]
end LogisticDataAndHessian

section BayesianPosteriorAndLaplace
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic Gaussian prior potential `(1 / 2) * ⟪θ - m₀, S₀⁻¹ (θ - m₀)⟫`. -/
noncomputable def gaussianPriorPotential (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ := (1 / 2 : ℝ) * ⟪θ - m₀, S₀⁻¹.toEuclideanLin (θ - m₀)⟫

theorem gaussianPriorPotential_def (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) :
    gaussianPriorPotential m₀ S₀ θ = (1 / 2 : ℝ) * ⟪θ - m₀, S₀⁻¹.toEuclideanLin (θ - m₀)⟫ := by rfl

/-- Nonnegativity of `gaussianPriorPotential m₀ S₀` when `S₀.PosDef`. -/
theorem gaussianPriorPotential_nonneg (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) : 0 ≤ gaussianPriorPotential m₀ S₀ θ :=
  mul_nonneg (by positivity) (inner_toEuclideanLin_nonneg_of_posDef hS.inv (θ - m₀))

/-- Exact gradient `S₀⁻¹ (θ - m₀)` of `gaussianPriorPotential m₀ S₀` when `S₀.PosDef`. -/
theorem hasGradientAt_gaussianPriorPotential (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (gaussianPriorPotential m₀ S₀) (S₀⁻¹.toEuclideanLin (θ - m₀)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((hasFDerivAt_id θ).sub_const m₀).inner ℝ
    (hasFDerivAt_toEuclideanLin_sub_const S₀⁻¹ m₀ θ)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w; change (1 / 2 : ℝ) * (⟪θ - m₀, S₀⁻¹.toEuclideanLin w⟫ +
    ⟪w, S₀⁻¹.toEuclideanLin (θ - m₀)⟫) = ⟪S₀⁻¹.toEuclideanLin (θ - m₀), w⟫
  rw [inner_toEuclideanLin_symm_of_isHermitian hS.inv.isHermitian, real_inner_comm w]; ring

private lemma norm_sq_le_opNorm_mul_inner_inv {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef)
    (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 ≤ ‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ⟪z, S₀⁻¹.toEuclideanLin z⟫ := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hcs := hS.star_dotProduct_mulVec_mul_le z.ofLp (S₀⁻¹ *ᵥ z.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.one_mulVec] at hcs; simp only [star_trivial] at hcs
    have hzz : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
    have hxAx : z.ofLp ⬝ᵥ (S₀ *ᵥ z.ofLp) ≤ ‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖ ^ 2 := by
      rw [← inner_toEuclideanLin_eq_dotProduct]
      exact (real_inner_le_norm z (S₀.toEuclideanLin.toContinuousLinearMap z)).trans
        ((mul_le_mul_of_nonneg_left (S₀.toEuclideanLin.toContinuousLinearMap.le_opNorm z)
          (norm_nonneg z)).trans_eq (by ring :
            ‖z‖ * (‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖) =
              ‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖ ^ 2))
    rw [hzz, dotProduct_comm (S₀⁻¹ *ᵥ z.ofLp), ← inner_toEuclideanLin_eq_dotProduct S₀⁻¹] at hcs
    exact le_of_mul_le_mul_left (hcs.trans ((mul_le_mul_of_nonneg_right hxAx
      (inner_toEuclideanLin_nonneg_of_posDef hS.inv z)).trans_eq (by ring :
        ‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖ ^ 2 * ⟪z, S₀⁻¹.toEuclideanLin z⟫ =
          ‖z‖ ^ 2 * (‖S₀.toEuclideanLin.toContinuousLinearMap‖ *
            ⟪z, S₀⁻¹.toEuclideanLin z⟫)))) hpos

private lemma strongConvexOn_prior_of_lb (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS : S₀.PosDef) {m : ℝ} (hm : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪z, S₀⁻¹.toEuclideanLin z⟫) :
    StrongConvexOn Set.univ m (gaussianPriorPotential m₀ S₀) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  set x := u - m₀; set y := v - m₀
  have hshift : a • u + b • v - m₀ = a • x + b • y := by
    calc a • u + b • v - m₀ = a • u + b • v - (a + b) • m₀ := by rw [hab, one_smul]
      _ = a • (u - m₀) + b • (v - m₀) := by module
  have hident : a * gaussianPriorPotential m₀ S₀ u + b * gaussianPriorPotential m₀ S₀ v -
      gaussianPriorPotential m₀ S₀ (a • u + b • v) =
      a * b * ((1 / 2 : ℝ) * ⟪u - v, S₀⁻¹.toEuclideanLin (u - v)⟫) := by
    rw [gaussianPriorPotential_def, gaussianPriorPotential_def, gaussianPriorPotential_def,
      hshift, show u - v = x - y by simp [x, y]]
    change a * ((1 / 2 : ℝ) * ⟪x, S₀⁻¹.toEuclideanLin x⟫) +
        b * ((1 / 2 : ℝ) * ⟪y, S₀⁻¹.toEuclideanLin y⟫) -
        (1 / 2 : ℝ) * ⟪a • x + b • y, S₀⁻¹.toEuclideanLin (a • x + b • y)⟫ =
      a * b * ((1 / 2 : ℝ) * ⟪x - y, S₀⁻¹.toEuclideanLin (x - y)⟫)
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [inner_toEuclideanLin_symm_of_isHermitian hS.inv.isHermitian x y,
      show a = 1 - b by linarith]; ring
  simp only [smul_eq_mul]
  linarith [hident, mul_le_mul_of_nonneg_left (by linarith [hm (u - v)] :
    m / 2 * ‖u - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪u - v, S₀⁻¹.toEuclideanLin (u - v)⟫) (mul_nonneg ha hb)]

variable [Fintype ν]

/-- Bayesian logistic posterior potential `logisticDataNLL φ t θ + gaussianPriorPotential m₀ S₀ θ`.
-/
noncomputable def logisticPostPotential (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  logisticDataNLL φ t θ + gaussianPriorPotential m₀ S₀ θ

theorem logisticPostPotential_def (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    logisticPostPotential φ t m₀ S₀ θ =
      logisticDataNLL φ t θ + gaussianPriorPotential m₀ S₀ θ := by rfl

/-- Nonnegativity of `logisticPostPotential` when `t n ∈ Set.Icc 0 1` and `S₀.PosDef`. -/
theorem logisticPostPotential_nonneg (φ : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) : 0 ≤ logisticPostPotential φ t m₀ S₀ θ :=
  add_nonneg (logisticDataNLL_nonneg φ ht θ) (gaussianPriorPotential_nonneg m₀ hS θ)

/-- Continuity of `logisticPostPotential φ t m₀ S₀`. -/
@[fun_prop]
theorem continuous_logisticPostPotential (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) :
    Continuous (logisticPostPotential φ t m₀ S₀) := by
  change Continuous fun θ ↦ logisticDataNLL φ t θ +
    (1 / 2 : ℝ) * ⟪θ - m₀, S₀⁻¹.toEuclideanLin.toContinuousLinearMap (θ - m₀)⟫
  exact (continuous_logisticDataNLL φ t).add (continuous_const.mul
    ((continuous_id.sub continuous_const).inner
      (S₀⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const))))

/-- Exact gradient of `logisticPostPotential φ t m₀ S₀` when `S₀.PosDef`. -/
theorem hasGradientAt_logisticPostPotential (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (logisticPostPotential φ t m₀ S₀)
      ((∑ n : ν, (logisticProb (φ n) θ - t n) • φ n) + S₀⁻¹.toEuclideanLin (θ - m₀)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_logisticDataNLL φ t θ)).add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_gaussianPriorPotential m₀ hS θ))

/-- Global Lipschitz bound for `gradient (logisticPostPotential φ t m₀ S₀)` when `S₀.PosDef`. -/
theorem norm_gradient_logisticPostPotential_sub_le (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef)
    (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    ‖gradient (logisticPostPotential φ t m₀ S₀) θ₁ -
        gradient (logisticPostPotential φ t m₀ S₀) θ₂‖ ≤
      ((1 / 4 : ℝ) * (∑ n : ν, ‖φ n‖ ^ 2) +
        ‖S₀⁻¹.toEuclideanLin.toContinuousLinearMap‖) * ‖θ₁ - θ₂‖ := by
  rw [(hasGradientAt_logisticPostPotential φ t m₀ hS θ₁).gradient,
    (hasGradientAt_logisticPostPotential φ t m₀ hS θ₂).gradient]
  have hdata := norm_grad_ridgeSumBernoulliNLL_sub_le Finset.univ t φ 0 θ₁ θ₂
  simp only [zero_smul, add_zero, abs_zero] at hdata
  have hprior : S₀⁻¹.toEuclideanLin (θ₁ - m₀) - S₀⁻¹.toEuclideanLin (θ₂ - m₀) =
      S₀⁻¹.toEuclideanLin.toContinuousLinearMap (θ₁ - θ₂) := by
    change S₀⁻¹.toEuclideanLin (θ₁ - m₀) - S₀⁻¹.toEuclideanLin (θ₂ - m₀) =
      S₀⁻¹.toEuclideanLin (θ₁ - θ₂); rw [← map_sub]; congr 1; abel
  rw [add_sub_add_comm, hprior]
  exact (norm_add_le _ _).trans ((add_le_add hdata
    (S₀⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm (θ₁ - θ₂))).trans_eq (by ring))

private lemma strongConvexOn_post_of_prior (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} {m : ℝ}
    (hprior : StrongConvexOn Set.univ m (gaussianPriorPotential m₀ S₀)) :
    StrongConvexOn Set.univ m (logisticPostPotential φ t m₀ S₀) := by
  refine ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hd := (convexOn_univ_logisticDataNLL φ t).2 hu hv ha hb hab
  have hp := hprior.2 hu hv ha hb hab
  simp only [logisticPostPotential_def, smul_eq_mul] at hd hp ⊢; linarith

/-- Sharp global `‖S₀‖_op⁻¹`-strong convexity of `logisticPostPotential` when `[Nonempty ι]`. -/
theorem strongConvexOn_univ_logisticPostPotential [Nonempty ι] (φ : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) :
    StrongConvexOn Set.univ ‖S₀.toEuclideanLin.toContinuousLinearMap‖⁻¹
      (logisticPostPotential φ t m₀ S₀) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hquad : 0 < ⟪e, S₀.toEuclideanLin e⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using
      hS.dotProduct_mulVec_pos fun h ↦ by simpa [e] using congrFun h i₀
  have hle : ⟪e, S₀.toEuclideanLin e⟫ ≤ ‖e‖ * (‖S₀.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖) :=
    (real_inner_le_norm e (S₀.toEuclideanLin.toContinuousLinearMap e)).trans
      (mul_le_mul_of_nonneg_left (S₀.toEuclideanLin.toContinuousLinearMap.le_opNorm e)
        (norm_nonneg e))
  have hop : 0 < ‖S₀.toEuclideanLin.toContinuousLinearMap‖ := by
    by_contra! hnp; linarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg e)
      (mul_nonpos_of_nonpos_of_nonneg hnp (norm_nonneg e))]
  refine strongConvexOn_post_of_prior φ t m₀ (strongConvexOn_prior_of_lb m₀ hS fun z ↦ ?_)
  rw [inv_mul_le_iff₀ hop]; exact norm_sq_le_opNorm_mul_inner_inv hS z

private lemma exists_pos_strongConvexOn_post (φ : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) :
    ∃ m > 0, StrongConvexOn Set.univ m (logisticPostPotential φ t m₀ S₀) := by
  let c : ℝ := (‖S₀.toEuclideanLin.toContinuousLinearMap‖ + 1)⁻¹
  refine ⟨c, inv_pos.mpr (by positivity),
    strongConvexOn_post_of_prior φ t m₀ (strongConvexOn_prior_of_lb m₀ hS fun z ↦ ?_)⟩
  rw [show c = (‖S₀.toEuclideanLin.toContinuousLinearMap‖ + 1)⁻¹ from rfl,
    inv_mul_le_iff₀ (by positivity)]
  linarith [norm_sq_le_opNorm_mul_inner_inv hS z, inner_toEuclideanLin_nonneg_of_posDef hS.inv z]

/-- Unique global minimizer of `logisticPostPotential φ t m₀ S₀` when `S₀.PosDef`. -/
theorem existsUnique_isMinOn_univ_logisticPostPotential (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) :
    ∃! θStar : EuclideanSpace ℝ ι, IsMinOn (logisticPostPotential φ t m₀ S₀) Set.univ θStar := by
  obtain ⟨m, hm, hsc⟩ := exists_pos_strongConvexOn_post φ t m₀ hS
  have hgrad (θ : EuclideanSpace ℝ ι) : HasGradientAt (logisticPostPotential φ t m₀ S₀)
      (gradient (logisticPostPotential φ t m₀ S₀) θ) θ := by
    rw [(hasGradientAt_logisticPostPotential φ t m₀ hS θ).gradient]
    exact hasGradientAt_logisticPostPotential φ t m₀ hS θ
  obtain ⟨θStar, ⟨_, hmin⟩, huniq⟩ :=
    GameTheory.existsUnique_isMinOn_of_complete_strongConvexOn Set.univ_nonempty isComplete_univ
      hm hsc (fun θ _ ↦ hgrad θ)
      (fun θ₁ _ θ₂ _ ↦ norm_gradient_logisticPostPotential_sub_le φ t m₀ hS θ₁ θ₂)
  exact ⟨θStar, hmin, fun θ hθ ↦ huniq θ ⟨Set.mem_univ θ, hθ⟩⟩

/-- Maximum a posteriori (MAP) estimator minimizing `logisticPostPotential φ t m₀ S₀`. -/
noncomputable def logisticMAP (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  Classical.epsilon fun θ ↦ IsMinOn (logisticPostPotential φ t m₀ S₀) Set.univ θ

theorem logisticMAP_def (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ) (m₀ : EuclideanSpace ℝ ι)
    (S₀ : Matrix ι ι ℝ) : logisticMAP φ t m₀ S₀ =
      Classical.epsilon fun θ ↦ IsMinOn (logisticPostPotential φ t m₀ S₀) Set.univ θ := by rfl

/-- Global minimality of `logisticMAP φ t m₀ S₀` when `S₀.PosDef`. -/
theorem isMinOn_univ_logisticMAP (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) :
    IsMinOn (logisticPostPotential φ t m₀ S₀) Set.univ (logisticMAP φ t m₀ S₀) := by
  obtain ⟨θStar, hmin, _⟩ := existsUnique_isMinOn_univ_logisticPostPotential φ t m₀ hS
  exact Classical.epsilon_spec ⟨θStar, hmin⟩

/-- First-order stationarity characterization `θ = logisticMAP ↔ ∇ logisticPostPotential θ = 0`. -/
theorem eq_logisticMAP_iff_gradient_eq_zero (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    θ = logisticMAP φ t m₀ S₀ ↔ gradient (logisticPostPotential φ t m₀ S₀) θ = 0 := by
  obtain ⟨m, hm, hsc⟩ := exists_pos_strongConvexOn_post φ t m₀ hS
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_univ_logisticPostPotential φ t m₀ hS
  have hMAP := huniq _ (isMinOn_univ_logisticMAP φ t m₀ hS)
  have hiff : θ = logisticMAP φ t m₀ S₀ ↔ IsMinOn (logisticPostPotential φ t m₀ S₀) Set.univ θ :=
    ⟨fun h ↦ h ▸ isMinOn_univ_logisticMAP φ t m₀ hS, fun h ↦ (huniq θ h).trans hMAP.symm⟩
  have hgrad : HasGradientAt (logisticPostPotential φ t m₀ S₀)
      (gradient (logisticPostPotential φ t m₀ S₀) θ) θ := by
    rw [(hasGradientAt_logisticPostPotential φ t m₀ hS θ).gradient]
    exact hasGradientAt_logisticPostPotential φ t m₀ hS θ
  rw [hiff, GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
      (strongConvexOn_zero.mp (hsc.mono hm.le)) (Set.mem_univ θ) hgrad,
    GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hg ↦ ⟨Set.mem_univ θ, fun z _ ↦ by rw [hg, inner_zero_left]⟩⟩
  let g := gradient (logisticPostPotential φ t m₀ S₀) θ
  have hneg : 0 ≤ ⟪g, -g⟫ := by
    simpa only [g, sub_sub_cancel_left] using hvi (θ - g) (Set.mem_univ _)
  rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hneg (sq_nonneg _)))

/-- Matrix-vector stationarity characterization `Φ (y(θ) - t) + S₀⁻¹ (θ - m₀) = 0` of `logisticMAP`.
-/
theorem eq_logisticMAP_iff_stationarity [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    θ = logisticMAP φ t m₀ S₀ ↔
      (logisticFeatureMatrix φ).toEuclideanLin (WithLp.toLp 2 (logisticInnovation φ t θ)) +
        S₀⁻¹.toEuclideanLin (θ - m₀) = 0 := by
  rw [eq_logisticMAP_iff_gradient_eq_zero φ t m₀ hS θ,
    (hasGradientAt_logisticPostPotential φ t m₀ hS θ).gradient,
    toEuclideanLin_logisticFeatureMatrix_innovation]

/-- Exact Fréchet second derivative `(logisticHessian φ θ + S₀⁻¹).toEuclideanLin.toCLM` of
`logisticPostPotential`. -/
theorem hasFDerivAt_gradient_logisticPostPotential [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef)
    (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (gradient (logisticPostPotential φ t m₀ S₀))
      (logisticHessian φ θ + S₀⁻¹).toEuclideanLin.toContinuousLinearMap θ := by
  rw [show gradient (logisticPostPotential φ t m₀ S₀) =
      fun u ↦ gradient (logisticDataNLL φ t) u + S₀⁻¹.toEuclideanLin (u - m₀) by
    ext u d; rw [(hasGradientAt_logisticPostPotential φ t m₀ hS u).gradient,
      (hasGradientAt_logisticDataNLL φ t u).gradient]]
  refine ((hasFDerivAt_gradient_logisticDataNLL φ t θ).add
    (hasFDerivAt_toEuclideanLin_sub_const S₀⁻¹ m₀ θ)).congr_fderiv ?_; ext v d; simp

/-- Uniform operator-norm bound on `fderiv ℝ (gradient (logisticPostPotential φ t m₀ S₀)) θ`. -/
theorem norm_fderiv_gradient_logisticPostPotential_le (φ : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (gradient (logisticPostPotential φ t m₀ S₀)) θ‖ ≤
      (1 / 4 : ℝ) * (∑ n : ν, ‖φ n‖ ^ 2) + ‖S₀⁻¹.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  have hfderiv : fderiv ℝ (gradient (logisticPostPotential φ t m₀ S₀)) θ =
      fderiv ℝ (gradient (logisticDataNLL φ t)) θ + S₀⁻¹.toEuclideanLin.toContinuousLinearMap := by
    rw [show gradient (logisticPostPotential φ t m₀ S₀) =
        fun u ↦ gradient (logisticDataNLL φ t) u + S₀⁻¹.toEuclideanLin (u - m₀) by
      ext u d; rw [(hasGradientAt_logisticPostPotential φ t m₀ hS u).gradient,
        (hasGradientAt_logisticDataNLL φ t u).gradient],
      (hasFDerivAt_gradient_logisticDataNLL φ t θ).fderiv]
    exact ((hasFDerivAt_gradient_logisticDataNLL φ t θ).add
      (hasFDerivAt_toEuclideanLin_sub_const S₀⁻¹ m₀ θ)).fderiv
  rw [hfderiv]; linarith [norm_add_le (fderiv ℝ (gradient (logisticDataNLL φ t)) θ)
    S₀⁻¹.toEuclideanLin.toContinuousLinearMap, norm_fderiv_gradient_logisticDataNLL_le φ t θ]

/-- Laplace posterior covariance matrix `(logisticHessian φ θ + S₀⁻¹)⁻¹`. -/
noncomputable def logisticLaplaceCov [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    (S₀ : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := (logisticHessian φ θ + S₀⁻¹)⁻¹

theorem logisticLaplaceCov_def [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : logisticLaplaceCov φ S₀ θ = (logisticHessian φ θ + S₀⁻¹)⁻¹ := by rfl

/-- Strict positive definiteness of `logisticHessian φ θ + S₀⁻¹` when `S₀.PosDef`. -/
theorem posDef_logisticHessian_add_inv [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    (logisticHessian φ θ + S₀⁻¹).PosDef :=
  hS.inv.posSemidef_add (posSemidef_logisticHessian φ θ)

/-- Strict positive definiteness of `logisticLaplaceCov φ S₀ θ` when `S₀.PosDef`. -/
theorem posDef_logisticLaplaceCov [DecidableEq ν] (φ : ν → EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS : S₀.PosDef) (θ : EuclideanSpace ℝ ι) :
    (logisticLaplaceCov φ S₀ θ).PosDef := (posDef_logisticHessian_add_inv φ hS θ).inv
end BayesianPosteriorAndLaplace

/-! ### Shared-covariance Gaussian generative classification and logistic discriminant -/

/-- Empirical class-`1` prior `(∑ n : ν, t n) / Fintype.card ν`. -/
noncomputable def empiricalLogisticPrior {ν : Type*} [Fintype ν] (t : ν → ℝ) : ℝ :=
  (∑ n : ν, t n) / (Fintype.card ν : ℝ)

theorem empiricalLogisticPrior_def {ν : Type*} [Fintype ν] (t : ν → ℝ) :
    empiricalLogisticPrior t = (∑ n : ν, t n) / (Fintype.card ν : ℝ) := by rfl

/-- When `0 < ∑ n, t n < Fintype.card ν`, `empiricalLogisticPrior t ∈ Set.Ioo 0 1`. -/
theorem empiricalLogisticPrior_mem_Ioo {ν : Type*} [Fintype ν] {t : ν → ℝ}
    (hpos : 0 < ∑ n : ν, t n) (hlt : ∑ n : ν, t n < (Fintype.card ν : ℝ)) :
    empiricalLogisticPrior t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hpos (hpos.trans hlt), (div_lt_one (hpos.trans hlt)).mpr hlt⟩

/-- Empirical class-`1` mean `(∑ n, t n)⁻¹ • ∑ n, t n • x n`. -/
noncomputable def empiricalClassOneMean {ι ν : Type*} [Fintype ν] (x : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) : EuclideanSpace ℝ ι := (∑ n : ν, t n)⁻¹ • ∑ n : ν, t n • x n

theorem empiricalClassOneMean_def {ι ν : Type*} [Fintype ν] (x : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) : empiricalClassOneMean x t = (∑ n : ν, t n)⁻¹ • ∑ n : ν, t n • x n := by rfl

/-- Empirical class-`0` mean `(∑ n, (1 - t n))⁻¹ • ∑ n, (1 - t n) • x n`. -/
noncomputable def empiricalClassZeroMean {ι ν : Type*} [Fintype ν] (x : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) : EuclideanSpace ℝ ι := (∑ n : ν, (1 - t n))⁻¹ • ∑ n : ν, (1 - t n) • x n

theorem empiricalClassZeroMean_def {ι ν : Type*} [Fintype ν] (x : ν → EuclideanSpace ℝ ι)
    (t : ν → ℝ) :
    empiricalClassZeroMean x t = (∑ n : ν, (1 - t n))⁻¹ • ∑ n : ν, (1 - t n) • x n := by rfl

section GaussianGenerative
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear discriminant weight `Sx⁻¹ (μ₁ - μ₀)` of a shared-covariance Gaussian classifier. -/
noncomputable def gaussianDiscriminantWeight (μ₁ μ₀ : EuclideanSpace ℝ ι)
    (Sx : Matrix ι ι ℝ) : EuclideanSpace ℝ ι := Sx⁻¹.toEuclideanLin (μ₁ - μ₀)

theorem gaussianDiscriminantWeight_def (μ₁ μ₀ : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ) :
    gaussianDiscriminantWeight μ₁ μ₀ Sx = Sx⁻¹.toEuclideanLin (μ₁ - μ₀) := by rfl

/-- Linear discriminant bias `-(1/2) ⟪μ₁, Sx⁻¹ μ₁⟫ + (1/2) ⟪μ₀, Sx⁻¹ μ₀⟫ + log (p / (1 - p))`. -/
noncomputable def gaussianDiscriminantBias (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι)
    (Sx : Matrix ι ι ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ⟪μ₁, Sx⁻¹.toEuclideanLin μ₁⟫ +
    (1 / 2 : ℝ) * ⟪μ₀, Sx⁻¹.toEuclideanLin μ₀⟫ + Real.log (p / (1 - p))

theorem gaussianDiscriminantBias_def (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ) :
    gaussianDiscriminantBias p μ₁ μ₀ Sx = -(1 / 2 : ℝ) * ⟪μ₁, Sx⁻¹.toEuclideanLin μ₁⟫ +
      (1 / 2 : ℝ) * ⟪μ₀, Sx⁻¹.toEuclideanLin μ₀⟫ + Real.log (p / (1 - p)) := by rfl

/-- Equal-prior (`p = 1 / 2`) simplification of `gaussianDiscriminantBias` for symmetric `Sx`. -/
theorem gaussianDiscriminantBias_half (μ₁ μ₀ : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ}
    (hSx : Sx.IsHermitian) : gaussianDiscriminantBias (1 / 2) μ₁ μ₀ Sx =
      -(1 / 2 : ℝ) * ⟪μ₁ + μ₀, Sx⁻¹.toEuclideanLin (μ₁ - μ₀)⟫ := by
  rw [gaussianDiscriminantBias_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one,
    add_zero, map_sub, inner_add_left, inner_sub_right, inner_sub_right,
    inner_toEuclideanLin_symm_of_isHermitian hSx.inv μ₀ μ₁]; ring

/-- Bayes class-`1` posterior probability ratio under `multivariateGaussianPDFReal`. -/
noncomputable def gaussianBayesPosterior (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι)
    (Sx : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  p * TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx x /
    (p * TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx x +
      (1 - p) * TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sx x)

theorem gaussianBayesPosterior_def (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : gaussianBayesPosterior p μ₁ μ₀ Sx x =
      p * TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx x /
        (p * TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx x +
          (1 - p) * TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sx x) := by rfl

/-- Exact Bayes-to-logistic equivalence for `p ∈ Set.Ioo 0 1` and `Sx.PosDef`. -/
theorem gaussianBayesPosterior_eq_sigmoid {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₀ : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef)
    (x : EuclideanSpace ℝ ι) : gaussianBayesPosterior p μ₁ μ₀ Sx x =
      Real.sigmoid (⟪gaussianDiscriminantWeight μ₁ μ₀ Sx, x⟫ +
        gaussianDiscriminantBias p μ₁ μ₀ Sx) := by
  have hp0 : 0 < p := hp.1; have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hdet : 0 < Sx.det := hSx.det_pos
  set C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sx.det ^ (-(1 : ℝ) / 2)
  have hC : C ≠ 0 := (by positivity : 0 < C).ne'
  have hterm (q : ℝ) (hq : 0 < q) (μ : EuclideanSpace ℝ ι) :
      q * TauCeti.Probability.multivariateGaussianPDFReal μ Sx x =
        C * Real.exp (Real.log q - ⟪x - μ, Sx⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    conv_lhs => rw [← Real.exp_log hq]
    rw [show Real.exp (Real.log q) * (C * Real.exp (-⟪x - μ, Sx⁻¹.toEuclideanLin (x - μ)⟫ / 2)) =
      C * (Real.exp (Real.log q) * Real.exp (-⟪x - μ, Sx⁻¹.toEuclideanLin (x - μ)⟫ / 2)) by ring,
      ← Real.exp_add]; congr 2; ring
  have hsig (u v : ℝ) : Real.exp u / (Real.exp u + Real.exp v) = Real.sigmoid (u - v) := by
    rw [Real.sigmoid_def, div_eq_iff (by positivity : 0 < Real.exp u + Real.exp v).ne',
      inv_mul_eq_div, eq_div_iff (by positivity : 0 < 1 + Real.exp (-(u - v))).ne',
      mul_add, mul_one, ← Real.exp_add]; congr 2; ring
  rw [gaussianBayesPosterior_def, hterm p hp0 μ₁, hterm (1 - p) hp1 μ₀, ← mul_add,
    mul_div_mul_left _ _ hC, hsig]; congr 1
  have hs1 (μ : EuclideanSpace ℝ ι) : ⟪x, Sx⁻¹.toEuclideanLin μ⟫ = ⟪Sx⁻¹.toEuclideanLin μ, x⟫ :=
    real_inner_comm (Sx⁻¹.toEuclideanLin μ) x
  have hs2 (μ : EuclideanSpace ℝ ι) : ⟪μ, Sx⁻¹.toEuclideanLin x⟫ = ⟪Sx⁻¹.toEuclideanLin μ, x⟫ := by
    rw [inner_toEuclideanLin_symm_of_isHermitian hSx.inv.isHermitian μ x]; exact hs1 μ
  simp only [gaussianDiscriminantWeight_def, gaussianDiscriminantBias_def, map_sub, inner_sub_left,
    inner_sub_right]
  rw [hs1 μ₁, hs1 μ₀, hs2 μ₁, hs2 μ₀]; linarith [Real.log_div hp0.ne' hp1.ne']

variable [Fintype ν]

/-- Joint Bernoulli + shared-covariance Gaussian generative log-likelihood across `n : ν`. -/
noncomputable def gaussianGenerativeLogLik (x : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (Sx : Matrix ι ι ℝ) (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ n : ν,
    (t n * (Real.log p + Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx (x n))) +
      (1 - t n) *
        (Real.log (1 - p) + Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sx (x n))))

theorem gaussianGenerativeLogLik_def (x : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    (Sx : Matrix ι ι ℝ) (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι) :
    gaussianGenerativeLogLik x t Sx p μ₁ μ₀ = ∑ n : ν,
      (t n * (Real.log p + Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sx (x n))) +
        (1 - t n) * (Real.log (1 - p) +
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sx (x n)))) := by rfl

/-- Exact Bernoulli + quadratic Mahalanobis expansion of `gaussianGenerativeLogLik`. -/
theorem gaussianGenerativeLogLik_eq (x : ν → EuclideanSpace ℝ ι) (t : ν → ℝ)
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) (p : ℝ) (μ₁ μ₀ : EuclideanSpace ℝ ι) :
    gaussianGenerativeLogLik x t Sx p μ₁ μ₀ =
      -(Fintype.card ν : ℝ) *
          ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log Sx.det) +
        ∑ n : ν, (t n * Real.log p + (1 - t n) * Real.log (1 - p) -
          (1 / 2 : ℝ) * t n * ⟪x n - μ₁, Sx⁻¹.toEuclideanLin (x n - μ₁)⟫ -
          (1 / 2 : ℝ) * (1 - t n) * ⟪x n - μ₀, Sx⁻¹.toEuclideanLin (x n - μ₀)⟫) := by
  have hdet : 0 < Sx.det := hSx.det_pos; have h2pi : 0 < 2 * Real.pi := by positivity
  have hlog (μ y : EuclideanSpace ℝ ι) :
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ Sx y) =
        -((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log Sx.det) -
          (1 / 2 : ℝ) * ⟪y - μ, Sx⁻¹.toEuclideanLin (y - μ)⟫ := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    have hc1 := (by positivity : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)).ne'
    have hc2 := (by positivity : 0 < Sx.det ^ (-(1 : ℝ) / 2)).ne'
    rw [Real.log_mul (mul_ne_zero hc1 hc2) (Real.exp_ne_zero _), Real.log_mul hc1 hc2,
      Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp]; ring
  rw [gaussianGenerativeLogLik_def, show -(Fintype.card ν : ℝ) *
      ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log Sx.det) =
    ∑ _ : ν, (-((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * Real.log Sx.det)) by simp; ring, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hlog μ₁ (x n), hlog μ₀ (x n)]; ring

private lemma huygens_steiner_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ν → EuclideanSpace ℝ ι) {u : ν → ℝ} (hU : ∑ n : ν, u n ≠ 0) (μ : EuclideanSpace ℝ ι) :
    (∑ n : ν, u n * ⟪x n - μ, A.toEuclideanLin (x n - μ)⟫) =
      (∑ n : ν, u n * ⟪x n - ((∑ k : ν, u k)⁻¹ • ∑ k : ν, u k • x k),
        A.toEuclideanLin (x n - ((∑ k : ν, u k)⁻¹ • ∑ k : ν, u k • x k))⟫) +
      (∑ n : ν, u n) * ⟪μ - ((∑ k : ν, u k)⁻¹ • ∑ k : ν, u k • x k),
        A.toEuclideanLin (μ - ((∑ k : ν, u k)⁻¹ • ∑ k : ν, u k • x k))⟫ := by
  set U := ∑ n : ν, u n; set μHat : EuclideanSpace ℝ ι := U⁻¹ • ∑ n : ν, u n • x n
  set δ : EuclideanSpace ℝ ι := μHat - μ
  have hzero : ∑ n : ν, u n • (x n - μHat) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show (∑ n : ν, u n) • μHat = U • (U⁻¹ • ∑ n : ν, u n • x n) from rfl, smul_smul,
      mul_inv_cancel₀ hU, one_smul, sub_self]
  have hcross : ∑ n : ν, 2 * (u n * ⟪x n - μHat, A.toEuclideanLin δ⟫) = 0 := by
    rw [show ∑ n : ν, 2 * (u n * ⟪x n - μHat, A.toEuclideanLin δ⟫) =
      2 * ⟪∑ n : ν, u n • (x n - μHat), A.toEuclideanLin δ⟫ by
        rw [sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [real_inner_smul_left],
      hzero, inner_zero_left, mul_zero]
  have hpt (n : ν) : u n * ⟪x n - μ, A.toEuclideanLin (x n - μ)⟫ =
      u n * ⟪x n - μHat, A.toEuclideanLin (x n - μHat)⟫ +
        2 * (u n * ⟪x n - μHat, A.toEuclideanLin δ⟫) + u n * ⟪δ, A.toEuclideanLin δ⟫ := by
    rw [show x n - μ = (x n - μHat) + δ by simp [δ], map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_toEuclideanLin_symm_of_isHermitian hA δ (x n - μHat)]; ring
  have hneg : ⟪μ - μHat, A.toEuclideanLin (μ - μHat)⟫ = ⟪δ, A.toEuclideanLin δ⟫ := by
    rw [show μ - μHat = -δ by simp [δ], map_neg, inner_neg_left, inner_neg_right, neg_neg]
  simp_rw [hpt, Finset.sum_add_distrib, hcross, add_zero, ← Finset.sum_mul, hneg]; rfl

/-- Exact Kullback–Leibler + Mahalanobis optimality gap for `gaussianGenerativeLogLik`. -/
theorem gaussianGenerativeLogLik_sub_eq (x : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (hN₁ : 0 < ∑ n : ν, t n) (hN₁_lt : ∑ n : ν, t n < (Fintype.card ν : ℝ))
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₀ : EuclideanSpace ℝ ι) :
    gaussianGenerativeLogLik x t Sx (empiricalLogisticPrior t)
        (empiricalClassOneMean x t) (empiricalClassZeroMean x t) -
      gaussianGenerativeLogLik x t Sx p μ₁ μ₀ =
      (Fintype.card ν : ℝ) *
          (bernoulliNLL (empiricalLogisticPrior t) (Real.log (p / (1 - p))) -
            bernoulliNLL (empiricalLogisticPrior t)
              (Real.log (empiricalLogisticPrior t / (1 - empiricalLogisticPrior t)))) +
        (1 / 2 : ℝ) * (∑ n : ν, t n) *
          ⟪μ₁ - empiricalClassOneMean x t, Sx⁻¹.toEuclideanLin (μ₁ - empiricalClassOneMean x t)⟫ +
        (1 / 2 : ℝ) * (∑ n : ν, (1 - t n)) *
          ⟪μ₀ - empiricalClassZeroMean x t,
            Sx⁻¹.toEuclideanLin (μ₀ - empiricalClassZeroMean x t)⟫ := by
  have hpHat := empiricalLogisticPrior_mem_Ioo hN₁ hN₁_lt
  have hN : 0 < (Fintype.card ν : ℝ) := hN₁.trans hN₁_lt
  have hsum0 : ∑ n : ν, (1 - t n) = (Fintype.card ν : ℝ) - ∑ n : ν, t n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hN₀ : 0 < ∑ n : ν, (1 - t n) := by linarith
  have hbern (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
      ∑ n : ν, (t n * Real.log q + (1 - t n) * Real.log (1 - q)) =
        -(Fintype.card ν : ℝ) *
          bernoulliNLL (empiricalLogisticPrior t) (Real.log (q / (1 - q))) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, bernoulliNLL_def,
      Real.sigmoid_log_div_one_sub hq.1 hq.2, empiricalLogisticPrior_def]
    field_simp [hN.ne']; ring
  have hhs₁ := huygens_steiner_toEuclideanLin hSx.inv.isHermitian x hN₁.ne' μ₁
  have hhs₀ := huygens_steiner_toEuclideanLin hSx.inv.isHermitian x hN₀.ne' μ₀
  rw [← empiricalClassOneMean_def] at hhs₁; rw [← empiricalClassZeroMean_def] at hhs₀
  rw [gaussianGenerativeLogLik_eq x t hSx _ _ _, gaussianGenerativeLogLik_eq x t hSx p μ₁ μ₀]
  have hsplit (q : ℝ) (m₁ m₀ : EuclideanSpace ℝ ι) :
      ∑ n : ν, (t n * Real.log q + (1 - t n) * Real.log (1 - q) -
          (1 / 2 : ℝ) * t n * ⟪x n - m₁, Sx⁻¹.toEuclideanLin (x n - m₁)⟫ -
          (1 / 2 : ℝ) * (1 - t n) * ⟪x n - m₀, Sx⁻¹.toEuclideanLin (x n - m₀)⟫) =
      (∑ n : ν, (t n * Real.log q + (1 - t n) * Real.log (1 - q))) -
        (1 / 2 : ℝ) * (∑ n : ν, t n * ⟪x n - m₁, Sx⁻¹.toEuclideanLin (x n - m₁)⟫) -
        (1 / 2 : ℝ) * (∑ n : ν, (1 - t n) * ⟪x n - m₀, Sx⁻¹.toEuclideanLin (x n - m₀)⟫) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsplit, hbern _ hpHat, hbern p hp, hhs₁, hhs₀]; ring

/-- Global upper bound `gaussianGenerativeLogLik x t Sx p μ₁ μ₀ ≤ gaussianGenerativeLogLik ...` at
the empirical prior and class means. -/
theorem gaussianGenerativeLogLik_le_empirical (x : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (hN₁ : 0 < ∑ n : ν, t n) (hN₁_lt : ∑ n : ν, t n < (Fintype.card ν : ℝ))
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₀ : EuclideanSpace ℝ ι) :
    gaussianGenerativeLogLik x t Sx p μ₁ μ₀ ≤
      gaussianGenerativeLogLik x t Sx (empiricalLogisticPrior t)
        (empiricalClassOneMean x t) (empiricalClassZeroMean x t) := by
  refine sub_nonneg.mp ?_; rw [gaussianGenerativeLogLik_sub_eq x hN₁ hN₁_lt hSx hp μ₁ μ₀]
  have hpHat := empiricalLogisticPrior_mem_Ioo hN₁ hN₁_lt
  have hmin := (isMinOn_bernoulliNLL_iff hpHat _).mpr rfl (Set.mem_univ (Real.log (p / (1 - p))))
  have hsum0 : 0 < ∑ n : ν, (1 - t n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; linarith
  linarith [mul_nonneg (by positivity : 0 ≤ (Fintype.card ν : ℝ)) (sub_nonneg.mpr hmin),
    mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ∑ n : ν, t n)
      (inner_toEuclideanLin_nonneg_of_posDef hSx.inv (μ₁ - empiricalClassOneMean x t)),
    mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ∑ n : ν, (1 - t n))
      (inner_toEuclideanLin_nonneg_of_posDef hSx.inv (μ₀ - empiricalClassZeroMean x t))]

/-- Equality in `gaussianGenerativeLogLik_le_empirical` iff `(p, μ₁, μ₀) = (p̂, μ̂₁, μ̂₀)`. -/
theorem gaussianGenerativeLogLik_eq_empirical_iff (x : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (hN₁ : 0 < ∑ n : ν, t n) (hN₁_lt : ∑ n : ν, t n < (Fintype.card ν : ℝ))
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₀ : EuclideanSpace ℝ ι) :
    gaussianGenerativeLogLik x t Sx p μ₁ μ₀ =
        gaussianGenerativeLogLik x t Sx (empiricalLogisticPrior t)
          (empiricalClassOneMean x t) (empiricalClassZeroMean x t) ↔
      p = empiricalLogisticPrior t ∧
        μ₁ = empiricalClassOneMean x t ∧ μ₀ = empiricalClassZeroMean x t := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hgap := gaussianGenerativeLogLik_sub_eq x hN₁ hN₁_lt hSx hp μ₁ μ₀; rw [heq, sub_self] at hgap
  have hpHat := empiricalLogisticPrior_mem_Ioo hN₁ hN₁_lt
  have hN : 0 < (Fintype.card ν : ℝ) := hN₁.trans hN₁_lt
  have hsum0 : 0 < ∑ n : ν, (1 - t n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; linarith
  have hc1 : 0 < (1 / 2 : ℝ) * ∑ n : ν, t n := by positivity
  have hc0 : 0 < (1 / 2 : ℝ) * ∑ n : ν, (1 - t n) := by positivity
  have hb := (isMinOn_bernoulliNLL_iff hpHat _).mpr rfl (Set.mem_univ (Real.log (p / (1 - p))))
  have ht1 := mul_nonneg hN.le (sub_nonneg.mpr hb)
  have ht2 := mul_nonneg hc1.le
    (inner_toEuclideanLin_nonneg_of_posDef hSx.inv (μ₁ - empiricalClassOneMean x t))
  have ht3 := mul_nonneg hc0.le
    (inner_toEuclideanLin_nonneg_of_posDef hSx.inv (μ₀ - empiricalClassZeroMean x t))
  have h0_1 : bernoulliNLL (empiricalLogisticPrior t) (Real.log (p / (1 - p))) =
      bernoulliNLL (empiricalLogisticPrior t)
        (Real.log (empiricalLogisticPrior t / (1 - empiricalLogisticPrior t))) :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (Fintype.card ν : ℝ) * _ = 0)).resolve_left hN.ne')
  have hp_eq : p = empiricalLogisticPrior t := by
    have hs := congrArg Real.sigmoid
      ((isMinOn_bernoulliNLL_iff hpHat (Real.log (p / (1 - p)))).mp fun η hη ↦ by
        rw [h0_1]; exact (isMinOn_bernoulliNLL_iff hpHat _).mpr rfl hη)
    rwa [Real.sigmoid_log_div_one_sub hp.1 hp.2, Real.sigmoid_log_div_one_sub hpHat.1 hpHat.2] at hs
  refine ⟨hp_eq,
    sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff_of_posDef hSx.inv _).mp
      ((mul_eq_zero.mp (by linarith : ((1 / 2 : ℝ) * ∑ n, t n) * _ = 0)).resolve_left hc1.ne')),
    sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff_of_posDef hSx.inv _).mp
      ((mul_eq_zero.mp (by linarith : ((1 / 2 : ℝ) * ∑ n, (1 - t n)) * _ = 0)).resolve_left
        hc0.ne'))⟩

/-- Unique joint MLE optimality of `(empiricalLogisticPrior t, empiricalClassOneMean x t,
empiricalClassZeroMean x t)` on `{q | q.1 ∈ Set.Ioo 0 1}`. -/
theorem existsUnique_isMaxOn_gaussianGenerativeLogLik (x : ν → EuclideanSpace ℝ ι) {t : ν → ℝ}
    (hN₁ : 0 < ∑ n : ν, t n) (hN₁_lt : ∑ n : ν, t n < (Fintype.card ν : ℝ))
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) :
    ∃! qStar : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      qStar.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsMaxOn (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          gaussianGenerativeLogLik x t Sx q.1 q.2.1 q.2.2) {q | q.1 ∈ Set.Ioo (0 : ℝ) 1} qStar := by
  let qHat : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (empiricalLogisticPrior t, empiricalClassOneMean x t, empiricalClassZeroMean x t)
  have hmem : qHat.1 ∈ Set.Ioo (0 : ℝ) 1 := empiricalLogisticPrior_mem_Ioo hN₁ hN₁_lt
  refine ⟨qHat, ⟨hmem, fun q hq ↦ gaussianGenerativeLogLik_le_empirical x hN₁ hN₁_lt hSx hq
    q.2.1 q.2.2⟩, fun q ⟨hq, hqmax⟩ ↦ ?_⟩
  obtain ⟨hp, h₁, h₀⟩ := (gaussianGenerativeLogLik_eq_empirical_iff x hN₁ hN₁_lt hSx hq
    q.2.1 q.2.2).mp (le_antisymm
      (gaussianGenerativeLogLik_le_empirical x hN₁ hN₁_lt hSx hq q.2.1 q.2.2) (hqmax hmem))
  exact Prod.ext hp (Prod.ext h₁ h₀)
end GaussianGenerative

/-! ### Multinomial softmax multi-class logistic regression and binary reduction -/

section MultinomialSoftmax
variable {ι ν Λ : Type*} [Fintype ι] [Fintype Λ]

/-- Multinomial softmax probability `exp ⟪x, θ l⟫ / ∑ j : Λ, exp ⟪x, θ j⟫` of class `l : Λ`. -/
noncomputable def multinomialLogisticProb (x : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) : ℝ := Real.exp ⟪x, θ l⟫ / ∑ j : Λ, Real.exp ⟪x, θ j⟫

theorem multinomialLogisticProb_def (x : EuclideanSpace ℝ ι) (θ : Λ → EuclideanSpace ℝ ι) :
    multinomialLogisticProb x θ = fun l ↦ Real.exp ⟪x, θ l⟫ / ∑ j : Λ, Real.exp ⟪x, θ j⟫ := by rfl

@[simp, grind =]
theorem multinomialLogisticProb_apply (x : EuclideanSpace ℝ ι) (θ : Λ → EuclideanSpace ℝ ι)
    (l :
    Λ) : multinomialLogisticProb x θ l = Real.exp ⟪x, θ l⟫ / ∑ j : Λ, Real.exp ⟪x, θ j⟫ := by rfl

/-- Nonnegativity of `multinomialLogisticProb x θ l`. -/
theorem multinomialLogisticProb_nonneg (x : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) : 0 ≤ multinomialLogisticProb x θ l :=
  Finset.softmax_nonneg Finset.univ (fun j ↦ ⟪x, θ j⟫) l

/-- Strict positivity `0 < multinomialLogisticProb x θ l` when `[Nonempty Λ]`. -/
theorem multinomialLogisticProb_pos [Nonempty Λ] (x : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) : 0 < multinomialLogisticProb x θ l :=
  Finset.softmax_pos Finset.univ_nonempty (fun j ↦ ⟪x, θ j⟫) l

/-- Softmax probabilities `multinomialLogisticProb x θ` sum to `1` when `[Nonempty Λ]`. -/
@[grind =]
theorem sum_multinomialLogisticProb [Nonempty Λ] (x : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) : ∑ l : Λ, multinomialLogisticProb x θ l = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun j ↦ ⟪x, θ j⟫)

/-- Log-softmax identity `log (y_l(θ)) = ⟪x, θ l⟫ - logSumExp (j ↦ ⟪x, θ j⟫)`. -/
theorem log_multinomialLogisticProb [Nonempty Λ] (x : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) : Real.log (multinomialLogisticProb x θ l) =
      ⟪x, θ l⟫ - (Finset.univ : Finset Λ).logSumExp (fun j ↦ ⟪x, θ j⟫) :=
  Finset.log_softmax Finset.univ_nonempty (fun j ↦ ⟪x, θ j⟫) l

private lemma hasFDerivAt_logSumExp_update [DecidableEq Λ] [Nonempty Λ] (u : EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (j : Λ) :
    HasFDerivAt (fun w ↦ (Finset.univ : Finset Λ).logSumExp (fun k ↦ ⟪u, Function.update θ j w k⟫))
      (multinomialLogisticProb u θ j • innerSL ℝ u) (θ j) := by
  have hexp : HasFDerivAt (fun w ↦ ∑ k : Λ, Real.exp ⟪u, Function.update θ j w k⟫)
      (Real.exp ⟪u, θ j⟫ • innerSL ℝ u) (θ j) := by
    have hs := HasFDerivAt.fun_sum (u := (Finset.univ : Finset Λ))
      (A := fun k w ↦ Real.exp ⟪u, Function.update θ j w k⟫)
      (A' := fun k ↦ if k = j then Real.exp ⟪u, θ j⟫ • innerSL ℝ u else 0) (x := θ j) fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa only [Function.update_self, ↓reduceIte] using
            hasFDerivAt_exp_inner u (θ k)
        · simpa only [Function.update_of_ne hkj, hkj, ↓reduceIte] using
            hasFDerivAt_const (Real.exp ⟪u, θ k⟫) (θ j)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hs
  have hZ : 0 < ∑ k : Λ, Real.exp ⟪u, Function.update θ j (θ j) k⟫ := by
    simpa only [Function.update_eq_self] using
      Finset.sum_exp_pos (Finset.univ_nonempty (α := Λ)) (fun k ↦ ⟪u, θ k⟫)
  refine (((Real.hasDerivAt_log hZ.ne').comp_hasFDerivAt (θ j) hexp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; simp [Function.update_eq_self, div_eq_inv_mul]; ring

variable [Fintype ν]

/-- Multinomial cross-entropy `-∑ n : ν, ∑ l : Λ, t n l * log (multinomialLogisticProb (x n) θ l)`.
-/
noncomputable def multinomialLogisticNLL (x : ν → EuclideanSpace ℝ ι) (t : ν → Λ → ℝ)
    (θ : Λ → EuclideanSpace ℝ ι) : ℝ :=
  -∑ n : ν, ∑ l : Λ, t n l * Real.log (multinomialLogisticProb (x n) θ l)

theorem multinomialLogisticNLL_def (x : ν → EuclideanSpace ℝ ι) (t : ν → Λ → ℝ)
    (θ : Λ → EuclideanSpace ℝ ι) : multinomialLogisticNLL x t θ =
      -∑ n : ν, ∑ l : Λ, t n l * Real.log (multinomialLogisticProb (x n) θ l) := by rfl

/-- General log-sum-exp identity for `multinomialLogisticNLL` (arbitrary soft targets `t`). -/
theorem multinomialLogisticNLL_eq_sum_logSumExp [Nonempty Λ] (x : ν → EuclideanSpace ℝ ι)
    (t : ν → Λ → ℝ) (θ : Λ → EuclideanSpace ℝ ι) : multinomialLogisticNLL x t θ = ∑ n : ν,
      ((∑ l : Λ, t n l) * (Finset.univ : Finset Λ).logSumExp (fun j ↦ ⟪x n, θ j⟫) -
        ∑ l : Λ, t n l * ⟪x n, θ l⟫) := by
  rw [multinomialLogisticNLL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [log_multinomialLogisticProb (x n) θ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Normalized log-sum-exp identity for `multinomialLogisticNLL` when `∑ l : Λ, t n l = 1`. -/
theorem multinomialLogisticNLL_eq_sum_logSumExp_of_sum_eq_one [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) {t : ν → Λ → ℝ} (ht : ∀ n, ∑ l : Λ, t n l = 1)
    (θ : Λ → EuclideanSpace ℝ ι) : multinomialLogisticNLL x t θ = ∑ n : ν,
      ((Finset.univ : Finset Λ).logSumExp (fun j ↦ ⟪x n, θ j⟫) - ∑ l : Λ, t n l * ⟪x n, θ l⟫) := by
  simpa only [ht, one_mul] using multinomialLogisticNLL_eq_sum_logSumExp x t θ

/-- Global joint convexity of `multinomialLogisticNLL x t` whenever `0 ≤ ∑ l : Λ, t n l`. -/
theorem convexOn_univ_multinomialLogisticNLL_of_sum_nonneg [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) {t : ν → Λ → ℝ} (ht : ∀ n, 0 ≤ ∑ l : Λ, t n l) :
    ConvexOn ℝ Set.univ (multinomialLogisticNLL x t) := by
  rw [funext (multinomialLogisticNLL_eq_sum_logSumExp x t)]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hlse := (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := Λ))).2
    (Set.mem_univ (fun j ↦ ⟪x n, u j⟫)) (Set.mem_univ (fun j ↦ ⟪x n, v j⟫)) ha hb hab
  have harg : (fun j : Λ ↦ ⟪x n, (a • u + b • v) j⟫) =
      a • (fun j ↦ ⟪x n, u j⟫) + b • (fun j ↦ ⟪x n, v j⟫) := by
    ext j; simp [inner_add_right, real_inner_smul_right]
  have hlin : (∑ l : Λ, t n l * ⟪x n, (a • u + b • v) l⟫) =
      a * (∑ l : Λ, t n l * ⟪x n, u l⟫) + b * (∑ l : Λ, t n l * ⟪x n, v l⟫) := by
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [harg, hlin]; simp only [smul_eq_mul] at hlse
  nlinarith [ht n, mul_le_mul_of_nonneg_left hlse (ht n)]

/-- Global joint convexity of `multinomialLogisticNLL x t` when `∑ l : Λ, t n l = 1`. -/
theorem convexOn_univ_multinomialLogisticNLL [Nonempty Λ] (x : ν → EuclideanSpace ℝ ι)
    {t : ν → Λ → ℝ} (ht : ∀ n, ∑ l : Λ, t n l = 1) :
    ConvexOn ℝ Set.univ (multinomialLogisticNLL x t) :=
  convexOn_univ_multinomialLogisticNLL_of_sum_nonneg x fun n ↦ by rw [ht n]; norm_num

/-- General partial gradient of `multinomialLogisticNLL` with respect to `θ l` (arbitrary `t`). -/
theorem hasGradientAt_multinomialLogisticNLL_update [DecidableEq Λ] [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) (t : ν → Λ → ℝ) (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) :
    HasGradientAt (fun w ↦ multinomialLogisticNLL x t (Function.update θ l w))
      (∑ n : ν, ((∑ j : Λ, t n j) * multinomialLogisticProb (x n) θ l - t n l) • x n) (θ l) := by
  rw [hasGradientAt_iff_hasFDerivAt, funext fun w ↦
    multinomialLogisticNLL_eq_sum_logSumExp x t (Function.update θ l w), map_sum]
  refine HasFDerivAt.fun_sum fun n _ ↦ ?_
  have hlin : HasFDerivAt (fun w ↦ ∑ j : Λ, t n j * ⟪x n, Function.update θ l w j⟫)
      (t n l • innerSL ℝ (x n)) (θ l) := by
    have hs := HasFDerivAt.fun_sum (u := (Finset.univ : Finset Λ))
      (A := fun j w ↦ t n j * ⟪x n, Function.update θ l w j⟫)
      (A' := fun j ↦ if j = l then t n l • innerSL ℝ (x n) else 0) (x := θ l) fun j _ ↦ by
        by_cases hjl : j = l
        · subst hjl; simpa only [Function.update_self, ↓reduceIte] using
            ((hasFDerivAt_inner_const_left (x n) (θ j)).const_mul (t n j))
        · simpa only [Function.update_of_ne hjl, hjl, ↓reduceIte] using
            hasFDerivAt_const (t n j * ⟪x n, θ j⟫) (θ l)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hs
  refine (((hasFDerivAt_logSumExp_update (x n) θ l).const_mul (∑ j : Λ, t n j)).sub
    hlin).congr_fderiv ?_; ext v; simp; ring

/-- Normalized partial gradient of `multinomialLogisticNLL` when `∑ j : Λ, t n j = 1`. -/
theorem hasGradientAt_multinomialLogisticNLL_update_of_sum_eq_one [DecidableEq Λ] [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) {t : ν → Λ → ℝ} (ht : ∀ n, ∑ j : Λ, t n j = 1)
    (θ : Λ → EuclideanSpace ℝ ι) (l : Λ) :
    HasGradientAt (fun w ↦ multinomialLogisticNLL x t (Function.update θ l w))
      (∑ n : ν, (multinomialLogisticProb (x n) θ l - t n l) • x n) (θ l) := by
  simpa only [ht, one_mul] using hasGradientAt_multinomialLogisticNLL_update x t θ l

/-- `(l, j)` second-derivative block matrix `∑ n, y_{n,l} (δ_{l,j} - y_{n,j}) x_n x_nᵀ`. -/
noncomputable def multinomialHessianBlock [DecidableEq Λ] (x : ν → EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l j : Λ) : Matrix ι ι ℝ :=
  ∑ n : ν, (multinomialLogisticProb (x n) θ l *
    ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j)) •
      Matrix.of fun d₁ d₂ ↦ (x n).ofLp d₁ * (x n).ofLp d₂

theorem multinomialHessianBlock_def [DecidableEq Λ] (x : ν → EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l j : Λ) : multinomialHessianBlock x θ l j = ∑ n : ν,
      (multinomialLogisticProb (x n) θ l *
        ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j)) •
          Matrix.of fun d₁ d₂ ↦ (x n).ofLp d₁ * (x n).ofLp d₂ := by rfl

@[simp, grind =]
theorem multinomialHessianBlock_apply [DecidableEq Λ] (x : ν → EuclideanSpace ℝ ι)
    (θ : Λ → EuclideanSpace ℝ ι) (l j : Λ) (d₁ d₂ : ι) :
    multinomialHessianBlock x θ l j d₁ d₂ = ∑ n : ν,
      multinomialLogisticProb (x n) θ l *
        ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j) *
        ((x n).ofLp d₁ * (x n).ofLp d₂) := by simp [multinomialHessianBlock_def, Matrix.sum_apply]

private lemma toEuclideanLin_multinomialHessianBlock [DecidableEq ι] [DecidableEq Λ]
    (x : ν → EuclideanSpace ℝ ι) (θ : Λ → EuclideanSpace ℝ ι) (l j : Λ) (v : EuclideanSpace ℝ ι) :
    (multinomialHessianBlock x θ l j).toEuclideanLin v = ∑ n : ν,
      (multinomialLogisticProb (x n) θ l *
        ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j) * ⟪x n, v⟫) • x n := by
  rw [multinomialHessianBlock_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProd, smul_smul]

/-- Exact `(l, j)` block Fréchet derivative of the partial gradient of `multinomialLogisticNLL`
under `∑ k : Λ, t n k = 1`. -/
theorem hasFDerivAt_gradient_multinomialLogisticNLL_update [DecidableEq ι] [DecidableEq Λ]
    [Nonempty Λ] (x : ν → EuclideanSpace ℝ ι) {t : ν → Λ → ℝ} (ht : ∀ n, ∑ k : Λ, t n k = 1)
    (θ : Λ → EuclideanSpace ℝ ι) (l j : Λ) :
    HasFDerivAt
      (fun w ↦ gradient (fun u ↦ multinomialLogisticNLL x t
        (Function.update (Function.update θ j w) l u)) (Function.update θ j w l))
      (multinomialHessianBlock x θ l j).toEuclideanLin.toContinuousLinearMap (θ j) := by
  rw [funext fun w ↦
    (hasGradientAt_multinomialLogisticNLL_update_of_sum_eq_one x ht (Function.update θ j w)
      l).gradient]
  have hprob (n : ν) :
      HasFDerivAt (fun w ↦ multinomialLogisticProb (x n) (Function.update θ j w) l)
        ((multinomialLogisticProb (x n) θ l *
          ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j)) •
          innerSL ℝ (x n)) (θ j) := by
    have heq : (fun w ↦ multinomialLogisticProb (x n) (Function.update θ j w) l) =
        fun w ↦ Real.exp (⟪x n, Function.update θ j w l⟫ -
          (Finset.univ : Finset Λ).logSumExp (fun k ↦ ⟪x n, Function.update θ j w k⟫)) := by
      ext w; rw [← log_multinomialLogisticProb (x n) (Function.update θ j w) l,
        Real.exp_log (multinomialLogisticProb_pos (x n) (Function.update θ j w) l)]
    have hlin : HasFDerivAt (fun w ↦ ⟪x n, Function.update θ j w l⟫)
        ((if l = j then (1 : ℝ) else 0) • innerSL ℝ (x n)) (θ j) := by
      by_cases hlj : l = j
      · subst hlj; simpa only [Function.update_self, ↓reduceIte, one_smul] using
          hasFDerivAt_inner_const_left (x n) (θ l)
      · simpa only [Function.update_of_ne hlj, hlj, ↓reduceIte, zero_smul] using
          hasFDerivAt_const ⟪x n, θ l⟫ (θ j)
    have hsub := hlin.sub (hasFDerivAt_logSumExp_update (x n) θ j); rw [heq]
    refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt (θ j) hsub).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; dsimp only [Pi.sub_apply]
    rw [Function.update_eq_self, ← log_multinomialLogisticProb (x n) θ l,
      Real.exp_log (multinomialLogisticProb_pos (x n) θ l)]
    simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]; ring
  refine (HasFDerivAt.fun_sum fun n _ ↦ ((hprob n).sub_const (t n l)).smul_const (x n)).congr_fderiv
    ?_; ext v d; simp [toEuclideanLin_multinomialHessianBlock]

/-- Exact softmax-variance identity for the joint Hessian quadratic form across all class blocks. -/
theorem sum_inner_multinomialHessianBlock_eq [DecidableEq ι] [DecidableEq Λ] [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) (θ v : Λ → EuclideanSpace ℝ ι) :
    (∑ l : Λ, ∑ j : Λ, ⟪v l, (multinomialHessianBlock x θ l j).toEuclideanLin (v j)⟫) =
      ∑ n : ν, ∑ l : Λ, multinomialLogisticProb (x n) θ l *
        (⟪x n, v l⟫ - ∑ k : Λ, multinomialLogisticProb (x n) θ k * ⟪x n, v k⟫) ^ 2 := by
  have hpt (l j : Λ) : ⟪v l, (multinomialHessianBlock x θ l j).toEuclideanLin (v j)⟫ =
      ∑ n : ν, multinomialLogisticProb (x n) θ l *
        ((if l = j then (1 : ℝ) else 0) - multinomialLogisticProb (x n) θ j) *
        ⟪x n, v l⟫ * ⟪x n, v j⟫ := by
    rw [toEuclideanLin_multinomialHessianBlock, inner_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [real_inner_smul_right, real_inner_comm (v l) (x n)]; ring
  simp_rw [hpt]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  set y : Λ → ℝ := multinomialLogisticProb (x n) θ
  set a : Λ → ℝ := fun k ↦ ⟪x n, v k⟫; set m : ℝ := ∑ k : Λ, y k * a k
  have hy_sum : ∑ l : Λ, y l = 1 := sum_multinomialLogisticProb (x n) θ
  have hinner (l : Λ) : (∑ j : Λ, y l * ((if l = j then (1 : ℝ) else 0) - y j) * a l * a j) =
      y l * a l ^ 2 - (y l * a l) * m := by
    have hsplit (j : Λ) : y l * ((if l = j then (1 : ℝ) else 0) - y j) * a l * a j =
        (if j = l then y l * a l ^ 2 else 0) - (y l * a l) * (y j * a j) := by
      by_cases hjl : j = l
      · subst hjl; simp [sq]; ring
      · have hlj : l ≠ j := fun h ↦ hjl h.symm
        simp [hlj, hjl]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
    simp only [Finset.mem_univ, ↓reduceIte]; rfl
  have hlhs : (∑ l : Λ, ∑ j : Λ, y l * ((if l = j then (1 : ℝ) else 0) - y j) * a l * a j) =
      (∑ l : Λ, y l * a l ^ 2) - m ^ 2 := by
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul]; change _ - m * m = _; ring
  have hrhs : (∑ l : Λ, y l * (a l - m) ^ 2) = (∑ l : Λ, y l * a l ^ 2) - m ^ 2 := by
    have hexp (l : Λ) : y l * (a l - m) ^ 2 = y l * a l ^ 2 - 2 * m * (y l * a l) + m ^ 2 * y l :=
      by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ l : Λ, y l * a l ^ 2) - 2 * m * m + m ^ 2 * (∑ l : Λ, y l) = _; rw [hy_sum]; ring
  exact hlhs.trans hrhs.symm

/-- Nonnegativity (positive semidefiniteness) of the joint multinomial Hessian quadratic form. -/
theorem sum_inner_multinomialHessianBlock_nonneg [DecidableEq ι] [DecidableEq Λ] [Nonempty Λ]
    (x : ν → EuclideanSpace ℝ ι) (θ v : Λ → EuclideanSpace ℝ ι) :
    0 ≤ ∑ l : Λ, ∑ j : Λ, ⟪v l, (multinomialHessianBlock x θ l j).toEuclideanLin (v j)⟫ := by
  rw [sum_inner_multinomialHessianBlock_eq]
  exact Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (multinomialLogisticProb_nonneg (x n) θ l) (sq_nonneg _)
end MultinomialSoftmax

section BinaryReduction
variable {ι ν : Type*} [Fintype ι]
/-- Binary (`Fin 2`, `θ 0 = 0`) reduction of class-`1` softmax probability to `Real.sigmoid`. -/
theorem multinomialLogisticProb_fin2_one (u : EuclideanSpace ℝ ι)
    {θ : Fin 2 → EuclideanSpace ℝ ι} (hθ₀ : θ 0 = 0) :
    multinomialLogisticProb u θ 1 = Real.sigmoid ⟪u, θ 1⟫ := by
  rw [multinomialLogisticProb_apply, Fin.sum_univ_two, hθ₀, inner_zero_right, Real.exp_zero,
    Real.sigmoid_def, Real.exp_neg]
  field_simp [(by positivity : 0 < 1 + Real.exp ⟪u, θ 1⟫).ne']; ring

/-- Binary (`Fin 2`, `θ 0 = 0`) reduction of class-`0` softmax probability to `1 - Real.sigmoid`. -/
theorem multinomialLogisticProb_fin2_zero (u : EuclideanSpace ℝ ι)
    {θ : Fin 2 → EuclideanSpace ℝ ι} (hθ₀ : θ 0 = 0) :
    multinomialLogisticProb u θ 0 = 1 - Real.sigmoid ⟪u, θ 1⟫ := by
  have hsum := sum_multinomialLogisticProb u θ
  rw [Fin.sum_univ_two, multinomialLogisticProb_fin2_one u hθ₀] at hsum; linarith

/-- Exact dataset-level reduction of `multinomialLogisticNLL` on `Fin 2` to `logisticDataNLL`. -/
theorem multinomialLogisticNLL_fin2_eq_logisticDataNLL [Fintype ν]
    (x : ν → EuclideanSpace ℝ ι) {t : ν → Fin 2 → ℝ} (ht : ∀ n, t n 0 + t n 1 = 1)
    {θ : Fin 2 → EuclideanSpace ℝ ι} (hθ₀ : θ 0 = 0) :
    multinomialLogisticNLL x t θ = logisticDataNLL x (fun n ↦ t n 1) (θ 1) := by
  rw [multinomialLogisticNLL_def, logisticDataNLL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.sum_univ_two, multinomialLogisticProb_fin2_zero (x n) hθ₀,
    multinomialLogisticProb_fin2_one (x n) hθ₀, show t n 0 = 1 - t n 1 by linarith [ht n],
    bernoulliNLL_def]; ring
end BinaryReduction

/-! ### Two-dimensional non-vacuity witnesses and sharpness counterexamples -/

section Witnesses
private lemma matrix_one_inv_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Balanced-target witness on `EuclideanSpace ℝ (Fin 2)`: `logisticMAP = 0` at `t = (1/2, 1/2)`. -/
theorem logisticMAP_fin2_balanced_eq_zero :
    logisticMAP (fun i : Fin 2 ↦ EuclideanSpace.single i 1) (fun _ ↦ (1 / 2 : ℝ)) 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  symm; rw [eq_logisticMAP_iff_gradient_eq_zero _ _ 0 Matrix.PosDef.one 0,
    (hasGradientAt_logisticPostPotential _ _ 0 Matrix.PosDef.one 0).gradient]
  simp [logisticProb_zero_right]

/-- Closed-form Laplace covariance `(4 / 5) • 1` at `θ = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem logisticLaplaceCov_fin2_zero_eq :
    logisticLaplaceCov (fun i : Fin 2 ↦ EuclideanSpace.single i 1)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hH : logisticHessian (fun i : Fin 2 ↦ EuclideanSpace.single i 1) 0 +
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = (5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [matrix_one_inv_fin2]; ext i j; rw [Matrix.add_apply, logisticHessian_eq_sum]
    simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      logisticProb_zero_right, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [logisticLaplaceCov_def, hH]
  exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul, mul_one]; norm_num)

/-- Asymmetric-target witness on `EuclideanSpace ℝ (Fin 2)`: for `t = ![1, 0]`, `logisticMAP ≠ 0`.
-/
theorem logisticMAP_fin2_asymmetric_ne_zero :
    logisticMAP (fun i : Fin 2 ↦ EuclideanSpace.single i 1) ![1, (0 : ℝ)] 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  intro h0
  have hg := (eq_logisticMAP_iff_gradient_eq_zero _ ![1, (0 : ℝ)] 0 Matrix.PosDef.one 0).mp h0.symm
  rw [(hasGradientAt_logisticPostPotential _ ![1, (0 : ℝ)] 0 Matrix.PosDef.one 0).gradient] at hg
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  simp [Fin.sum_univ_two, logisticProb_zero_right] at hc0; norm_num at hc0

/-- Concrete `Fin 2` witness for `gaussianBayesPosterior_eq_sigmoid` at `μ₁ = (1, 0)`,
`μ₀ = (-1, 0)`, `Sx = 1`, and `p = 1 / 2`. -/
theorem gaussianBayesPosterior_fin2_half_eq_sigmoid (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianBayesPosterior (1 / 2) (WithLp.toLp 2 ![1, (0 : ℝ)])
      (WithLp.toLp 2 ![-1, (0 : ℝ)]) (1 : Matrix (Fin 2) (Fin 2) ℝ) x =
      Real.sigmoid (2 * x 0) := by
  rw [gaussianBayesPosterior_eq_sigmoid (by norm_num) _ _ Matrix.PosDef.one x,
    gaussianDiscriminantWeight_def,
    gaussianDiscriminantBias_half _ _ Matrix.PosDef.one.isHermitian]; congr 1
  have hsum : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) +
      WithLp.toLp 2 ![-1, (0 : ℝ)] = 0 := by ext i; fin_cases i <;> simp
  have hone (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by ext i; simp
  rw [matrix_one_inv_fin2, hone, hsum, inner_zero_left, mul_zero, add_zero]
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Sharpness of `∑ j, t n j = 1` on `Λ = Fin 2`, `ι = Fin 2`: at `t 0 = (1, 1)` (`∑ = 2 ≠ 1`),
`HasGradientAt` fails for the unnormalized `(y_{n,0} - t_{n,0}) x_n` formula. -/
theorem not_hasGradientAt_multinomialLogisticNLL_fin2_naive :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, (0 : ℝ)]
    let t : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
    ¬ HasGradientAt (fun w ↦ multinomialLogisticNLL x t (Function.update θ 0 w))
        (∑ n : Fin 1, (multinomialLogisticProb (x n) θ 0 - t n 0) • x n) (θ 0) := by
  dsimp only; intro hnaive
  have h := (hasGradientAt_multinomialLogisticNLL_update
    (fun _ : Fin 1 ↦ WithLp.toLp 2 ![1, (0 : ℝ)])
    (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (1 : ℝ)) 0 0).unique hnaive
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hy0 : multinomialLogisticProb (WithLp.toLp 2 ![1, (0 : ℝ)]) 0 (0 : Fin 2) = 1 / 2 := by
    rw [multinomialLogisticProb_fin2_zero _ rfl]; simp; norm_num
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, hy0, PiLp.smul_apply, smul_eq_mul] at hc0
  change ((1 + 1) * (1 / 2 : ℝ) - 1) * 1 = (1 / 2 - 1) * 1 at hc0; norm_num at hc0

/-- Sharpness of `0 ≤ ∑ l, t n l` for convexity: at `t 0 = (-1, -1)` on `Λ = Fin 2`,
`multinomialLogisticNLL` fails to be convex on `Set.univ`. -/
theorem not_convexOn_univ_multinomialLogisticNLL_fin2_neg :
    ¬ ConvexOn ℝ Set.univ
        (multinomialLogisticNLL
          (fun _ : Fin 1 ↦ (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)))
          (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (-1 : ℝ))) := by
  intro hconv
  let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, (0 : ℝ)]
  let t : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -1
  let θS (s : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![s, (0 : ℝ)]]
  have heval (s : ℝ) : multinomialLogisticNLL x t (θS s) = -2 * bernoulliNLL (1 / 2) s := by
    rw [multinomialLogisticNLL_eq_sum_logSumExp, Fin.sum_univ_one, Finset.logSumExp_def,
      bernoulliNLL_eq_neg_mul_add_log_one_add_exp]
    have hx0 : ⟪x 0, θS s 0⟫ = 0 := by simp [x, θS]
    have hx1 : ⟪x 0, θS s 1⟫ = s := by simp [x, θS, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, t, hx0, hx1, Real.exp_zero]; ring
  have hmid : (1 / 2 : ℝ) • θS 0 + (1 / 2 : ℝ) • θS 2 = θS 1 := by
    ext l i; fin_cases l <;> fin_cases i <;> simp [θS]
  have hle := hconv.2 (Set.mem_univ (θS 0)) (Set.mem_univ (θS 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change multinomialLogisticNLL x t ((1 / 2 : ℝ) • θS 0 + (1 / 2 : ℝ) • θS 2) ≤
    (1 / 2 : ℝ) • multinomialLogisticNLL x t (θS 0) +
      (1 / 2 : ℝ) • multinomialLogisticNLL x t (θS 2) at hle
  rw [hmid, heval 1, heval 0, heval 2] at hle
  have hsc := (strictConvexOn_univ_bernoulliNLL (1 / 2)).2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 by norm_num] at hsc
  simp only [smul_eq_mul] at hle hsc; linarith
end Witnesses

end PaperLib.ProbabilityTheory
