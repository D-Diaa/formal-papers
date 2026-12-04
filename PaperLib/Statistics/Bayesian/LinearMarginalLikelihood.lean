module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.OptimalDesign.BayesianLinear
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bayesian Linear Marginal Likelihood and Finite-Model Tempered Posteriors

Exact marginal likelihood (model evidence) for finite-dimensional Bayesian linear-Gaussian models
$y \mid c \sim \mathcal{N}(K c, \Gamma_{\mathrm{n}})$ with prior
$c \sim \mathcal{N}(m_0, \Gamma_0)$, its isotropic ridge specialization
$m_0 = 0$, $\Gamma_0 = (\sigma^2 / \lambda) I$, $\Gamma_{\mathrm{n}} = \sigma^2 I$, and
finite-model (tempered) Bayesian posteriors on an arbitrary finite model space $\Theta$, proved
entirely under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.bayesLinearMarginalLikelihood`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_def`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_apply`,
  `ProbabilityTheory.det_bayesLinearMargCov_eq`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_eq`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_eq_multivariateGaussianPDFReal`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_pos`,
  `ProbabilityTheory.bayesLinearMarginalLikelihood_nonneg`.
* `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_def`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_apply`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_pos`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_nonneg`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_eq_formula`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_eq_woodbury`,
  `ProbabilityTheory.log_isotropicBayesLinearMarginalLikelihood_eq`,
  `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood_lt_zero`.
* `ProbabilityTheory.finiteBayesPosterior`,
  `ProbabilityTheory.finiteBayesPosterior_def`,
  `ProbabilityTheory.finiteBayesPosterior_apply`,
  `ProbabilityTheory.finiteTemperedPosterior`,
  `ProbabilityTheory.finiteTemperedPosterior_def`,
  `ProbabilityTheory.finiteTemperedPosterior_apply`,
  `ProbabilityTheory.finiteTemperedPosterior_one`,
  `ProbabilityTheory.finiteTemperedPosterior_pos`,
  `ProbabilityTheory.finiteBayesPosterior_pos`,
  `ProbabilityTheory.isProbDist_finiteTemperedPosterior`,
  `ProbabilityTheory.isProbDist_finiteTemperedPosterior_of_pos`,
  `ProbabilityTheory.isProbDist_finiteBayesPosterior`,
  `ProbabilityTheory.isProbDist_finiteBayesPosterior_of_pos`,
  `ProbabilityTheory.finiteTemperedPosterior_div`,
  `ProbabilityTheory.finiteBayesPosterior_div`,
  `ProbabilityTheory.log_finiteTemperedPosterior_sub`,
  `ProbabilityTheory.log_finiteBayesPosterior_sub`.
* `ProbabilityTheory.exists_fin_two_isotropicBayesLinearMarginalLikelihood_witness`,
  `ProbabilityTheory.exists_fin_two_temperedPosterior_contrast`.
-/

public section

open MeasureTheory Real TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace ProbabilityTheory

section PrivateHelpers

private lemma posDef_smul_one {n : Type*} [DecidableEq n] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma posDef_one_add_smul_mul_transpose {nx ny : Type*} [Fintype nx] [Finite ny]
    [DecidableEq ny] (K : Matrix ny nx ℝ) {c : ℝ} (hc : 0 < c) :
    ((1 : Matrix ny ny ℝ) + c • (K * Kᵀ)).PosDef := by
  have hK : (K * Kᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Kᴴ
  exact Matrix.PosDef.one.add_posSemidef (hK.smul hc.le)

private lemma posDef_transpose_mul_add_smul_one {nx ny : Type*} [Finite nx] [DecidableEq nx]
    [Fintype ny] (K : Matrix ny nx ℝ) {c : ℝ} (hc : 0 < c) :
    (Kᵀ * K + c • (1 : Matrix nx nx ℝ)).PosDef := by
  have hK : (Kᵀ * K).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self K
  rw [add_comm]
  exact (posDef_smul_one hc).add_posSemidef hK

private lemma inv_smul_eq_smul_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix n n ℝ} (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hAA]

private lemma inv_one_add_inv_smul_mul_transpose {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (K : Matrix ny nx ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ))⁻¹ =
      1 - K * (Kᵀ * K + lam • (1 : Matrix nx nx ℝ))⁻¹ * Kᵀ := by
  set M : Matrix nx nx ℝ := Kᵀ * K + lam • (1 : Matrix nx nx ℝ)
  have hM : M.PosDef := posDef_transpose_mul_add_smul_one K hlam
  have hMM : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  refine Matrix.inv_eq_right_inv ?_
  have h1 : (1 + lam⁻¹ • (K * Kᵀ)) * (1 - K * M⁻¹ * Kᵀ) =
      1 + lam⁻¹ • (K * Kᵀ) - lam⁻¹ • (K * (M * M⁻¹) * Kᵀ) := by
    have hM_expand : K * (M * M⁻¹) * Kᵀ =
        K * (Kᵀ * K) * M⁻¹ * Kᵀ + lam • (K * M⁻¹ * Kᵀ) := by
      dsimp only [M]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [hM_expand, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_assoc]
    abel
  rw [h1, hMM, Matrix.mul_one]
  abel

private lemma det_one_add_inv_smul_mul_transpose_eq {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (K : Matrix ny nx ℝ) (lam : ℝ) :
    ((1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ)).det =
      ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det := by
  have h1 : lam⁻¹ • (K * Kᵀ) = (lam⁻¹ • K) * Kᵀ := by rw [Matrix.smul_mul]
  have h2 : lam⁻¹ • (Kᵀ * K) = Kᵀ * (lam⁻¹ • K) := by rw [Matrix.mul_smul]
  rw [h1, h2]
  exact Matrix.det_one_add_mul_comm (lam⁻¹ • K) Kᵀ

end PrivateHelpers

/-! ### 1. Exact Marginal Likelihood of Bayesian Linear-Gaussian Regression -/

section ExactMarginalLikelihood

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Exact marginal likelihood (model evidence) of the Bayesian linear-Gaussian model
$y \mid c \sim \mathcal{N}(K c, \Gamma_{\mathrm{n}})$ under prior
$c \sim \mathcal{N}(m_0, \Gamma_0)$:
$p(y) = \int \mathcal{N}(y \mid K c, \Gamma_{\mathrm{n}})\,\mathrm{d}\mathcal{N}(m_0, \Gamma_0)(c)$.
-/
noncomputable def bayesLinearMarginalLikelihood (K : Matrix ny nx ℝ)
    (m₀ : EuclideanSpace ℝ nx) (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ)
    (y : EuclideanSpace ℝ ny) : ℝ :=
  ∫ c, multivariateGaussianPDFReal (K.toEuclideanLin c) Γₙ y ∂(multivariateGaussian m₀ Γ₀)

/-- Definitional unfolding of `ProbabilityTheory.bayesLinearMarginalLikelihood`. -/
theorem bayesLinearMarginalLikelihood_def (K : Matrix ny nx ℝ) (m₀ : EuclideanSpace ℝ nx)
    (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ) :
    bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ =
      fun y ↦ ∫ c, multivariateGaussianPDFReal (K.toEuclideanLin c) Γₙ y
        ∂(multivariateGaussian m₀ Γ₀) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.bayesLinearMarginalLikelihood`. -/
@[simp, grind =]
theorem bayesLinearMarginalLikelihood_apply (K : Matrix ny nx ℝ) (m₀ : EuclideanSpace ℝ nx)
    (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ) (y : EuclideanSpace ℝ ny) :
    bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ y =
      ∫ c, multivariateGaussianPDFReal (K.toEuclideanLin c) Γₙ y
        ∂(multivariateGaussian m₀ Γ₀) := by
  rfl

/-- Matrix determinant lemma connecting the marginal covariance $K \Gamma_0 K^\top + \Gamma_n$ to
the posterior covariance $\Gamma_{\mathrm{post}} = (\Gamma_0^{-1} + K^\top \Gamma_n^{-1} K)^{-1}$:
$\det(K \Gamma_0 K^\top + \Gamma_n) = \det(\Gamma_n)\det(\Gamma_0) / \det(\Gamma_{\mathrm{post}})$.
-/
theorem det_bayesLinearMargCov_eq {Γ₀ : Matrix nx nx ℝ} (K : Matrix ny nx ℝ)
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) :
    (K * Γ₀ * Kᵀ + Γₙ).det =
      Γₙ.det * Γ₀.det / (bayesLinearPostCov Γ₀ K Γₙ).det := by
  have hΓ₀_inv : Γ₀ * Γ₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Γ₀ ((Matrix.isUnit_iff_isUnit_det _).mp hΓ₀.isUnit)
  have hΓₙ_inv : Γₙ * Γₙ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Γₙ ((Matrix.isUnit_iff_isUnit_det _).mp hΓₙ.isUnit)
  have hfact_y : K * Γ₀ * Kᵀ + Γₙ = Γₙ * (1 + (Γₙ⁻¹ * K) * (Γ₀ * Kᵀ)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hΓₙ_inv, Matrix.one_mul, add_comm]
  have hfact_x : (1 : Matrix nx nx ℝ) + (Γ₀ * Kᵀ) * (Γₙ⁻¹ * K) =
      Γ₀ * (bayesLinearPostCov Γ₀ K Γₙ)⁻¹ := by
    rw [inv_bayesLinearPostCov_eq_precision K hΓ₀ hΓₙ, Matrix.mul_add, hΓ₀_inv]
    simp only [Matrix.mul_assoc]
  rw [hfact_y, Matrix.det_mul, Matrix.det_one_add_mul_comm (Γₙ⁻¹ * K) (Γ₀ * Kᵀ), hfact_x,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv, mul_assoc]

/-- Exact closed-form evaluation of `ProbabilityTheory.bayesLinearMarginalLikelihood` in terms of
the posterior covariance determinant ratio and the marginal innovation precision matrix. -/
theorem bayesLinearMarginalLikelihood_eq (K : Matrix ny nx ℝ) (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (y : EuclideanSpace ℝ ny) :
    bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ y =
      (2 * π) ^ (-(Fintype.card ny : ℝ) / 2) * Γₙ.det ^ (-(1 : ℝ) / 2) *
        ((bayesLinearPostCov Γ₀ K Γₙ).det / Γ₀.det) ^ ((1 : ℝ) / 2) *
        Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin m₀,
          (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫) := by
  set f : EuclideanSpace ℝ nx → ℝ := fun c ↦
    Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin c, Γₙ⁻¹.toEuclideanLin (y - K.toEuclideanLin c)⟫)
  set Z : ℝ := ((bayesLinearPostCov Γ₀ K Γₙ).det / Γ₀.det) ^ ((1 : ℝ) / 2) *
    Real.exp (-2⁻¹ * ⟪y - K.toEuclideanLin m₀,
      (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫)
  have hdet₀ : 0 < Γ₀.det := hΓ₀.det_pos
  have hdet_p : 0 < (bayesLinearPostCov Γ₀ K Γₙ).det := det_bayesLinearPostCov_pos K hΓ₀ hΓₙ
  have hZ_nonneg : 0 ≤ Z := by dsimp only [Z]; positivity
  have hmeas : Measurable f := by dsimp only [f]; fun_prop
  have hf_int : ∫ c, f c ∂(multivariateGaussian m₀ Γ₀) = Z := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun c ↦ Real.exp_nonneg _) hmeas.aestronglyMeasurable]
    have hwd := congr_arg (fun μ ↦ μ Set.univ)
      (withDensity_multivariateGaussian_bayesLinear_eq_smul m₀ K hΓ₀ hΓₙ y)
    simp only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, smul_apply,
      measure_univ, smul_eq_mul, mul_one] at hwd
    change (∫⁻ c, ENNReal.ofReal (f c) ∂(multivariateGaussian m₀ Γ₀)).toReal = Z
    rw [hwd, ENNReal.toReal_ofReal hZ_nonneg]
  have hpdf : (fun c : EuclideanSpace ℝ nx ↦
        multivariateGaussianPDFReal (K.toEuclideanLin c) Γₙ y) =
      fun c ↦ ((2 * π) ^ (-(Fintype.card ny : ℝ) / 2) * Γₙ.det ^ (-(1 : ℝ) / 2)) * f c := by
    funext c
    rw [multivariateGaussianPDFReal_def]
    dsimp only [f]
    congr 2
    ring
  rw [bayesLinearMarginalLikelihood_apply, hpdf, integral_const_mul, hf_int]
  dsimp only [Z]
  ring

/-- The Bayesian linear-Gaussian marginal likelihood equals the multivariate Gaussian density
$\mathcal{N}(y \mid K m_0, K \Gamma_0 K^\top + \Gamma_{\mathrm{n}})$. -/
theorem bayesLinearMarginalLikelihood_eq_multivariateGaussianPDFReal (K : Matrix ny nx ℝ)
    (m₀ : EuclideanSpace ℝ nx) {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) (y : EuclideanSpace ℝ ny) :
    bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ y =
      multivariateGaussianPDFReal (K.toEuclideanLin m₀) (K * Γ₀ * Kᵀ + Γₙ) y := by
  have hdet₀ : 0 < Γ₀.det := hΓ₀.det_pos
  have hdetₙ : 0 < Γₙ.det := hΓₙ.det_pos
  have hdet_p : 0 < (bayesLinearPostCov Γ₀ K Γₙ).det := det_bayesLinearPostCov_pos K hΓ₀ hΓₙ
  have hdet_rpow : (K * Γ₀ * Kᵀ + Γₙ).det ^ (-(1 : ℝ) / 2) =
      Γₙ.det ^ (-(1 : ℝ) / 2) *
        ((bayesLinearPostCov Γ₀ K Γₙ).det / Γ₀.det) ^ ((1 : ℝ) / 2) := by
    rw [det_bayesLinearMargCov_eq K hΓ₀ hΓₙ, div_eq_mul_inv, mul_assoc,
      Real.mul_rpow hdetₙ.le (by positivity)]
    congr 1
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), mul_inv, inv_inv, mul_comm Γ₀.det⁻¹, ← div_eq_mul_inv]
  rw [bayesLinearMarginalLikelihood_eq K m₀ hΓ₀ hΓₙ y, multivariateGaussianPDFReal_def]
  dsimp only
  rw [hdet_rpow, show -⟪y - K.toEuclideanLin m₀,
      (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫ / 2 =
      -2⁻¹ * ⟪y - K.toEuclideanLin m₀,
        (K * Γ₀ * Kᵀ + Γₙ)⁻¹.toEuclideanLin (y - K.toEuclideanLin m₀)⟫ by ring]
  ring

/-- The Bayesian linear-Gaussian marginal likelihood is strictly positive whenever $\Gamma_0$ and
$\Gamma_{\mathrm{n}}$ are positive definite. -/
theorem bayesLinearMarginalLikelihood_pos (K : Matrix ny nx ℝ) (m₀ : EuclideanSpace ℝ nx)
    {Γ₀ : Matrix nx nx ℝ} {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef)
    (y : EuclideanSpace ℝ ny) :
    0 < bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ y := by
  rw [bayesLinearMarginalLikelihood_eq_multivariateGaussianPDFReal K m₀ hΓ₀ hΓₙ y]
  exact multivariateGaussianPDFReal_pos (posDef_kalmanInnovCov K hΓ₀.posSemidef hΓₙ).det_pos _ _

/-- The Bayesian linear-Gaussian marginal likelihood is unconditionally nonnegative. -/
theorem bayesLinearMarginalLikelihood_nonneg (K : Matrix ny nx ℝ) (m₀ : EuclideanSpace ℝ nx)
    (Γ₀ : Matrix nx nx ℝ) (Γₙ : Matrix ny ny ℝ) (y : EuclideanSpace ℝ ny) :
    0 ≤ bayesLinearMarginalLikelihood K m₀ Γ₀ Γₙ y := by
  rw [bayesLinearMarginalLikelihood_apply]
  exact integral_nonneg fun c ↦ multivariateGaussianPDFReal_nonneg _ _ _

end ExactMarginalLikelihood

/-! ### 2. Isotropic Ridge Specialization -/

section IsotropicSpecialization

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Isotropic Bayesian linear regression marginal likelihood with zero prior mean $m_0 = 0$,
isotropic prior covariance $\Gamma_0 = (\sigma^2 / \lambda) I_{n_x}$, and isotropic noise
covariance $\Gamma_{\mathrm{n}} = \sigma^2 I_{n_y}$. -/
noncomputable def isotropicBayesLinearMarginalLikelihood (K : Matrix ny nx ℝ)
    (σsq lam : ℝ) (y : EuclideanSpace ℝ ny) : ℝ :=
  bayesLinearMarginalLikelihood K 0 ((σsq / lam) • (1 : Matrix nx nx ℝ))
    (σsq • (1 : Matrix ny ny ℝ)) y

/-- Definitional unfolding of `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood`. -/
theorem isotropicBayesLinearMarginalLikelihood_def (K : Matrix ny nx ℝ) (σsq lam : ℝ) :
    isotropicBayesLinearMarginalLikelihood K σsq lam =
      fun y ↦ bayesLinearMarginalLikelihood K 0 ((σsq / lam) • (1 : Matrix nx nx ℝ))
        (σsq • (1 : Matrix ny ny ℝ)) y := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood`. -/
@[simp, grind =]
theorem isotropicBayesLinearMarginalLikelihood_apply (K : Matrix ny nx ℝ) (σsq lam : ℝ)
    (y : EuclideanSpace ℝ ny) :
    isotropicBayesLinearMarginalLikelihood K σsq lam y =
      ∫ c, multivariateGaussianPDFReal (K.toEuclideanLin c) (σsq • (1 : Matrix ny ny ℝ)) y
        ∂(multivariateGaussian 0 ((σsq / lam) • (1 : Matrix nx nx ℝ))) := by
  rfl

/-- Strict positivity of `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood` when
$\sigma^2 > 0$ and $\lambda > 0$. -/
theorem isotropicBayesLinearMarginalLikelihood_pos (K : Matrix ny nx ℝ) {σsq lam : ℝ}
    (hσ : 0 < σsq) (hlam : 0 < lam) (y : EuclideanSpace ℝ ny) :
    0 < isotropicBayesLinearMarginalLikelihood K σsq lam y := by
  rw [isotropicBayesLinearMarginalLikelihood_def]
  exact bayesLinearMarginalLikelihood_pos K 0 (posDef_smul_one (div_pos hσ hlam))
    (posDef_smul_one hσ) y

/-- Unconditional nonnegativity of `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood`. -/
theorem isotropicBayesLinearMarginalLikelihood_nonneg (K : Matrix ny nx ℝ) (σsq lam : ℝ)
    (y : EuclideanSpace ℝ ny) :
    0 ≤ isotropicBayesLinearMarginalLikelihood K σsq lam y := by
  rw [isotropicBayesLinearMarginalLikelihood_def]
  exact bayesLinearMarginalLikelihood_nonneg K 0 _ _ y

/-- Closed-form isotropic marginal likelihood formula in terms of the Gram determinant
$\det(I_{n_x} + \lambda^{-1} K^\top K)$ and the dual precision matrix
$(I_{n_y} + \lambda^{-1} K K^\top)^{-1}$. -/
theorem isotropicBayesLinearMarginalLikelihood_eq_formula (K : Matrix ny nx ℝ) {σsq lam : ℝ}
    (hσ : 0 < σsq) (hlam : 0 < lam) (y : EuclideanSpace ℝ ny) :
    isotropicBayesLinearMarginalLikelihood K σsq lam y =
      (2 * π * σsq) ^ (-(Fintype.card ny : ℝ) / 2) *
        ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-2⁻¹ * σsq⁻¹ *
          ⟪y, ((1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ))⁻¹.toEuclideanLin y⟫) := by
  have hΓ₀ : ((σsq / lam) • (1 : Matrix nx nx ℝ)).PosDef := posDef_smul_one (div_pos hσ hlam)
  have hΓₙ : (σsq • (1 : Matrix ny ny ℝ)).PosDef := posDef_smul_one hσ
  set A : Matrix ny ny ℝ := (1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ)
  have hA : A.PosDef := posDef_one_add_smul_mul_transpose K (inv_pos.mpr hlam)
  have hS : K * ((σsq / lam) • (1 : Matrix nx nx ℝ)) * Kᵀ + σsq • (1 : Matrix ny ny ℝ) =
      σsq • A := by
    dsimp only [A]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul, div_eq_mul_inv,
      add_comm]
  have hdet_S : (σsq • A).det = σsq ^ Fintype.card ny * A.det := by
    rw [Matrix.det_smul]
  have hdet_rpow : (σsq • A).det ^ (-(1 : ℝ) / 2) =
      σsq ^ (-(Fintype.card ny : ℝ) / 2) *
        ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_S, Real.mul_rpow (pow_nonneg hσ.le _) hA.det_pos.le,
      ← Real.rpow_natCast σsq (Fintype.card ny), ← Real.rpow_mul hσ.le,
      show (Fintype.card ny : ℝ) * (-(1 : ℝ) / 2) = -(Fintype.card ny : ℝ) / 2 by ring,
      det_one_add_inv_smul_mul_transpose_eq K lam]
  have hquad : ⟪y, (σsq • A)⁻¹.toEuclideanLin y⟫ = σsq⁻¹ * ⟪y, A⁻¹.toEuclideanLin y⟫ := by
    rw [inv_smul_eq_smul_inv hσ.ne' hA, map_smul, LinearMap.smul_apply, inner_smul_right]
  rw [isotropicBayesLinearMarginalLikelihood_def]
  dsimp only
  rw [bayesLinearMarginalLikelihood_eq_multivariateGaussianPDFReal K 0 hΓ₀ hΓₙ y,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [map_zero, sub_zero, hS, hdet_rpow, hquad, Real.mul_rpow (by positivity) hσ.le,
    show -(σsq⁻¹ * ⟪y, A⁻¹.toEuclideanLin y⟫) / 2 =
      -2⁻¹ * σsq⁻¹ * ⟪y, A⁻¹.toEuclideanLin y⟫ by ring]
  ring

/-- Woodbury (ridge-regression) representation of the isotropic marginal likelihood with
$(I_{n_y} + \lambda^{-1} K K^\top)^{-1} = I_{n_y} - K (K^\top K + \lambda I_{n_x})^{-1} K^\top$.
-/
theorem isotropicBayesLinearMarginalLikelihood_eq_woodbury (K : Matrix ny nx ℝ) {σsq lam : ℝ}
    (hσ : 0 < σsq) (hlam : 0 < lam) (y : EuclideanSpace ℝ ny) :
    isotropicBayesLinearMarginalLikelihood K σsq lam y =
      (2 * π * σsq) ^ (-(Fintype.card ny : ℝ) / 2) *
        ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-2⁻¹ * σsq⁻¹ *
          ⟪y, (1 - K * (Kᵀ * K + lam • (1 : Matrix nx nx ℝ))⁻¹ * Kᵀ).toEuclideanLin y⟫) := by
  rw [isotropicBayesLinearMarginalLikelihood_eq_formula K hσ hlam y,
    inv_one_add_inv_smul_mul_transpose K hlam]

/-- Exact log marginal likelihood (log model evidence) of isotropic Bayesian linear regression. -/
theorem log_isotropicBayesLinearMarginalLikelihood_eq (K : Matrix ny nx ℝ) {σsq lam : ℝ}
    (hσ : 0 < σsq) (hlam : 0 < lam) (y : EuclideanSpace ℝ ny) :
    Real.log (isotropicBayesLinearMarginalLikelihood K σsq lam y) =
      -(Fintype.card ny : ℝ) / 2 * Real.log (2 * π * σsq) -
        2⁻¹ * Real.log ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det -
        2⁻¹ * σsq⁻¹ *
          ⟪y, ((1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ))⁻¹.toEuclideanLin y⟫ := by
  have hdet_pos : 0 < ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det := by
    rw [← det_one_add_inv_smul_mul_transpose_eq K lam]
    exact (posDef_one_add_smul_mul_transpose K (inv_pos.mpr hlam)).det_pos
  have h1 : (2 * π * σsq) ^ (-(Fintype.card ny : ℝ) / 2) ≠ 0 := by positivity
  have h2 : ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity
  rw [isotropicBayesLinearMarginalLikelihood_eq_formula K hσ hlam y,
    Real.log_mul (mul_ne_zero h1 h2) (Real.exp_pos _).ne', Real.log_mul h1 h2,
    Real.log_rpow (by positivity), Real.log_rpow hdet_pos, Real.log_exp]
  ring

/-- The isotropic marginal likelihood is strictly maximized at the prior predictive mean $y = 0$.
-/
theorem isotropicBayesLinearMarginalLikelihood_lt_zero (K : Matrix ny nx ℝ) {σsq lam : ℝ}
    (hσ : 0 < σsq) (hlam : 0 < lam) {y : EuclideanSpace ℝ ny} (hy : y ≠ 0) :
    isotropicBayesLinearMarginalLikelihood K σsq lam y <
      isotropicBayesLinearMarginalLikelihood K σsq lam 0 := by
  set A : Matrix ny ny ℝ := (1 : Matrix ny ny ℝ) + lam⁻¹ • (K * Kᵀ)
  have hAinv : A⁻¹.PosDef := (posDef_one_add_smul_mul_transpose K (inv_pos.mpr hlam)).inv
  have hdet_pos : 0 < ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det := by
    rw [← det_one_add_inv_smul_mul_transpose_eq K lam]
    exact (posDef_one_add_smul_mul_transpose K (inv_pos.mpr hlam)).det_pos
  have hpref : 0 < (2 * π * σsq) ^ (-(Fintype.card ny : ℝ) / 2) *
      ((1 : Matrix nx nx ℝ) + lam⁻¹ • (Kᵀ * K)).det ^ (-(1 : ℝ) / 2) := by positivity
  have hy_ne : y.ofLp ≠ 0 := fun h ↦ hy (by ext i; exact congr_fun h i)
  have hq : 0 < ⟪y, A⁻¹.toEuclideanLin y⟫ := by
    have hdot : 0 < star y.ofLp ⬝ᵥ (A⁻¹ *ᵥ y.ofLp) := hAinv.dotProduct_mulVec_pos hy_ne
    have hEq : ⟪y, A⁻¹.toEuclideanLin y⟫ = star y.ofLp ⬝ᵥ (A⁻¹ *ᵥ y.ofLp) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toLpLin_apply, mul_comm]
    rwa [hEq]
  rw [isotropicBayesLinearMarginalLikelihood_eq_formula K hσ hlam y,
    isotropicBayesLinearMarginalLikelihood_eq_formula K hσ hlam 0, map_zero, inner_zero_left,
    mul_zero, Real.exp_zero]
  refine mul_lt_mul_of_pos_left ?_ hpref
  rw [Real.exp_lt_one_iff]
  have : 0 < 2⁻¹ * σsq⁻¹ * ⟪y, A⁻¹.toEuclideanLin y⟫ := by positivity
  linarith

end IsotropicSpecialization

/-! ### 3. Finite-Model Bayesian Posteriors and Tempered Posteriors -/

section FiniteModelPosteriors

variable {Θ : Type*} [Fintype Θ]

/-- Finite-model Bayesian posterior distribution
$p(\theta \mid y) = \pi(\theta) L(\theta) / \sum_{\theta' \in \Theta} \pi(\theta') L(\theta')$.
-/
noncomputable def finiteBayesPosterior (prior lik : Θ → ℝ) (θ : Θ) : ℝ :=
  prior θ * lik θ / ∑ θ' : Θ, prior θ' * lik θ'

/-- Definitional unfolding of `ProbabilityTheory.finiteBayesPosterior`. -/
theorem finiteBayesPosterior_def (prior lik : Θ → ℝ) :
    finiteBayesPosterior prior lik =
      fun θ ↦ prior θ * lik θ / ∑ θ' : Θ, prior θ' * lik θ' := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.finiteBayesPosterior`. -/
@[simp, grind =]
theorem finiteBayesPosterior_apply (prior lik : Θ → ℝ) (θ : Θ) :
    finiteBayesPosterior prior lik θ =
      prior θ * lik θ / ∑ θ' : Θ, prior θ' * lik θ' := by
  rfl

/-- Finite-model tempered Bayesian posterior at temperature $T \in \mathbb{R}$:
$p_T(\theta \mid y) = \pi(\theta) L(\theta)^{1/T} /
\sum_{\theta' \in \Theta} \pi(\theta') L(\theta')^{1/T}$. -/
noncomputable def finiteTemperedPosterior (prior lik : Θ → ℝ) (T : ℝ) (θ : Θ) : ℝ :=
  prior θ * (lik θ) ^ (1 / T) / ∑ θ' : Θ, prior θ' * (lik θ') ^ (1 / T)

/-- Definitional unfolding of `ProbabilityTheory.finiteTemperedPosterior`. -/
theorem finiteTemperedPosterior_def (prior lik : Θ → ℝ) (T : ℝ) :
    finiteTemperedPosterior prior lik T =
      fun θ ↦ prior θ * (lik θ) ^ (1 / T) / ∑ θ' : Θ, prior θ' * (lik θ') ^ (1 / T) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.finiteTemperedPosterior`. -/
@[simp, grind =]
theorem finiteTemperedPosterior_apply (prior lik : Θ → ℝ) (T : ℝ) (θ : Θ) :
    finiteTemperedPosterior prior lik T θ =
      prior θ * (lik θ) ^ T⁻¹ / ∑ θ' : Θ, prior θ' * (lik θ') ^ T⁻¹ := by
  simp [finiteTemperedPosterior_def]

/-- At unit temperature $T = 1$, the tempered posterior recovers the standard Bayesian posterior.
-/
theorem finiteTemperedPosterior_one (prior lik : Θ → ℝ) :
    finiteTemperedPosterior prior lik 1 = finiteBayesPosterior prior lik := by
  funext θ
  simp

/-- Strict positivity of `ProbabilityTheory.finiteTemperedPosterior` when prior and likelihood are
everywhere strictly positive. -/
theorem finiteTemperedPosterior_pos {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (T : ℝ) (θ : Θ) :
    0 < finiteTemperedPosterior prior lik T θ := by
  rw [finiteTemperedPosterior_apply]
  have hnum : 0 < prior θ * (lik θ) ^ T⁻¹ :=
    mul_pos (hprior θ) (Real.rpow_pos_of_pos (hlik θ) _)
  have hden : 0 < ∑ θ' : Θ, prior θ' * (lik θ') ^ T⁻¹ :=
    Finset.sum_pos (fun θ' _ ↦ mul_pos (hprior θ') (Real.rpow_pos_of_pos (hlik θ') _))
      ⟨θ, Finset.mem_univ θ⟩
  exact div_pos hnum hden

/-- Strict positivity of `ProbabilityTheory.finiteBayesPosterior` when prior and likelihood are
everywhere strictly positive. -/
theorem finiteBayesPosterior_pos {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (θ : Θ) :
    0 < finiteBayesPosterior prior lik θ := by
  rw [← finiteTemperedPosterior_one]
  exact finiteTemperedPosterior_pos hprior hlik 1 θ

/-- `ProbabilityTheory.finiteTemperedPosterior` defines a probability distribution whenever prior
and likelihood are nonnegative and the normalizing partition sum is strictly positive. -/
theorem isProbDist_finiteTemperedPosterior {prior lik : Θ → ℝ} {T : ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hZ : 0 < ∑ θ' : Θ, prior θ' * (lik θ') ^ (1 / T)) :
    IsProbDist (finiteTemperedPosterior prior lik T) := by
  rw [isProbDist_iff]
  have hZ' : 0 < ∑ θ' : Θ, prior θ' * (lik θ') ^ T⁻¹ := by simpa only [one_div] using hZ
  refine ⟨fun θ ↦ ?_, ?_⟩
  · rw [finiteTemperedPosterior_apply]
    exact div_nonneg (mul_nonneg (hprior θ) (Real.rpow_nonneg (hlik θ) _)) hZ'.le
  · simp only [finiteTemperedPosterior_apply]
    rw [← Finset.sum_div, div_self hZ'.ne']

/-- On a nonempty finite model space with strictly positive prior and likelihood,
`ProbabilityTheory.finiteTemperedPosterior` is a probability distribution at every temperature. -/
theorem isProbDist_finiteTemperedPosterior_of_pos [Nonempty Θ] {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 < prior θ) (hlik : ∀ θ, 0 < lik θ) (T : ℝ) :
    IsProbDist (finiteTemperedPosterior prior lik T) :=
  isProbDist_finiteTemperedPosterior (fun θ ↦ (hprior θ).le) (fun θ ↦ (hlik θ).le)
    (Finset.sum_pos (fun θ _ ↦ mul_pos (hprior θ) (Real.rpow_pos_of_pos (hlik θ) _))
      Finset.univ_nonempty)

/-- `ProbabilityTheory.finiteBayesPosterior` defines a probability distribution whenever prior and
likelihood are nonnegative and the normalizing marginal likelihood sum is strictly positive. -/
theorem isProbDist_finiteBayesPosterior {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hZ : 0 < ∑ θ' : Θ, prior θ' * lik θ') :
    IsProbDist (finiteBayesPosterior prior lik) := by
  rw [← finiteTemperedPosterior_one]
  exact isProbDist_finiteTemperedPosterior hprior hlik (by simpa using hZ)

/-- On a nonempty finite model space with strictly positive prior and likelihood,
`ProbabilityTheory.finiteBayesPosterior` is a probability distribution. -/
theorem isProbDist_finiteBayesPosterior_of_pos [Nonempty Θ] {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 < prior θ) (hlik : ∀ θ, 0 < lik θ) :
    IsProbDist (finiteBayesPosterior prior lik) := by
  rw [← finiteTemperedPosterior_one]
  exact isProbDist_finiteTemperedPosterior_of_pos hprior hlik 1

/-- Tempered posterior odds ratio identity: the partition function cancels and the likelihood ratio
is raised to the inverse temperature $1 / T$. -/
theorem finiteTemperedPosterior_div {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (T : ℝ) (θ θ' : Θ) :
    finiteTemperedPosterior prior lik T θ' / finiteTemperedPosterior prior lik T θ =
      (prior θ' / prior θ) * (lik θ' / lik θ) ^ (1 / T) := by
  have hZ : ∑ θ'' : Θ, prior θ'' * (lik θ'') ^ T⁻¹ ≠ 0 :=
    (Finset.sum_pos (fun θ'' _ ↦ mul_pos (hprior θ'') (Real.rpow_pos_of_pos (hlik θ'') _))
      ⟨θ, Finset.mem_univ θ⟩).ne'
  simp only [finiteTemperedPosterior_apply, one_div]
  rw [div_div_div_cancel_right₀ hZ, mul_div_mul_comm,
    Real.div_rpow (hlik θ').le (hlik θ).le]

/-- Standard Bayesian posterior odds ratio identity (Bayes factor times prior odds). -/
theorem finiteBayesPosterior_div {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (θ θ' : Θ) :
    finiteBayesPosterior prior lik θ' / finiteBayesPosterior prior lik θ =
      (prior θ' * lik θ') / (prior θ * lik θ) := by
  rw [← finiteTemperedPosterior_one, finiteTemperedPosterior_div hprior hlik 1 θ θ']
  simp [mul_div_mul_comm]

/-- Log tempered posterior odds identity:
$\log p_T(\theta') - \log p_T(\theta) = \log \pi(\theta') - \log \pi(\theta) +
(1/T) (\log L(\theta') - \log L(\theta))$. -/
theorem log_finiteTemperedPosterior_sub {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (T : ℝ) (θ θ' : Θ) :
    Real.log (finiteTemperedPosterior prior lik T θ') -
        Real.log (finiteTemperedPosterior prior lik T θ) =
      Real.log (prior θ') - Real.log (prior θ) +
        (1 / T) * (Real.log (lik θ') - Real.log (lik θ)) := by
  rw [← Real.log_div (finiteTemperedPosterior_pos hprior hlik T θ').ne'
      (finiteTemperedPosterior_pos hprior hlik T θ).ne',
    finiteTemperedPosterior_div hprior hlik T θ θ',
    Real.log_mul (div_pos (hprior θ') (hprior θ)).ne'
      (Real.rpow_pos_of_pos (div_pos (hlik θ') (hlik θ)) _).ne',
    Real.log_rpow (div_pos (hlik θ') (hlik θ)),
    Real.log_div (hprior θ').ne' (hprior θ).ne',
    Real.log_div (hlik θ').ne' (hlik θ).ne']

/-- Log Bayesian posterior odds identity:
$\log p(\theta') - \log p(\theta) = (\log \pi(\theta') - \log \pi(\theta)) +
(\log L(\theta') - \log L(\theta))$. -/
theorem log_finiteBayesPosterior_sub {prior lik : Θ → ℝ} (hprior : ∀ θ, 0 < prior θ)
    (hlik : ∀ θ, 0 < lik θ) (θ θ' : Θ) :
    Real.log (finiteBayesPosterior prior lik θ') -
        Real.log (finiteBayesPosterior prior lik θ) =
      Real.log (prior θ') - Real.log (prior θ) +
        (Real.log (lik θ') - Real.log (lik θ)) := by
  rw [← finiteTemperedPosterior_one, log_finiteTemperedPosterior_sub hprior hlik 1 θ θ']
  simp

end FiniteModelPosteriors

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Concrete two-dimensional non-diagonal witness showing strict positivity and strict decay away
from $y = 0$ for `ProbabilityTheory.isotropicBayesLinearMarginalLikelihood`. -/
theorem exists_fin_two_isotropicBayesLinearMarginalLikelihood_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      K 0 1 ≠ 0 ∧
      0 < isotropicBayesLinearMarginalLikelihood K 1 1 y ∧
      isotropicBayesLinearMarginalLikelihood K 1 1 y <
        isotropicBayesLinearMarginalLikelihood K 1 1 0 := by
  refine ⟨!![1, 1; 0, 1], WithLp.toLp 2 ![1, 0], by norm_num,
    isotropicBayesLinearMarginalLikelihood_pos _ zero_lt_one zero_lt_one _,
    isotropicBayesLinearMarginalLikelihood_lt_zero _ zero_lt_one zero_lt_one ?_⟩
  intro h
  have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [h]
  norm_num at h0

/-- Concrete `Fin 2` witness contrasting tempered posteriors at $T = 1$ and $T = 2$ under a uniform
prior and unequal positive likelihoods: both are valid probability distributions, yet they assign
strictly different posterior masses ($1/5 \ne 1/3$ at index `0`). -/
theorem exists_fin_two_temperedPosterior_contrast :
    ∃ (prior lik : Fin 2 → ℝ),
      IsProbDist prior ∧
      (∀ θ, 0 < lik θ) ∧
      IsProbDist (finiteTemperedPosterior prior lik 1) ∧
      IsProbDist (finiteTemperedPosterior prior lik 2) ∧
      finiteTemperedPosterior prior lik 1 ≠ finiteTemperedPosterior prior lik 2 := by
  let prior : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let lik : Fin 2 → ℝ := ![1, 4]
  have hprior_pos : ∀ θ : Fin 2, 0 < prior θ := fun _ ↦ by norm_num [prior]
  have hlik_pos : ∀ θ : Fin 2, 0 < lik θ := fun θ ↦ by fin_cases θ <;> norm_num [lik]
  have hprior_dist : IsProbDist prior := by
    rw [isProbDist_iff]
    refine ⟨fun θ ↦ (hprior_pos θ).le, ?_⟩
    norm_num [prior, Fin.sum_univ_two]
  refine ⟨prior, lik, hprior_dist, hlik_pos,
    isProbDist_finiteTemperedPosterior_of_pos hprior_pos hlik_pos 1,
    isProbDist_finiteTemperedPosterior_of_pos hprior_pos hlik_pos 2, ?_⟩
  intro heq
  have h0 := congr_fun heq 0
  have h4 : (4 : ℝ) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [finiteTemperedPosterior_apply, Fin.sum_univ_two, prior, lik,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, inv_one, Real.rpow_one, h4] at h0
  norm_num at h0

end ConcreteWitnesses

end ProbabilityTheory
