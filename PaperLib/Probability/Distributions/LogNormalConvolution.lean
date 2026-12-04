/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.PDF

import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Probability.Distributions.MultivariateLogNormal.Product

/-!
# Gaussian and Log-Normal Convolutions, Score Functions, and Haar Counterexamples

This module develops density-level convolution identities and exact log-density gradients (score
functions) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of
`TauCeti`'s multivariate Gaussian, multivariate log-normal, and Laplace distributions:

1. **Multivariate Gaussian PDF convolution**: for positive definite covariances `S₁, S₂`, the
   additive convolution of `multivariateGaussianPDFReal m₁ S₁` and
   `multivariateGaussianPDFReal m₂ S₂` equals `multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂)`
   everywhere (in both Lebesgue-integral and Gaussian-expectation forms).
2. **Multivariate log-normal multiplicative Haar PDF convolution**: for positive definite
   log-covariances `S₁, S₂` and every point `x` in the positive orthant, the multiplicative
   convolution of `multivariateLogNormalPDFReal m₁ S₁` and `multivariateLogNormalPDFReal m₂ S₂`
   against the multiplicative Haar weight `∏ i, (y i)⁻¹` equals
   `multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x` (in both Lebesgue-integral and
   log-normal-expectation forms).
3. **Log-density scores**: exact `HasGradientAt` formula for `Real.log` composed with
   `multivariateLogNormalPDFReal` on the positive orthant, exact `HasDerivAt` formula for
   `Real.log` composed with `laplacePDFReal` away from the location, and exact `HasGradientAt`
   formula for product Laplace log-densities off the coordinate hyperplanes.
4. **Nontrivial witnesses**: an explicit positive convolution witness on
   `EuclideanSpace ℝ (Fin 2)` and an explicit negative counterexample on `EuclideanSpace ℝ (Fin 1)`
   (`σ₁² = 1 / 10`, `σ₂² = 1`, `x = 1`) showing that omitting the Haar weight `∏ i, (y i)⁻¹`
   strictly inflates the integral and violates the log-normal convolution identity.

## Main results

* `ProbabilityTheory.integral_multivariateGaussianPDFReal_mul_sub` and
  `ProbabilityTheory.integral_multivariateGaussianPDFReal_sub_multivariateGaussian`: additive
  density convolution and expectation identities for multivariate Gaussian densities.
* `ProbabilityTheory.integral_multivariateLogNormalPDFReal_mul_div_haar` and
  `ProbabilityTheory.integral_multivariateLogNormalPDFReal_div_haar_multivariateLogNormalMeasure`:
  multiplicative Haar density convolution and expectation identities for multivariate log-normal
  densities.
* `ProbabilityTheory.multivariateLogNormalMeasure_mul_eq_withDensity_haar`: compatibility of
  product-measure componentwise multiplication with the Haar density convolution.
* `ProbabilityTheory.hasGradientAt_log_multivariateLogNormalPDFReal`: exact log-density score
  (gradient) of a nondegenerate multivariate log-normal density on the positive orthant.
* `ProbabilityTheory.hasDerivAt_log_laplacePDFReal` and
  `ProbabilityTheory.hasGradientAt_log_prod_laplacePDFReal`: exact scalar Laplace log-PDF
  derivative and product Laplace log-PDF gradient off the coordinate hyperplanes.
* `ProbabilityTheory.logNormal_convolution_witness_fin_two` and
  `ProbabilityTheory.logNormal_convolution_without_haar_ne_fin_one`: positive convolution witness
  and negative non-Haar counterexample.

## References

* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, Vol. 1,
  2nd ed., John Wiley & Sons, Inc., New York, 1994, Ch. 14 & Ch. 24, ISBN 0-471-58495-9.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 3,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

multivariate Gaussian, multivariate log-normal, Haar convolution, Laplace distribution,
score function
-/

public section

noncomputable section

open MeasureTheory Real Set InnerProductSpace TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Convolution Topology

namespace ProbabilityTheory

section GaussianAndLogNormalConv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : Continuous (multivariateGaussianPDFReal m S) := by
  have hfun : multivariateGaussianPDFReal m S = fun x ↦
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) :=
    multivariateGaussianPDFReal_def m S
  rw [hfun]
  have hlin : Continuous (S⁻¹.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    LinearMap.continuous_of_finiteDimensional _
  exact continuous_const.mul (Real.continuous_exp.comp
    ((((continuous_id.sub continuous_const).inner
      (hlin.comp (continuous_id.sub continuous_const))).neg).div_const 2))

private lemma multivariateGaussianPDFReal_le_at_mean (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  have hq : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
  have hdet : 0 < S.det := hS.det_pos
  have hC : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by positivity
  rw [multivariateGaussianPDFReal_def]
  exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by linarith))

private lemma norm_multivariateGaussianPDFReal_le (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖multivariateGaussianPDFReal m S x‖ ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg m S x)]
  exact multivariateGaussianPDFReal_le_at_mean m hS x

private lemma integrable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Integrable (multivariateGaussianPDFReal m S) := by
  have hpdf : multivariateGaussianPDF m S =
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S x) :=
    multivariateGaussianPDF_def m S
  refine integrable_of_eq_withDensity (ν := multivariateGaussian m S)
    (by rw [multivariateGaussian_eq_withDensity hS m, hpdf])
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))

omit [DecidableEq ι] in
private lemma density_convolution_eq_of_withDensity_conv {f g h : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f) {M : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    (hconv : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
        volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) :
    (∀ x, ∫ y, f y * g (x - y) = h x) ∧
      (∀ x, ∫ y, g (x - y) ∂(volume.withDensity fun z ↦ ENNReal.ofReal (f z)) = h x) := by
  have hfg_ex : ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le _ hf_int hg_cont.aestronglyMeasurable
      (ae_of_all _ hg_bdd)
  have hmeas_conv :
      volume.withDensity (fun x ↦ ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
    rw [← conv_withDensity_ofReal_eq_withDensity_convolution hf_cont.measurable hg_cont.measurable
      hf0 hg0 (ae_of_all _ hfg_ex), hconv]
  have hconv_cont : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) :=
    BddAbove.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℝ ℝ)
      ⟨M, Set.forall_mem_range.2 hg_bdd⟩ hf_int hg_cont
  have hconv_nn : 0 ≤ f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := fun x ↦ by
    rw [convolution_def]
    exact integral_nonneg fun y ↦ mul_nonneg (hf0 y) (hg0 (x - y))
  have hfun : f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g = h :=
    continuous_eq_of_withDensity_ofReal_eq hconv_cont hh_cont hconv_nn hh0 hmeas_conv
  have h1 : ∀ x, ∫ y, f y * g (x - y) = h x := fun x ↦ by
    simpa [convolution_def] using congrFun hfun x
  refine ⟨h1, fun x ↦ ?_⟩
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_cont.measurable.aemeasurable
    (ae_of_all _ hf0)]
  simpa only [smul_eq_mul] using h1 x

/-- **Multivariate Gaussian PDF convolution.** For positive definite covariances `S₁, S₂`, the
additive convolution of `multivariateGaussianPDFReal m₁ S₁` and
`multivariateGaussianPDFReal m₂ S₂` equals `multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂)` at
every point `x`. -/
theorem integral_multivariateGaussianPDFReal_mul_sub (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    ∫ y, multivariateGaussianPDFReal m₁ S₁ y * multivariateGaussianPDFReal m₂ S₂ (x - y) =
      multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂) x := by
  have hS₃ : (S₁ + S₂).PosDef := hS₁.add hS₂
  have hconv := multivariateGaussian_conv_multivariateGaussian m₁ m₂ hS₁.posSemidef hS₂.posSemidef
  rw [multivariateGaussian_eq_withDensity hS₁ m₁,
    multivariateGaussian_eq_withDensity hS₂ m₂,
    multivariateGaussian_eq_withDensity hS₃ (m₁ + m₂)] at hconv
  simp_rw [multivariateGaussianPDF_def] at hconv
  exact (density_convolution_eq_of_withDensity_conv
    (continuous_multivariateGaussianPDFReal m₁ S₁)
    (continuous_multivariateGaussianPDFReal m₂ S₂)
    (continuous_multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂))
    (multivariateGaussianPDFReal_nonneg m₁ S₁)
    (multivariateGaussianPDFReal_nonneg m₂ S₂)
    (multivariateGaussianPDFReal_nonneg (m₁ + m₂) (S₁ + S₂))
    (integrable_multivariateGaussianPDFReal m₁ hS₁)
    (M := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2))
    (norm_multivariateGaussianPDFReal_le m₂ hS₂)
    hconv).1 x

/-- **Expectation form of the multivariate Gaussian PDF convolution.** Integrating
`y ↦ multivariateGaussianPDFReal m₂ S₂ (x - y)` against `multivariateGaussian m₁ S₁` recovers
`multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂) x`. -/
theorem integral_multivariateGaussianPDFReal_sub_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    ∫ y, multivariateGaussianPDFReal m₂ S₂ (x - y) ∂(multivariateGaussian m₁ S₁) =
      multivariateGaussianPDFReal (m₁ + m₂) (S₁ + S₂) x := by
  rw [multivariateGaussian_eq_withDensity hS₁ m₁]
  simp_rw [multivariateGaussianPDF_def]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_multivariateGaussianPDFReal m₁ S₁).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m₁ S₁))]
  simp only [smul_eq_mul]
  exact integral_multivariateGaussianPDFReal_mul_sub m₁ m₂ hS₁ hS₂ x

omit [DecidableEq ι] in
private lemma integral_eq_integral_exp_mul_prod {F : EuclideanSpace ℝ ι → ℝ}
    (hzero : ∀ y, ¬(∀ i, 0 < y i) → F y = 0) :
    ∫ y, F y =
      ∫ v : EuclideanSpace ℝ ι, (∏ i, Real.exp (v i)) *
        F (WithLp.toLp 2 (fun i ↦ Real.exp (v i))) := by
  classical
  let e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun v ↦ WithLp.toLp 2 (fun i ↦ Real.exp (v i))
  have hrange : e '' Set.univ = {y : EuclideanSpace ℝ ι | ∀ i, 0 < y i} := by
    rw [Set.image_univ]
    exact PiLp.range_exp 2
  have hcompl : ∀ y ∉ e '' Set.univ, F y = 0 := fun y hy ↦ by
    rw [hrange] at hy
    exact hzero y hy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun v _ ↦ (PiLp.hasFDerivAt_exp v).hasFDerivWithinAt) (PiLp.exp_injective 2).injOn,
    setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [Matrix.det_toEuclideanCLM_diagonal,
    abs_of_pos (Finset.prod_pos fun i _ ↦ Real.exp_pos (v i)), smul_eq_mul]

private lemma multivariateLogNormalPDFReal_exp (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    multivariateLogNormalPDFReal m S (WithLp.toLp 2 (fun i ↦ Real.exp (v i))) =
      multivariateGaussianPDFReal m S v / ∏ i, Real.exp (v i) := by
  have hepos : ∀ i, 0 < (WithLp.toLp 2 (fun i ↦ Real.exp (v i)) : EuclideanSpace ℝ ι) i :=
    fun i ↦ Real.exp_pos (v i)
  have hlog : WithLp.toLp 2 (fun i ↦
      Real.log ((WithLp.toLp 2 (fun j ↦ Real.exp (v j)) : EuclideanSpace ℝ ι) i)) = v := by
    ext i
    exact Real.log_exp (v i)
  rw [multivariateLogNormalPDFReal_of_pos m S hepos, hlog]

private lemma multivariateLogNormalPDFReal_div_exp (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i)
    (v : EuclideanSpace ℝ ι) :
    multivariateLogNormalPDFReal m S (WithLp.toLp 2 (fun i ↦ x i / Real.exp (v i))) =
      (∏ i, Real.exp (v i)) *
        multivariateGaussianPDFReal m S (WithLp.toLp 2 (fun i ↦ Real.log (x i)) - v) /
        ∏ i, x i := by
  have hdivpos : ∀ i,
      0 < (WithLp.toLp 2 (fun i ↦ x i / Real.exp (v i)) : EuclideanSpace ℝ ι) i :=
    fun i ↦ div_pos (hx i) (Real.exp_pos (v i))
  have hlog : WithLp.toLp 2 (fun i ↦
      Real.log ((WithLp.toLp 2 (fun j ↦ x j / Real.exp (v j)) : EuclideanSpace ℝ ι) i)) =
      WithLp.toLp 2 (fun i ↦ Real.log (x i)) - v := by
    ext i
    simp [Real.log_div (hx i).ne' (Real.exp_ne_zero (v i))]
  have hPne : (∏ i, Real.exp (v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Real.exp_ne_zero _
  have hXne : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hx i).ne'
  rw [multivariateLogNormalPDFReal_of_pos m S hdivpos, hlog]
  change multivariateGaussianPDFReal m S (WithLp.toLp 2 (fun i ↦ Real.log (x i)) - v) /
      (∏ i, x i / Real.exp (v i)) = _
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  field_simp

/-- **Multivariate log-normal multiplicative Haar PDF convolution.** For positive definite
log-covariances `S₁, S₂` and every `x` in the positive orthant (`∀ i, 0 < x i`), convolving
`multivariateLogNormalPDFReal m₁ S₁` and `multivariateLogNormalPDFReal m₂ S₂` against the
multiplicative Haar weight `∏ i, (y i)⁻¹` gives
`multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x`. -/
theorem integral_multivariateLogNormalPDFReal_mul_div_haar (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 < x i) :
    ∫ y, multivariateLogNormalPDFReal m₁ S₁ y *
        multivariateLogNormalPDFReal m₂ S₂ (WithLp.toLp 2 (fun i ↦ x i / y i)) *
        (∏ i, (y i)⁻¹) =
      multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x := by
  -- Step 1: pull the integral back along the coordinatewise exponential diffeomorphism.
  rw [integral_eq_integral_exp_mul_prod (fun y hy ↦ by
    simp [multivariateLogNormalPDFReal_of_not_pos m₁ S₁ hy])]
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.log (x i))
  -- Step 2: simplify the pulled-back integrand pointwise to the additive Gaussian convolution.
  have hpt (v : EuclideanSpace ℝ ι) :
      (∏ i, Real.exp (v i)) *
          (multivariateLogNormalPDFReal m₁ S₁ (WithLp.toLp 2 (fun i ↦ Real.exp (v i))) *
            multivariateLogNormalPDFReal m₂ S₂
              (WithLp.toLp 2 (fun i ↦ x i / (WithLp.toLp 2 (fun j ↦ Real.exp (v j))) i)) *
            (∏ i, ((WithLp.toLp 2 (fun j ↦ Real.exp (v j))) i)⁻¹)) =
        (multivariateGaussianPDFReal m₁ S₁ v * multivariateGaussianPDFReal m₂ S₂ (u - v)) /
          ∏ i, x i := by
    have hPne : (∏ i, Real.exp (v i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Real.exp_ne_zero _
    have hXne : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hx i).ne'
    change (∏ i, Real.exp (v i)) *
        (multivariateLogNormalPDFReal m₁ S₁ (WithLp.toLp 2 (fun i ↦ Real.exp (v i))) *
          multivariateLogNormalPDFReal m₂ S₂ (WithLp.toLp 2 (fun i ↦ x i / Real.exp (v i))) *
          (∏ i, (Real.exp (v i))⁻¹)) = _
    rw [multivariateLogNormalPDFReal_exp, multivariateLogNormalPDFReal_div_exp m₂ S₂ hx,
      Finset.prod_inv_distrib]
    dsimp only [u]
    field_simp
  -- Step 3: apply the additive Gaussian PDF convolution at `u = log x`.
  rw [integral_congr_ae (ae_of_all _ hpt), integral_div,
    integral_multivariateGaussianPDFReal_mul_sub m₁ m₂ hS₁ hS₂ u,
    ← multivariateLogNormalPDFReal_of_pos (m₁ + m₂) (S₁ + S₂) hx]

/-- **Expectation form of the multivariate log-normal multiplicative Haar convolution.**
Integrating `y ↦ multivariateLogNormalPDFReal m₂ S₂ (x / y) * ∏ i, (y i)⁻¹` against
`multivariateLogNormalMeasure m₁ S₁` recovers `multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x`
for every `x` in the positive orthant. -/
theorem integral_multivariateLogNormalPDFReal_div_haar_multivariateLogNormalMeasure
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    ∫ y, multivariateLogNormalPDFReal m₂ S₂ (WithLp.toLp 2 (fun i ↦ x i / y i)) *
        (∏ i, (y i)⁻¹) ∂(multivariateLogNormalMeasure m₁ S₁) =
      multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x := by
  have hpdf1 : multivariateLogNormalPDF m₁ S₁ =
      fun y ↦ ENNReal.ofReal (multivariateLogNormalPDFReal m₁ S₁ y) :=
    funext (multivariateLogNormalPDF_def m₁ S₁)
  rw [multivariateLogNormalMeasure_eq_withDensity m₁ hS₁, hpdf1,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_multivariateLogNormalPDFReal m₁ S₁).aemeasurable
      (ae_of_all _ (multivariateLogNormalPDFReal_nonneg m₁ S₁))]
  simp only [smul_eq_mul, ← mul_assoc]
  exact integral_multivariateLogNormalPDFReal_mul_div_haar m₁ m₂ hS₁ hS₂ hx

/-- The pushforward of the product of two nondegenerate multivariate log-normal measures under
componentwise multiplication is Lebesgue measure weighted by the multiplicative Haar convolution of
their densities. -/
theorem multivariateLogNormalMeasure_mul_eq_withDensity_haar (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ((multivariateLogNormalMeasure m₁ S₁).prod (multivariateLogNormalMeasure m₂ S₂)).map
        (fun z ↦ WithLp.toLp 2 (fun i ↦ z.1 i * z.2 i)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (if ∀ i, 0 < x i then
          ∫ y, multivariateLogNormalPDFReal m₁ S₁ y *
            multivariateLogNormalPDFReal m₂ S₂ (WithLp.toLp 2 (fun i ↦ x i / y i)) *
            (∏ i, (y i)⁻¹)
        else 0)) := by
  have hpdf3 : multivariateLogNormalPDF (m₁ + m₂) (S₁ + S₂) =
      fun x ↦ ENNReal.ofReal (multivariateLogNormalPDFReal (m₁ + m₂) (S₁ + S₂) x) :=
    funext (multivariateLogNormalPDF_def (m₁ + m₂) (S₁ + S₂))
  rw [map_mul_prod_multivariateLogNormalMeasure m₁ m₂ hS₁.posSemidef hS₂.posSemidef,
    multivariateLogNormalMeasure_eq_withDensity (m₁ + m₂) (hS₁.add hS₂), hpdf3]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : ∀ i, 0 < x i
  · rw [ite_eq_left hx, integral_multivariateLogNormalPDFReal_mul_div_haar m₁ m₂ hS₁ hS₂ hx]
  · rw [ite_eq_right hx, multivariateLogNormalPDFReal_of_not_pos (m₁ + m₂) (S₁ + S₂) hx]

end GaussianAndLogNormalConv

section Scores

private lemma hasGradientAt_sum_coord {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) {f' : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ∀ i, HasDerivAt (f i) (f' i) (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) (WithLp.toLp 2 f') x := by
  classical
  have hcoord (i : ι) : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ f i (y i))
      (toDual ℝ (EuclideanSpace ℝ ι) (f' i • EuclideanSpace.single i 1)) x := by
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y i)
        (toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i 1)) x := by
      have hlin : (fun y : EuclideanSpace ℝ ι ↦ y i) =
          toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i 1) := by
        ext y
        simp
      rw [hlin]
      exact ContinuousLinearMap.hasFDerivAt _
    refine ((hf i).comp_hasFDerivAt x hproj).congr_fderiv ?_
    ext v
    simp
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i))
      (∑ i : ι, toDual ℝ (EuclideanSpace ℝ ι) (f' i • EuclideanSpace.single i 1)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  refine hasGradientAt_iff_hasFDerivAt.2 (hsum.congr_fderiv ?_)
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, toDual_apply_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

section LogNormalScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasGradientAt_inner_toEuclideanLin (m : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y - m, A.toEuclideanLin (y - m)⟫)
      (2 • A.toEuclideanLin (x - m)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hL : ∀ y : EuclideanSpace ℝ ι, L y = A.toEuclideanLin y := Matrix.toEuclideanCLM_apply A
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const m
  have hfderiv := hsub.inner ℝ (L.hasFDerivAt.comp x hsub)
  dsimp only [Function.comp_apply] at hfderiv
  have hcongr :
      ((fderivInnerCLM ℝ (x - m, L (x - m))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
            (L.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))))) =
        toDual ℝ (EuclideanSpace ℝ ι) (2 • A.toEuclideanLin (x - m)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply]
    have hadj : ⟪x - m, L v⟫ = ⟪L (x - m), v⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hA.eq]
    have hsymm : ⟪v, A.toEuclideanLin (x - m)⟫ = ⟪A.toEuclideanLin (x - m), v⟫ :=
      real_inner_comm _ _
    rw [hadj, hL, ← hsymm, two_smul, inner_add_left, ← hsymm]
  rw [hcongr] at hfderiv
  simpa only [hL, Function.comp_apply] using hasGradientAt_iff_hasFDerivAt.2 hfderiv

/-- **Exact log-density gradient (score function) of a multivariate log-normal distribution.**
For positive definite log-covariance `S` and every point `x` in the positive orthant
(`∀ i, 0 < x i`), the gradient of `y ↦ log (multivariateLogNormalPDFReal m S y)` at `x` has
`i`-th coordinate `-(x i)⁻¹ * (1 + (S⁻¹ (log x - m)) i)`. -/
theorem hasGradientAt_log_multivariateLogNormalPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    HasGradientAt (fun y ↦ Real.log (multivariateLogNormalPDFReal m S y))
      (WithLp.toLp 2 fun i ↦ -(x i)⁻¹ *
        (1 + (S⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦ Real.log (x j) - m j)) i)) x := by
  -- Step 1: expand `log (multivariateLogNormalPDFReal m S y)` on the open positive orthant.
  let U : Set (EuclideanSpace ℝ ι) := {y | ∀ i, 0 < y i}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i ∈ (Finset.univ : Finset ι), {y : EuclideanSpace ℝ ι | 0 < y i} := by
      ext y
      simp [U]
    rw [hU_eq]
    exact (Finset.finite_toSet Finset.univ).isOpen_biInter fun i _ ↦
      isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
  have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hx
  let logVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ Real.log (y i))
  let C : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < S.det := hS.det_pos
  have hC : 0 < C := by positivity
  have heq : (fun y ↦ Real.log (multivariateLogNormalPDFReal m S y)) =ᶠ[𝓝 x]
      fun y ↦ Real.log C - (1 / 2 : ℝ) * ⟪logVec y - m, S⁻¹.toEuclideanLin (logVec y - m)⟫ -
        ∑ i, Real.log (y i) := by
    refine Filter.eventually_of_mem hU_nhds fun y hy ↦ ?_
    dsimp only
    have hyprod : 0 < ∏ i, y i := Finset.prod_pos fun i _ ↦ hy i
    rw [multivariateLogNormalPDFReal_of_pos m S hy,
      Real.log_div (multivariateGaussianPDFReal_pos hdet m (logVec y)).ne' hyprod.ne',
      multivariateGaussianPDFReal_def, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_prod fun i _ ↦ (hy i).ne']
    change Real.log C + -⟪logVec y - m, S⁻¹.toEuclideanLin (logVec y - m)⟫ / 2 -
        ∑ i, Real.log (y i) = _
    ring
  -- Step 2: differentiate the quadratic log-Gaussian term via the chain rule.
  have hquad_u : HasFDerivAt
      (fun u : EuclideanSpace ℝ ι ↦ -(1 / 2 : ℝ) * ⟪u - m, S⁻¹.toEuclideanLin (u - m)⟫)
      (toDual ℝ (EuclideanSpace ℝ ι) (-S⁻¹.toEuclideanLin (logVec x - m))) (logVec x) := by
    have hq := (hasGradientAt_inner_toEuclideanLin m hS.inv.isHermitian (logVec x)).hasFDerivAt
    refine (hq.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp only [smul_apply, toDual_apply_apply, two_smul, inner_add_left,
      inner_neg_left, smul_eq_mul]
    ring
  have hlog_fderiv : HasFDerivAt logVec
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ (x i)⁻¹)) x :=
    PiLp.hasFDerivAt_log x fun i ↦ (hx i).ne'
  have hquad_y : HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * ⟪logVec y - m, S⁻¹.toEuclideanLin (logVec y - m)⟫)
      (toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦ (x i)⁻¹ *
        (S⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦ Real.log (x j) - m j)) i)) x := by
    have hcomp := (hquad_u.comp x hlog_fderiv).neg
    have hsub : logVec x - m = WithLp.toLp 2 (fun j ↦ Real.log (x j) - m j) := rfl
    refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [Pi.neg_apply, Function.comp_apply]
        ring)
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply]
    have hdiag_herm : (Matrix.diagonal fun i ↦ (x i)⁻¹).IsHermitian := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
    have hdiag_adj :
        ⟪-S⁻¹.toEuclideanLin (logVec x - m),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ (x i)⁻¹) v⟫ =
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ (x i)⁻¹)
            (-S⁻¹.toEuclideanLin (logVec x - m)), v⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hdiag_herm.eq]
    rw [hdiag_adj, ← inner_neg_left]
    congr 1
    ext i
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    simp [Matrix.mulVec_diagonal, hsub]
  -- Step 3: combine the quadratic term and the Jacobian log-sum `∑ i, log (y i)`.
  have hsum_y : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, Real.log (y i))
      (toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦ (x i)⁻¹)) x :=
    (hasGradientAt_sum_coord (fun _ ↦ Real.log) fun i ↦ Real.hasDerivAt_log (hx i).ne').hasFDerivAt
  have htot := ((hasFDerivAt_const (Real.log C) x).sub hquad_y).sub hsum_y
  have htot_congr :
      ((0 - toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦ (x i)⁻¹ *
          (S⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦ Real.log (x j) - m j)) i)) -
        toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦ (x i)⁻¹)) =
        toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 fun i ↦ -(x i)⁻¹ *
          (1 + (S⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦ Real.log (x j) - m j)) i)) := by
    ext v
    simp only [sub_apply, zero_sub, neg_apply, toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htot_congr] at htot
  exact (hasGradientAt_iff_hasFDerivAt.2 htot).congr_of_eventuallyEq heq

end LogNormalScore

section LaplaceScore

/-- **Log-density derivative (score function) of the scalar Laplace distribution.**
For positive scale `b` and every `x ≠ a`, `y ↦ log (laplacePDFReal a b y)` is differentiable at
`x` with derivative `-(|x - a| / (b * (x - a)))`. -/
theorem hasDerivAt_log_laplacePDFReal (a : ℝ) {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ≠ a) :
    HasDerivAt (fun y ↦ Real.log (laplacePDFReal a b y)) (-(|x - a| / (b * (x - a)))) x := by
  have hb0 : b ≠ 0 := hb.ne'
  have h2b : (2 * b)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hb0)
  rcases lt_or_gt_of_ne hx with hxa | hax
  · have heq : (fun y ↦ Real.log (laplacePDFReal a b y)) =ᶠ[𝓝 x]
        fun y ↦ Real.log (2 * b)⁻¹ + (y - a) / b := by
      refine Filter.eventually_of_mem (Iio_mem_nhds hxa) fun y (hy : y < a) ↦ ?_
      dsimp only
      rw [laplacePDFReal_of_pos hb, Real.log_mul h2b (Real.exp_pos _).ne', Real.log_exp,
        abs_of_neg (sub_neg.mpr hy)]
      ring
    have hd : HasDerivAt (fun y ↦ Real.log (2 * b)⁻¹ + (y - a) / b) b⁻¹ x := by
      simpa only [zero_add, one_div] using
        (((hasDerivAt_id' x).sub_const a).div_const b).const_add (Real.log (2 * b)⁻¹)
    have hval : -(|x - a| / (b * (x - a))) = b⁻¹ := by
      rw [abs_of_neg (sub_neg.mpr hxa)]
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
      field_simp
    rw [hval]
    exact hd.congr_of_eventuallyEq heq
  · have heq : (fun y ↦ Real.log (laplacePDFReal a b y)) =ᶠ[𝓝 x]
        fun y ↦ Real.log (2 * b)⁻¹ - (y - a) / b := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hax) fun y (hy : a < y) ↦ ?_
      dsimp only
      rw [laplacePDFReal_of_pos hb, Real.log_mul h2b (Real.exp_pos _).ne', Real.log_exp,
        abs_of_pos (sub_pos.mpr hy)]
      ring
    have hd : HasDerivAt (fun y ↦ Real.log (2 * b)⁻¹ - (y - a) / b) (-b⁻¹) x := by
      simpa only [zero_sub, one_div] using
        (((hasDerivAt_id' x).sub_const a).div_const b).const_sub (Real.log (2 * b)⁻¹)
    have hval : -(|x - a| / (b * (x - a))) = -b⁻¹ := by
      rw [abs_of_pos (sub_pos.mpr hax)]
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
      field_simp
    rw [hval]
    exact hd.congr_of_eventuallyEq heq

/-- **Log-density gradient (score function) of a product Laplace distribution on
`EuclideanSpace ℝ ι`.** For coordinatewise positive scales `b i > 0` and any `x` off the shifted
coordinate hyperplanes (`∀ i, x i ≠ a i`), the gradient of
`y ↦ log (∏ i, laplacePDFReal (a i) (b i) (y i))` at `x` has `i`-th coordinate
`-(|x i - a i| / (b i * (x i - a i)))`. -/
theorem hasGradientAt_log_prod_laplacePDFReal {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) {b : ι → ℝ} (hb : ∀ i, 0 < b i) {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, x i ≠ a i) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ Real.log (∏ i, laplacePDFReal (a i) (b i) (y i)))
      (WithLp.toLp 2 fun i ↦ -(|x i - a i| / (b i * (x i - a i)))) x := by
  have hlog (y : EuclideanSpace ℝ ι) :
      Real.log (∏ i, laplacePDFReal (a i) (b i) (y i)) =
        ∑ i, Real.log (laplacePDFReal (a i) (b i) (y i)) :=
    Real.log_prod fun i _ ↦ (laplacePDFReal_pos (hb i) (a i) (y i)).ne'
  exact (hasGradientAt_sum_coord (fun i t ↦ Real.log (laplacePDFReal (a i) (b i) t))
    fun i ↦ hasDerivAt_log_laplacePDFReal (a i) (hb i) (hx i)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hlog)

end LaplaceScore

end Scores

section Witnesses

private lemma exp_add_exp_neg_div_two_sub_one (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 - 1 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 / 2 := by
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- **Positive log-normal convolution witness on `EuclideanSpace ℝ (Fin 2)`.** At log-mean `0`,
unit log-covariances `S₁ = S₂ = 1`, and `x = (1, 1)`, the multiplicative Haar convolution of
log-normal densities equals `(4 * π)⁻¹ = multivariateLogNormalPDFReal 0 (1 + 1) x > 0`. -/
theorem logNormal_convolution_witness_fin_two :
    let m : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∀ i, 0 < x i) ∧
      0 < multivariateLogNormalPDFReal m (S + S) x ∧
      (∫ y, multivariateLogNormalPDFReal m S y *
          multivariateLogNormalPDFReal m S (WithLp.toLp 2 (fun i ↦ x i / y i)) *
          (∏ i, (y i)⁻¹) = (4 * π)⁻¹) ∧
      multivariateLogNormalPDFReal m (S + S) x = (4 * π)⁻¹ := by
  intro m S x
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hI : S.PosDef := Matrix.PosDef.one
  have hval : multivariateLogNormalPDFReal m (S + S) x = (4 * π)⁻¹ := by
    have hdet : (S + S).det = 4 := by
      have h2 : S + S = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [S, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
          norm_num
      rw [h2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
      norm_num
    have hlog : WithLp.toLp 2 (fun i ↦ Real.log (x i)) = 0 := by
      ext i
      fin_cases i <;> simp [x]
    have hprod : (∏ i, x i) = 1 := by
      simp [x, Fin.prod_univ_two]
    rw [multivariateLogNormalPDFReal_of_pos m (S + S) hx, hlog, hprod, div_one,
      multivariateGaussianPDFReal_def, hdet]
    simp only [m, sub_zero, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero,
      mul_one, Fintype.card_fin]
    have h4 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 2⁻¹ := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h4, show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hm : m + m = m := by simp [m]
  refine ⟨hx, ?_, ?_, hval⟩
  · rw [hval]
    positivity
  · rw [integral_multivariateLogNormalPDFReal_mul_div_haar m m hI hI hx, hm, hval]

/-- **Negative counterexample on `EuclideanSpace ℝ (Fin 1)` (`d = 1`, `σ₁² = 1/10`, `σ₂² = 1`,
`x = 1`) showing that omitting the Haar weight `∏ i, (y i)⁻¹` violates the log-normal
convolution identity.** In fact the unweighted integral is strictly larger than the convolved
log-normal density. -/
theorem logNormal_convolution_without_haar_ne_fin_one :
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    S₁.PosDef ∧ S₂.PosDef ∧ (∀ i, 0 < x i) ∧
      multivariateLogNormalPDFReal 0 (S₁ + S₂) x <
        ∫ y, multivariateLogNormalPDFReal 0 S₁ y *
          multivariateLogNormalPDFReal 0 S₂ (WithLp.toLp 2 (fun i ↦ x i / y i)) ∧
      ∫ y, multivariateLogNormalPDFReal 0 S₁ y *
          multivariateLogNormalPDFReal 0 S₂ (WithLp.toLp 2 (fun i ↦ x i / y i)) ≠
        multivariateLogNormalPDFReal 0 (S₁ + S₂) x := by
  intro S₁ S₂ x
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hS₂ : S₂.PosDef := Matrix.PosDef.one
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i; norm_num [x]
  let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    multivariateLogNormalPDFReal 0 S₁ y *
      multivariateLogNormalPDFReal 0 S₂ (WithLp.toLp 2 (fun i ↦ x i / y i))
  have hlogx : WithLp.toLp 2 (fun i ↦ Real.log (x i)) = 0 := by
    ext i
    fin_cases i
    simp [x]
  have hprodx : (∏ i, x i) = 1 := by simp [x]
  -- Step 1: express both the unweighted integral and target density in Gaussian coordinates.
  have hchange : ∫ y, G y =
      ∫ v : EuclideanSpace ℝ (Fin 1), Real.exp (v 0) *
        (multivariateGaussianPDFReal 0 S₁ v * multivariateGaussianPDFReal 0 S₂ (-v)) := by
    rw [integral_eq_integral_exp_mul_prod (fun y hy ↦ by
      simp [G, multivariateLogNormalPDFReal_of_not_pos 0 S₁ hy])]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hexp_ne : Real.exp (v 0) ≠ 0 := Real.exp_ne_zero _
    change (∏ i : Fin 1, Real.exp (v i)) *
        (multivariateLogNormalPDFReal 0 S₁ (WithLp.toLp 2 (fun i ↦ Real.exp (v i))) *
          multivariateLogNormalPDFReal 0 S₂ (WithLp.toLp 2 (fun i ↦ x i / Real.exp (v i)))) = _
    rw [multivariateLogNormalPDFReal_exp, multivariateLogNormalPDFReal_div_exp 0 S₂ hx,
      hlogx, zero_sub, hprodx, div_one, Fin.prod_univ_one]
    field_simp
  have hRHS : multivariateLogNormalPDFReal 0 (S₁ + S₂) x =
      ∫ v : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDFReal 0 S₁ v * multivariateGaussianPDFReal 0 S₂ (-v) := by
    have hG0 : multivariateGaussianPDFReal 0 (S₁ + S₂) 0 =
        ∫ v : EuclideanSpace ℝ (Fin 1),
          multivariateGaussianPDFReal 0 S₁ v * multivariateGaussianPDFReal 0 S₂ (-v) := by
      simpa only [zero_add, zero_sub] using
        (integral_multivariateGaussianPDFReal_mul_sub 0 0 hS₁ hS₂ 0).symm
    rw [multivariateLogNormalPDFReal_of_pos 0 (S₁ + S₂) hx, hlogx, hprodx, div_one, hG0]
  -- Step 2: establish symmetry, positivity, continuity, and integrability of `h` and `e^{v₀} h`.
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦
    multivariateGaussianPDFReal 0 S₁ v * multivariateGaussianPDFReal 0 S₂ (-v)
  have hh_even : ∀ v, h (-v) = h v := fun v ↦ by
    simp only [h, multivariateGaussianPDFReal_def, sub_zero, neg_neg]
    have hq1 : ⟪-v, S₁⁻¹.toEuclideanLin (-v)⟫ = ⟪v, S₁⁻¹.toEuclideanLin v⟫ := by
      simp [map_neg, inner_neg_left, inner_neg_right]
    have hq2 : ⟪-v, S₂⁻¹.toEuclideanLin (-v)⟫ = ⟪v, S₂⁻¹.toEuclideanLin v⟫ := by
      simp [map_neg, inner_neg_left, inner_neg_right]
    rw [hq1, hq2]
  have hh_pos : ∀ v, 0 < h v := fun v ↦
    mul_pos (multivariateGaussianPDFReal_pos hS₁.det_pos 0 v)
      (multivariateGaussianPDFReal_pos hS₂.det_pos 0 (-v))
  have hh_cont : Continuous h :=
    (continuous_multivariateGaussianPDFReal 0 S₁).mul
      ((continuous_multivariateGaussianPDFReal 0 S₂).comp continuous_neg)
  have hh_int : Integrable h := by
    have hb := (integrable_multivariateGaussianPDFReal 0 hS₁).bdd_mul
      ((continuous_multivariateGaussianPDFReal 0 S₂).comp continuous_neg).aestronglyMeasurable
      (ae_of_all _ fun v ↦ norm_multivariateGaussianPDFReal_le 0 hS₂ (-v))
    exact hb.congr (Filter.Eventually.of_forall fun v ↦ mul_comm _ _)
  have hexp_h_int : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (v 0) * h v) := by
    have hS₁_inv : S₁⁻¹ = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [S₁]
    have hS₁_det : S₁.det = 1 / 10 := by
      simp [S₁]
    have hv10 : (1 / 10 : ℝ≥0) ≠ 0 := by norm_num
    have h1d_int : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 (1 / 10 : ℝ≥0) t * Real.exp t) := by
      simp_rw [← smul_eq_mul]
      rw [← integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv10]
      simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := (1 / 10 : ℝ≥0)) 1
    have hproj_int : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        gaussianPDFReal 0 (1 / 10 : ℝ≥0) (v 0) * Real.exp (v 0)) :=
      (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integrable_comp_of_integrable
        h1d_int
    have hg1_eq : (fun v : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (v 0) * multivariateGaussianPDFReal 0 S₁ v) =
        fun v : EuclideanSpace ℝ (Fin 1) ↦
          gaussianPDFReal 0 (1 / 10 : ℝ≥0) (v 0) * Real.exp (v 0) := by
      ext v
      rw [multivariateGaussianPDFReal_def, gaussianPDFReal_def, hS₁_inv, hS₁_det]
      dsimp only
      have hquad1 : ⟪v - 0, ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (v - 0)⟫ =
          10 * (v 0) ^ 2 := by
        simp only [sub_zero, PiLp.inner_apply, Fin.sum_univ_one, Matrix.toLpLin_apply,
          Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [hquad1]
      simp only [Fintype.card_fin, Nat.cast_one, sub_zero]
      have hr1 : (2 * π) ^ (-(1 : ℝ) / 2) * (1 / 10 : ℝ) ^ (-(1 : ℝ) / 2) =
          (√(2 * π * ((1 / 10 : ℝ≥0) : ℝ)))⁻¹ := by
        have hcoe : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
        rw [hcoe, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
      have hexp_arg : -(10 * v 0 ^ 2) / 2 = -(v 0) ^ 2 / (2 * ((1 / 10 : ℝ≥0) : ℝ)) := by
        have hcoe : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
        rw [hcoe]
        ring
      rw [hr1, hexp_arg]
      ring
    have hprod_int : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (v 0) * multivariateGaussianPDFReal 0 S₁ v) := by
      rwa [hg1_eq]
    have hb := hprod_int.bdd_mul
      ((continuous_multivariateGaussianPDFReal 0 S₂).comp continuous_neg).aestronglyMeasurable
      (ae_of_all _ fun v ↦ norm_multivariateGaussianPDFReal_le 0 hS₂ (-v))
    exact hb.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [h, Function.comp_apply]
      ring)
  -- Step 3: symmetrize via `v ↦ -v` and show `(cosh v₀ - 1) * h v` has positive integral.
  have hrefl : (∫ v : EuclideanSpace ℝ (Fin 1), Real.exp (-(v 0)) * h v) =
      ∫ v : EuclideanSpace ℝ (Fin 1), Real.exp (v 0) * h v := by
    have hneg := integral_neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (v 0) * h v)
    simpa [hh_even] using hneg
  have hexp_neg_h_int : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(v 0)) * h v) :=
    by
      have hcomp := (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin 1)))).integrable_comp_of_integrable hexp_h_int
      simpa [Function.comp_def, hh_even] using hcomp
  have havg_int : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.exp (v 0) + Real.exp (-(v 0))) / 2) * h v) := by
    have hsum : (fun v : EuclideanSpace ℝ (Fin 1) ↦
        ((Real.exp (v 0) + Real.exp (-(v 0))) / 2) * h v) =
        fun v ↦ (1 / 2 : ℝ) • (Real.exp (v 0) * h v + Real.exp (-(v 0)) * h v) := by
      ext v
      simp only [smul_eq_mul]
      ring
    rw [hsum]
    exact (hexp_h_int.add hexp_neg_h_int).smul (1 / 2 : ℝ)
  have hsub_fun : (fun v : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.exp (v 0) + Real.exp (-(v 0))) / 2 - 1) * h v) =
      fun v ↦ ((Real.exp (v 0) + Real.exp (-(v 0))) / 2) * h v - h v := by
    ext v
    ring
  have hdiff_pos : 0 <
      ∫ v : EuclideanSpace ℝ (Fin 1), ((Real.exp (v 0) + Real.exp (-(v 0))) / 2 - 1) * h v := by
    refine integral_pos_of_integrable_nonneg_ne_zero ?_ ?_ ?_ (x := WithLp.toLp 2 ![1]) ?_
    · exact (((Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)).add
        (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0).neg)).div_const 2 |>.sub
        continuous_const).mul hh_cont
    · rw [hsub_fun]
      exact havg_int.sub hh_int
    · intro v
      dsimp only [Pi.zero_apply]
      rw [exp_add_exp_neg_div_two_sub_one]
      exact mul_nonneg (by positivity) (hh_pos v).le
    · have h0 : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
      rw [h0, exp_add_exp_neg_div_two_sub_one]
      have hne : Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ by linarith [Real.exp_injective heq]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hne) two_ne_zero) (hh_pos _).ne'
  -- Step 4: conclude strict inequality between the unweighted integral and the target density.
  have hI_eq : ∫ y, G y =
      ∫ v : EuclideanSpace ℝ (Fin 1), ((Real.exp (v 0) + Real.exp (-(v 0))) / 2) * h v := by
    rw [hchange]
    have havg : (∫ v : EuclideanSpace ℝ (Fin 1), Real.exp (v 0) * h v) =
        (1 / 2 : ℝ) * ((∫ v, Real.exp (v 0) * h v) + (∫ v, Real.exp (-(v 0)) * h v)) := by
      rw [hrefl]
      ring
    rw [havg, ← integral_add hexp_h_int hexp_neg_h_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    ring
  have hlt : multivariateLogNormalPDFReal 0 (S₁ + S₂) x < ∫ y, G y := by
    have hsub_int : ∫ v : EuclideanSpace ℝ (Fin 1),
        ((Real.exp (v 0) + Real.exp (-(v 0))) / 2 - 1) * h v = (∫ y, G y) -
          multivariateLogNormalPDFReal 0 (S₁ + S₂) x := by
      rw [hI_eq, hRHS, hsub_fun, integral_sub havg_int hh_int]
    linarith
  exact ⟨hS₁, hS₂, hx, hlt, hlt.ne'⟩

end Witnesses

end ProbabilityTheory
