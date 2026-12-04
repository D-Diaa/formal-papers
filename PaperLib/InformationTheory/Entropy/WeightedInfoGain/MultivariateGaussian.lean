module

public import PaperLib.InformationTheory.Entropy.WeightedInfoGain.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.Entropy.ConditionalDifferential
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multivariate Gaussian Differential Entropy and Weighted Information Gain

Closed-form differential entropy for nondegenerate multivariate Gaussian laws on
`EuclideanSpace ℝ ι`, exponential quadratic Gaussian kernels and normalized Gaussian weights, the
product density identity and weighted differential entropy for general positive-definite covariance
and precision matrices, and the closed-form weighted information gain with its unique global maximum
at the target mean.

## Main definitions

* `PaperLib.InformationTheory.multiGaussianKernel`: exponential quadratic Gaussian kernel.
* `PaperLib.InformationTheory.multiGaussianWeight`: normalized Gaussian kernel weight.

## Main results

* `PaperLib.InformationTheory.integrable_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integral_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integrable_multivariateGaussianPDFReal_mul_log`,
  `PaperLib.InformationTheory.relDiffEntropy_multivariateGaussian_eq_densityDiffEntropy`,
  `PaperLib.InformationTheory.densityDiffEntropy_multivariateGaussianPDFReal`: integrability,
  `relDiffEntropy` bridge, and Lebesgue differential entropy (derived via
  `InformationTheory.toReal_relDiffEntropy_multivariateGaussian`) for nondegenerate multivariate
  Gaussians.
* `PaperLib.InformationTheory.multiGaussianKernel_def`,
  `PaperLib.InformationTheory.multiGaussianKernel_apply`,
  `PaperLib.InformationTheory.multiGaussianKernel_pos`,
  `PaperLib.InformationTheory.multiGaussianKernel_nonneg`,
  `PaperLib.InformationTheory.continuous_multiGaussianKernel`,
  `PaperLib.InformationTheory.measurable_multiGaussianKernel`: exponential quadratic Gaussian
  kernel API.
* `PaperLib.InformationTheory.multiGaussianWeight_def`,
  `PaperLib.InformationTheory.multiGaussianWeight_apply`,
  `PaperLib.InformationTheory.multiGaussianWeight_nonneg`,
  `PaperLib.InformationTheory.measurable_multiGaussianWeight`,
  `PaperLib.InformationTheory.multiGaussianWeight_pos`,
  `PaperLib.InformationTheory.integral_multiGaussianWeight_mul`: normalized Gaussian weight API.
* `PaperLib.InformationTheory.multiGaussianKernel_mul_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integrable_multiGaussianKernel_mul_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integral_multiGaussianKernel_mul_multivariateGaussianPDFReal_pos`,
  `PaperLib.InformationTheory.multiGaussianWeight_mul_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integrable_multiGaussianWeight_mul_log`,
  `PaperLib.InformationTheory.weightedDiffEntropy_multiGaussianWeight`: product density conjugacy,
  integrability, and closed-form weighted differential entropy for general positive-definite
  covariance and precision matrices.
* `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_eq`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_at_target`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_at_target_nonneg`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_at_target_pos`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_le_target`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_eq_target_iff`,
  `PaperLib.InformationTheory.weightedInfoGain_multiGaussian_lt_target_iff`: closed-form
  multivariate Gaussian weighted information gain, nonnegativity/positivity at the target, and
  unique global optimality at the target mean `m = γ`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006. `doi:10.1002/047174882x`
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  `doi:10.1017/cbo9781139020411`
* Y. Suhov, I. Stuhl, S. Yasaei Sekeh, and M. Kelbert, *Basic inequalities for weighted
  entropies*, Aequationes Mathematicae 90 (2016), 817–848. `doi:10.1007/s00010-015-0396-5`
* M. Kelbert, I. Stuhl, and Y. Suhov, *Weighted entropy: basic inequalities*, Modern Stochastics:
  Theory and Applications 4 (2017), 391–402. `doi:10.15559/17-vmsta85`
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace PaperLib.InformationTheory

/-! ### 1. Multivariate Gaussian differential entropy -/

section DifferentialEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m S x) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  have hdet : 0 < S.det := hS.det_pos
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

private lemma integrable_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ Real.log (multivariateGaussianPDFReal m S x))
      (multivariateGaussian m S) := by
  have hquad : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)
      (multivariateGaussian m S) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ m
  have hfn : (fun x ↦ Real.log (multivariateGaussianPDFReal m S x)) =
      fun x ↦ -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    funext (log_multivariateGaussianPDFReal m hS)
  rw [hfn]
  exact (integrable_const _).sub (hquad.const_mul _)

/-- For a positive-definite covariance matrix `S`, the real-valued multivariate Gaussian density
`multivariateGaussianPDFReal m S` is Lebesgue-integrable. -/
theorem integrable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  have hint : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
      (volume.withDensity (multivariateGaussianPDF m S)) := by
    rw [← multivariateGaussian_eq_withDensity hS m]
    exact integrable_const (1 : ℝ)
  rw [integrable_withDensity_iff_integrable_smul₀'
    (measurable_multivariateGaussianPDF m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDF_lt_top m S))] at hint
  simpa only [toReal_multivariateGaussianPDF, smul_eq_mul, mul_one] using hint

/-- For a positive-definite covariance matrix `S`, the real-valued multivariate Gaussian density
integrates to `1` against Lebesgue measure. -/
theorem integral_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have h1 : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(multivariateGaussian m S) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [multivariateGaussian_eq_withDensity hS m,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_multivariateGaussianPDF m S).aemeasurable
      (ae_of_all _ (multivariateGaussianPDF_lt_top m S))] at h1
  simpa only [toReal_multivariateGaussianPDF, smul_eq_mul, mul_one] using h1

/-- For a positive-definite covariance matrix `S`, `x ↦ p(x) * log (p(x))` is Lebesgue-integrable
for `p = multivariateGaussianPDFReal m S`. -/
theorem integrable_multivariateGaussianPDFReal_mul_log (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ multivariateGaussianPDFReal m S x *
      Real.log (multivariateGaussianPDFReal m S x)) volume := by
  have hint : Integrable (fun x ↦ Real.log (multivariateGaussianPDFReal m S x))
      (volume.withDensity (multivariateGaussianPDF m S)) := by
    rw [← multivariateGaussian_eq_withDensity hS m]
    exact integrable_log_multivariateGaussianPDFReal m hS
  rw [integrable_withDensity_iff_integrable_smul₀'
    (measurable_multivariateGaussianPDF m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDF_lt_top m S))] at hint
  simpa only [toReal_multivariateGaussianPDF, smul_eq_mul] using hint

/-- Bridge between `relDiffEntropy volume (multivariateGaussian m S)` and
`densityDiffEntropy volume (multivariateGaussianPDFReal m S)` for positive-definite `S`. -/
theorem relDiffEntropy_multivariateGaussian_eq_densityDiffEntropy (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy volume (multivariateGaussian m S) =
      ((densityDiffEntropy volume (multivariateGaussianPDFReal m S) : ℝ) : EReal) := by
  have hmeas : weightedMeasure volume (multivariateGaussianPDFReal m S) =
      multivariateGaussian m S := by
    rw [weightedMeasure_def, multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def]
  rw [← hmeas]
  exact relDiffEntropy_withDensity_eq_densityDiffEntropy
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))
    (integrable_multivariateGaussianPDFReal_mul_log m hS)

/-- **Closed-form Lebesgue differential entropy of a nondegenerate multivariate Gaussian density**:
for `S.PosDef`, `densityDiffEntropy volume (multivariateGaussianPDFReal m S)` equals
`d / 2 + d / 2 * log (2 * π) + 2⁻¹ * log (S.det)` where `d = Fintype.card ι`. -/
theorem densityDiffEntropy_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    densityDiffEntropy volume (multivariateGaussianPDFReal m S) =
      (Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 * Real.log (2 * π) +
        2⁻¹ * Real.log S.det := by
  have hbridge := congrArg EReal.toReal
    (relDiffEntropy_multivariateGaussian_eq_densityDiffEntropy m hS)
  rw [toReal_relDiffEntropy_multivariateGaussian m hS, EReal.toReal_coe,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hbridge
  linarith

end DifferentialEntropy

/-! ### 2. Multivariate Gaussian kernel, product identity, and weighted differential entropy -/

section GaussianKernelAndWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential quadratic Gaussian kernel `μ ↦ exp (-⟪μ - γ, Ω (μ - γ)⟫ / 2)` centered at `γ`
with precision matrix `Ω`. -/
noncomputable def multiGaussianKernel
    (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-⟪μ - γ, Ω.toEuclideanLin (μ - γ)⟫ / 2)

/-- Definitional unfolding of `multiGaussianKernel`. -/
theorem multiGaussianKernel_def (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) :
    multiGaussianKernel γ Ω =
      fun μ ↦ Real.exp (-⟪μ - γ, Ω.toEuclideanLin (μ - γ)⟫ / 2) := by rfl

/-- Pointwise evaluation of `multiGaussianKernel`. -/
@[grind =]
theorem multiGaussianKernel_apply (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    multiGaussianKernel γ Ω μ =
      Real.exp (-⟪μ - γ, Ω.toEuclideanLin (μ - γ)⟫ / 2) := by rfl

/-- `multiGaussianKernel` is strictly positive everywhere. -/
theorem multiGaussianKernel_pos (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    0 < multiGaussianKernel γ Ω μ :=
  Real.exp_pos _

/-- `multiGaussianKernel` is nonnegative everywhere. -/
theorem multiGaussianKernel_nonneg (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) :
    0 ≤ multiGaussianKernel γ Ω μ :=
  (multiGaussianKernel_pos γ Ω μ).le

/-- `multiGaussianKernel γ Ω` is continuous on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_multiGaussianKernel (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) :
    Continuous (multiGaussianKernel γ Ω) := by
  have hlin : Continuous (fun μ : EuclideanSpace ℝ ι ↦ Ω.toEuclideanLin (μ - γ)) :=
    Ω.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hinner : Continuous (fun μ : EuclideanSpace ℝ ι ↦
      -⟪μ - γ, Ω.toEuclideanLin (μ - γ)⟫ / 2) :=
    ((continuous_id.sub continuous_const).inner hlin).neg.div_const 2
  rw [multiGaussianKernel_def]
  exact Real.continuous_exp.comp hinner

/-- `multiGaussianKernel γ Ω` is measurable on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_multiGaussianKernel (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) :
    Measurable (multiGaussianKernel γ Ω) :=
  (continuous_multiGaussianKernel γ Ω).measurable

/-- Normalized multivariate Gaussian kernel weight with respect to base Gaussian `(m, S)`. -/
noncomputable def multiGaussianWeight
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι)
    (Ω : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) : ℝ :=
  normalizedWeight volume (multiGaussianKernel γ Ω) (multivariateGaussianPDFReal m S) μ

/-- Definitional unfolding of `multiGaussianWeight`. -/
theorem multiGaussianWeight_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) :
    multiGaussianWeight m S γ Ω =
      normalizedWeight volume (multiGaussianKernel γ Ω)
        (multivariateGaussianPDFReal m S) := by rfl

/-- Pointwise evaluation of `multiGaussianWeight`. -/
@[grind =]
theorem multiGaussianWeight_apply (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    multiGaussianWeight m S γ Ω μ =
      (∫ y, multiGaussianKernel γ Ω y * multivariateGaussianPDFReal m S y ∂volume)⁻¹ *
        multiGaussianKernel γ Ω μ := by
  rw [multiGaussianWeight_def, normalizedWeight_apply]

/-- `multiGaussianWeight` is nonnegative everywhere. -/
theorem multiGaussianWeight_nonneg (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    0 ≤ multiGaussianWeight m S γ Ω μ := by
  rw [multiGaussianWeight_def]
  exact normalizedWeight_nonneg (multiGaussianKernel_nonneg γ Ω)
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S)) μ

/-- `multiGaussianWeight m S γ Ω` is measurable on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_multiGaussianWeight (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) :
    Measurable (multiGaussianWeight m S γ Ω) := by
  rw [multiGaussianWeight_def, normalizedWeight_def]
  fun_prop

private lemma inv_inv_of_isUnit_det {A : Matrix ι ι ℝ} (hA : IsUnit A.det) : (A⁻¹)⁻¹ = A :=
  Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv A hA)

private lemma inner_toEuclideanLin_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  have hinner : ⟪v, A.toEuclideanLin v⟫ =
      RCLike.re (star v.ofLp ⬝ᵥ Matrix.mulVec A v.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, RCLike.re_to_real, star_trivial, mul_comm]
  rw [hinner]
  exact hA.re_dotProduct_pos (fun h0 ↦ hv (by ext i; exact congrFun h0 i))

private lemma inner_toEuclideanLin_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (inner_toEuclideanLin_pos hA hv).le

private lemma inner_toEuclideanLin_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv
  exact (inner_toEuclideanLin_pos hA hv).ne' h0

private lemma inner_toEuclideanLin_sub_expand {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  have hsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hsym v u,
    real_inner_comm (A.toEuclideanLin v) u]
  ring

private lemma sum_inner_toEuclideanLin_sub_eq {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (hΩ₁ : Ω₁.IsHermitian) (hΩ₂ : Ω₂.IsHermitian) (hSum : IsUnit (Ω₁ + Ω₂).det)
    (m₁ m₂ x : EuclideanSpace ℝ ι) :
    let meanTilde := (Ω₁ + Ω₂)⁻¹.toEuclideanLin (Ω₁.toEuclideanLin m₁ + Ω₂.toEuclideanLin m₂)
    ⟪x - m₁, Ω₁.toEuclideanLin (x - m₁)⟫ + ⟪x - m₂, Ω₂.toEuclideanLin (x - m₂)⟫ =
      ⟪x - meanTilde, (Ω₁ + Ω₂).toEuclideanLin (x - meanTilde)⟫ +
        (⟪m₁, Ω₁.toEuclideanLin m₁⟫ + ⟪m₂, Ω₂.toEuclideanLin m₂⟫ -
          ⟪meanTilde, (Ω₁ + Ω₂).toEuclideanLin meanTilde⟫) := by
  intro meanTilde
  have hT : (Ω₁ + Ω₂).toEuclideanLin meanTilde =
      Ω₁.toEuclideanLin m₁ + Ω₂.toEuclideanLin m₂ := by
    have hmul : (Ω₁ + Ω₂).toEuclideanLin ((Ω₁ + Ω₂)⁻¹.toEuclideanLin
        (Ω₁.toEuclideanLin m₁ + Ω₂.toEuclideanLin m₂)) =
        ((Ω₁ + Ω₂) * (Ω₁ + Ω₂)⁻¹).toEuclideanLin
          (Ω₁.toEuclideanLin m₁ + Ω₂.toEuclideanLin m₂) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, Matrix.mul_nonsing_inv (Ω₁ + Ω₂) hSum]
    simp
  have hTx : (Ω₁ + Ω₂).toEuclideanLin x = Ω₁.toEuclideanLin x + Ω₂.toEuclideanLin x := by
    simp [Matrix.toEuclideanLin, map_add]
  rw [inner_toEuclideanLin_sub_expand hΩ₁ x m₁, inner_toEuclideanLin_sub_expand hΩ₂ x m₂,
    inner_toEuclideanLin_sub_expand (hΩ₁.add hΩ₂) x meanTilde, hTx, hT,
    inner_add_right, inner_add_right]
  ring

/-- Unnormalized product of a Gaussian kernel `multiGaussianKernel γ Ω` and a nondegenerate
multivariate Gaussian density `multivariateGaussianPDFReal m S`, expressed as a positive scalar
multiple of `multivariateGaussianPDFReal meanTilde covTilde` (`covTilde⁻¹ = S⁻¹ + Ω`). -/
theorem multiGaussianKernel_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (x : EuclideanSpace ℝ ι) :
    let covTilde := (S⁻¹ + Ω)⁻¹
    let meanTilde := covTilde.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
    let C := ⟪m, S⁻¹.toEuclideanLin m⟫ + ⟪γ, Ω.toEuclideanLin γ⟫ -
      ⟪meanTilde, (S⁻¹ + Ω).toEuclideanLin meanTilde⟫
    multiGaussianKernel γ Ω x * multivariateGaussianPDFReal m S x =
      (S.det ^ (-(1 : ℝ) / 2) * covTilde.det ^ ((1 : ℝ) / 2) * Real.exp (-C / 2)) *
        multivariateGaussianPDFReal meanTilde covTilde x := by
  intro covTilde meanTilde C
  have hSum : (S⁻¹ + Ω).PosDef := hS.inv.add hΩ
  have hSum_det : IsUnit (S⁻¹ + Ω).det := isUnit_iff_ne_zero.mpr hSum.det_pos.ne'
  have hcovTilde : covTilde.PosDef := hSum.inv
  have hcovTilde_inv : covTilde⁻¹ = S⁻¹ + Ω := inv_inv_of_isUnit_det hSum_det
  have hquad := sum_inner_toEuclideanLin_sub_eq hS.inv.isHermitian hΩ.isHermitian
    hSum_det m γ x
  dsimp only at hquad
  have hrpow_det : covTilde.det ^ ((1 : ℝ) / 2) * covTilde.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hcovTilde.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hexp : Real.exp (-⟪x - γ, Ω.toEuclideanLin (x - γ)⟫ / 2) *
      Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) =
      Real.exp (-C / 2) *
        Real.exp (-⟪x - meanTilde, covTilde⁻¹.toEuclideanLin (x - meanTilde)⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, hcovTilde_inv]
    congr 1
    linarith [hquad]
  rw [multiGaussianKernel_apply, multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  calc Real.exp (-⟪x - γ, Ω.toEuclideanLin (x - γ)⟫ / 2) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2))
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-⟪x - γ, Ω.toEuclideanLin (x - γ)⟫ / 2) *
            Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by ring
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-C / 2) *
            Real.exp (-⟪x - meanTilde, covTilde⁻¹.toEuclideanLin (x - meanTilde)⟫ / 2)) := by
        rw [hexp]
    _ = (S.det ^ (-(1 : ℝ) / 2) * (covTilde.det ^ ((1 : ℝ) / 2) * covTilde.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-C / 2)) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-⟪x - meanTilde, covTilde⁻¹.toEuclideanLin (x - meanTilde)⟫ / 2) := by
        rw [hrpow_det]; ring
    _ = (S.det ^ (-(1 : ℝ) / 2) * covTilde.det ^ ((1 : ℝ) / 2) * Real.exp (-C / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * covTilde.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - meanTilde, covTilde⁻¹.toEuclideanLin (x - meanTilde)⟫ / 2)) := by ring

private lemma exists_pos_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    ∃ Z > 0, ∀ x, multiGaussianKernel γ Ω x * multivariateGaussianPDFReal m S x =
      Z * multivariateGaussianPDFReal
        ((S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ))
        (S⁻¹ + Ω)⁻¹ x := by
  have hcovTilde : (S⁻¹ + Ω)⁻¹.PosDef := (hS.inv.add hΩ).inv
  set meanTilde := (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
  set C := ⟪m, S⁻¹.toEuclideanLin m⟫ + ⟪γ, Ω.toEuclideanLin γ⟫ -
    ⟪meanTilde, (S⁻¹ + Ω).toEuclideanLin meanTilde⟫
  refine ⟨S.det ^ (-(1 : ℝ) / 2) * (S⁻¹ + Ω)⁻¹.det ^ ((1 : ℝ) / 2) * Real.exp (-C / 2), ?_,
    multiGaussianKernel_mul_multivariateGaussianPDFReal m hS γ hΩ⟩
  have _hdetS : 0 < S.det := hS.det_pos
  have _hdetT : 0 < (S⁻¹ + Ω)⁻¹.det := hcovTilde.det_pos
  positivity

/-- For positive-definite `S` and `Ω`, `x ↦ multiGaussianKernel γ Ω x *
multivariateGaussianPDFReal m S x` is Lebesgue-integrable. -/
theorem integrable_multiGaussianKernel_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    Integrable (fun x ↦ multiGaussianKernel γ Ω x * multivariateGaussianPDFReal m S x) volume := by
  have hcovTilde : (S⁻¹ + Ω)⁻¹.PosDef := (hS.inv.add hΩ).inv
  obtain ⟨Z, _, hZeq⟩ := exists_pos_mul_multivariateGaussianPDFReal m hS γ hΩ
  rw [funext hZeq]
  exact (integrable_multivariateGaussianPDFReal _ hcovTilde).const_mul Z

/-- For positive-definite `S` and `Ω`, the normalizing integral
`∫ y, multiGaussianKernel γ Ω y * multivariateGaussianPDFReal m S y ∂volume` is strictly
positive. -/
theorem integral_multiGaussianKernel_mul_multivariateGaussianPDFReal_pos
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    0 < ∫ y, multiGaussianKernel γ Ω y * multivariateGaussianPDFReal m S y ∂volume := by
  have hcovTilde : (S⁻¹ + Ω)⁻¹.PosDef := (hS.inv.add hΩ).inv
  obtain ⟨Z, hZpos, hZeq⟩ := exists_pos_mul_multivariateGaussianPDFReal m hS γ hΩ
  rw [funext hZeq, integral_const_mul, integral_multivariateGaussianPDFReal _ hcovTilde, mul_one]
  exact hZpos

/-- For positive-definite `S` and `Ω`, `multiGaussianWeight m S γ Ω μ` is strictly positive
everywhere. -/
theorem multiGaussianWeight_pos (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (μ : EuclideanSpace ℝ ι) :
    0 < multiGaussianWeight m S γ Ω μ := by
  rw [multiGaussianWeight_apply]
  exact mul_pos
    (inv_pos.mpr (integral_multiGaussianKernel_mul_multivariateGaussianPDFReal_pos m hS γ hΩ))
    (multiGaussianKernel_pos γ Ω μ)

/-- `multiGaussianWeight m S γ Ω` integrates to `1` against
`multivariateGaussianPDFReal m S` for positive-definite `S` and `Ω`. -/
theorem integral_multiGaussianWeight_mul
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    ∫ x, multiGaussianWeight m S γ Ω x * multivariateGaussianPDFReal m S x ∂volume = 1 := by
  rw [multiGaussianWeight_def]
  exact integral_normalizedWeight_mul
    (integral_multiGaussianKernel_mul_multivariateGaussianPDFReal_pos m hS γ hΩ).ne'

/-- **Normalized Gaussian product identity**: for positive-definite `S` and `Ω`, multiplying
`multivariateGaussianPDFReal m S` by `multiGaussianWeight m S γ Ω` yields
`multivariateGaussianPDFReal meanTilde covTilde` where `covTilde = (S⁻¹ + Ω)⁻¹` and
`meanTilde = covTilde (S⁻¹ m + Ω γ)`. -/
theorem multiGaussianWeight_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
    (μ : EuclideanSpace ℝ ι) :
    multiGaussianWeight m S γ Ω μ * multivariateGaussianPDFReal m S μ =
      multivariateGaussianPDFReal
        ((S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ))
        (S⁻¹ + Ω)⁻¹ μ := by
  have hcovTilde : (S⁻¹ + Ω)⁻¹.PosDef := (hS.inv.add hΩ).inv
  obtain ⟨Z, hZpos, hZeq⟩ := exists_pos_mul_multivariateGaussianPDFReal m hS γ hΩ
  have hint_eq :
      ∫ y, multiGaussianKernel γ Ω y * multivariateGaussianPDFReal m S y ∂volume = Z := by
    rw [funext hZeq, integral_const_mul, integral_multivariateGaussianPDFReal _ hcovTilde, mul_one]
  rw [multiGaussianWeight_apply, hint_eq, mul_assoc, hZeq μ, ← mul_assoc,
    inv_mul_cancel₀ hZpos.ne', one_mul]

/-- Integrability of the weighted differential entropy integrand under a multivariate Gaussian
kernel weight for positive-definite `S` and `Ω`. -/
theorem integrable_multiGaussianWeight_mul_log
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    Integrable (fun x ↦
      multiGaussianWeight m S γ Ω x *
        (multivariateGaussianPDFReal m S x *
          Real.log (multivariateGaussianPDFReal m S x))) volume := by
  have hcovTilde : (S⁻¹ + Ω)⁻¹.PosDef := (hS.inv.add hΩ).inv
  set meanTilde := (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
  set covTilde := (S⁻¹ + Ω)⁻¹
  have hae : (fun x ↦ multiGaussianWeight m S γ Ω x *
      (multivariateGaussianPDFReal m S x *
        Real.log (multivariateGaussianPDFReal m S x))) =
      fun x ↦ multivariateGaussianPDFReal meanTilde covTilde x *
        Real.log (multivariateGaussianPDFReal m S x) := by
    ext x
    rw [← mul_assoc, multiGaussianWeight_mul_multivariateGaussianPDFReal m hS γ hΩ x]
  have hquad : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)
      (multivariateGaussian meanTilde covTilde) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ m
  have hlog : (fun x ↦ Real.log (multivariateGaussianPDFReal m S x)) =
      fun x ↦ -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    funext (log_multivariateGaussianPDFReal m hS)
  have hint : Integrable (fun x ↦ Real.log (multivariateGaussianPDFReal m S x))
      (volume.withDensity (multivariateGaussianPDF meanTilde covTilde)) := by
    rw [← multivariateGaussian_eq_withDensity hcovTilde meanTilde, hlog]
    exact (integrable_const _).sub (hquad.const_mul _)
  rw [integrable_withDensity_iff_integrable_smul₀'
    (measurable_multivariateGaussianPDF meanTilde covTilde).aemeasurable
    (ae_of_all _ (multivariateGaussianPDF_lt_top meanTilde covTilde))] at hint
  rw [hae]
  simpa only [toReal_multivariateGaussianPDF, smul_eq_mul] using hint

private lemma integral_multiGaussianWeight_mul_log
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    let covTilde := (S⁻¹ + Ω)⁻¹
    let meanTilde := covTilde.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
    ∫ x, multiGaussianWeight m S γ Ω x *
        (multivariateGaussianPDFReal m S x *
          Real.log (multivariateGaussianPDFReal m S x)) ∂volume =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * Real.log S.det -
        2⁻¹ * (S⁻¹ * covTilde).trace -
        2⁻¹ * ⟪meanTilde - m, S⁻¹.toEuclideanLin (meanTilde - m)⟫ := by
  intro covTilde meanTilde
  have hcovTilde : covTilde.PosDef := (hS.inv.add hΩ).inv
  have hprod : (fun x ↦ multiGaussianWeight m S γ Ω x *
      (multivariateGaussianPDFReal m S x *
        Real.log (multivariateGaussianPDFReal m S x))) =
      fun x ↦ multivariateGaussianPDFReal meanTilde covTilde x *
        Real.log (multivariateGaussianPDFReal m S x) := by
    ext x
    rw [← mul_assoc, multiGaussianWeight_mul_multivariateGaussianPDFReal m hS γ hΩ x]
  have hwd : ∫ x, multiGaussianWeight m S γ Ω x *
      (multivariateGaussianPDFReal m S x *
        Real.log (multivariateGaussianPDFReal m S x)) ∂volume =
      ∫ x, Real.log (multivariateGaussianPDFReal m S x)
        ∂(multivariateGaussian meanTilde covTilde) := by
    rw [hprod, multivariateGaussian_eq_withDensity hcovTilde meanTilde,
      integral_withDensity_eq_integral_toReal_smul₀
        (measurable_multivariateGaussianPDF meanTilde covTilde).aemeasurable
        (ae_of_all _ (multivariateGaussianPDF_lt_top meanTilde covTilde))]
    simp only [toReal_multivariateGaussianPDF, smul_eq_mul]
  have hquad : Integrable (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫)
      (multivariateGaussian meanTilde covTilde) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ m
  rw [hwd, integral_congr_ae (.of_forall (log_multivariateGaussianPDFReal m hS)),
    integral_sub (f := fun _ ↦ -(Fintype.card ι : ℝ) / 2 * Real.log (2 * π) -
      2⁻¹ * Real.log S.det) (integrable_const _) (hquad.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.inv.isHermitian m,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian meanTilde hcovTilde.posSemidef]
  ring

/-- **Closed-form weighted differential entropy under a multivariate Gaussian kernel weight**:
for positive-definite `S` and `Ω`, `weightedDiffEntropy volume (multiGaussianWeight m S γ Ω)` of
`multivariateGaussianPDFReal m S` equals
`d / 2 * log (2 * π) + 2⁻¹ * log S.det + 2⁻¹ * (S⁻¹ * covTilde).trace +`
`2⁻¹ * ⟪meanTilde - m, S⁻¹ (meanTilde - m)⟫`. -/
theorem weightedDiffEntropy_multiGaussianWeight
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    let covTilde := (S⁻¹ + Ω)⁻¹
    let meanTilde := covTilde.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
    weightedDiffEntropy volume (multiGaussianWeight m S γ Ω)
        (multivariateGaussianPDFReal m S) =
      (Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log S.det +
        2⁻¹ * (S⁻¹ * covTilde).trace +
        2⁻¹ * ⟪meanTilde - m, S⁻¹.toEuclideanLin (meanTilde - m)⟫ := by
  rw [weightedDiffEntropy_eq_neg_integral (measurable_multiGaussianWeight _ _ _ _).aemeasurable
      (ae_of_all _ (multiGaussianWeight_nonneg _ _ _ _)),
    integral_multiGaussianWeight_mul_log m hS γ hΩ]
  ring

end GaussianKernelAndWeight

/-! ### 3. Multivariate Gaussian weighted information gain and target-mean optimality -/

section WeightedInfoGain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed-form weighted information gain (general precision form)**: for positive-definite `S`
and `Ω`, `weightedInfoGain volume (multiGaussianWeight m S γ Ω)` of
`multivariateGaussianPDFReal m S` equals
`d / 2 - 2⁻¹ * (S⁻¹ * covTilde).trace - 2⁻¹ * ⟪meanTilde - m, S⁻¹ (meanTilde - m)⟫`. -/
theorem weightedInfoGain_multiGaussian_eq
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    let covTilde := (S⁻¹ + Ω)⁻¹
    let meanTilde := covTilde.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ)
    weightedInfoGain volume (multiGaussianWeight m S γ Ω)
        (multivariateGaussianPDFReal m S) =
      (Fintype.card ι : ℝ) / 2 - 2⁻¹ * (S⁻¹ * covTilde).trace -
        2⁻¹ * ⟪meanTilde - m, S⁻¹.toEuclideanLin (meanTilde - m)⟫ := by
  rw [weightedInfoGain_def, densityDiffEntropy_multivariateGaussianPDFReal m hS,
    weightedDiffEntropy_multiGaussianWeight m hS γ hΩ]
  ring

private lemma conjugateMean_sub_eq
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m =
      ((S⁻¹ + Ω)⁻¹ * Ω).toEuclideanLin (γ - m) := by
  have hSum : (S⁻¹ + Ω).PosDef := hS.inv.add hΩ
  have hSum_det : IsUnit (S⁻¹ + Ω).det := isUnit_iff_ne_zero.mpr hSum.det_pos.ne'
  have hm_id : (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin m) = m := by
    have hadd : S⁻¹.toEuclideanLin m + Ω.toEuclideanLin m = (S⁻¹ + Ω).toEuclideanLin m := by
      simp [Matrix.toEuclideanLin, map_add]
    have hmul : (S⁻¹ + Ω)⁻¹.toEuclideanLin ((S⁻¹ + Ω).toEuclideanLin m) =
        ((S⁻¹ + Ω)⁻¹ * (S⁻¹ + Ω)).toEuclideanLin m := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hadd, hmul, Matrix.nonsing_inv_mul (S⁻¹ + Ω) hSum_det]
    simp
  have hcomp : ((S⁻¹ + Ω)⁻¹ * Ω).toEuclideanLin (γ - m) =
      (S⁻¹ + Ω)⁻¹.toEuclideanLin (Ω.toEuclideanLin (γ - m)) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  calc (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m
      = (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) -
          (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin m) := by
        rw [hm_id]
    _ = (S⁻¹ + Ω)⁻¹.toEuclideanLin
          ((S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) -
            (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin m)) := by
        rw [← map_sub]
    _ = (S⁻¹ + Ω)⁻¹.toEuclideanLin (Ω.toEuclideanLin (γ - m)) := by
        rw [add_sub_add_left_eq_sub, ← map_sub]
    _ = ((S⁻¹ + Ω)⁻¹ * Ω).toEuclideanLin (γ - m) := hcomp.symm

private lemma conjugateMean_sub_eq_zero_iff
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m = 0 ↔ m = γ := by
  rw [conjugateMean_sub_eq m hS γ hΩ]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hSum : (S⁻¹ + Ω).PosDef := hS.inv.add hΩ
  have hSum_det : IsUnit (S⁻¹ + Ω).det := isUnit_iff_ne_zero.mpr hSum.det_pos.ne'
  have hΩ_det : IsUnit Ω.det := isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'
  have hinv_mul : (Ω⁻¹ * (S⁻¹ + Ω)) * ((S⁻¹ + Ω)⁻¹ * Ω) = 1 := by
    calc (Ω⁻¹ * (S⁻¹ + Ω)) * ((S⁻¹ + Ω)⁻¹ * Ω)
        = Ω⁻¹ * (((S⁻¹ + Ω) * (S⁻¹ + Ω)⁻¹) * Ω) := by simp [Matrix.mul_assoc]
      _ = Ω⁻¹ * Ω := by rw [Matrix.mul_nonsing_inv (S⁻¹ + Ω) hSum_det, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul Ω hΩ_det
  have hsub0 : γ - m = 0 := by
    have happ := congrArg (Ω⁻¹ * (S⁻¹ + Ω)).toEuclideanLin h0
    have hmul : (Ω⁻¹ * (S⁻¹ + Ω)).toEuclideanLin (((S⁻¹ + Ω)⁻¹ * Ω).toEuclideanLin (γ - m)) =
        ((Ω⁻¹ * (S⁻¹ + Ω)) * ((S⁻¹ + Ω)⁻¹ * Ω)).toEuclideanLin (γ - m) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, hinv_mul, map_zero] at happ
    simpa using happ
  exact (sub_eq_zero.mp hsub0).symm

private lemma trace_inv_mul_add_inv_eq
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (Fintype.card ι : ℝ) - (S⁻¹ * (S⁻¹ + Ω)⁻¹).trace = (Ω * (S⁻¹ + Ω)⁻¹).trace := by
  have hSum : (S⁻¹ + Ω).PosDef := hS.inv.add hΩ
  have hSum_det : IsUnit (S⁻¹ + Ω).det := isUnit_iff_ne_zero.mpr hSum.det_pos.ne'
  have hmul : S⁻¹ * (S⁻¹ + Ω)⁻¹ + Ω * (S⁻¹ + Ω)⁻¹ = 1 := by
    rw [← add_mul, Matrix.mul_nonsing_inv (S⁻¹ + Ω) hSum_det]
  have htr := congrArg Matrix.trace hmul
  rw [Matrix.trace_add, Matrix.trace_one] at htr
  linarith

private lemma trace_mul_eq_sum_eigenvalues {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    let U : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    (A * B).trace =
      ∑ i, hA.isHermitian.eigenvalues i * (U.conjTranspose * B * U) i i := by
  intro U
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * U.conjTranspose := by
    simpa [U, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  calc (A * B).trace
      = (U * Matrix.diagonal hA.isHermitian.eigenvalues * U.conjTranspose * B).trace :=
        congrArg (fun M ↦ (M * B).trace) hspec
    _ = (U * (Matrix.diagonal hA.isHermitian.eigenvalues * (U.conjTranspose * B))).trace := by
        simp [Matrix.mul_assoc]
    _ = ((Matrix.diagonal hA.isHermitian.eigenvalues * (U.conjTranspose * B)) * U).trace :=
        Matrix.trace_mul_comm _ _
    _ = (Matrix.diagonal hA.isHermitian.eigenvalues * (U.conjTranspose * B * U)).trace := by
        simp [Matrix.mul_assoc]
    _ = ∑ i, hA.isHermitian.eigenvalues i * (U.conjTranspose * B * U) i i := by
        simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

omit [DecidableEq ι] in
private lemma trace_mul_posDef_nonneg {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ (A * B).trace := by
  classical
  rw [trace_mul_eq_sum_eigenvalues hA]
  set U : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_inj : Function.Injective U.mulVec := by
    intro x y hxy
    have hmul : U.conjTranspose * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
    have := congrArg U.conjTranspose.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      Matrix.one_mulVec] at this
  have hUBU : (U.conjTranspose * B * U).PosDef := hB.conjTranspose_mul_mul_same hU_inj
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hA.eigenvalues_pos i).le hUBU.diag_pos.le

omit [DecidableEq ι] in
private lemma trace_mul_posDef_pos [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    0 < (A * B).trace := by
  classical
  rw [trace_mul_eq_sum_eigenvalues hA]
  set U : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_inj : Function.Injective U.mulVec := by
    intro x y hxy
    have hmul : U.conjTranspose * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.prop
    have := congrArg U.conjTranspose.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      Matrix.one_mulVec] at this
  have hUBU : (U.conjTranspose * B * U).PosDef := hB.conjTranspose_mul_mul_same hU_inj
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact mul_pos (hA.eigenvalues_pos i) hUBU.diag_pos

/-- **Value of the multivariate Gaussian weighted information gain at the target mean `m = γ`**:
for positive-definite `S` and `Ω`,
`weightedInfoGain volume (multiGaussianWeight γ S γ Ω) (multivariateGaussianPDFReal γ S) =`
`2⁻¹ * (Ω * (S⁻¹ + Ω)⁻¹).trace`. -/
theorem weightedInfoGain_multiGaussian_at_target
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) =
      2⁻¹ * (Ω * (S⁻¹ + Ω)⁻¹).trace := by
  rw [weightedInfoGain_multiGaussian_eq γ hS γ hΩ]
  have hzero : (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin γ + Ω.toEuclideanLin γ) - γ = 0 :=
    (conjugateMean_sub_eq_zero_iff γ hS γ hΩ).mpr rfl
  have htr := trace_inv_mul_add_inv_eq hS hΩ
  rw [hzero, map_zero, inner_zero_right, mul_zero, sub_zero]
  linarith

/-- Nonnegativity of the multivariate Gaussian weighted information gain at the target mean
`m = γ` for positive-definite `S` and `Ω`. -/
theorem weightedInfoGain_multiGaussian_at_target_nonneg
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    0 ≤ weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) := by
  rw [weightedInfoGain_multiGaussian_at_target hS γ hΩ]
  exact mul_nonneg (by norm_num) (trace_mul_posDef_nonneg hΩ (hS.inv.add hΩ).inv)

/-- Strict positivity of the multivariate Gaussian weighted information gain at the target mean
`m = γ` in positive dimension (`[Nonempty ι]`) for positive-definite `S` and `Ω`. -/
theorem weightedInfoGain_multiGaussian_at_target_pos [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    0 < weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) := by
  rw [weightedInfoGain_multiGaussian_at_target hS γ hΩ]
  exact mul_pos (by norm_num) (trace_mul_posDef_pos hΩ (hS.inv.add hΩ).inv)

/-- **Global optimality of the target mean `m = γ`**: for positive-definite `S` and `Ω`, the
multivariate Gaussian weighted information gain is maximized over all means `m` at `m = γ`. -/
theorem weightedInfoGain_multiGaussian_le_target
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    weightedInfoGain volume (multiGaussianWeight m S γ Ω)
        (multivariateGaussianPDFReal m S) ≤
      weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) := by
  rw [weightedInfoGain_multiGaussian_eq m hS γ hΩ,
    weightedInfoGain_multiGaussian_at_target hS γ hΩ]
  have htr := trace_inv_mul_add_inv_eq hS hΩ
  have hquad : 0 ≤ ⟪(S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m,
      S⁻¹.toEuclideanLin
        ((S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m)⟫ :=
    inner_toEuclideanLin_nonneg hS.inv _
  linarith

/-- **Unique attainment of the global maximum at `m = γ`**: for positive-definite `S` and `Ω`, the
multivariate Gaussian weighted information gain attains its target maximum if and only if
`m = γ`. -/
theorem weightedInfoGain_multiGaussian_eq_target_iff
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    weightedInfoGain volume (multiGaussianWeight m S γ Ω)
        (multivariateGaussianPDFReal m S) =
      weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) ↔
      m = γ := by
  rw [weightedInfoGain_multiGaussian_eq m hS γ hΩ,
    weightedInfoGain_multiGaussian_at_target hS γ hΩ]
  have htr := trace_inv_mul_add_inv_eq hS hΩ
  constructor
  · intro heq
    have hquad0 : ⟪(S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m,
        S⁻¹.toEuclideanLin
          ((S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m)⟫ = 0 := by
      linarith
    have hsub0 : (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin γ) - m = 0 :=
      (inner_toEuclideanLin_eq_zero_iff hS.inv _).mp hquad0
    exact (conjugateMean_sub_eq_zero_iff m hS γ hΩ).mp hsub0
  · rintro rfl
    have hzero : (S⁻¹ + Ω)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m + Ω.toEuclideanLin m) - m = 0 :=
      (conjugateMean_sub_eq_zero_iff m hS m hΩ).mpr rfl
    rw [hzero, map_zero, inner_zero_right, mul_zero, sub_zero]
    linarith

/-- Strict suboptimality away from the target mean `γ` for positive-definite `S` and `Ω`. -/
theorem weightedInfoGain_multiGaussian_lt_target_iff
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (γ : EuclideanSpace ℝ ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    weightedInfoGain volume (multiGaussianWeight m S γ Ω)
        (multivariateGaussianPDFReal m S) <
      weightedInfoGain volume (multiGaussianWeight γ S γ Ω)
        (multivariateGaussianPDFReal γ S) ↔
      m ≠ γ := by
  rw [lt_iff_le_and_ne, and_iff_right (weightedInfoGain_multiGaussian_le_target m hS γ hΩ),
    ne_eq, weightedInfoGain_multiGaussian_eq_target_iff m hS γ hΩ]

/-- Concrete bivariate non-vacuity check on `EuclideanSpace ℝ (Fin 2)` with identity covariance
`S = 1`, identity precision `Ω = 1`, mean `m = 0`, and target `γ = EuclideanSpace.single 0 1`. -/
private theorem weightedInfoGain_multiGaussian_fin_two_witness :
    let γ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    weightedInfoGain volume (multiGaussianWeight (0 : EuclideanSpace ℝ (Fin 2)) I2 γ I2)
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) I2) = 3 / 8 ∧
      weightedInfoGain volume (multiGaussianWeight (0 : EuclideanSpace ℝ (Fin 2)) I2 γ I2)
          (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) I2) <
        weightedInfoGain volume (multiGaussianWeight γ I2 γ I2)
          (multivariateGaussianPDFReal γ I2) ∧
      0 < weightedInfoGain volume (multiGaussianWeight γ I2 γ I2)
          (multivariateGaussianPDFReal γ I2) := by
  intro γ I2
  have hI : I2.PosDef := Matrix.PosDef.one
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ γ := by
    intro h0
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = γ 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [γ] at h00
  refine ⟨?_, (weightedInfoGain_multiGaussian_lt_target_iff 0 hI γ hI).mpr hne,
    weightedInfoGain_multiGaussian_at_target_pos hI γ hI⟩
  have hinv2 : (I2⁻¹ + I2)⁻¹ = (2⁻¹ : ℝ) • I2 := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : I2⁻¹ = I2 := by simp [I2]
    rw [h1, Matrix.mul_smul, add_mul, Matrix.one_mul, ← two_smul ℝ I2, smul_smul]
    norm_num [I2]
  have hmean : ((2⁻¹ : ℝ) • I2).toEuclideanLin (I2⁻¹.toEuclideanLin 0 + I2.toEuclideanLin γ) =
      (2⁻¹ : ℝ) • γ := by
    ext i
    simp [I2]
  rw [weightedInfoGain_multiGaussian_eq 0 hI γ hI, hinv2, hmean]
  have htr : (I2⁻¹ * ((2⁻¹ : ℝ) • I2)).trace = 1 := by
    have h1 : I2⁻¹ = I2 := by simp [I2]
    rw [h1, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
    norm_num
  have hinner : ⟪(2⁻¹ : ℝ) • γ - 0, I2⁻¹.toEuclideanLin ((2⁻¹ : ℝ) • γ - 0)⟫ = 1 / 4 := by
    have h1 : I2⁻¹ = I2 := by simp [I2]
    rw [h1, sub_zero]
    simp [I2, γ, norm_smul]
    norm_num
  rw [htr, hinner]
  norm_num

end WeightedInfoGain

end PaperLib.InformationTheory
