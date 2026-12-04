module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Geometry.Convex.StarBody
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Isotropic Gaussian Total Variation, Norm Tails, and Accept-Reject Maximal Couplings

Exact normalized total-variation formulas (`ProbabilityTheory.probTvDist`) for equal-variance
univariate and isotropic multivariate Gaussian measures, Pinsker and near-breakdown Birnbaum
separation inequalities, sub-chi-squared Euclidean-norm tail bounds for isotropic Gaussians, and a
constructive accept-reject maximal coupling kernel between probability measures with densities.

## Main declarations

- `PaperLib.ProbabilityTheory.probTvDist_gaussianReal_same_var_of_ne_zero`,
  `PaperLib.ProbabilityTheory.probTvDist_gaussianReal_same_var`: exact normalized total-variation
  formula $1 - 2 Q(|\theta_0 - \theta_1| / (2\sigma))$ for equal-variance univariate Gaussians.
- `PaperLib.ProbabilityTheory.probTvDist_prod_right`,
  `PaperLib.ProbabilityTheory.probTvDist_prod_left`: invariance of `probTvDist` under product with
  a common probability measure.
- `PaperLib.ProbabilityTheory.multivariateGaussian_smul_one_eq_map_pi`,
  `PaperLib.ProbabilityTheory.map_linearIsometryEquiv_sub_multivariateGaussian_smul_one`,
  `PaperLib.ProbabilityTheory.probTvDist_multivariateGaussian_same_cov_one`,
  `PaperLib.ProbabilityTheory.probTvDist_multivariateGaussian_le_div`,
  `PaperLib.ProbabilityTheory.quarter_mul_exp_neg_two_mul_sq_lt_gaussianQ`,
  `PaperLib.ProbabilityTheory.probTvDist_multivariateGaussian_le_two_mul_of_sq_le`: exact isotropic
  multivariate Gaussian TV, Pinsker bound, and Birnbaum near-breakdown separation bound.
- `PaperLib.ProbabilityTheory.measureReal_multivariateGaussian_norm_sub_gt_le`,
  `PaperLib.ProbabilityTheory.measureReal_multivariateGaussian_norm_sub_gt_le_exp`: exponential
  Euclidean-norm concentration tails for isotropic multivariate Gaussians.
- `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_def`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_self`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_eq_id_of_eq_zero`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_apply_of_ne_zero`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_acceptRejectCouplingKernel`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_comp_eq`,
  `PaperLib.ProbabilityTheory.compProd_acceptRejectCouplingKernel_real_ne_eq_probTvDist`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_half_smul_add`,
  `PaperLib.ProbabilityTheory.half_smul_withDensity_add_eq_withDensity`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_multivariateGaussian_same_cov_one`,
  `PaperLib.ProbabilityTheory.acceptRejectCouplingKernel_multivariateGaussian_half_mixture`:
  constructive accept-reject maximal coupling kernel and specializations to isotropic Gaussians and
  symmetric two-component mixtures.
- `PaperLib.ProbabilityTheory.exists_not_probTvDist_gaussianReal_same_var_of_ne_var`,
  `PaperLib.ProbabilityTheory.exists_not_maximal_prod_coupling_gaussianReal`,
  `PaperLib.ProbabilityTheory.exists_not_maximal_prod_coupling_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.exists_not_probTvDist_multivariateGaussian_le_two_mul_of_large_dist`:
  concrete negative/sharpness witnesses on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Complex

namespace PaperLib.ProbabilityTheory

/-! ### Univariate and isotropic multivariate Gaussian total variation -/

section UnivariateGaussianTV

private lemma probTvDist_gaussianReal_same_var_le {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) {v : ℝ≥0}
    (hv : v ≠ 0) :
    probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) =
      1 - 2 * gaussianQ (|m₁ - m₂| / (2 * √(v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : gaussianReal m₁ v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal m₁ v x) := by
    rw [gaussianReal_of_var_ne_zero m₁ hv, gaussianPDF_def]
  have h2 : gaussianReal m₂ v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal m₂ v x) := by
    rw [gaussianReal_of_var_ne_zero m₂ hv, gaussianPDF_def]
  rw [probTvDist_comm, h1, h2, probTvDist_withDensity_eq_integral_posPart volume
    (measurable_gaussianPDFReal m₂ v) (measurable_gaussianPDFReal m₁ v)
    (gaussianPDFReal_nonneg m₂ v) (gaussianPDFReal_nonneg m₁ v)
    (integrable_gaussianPDFReal m₂ v) (integrable_gaussianPDFReal m₁ v)
    (integral_gaussianPDFReal_eq_one m₂ hv) (integral_gaussianPDFReal_eq_one m₁ hv)]
  let c : ℝ := (m₁ + m₂) / 2
  have hpos_int : Integrable (fun x ↦ max (gaussianPDFReal m₂ v x - gaussianPDFReal m₁ v x) 0)
      volume :=
    ((integrable_gaussianPDFReal m₂ v).sub (integrable_gaussianPDFReal m₁ v)).sup
      (integrable_zero _ _ _)
  have hdiff (x : ℝ) : (x - m₁) ^ 2 - (x - m₂) ^ 2 = (m₂ - m₁) * (2 * x - (m₁ + m₂)) := by ring
  have hle_on : ∀ x ∈ Iic c, gaussianPDFReal m₂ v x ≤ gaussianPDFReal m₁ v x := fun x hx ↦ by
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ?_ (by positivity))) (by positivity)
    have hx' : 2 * x - (m₁ + m₂) ≤ 0 := by
      have hxc : x ≤ (m₁ + m₂) / 2 := mem_Iic.mp hx
      linarith
    have hmul : (m₂ - m₁) * (2 * x - (m₁ + m₂)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hx'
    linarith [hdiff x]
  have hge_on : ∀ x ∈ (Iic c)ᶜ, gaussianPDFReal m₁ v x ≤ gaussianPDFReal m₂ v x := fun x hx ↦ by
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ?_ (by positivity))) (by positivity)
    have hxc : (m₁ + m₂) / 2 < x := mem_Ioi.mp (by rwa [compl_Iic] at hx)
    have hmul : 0 ≤ (m₂ - m₁) * (2 * x - (m₁ + m₂)) :=
      mul_nonneg (sub_nonneg.mpr hm) (by linarith)
    linarith [hdiff x]
  have hleft : ∫ x in Iic c, max (gaussianPDFReal m₂ v x - gaussianPDFReal m₁ v x) 0 = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic fun x hx ↦
      max_eq_right (sub_nonpos.mpr (hle_on x hx))]
    simp
  have hright : ∫ x in (Iic c)ᶜ, max (gaussianPDFReal m₂ v x - gaussianPDFReal m₁ v x) 0 =
      (∫ x in Ioi c, gaussianPDFReal m₂ v x) - (∫ x in Ioi c, gaussianPDFReal m₁ v x) := by
    rw [compl_Iic, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      max_eq_left (sub_nonneg.mpr (hge_on x (by rwa [compl_Iic])))]
    exact integral_sub (integrable_gaussianPDFReal m₂ v).integrableOn
      (integrable_gaussianPDFReal m₁ v).integrableOn
  rw [← integral_add_compl measurableSet_Iic hpos_int, hleft, zero_add, hright,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m₂ hv c,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m₁ hv c]
  have habs : |m₁ - m₂| = m₂ - m₁ := abs_sub_comm m₁ m₂ ▸ abs_of_nonneg (sub_nonneg.mpr hm)
  have harg₂ : (m₂ - c) / √(v : ℝ) = |m₁ - m₂| / (2 * √(v : ℝ)) := by
    rw [habs]; dsimp only [c]; field_simp; ring
  have harg₁ : (m₁ - c) / √(v : ℝ) = -(|m₁ - m₂| / (2 * √(v : ℝ))) := by
    rw [habs]; dsimp only [c]; field_simp; ring
  have hq_cdf : cdf (gaussianReal 0 1) (|m₁ - m₂| / (2 * √(v : ℝ))) =
      1 - gaussianQ (|m₁ - m₂| / (2 * √(v : ℝ))) := by
    linarith [gaussianQ_eq_one_sub_cdf (|m₁ - m₂| / (2 * √(v : ℝ)))]
  rw [harg₂, harg₁, ← gaussianQ_eq_cdf_neg, hq_cdf]
  ring

/-- Exact normalized total-variation distance between two univariate Gaussian distributions with
common nonzero variance `v : ℝ≥0`. -/
theorem probTvDist_gaussianReal_same_var_of_ne_zero (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) =
      1 - 2 * gaussianQ (|m₁ - m₂| / (2 * √(v : ℝ))) := by
  rcases le_total m₁ m₂ with hm | hm
  · exact probTvDist_gaussianReal_same_var_le hm hv
  · rw [probTvDist_comm, abs_sub_comm]
    exact probTvDist_gaussianReal_same_var_le hm hv

/-- Exact normalized total-variation distance between two univariate Gaussian distributions with
common standard deviation `σ > 0`:
`probTvDist (gaussianReal m₁ ⟨σ^2, _⟩) (gaussianReal m₂ ⟨σ^2, _⟩) =`
`1 - 2 * gaussianQ (|m₁ - m₂| / (2 * σ))`. -/
theorem probTvDist_gaussianReal_same_var (m₁ m₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    probTvDist (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩) =
      1 - 2 * gaussianQ (|m₁ - m₂| / (2 * σ)) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by simp [hσ.ne']
  rw [probTvDist_gaussianReal_same_var_of_ne_zero m₁ m₂ hv]
  congr 5
  exact Real.sqrt_sq hσ.le

end UnivariateGaussianTV

section ProductTV

private lemma probTvDist_prod_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ P₁ : Measure α) (R : Measure β)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [IsProbabilityMeasure R] :
    probTvDist (P₀.prod R) (P₁.prod R) ≤ probTvDist P₀ P₁ := by
  have hetv : etvDist P₀ P₁ ≤ 2 * ENNReal.ofReal (probTvDist P₀ P₁) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), probTvDist_def, ← mul_assoc]
    norm_num
    rw [ofReal_tvDist]
  have hpoint : ∀ A : Set α, MeasurableSet A →
      P₀ A ≤ P₁ A + ENNReal.ofReal (probTvDist P₀ P₁) :=
    (etvDist_le_two_mul_iff (by simp)).mp hetv
  have hprod : etvDist (P₀.prod R) (P₁.prod R) ≤ 2 * ENNReal.ofReal (probTvDist P₀ P₁) := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro S hS
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
    calc ∫⁻ y, P₀ ((fun x ↦ (x, y)) ⁻¹' S) ∂R
      _ ≤ ∫⁻ y, (P₁ ((fun x ↦ (x, y)) ⁻¹' S) + ENNReal.ofReal (probTvDist P₀ P₁)) ∂R :=
          lintegral_mono fun y ↦ hpoint _ (measurable_prodMk_right hS)
      _ = (∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂R) +
            ∫⁻ _, ENNReal.ofReal (probTvDist P₀ P₁) ∂R :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂R) + ENNReal.ofReal (probTvDist P₀ P₁) := by
          simp [lintegral_const]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (probTvDist_nonneg P₀ P₁)] at hreal
  rw [probTvDist_def, tvDist]
  linarith

/-- Normalized total-variation distance is invariant under taking the right product with a common
probability measure `R`. -/
theorem probTvDist_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ P₁ : Measure α) (R : Measure β)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [IsProbabilityMeasure R] :
    probTvDist (P₀.prod R) (P₁.prod R) = probTvDist P₀ P₁ := by
  refine le_antisymm (probTvDist_prod_right_le P₀ P₁ R) ?_
  have hle := probTvDist_map_le measurable_fst (P₀.prod R) (P₁.prod R)
  simpa [Measure.map_fst_prod] using hle

/-- Normalized total-variation distance is invariant under taking the left product with a common
probability measure `R`. -/
theorem probTvDist_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (R : Measure α) (P₀ P₁ : Measure β)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    probTvDist (R.prod P₀) (R.prod P₁) = probTvDist P₀ P₁ := by
  have hswap := probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.prodComm (α := α) (β := β))
    (R.prod P₀) (R.prod P₁)
  change probTvDist ((R.prod P₀).map Prod.swap) ((R.prod P₁).map Prod.swap) =
    probTvDist (R.prod P₀) (R.prod P₁) at hswap
  rw [Measure.prod_swap, Measure.prod_swap] at hswap
  rw [← hswap, probTvDist_prod_right]

end ProductTV

section MultivariateGaussianTV

/-- An isotropic multivariate Gaussian `multivariateGaussian m (v • 1)` on `EuclideanSpace ℝ ι`
equals the `WithLp.toLp 2`-pushforward of `Measure.pi fun i ↦ gaussianReal (m i) v`. -/
theorem multivariateGaussian_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i : ι ↦ gaussianReal (m i) v).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.one.smul v.coe_nonneg),
    charFun_pi (μ := fun i : ι ↦ gaussianReal (m i) v) t]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hdot : t.ofLp ⬝ᵥ ((v : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ t.ofLp =
      ∑ i : ι, (v : ℝ) * t i ^ 2 := by
    simp [dotProduct, Matrix.smul_mulVec, smul_eq_mul, pow_two, mul_left_comm]
  have hinner : ⟪t, m⟫ = ∑ i : ι, t i * m i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hdot, hinner]
  push_cast
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]

/-- Mapping an isotropic multivariate Gaussian under a shifted linear isometric equivalence
`x ↦ T (x - μ₀)` yields the isotropic multivariate Gaussian at `T (μ - μ₀)` with the same
covariance scalar. -/
theorem map_linearIsometryEquiv_sub_multivariateGaussian_smul_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (μ μ₀ : EuclideanSpace ℝ ι)
    {c : ℝ} (hc : 0 ≤ c) :
    (multivariateGaussian μ (c • (1 : Matrix ι ι ℝ))).map (fun x ↦ T (x - μ₀)) =
      multivariateGaussian (T (μ - μ₀)) (c • (1 : Matrix ι ι ℝ)) := by
  apply Measure.ext_of_charFun
  ext t
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ T (x - μ₀)) :=
    T.continuous.measurable.comp (measurable_id.sub measurable_const)
  rw [charFun_apply, integral_map hmeas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      Complex.exp (⟪T (x - μ₀), t⟫ * Complex.I) =
        Complex.exp (-(⟪T.symm t, μ₀⟫ : ℂ) * Complex.I) *
          Complex.exp (⟪x, T.symm t⟫ * Complex.I) := by
    intro x
    have h1 : ⟪T (x - μ₀), t⟫ = ⟪x, T.symm t⟫ - ⟪T.symm t, μ₀⟫ := by
      calc ⟪T (x - μ₀), t⟫
          = ⟪T (x - μ₀), T (T.symm t)⟫ := by rw [T.apply_symm_apply]
        _ = ⟪x - μ₀, T.symm t⟫ := T.inner_map_map _ _
        _ = ⟪x, T.symm t⟫ - ⟪T.symm t, μ₀⟫ := by rw [inner_sub_left, real_inner_comm μ₀]
    rw [h1]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  change Complex.exp (-(⟪T.symm t, μ₀⟫ : ℂ) * Complex.I) *
      charFun (multivariateGaussian μ (c • (1 : Matrix ι ι ℝ))) (T.symm t) =
    charFun (multivariateGaussian (T (μ - μ₀)) (c • (1 : Matrix ι ι ℝ))) t
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hc),
    charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hc), ← Complex.exp_add]
  congr 1
  have hnorm : (T.symm t).ofLp ⬝ᵥ (c • (1 : Matrix ι ι ℝ)) *ᵥ (T.symm t).ofLp =
      t.ofLp ⬝ᵥ (c • (1 : Matrix ι ι ℝ)) *ᵥ t.ofLp := by
    have hsq (z : EuclideanSpace ℝ ι) :
        z.ofLp ⬝ᵥ (c • (1 : Matrix ι ι ℝ)) *ᵥ z.ofLp = c * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsq, hsq, LinearIsometryEquiv.norm_map]
  have hm : ⟪t, T (μ - μ₀)⟫ = ⟪T.symm t, μ⟫ - ⟪T.symm t, μ₀⟫ := by
    calc ⟪t, T (μ - μ₀)⟫
        = ⟪T (T.symm t), T (μ - μ₀)⟫ := by rw [T.apply_symm_apply]
      _ = ⟪T.symm t, μ - μ₀⟫ := T.inner_map_map _ _
      _ = ⟪T.symm t, μ⟫ - ⟪T.symm t, μ₀⟫ := inner_sub_right _ _ _
  rw [hnorm, hm]
  push_cast
  ring

private def shiftedIsometryEquiv {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (μ₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
  ((Homeomorph.subRight μ₀).trans T.toHomeomorph).toMeasurableEquiv

/-- Exact normalized total-variation distance between two isotropic multivariate Gaussian
measures with common variance `σ ^ 2` (`σ > 0`):
`probTvDist (multivariateGaussian μ₁ ((σ^2) • 1)) (multivariateGaussian μ₂ ((σ^2) • 1)) =`
`1 - 2 * gaussianQ (‖μ₁ - μ₂‖ / (2 * σ))`. -/
theorem probTvDist_multivariateGaussian_same_cov_one {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    probTvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      1 - 2 * gaussianQ (‖μ₁ - μ₂‖ / (2 * σ)) := by
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    simp
  rcases n with _ | k
  · exact (hμ (Subsingleton.elim μ₁ μ₂)).elim
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  have hnorm_pos : 0 < ‖μ₂ - μ₁‖ := norm_pos_iff.mpr hne
  let u : EuclideanSpace ℝ (Fin (k + 1)) := ‖μ₂ - μ₁‖⁻¹ • (μ₂ - μ₁)
  let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  obtain ⟨T, hTu⟩ := Convex.exists_linearIsometryEquiv_apply_eq (hu_norm.trans he₀_norm.symm)
  have hTdiff : T (μ₂ - μ₁) = EuclideanSpace.single (0 : Fin (k + 1)) ‖μ₂ - μ₁‖ := by
    calc T (μ₂ - μ₁)
        = T (‖μ₂ - μ₁‖ • u) := by simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      _ = ‖μ₂ - μ₁‖ • T u := map_smul T _ _
      _ = ‖μ₂ - μ₁‖ • e₀ := by rw [hTu]
      _ = EuclideanSpace.single 0 ‖μ₂ - μ₁‖ := by ext i; simp [e₀, PiLp.single_apply]
  let e := shiftedIsometryEquiv T μ₁
  have he_coe : (e : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))) =
      fun x ↦ T (x - μ₁) := by
    ext x i; rfl
  have hmap1 :
      (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))).map e =
        multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) := by
    rw [he_coe]
    simpa using map_linearIsometryEquiv_sub_multivariateGaussian_smul_one T μ₁ μ₁ (sq_nonneg σ)
  have hmap2 :
      (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))).map e =
        multivariateGaussian (T (μ₂ - μ₁))
          ((σ ^ 2) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) := by
    rw [he_coe]
    exact map_linearIsometryEquiv_sub_multivariateGaussian_smul_one T μ₂ μ₁ (sq_nonneg σ)
  rw [← probTvDist_map_eq_of_measurableEquiv e, hmap1, hmap2]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [← hv_coe, multivariateGaussian_smul_one_eq_map_pi 0 v,
    multivariateGaussian_smul_one_eq_map_pi (T (μ₂ - μ₁)) v,
    ← MeasurableEquiv.coe_toLp 2 (Fin (k + 1) → ℝ),
    probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))]
  let eqSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hsplit1 :
      (Measure.pi fun i : Fin (k + 1) ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin (k + 1))) i) v).map
          eqSplit =
        (gaussianReal 0 v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v) := by
    simpa [eqSplit] using (measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin (k + 1))) i) v) 0).map_eq
  have hsplit2 :
      (Measure.pi fun i : Fin (k + 1) ↦ gaussianReal ((T (μ₂ - μ₁)) i) v).map eqSplit =
        (gaussianReal ‖μ₂ - μ₁‖ v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v) := by
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ gaussianReal ((T (μ₂ - μ₁)) i) v) 0).map_eq
    have hcoord0 : (T (μ₂ - μ₁)) 0 = ‖μ₂ - μ₁‖ := by rw [hTdiff]; simp
    have hfun : (fun j : Fin k ↦ gaussianReal ((T (μ₂ - μ₁)) (Fin.succAbove 0 j)) v) =
        fun _ : Fin k ↦ gaussianReal 0 v := by
      ext j
      rw [hTdiff]
      simp
    rw [hcoord0, hfun] at hmp
    exact hmp
  rw [← probTvDist_map_eq_of_measurableEquiv eqSplit, hsplit1, hsplit2, probTvDist_prod_right,
    probTvDist_gaussianReal_same_var 0 ‖μ₂ - μ₁‖ hσ, zero_sub, abs_neg,
    abs_of_nonneg (norm_nonneg _), norm_sub_rev]

/-- Pinsker upper bound on normalized total-variation distance between isotropic multivariate
Gaussians:
`probTvDist (multivariateGaussian μ₁ ((σ^2) • 1)) (multivariateGaussian μ₂ ((σ^2) • 1)) ≤`
`‖μ₁ - μ₂‖ / (2 * σ)`. -/
theorem probTvDist_multivariateGaussian_le_div {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    probTvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤
      ‖μ₁ - μ₂‖ / (2 * σ) := by
  let S : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hfin : InformationTheory.klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) ≠ ⊤ :=
    InformationTheory.klDiv_multivariateGaussian_ne_top hS hS
  have hpinsker := InformationTheory.probTvDist_le_sqrt_half_klDiv hfin
  have hkl :
      (InformationTheory.klDiv (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S)).toReal =
        ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2) := by
    rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ hS]
    have hinv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp only [S]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul]
    have hlin : (S⁻¹.toEuclideanLin (μ₂ - μ₁)).ofLp = (σ ^ 2)⁻¹ • (μ₂ - μ₁).ofLp := by
      rw [hinv]
      simpa only [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2)
          ((σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) (μ₂ - μ₁)
    have hinner : ⟪μ₂ - μ₁, S⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ =
        (σ ^ 2)⁻¹ * ‖μ₂ - μ₁‖ ^ 2 := by
      have hvec : S⁻¹.toEuclideanLin (μ₂ - μ₁) = (σ ^ 2)⁻¹ • (μ₂ - μ₁) := by
        ext i; exact congrFun hlin i
      rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner, norm_sub_rev]
    ring
  rw [hkl] at hpinsker
  have hsq_eq : (‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2)) / 2 = (‖μ₁ - μ₂‖ / (2 * σ)) ^ 2 := by ring
  rw [hsq_eq, Real.sqrt_sq (by positivity)] at hpinsker
  exact hpinsker

/-- Birnbaum-based exponential lower bound for the standard Gaussian upper tail on `[0, ∞)`:
`(1 / 4) * Real.exp (-2 * x ^ 2) < gaussianQ x` for every `x ≥ 0`. -/
theorem quarter_mul_exp_neg_two_mul_sq_lt_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) < gaussianQ x := by
  have hsqrt_lt : √(2 * π) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hrad_le : √(x ^ 2 + 4) ≤ x + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hexp_ge : 1 + 3 * x ^ 2 / 2 ≤ Real.exp (3 * x ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (3 * x ^ 2 / 2)]
  have hquad : 1 + x ≤ (4 / 3 : ℝ) * Real.exp (3 * x ^ 2 / 2) := by
    have hpoly : 1 + x ≤ (4 / 3 : ℝ) * (1 + 3 * x ^ 2 / 2) := by
      nlinarith [sq_nonneg (x - 1 / 4)]
    linarith
  have hbound : √(x ^ 2 + 4) + x < (8 / √(2 * π)) * Real.exp (3 * x ^ 2 / 2) := by
    have hexp_pos : 0 < Real.exp (3 * x ^ 2 / 2) := Real.exp_pos _
    have h83 : (8 / 3 : ℝ) < 8 / √(2 * π) :=
      div_lt_div_of_pos_left (by norm_num) hsqrt_pos hsqrt_lt
    calc √(x ^ 2 + 4) + x
        ≤ 2 * (1 + x) := by linarith
      _ ≤ (8 / 3 : ℝ) * Real.exp (3 * x ^ 2 / 2) := by linarith
      _ < (8 / √(2 * π)) * Real.exp (3 * x ^ 2 / 2) := mul_lt_mul_of_pos_right h83 hexp_pos
  have hden_pos : 0 < √(x ^ 2 + 4) + x := by positivity
  have hpdf : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp [sub_zero, NNReal.coe_one, mul_one]
  have hle : (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) ≤
      2 * gaussianPDFReal 0 1 x / (√(x ^ 2 + 4) + x) := by
    rw [le_div_iff₀ hden_pos]
    have hmul : (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) * (√(x ^ 2 + 4) + x) ≤
        (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) * ((8 / √(2 * π)) * Real.exp (3 * x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hbound.le (by positivity)
    refine hmul.trans_eq ?_
    rw [hpdf]
    have hexp_prod : Real.exp (-2 * x ^ 2) * Real.exp (3 * x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) * ((8 / √(2 * π)) * Real.exp (3 * x ^ 2 / 2))
        = (2 * (√(2 * π))⁻¹) * (Real.exp (-2 * x ^ 2) * Real.exp (3 * x ^ 2 / 2)) := by ring
      _ = 2 * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by rw [hexp_prod]; ring
  exact hle.trans_lt (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x)

/-- Near-breakdown isotropic Gaussian separation inequality: for `η ∈ (1/4, 1/2)` and `σ > 0`,
if `‖μ₁ - μ₂‖ ^ 2 ≤ max (σ ^ 2) (2 * σ ^ 2 * log (1 / (2 * (1 - 2 * η))))`, then
`probTvDist (multivariateGaussian μ₁ ((σ^2) • 1)) (multivariateGaussian μ₂ ((σ^2) • 1)) ≤ 2 * η`. -/
theorem probTvDist_multivariateGaussian_le_two_mul_of_sq_le {n : ℕ} {η σ : ℝ}
    (hη : η ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    (hdist : ‖μ₁ - μ₂‖ ^ 2 ≤ max (σ ^ 2) (2 * σ ^ 2 * Real.log (1 / (2 * (1 - 2 * η))))) :
    probTvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) ≤
      2 * η := by
  rcases le_max_iff.mp hdist with hsmall | hlog
  · have hnorm_le : ‖μ₁ - μ₂‖ ≤ σ := by nlinarith [norm_nonneg (μ₁ - μ₂), hσ]
    have hdiv_le : ‖μ₁ - μ₂‖ / (2 * σ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc probTvDist (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
          (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        ≤ ‖μ₁ - μ₂‖ / (2 * σ) := probTvDist_multivariateGaussian_le_div μ₁ μ₂ hσ
      _ ≤ 1 / 2 := hdiv_le
      _ ≤ 2 * η := by linarith [hη.1]
  · set x : ℝ := ‖μ₁ - μ₂‖ / (2 * σ)
    have hx_nn : 0 ≤ x := by positivity
    have hη_pos : 0 < 1 - 2 * η := by linarith [hη.2]
    have hlog_le : 2 * x ^ 2 ≤ Real.log (1 / (2 * (1 - 2 * η))) := by
      have hx2 : 2 * x ^ 2 = ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2) := by dsimp only [x]; ring
      rw [hx2, div_le_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp (2 * x ^ 2) ≤ 1 / (2 * (1 - 2 * η)) :=
      (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (by positivity))
    have hexp_ge : 2 * (1 - 2 * η) ≤ Real.exp (-2 * x ^ 2) := by
      rw [show (-2 : ℝ) * x ^ 2 = -(2 * x ^ 2) by ring, Real.exp_neg]
      exact (le_inv_comm₀ (by positivity) (Real.exp_pos _)).mpr (by simpa [one_div] using hexp_le)
    have hq_ge : (1 - 2 * η) / 2 < gaussianQ x :=
      (show (1 - 2 * η) / 2 ≤ (1 / 4 : ℝ) * Real.exp (-2 * x ^ 2) by linarith).trans_lt
        (quarter_mul_exp_neg_two_mul_sq_lt_gaussianQ hx_nn)
    rw [probTvDist_multivariateGaussian_same_cov_one μ₁ μ₂ hσ]
    change 1 - 2 * gaussianQ x ≤ 2 * η
    linarith

end MultivariateGaussianTV

/-! ### Isotropic Gaussian Euclidean-norm tail bounds -/

section NormTail

/-- Exponential Euclidean-norm tail bound for an isotropic multivariate Gaussian on
`EuclideanSpace ℝ (Fin n)`: for `σ > 0` and `t ≥ 0`,
`(multivariateGaussian μ ((σ^2) • 1)).real {x | t < ‖x - μ‖} ≤`
`2 ^ n * Real.exp (-3 * (t / σ) ^ 2 / 8)`. -/
theorem measureReal_multivariateGaussian_norm_sub_gt_le {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).real
        {x | t < ‖x - μ‖} ≤
      2 ^ n * Real.exp (-3 * (t / σ) ^ 2 / 8) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  let shiftEquiv : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.subRight μ).toMeasurableEquiv
  have hshift :
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).map shiftEquiv =
        multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hcoe : (shiftEquiv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun x ↦ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) (x - μ) := rfl
    rw [hcoe]
    simpa using map_linearIsometryEquiv_sub_multivariateGaussian_smul_one
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) μ μ (sq_nonneg σ)
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        P.map (fun z : Fin n → ℝ ↦ σ • WithLp.toLp 2 z) := by
    have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v) =
        P.map (fun z i ↦ σ * z i) := by
      have hfac : gaussianReal 0 v = (gaussianReal (0 : ℝ) 1).map (σ * ·) := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        rfl
      have hsf : ∀ _ : Fin n, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (σ * ·)) := fun _ ↦ by
        rw [← hfac]; infer_instance
      simp only [P, hfac]
      exact (Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ).aemeasurable).symm
    have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    have hmul : Measurable (fun (z : Fin n → ℝ) i ↦ σ * z i) :=
      Measurable.of_eval fun i ↦ (measurable_const_mul σ).comp (measurable_pi_apply i)
    rw [← hv_coe, multivariateGaussian_smul_one_eq_map_pi 0 v]
    simp only [PiLp.zero_apply]
    rw [hpi, Measure.map_map htoLp hmul]
    have heq : (WithLp.toLp 2 ∘ fun (z : Fin n → ℝ) i ↦ σ * z i) =
        fun z ↦ σ • WithLp.toLp 2 z := by
      ext z i; simp
    rw [heq]
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | t < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hball :
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).real
          {x | t < ‖x - μ‖} =
        P.real {z : Fin n → ℝ | t < ‖σ • WithLp.toLp 2 z‖} := by
    have hpre : shiftEquiv ⁻¹' {x : EuclideanSpace ℝ (Fin n) | t < ‖x‖} =
        {x : EuclideanSpace ℝ (Fin n) | t < ‖x - μ‖} := rfl
    rw [← hpre, ← map_measureReal_apply shiftEquiv.measurable hset, hshift, hscale,
      map_measureReal_apply (by fun_prop) hset]
    rfl
  rw [hball]
  have hsub : {z : Fin n → ℝ | t < ‖σ • WithLp.toLp 2 z‖} ⊆
      {z : Fin n → ℝ | (t / σ) ^ 2 ≤ ∑ i : Fin n, (1 : ℝ) * z i ^ 2} := by
    intro z hz
    simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hσ.le, one_mul] at hz ⊢
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact (pow_lt_pow_left₀ ((div_lt_iff₀ hσ).mpr (by linarith)) (by positivity)
      (by norm_num)).le
  have hint : Integrable (fun z : Fin n → ℝ ↦
      Real.exp ((3 / 8 : ℝ) * ∑ i : Fin n, (1 : ℝ) * z i ^ 2)) P := by
    change (3 / 8 : ℝ) ∈ integrableExpSet (fun z : Fin n → ℝ ↦ ∑ i : Fin n, (1 : ℝ) * z i ^ 2) P
    rw [TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
    intro _; norm_num
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P)
    (X := fun z : Fin n → ℝ ↦ ∑ i : Fin n, (1 : ℝ) * z i ^ 2)
    ((t / σ) ^ 2) (by norm_num) hint
  have hmgf : mgf (fun z : Fin n → ℝ ↦ ∑ i : Fin n, (1 : ℝ) * z i ^ 2) P (3 / 8) = 2 ^ n := by
    rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (fun _ ↦ by norm_num)]
    have hbase : (1 - 2 * (3 / 8 : ℝ)) ^ (-1 / 2 : ℝ) = 2 := by
      have h1 : (1 - 2 * (3 / 8 : ℝ) : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp [hbase]
  rw [hmgf] at hmarkov
  refine (measureReal_mono hsub).trans (hmarkov.trans_eq ?_)
  rw [mul_comm]; congr 2; ring

/-- Simplified single-exponential Euclidean-norm tail bound when `8 * n * σ ^ 2 * log 5 ≤ t ^ 2`:
`(multivariateGaussian μ ((σ^2) • 1)).real {x | t < ‖x - μ‖} ≤ Real.exp (-(t / σ) ^ 2 / 4)`. -/
theorem measureReal_multivariateGaussian_norm_sub_gt_le_exp {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t)
    (htn : 8 * (n : ℝ) * σ ^ 2 * Real.log 5 ≤ t ^ 2) :
    (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).real
        {x | t < ‖x - μ‖} ≤
      Real.exp (-(t / σ) ^ 2 / 4) := by
  have hlog25 : Real.log 2 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
  have hmul : 8 * (n : ℝ) * σ ^ 2 * Real.log 2 ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_left hlog25 (by positivity)).trans htn
  have hnlog : (n : ℝ) * Real.log 2 ≤ (t / σ) ^ 2 / 8 := by
    rw [div_pow, div_div, le_div_iff₀ (by positivity)]
    linarith
  have h2pow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine (measureReal_multivariateGaussian_norm_sub_gt_le μ hσ ht).trans ?_
  rw [h2pow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end NormTail

/-! ### Constructive accept-reject maximal coupling kernel -/

section AcceptRejectCoupling

private lemma measurable_acceptRejectCouplingFun {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q) :
    let m : E → ℝ := fun x ↦ min (p x) (q x)
    let δ : ℝ := ∫ x, q x - m x ∂lam
    let ν : Measure E := lam.withDensity fun x ↦ ENNReal.ofReal ((q x - m x) / δ)
    let α : E → ℝ := fun x ↦ min 1 (max 0 (m x / p x))
    Measurable fun x ↦ ENNReal.ofReal (α x) • Measure.dirac x + ENNReal.ofReal (1 - α x) • ν := by
  intro m δ ν α
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hα_meas : Measurable α := measurable_const.min (measurable_const.max ((hp.min hq).div hp))
  have hdirac : Measurable fun x : E ↦ Measure.dirac x s :=
    (Kernel.id : Kernel E E).measurable_coe hs
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  exact ((hα_meas.ennreal_ofReal).mul hdirac).add
    (((measurable_const.sub hα_meas).ennreal_ofReal).mul measurable_const)

/-- Constructive accept-reject maximal coupling kernel `K : Kernel E E` between two measures with
densities `p` and `q` with respect to a reference measure `lam`. When `∫ (q - min p q) ∂lam = 0`,
it returns `Kernel.id`; otherwise it accepts `x` with probability
`min 1 (max 0 (min (p x) (q x) / p x))` and otherwise resamples from the normalized residual
density `(q - min p q) / δ`. -/
noncomputable def acceptRejectCouplingKernel {E : Type*} [MeasurableSpace E]
    (lam : Measure E) (p q : E → ℝ) (hp : Measurable p) (hq : Measurable q) :
    Kernel E E :=
  let m : E → ℝ := fun x ↦ min (p x) (q x)
  let δ : ℝ := ∫ x, q x - m x ∂lam
  if δ = 0 then Kernel.id
  else
    let ν : Measure E := lam.withDensity fun x ↦ ENNReal.ofReal ((q x - m x) / δ)
    let α : E → ℝ := fun x ↦ min 1 (max 0 (m x / p x))
    ⟨fun x ↦ ENNReal.ofReal (α x) • Measure.dirac x + ENNReal.ofReal (1 - α x) • ν,
      measurable_acceptRejectCouplingFun lam hp hq⟩

/-- Definitional pointwise evaluation of `acceptRejectCouplingKernel`. -/
theorem acceptRejectCouplingKernel_def {E : Type*} [MeasurableSpace E]
    (lam : Measure E) (p q : E → ℝ) (hp : Measurable p) (hq : Measurable q) (x : E) :
    acceptRejectCouplingKernel lam p q hp hq x =
      let m : E → ℝ := fun y ↦ min (p y) (q y)
      let δ : ℝ := ∫ y, q y - m y ∂lam
      if δ = 0 then Measure.dirac x
      else
        let ν : Measure E := lam.withDensity fun y ↦ ENNReal.ofReal ((q y - m y) / δ)
        let α : E → ℝ := fun y ↦ min 1 (max 0 (m y / p y))
        ENNReal.ofReal (α x) • Measure.dirac x + ENNReal.ofReal (1 - α x) • ν := by
  dsimp only [acceptRejectCouplingKernel]
  split_ifs <;> rfl

/-- Evaluation of `acceptRejectCouplingKernel` in the zero-residual case
`∫ (q - min p q) ∂lam = 0`. -/
theorem acceptRejectCouplingKernel_eq_id_of_eq_zero {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hδ : ∫ x, q x - min (p x) (q x) ∂lam = 0) :
    acceptRejectCouplingKernel lam p q hp hq = Kernel.id := by
  ext x
  rw [acceptRejectCouplingKernel_def, ite_eq_left hδ]
  rfl

/-- Coupling identical densities via `acceptRejectCouplingKernel` produces the identity kernel. -/
@[simp, grind =]
theorem acceptRejectCouplingKernel_self {E : Type*} [MeasurableSpace E]
    (lam : Measure E) (p : E → ℝ) (hp : Measurable p) :
    acceptRejectCouplingKernel lam p p hp hp = Kernel.id :=
  acceptRejectCouplingKernel_eq_id_of_eq_zero lam hp hp (by simp)

/-- Evaluation of `acceptRejectCouplingKernel` in the positive-residual case `δ ≠ 0`. -/
theorem acceptRejectCouplingKernel_apply_of_ne_zero {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hδ : ∫ x, q x - min (p x) (q x) ∂lam ≠ 0) (x : E) :
    acceptRejectCouplingKernel lam p q hp hq x =
      ENNReal.ofReal (min 1 (max 0 (min (p x) (q x) / p x))) • Measure.dirac x +
        ENNReal.ofReal (1 - min 1 (max 0 (min (p x) (q x) / p x))) •
          lam.withDensity
            (fun y ↦ ENNReal.ofReal ((q y - min (p y) (q y)) / ∫ z, q z - min (p z) (q z) ∂lam)) :=
  (acceptRejectCouplingKernel_def lam p q hp hq x).trans (ite_eq_right hδ)

private lemma integrable_of_withDensity_isProbabilityMeasure {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {f : E → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {P : Measure E} [IsProbabilityMeasure P]
    (hP : P = lam.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable f lam ∧ ∫ x, f x ∂lam = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂lam = 1 := by
    have hu : P univ = 1 := measure_univ
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu
  have hen : ∫⁻ x, ‖f x‖ₑ ∂lam < ⊤ := by
    have hcongr : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]
    rw [hcongr, hlint]; exact ENNReal.one_lt_top
  have hf_int : Integrable f lam := ⟨hf_meas.aestronglyMeasurable, hen⟩
  have hof : ENNReal.ofReal (∫ x, f x ∂lam) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hlint,
      ENNReal.ofReal_one]
  exact ⟨hf_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) zero_le_one).mp hof⟩

private lemma acceptRejectCouplingKernel_aux_props {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = lam.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = lam.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    let m : E → ℝ := fun x ↦ min (p x) (q x)
    let δ : ℝ := ∫ x, q x - m x ∂lam
    Integrable p lam ∧ Integrable q lam ∧ (∫ x, p x ∂lam = 1) ∧ (∫ x, q x ∂lam = 1) ∧
      Integrable m lam ∧ (0 ≤ δ) ∧ (δ = probTvDist P Q) ∧
      (∫ x, p x - m x ∂lam = δ) := by
  intro m δ
  obtain ⟨hp_int, hp1⟩ := integrable_of_withDensity_isProbabilityMeasure lam hp hp_nn hP
  obtain ⟨hq_int, hq1⟩ := integrable_of_withDensity_isProbabilityMeasure lam hq hq_nn hQ
  have hm_int : Integrable m lam := hp_int.inf hq_int
  have hδ_nn : 0 ≤ δ := integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_right _ _)
  have htv_eq : δ = probTvDist P Q := by
    have hpw : (fun x ↦ q x - m x) = fun x ↦ max (q x - p x) 0 := by
      ext x; rcases le_total (p x) (q x) with h | h
      · rw [show m x = p x from min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [show m x = q x from min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    rw [probTvDist_comm, hP, hQ,
      probTvDist_withDensity_eq_integral_posPart lam hq hp hq_nn hp_nn hq_int hp_int hq1 hp1]
    dsimp only [δ]; rw [hpw]
  have hp_sub : ∫ x, p x - m x ∂lam = δ := by
    rw [integral_sub hp_int hm_int, hp1]
    dsimp only [δ]; rw [integral_sub hq_int hm_int, hq1]
  exact ⟨hp_int, hq_int, hp1, hq1, hm_int, hδ_nn, htv_eq, hp_sub⟩

private lemma alpha_props {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let α := min 1 (max 0 (min a b / a))
    0 ≤ α ∧ α ≤ 1 ∧ a * α = min a b ∧ a * (1 - α) = a - min a b := by
  intro α
  have h0 : 0 ≤ α := le_min zero_le_one (le_max_left 0 _)
  have h1 : α ≤ 1 := min_le_left 1 _
  have hm_nn : 0 ≤ min a b := le_min ha hb
  have hm_le : min a b ≤ a := min_le_left a b
  have hmul : a * α = min a b := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [le_antisymm hm_le hm_nn]
    · have hdiv_nn : 0 ≤ min a b / a := div_nonneg hm_nn ha_pos.le
      have hdiv_le : min a b / a ≤ 1 := (div_le_one ha_pos).mpr hm_le
      have hα_eq : α = min a b / a := by
        dsimp only [α]; rw [max_eq_right hdiv_nn, min_eq_right hdiv_le]
      rw [hα_eq, mul_div_cancel₀ _ ha_pos.ne']
  exact ⟨h0, h1, hmul, by linarith⟩

private lemma isProbabilityMeasure_residualMeasure {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ}
    (hq_int : Integrable q lam) (hm_int : Integrable (fun x ↦ min (p x) (q x)) lam)
    (hδ_pos : 0 < ∫ x, q x - min (p x) (q x) ∂lam) :
    IsProbabilityMeasure (lam.withDensity fun x ↦
      ENNReal.ofReal ((q x - min (p x) (q x)) / ∫ z, q z - min (p z) (q z) ∂lam)) := by
  refine ⟨?_⟩
  set δ : ℝ := ∫ x, q x - min (p x) (q x) ∂lam
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hq_sub_int : Integrable (fun x ↦ (q x - min (p x) (q x)) / δ) lam :=
    (hq_int.sub hm_int).div_const δ
  have hnn : ∀ x, 0 ≤ (q x - min (p x) (q x)) / δ :=
    fun x ↦ div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hδ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hq_sub_int (Eventually.of_forall hnn),
    integral_div, show ∫ x, q x - min (p x) (q x) ∂lam = δ from rfl, div_self hδ_pos.ne',
    ENNReal.ofReal_one]

/-- When `P = lam.withDensity (ENNReal.ofReal ∘ p)` and `Q = lam.withDensity (ENNReal.ofReal ∘ q)`
are probability measures with measurable nonnegative densities `p, q : E → ℝ`,
`acceptRejectCouplingKernel lam p q hp hq` is a Markov kernel. -/
theorem isMarkovKernel_acceptRejectCouplingKernel {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = lam.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = lam.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    IsMarkovKernel (acceptRejectCouplingKernel lam p q hp hq) := by
  set δ : ℝ := ∫ x, q x - min (p x) (q x) ∂lam
  obtain ⟨_, hq_int, _, _, hm_int, hδ_nn, _, _⟩ :=
    acceptRejectCouplingKernel_aux_props lam hp hq hp_nn hq_nn hP hQ
  by_cases hδ : δ = 0
  · rw [acceptRejectCouplingKernel_eq_id_of_eq_zero lam hp hq hδ]
    infer_instance
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ)
  have hν_prob := isProbabilityMeasure_residualMeasure lam hq_int hm_int hδ_pos
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [acceptRejectCouplingKernel_apply_of_ne_zero lam hp hq hδ x,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, mul_one, measure_univ, mul_one]
  obtain ⟨hα0, hα1, _, _⟩ := alpha_props (hp_nn x) (hq_nn x)
  rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]

/-- Pushing forward `P` through `acceptRejectCouplingKernel lam p q hp hq` yields `Q`. -/
theorem acceptRejectCouplingKernel_comp_eq {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = lam.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = lam.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    acceptRejectCouplingKernel lam p q hp hq ∘ₘ P = Q := by
  set m : E → ℝ := fun x ↦ min (p x) (q x)
  set δ : ℝ := ∫ x, q x - m x ∂lam
  obtain ⟨hp_int, _, _, _, hm_int, hδ_nn, htv, hp_sub⟩ :=
    acceptRejectCouplingKernel_aux_props lam hp hq hp_nn hq_nn hP hQ
  by_cases hδ : δ = 0
  · have hPQ : P = Q := tvDist_eq_zero_iff.mp (by rw [probTvDist_def] at htv; linarith [htv, hδ])
    rw [acceptRejectCouplingKernel_eq_id_of_eq_zero lam hp hq hδ]
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable, ← hPQ]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one hs
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ)
  let ν : Measure E := lam.withDensity fun x ↦ ENNReal.ofReal ((q x - m x) / δ)
  have hm_meas : Measurable m := hp.min hq
  ext A hA
  rw [Measure.bind_apply hA (acceptRejectCouplingKernel lam p q hp hq).aemeasurable]
  have hK_meas : Measurable fun x ↦ acceptRejectCouplingKernel lam p q hp hq x A :=
    (acceptRejectCouplingKernel lam p q hp hq).measurable_coe hA
  conv_lhs => rw [hP]
  rw [lintegral_withDensity_eq_lintegral_mul lam hp.ennreal_ofReal hK_meas]
  have hpt : ∀ x : E,
      ENNReal.ofReal (p x) * acceptRejectCouplingKernel lam p q hp hq x A =
        A.indicator (fun y ↦ ENNReal.ofReal (m y)) x + ENNReal.ofReal (p x - m x) * ν A := by
    intro x
    obtain ⟨_, _, hmul, hsub⟩ := alpha_props (hp_nn x) (hq_nn x)
    rw [acceptRejectCouplingKernel_apply_of_ne_zero lam hp hq hδ x,
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (hp_nn x), ← ENNReal.ofReal_mul (hp_nn x), hmul, hsub]
    congr 1
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  dsimp only [Pi.mul_apply]
  rw [lintegral_congr_ae (Eventually.of_forall hpt)]
  have h1_meas : Measurable (A.indicator fun y ↦ ENNReal.ofReal (m y)) :=
    (hm_meas.ennreal_ofReal).indicator hA
  have hsub_int : Integrable (fun x ↦ p x - m x) lam := hp_int.sub hm_int
  have hsub_meas : Measurable (fun x ↦ ENNReal.ofReal (p x - m x)) :=
    (hp.sub hm_meas).ennreal_ofReal
  rw [lintegral_add_left h1_meas, lintegral_indicator hA, lintegral_mul_const (ν A) hsub_meas]
  have hp_sub_l : ∫⁻ x, ENNReal.ofReal (p x - m x) ∂lam = ENNReal.ofReal δ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (Eventually.of_forall fun x ↦ sub_nonneg.mpr (min_le_left _ _)), hp_sub]
  have hνA : ENNReal.ofReal δ * ν A = ∫⁻ x in A, ENNReal.ofReal (q x - m x) ∂lam := by
    rw [withDensity_apply _ hA]
    have hprod : (fun x ↦ ENNReal.ofReal δ * ENNReal.ofReal ((q x - m x) / δ)) =
        fun x ↦ ENNReal.ofReal (q x - m x) := by
      ext x; rw [← ENNReal.ofReal_mul hδ_pos.le, mul_div_cancel₀ _ hδ_pos.ne']
    have hq_meas' : Measurable fun x ↦ ENNReal.ofReal ((q x - m x) / δ) :=
      ((hq.sub hm_meas).div_const δ).ennreal_ofReal
    rw [← lintegral_const_mul (ENNReal.ofReal δ) hq_meas']
    simp_rw [hprod]
  rw [hp_sub_l, hνA, ← lintegral_add_left hm_meas.ennreal_ofReal, hQ, withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  have hm_nn : 0 ≤ m x := le_min (hp_nn x) (hq_nn x)
  rw [← ENNReal.ofReal_add hm_nn (sub_nonneg.mpr (min_le_right _ _)), add_sub_cancel]

/-- Exact maximal-coupling disagreement probability of `acceptRejectCouplingKernel`:
on any measurable space with measurable diagonal (`[MeasurableEq E]`, e.g. any second-countable
T2 Borel space),
`(P ⊗ₘ acceptRejectCouplingKernel lam p q hp hq).real {z | z.1 ≠ z.2} = probTvDist P Q`. -/
theorem compProd_acceptRejectCouplingKernel_real_ne_eq_probTvDist {E : Type*} [MeasurableSpace E]
    [MeasurableEq E] (lam : Measure E) {p q : E → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = lam.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = lam.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    (P ⊗ₘ acceptRejectCouplingKernel lam p q hp hq).real {z : E × E | z.1 ≠ z.2} =
      probTvDist P Q := by
  let K := acceptRejectCouplingKernel lam p q hp hq
  have hmarkov : IsMarkovKernel K :=
    isMarkovKernel_acceptRejectCouplingKernel lam hp hq hp_nn hq_nn hP hQ
  let m : E → ℝ := fun x ↦ min (p x) (q x)
  set δ : ℝ := ∫ x, q x - m x ∂lam
  obtain ⟨hp_int, hq_int, _, _, hm_int, hδ_nn, htv, hp_sub⟩ :=
    acceptRejectCouplingKernel_aux_props lam hp hq hp_nn hq_nn hP hQ
  have hmeas_ne : MeasurableSet {z : E × E | z.1 ≠ z.2} := measurableSet_diagonal.compl
  by_cases hδ : δ = 0
  · have htv0 : probTvDist P Q = 0 := htv.symm.trans hδ
    have hK_id : K = Kernel.id := acceptRejectCouplingKernel_eq_id_of_eq_zero lam hp hq hδ
    have hzero : (P ⊗ₘ K) {z : E × E | z.1 ≠ z.2} = 0 := by
      rw [hK_id, Measure.compProd_id, Measure.map_apply (measurable_id.prod measurable_id) hmeas_ne]
      have hempty : Function.diag ⁻¹' {z : E × E | z.1 ≠ z.2} = (∅ : Set E) := by ext x; simp
      rw [hempty, measure_empty]
    rw [measureReal_def, hzero, ENNReal.toReal_zero, htv0]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ)
  let ν : Measure E := lam.withDensity fun x ↦ ENNReal.ofReal ((q x - m x) / δ)
  have hν_prob := isProbabilityMeasure_residualMeasure lam hq_int hm_int hδ_pos
  have hcomp_val : (P ⊗ₘ K) {z : E × E | z.1 ≠ z.2} = ENNReal.ofReal δ := by
    rw [Measure.compProd_apply hmeas_ne]
    conv_lhs => rw [hP]
    have hsect : ∀ x : E, Prod.mk x ⁻¹' {z : E × E | z.1 ≠ z.2} = ({x} : Set E)ᶜ := fun x ↦ by
      ext y; simp [eq_comm]
    simp_rw [hsect]
    have hK_meas : Measurable fun x ↦ K x {x}ᶜ := by
      simpa only [hsect] using Kernel.measurable_kernel_prodMk_left (κ := K) hmeas_ne
    rw [lintegral_withDensity_eq_lintegral_mul lam hp.ennreal_ofReal hK_meas]
    have hpt : ∀ x : E, ENNReal.ofReal (p x) * K x {x}ᶜ = ENNReal.ofReal (p x - m x) := by
      intro x
      obtain ⟨_, _, _, hsub⟩ := alpha_props (hp_nn x) (hq_nn x)
      have hKx := acceptRejectCouplingKernel_apply_of_ne_zero lam hp hq hδ x
      change ENNReal.ofReal (p x) * ((acceptRejectCouplingKernel lam p q hp hq x) {x}ᶜ) = _
      rw [hKx, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x).compl,
        Set.indicator_of_notMem (by simp : x ∉ ({x} : Set E)ᶜ), mul_zero, zero_add]
      rcases le_total (p x) (q x) with hpq | hqp
      · have hm_eq : m x = p x := min_eq_left hpq
        have hsub0 : p x - m x = 0 := by rw [hm_eq, sub_self]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hp_nn x), hsub, hsub0, ENNReal.ofReal_zero,
          zero_mul]
      · have hm_eq : m x = q x := min_eq_right hqp
        have hνx : ν {x} = 0 := by
          rw [withDensity_apply _ (measurableSet_singleton x)]
          have h0 : ∫⁻ y in ({x} : Set E),
              ENNReal.ofReal ((q y - m y) / δ) ∂lam = ∫⁻ _ in ({x} : Set E), 0 ∂lam := by
            refine setLIntegral_congr_fun (measurableSet_singleton x) fun y hy ↦ ?_
            rw [mem_singleton_iff.mp hy, hm_eq, sub_self, zero_div, ENNReal.ofReal_zero]
          rw [h0, lintegral_zero]
        have hνc : ν {x}ᶜ = 1 := by
          rw [measure_compl (measurableSet_singleton x) (measure_ne_top ν _), measure_univ, hνx,
            tsub_zero]
        change ENNReal.ofReal (p x) *
            (ENNReal.ofReal (1 - min 1 (max 0 (min (p x) (q x) / p x))) * ν {x}ᶜ) =
          ENNReal.ofReal (p x - m x)
        rw [hνc, mul_one, ← ENNReal.ofReal_mul (hp_nn x), hsub]
    dsimp only [Pi.mul_apply]
    rw [lintegral_congr_ae (Eventually.of_forall hpt)]
    have hsub_int : Integrable (fun x ↦ p x - m x) lam := hp_int.sub hm_int
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (Eventually.of_forall fun x ↦ sub_nonneg.mpr (min_le_left _ _)), hp_sub]
  rw [measureReal_def, hcomp_val, ENNReal.toReal_ofReal hδ_nn, htv]

/-- A balanced two-component mixture `(2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁` of probability
measures is a probability measure. -/
theorem isProbabilityMeasure_half_smul_add {E : Type*} [MeasurableSpace E]
    (P₀ P₁ : Measure E) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁) := by
  refine ⟨?_⟩
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ,
    ← add_smul]
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  rw [hhalf, one_smul]

/-- Density representation of a balanced mixture `(2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁`:
if `P₀, P₁` have nonnegative measurable densities `p₀, p₁` wrt `lam`, then the mixture has
nonnegative measurable density `x ↦ 2⁻¹ * p₀ x + 2⁻¹ * p₁ x`. -/
theorem half_smul_withDensity_add_eq_withDensity {E : Type*} [MeasurableSpace E]
    (lam : Measure E) {p₀ p₁ : E → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁)
    (hp₀_nn : ∀ x, 0 ≤ p₀ x) (hp₁_nn : ∀ x, 0 ≤ p₁ x) :
    (2⁻¹ : ℝ≥0) • (lam.withDensity fun x ↦ ENNReal.ofReal (p₀ x)) +
        (2⁻¹ : ℝ≥0) • (lam.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) =
      lam.withDensity fun x ↦ ENNReal.ofReal ((2⁻¹ : ℝ) * p₀ x + (2⁻¹ : ℝ) * p₁ x) := by
  have hc0 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [ENNReal.smul_def, ENNReal.smul_def,
    ← withDensity_smul _ hp₀.ennreal_ofReal, ← withDensity_smul _ hp₁.ennreal_ofReal,
    ← withDensity_add_left (hp₀.ennreal_ofReal.const_smul _)]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hp₀_nn x))
      (mul_nonneg (by norm_num) (hp₁_nn x))]

/-- Specialization of `acceptRejectCouplingKernel` to two isotropic multivariate Gaussians on
`EuclideanSpace ℝ (Fin n)` with common standard deviation `σ > 0`. -/
theorem acceptRejectCouplingKernel_multivariateGaussian_same_cov_one {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    let S : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let P := multivariateGaussian μ₁ S
    let Q := multivariateGaussian μ₂ S
    let p := TauCeti.Probability.multivariateGaussianPDFReal μ₁ S
    let q := TauCeti.Probability.multivariateGaussianPDFReal μ₂ S
    let K := acceptRejectCouplingKernel volume p q
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₁ S)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₂ S)
    IsMarkovKernel K ∧ K ∘ₘ P = Q ∧
      (P ⊗ₘ K).real {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 ≠ z.2} =
        1 - 2 * gaussianQ (‖μ₁ - μ₂‖ / (2 * σ)) := by
  intro S P Q p q K
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hP : P = volume.withDensity fun x ↦ ENNReal.ofReal (p x) := by
    simpa only [P, p, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₁
  have hQ : Q = volume.withDensity fun x ↦ ENNReal.ofReal (q x) := by
    simpa only [Q, q, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₂
  have hp_nn : ∀ x, 0 ≤ p x :=
    fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ₁ x).le
  have hq_nn : ∀ x, 0 ≤ q x :=
    fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ₂ x).le
  refine ⟨isMarkovKernel_acceptRejectCouplingKernel volume _ _ hp_nn hq_nn hP hQ,
    acceptRejectCouplingKernel_comp_eq volume _ _ hp_nn hq_nn hP hQ, ?_⟩
  rw [compProd_acceptRejectCouplingKernel_real_ne_eq_probTvDist volume _ _ hp_nn hq_nn hP hQ]
  exact probTvDist_multivariateGaussian_same_cov_one μ₁ μ₂ hσ

/-- Specialization of `acceptRejectCouplingKernel` coupling an isotropic multivariate Gaussian
`multivariateGaussian μ (σ ^ 2 • 1)` to a symmetric two-component mixture
`(2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁` of probability measures having nonnegative measurable
densities `p₀, p₁` with respect to Lebesgue measure. -/
theorem acceptRejectCouplingKernel_multivariateGaussian_half_mixture {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    {P₀ P₁ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁)
    (hp₀_nn : ∀ x, 0 ≤ p₀ x) (hp₁_nn : ∀ x, 0 ≤ p₁ x)
    (hP₀ : P₀ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hP₁ : P₁ = volume.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) :
    let S : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let P := multivariateGaussian μ S
    let Q := (2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁
    let p := TauCeti.Probability.multivariateGaussianPDFReal μ S
    let q := fun x ↦ (2⁻¹ : ℝ) * p₀ x + (2⁻¹ : ℝ) * p₁ x
    let K := acceptRejectCouplingKernel volume p q
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S)
      ((measurable_const.mul hp₀).add (measurable_const.mul hp₁))
    IsProbabilityMeasure Q ∧ IsMarkovKernel K ∧ K ∘ₘ P = Q ∧
      (P ⊗ₘ K).real {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 ≠ z.2} =
        probTvDist P Q := by
  intro S P Q p q K
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hP : P = volume.withDensity fun x ↦ ENNReal.ofReal (p x) := by
    simpa only [P, p, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_half_smul_add P₀ P₁
  have hQ : Q = volume.withDensity fun x ↦ ENNReal.ofReal (q x) := by
    dsimp only [Q, q]; rw [hP₀, hP₁]
    exact half_smul_withDensity_add_eq_withDensity volume hp₀ hp₁ hp₀_nn hp₁_nn
  have hp_nn : ∀ x, 0 ≤ p x :=
    fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ x).le
  have hq_nn : ∀ x, 0 ≤ q x :=
    fun x ↦ add_nonneg (mul_nonneg (by norm_num) (hp₀_nn x)) (mul_nonneg (by norm_num) (hp₁_nn x))
  exact ⟨hQ_prob, isMarkovKernel_acceptRejectCouplingKernel volume _ _ hp_nn hq_nn hP hQ,
    acceptRejectCouplingKernel_comp_eq volume _ _ hp_nn hq_nn hP hQ,
    compProd_acceptRejectCouplingKernel_real_ne_eq_probTvDist volume _ _ hp_nn hq_nn hP hQ⟩

end AcceptRejectCoupling

/-! ### Concrete positive and negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma diag_measure_prod_eq_zero_of_ac {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    (P Q lam : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : Q ≪ lam) [NullSingletonClass lam] :
    (P.prod Q).real {z : E × E | z.1 ≠ z.2} = 1 := by
  have hdiag : (P.prod Q) (diagonal E) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have h0 : ∀ x : E, Q (Prod.mk x ⁻¹' diagonal E) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [eq_comm]
      rw [hpre]
      exact hQ (measure_singleton x)
    simp [h0]
  have hcompl : {z : E × E | z.1 ≠ z.2} = (diagonal E)ᶜ := rfl
  rw [hcompl, measureReal_def, measure_compl measurableSet_diagonal (measure_ne_top _ _),
    hdiag, tsub_zero, measure_univ, ENNReal.toReal_one]

/-- Positive witness on `ℝ`:
`probTvDist (gaussianReal 0 1) (gaussianReal 2 1) = 1 - 2 * gaussianQ 1`,
lies strictly in `(0, 1)`, and `probTvDist (gaussianReal 0 1) (gaussianReal 1 1) ≤ 3 / 4`. -/
private theorem exists_gaussianReal_tv_separation_witness :
    probTvDist (gaussianReal 0 1) (gaussianReal 2 1) = 1 - 2 * gaussianQ 1 ∧
      0 < probTvDist (gaussianReal 0 1) (gaussianReal 2 1) ∧
      probTvDist (gaussianReal 0 1) (gaussianReal 2 1) < 1 ∧
      probTvDist (gaussianReal 0 1) (gaussianReal 1 1) ≤ 3 / 4 := by
  have h1 : (⟨1, zero_le_one⟩ : ℝ≥0) = 1 := rfl
  have htv2 : probTvDist (gaussianReal 0 1) (gaussianReal 2 1) = 1 - 2 * gaussianQ 1 := by
    have h := probTvDist_gaussianReal_same_var 0 2 zero_lt_one
    simp only [one_pow] at h
    rwa [h1, show |0 - (2 : ℝ)| / (2 * 1) = 1 by norm_num] at h
  have hq1_lt : gaussianQ 1 < 1 / 2 := by
    rw [← gaussianQ_zero]; exact strictAnti_gaussianQ zero_lt_one
  have hq1_pos : 0 < gaussianQ 1 := gaussianQ_pos 1
  have htv1_eq : probTvDist (gaussianReal 0 1) (gaussianReal 1 1) =
      1 - 2 * gaussianQ (1 / 2) := by
    have h := probTvDist_gaussianReal_same_var 0 1 zero_lt_one
    simp only [one_pow] at h
    rwa [h1, show |0 - (1 : ℝ)| / (2 * 1) = 1 / 2 by norm_num] at h
  have htv1 : probTvDist (gaussianReal 0 1) (gaussianReal 1 1) ≤ 3 / 4 := by
    rw [htv1_eq]
    have hq_half : 1 / 8 < gaussianQ (1 / 2) := by
      have hq := quarter_mul_exp_neg_two_mul_sq_lt_gaussianQ (x := 1 / 2) (by norm_num)
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-2 * (1 / 2 : ℝ) ^ 2) := by
        rw [show -2 * (1 / 2 : ℝ) ^ 2 = -1 / 2 by norm_num]
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      linarith
    linarith
  exact ⟨htv2, by linarith, by linarith, htv1⟩

/-- Negative sharpness witness on `ℝ`: the equal-variance TV formula fails when variances differ
(`gaussianReal 0 1` vs `gaussianReal 0 4` have equal means, so the naive formula evaluates to `0`,
while `probTvDist ≠ 0`). -/
theorem exists_not_probTvDist_gaussianReal_same_var_of_ne_var :
    probTvDist (gaussianReal 0 1) (gaussianReal 0 4) ≠
      1 - 2 * gaussianQ (|0 - 0| / (2 * 1)) := by
  intro heq
  simp only [sub_self, abs_zero, zero_div, gaussianQ_zero, mul_one_div] at heq
  have htv0 : tvDist (gaussianReal 0 1) (gaussianReal 0 4) = 0 := by
    rw [probTvDist_def] at heq; linarith
  have hvar := (gaussianReal_ext_iff.mp (tvDist_eq_zero_iff.mp htv0)).2
  norm_num at hvar

/-- Negative witness on `ℝ`: the independent coupling `P.prod P` of `P = gaussianReal 0 1` with
itself has disagreement probability `1`, strictly exceeding `probTvDist P P = 0` achieved by
`acceptRejectCouplingKernel`. -/
theorem exists_not_maximal_prod_coupling_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1
    let K := acceptRejectCouplingKernel volume (gaussianPDFReal 0 1) (gaussianPDFReal 0 1)
      (measurable_gaussianPDFReal 0 1) (measurable_gaussianPDFReal 0 1)
    (P.prod P).real {z : ℝ × ℝ | z.1 ≠ z.2} = 1 ∧
      (P ⊗ₘ K).real {z : ℝ × ℝ | z.1 ≠ z.2} = 0 ∧
      (P.prod P).real {z : ℝ × ℝ | z.1 ≠ z.2} ≠ probTvDist P P := by
  intro P K
  have hP : P = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    dsimp only [P]; rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hnn : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hprod : (P.prod P).real {z : ℝ × ℝ | z.1 ≠ z.2} = 1 :=
    diag_measure_prod_eq_zero_of_ac P P volume (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hK : (P ⊗ₘ K).real {z : ℝ × ℝ | z.1 ≠ z.2} = 0 := by
    rw [compProd_acceptRejectCouplingKernel_real_ne_eq_probTvDist volume _ _ hnn hnn hP hP,
      probTvDist_self]
  exact ⟨hprod, hK, by rw [probTvDist_self, hprod]; norm_num⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: exact separation, norm-tail concentration, and
explicit `acceptRejectCouplingKernel` coupling `N(0, I₂)` to the symmetric mixture
`2⁻¹ • N(0, I₂) + 2⁻¹ • N(e₁, I₂)`. -/
private theorem exists_multivariateGaussian_tv_separation_witness :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₀ 1
    let P₁ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₁ 1
    let Q : Measure (EuclideanSpace ℝ (Fin 2)) := (2⁻¹ : ℝ≥0) • P₀ + (2⁻¹ : ℝ≥0) • P₁
    probTvDist P₀ P₁ = 1 - 2 * gaussianQ (1 / 2) ∧
      probTvDist P₀ P₁ ≤ 1 / 2 ∧
      P₀.real {x | 6 < ‖x - μ₀‖} ≤ Real.exp (-9) ∧
      ∃ K : Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        IsMarkovKernel K ∧ K ∘ₘ P₀ = Q ∧
          (P₀ ⊗ₘ K).real {z | z.1 ≠ z.2} = probTvDist P₀ Q := by
  intro μ₀ μ₁ P₀ P₁ Q
  have hnorm : ‖μ₀ - μ₁‖ = 1 := by
    rw [norm_sub_rev, show μ₁ - μ₀ = EuclideanSpace.single 0 (1 : ℝ) by simp [μ₀, μ₁],
      PiLp.norm_single]
    norm_num
  have htv : probTvDist P₀ P₁ = 1 - 2 * gaussianQ (1 / 2) := by
    simpa [one_pow, one_smul, hnorm] using
      probTvDist_multivariateGaussian_same_cov_one μ₀ μ₁ zero_lt_one
  have hdiv : probTvDist P₀ P₁ ≤ 1 / 2 := by
    simpa [one_pow, one_smul, hnorm] using probTvDist_multivariateGaussian_le_div μ₀ μ₁ zero_lt_one
  have htail : P₀.real {x | 6 < ‖x - μ₀‖} ≤ Real.exp (-9) := by
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htn : 8 * ((2 : ℕ) : ℝ) * 1 ^ 2 * Real.log 5 ≤ (6 : ℝ) ^ 2 := by
      norm_num at hlog5 ⊢; linarith
    have h := measureReal_multivariateGaussian_norm_sub_gt_le_exp μ₀ zero_lt_one (by norm_num) htn
    rw [one_pow, one_smul, div_one, show -(6 : ℝ) ^ 2 / 4 = -9 by norm_num] at h
    exact h
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hP₀_dens : P₀ = volume.withDensity
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ₀ 1 x) := by
    simpa only [P₀, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₀
  have hP₁_dens : P₁ = volume.withDensity
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ₁ 1 x) := by
    simpa only [P₁, TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ₁
  obtain ⟨_, hmarkov, hcomp, hdis⟩ :=
    acceptRejectCouplingKernel_multivariateGaussian_half_mixture μ₀ zero_lt_one
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₀ 1)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₁ 1)
      (fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ₀ x).le)
      (fun x ↦ (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ₁ x).le)
      hP₀_dens hP₁_dens
  exact ⟨htv, hdiv, htail, _, hmarkov,
    by simpa [one_pow, one_smul] using hcomp, by simpa [one_pow, one_smul] using hdis⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the independent product coupling `P₀.prod P₁`
of `N(0, I₂)` and `N(e₁, I₂)` has disagreement probability `1`, while `probTvDist P₀ P₁ ≤ 1 / 2`. -/
theorem exists_not_maximal_prod_coupling_multivariateGaussian :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₀ 1
    let P₁ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian μ₁ 1
    (P₀.prod P₁).real {z | z.1 ≠ z.2} = 1 ∧
      probTvDist P₀ P₁ < (P₀.prod P₁).real {z | z.1 ≠ z.2} := by
  intro μ₀ μ₁ P₀ P₁
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hac : P₁ ≪ volume :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₁ hS
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨EuclideanSpace.single 0 0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0⟩⟩
  have hprod : (P₀.prod P₁).real {z | z.1 ≠ z.2} = 1 :=
    diag_measure_prod_eq_zero_of_ac P₀ P₁ volume hac
  have htv_le : probTvDist P₀ P₁ ≤ 1 / 2 :=
    exists_multivariateGaussian_tv_separation_witness.2.1
  exact ⟨hprod, by linarith⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: when `‖μ₀ - μ₁‖` exceeds the
logarithmic separation threshold (`‖μ₀ - μ₁‖ = 10`, `σ = 1`, `η = 3 / 8`), `probTvDist` strictly
exceeds `2 * η = 3 / 4`. -/
theorem exists_not_probTvDist_multivariateGaussian_le_two_mul_of_large_dist :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    (3 / 4 : ℝ) < probTvDist (multivariateGaussian μ₀ 1) (multivariateGaussian μ₁ 1) := by
  intro μ₀ μ₁
  have hnorm : ‖μ₀ - μ₁‖ = 10 := by
    rw [norm_sub_rev, show μ₁ - μ₀ = EuclideanSpace.single 0 (10 : ℝ) by simp [μ₀, μ₁],
      PiLp.norm_single]
    norm_num
  have htv : probTvDist (multivariateGaussian μ₀ 1) (multivariateGaussian μ₁ 1) =
      1 - 2 * gaussianQ 5 := by
    have h := probTvDist_multivariateGaussian_same_cov_one μ₀ μ₁ zero_lt_one
    rwa [one_pow, one_smul, hnorm, show (10 : ℝ) / (2 * 1) = 5 by norm_num] at h
  have hq5 : gaussianQ 5 < 1 / 8 := by
    have hchern := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := 5) (by norm_num)
    have hexp_ge : 5 ≤ Real.exp (25 / 2 : ℝ) := by
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 2)]
    have hprod : Real.exp (25 / 2 : ℝ) * Real.exp (-5 ^ 2 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, show (25 / 2 : ℝ) + (-5 ^ 2 / 2) = 0 by norm_num, Real.exp_zero]
    have hexp_le : Real.exp (-5 ^ 2 / 2 : ℝ) ≤ 1 / 5 := by
      nlinarith [Real.exp_pos (-5 ^ 2 / 2 : ℝ)]
    linarith
  rw [htv]
  linarith

end Witnesses

end PaperLib.ProbabilityTheory

end
