module

public import PaperLib.Statistics.Bayesian.GibbsStability
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# Normal--Inverse-Gamma Scale Mixtures, Isotropic Student-$t$ Potentials, and Posterior Stability

General multivariate Inverse-Gamma--Gaussian conjugacy and exact Student-$t$ marginalization on
`EuclideanSpace ℝ ι`, the isotropic Student-$t$ negative log-likelihood potential with global
location-Lipschitz geometry, weighted Gibbs posterior Hellinger stability and convergence under
surrogate forward-map approximations, and concrete nontrivial witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.integral_inverseGammaPDFReal_eq_one`,
  `ProbabilityTheory.inverseGammaPDFReal_mul_multivariateGaussianPDFReal`,
  `ProbabilityTheory.integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal`,
  `ProbabilityTheory.lintegral_inverseGammaMeasure_multivariateGaussianPDF`,
  `ProbabilityTheory.bind_inverseGammaMeasure_multivariateGaussian`,
  `ProbabilityTheory.lintegral_inverseGammaMeasure_lintegral_multivariateGaussian`: general
  Inverse-Gamma--Gaussian density factorization, exact Student-$t$ marginalization at density and
  measure levels, and full joint conjugacy.
* `ProbabilityTheory.isoStudentTConst`, `ProbabilityTheory.isoStudentTPDFReal`,
  `ProbabilityTheory.multivariateGaussianPDFReal_smul_one`,
  `ProbabilityTheory.isoStudentTPDFReal_eq_multivariateTPDFReal`,
  `ProbabilityTheory.integral_isoStudentTPDFReal_eq_one`,
  `ProbabilityTheory.integral_inverseGammaPDFReal_mul_isoGaussian`: closed-form isotropic Gaussian
  and Student-$t$ densities and exact isotropic scale-mixture marginalization.
* `ProbabilityTheory.isoStudentTPotential`, `ProbabilityTheory.isoStudentTPotential_nonneg`,
  `ProbabilityTheory.exp_neg_isoStudentTPotential`,
  `ProbabilityTheory.multivariateTPDFReal_smul_one_eq_const_mul_exp_neg_isoStudentTPotential`,
  `ProbabilityTheory.abs_isoStudentTPotential_sub_le`,
  `ProbabilityTheory.abs_isoStudentTPotential_sub_le_quad`,
  `ProbabilityTheory.abs_isoStudentTPotential_data_sub_le`: isotropic Student-$t$ negative
  log-likelihood potential, exact density bridge, and global Lipschitz and local quadratic-residual
  bounds.
* `ProbabilityTheory.abs_weightedGibbsPartition_isoStudentT_sub_le`,
  `ProbabilityTheory.hellingerDist_weightedGibbsPosterior_isoStudentT_le`,
  `ProbabilityTheory.hellingerDist_weightedGibbsPosterior_isoStudentT_le_of_ae_norm_le`,
  `ProbabilityTheory.norm_integral_sub_integral_weightedGibbsPosterior_isoStudentT_le`,
  `ProbabilityTheory.tendsto_hellingerDist_weightedGibbsPosterior_isoStudentT`,
  `ProbabilityTheory.tendsto_integral_weightedGibbsPosterior_isoStudentT`: Cotter--Dashti--Stuart
  weighted Gibbs Hellinger stability, uniform-error corollary, filter convergence, and bounded
  observable expectation convergence for Student-$t$ posteriors.
* `ProbabilityTheory.exists_fin_two_normalInverseGamma_studentT_witness`: concrete nontrivial
  witness on `EuclideanSpace ℝ (Fin 2)` with $\alpha = \beta = 1$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### General Inverse-Gamma--Gaussian conjugacy and Student-$t$ marginalization -/

section InverseGammaGaussianConjugacy

/-- The real-valued Inverse-Gamma density integrates to one for positive shape and scale. -/
theorem integral_inverseGammaPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ σ2 : ℝ, inverseGammaPDFReal α β σ2 = 1 := by
  have : IsProbabilityMeasure (inverseGammaMeasure α β) :=
    isProbabilityMeasure_inverseGammaMeasure hα hβ
  have hlint : ∫⁻ σ2 : ℝ, inverseGammaPDF α β σ2 = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← inverseGammaMeasure_eq_withDensity α β, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (inverseGammaPDFReal_nonneg α β))
    (measurable_inverseGammaPDFReal α β).aestronglyMeasurable]
  simp_rw [← inverseGammaPDF_eq_ofReal]
  rw [hlint, ENNReal.toReal_one]

private lemma gammaPDFReal_mul_scale {a r c u : ℝ} (hr : 0 < r) (hc : 0 < c) (hu : 0 < u) :
    gammaPDFReal a (c * r) u = c * gammaPDFReal a r (c * u) := by
  rw [gammaPDFReal_of_nonneg hu.le, gammaPDFReal_of_nonneg (mul_pos hc hu).le,
    Real.mul_rpow hc.le hr.le, Real.mul_rpow hc.le hu.le]
  have hpow : c * c ^ (a - 1) = c ^ a := by
    nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; congr 1; ring
  rw [show -(c * r * u) = -(r * (c * u)) by ring, ← hpow]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General Inverse-Gamma--Gaussian pointwise density factorization**: for positive-definite base
covariance `R`, shape `α > 0`, and scale `β > 0`, the joint density of `(σ², x)` under
`σ² ~ InvGamma(α, β)` and `x | σ² ~ N(m, σ² R)` factors into the multivariate Student-$t$ marginal
density `multivariateTPDFReal m ((β / α) • R) (2 * α) x` times the conjugate posterior
Inverse-Gamma density at `σ²`. Holds for all `σ² : ℝ` (both sides vanish for `σ² ≤ 0`). -/
theorem inverseGammaPDFReal_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (σ2 : ℝ) (x : EuclideanSpace ℝ ι) :
    inverseGammaPDFReal α β σ2 * multivariateGaussianPDFReal m (σ2 • R) x =
      multivariateTPDFReal m ((β / α) • R) (2 * α) x *
        inverseGammaPDFReal (α + (Fintype.card ι : ℝ) / 2)
          (β + ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫ / 2) σ2 := by
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · rw [inverseGammaPDFReal_of_nonpos hσ2, inverseGammaPDFReal_of_nonpos hσ2, zero_mul, mul_zero]
  set q := ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫
  have hq : 0 ≤ q :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hR.inv.posSemidef).inner_nonneg_right (x - m)
  set c : ℝ := β / α; have hc : 0 < c := div_pos hβ hα
  set S : Matrix ι ι ℝ := c • R; have hS : S.PosDef := hR.smul hc
  set τ : ℝ := c * σ2⁻¹; have hτ : 0 < τ := mul_pos hc (inv_pos.mpr hσ2)
  have hcov : τ⁻¹ • S = σ2 • R := by
    simp only [S, τ, smul_smul, mul_inv, inv_inv]; congr 1; field_simp [hc.ne']
  have hSinv : S⁻¹ = c⁻¹ • R⁻¹ := by
    simpa [Units.smul_def, S] using Matrix.inv_smul' R (Units.mk0 c hc.ne') hR.det_pos.ne'.isUnit
  have hqS : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = c⁻¹ * q := by
    rw [hSinv, map_smul, LinearMap.smul_apply, inner_smul_right]
  have hα' : 0 < α + (Fintype.card ι : ℝ) / 2 := by positivity
  have hβ' : 0 < β + q / 2 := by positivity
  have hprior : gammaPDFReal α β σ2⁻¹ = c * gammaPDFReal (2 * α / 2) (2 * α / 2) τ := by
    rw [show 2 * α / 2 = α by ring, ← div_mul_cancel₀ β hα.ne']
    exact gammaPDFReal_mul_scale hα hc (inv_pos.mpr hσ2)
  have hpost : gammaPDFReal (α + (Fintype.card ι : ℝ) / 2) (β + q / 2) σ2⁻¹ =
      c * gammaPDFReal ((2 * α + (Fintype.card ι : ℝ)) / 2)
        ((2 * α + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2) τ := by
    rw [show (2 * α + (Fintype.card ι : ℝ)) / 2 = α + (Fintype.card ι : ℝ) / 2 by ring,
      show (2 * α + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2 = c⁻¹ * (β + q / 2) by
        rw [hqS]; simp only [c]; field_simp [hα.ne', hβ.ne']]
    conv_lhs => rw [← show c * (c⁻¹ * (β + q / 2)) = β + q / 2 by field_simp [hc.ne']]
    exact gammaPDFReal_mul_scale (mul_pos (inv_pos.mpr hc) hβ') hc (inv_pos.mpr hσ2)
  have hconj := gammaPDFReal_mul_multivariateGaussianPDFReal m hS (by positivity : 0 < 2 * α) hτ x
  rw [inverseGammaPDFReal_eq_inv_sq_mul_gammaPDFReal hα hβ,
    inverseGammaPDFReal_eq_inv_sq_mul_gammaPDFReal hα' hβ', hprior, hpost, ← hcov]
  calc (σ2 ^ 2)⁻¹ * (c * gammaPDFReal (2 * α / 2) (2 * α / 2) τ) *
        multivariateGaussianPDFReal m (τ⁻¹ • S) x
      = (σ2 ^ 2)⁻¹ * c * (gammaPDFReal (2 * α / 2) (2 * α / 2) τ *
          multivariateGaussianPDFReal m (τ⁻¹ • S) x) := by ring
    _ = _ := by rw [hconj]; ring

/-- **Exact Student-$t$ marginalization (Bochner integral)**: integrating out the variance scale
`σ² ~ InvGamma(α, β)` against `multivariateGaussianPDFReal m (σ² • R) x` yields the multivariate
Student-$t$ density `multivariateTPDFReal m ((β / α) • R) (2 * α) x`. -/
theorem integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    ∫ σ2 : ℝ, inverseGammaPDFReal α β σ2 * multivariateGaussianPDFReal m (σ2 • R) x =
      multivariateTPDFReal m ((β / α) • R) (2 * α) x := by
  have hq : 0 ≤ ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hR.inv.posSemidef).inner_nonneg_right (x - m)
  simp_rw [inverseGammaPDFReal_mul_multivariateGaussianPDFReal m hR hα hβ _ x]
  rw [integral_const_mul, integral_inverseGammaPDFReal_eq_one (by positivity) (by positivity),
    mul_one]

/-- **Exact Student-$t$ marginalization (Lebesgue integral against `inverseGammaMeasure`)**:
integrating `multivariateGaussianPDF m (σ² • R) x` against `inverseGammaMeasure α β` equals
`multivariateTPDF m ((β / α) • R) (2 * α) x`. -/
theorem lintegral_inverseGammaMeasure_multivariateGaussianPDF
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    ∫⁻ σ2, multivariateGaussianPDF m (σ2 • R) x ∂inverseGammaMeasure α β =
      multivariateTPDF m ((β / α) • R) (2 * α) x := by
  let h : ℝ → ℝ := fun σ2 ↦
    inverseGammaPDFReal α β σ2 * multivariateGaussianPDFReal m (σ2 • R) x
  have hint : ∫ σ2, h σ2 = multivariateTPDFReal m ((β / α) • R) (2 * α) x :=
    integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal m hR hα hβ x
  have hinteg : Integrable h := Integrable.of_integral_ne_zero
    (by rw [hint]; exact (multivariateTPDFReal_pos m (by positivity)
      (hR.smul (div_pos hβ hα)) x).ne')
  have hnn : 0 ≤ᵐ[volume] h := ae_of_all _ fun σ2 ↦
    mul_nonneg (inverseGammaPDFReal_nonneg α β σ2) (multivariateGaussianPDFReal_nonneg m _ x)
  have hg_aemeas : AEMeasurable (fun σ2 : ℝ ↦ multivariateGaussianPDF m (σ2 • R) x) volume := by
    let g₀ : ℝ → ℝ≥0∞ := fun σ2 ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (σ2 ^ Fintype.card ι * R.det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(σ2⁻¹ * ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫) / 2))
    refine (show Measurable g₀ by fun_prop).aemeasurable.congr ?_
    filter_upwards [Measure.ae_ne volume 0] with σ2 hσ2
    have hinv : (σ2 • R)⁻¹ = σ2⁻¹ • R⁻¹ := by
      simpa [Units.smul_def] using Matrix.inv_smul' R (Units.mk0 σ2 hσ2) hR.det_pos.ne'.isUnit
    simp only [g₀, multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, Matrix.det_smul,
      hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
  rw [inverseGammaMeasure_eq_withDensity α β,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseGammaPDF α β).aemeasurable
      hg_aemeas,
    multivariateTPDF_eq_ofReal, ← hint, ofReal_integral_eq_lintegral_ofReal hinteg hnn]
  refine lintegral_congr fun σ2 ↦ ?_
  simp only [Pi.mul_apply, h, inverseGammaPDF_eq_ofReal, multivariateGaussianPDF_def]
  rw [ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg α β σ2)]

/-- **Measure-level Inverse-Gamma--Gaussian marginalization**: mixing `N(m, σ² • R)` over
`σ² ~ InvGamma(α, β)` yields `multivariateTMeasure m ((β / α) • R) (2 * α)` for every positive
semidefinite base matrix `R`. -/
theorem bind_inverseGammaMeasure_multivariateGaussian
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (inverseGammaMeasure α β).bind (fun σ2 ↦ multivariateGaussian m (σ2 • R)) =
      multivariateTMeasure m ((β / α) • R) (2 * α) := by
  have hmeas : Measurable (fun σ2 : ℝ ↦ multivariateGaussian m (σ2 • R)) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
  rw [inverseGammaMeasure_of_pos hα hβ,
    Measure.bind_map measurable_inv.aemeasurable hmeas.aemeasurable]
  have hbind := multivariateTMeasure_smul_eq_bind_gammaMeasure m hR
    (by positivity : 0 < 2 * α) (by positivity : 0 < 2 * β)
  simpa only [Function.comp_def, show 2 * β / (2 * α) = β / α by field_simp,
    show 2 * α / 2 = α by ring, show 2 * β / 2 = β by ring] using hbind.symm

/-- **Full Inverse-Gamma--Gaussian conjugacy**: drawing `σ² ~ InvGamma(α, β)` and then
`x ~ N(m, σ² • R)` has the same joint law as drawing `x ~ multivariateTMeasure m ((β / α) • R) (2α)`
and then `σ² ~ InvGamma(α + d/2, β + ⟪x - m, R⁻¹ (x - m)⟫ / 2)`. -/
theorem lintegral_inverseGammaMeasure_lintegral_multivariateGaussian
    (m : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F : ℝ × EuclideanSpace ℝ ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ2, ∫⁻ x, F (σ2, x) ∂multivariateGaussian m (σ2 • R) ∂inverseGammaMeasure α β =
      ∫⁻ x, ∫⁻ σ2, F (σ2, x)
          ∂inverseGammaMeasure (α + (Fintype.card ι : ℝ) / 2)
            (β + ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫ / 2)
        ∂multivariateTMeasure m ((β / α) • R) (2 * α) := by
  set c : ℝ := β / α; have hc : 0 < c := div_pos hβ hα
  set S : Matrix ι ι ℝ := c • R; have hS : S.PosDef := hR.smul hc
  have hSinv : S⁻¹ = c⁻¹ • R⁻¹ := by
    simpa [Units.smul_def, S] using Matrix.inv_smul' R (Units.mk0 c hc.ne') hR.det_pos.ne'.isUnit
  have hgam : inverseGammaMeasure α β =
      (gammaMeasure (2 * α / 2) (2 * α / 2)).map (fun τ ↦ c * τ⁻¹) := by
    have hg : gammaMeasure α β = (gammaMeasure (2 * α / 2) (2 * α / 2)).map (c⁻¹ * ·) := by
      rw [gammaMeasure_map_const_mul (inv_pos.mpr hc)]
      congr 1
      · ring
      · simp only [c]; field_simp [hα.ne', hβ.ne']
    rw [inverseGammaMeasure_of_pos hα hβ, hg, Measure.map_map measurable_inv (by fun_prop)]
    congr 1; funext τ; dsimp only [Function.comp_def]; rw [mul_inv, inv_inv, mul_comm]
  let G : Kernel ℝ (EuclideanSpace ℝ ι) :=
    ⟨fun σ2 ↦ multivariateGaussian m (σ2 • R),
      measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))⟩
  have : IsMarkovKernel G :=
    ⟨fun σ2 ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian m (σ2 • R)))⟩
  have hGF : Measurable fun σ2 ↦ ∫⁻ x, F (σ2, x) ∂multivariateGaussian m (σ2 • R) :=
    hF.lintegral_kernel_prod_right' (κ := G)
  have hF' : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ F (c * p.1⁻¹, p.2)) :=
    hF.comp ((measurable_const.mul measurable_fst.inv).prodMk measurable_snd)
  calc ∫⁻ σ2, ∫⁻ x, F (σ2, x) ∂multivariateGaussian m (σ2 • R) ∂inverseGammaMeasure α β
      = ∫⁻ τ, ∫⁻ x, F (c * τ⁻¹, x) ∂multivariateGaussian m (τ⁻¹ • S)
          ∂gammaMeasure (2 * α / 2) (2 * α / 2) := by
        rw [hgam, lintegral_map hGF (by fun_prop)]
        refine lintegral_congr fun τ ↦ ?_
        rw [show (c * τ⁻¹) • R = τ⁻¹ • S by simp only [S, smul_smul, mul_comm]]
    _ = ∫⁻ x, ∫⁻ τ, F (c * τ⁻¹, x)
          ∂gammaMeasure ((2 * α + (Fintype.card ι : ℝ)) / 2)
            ((2 * α + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2)
          ∂multivariateTMeasure m S (2 * α) :=
        lintegral_gammaMeasure_lintegral_multivariateGaussian m hS (by positivity) hF'
    _ = _ := by
        refine lintegral_congr fun x ↦ ?_
        have hq : 0 ≤ ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫ :=
          (Matrix.isPositive_toEuclideanLin_iff.mpr hR.inv.posSemidef).inner_nonneg_right (x - m)
        set a' : ℝ := α + (Fintype.card ι : ℝ) / 2
        set b' : ℝ := β + ⟪x - m, R⁻¹.toEuclideanLin (x - m)⟫ / 2
        rw [show (2 * α + (Fintype.card ι : ℝ)) / 2 = a' by simp only [a']; ring,
          show (2 * α + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) / 2 = c⁻¹ * b' by
            rw [hSinv, map_smul, LinearMap.smul_apply, inner_smul_right]
            simp only [c, b']; field_simp [hα.ne', hβ.ne']]
        have hig : inverseGammaMeasure a' b' =
            (gammaMeasure a' (c⁻¹ * b')).map (fun τ ↦ c * τ⁻¹) := by
          have hscale : inverseGammaMeasure a' b' =
              (inverseGammaMeasure a' (c⁻¹ * b')).map (c * ·) := by
            rw [inverseGammaMeasure_map_const_mul hc]; congr 1; field_simp [hc.ne']
          rw [hscale, inverseGammaMeasure_of_pos (by positivity) (by positivity),
            Measure.map_map (measurable_const_mul c) measurable_inv]; rfl
        rw [hig, lintegral_map (f := fun σ2 ↦ F (σ2, x))
          (hF.comp (measurable_id.prodMk measurable_const)) (by fun_prop)]

end InverseGammaGaussianConjugacy

/-! ### Isotropic Gaussian and Student-$t$ closed forms -/

section IsotropicStudentT

/-- The normalizing constant $C(d, \alpha, \beta) = \Gamma(\alpha + d/2) /
(\Gamma(\alpha)(2\pi\beta)^{d/2})$ of the $d$-dimensional isotropic Student-$t$ density with
Inverse-Gamma hyperparameters $(\alpha, \beta)$. -/
noncomputable def isoStudentTConst (d : ℕ) (α β : ℝ) : ℝ :=
  Real.Gamma (α + (d : ℝ) / 2) / (Real.Gamma α * (2 * Real.pi * β) ^ ((d : ℝ) / 2))

/-- Unfolding equation for `ProbabilityTheory.isoStudentTConst`. -/
theorem isoStudentTConst_def (d : ℕ) (α β : ℝ) :
    isoStudentTConst d α β =
      Real.Gamma (α + (d : ℝ) / 2) / (Real.Gamma α * (2 * Real.pi * β) ^ ((d : ℝ) / 2)) := by rfl

/-- Positivity of `ProbabilityTheory.isoStudentTConst` for positive `α` and `β`. -/
theorem isoStudentTConst_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < isoStudentTConst d α β := by
  rw [isoStudentTConst_def]
  have h1 : 0 < Real.Gamma (α + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

variable {ι : Type*} [Fintype ι]

private lemma toEuclideanLin_one_apply [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma inv_smul_one [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix ι ι ℝ) (Units.mk0 c hc)
    (by simp : IsUnit (1 : Matrix ι ι ℝ).det)

/-- Closed-form isotropic multivariate Student-$t$ density
$C(d, \alpha, \beta)\bigl(1 + \|x - m\|^2 / (2\beta)\bigr)^{-(\alpha + d/2)}$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def isoStudentTPDFReal (α β : ℝ) (m x : EuclideanSpace ℝ ι) : ℝ :=
  isoStudentTConst (Fintype.card ι) α β *
    (1 + ‖x - m‖ ^ 2 / (2 * β)) ^ (-(α + (Fintype.card ι : ℝ) / 2))

/-- Unfolding equation for `ProbabilityTheory.isoStudentTPDFReal`. -/
theorem isoStudentTPDFReal_def (α β : ℝ) (m x : EuclideanSpace ℝ ι) :
    isoStudentTPDFReal α β m x =
      isoStudentTConst (Fintype.card ι) α β *
        (1 + ‖x - m‖ ^ 2 / (2 * β)) ^ (-(α + (Fintype.card ι : ℝ) / 2)) := by rfl

/-- Symmetry of `ProbabilityTheory.isoStudentTPDFReal` in location `m` and evaluation point `x`. -/
theorem isoStudentTPDFReal_comm (α β : ℝ) (m x : EuclideanSpace ℝ ι) :
    isoStudentTPDFReal α β m x = isoStudentTPDFReal α β x m := by
  rw [isoStudentTPDFReal_def, isoStudentTPDFReal_def, norm_sub_rev]

/-- Positivity of `ProbabilityTheory.isoStudentTPDFReal` for positive `α` and `β`. -/
theorem isoStudentTPDFReal_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m x : EuclideanSpace ℝ ι) :
    0 < isoStudentTPDFReal α β m x := by
  rw [isoStudentTPDFReal_def]
  have hc := isoStudentTConst_pos (Fintype.card ι) hα hβ
  positivity

/-- **Isotropic Gaussian density formula**: for `σ² > 0`, the multivariate Gaussian density with
covariance `σ² • 1` reduces to `(2π σ²)^(-d/2) * exp (-‖x - m‖² / (2 σ²))`. -/
theorem multivariateGaussianPDFReal_smul_one [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {σ2 : ℝ} (hσ2 : 0 < σ2) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (σ2 • (1 : Matrix ι ι ℝ)) x =
      (2 * Real.pi * σ2) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x - m‖ ^ 2 / (2 * σ2)) := by
  rw [multivariateGaussianPDFReal_def]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, inv_smul_one hσ2.ne', map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (σ2 ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * σ2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hσ2.le, ← Real.rpow_natCast σ2 (Fintype.card ι),
      ← Real.rpow_mul hσ2.le]; congr 2; ring
  rw [hpow, show -(σ2⁻¹ * ‖x - m‖ ^ 2) / 2 = -‖x - m‖ ^ 2 / (2 * σ2) by field_simp [hσ2.ne']]

/-- **Equivalence of isotropic Student-$t$ density with `multivariateTPDFReal`**: for `α > 0` and
`β > 0`, `isoStudentTPDFReal α β m x` coincides pointwise with
`multivariateTPDFReal m ((β / α) • 1) (2 * α) x`. -/
theorem isoStudentTPDFReal_eq_multivariateTPDFReal [DecidableEq ι]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m x : EuclideanSpace ℝ ι) :
    isoStudentTPDFReal α β m x =
      multivariateTPDFReal m ((β / α) • (1 : Matrix ι ι ℝ)) (2 * α) x := by
  set c : ℝ := β / α; have hc : 0 < c := div_pos hβ hα
  rw [multivariateTPDFReal_of_posDef m (by positivity) (Matrix.PosDef.one.smul hc),
    isoStudentTPDFReal_def, isoStudentTConst_def]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, inv_smul_one hc.ne', map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hscale : (2 * α * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * √(c ^ Fintype.card ι) =
      (2 * Real.pi * β) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast c (Fintype.card ι), ← Real.rpow_mul hc.le,
      show (Fintype.card ι : ℝ) * (1 / 2) = (Fintype.card ι : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) hc.le]
    congr 1; simp only [c]; field_simp [hα.ne']
  rw [show (2 * α + (Fintype.card ι : ℝ)) / 2 = α + (Fintype.card ι : ℝ) / 2 by ring,
    show 2 * α / 2 = α by ring, mul_assoc (Real.Gamma α), hscale,
    show c⁻¹ * ‖x - m‖ ^ 2 / (2 * α) = ‖x - m‖ ^ 2 / (2 * β) by
      simp only [c]; field_simp [hα.ne', hβ.ne']]

/-- The isotropic Student-$t$ density integrates to one over `EuclideanSpace ℝ ι`. -/
theorem integral_isoStudentTPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m : EuclideanSpace ℝ ι) : ∫ x : EuclideanSpace ℝ ι, isoStudentTPDFReal α β m x = 1 := by
  classical
  simp_rw [isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ m]
  exact integral_multivariateTPDFReal_eq_one m (by positivity)
    (Matrix.PosDef.one.smul (div_pos hβ hα))

/-- **Exact isotropic Inverse-Gamma--Gaussian marginalization**: mixing the isotropic Gaussian
density `(2π σ²)^(-d/2) exp (-‖x - m‖² / (2 σ²))` against `inverseGammaPDFReal α β σ²` produces
`isoStudentTPDFReal α β m x`. -/
theorem integral_inverseGammaPDFReal_mul_isoGaussian
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m x : EuclideanSpace ℝ ι) :
    ∫ σ2 : ℝ, inverseGammaPDFReal α β σ2 *
        ((2 * Real.pi * σ2) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖x - m‖ ^ 2 / (2 * σ2))) =
      isoStudentTPDFReal α β m x := by
  classical
  rw [isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ m,
    ← integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal m Matrix.PosDef.one hα hβ x]
  refine integral_congr_ae (ae_of_all _ fun σ2 ↦ ?_)
  dsimp only
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · simp [inverseGammaPDFReal_of_nonpos hσ2]
  · rw [multivariateGaussianPDFReal_smul_one m hσ2 x]

end IsotropicStudentT

/-! ### Isotropic Student-$t$ potential and global Lipschitz geometry -/

section IsotropicStudentTPotential

variable {ι : Type*} [Fintype ι]

/-- The nonnegative isotropic Student-$t$ negative log-likelihood potential
$\Phi_{\alpha, \beta}(d, y) = (\alpha + d/2)\log\bigl(1 + \|d - y\|^2 / (2\beta)\bigr)$ for data
`d` and forward prediction `y` in `EuclideanSpace ℝ ι`. -/
noncomputable def isoStudentTPotential (α β : ℝ) (d y : EuclideanSpace ℝ ι) : ℝ :=
  (α + (Fintype.card ι : ℝ) / 2) * Real.log (1 + ‖d - y‖ ^ 2 / (2 * β))

/-- Unfolding equation for `ProbabilityTheory.isoStudentTPotential`. -/
theorem isoStudentTPotential_def (α β : ℝ) (d y : EuclideanSpace ℝ ι) :
    isoStudentTPotential α β d y =
      (α + (Fintype.card ι : ℝ) / 2) * Real.log (1 + ‖d - y‖ ^ 2 / (2 * β)) := by rfl

/-- Evaluating `ProbabilityTheory.isoStudentTPotential` at exact fit `y = d` gives zero. -/
@[simp, grind =]
theorem isoStudentTPotential_self (α β : ℝ) (d : EuclideanSpace ℝ ι) :
    isoStudentTPotential α β d d = 0 := by simp [isoStudentTPotential_def]

/-- Symmetry of `ProbabilityTheory.isoStudentTPotential` in data `d` and prediction `y`. -/
theorem isoStudentTPotential_comm (α β : ℝ) (d y : EuclideanSpace ℝ ι) :
    isoStudentTPotential α β d y = isoStudentTPotential α β y d := by
  rw [isoStudentTPotential_def, isoStudentTPotential_def, norm_sub_rev]

/-- Nonnegativity of `ProbabilityTheory.isoStudentTPotential` for `α ≥ 0` and `β > 0`. -/
theorem isoStudentTPotential_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d y : EuclideanSpace ℝ ι) : 0 ≤ isoStudentTPotential α β d y := by
  rw [isoStudentTPotential_def]
  have h1 : 1 ≤ 1 + ‖d - y‖ ^ 2 / (2 * β) := by
    linarith [div_nonneg (sq_nonneg ‖d - y‖) (by positivity : (0 : ℝ) ≤ 2 * β)]
  exact mul_nonneg (by positivity) (Real.log_nonneg h1)

/-- Exponential of the negated Student-$t$ potential recovers the unnormalized Student-$t$ kernel.
-/
theorem exp_neg_isoStudentTPotential {α β : ℝ} (hβ : 0 < β) (d y : EuclideanSpace ℝ ι) :
    Real.exp (-isoStudentTPotential α β d y) =
      (1 + ‖d - y‖ ^ 2 / (2 * β)) ^ (-(α + (Fintype.card ι : ℝ) / 2)) := by
  rw [isoStudentTPotential_def, Real.rpow_def_of_pos (by positivity)]; congr 1; ring

/-- Bridge from `isoStudentTPotential` to the closed-form isotropic Student-$t$ density. -/
theorem isoStudentTPDFReal_eq_const_mul_exp_neg_isoStudentTPotential
    {α β : ℝ} (hβ : 0 < β) (d y : EuclideanSpace ℝ ι) :
    isoStudentTPDFReal α β y d =
      isoStudentTConst (Fintype.card ι) α β * Real.exp (-isoStudentTPotential α β d y) := by
  rw [isoStudentTPDFReal_def, exp_neg_isoStudentTPotential hβ]

/-- Bridge from `isoStudentTPotential` to `TauCeti.Probability.multivariateTPDFReal`. -/
theorem multivariateTPDFReal_smul_one_eq_const_mul_exp_neg_isoStudentTPotential [DecidableEq ι]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (d y : EuclideanSpace ℝ ι) :
    multivariateTPDFReal y ((β / α) • (1 : Matrix ι ι ℝ)) (2 * α) d =
      isoStudentTConst (Fintype.card ι) α β * Real.exp (-isoStudentTPotential α β d y) := by
  rw [← isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ y d,
    isoStudentTPDFReal_eq_const_mul_exp_neg_isoStudentTPotential hβ]

/-- Continuity of `isoStudentTPotential α β d` in the forward prediction for `β > 0`. -/
@[fun_prop]
theorem continuous_isoStudentTPotential {α β : ℝ} (hβ : 0 < β) (d : EuclideanSpace ℝ ι) :
    Continuous (isoStudentTPotential α β d) := by
  unfold isoStudentTPotential
  exact continuous_const.mul (Continuous.log (by fun_prop) fun y ↦ (by positivity :
    (0 : ℝ) < 1 + ‖d - y‖ ^ 2 / (2 * β)).ne')

/-- Measurability of `isoStudentTPotential α β d` in the forward prediction. -/
@[fun_prop]
theorem measurable_isoStudentTPotential (α β : ℝ) (d : EuclideanSpace ℝ ι) :
    Measurable (isoStudentTPotential α β d) := by unfold isoStudentTPotential; fun_prop

private lemma abs_log_one_add_sq_sub_le (u v : ℝ) :
    |Real.log (1 + u ^ 2) - Real.log (1 + v ^ 2)| ≤ |u - v| := by
  have hderiv : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * t / (1 + t ^ 2)) univ t := fun t _ ↦
    ((by simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t).log (by positivity)).hasDerivWithinAt
  have hnorm : ∀ t ∈ (univ : Set ℝ), ‖2 * t / (1 + t ^ 2)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
      div_le_one (by positivity), abs_mul, abs_two]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm (mem_univ v) (mem_univ u)

private lemma abs_log_one_add_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.log (1 + s) - Real.log (1 + t)| ≤ |s - t| := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) (Ici 0) x := fun x hx ↦
    ((by simpa using (hasDerivAt_id x).const_add (1 : ℝ) :
      HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x).log (by linarith [mem_Ici.mp hx])).hasDerivWithinAt
  have hnorm : ∀ x ∈ Ici (0 : ℝ), ‖1 / (1 + x)‖ ≤ (1 : ℝ) := fun x (hx : 0 ≤ x) ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x)),
      div_le_one (by linarith)]; linarith
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm ht hs

private lemma abs_norm_sub_norm_sub_le (d y₁ y₂ : EuclideanSpace ℝ ι) :
    |‖d - y₁‖ - ‖d - y₂‖| ≤ ‖y₁ - y₂‖ :=
  (abs_norm_sub_norm_le (d - y₁) (d - y₂)).trans_eq
    (by rw [show (d - y₁) - (d - y₂) = -(y₁ - y₂) by abel, norm_neg])

/-- **Global location-Lipschitz bound for the isotropic Student-$t$ potential**: for `α ≥ 0` and
`β > 0`, `isoStudentTPotential α β d` is globally Lipschitz in the forward prediction `y` with
constant `(α + d/2) / √(2β)`, requiring no boundedness of `y₁, y₂`. -/
theorem abs_isoStudentTPotential_sub_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d y₁ y₂ : EuclideanSpace ℝ ι) :
    |isoStudentTPotential α β d y₁ - isoStudentTPotential α β d y₂| ≤
      ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) * ‖y₁ - y₂‖ := by
  have h1 := abs_log_one_add_sq_sub_le (‖d - y₁‖ / √(2 * β)) (‖d - y₂‖ / √(2 * β))
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), ← sub_div, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * β))] at h1
  have hlog := h1.trans
    (div_le_div_of_nonneg_right (abs_norm_sub_norm_sub_le d y₁ y₂) (Real.sqrt_nonneg _))
  rw [isoStudentTPotential_def, isoStudentTPotential_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ α + (Fintype.card ι : ℝ) / 2)]
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)

/-- **Global data-Lipschitz bound for the isotropic Student-$t$ potential**: by symmetry in
`(d, y)`, `isoStudentTPotential α β · y` is globally Lipschitz in the data `d` with constant
`(α + d/2) / √(2β)`. -/
theorem abs_isoStudentTPotential_data_sub_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d₁ d₂ y : EuclideanSpace ℝ ι) :
    |isoStudentTPotential α β d₁ y - isoStudentTPotential α β d₂ y| ≤
      ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) * ‖d₁ - d₂‖ := by
  rw [isoStudentTPotential_comm α β d₁ y, isoStudentTPotential_comm α β d₂ y]
  exact abs_isoStudentTPotential_sub_le hα hβ y d₁ d₂

/-- **Local quadratic-residual Lipschitz refinement**: for `α ≥ 0` and `β > 0`,
`|Φ(d, y₁) - Φ(d, y₂)| ≤ ((α + d/2) / (2β)) * (‖d - y₁‖ + ‖d - y₂‖) * ‖y₁ - y₂‖`, capturing the
vanishing gradient near exact data fit `y₁ ≈ y₂ ≈ d`. -/
theorem abs_isoStudentTPotential_sub_le_quad {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d y₁ y₂ : EuclideanSpace ℝ ι) :
    |isoStudentTPotential α β d y₁ - isoStudentTPotential α β d y₂| ≤
      ((α + (Fintype.card ι : ℝ) / 2) / (2 * β)) * (‖d - y₁‖ + ‖d - y₂‖) * ‖y₁ - y₂‖ := by
  have h1 := abs_log_one_add_sub_le
    (s := ‖d - y₁‖ ^ 2 / (2 * β)) (t := ‖d - y₂‖ ^ 2 / (2 * β)) (by positivity) (by positivity)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * β),
    sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
  have hlog := h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_norm_sub_norm_sub_le d y₁ y₂)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity))
  rw [isoStudentTPotential_def, isoStudentTPotential_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ α + (Fintype.card ι : ℝ) / 2)]
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)

end IsotropicStudentTPotential

/-! ### Student-$t$ weighted Gibbs posterior stability and convergence -/

section StudentTGibbsStability

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]

private lemma weightedGibbsPosterior_ac (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) :
    weightedGibbsPosterior ψ₀ A Φ ≪ ψ₀ := by
  rw [weightedGibbsPosterior_def]; exact withDensity_absolutelyContinuous _ _

private lemma integrable_isoStudentT_likelihood {ψ₀ : Measure Θ} {A : Θ → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (d : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι}
    (hA_int : Integrable A ψ₀) (hG_meas : AEStronglyMeasurable G ψ₀) :
    Integrable (weightedGibbsLikelihood A (isoStudentTPotential α β d ∘ G)) ψ₀ :=
  integrable_weightedGibbsLikelihood hA_int
    ((continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hG_meas)
    (ae_of_all _ fun θ ↦ isoStudentTPotential_nonneg hα hβ d (G θ))

private lemma isoStudentT_potential_l2_bound
    {ψ₀ : Measure Θ} {A : Θ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G Ghat : Θ → EuclideanSpace ℝ ι}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hA_meas : AEStronglyMeasurable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀) (hGhat_meas : AEStronglyMeasurable Ghat ψ₀)
    (h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀) :
    Integrable (fun θ ↦ A θ * (isoStudentTPotential α β d (G θ) -
        isoStudentTPotential α β d (Ghat θ)) ^ 2) ψ₀ ∧
      √(∫ θ, A θ * (isoStudentTPotential α β d (G θ) -
          isoStudentTPotential α β d (Ghat θ)) ^ 2 ∂ψ₀) ≤
        ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) *
          √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀) := by
  set L : ℝ := (α + (Fintype.card ι : ℝ) / 2) / √(2 * β)
  have hΦ_meas := (continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hG_meas
  have hΦhat_meas :=
    (continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hGhat_meas
  have hpt : ∀ᵐ θ ∂ψ₀, A θ * (isoStudentTPotential α β d (G θ) -
      isoStudentTPotential α β d (Ghat θ)) ^ 2 ≤ L ^ 2 * (A θ * ‖G θ - Ghat θ‖ ^ 2) := by
    filter_upwards [hA_nn] with θ (hAθ : 0 ≤ A θ)
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (abs_isoStudentTPotential_sub_le hα hβ d (G θ) (Ghat θ)) 2
    rw [sq_abs, mul_pow] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hAθ).trans_eq (by ring)
  have hint : Integrable (fun θ ↦ A θ * (isoStudentTPotential α β d (G θ) -
      isoStudentTPotential α β d (Ghat θ)) ^ 2) ψ₀ := by
    refine (h_err_int.const_mul (L ^ 2)).mono' (hA_meas.mul ((hΦ_meas.sub hΦhat_meas).pow 2)) ?_
    filter_upwards [hA_nn, hpt] with θ (hAθ : 0 ≤ A θ) hθ
    rwa [Real.norm_of_nonneg (mul_nonneg hAθ (sq_nonneg _))]
  refine ⟨hint, ?_⟩
  have hle := integral_mono_ae hint (h_err_int.const_mul (L ^ 2)) hpt
  rw [integral_const_mul] at hle
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (by positivity : 0 ≤ L)])

/-- **Student-$t$ partition function stability**: the weighted Gibbs partition function for the
isotropic Student-$t$ potential is Lipschitz in the $A$-weighted $L^2(\psi_0)$ forward-map error.
-/
theorem abs_weightedGibbsPartition_isoStudentT_sub_le
    {ψ₀ : Measure Θ} {A : Θ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G Ghat : Θ → EuclideanSpace ℝ ι}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀) (hGhat_meas : AEStronglyMeasurable Ghat ψ₀)
    (h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀) :
    |weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G) -
        weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ Ghat)| ≤
      √(∫ θ, A θ ∂ψ₀) * ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) *
        √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀) := by
  obtain ⟨hΦ2_int, hΦ2_le⟩ := isoStudentT_potential_l2_bound hα hβ d hA_nn
    hA_int.aestronglyMeasurable hG_meas hGhat_meas h_err_int
  have hst := abs_weightedGibbsPartition_sub_le hA_nn
    (ae_of_all _ fun θ ↦ isoStudentTPotential_nonneg hα hβ d (G θ))
    (ae_of_all _ fun θ ↦ isoStudentTPotential_nonneg hα hβ d (Ghat θ))
    ((continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hG_meas)
    ((continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hGhat_meas)
    hA_int hΦ2_int
  exact hst.trans ((mul_le_mul_of_nonneg_left hΦ2_le (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **Cotter--Dashti--Stuart Hellinger stability for isotropic Student-$t$ weighted Gibbs
posteriors**: without any boundedness or polynomial-growth envelope on `G` or `Ghat`, the Hellinger
distance between the exact and surrogate posteriors is bounded by an explicit positive constant
times `√(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀)`. -/
theorem hellingerDist_weightedGibbsPosterior_isoStudentT_le
    {ψ₀ : Measure Θ} [NeZero ψ₀] [SigmaFinite ψ₀] {A : Θ → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G Ghat : Θ → EuclideanSpace ℝ ι}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀) (hGhat_meas : AEStronglyMeasurable Ghat ψ₀)
    (h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀) :
    let Z := weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G)
    hellingerDist
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G))
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Ghat)) ≤
      (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
        ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) *
        √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀) := by
  intro Z
  have hA_nn : 0 ≤ᵐ[ψ₀] A := hA_pos.mono fun _ h ↦ h.le
  have hΦ_meas :=
    (continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hG_meas
  have hΦhat_meas :=
    (continuous_isoStudentTPotential (α := α) hβ d).comp_aestronglyMeasurable hGhat_meas
  have hΦ_nn : 0 ≤ᵐ[ψ₀] isoStudentTPotential α β d ∘ G :=
    ae_of_all _ fun θ ↦ isoStudentTPotential_nonneg hα.le hβ d (G θ)
  have hΦhat_nn : 0 ≤ᵐ[ψ₀] isoStudentTPotential α β d ∘ Ghat :=
    ae_of_all _ fun θ ↦ isoStudentTPotential_nonneg hα.le hβ d (Ghat θ)
  have hL := integrable_isoStudentT_likelihood hα.le hβ d hA_int hG_meas
  have hLhat := integrable_isoStudentT_likelihood hα.le hβ d hA_int hGhat_meas
  have hZ_pos : 0 < Z := weightedGibbsPartition_pos hA_pos hL
  have hZhat_pos := weightedGibbsPartition_pos hA_pos hLhat
  have hf_nn : ∀ {Φ : Θ → ℝ}, 0 < weightedGibbsPartition ψ₀ A Φ →
      0 ≤ᵐ[ψ₀] weightedGibbsDensity ψ₀ A Φ := fun hZ' ↦ hA_nn.mono fun θ (hθ : 0 ≤ A θ) ↦ by
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
    exact mul_nonneg (inv_nonneg.mpr hZ'.le) (mul_nonneg hθ (Real.exp_nonneg _))
  obtain ⟨hΦ2_int, hΦ2_le⟩ := isoStudentT_potential_l2_bound hα.le hβ d hA_nn
    hA_int.aestronglyMeasurable hG_meas hGhat_meas h_err_int
  have hst := sqrt_densityHellingerSq_weightedGibbsDensity_le hA_pos hΦ_nn hΦhat_nn
    hΦ_meas hΦhat_meas hA_int hΦ2_int
  rw [weightedGibbsPosterior_def, weightedGibbsPosterior_def,
    hellingerDist_withDensity_ofReal
      (by rw [weightedGibbsDensity_def]; exact (hL.const_mul _).aemeasurable)
      (by rw [weightedGibbsDensity_def]; exact (hLhat.const_mul _).aemeasurable)
      (hf_nn hZ_pos) (hf_nn hZhat_pos), Real.sqrt_mul zero_le_two]
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  calc √2 * √(densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A (isoStudentTPotential α β d ∘ G))
          (weightedGibbsDensity ψ₀ A (isoStudentTPotential α β d ∘ Ghat)))
      ≤ √2 * ((1 / √2) * (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
          √(∫ θ, A θ * (isoStudentTPotential α β d (G θ) -
            isoStudentTPotential α β d (Ghat θ)) ^ 2 ∂ψ₀)) :=
        mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg _)
    _ = (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
          √(∫ θ, A θ * (isoStudentTPotential α β d (G θ) -
            isoStudentTPotential α β d (Ghat θ)) ^ 2 ∂ψ₀) := by field_simp [h2ne]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hΦ2_le (by positivity)).trans_eq (by ring)

/-- **Uniform-error corollary**: if `‖G θ - Ghat θ‖ ≤ ε` `ψ₀`-almost everywhere (for `ε ≥ 0`), then
the Hellinger distance between the exact and surrogate Student-$t$ posteriors is linearly bounded
in `ε`. -/
theorem hellingerDist_weightedGibbsPosterior_isoStudentT_le_of_ae_norm_le
    {ψ₀ : Measure Θ} [NeZero ψ₀] [SigmaFinite ψ₀] {A : Θ → ℝ}
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (d : EuclideanSpace ℝ ι) {G Ghat : Θ → EuclideanSpace ℝ ι}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀) (hGhat_meas : AEStronglyMeasurable Ghat ψ₀)
    (h_unif : ∀ᵐ θ ∂ψ₀, ‖G θ - Ghat θ‖ ≤ ε) :
    let Z := weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G)
    hellingerDist
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G))
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Ghat)) ≤
      (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
        ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) *
        √(∫ θ, A θ ∂ψ₀) * ε := by
  intro Z
  have hA_nn : 0 ≤ᵐ[ψ₀] A := hA_pos.mono fun _ h ↦ h.le
  have hpt : ∀ᵐ θ ∂ψ₀, A θ * ‖G θ - Ghat θ‖ ^ 2 ≤ ε ^ 2 * A θ := by
    filter_upwards [hA_nn, h_unif] with θ (hAθ : 0 ≤ A θ) hθ
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθ 2) hAθ).trans_eq
      (mul_comm _ _)
  have h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀ := by
    refine (hA_int.const_mul (ε ^ 2)).mono'
      (hA_int.aestronglyMeasurable.mul ((hG_meas.sub hGhat_meas).norm.pow 2)) ?_
    filter_upwards [hA_nn, hpt] with θ (hAθ : 0 ≤ A θ) hθ
    rwa [Real.norm_of_nonneg (mul_nonneg hAθ (sq_nonneg _))]
  have h_sqrt_le : √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀) ≤ √(∫ θ, A θ ∂ψ₀) * ε := by
    have h1 := integral_mono_ae h_err_int (hA_int.const_mul (ε ^ 2)) hpt
    rw [integral_const_mul] at h1
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε, mul_comm])
  have hZ_pos : 0 < Z :=
    weightedGibbsPartition_pos hA_pos (integrable_isoStudentT_likelihood hα.le hβ d hA_int hG_meas)
  exact (hellingerDist_weightedGibbsPosterior_isoStudentT_le hα hβ d hA_pos hA_int hG_meas
    hGhat_meas h_err_int).trans ((mul_le_mul_of_nonneg_left h_sqrt_le (by positivity)).trans_eq
      (by ring))

/-- **Quantitative bounded-observable posterior expectation bound** for isotropic Student-$t$
weighted Gibbs posteriors. -/
theorem norm_integral_sub_integral_weightedGibbsPosterior_isoStudentT_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ₀ : Measure Θ} [NeZero ψ₀] [SigmaFinite ψ₀] {A : Θ → ℝ}
    {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G Ghat : Θ → EuclideanSpace ℝ ι}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀) (hGhat_meas : AEStronglyMeasurable Ghat ψ₀)
    (h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀)
    {f : Θ → E} (hf_meas : AEStronglyMeasurable f ψ₀) (hM : ∀ θ, ‖f θ‖ ≤ M) :
    let Z := weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G)
    ‖∫ θ, f θ ∂(weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G)) -
        ∫ θ, f θ ∂(weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Ghat))‖ ≤
      2 * M * ((1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
        ((α + (Fintype.card ι : ℝ) / 2) / √(2 * β)) *
        √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀)) := by
  intro Z
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos
      (integrable_isoStudentT_likelihood hα.le hβ d hA_int hG_meas)
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Ghat)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos
      (integrable_isoStudentT_likelihood hα.le hβ d hA_int hGhat_meas)
  have hM_nn : 0 ≤ M := by
    obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure
      (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G))
    exact (norm_nonneg (f θ₀)).trans (hM θ₀)
  exact (norm_integral_sub_integral_le_two_mul_hellingerDist
    (hf_meas.mono_ac (weightedGibbsPosterior_ac ψ₀ A _))
    (hf_meas.mono_ac (weightedGibbsPosterior_ac ψ₀ A _)) hM).trans
    (mul_le_mul_of_nonneg_left (hellingerDist_weightedGibbsPosterior_isoStudentT_le hα hβ d
      hA_pos hA_int hG_meas hGhat_meas h_err_int) (by positivity))

/-- **Filter convergence of Student-$t$ partition functions and Hellinger distances**: if
`∫ θ, A θ * ‖G θ - Gs k θ‖ ^ 2 ∂ψ₀ → 0` along a filter `l`, then the surrogate partition functions
converge to the exact partition function and the posterior Hellinger distance converges to `0`. -/
theorem tendsto_hellingerDist_weightedGibbsPosterior_isoStudentT
    {κ : Type*} {l : Filter κ} {ψ₀ : Measure Θ} [NeZero ψ₀] [SigmaFinite ψ₀]
    {A : Θ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} {Gs : κ → Θ → EuclideanSpace ℝ ι}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀)
    (hGs_meas : ∀ᶠ k in l, AEStronglyMeasurable (Gs k) ψ₀)
    (hGs_int : ∀ᶠ k in l, Integrable (fun θ ↦ A θ * ‖G θ - Gs k θ‖ ^ 2) ψ₀)
    (h_tendsto : Tendsto (fun k ↦ ∫ θ, A θ * ‖G θ - Gs k θ‖ ^ 2 ∂ψ₀) l (𝓝 0)) :
    Tendsto (fun k ↦ weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ Gs k)) l
        (𝓝 (weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G))) ∧
      Tendsto (fun k ↦ hellingerDist
          (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G))
          (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Gs k))) l (𝓝 0) := by
  have hsqrt_tend : Tendsto (fun k ↦ √(∫ θ, A θ * ‖G θ - Gs k θ‖ ^ 2 ∂ψ₀)) l (𝓝 0) := by
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp h_tendsto
  set L : ℝ := (α + (Fintype.card ι : ℝ) / 2) / √(2 * β)
  set Z : ℝ := weightedGibbsPartition ψ₀ A (isoStudentTPotential α β d ∘ G)
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hsqrt_tend.const_mul (√(∫ θ, A θ ∂ψ₀) * L))
    filter_upwards [hGs_meas, hGs_int] with k hk_meas hk_int
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_weightedGibbsPartition_isoStudentT_sub_le hα.le hβ d
      (hA_pos.mono fun _ h ↦ h.le) hA_int hG_meas hk_meas hk_int
  · let C := (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) * L
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ hellingerDist_nonneg _ _) ?_
      (by simpa using hsqrt_tend.const_mul C)
    filter_upwards [hGs_meas, hGs_int] with k hk_meas hk_int
    exact hellingerDist_weightedGibbsPosterior_isoStudentT_le hα hβ d hA_pos hA_int
      hG_meas hk_meas hk_int

/-- **Expectation convergence for bounded measurable observables** under isotropic Student-$t$
weighted Gibbs posteriors when the $A$-weighted $L^2(\psi_0)$ forward-map error vanishes along a
filter `l`. -/
theorem tendsto_integral_weightedGibbsPosterior_isoStudentT
    {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter κ} {ψ₀ : Measure Θ} [NeZero ψ₀] [SigmaFinite ψ₀]
    {A : Θ → ℝ} {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (d : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} {Gs : κ → Θ → EuclideanSpace ℝ ι}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hG_meas : AEStronglyMeasurable G ψ₀)
    (hGs_meas : ∀ᶠ k in l, AEStronglyMeasurable (Gs k) ψ₀)
    (hGs_int : ∀ᶠ k in l, Integrable (fun θ ↦ A θ * ‖G θ - Gs k θ‖ ^ 2) ψ₀)
    (h_tendsto : Tendsto (fun k ↦ ∫ θ, A θ * ‖G θ - Gs k θ‖ ^ 2 ∂ψ₀) l (𝓝 0))
    {f : Θ → E} (hf_meas : AEStronglyMeasurable f ψ₀) (hM : ∀ θ, ‖f θ‖ ≤ M) :
    Tendsto (fun k ↦ ∫ θ, f θ ∂(weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Gs k)))
      l (𝓝 (∫ θ, f θ ∂(weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G)))) := by
  have hH_tend := (tendsto_hellingerDist_weightedGibbsPosterior_isoStudentT hα hβ d hA_pos hA_int
    hG_meas hGs_meas hGs_int h_tendsto).2
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ G)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos
      (integrable_isoStudentT_likelihood hα.le hβ d hA_int hG_meas)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hH_tend.const_mul (2 * M))
  filter_upwards [hGs_meas] with k hk_meas
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential α β d ∘ Gs k)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos
      (integrable_isoStudentT_likelihood hα.le hβ d hA_int hk_meas)
  rw [norm_sub_rev]
  exact norm_integral_sub_integral_le_two_mul_hellingerDist
    (hf_meas.mono_ac (weightedGibbsPosterior_ac ψ₀ A _))
    (hf_meas.mono_ac (weightedGibbsPosterior_ac ψ₀ A _)) hM

end StudentTGibbsStability

/-! ### Nontriviality witness on `EuclideanSpace ℝ (Fin 2)` -/

section NontrivialWitness

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)` with $\alpha = \beta = 1$ and
prior measure $(\mathbb{R}, \mathrm{Leb}|_{[0, 1]})$: verifies exact Inverse-Gamma--Gaussian
marginalization to the bivariate Student-$t$ density $(2\pi)^{-1}(1 + \|x\|^2/2)^{-2}$, strict
positivity of the posterior Hellinger distance between $G(\theta) = (\theta, 0)$ and
$\widehat{G}(\theta) = (0, 0)$, and positivity and validity of the explicit Lipschitz stability
bound. -/
theorem exists_fin_two_normalInverseGamma_studentT_witness :
    let ψ₀ := (volume : Measure ℝ).restrict (Icc 0 1)
    let A : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then θ else 0)
    let Ghat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let d : EuclideanSpace ℝ (Fin 2) := 0
    let Z := weightedGibbsPartition ψ₀ A (isoStudentTPotential 1 1 d ∘ G)
    let C := (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
      ((1 + (Fintype.card (Fin 2) : ℝ) / 2) / √(2 * 1))
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ σ2 : ℝ, inverseGammaPDFReal 1 1 σ2 *
          multivariateGaussianPDFReal 0 (σ2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x =
        (1 / (2 * Real.pi)) * (1 + ‖x‖ ^ 2 / 2) ^ (-2 : ℝ)) ∧
      IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ G)) ∧
      IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ Ghat)) ∧
      0 < C ∧
      0 < hellingerDist
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ G))
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ Ghat)) ∧
      hellingerDist
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ G))
        (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ Ghat)) ≤
        C * √(∫ θ, A θ * ‖G θ - Ghat θ‖ ^ 2 ∂ψ₀) := by
  intro ψ₀ A G Ghat d Z C
  have : IsProbabilityMeasure ψ₀ := ⟨by simp [ψ₀, Real.volume_Icc]⟩
  have hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ := ae_of_all _ fun _ ↦ zero_lt_one
  have hA_int : Integrable A ψ₀ := integrable_const 1
  have hG_cont : Continuous G := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop)
  have hΦG_cont : Continuous (isoStudentTPotential 1 1 d ∘ G) :=
    (continuous_isoStudentTPotential zero_lt_one d).comp hG_cont
  have hΦGhat_cont : Continuous (isoStudentTPotential 1 1 d ∘ Ghat) :=
    (continuous_isoStudentTPotential zero_lt_one d).comp continuous_const
  have hL := integrable_isoStudentT_likelihood zero_le_one zero_lt_one d hA_int
    hG_cont.aestronglyMeasurable
  have hLhat := integrable_isoStudentT_likelihood zero_le_one zero_lt_one d (G := Ghat) hA_int
    continuous_const.aestronglyMeasurable
  have hZ_pos : 0 < Z := weightedGibbsPartition_pos hA_pos hL
  have hZhat_pos := weightedGibbsPartition_pos hA_pos hLhat
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ G)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos hL
  have : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A (isoStudentTPotential 1 1 d ∘ Ghat)) :=
    isProbabilityMeasure_weightedGibbsPosterior hA_pos hLhat
  have h_err_int : Integrable (fun θ ↦ A θ * ‖G θ - Ghat θ‖ ^ 2) ψ₀ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  refine ⟨?_, inferInstance, inferInstance, by dsimp [C]; positivity, ?_,
    hellingerDist_weightedGibbsPosterior_isoStudentT_le zero_lt_one zero_lt_one d
      hA_pos hA_int hG_cont.aestronglyMeasurable continuous_const.aestronglyMeasurable h_err_int⟩
  · intro x
    rw [integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal 0 Matrix.PosDef.one
        zero_lt_one zero_lt_one x,
      ← isoStudentTPDFReal_eq_multivariateTPDFReal zero_lt_one zero_lt_one,
      isoStudentTPDFReal_def, isoStudentTConst_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, mul_one]
    norm_num [Real.Gamma_one, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.Gamma_two]
  · refine lt_of_le_of_ne (hellingerDist_nonneg _ _) fun h ↦ ?_
    have heq := hellingerDist_eq_zero_iff.mp h.symm
    have h1 := Measure.rnDeriv_withDensity ψ₀
      (measurable_weightedGibbsDensity ψ₀ (A := A) measurable_const
        hΦG_cont.measurable).ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity ψ₀
      (measurable_weightedGibbsDensity ψ₀ (A := A) measurable_const
        hΦGhat_cont.measurable).ennreal_ofReal
    rw [weightedGibbsPosterior_def, weightedGibbsPosterior_def] at heq; rw [heq] at h1
    have hreal : weightedGibbsDensity ψ₀ A (isoStudentTPotential 1 1 d ∘ G) =ᵐ[ψ₀]
        weightedGibbsDensity ψ₀ A (isoStudentTPotential 1 1 d ∘ Ghat) := by
      filter_upwards [h1.symm.trans h2] with θ hθ
      have hnn : ∀ {Φ : ℝ → ℝ}, 0 < weightedGibbsPartition ψ₀ A Φ →
          0 ≤ weightedGibbsDensity ψ₀ A Φ θ := fun hZ' ↦ by
        rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
        exact mul_nonneg (inv_nonneg.mpr hZ'.le) (mul_nonneg zero_le_one (Real.exp_nonneg _))
      have htr := congrArg ENNReal.toReal hθ
      rwa [ENNReal.toReal_ofReal (hnn hZ_pos), ENNReal.toReal_ofReal (hnn hZhat_pos)] at htr
    have heqOn := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hreal
      (continuous_weightedGibbsDensity ψ₀ continuous_const hΦG_cont).continuousOn
      (continuous_weightedGibbsDensity ψ₀ continuous_const hΦGhat_cont).continuousOn
    have h0 := heqOn ⟨le_rfl, zero_le_one⟩; have h1' := heqOn ⟨zero_le_one, le_rfl⟩
    have hG0 : G 0 = 0 := by ext i; simp [G]
    have hG1_norm : ‖G 1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [G]
    have hΦ1 : 0 < (isoStudentTPotential 1 1 d ∘ G) 1 := by
      simp only [Function.comp_apply, isoStudentTPotential_def, d, zero_sub, norm_neg, hG1_norm,
        Fintype.card_fin, Nat.cast_ofNat]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, A, one_mul,
      Function.comp_apply, Ghat, d, isoStudentTPotential_self, neg_zero, Real.exp_zero,
      mul_one] at h0 h1'
    rw [hG0, isoStudentTPotential_self, neg_zero, Real.exp_zero, mul_one] at h0
    have hlt : Z⁻¹ * Real.exp (-(isoStudentTPotential 1 1 0 (G 1))) < Z⁻¹ := by
      simpa using mul_lt_mul_of_pos_left
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hΦ1)) (inv_pos.mpr hZ_pos)
    dsimp [Z] at hlt; linarith

end NontrivialWitness

end ProbabilityTheory
