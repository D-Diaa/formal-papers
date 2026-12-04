module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Hull
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Stochastic Search, Log-Expectation Score Gradients, and Natural-Gradient MPPI Equivalence

Domain-agnostic foundations for derivative-free stochastic search, score-function (log-derivative)
gradient identities, multivariate Gaussian location scores, covariance-preconditioned
natural-gradient / Model Predictive Path Integral ($\mathrm{MPPI}$) equivalence, shift-invariant
Boltzmann / softmax sample weights, and diminishing non-summable step-size schedules:

1. **Parametric log-expectation score-function identities**: normalized importance weights
   `Optimization.normalizedDensityWeight`, unit-mass normalization, and Banach-space Fréchet
   (`Optimization.hasFDerivAt_log_integral_mul`) and scalar 1D
   (`Optimization.hasDerivAt_log_integral_mul`) log-expectation score formulas.
2. **Multivariate Gaussian location score and natural-gradient MPPI equivalence**: location score
   and gradient of `TauCeti.Probability.multivariateGaussianPDFReal`
   (`Optimization.hasFDerivAt_multivariateGaussianPDFReal`,
   `Optimization.hasGradientAt_multivariateGaussianPDFReal`), precision coercivity and uniform
   Gaussian domination (`Optimization.exists_pos_norm_sq_le_inner_inv`,
   `Optimization.exists_integrable_fderiv_bound_multivariateGaussianPDFReal`), Gaussian
   log-expectation score and Fisher-preconditioned MPPI identities
   (`Optimization.hasFDerivAt_log_integral_multivariateGaussian`,
   `Optimization.hasGradientAt_log_integral_multivariateGaussian`,
   `Optimization.toEuclideanLin_cov_log_integral_grad`, `Optimization.mppiPreconditionedStep_eq`),
   unconditional exponential-shaping specializations (`exp (-J x / lam)`), and linear-map
   equivariance (`Optimization.mppiSampleUpdate`, `Optimization.linearMap_mppiUpdate_eq`).
3. **Finite-sample shifted Boltzmann / softmax weights**: `Optimization.shiftedBoltzmannWeight`,
   `Finset.softmax` equivalence, shift invariance, overflow/underflow bounds at `s.inf' hs J`
   (`Optimization.exp_neg_sub_min_le_one`, `Optimization.one_le_sum_exp_neg_sub_min`), and
   convex-hull enclosure (`Optimization.shiftedBoltzmannWeight_smul_mem_convexHull`).
4. **Diminishing non-summable step-size schedules and witnesses**:
   `Optimization.IsDiminishingNonSummableStepSize`, Robbins–Monro bridge
   (`ProbabilityTheory.IsRobbinsMonroStepSize.isDiminishingNonSummableStepSize`), polynomial window
   $p \in (0, 1]$, and concrete 2D anisotropic Gaussian (`diag(1, 4)`) and 3-sample witnesses.

## Main declarations

- `Optimization.normalizedDensityWeight`, `Optimization.normalizedDensityWeight_def`,
  `Optimization.normalizedDensityWeight_apply`, `Optimization.normalizedDensityWeight_nonneg`,
  `Optimization.integral_normalizedDensityWeight_mul_eq_one`,
  `Optimization.integral_normalizedDensityWeight_mul_eq_one_of_pos`,
  `Optimization.hasFDerivAt_integral_mul`, `Optimization.hasFDerivAt_log_integral_mul`,
  `Optimization.hasFDerivAt_log_integral_mul_normalized`, `Optimization.hasDerivAt_integral_mul`,
  `Optimization.hasDerivAt_log_integral_mul`,
  `Optimization.hasDerivAt_log_integral_mul_normalized`.
- `Optimization.hasFDerivAt_multivariateGaussianPDFReal`,
  `Optimization.hasGradientAt_multivariateGaussianPDFReal`,
  `Optimization.exists_pos_norm_sq_le_inner_inv`,
  `Optimization.exists_integrable_fderiv_bound_multivariateGaussianPDFReal`,
  `Optimization.hasFDerivAt_log_integral_multivariateGaussian`,
  `Optimization.hasGradientAt_log_integral_multivariateGaussian`,
  `Optimization.gradient_log_integral_multivariateGaussian`,
  `Optimization.toEuclideanLin_cov_log_integral_grad`,
  `Optimization.mppiPreconditionedStep_eq`, `Optimization.mppiPreconditionedStep_one_eq`.
- `Optimization.integral_exp_neg_div_pos_of_bddBelow`,
  `Optimization.integral_exp_neg_div_multivariateGaussian_pos`,
  `Optimization.integral_exp_neg_div_multivariateGaussian_pos_of_nonneg`,
  `Optimization.hasFDerivAt_log_integral_exp_multivariateGaussian`,
  `Optimization.hasGradientAt_log_integral_exp_multivariateGaussian`,
  `Optimization.toEuclideanLin_cov_log_integral_exp_grad`,
  `Optimization.toEuclideanLin_cov_log_integral_exp_grad_of_nonneg`,
  `Optimization.mppiPreconditionedStep_exp_eq`, `Optimization.mppiSampleUpdate`,
  `Optimization.mppiSampleUpdate_def`, `Optimization.mppiSampleUpdate_apply`,
  `Optimization.linearMap_mppiUpdate_finset_eq`, `Optimization.linearMap_mppiUpdate_eq`,
  `Optimization.linearMap_mppiSampleUpdate_eq`.
- `Optimization.shiftedBoltzmannWeight`, `Optimization.shiftedBoltzmannWeight_def`,
  `Optimization.shiftedBoltzmannWeight_apply`,
  `Optimization.shiftedBoltzmannWeight_eq_softmax_sub`,
  `Optimization.shiftedBoltzmannWeight_eq_softmax`,
  `Optimization.shiftedBoltzmannWeight_shift_invariance`,
  `Optimization.shiftedBoltzmannWeight_shift_invariance_apply`,
  `Optimization.shiftedBoltzmannWeight_nonneg`, `Optimization.shiftedBoltzmannWeight_pos`,
  `Optimization.shiftedBoltzmannWeight_le_one`, `Optimization.sum_shiftedBoltzmannWeight_eq_one`,
  `Optimization.isSimplexWeightOn_shiftedBoltzmannWeight`, `Optimization.exp_neg_sub_min_pos`,
  `Optimization.exp_neg_sub_min_le_one`, `Optimization.exp_neg_sub_min_mem_Ioc`,
  `Optimization.one_le_sum_exp_neg_sub_min`, `Optimization.sum_exp_neg_sub_min_le_card`,
  `Optimization.shiftedBoltzmannWeight_smul_mem_convexHull`.
- `Optimization.IsDiminishingNonSummableStepSize`,
  `Optimization.isDiminishingNonSummableStepSize_def`,
  `Optimization.isDiminishingNonSummableStepSize_iff`,
  `Optimization.IsDiminishingNonSummableStepSize.pos`,
  `Optimization.IsDiminishingNonSummableStepSize.nonneg`,
  `Optimization.IsDiminishingNonSummableStepSize.tendsto_zero`,
  `Optimization.IsDiminishingNonSummableStepSize.not_summable`,
  `Optimization.IsDiminishingNonSummableStepSize.tendsto_stepClock_atTop`,
  `Optimization.IsDiminishingNonSummableStepSize.const_mul`,
  `Optimization.IsDiminishingNonSummableStepSize.shift`,
  `ProbabilityTheory.IsRobbinsMonroStepSize.isDiminishingNonSummableStepSize`,
  `Optimization.isDiminishingNonSummableStepSize_polyStepSize_iff`,
  `Optimization.isDiminishingNonSummableStepSize_one_div_succ`,
  `Optimization.isDiminishingNonSummableStepSize_one_div_sqrt_succ`,
  `Optimization.not_isDiminishingNonSummableStepSize_const_one`,
  `Optimization.not_isDiminishingNonSummableStepSize_one_div_sq_succ`,
  `Optimization.witness_anisotropic_mppi_fin2`,
  `Optimization.witness_shiftedBoltzmann_overflow_guard_fin3`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Optimization

/-! ### Section 1: Parametric log-expectation score-function identities -/

section ParametricScore

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace E]

/-- Normalized importance weight $w(x) = (\int f(y) p_0(y)\, d\mu(y))^{-1} f(x)$ associated with
an objective `f : E → ℝ` and baseline density `p₀ : E → ℝ` under measure `μ`. -/
def normalizedDensityWeight (μ : Measure E) (f p₀ : E → ℝ) (x : E) : ℝ :=
  (∫ y, f y * p₀ y ∂μ)⁻¹ * f x

/-- Function-level definitional expansion of `Optimization.normalizedDensityWeight`. -/
theorem normalizedDensityWeight_def (μ : Measure E) (f p₀ : E → ℝ) :
    normalizedDensityWeight μ f p₀ = fun x ↦ (∫ y, f y * p₀ y ∂μ)⁻¹ * f x := rfl

/-- Pointwise evaluation formula for `Optimization.normalizedDensityWeight`. -/
@[simp, grind =]
theorem normalizedDensityWeight_apply (μ : Measure E) (f p₀ : E → ℝ) (x : E) :
    normalizedDensityWeight μ f p₀ x = (∫ y, f y * p₀ y ∂μ)⁻¹ * f x := rfl

/-- `normalizedDensityWeight` is nonnegative at `x` whenever `0 ≤ f x` and the normalizing integral
is nonnegative. -/
theorem normalizedDensityWeight_nonneg {μ : Measure E} {f p₀ : E → ℝ} {x : E}
    (hf : 0 ≤ f x) (h_int : 0 ≤ ∫ y, f y * p₀ y ∂μ) :
    0 ≤ normalizedDensityWeight μ f p₀ x :=
  mul_nonneg (inv_nonneg.mpr h_int) hf

/-- Whenever `∫ y, f y * p₀ y ∂μ ≠ 0`, `normalizedDensityWeight μ f p₀ x * p₀ x` integrates to
`1` against `μ`. -/
theorem integral_normalizedDensityWeight_mul_eq_one {μ : Measure E} {f p₀ : E → ℝ}
    (hne : ∫ y, f y * p₀ y ∂μ ≠ 0) :
    ∫ x, normalizedDensityWeight μ f p₀ x * p₀ x ∂μ = 1 := by
  simp_rw [normalizedDensityWeight_apply, mul_assoc]
  rw [integral_const_mul, inv_mul_cancel₀ hne]

/-- Whenever `0 < ∫ y, f y * p₀ y ∂μ`, `normalizedDensityWeight μ f p₀ x * p₀ x` integrates to
`1` against `μ`. -/
theorem integral_normalizedDensityWeight_mul_eq_one_of_pos {μ : Measure E} {f p₀ : E → ℝ}
    (hpos : 0 < ∫ y, f y * p₀ y ∂μ) :
    ∫ x, normalizedDensityWeight μ f p₀ x * p₀ x ∂μ = 1 :=
  integral_normalizedDensityWeight_mul_eq_one hpos.ne'

/-- Score-function differentiation under the integral sign: if `p · x` is differentiable on a
neighborhood `s ∈ 𝓝 θ₀` with `HasFDerivAt (p · x) (p θ₀ x • score x) θ₀` and uniformly dominated
`fderiv` norm `‖fderiv ℝ (fun θ ↦ f x * p θ x) θ‖ ≤ bound x` on `s`, then
`θ ↦ ∫ x, f x * p θ x ∂μ` has Fréchet derivative `∫ x, (f x * p θ₀ x) • score x ∂μ` at `θ₀`. -/
theorem hasFDerivAt_integral_mul {μ : Measure E} {p : Θ → E → ℝ} {f : E → ℝ}
    {score : E → Θ →L[ℝ] ℝ} {bound : E → ℝ} {s : Set Θ} {θ₀ : Θ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_int : Integrable (fun x ↦ f x * p θ₀ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ (f x * p θ₀ x) • score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ f x * p θ' x) θ‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_score : ∀ᵐ x ∂μ, HasFDerivAt (fun θ ↦ p θ x) (p θ₀ x • score x) θ₀) :
    HasFDerivAt (fun θ ↦ ∫ x, f x * p θ x ∂μ) (∫ x, (f x * p θ₀ x) • score x ∂μ) θ₀ := by
  classical
  let F' : Θ → E → Θ →L[ℝ] ℝ := fun θ x ↦
    if θ = θ₀ then (f x * p θ₀ x) • score x else fderiv ℝ (fun θ' ↦ f x * p θ' x) θ
  have hF'0 : F' θ₀ = fun x ↦ (f x * p θ₀ x) • score x := by ext x v; simp [F']
  have h_hasFDeriv : ∀ᵐ x ∂μ, ∀ θ ∈ s, HasFDerivAt (fun θ' ↦ f x * p θ' x) (F' θ x) θ := by
    filter_upwards [h_diff, h_score] with x hdx hsx θ hθ
    dsimp only [F']
    split_ifs with hθ0
    · subst hθ0
      simpa only [smul_smul] using hsx.const_mul (f x)
    · exact ((hdx θ hθ).const_mul (f x)).hasFDerivAt
  have h_fderiv_le : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖F' θ x‖ ≤ bound x := by
    filter_upwards [h_hasFDeriv, h_bound] with x hfx hbx θ hθ
    rw [← (hfx θ hθ).fderiv]
    exact hbx θ hθ
  rw [← hF'0]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs h_meas h_int
    (hF'0 ▸ h_score_meas) h_fderiv_le h_bound_int h_hasFDeriv

/-- **Parametric log-expectation score-function gradient identity**: under dominated
differentiation of `θ ↦ f x * p θ x` on `s ∈ 𝓝 θ₀`, score identity
`HasFDerivAt (fun θ ↦ p θ x) (p θ₀ x • score x) θ₀`, and strict positivity
`0 < ∫ x, f x * p θ₀ x ∂μ`, `θ ↦ Real.log (∫ x, f x * p θ x ∂μ)` has Fréchet derivative
`(∫ x, f x * p θ₀ x ∂μ)⁻¹ • ∫ x, (f x * p θ₀ x) • score x ∂μ` at `θ₀`. -/
theorem hasFDerivAt_log_integral_mul {μ : Measure E} {p : Θ → E → ℝ} {f : E → ℝ}
    {score : E → Θ →L[ℝ] ℝ} {bound : E → ℝ} {s : Set Θ} {θ₀ : Θ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ (f x * p θ₀ x) • score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ f x * p θ' x) θ‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_pos : 0 < ∫ x, f x * p θ₀ x ∂μ)
    (h_score : ∀ᵐ x ∂μ, HasFDerivAt (fun θ ↦ p θ x) (p θ₀ x • score x) θ₀) :
    HasFDerivAt (fun θ ↦ Real.log (∫ x, f x * p θ x ∂μ))
      ((∫ x, f x * p θ₀ x ∂μ)⁻¹ • ∫ x, (f x * p θ₀ x) • score x ∂μ) θ₀ := by
  have h_int : Integrable (fun x ↦ f x * p θ₀ x) μ := by
    by_contra hni
    rw [integral_undef hni] at h_pos
    exact lt_irrefl 0 h_pos
  exact (hasFDerivAt_integral_mul hs h_meas h_int h_score_meas h_diff h_bound h_bound_int
    h_score).log h_pos.ne'

/-- Normalized-weight form of `Optimization.hasFDerivAt_log_integral_mul`, expressing the Fréchet
derivative as `∫ x, (normalizedDensityWeight μ f (p θ₀) x * p θ₀ x) • score x ∂μ`. -/
theorem hasFDerivAt_log_integral_mul_normalized {μ : Measure E} {p : Θ → E → ℝ} {f : E → ℝ}
    {score : E → Θ →L[ℝ] ℝ} {bound : E → ℝ} {s : Set Θ} {θ₀ : Θ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ (f x * p θ₀ x) • score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ f x * p θ' x) θ‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_pos : 0 < ∫ x, f x * p θ₀ x ∂μ)
    (h_score : ∀ᵐ x ∂μ, HasFDerivAt (fun θ ↦ p θ x) (p θ₀ x • score x) θ₀) :
    HasFDerivAt (fun θ ↦ Real.log (∫ x, f x * p θ x ∂μ))
      (∫ x, (normalizedDensityWeight μ f (p θ₀) x * p θ₀ x) • score x ∂μ) θ₀ := by
  have hlog := hasFDerivAt_log_integral_mul hs h_meas h_score_meas h_diff h_bound h_bound_int
    h_pos h_score
  rw [← integral_smul] at hlog
  refine hlog.congr_fderiv (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [normalizedDensityWeight_apply, smul_smul, mul_assoc]

/-- One-dimensional score-function differentiation under the integral sign for `p : ℝ → E → ℝ`. -/
theorem hasDerivAt_integral_mul {μ : Measure E} {p : ℝ → E → ℝ} {f : E → ℝ}
    {score bound : E → ℝ} {s : Set ℝ} {θ₀ : ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_int : Integrable (fun x ↦ f x * p θ₀ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ f x * p θ₀ x * score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, |deriv (fun θ' ↦ f x * p θ' x) θ| ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_score : ∀ᵐ x ∂μ, HasDerivAt (fun θ ↦ p θ x) (p θ₀ x * score x) θ₀) :
    HasDerivAt (fun θ ↦ ∫ x, f x * p θ x ∂μ) (∫ x, f x * p θ₀ x * score x ∂μ) θ₀ := by
  classical
  let F' : ℝ → E → ℝ := fun θ x ↦
    if θ = θ₀ then f x * p θ₀ x * score x else deriv (fun θ' ↦ f x * p θ' x) θ
  have hF'0 : F' θ₀ = fun x ↦ f x * p θ₀ x * score x := by ext x; simp [F']
  have h_hasDeriv : ∀ᵐ x ∂μ, ∀ θ ∈ s, HasDerivAt (fun θ' ↦ f x * p θ' x) (F' θ x) θ := by
    filter_upwards [h_diff, h_score] with x hdx hsx θ hθ
    dsimp only [F']
    split_ifs with hθ0
    · subst hθ0
      simpa only [mul_assoc] using hsx.const_mul (f x)
    · exact ((hdx θ hθ).const_mul (f x)).hasDerivAt
  have h_deriv_le : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖F' θ x‖ ≤ bound x := by
    filter_upwards [h_hasDeriv, h_bound] with x hfx hbx θ hθ
    rw [Real.norm_eq_abs, ← (hfx θ hθ).deriv]
    exact hbx θ hθ
  rw [← hF'0]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas h_int
    (hF'0 ▸ h_score_meas) h_deriv_le h_bound_int h_hasDeriv).2

/-- One-dimensional scalar `HasDerivAt` version of the parametric log-expectation score-function
identity. -/
theorem hasDerivAt_log_integral_mul {μ : Measure E} {p : ℝ → E → ℝ} {f : E → ℝ}
    {score bound : E → ℝ} {s : Set ℝ} {θ₀ : ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ f x * p θ₀ x * score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, |deriv (fun θ' ↦ f x * p θ' x) θ| ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_pos : 0 < ∫ x, f x * p θ₀ x ∂μ)
    (h_score : ∀ᵐ x ∂μ, HasDerivAt (fun θ ↦ p θ x) (p θ₀ x * score x) θ₀) :
    HasDerivAt (fun θ ↦ Real.log (∫ x, f x * p θ x ∂μ))
      ((∫ x, f x * p θ₀ x ∂μ)⁻¹ * ∫ x, f x * p θ₀ x * score x ∂μ) θ₀ := by
  have h_int : Integrable (fun x ↦ f x * p θ₀ x) μ := by
    by_contra hni
    rw [integral_undef hni] at h_pos
    exact lt_irrefl 0 h_pos
  have hd := (hasDerivAt_integral_mul hs h_meas h_int h_score_meas h_diff h_bound h_bound_int
    h_score).log h_pos.ne'
  rwa [div_eq_inv_mul] at hd

/-- Normalized-weight form of `Optimization.hasDerivAt_log_integral_mul`. -/
theorem hasDerivAt_log_integral_mul_normalized {μ : Measure E} {p : ℝ → E → ℝ} {f : E → ℝ}
    {score bound : E → ℝ} {s : Set ℝ} {θ₀ : ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ f x * p θ x) μ)
    (h_score_meas : AEStronglyMeasurable (fun x ↦ f x * p θ₀ x * score x) μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ p θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, |deriv (fun θ' ↦ f x * p θ' x) θ| ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_pos : 0 < ∫ x, f x * p θ₀ x ∂μ)
    (h_score : ∀ᵐ x ∂μ, HasDerivAt (fun θ ↦ p θ x) (p θ₀ x * score x) θ₀) :
    HasDerivAt (fun θ ↦ Real.log (∫ x, f x * p θ x ∂μ))
      (∫ x, normalizedDensityWeight μ f (p θ₀) x * p θ₀ x * score x ∂μ) θ₀ := by
  have hd := hasDerivAt_log_integral_mul hs h_meas h_score_meas h_diff h_bound h_bound_int
    h_pos h_score
  rw [← integral_const_mul] at hd
  refine hd.congr_deriv (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [normalizedDensityWeight_apply]
  ring

end ParametricScore

/-! ### Section 2: Multivariate Gaussian location score and natural-gradient MPPI equivalence -/

section ExponentialBounds

private lemma exists_abs_exp_neg_div_le_of_bddBelow {E : Type*} {J : E → ℝ}
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ M, ∀ x, |Real.exp (-J x / lam)| ≤ M := by
  obtain ⟨B, hB⟩ := hJ_bdd
  refine ⟨Real.exp (-B / lam), fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hB ⟨x, rfl⟩)) hlam.le)

/-- Under any probability measure `ν`, if `J : E → ℝ` is measurable and bounded below and
`0 < lam`, then `x ↦ Real.exp (-J x / lam)` has strictly positive integral
`0 < ∫ x, Real.exp (-J x / lam) ∂ν`. -/
theorem integral_exp_neg_div_pos_of_bddBelow {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {J : E → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ x, Real.exp (-J x / lam) ∂ν := by
  obtain ⟨M, hM⟩ := exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd hlam
  have h_int : Integrable (fun x ↦ Real.exp (-J x / lam)) ν :=
    (integrable_const M).mono'
      (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) h_int]
  have hsupp : Function.support (fun x ↦ Real.exp (-J x / lam)) = Set.univ := by
    ext x
    simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  exact one_pos

end ExponentialBounds

section GaussianMPPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, star_trivial, mul_comm]

private lemma isSymmetric_toEuclideanLin_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hA

private lemma inner_toEuclideanLin_comm_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [← isSymmetric_toEuclideanLin_of_isHermitian hA x y, real_inner_comm]

/-- **Multivariate Gaussian location score**: for positive-definite covariance `S`, the real
density `μ ↦ multivariateGaussianPDFReal μ S x` has Fréchet derivative
`multivariateGaussianPDFReal μ₀ S x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ₀))` at `μ₀`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x μ₀ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun μ ↦ multivariateGaussianPDFReal μ S x)
      (multivariateGaussianPDFReal μ₀ S x • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ₀))) μ₀ := by
  have hSinv_sym : S⁻¹.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_of_isHermitian hS.inv.isHermitian
  have hsub : HasFDerivAt (fun μ : EuclideanSpace ℝ ι ↦ x - μ)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) μ₀ :=
    (hasFDerivAt_id μ₀).const_sub x
  have hlin : HasFDerivAt (fun μ : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (x - μ))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹)) μ₀ := by
    have hc := (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).hasFDerivAt.comp μ₀ hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
      Matrix.toEuclideanCLM_apply] using hc
  have hquad : HasFDerivAt
      (fun μ : EuclideanSpace ℝ ι ↦ -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2)
      (innerSL ℝ (S⁻¹.toEuclideanLin (x - μ₀))) μ₀ := by
    have hscaled : HasFDerivAt
        (fun μ : EuclideanSpace ℝ ι ↦
          (-1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ)
        ((-1 / 2 : ℝ) •
          ((fderivInnerCLM ℝ (x - μ₀, S⁻¹.toEuclideanLin (x - μ₀))).comp
            ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
              (-(Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹))))) μ₀ :=
      (hsub.inner ℝ hlin).const_mul (-1 / 2 : ℝ)
    have hfun : (fun μ : EuclideanSpace ℝ ι ↦
          (-1 / 2 : ℝ) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ) =
        fun μ ↦ -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2 := by
      ext μ; ring
    rw [hfun] at hscaled
    refine hscaled.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      neg_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
      inner_neg_right, inner_neg_left, smul_eq_mul, innerSL_apply_apply]
    rw [← hSinv_sym (x - μ₀) v, real_inner_comm v (S⁻¹.toEuclideanLin (x - μ₀))]
    ring
  have hexp : HasFDerivAt
      (fun μ : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2))
      (Real.exp (-⟪x - μ₀, S⁻¹.toEuclideanLin (x - μ₀)⟫_ℝ / 2) •
        innerSL ℝ (S⁻¹.toEuclideanLin (x - μ₀))) μ₀ :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt μ₀ hquad
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hpdf : (fun μ : EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal μ S x) =
      fun μ ↦ c * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2) := by
    ext μ; exact congrFun (multivariateGaussianPDFReal_def μ S) x
  rw [hpdf]
  refine (hexp.const_mul c).congr_fderiv ?_
  rw [smul_smul, ← congrFun (multivariateGaussianPDFReal_def μ₀ S) x]

/-- Hilbert-space location gradient `HasGradientAt` of `multivariateGaussianPDFReal` at `μ₀` when
`S` is positive definite. -/
theorem hasGradientAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x μ₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun μ ↦ multivariateGaussianPDFReal μ S x)
      (multivariateGaussianPDFReal μ₀ S x • S⁻¹.toEuclideanLin (x - μ₀)) μ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_multivariateGaussianPDFReal hS x μ₀).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- Coercivity of the precision quadratic form: for any positive-definite matrix `S`, there exists
`c > 0` such that `c * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ` for all `v : EuclideanSpace ℝ ι`. -/
theorem exists_pos_norm_sq_le_inner_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let u₀ : EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ i₀
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by simp [u₀]
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := isCompact_sphere 0 1
    have hcont : ContinuousOn (fun v : EuclideanSpace ℝ ι ↦ ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ)
        (Metric.sphere 0 1) := by
      have hc : Continuous (fun v : EuclideanSpace ℝ ι ↦
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ v⟫_ℝ) :=
        continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous
      simpa only [Matrix.toEuclideanCLM_apply] using hc.continuousOn
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn ⟨u₀, hu₀_mem⟩ hcont
    have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
    have hv₀_ne : v₀.ofLp ≠ 0 := by
      intro h0
      have hv0 : v₀ = 0 := by ext i; exact congrFun h0 i
      simp [hv0] at hv₀_norm
    have hc_pos : 0 < ⟪v₀, S⁻¹.toEuclideanLin v₀⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact hS.inv.dotProduct_mulVec_pos hv₀_ne
    refine ⟨⟪v₀, S⁻¹.toEuclideanLin v₀⟫_ℝ, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hmin : ⟪v₀, S⁻¹.toEuclideanLin v₀⟫_ℝ ≤ ⟪w, S⁻¹.toEuclideanLin w⟫_ℝ :=
        hv₀_min hw_mem
      have hw_eq : ⟪w, S⁻¹.toEuclideanLin w⟫_ℝ =
          (‖v‖ ^ 2)⁻¹ * ⟪v, S⁻¹.toEuclideanLin v⟫_ℝ := by
        simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      rw [hw_eq] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hvn.ne'), one_mul] at hmul
      exact hmul
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv0 : v = 0 := by ext i; exact (hι ⟨i⟩).elim
    simp [hv0]

private lemma inv_two_smul_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ((2 : ℝ) • S)⁻¹ = (2⁻¹ : ℝ) • S⁻¹ := by
  have hS₂ : ((2 : ℝ) • S).PosDef := hS.smul two_pos
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hAB : ((2 : ℝ) • S) * ((2⁻¹ : ℝ) • S⁻¹) = 1 := by
    rw [smul_mul_smul_comm, hSS]
    norm_num
  have hAA : ((2 : ℝ) • S)⁻¹ * ((2 : ℝ) • S) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne')
  calc
    ((2 : ℝ) • S)⁻¹ = ((2 : ℝ) • S)⁻¹ * (((2 : ℝ) • S) * ((2⁻¹ : ℝ) • S⁻¹)) := by
      rw [hAB, mul_one]
    _ = (((2 : ℝ) • S)⁻¹ * ((2 : ℝ) • S)) * ((2⁻¹ : ℝ) • S⁻¹) := (mul_assoc _ _ _).symm
    _ = (2⁻¹ : ℝ) • S⁻¹ := by rw [hAA, one_mul]

private lemma quadratic_shift_lower_bound {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u δ : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ - ⟪δ, S⁻¹.toEuclideanLin δ⟫_ℝ ≤
      ⟪u - δ, S⁻¹.toEuclideanLin (u - δ)⟫_ℝ := by
  have hcomm := inner_toEuclideanLin_comm_of_isHermitian hS.inv.isHermitian
  have hnn : 0 ≤ ⟪u - (2 : ℝ) • δ, S⁻¹.toEuclideanLin (u - (2 : ℝ) • δ)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hS.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hid : ⟪u - δ, S⁻¹.toEuclideanLin (u - δ)⟫_ℝ -
      ((1 / 2 : ℝ) * ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ - ⟪δ, S⁻¹.toEuclideanLin δ⟫_ℝ) =
      (1 / 2 : ℝ) * ⟪u - (2 : ℝ) • δ, S⁻¹.toEuclideanLin (u - (2 : ℝ) • δ)⟫_ℝ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [hcomm δ u]
    ring
  linarith

/-- **Uniform integrable domination for Gaussian location derivatives**: for positive-definite `S`,
reference mean `μ₀`, and any `f : EuclideanSpace ℝ ι → ℝ` bounded by `|f x| ≤ M`, there exists a
Lebesgue-integrable `bound : EuclideanSpace ℝ ι → ℝ` dominating
`‖fderiv ℝ (fun μ' ↦ f x * multivariateGaussianPDFReal μ' S x) μ‖` for all `x` and all
`μ ∈ Metric.ball μ₀ 1`. -/
theorem exists_integrable_fderiv_bound_multivariateGaussianPDFReal {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) :
    ∃ bound : EuclideanSpace ℝ ι → ℝ, Integrable bound volume ∧
      ∀ x, ∀ μ ∈ Metric.ball μ₀ 1,
        ‖fderiv ℝ (fun μ' ↦ f x * multivariateGaussianPDFReal μ' S x) μ‖ ≤ bound x := by
  let S₂ : Matrix ι ι ℝ := (2 : ℝ) • S
  have hS₂ : S₂.PosDef := hS.smul two_pos
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let c₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let c₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2)
  have hc₁_nonneg : 0 ≤ c₁ :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  have hc₂_pos : 0 < c₂ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS₂.det_pos _)
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let K : ℝ := M' * ‖L‖ * (c₁ / c₂) * Real.exp (‖L‖ / 2)
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ K * (multivariateGaussianPDFReal μ₀ S₂ x * (‖x - μ₀‖ + 1))
  have h_id_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - μ₀‖ + 1)
      (multivariateGaussian μ₀ S₂) :=
    ((IsGaussian.integrable_id (μ := multivariateGaussian μ₀ S₂)).sub
      (integrable_const μ₀)).norm.add (integrable_const 1)
  have h_vol_int : Integrable
      (fun x ↦ multivariateGaussianPDFReal μ₀ S₂ x * (‖x - μ₀‖ + 1)) volume := by
    rw [multivariateGaussian_eq_withDensity hS₂ μ₀, multivariateGaussianPDF_def,
      integrable_withDensity_ofReal_iff (measurable_multivariateGaussianPDFReal μ₀ S₂).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg μ₀ S₂))] at h_id_int
    simpa only [smul_eq_mul] using h_id_int
  refine ⟨bound, h_vol_int.const_mul K, fun x μ hμ ↦ ?_⟩
  have hμ_dist : ‖μ - μ₀‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hμ
    exact hμ.le
  have hdf : fderiv ℝ (fun μ' ↦ f x * multivariateGaussianPDFReal μ' S x) μ =
      (f x * multivariateGaussianPDFReal μ S x) • innerSL ℝ (S⁻¹.toEuclideanLin (x - μ)) := by
    simpa only [smul_smul] using
      ((hasFDerivAt_multivariateGaussianPDFReal hS x μ).const_mul (f x)).fderiv
  rw [hdf, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (multivariateGaussianPDFReal_nonneg μ S x)]
  have h_inner_norm : ‖innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))‖ ≤ ‖L‖ * (‖x - μ₀‖ + 1) := by
    have hiso : ‖innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))‖ = ‖S⁻¹.toEuclideanLin (x - μ)‖ :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι)).norm_map _
    have htri : ‖x - μ‖ ≤ ‖x - μ₀‖ + 1 := by
      calc
        ‖x - μ‖ = ‖(x - μ₀) - (μ - μ₀)‖ := by congr 1; abel
        _ ≤ ‖x - μ₀‖ + ‖μ - μ₀‖ := norm_sub_le _ _
        _ ≤ ‖x - μ₀‖ + 1 := by linarith
    rw [hiso]
    exact (L.le_opNorm (x - μ)).trans (mul_le_mul_of_nonneg_left htri (norm_nonneg L))
  have h_pdf_bound : multivariateGaussianPDFReal μ S x ≤
      (c₁ / c₂) * Real.exp (‖L‖ / 2) * multivariateGaussianPDFReal μ₀ S₂ x := by
    have hq := quadratic_shift_lower_bound hS (x - μ₀) (μ - μ₀)
    rw [show (x - μ₀) - (μ - μ₀) = x - μ by abel] at hq
    have hδ_le : ⟪μ - μ₀, S⁻¹.toEuclideanLin (μ - μ₀)⟫_ℝ ≤ ‖L‖ := by
      calc
        ⟪μ - μ₀, S⁻¹.toEuclideanLin (μ - μ₀)⟫_ℝ ≤
            ‖μ - μ₀‖ * ‖L (μ - μ₀)‖ := real_inner_le_norm _ _
        _ ≤ 1 * (‖L‖ * 1) := by
            refine mul_le_mul hμ_dist ?_ (norm_nonneg _) zero_le_one
            exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hμ_dist (norm_nonneg L))
        _ = ‖L‖ := by ring
    have hexp_arg : -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2 ≤
        ‖L‖ / 2 + -⟪x - μ₀, S₂⁻¹.toEuclideanLin (x - μ₀)⟫_ℝ / 2 := by
      have hS₂_inv : S₂⁻¹ = (2⁻¹ : ℝ) • S⁻¹ := inv_two_smul_posDef hS
      rw [hS₂_inv, map_smul, LinearMap.smul_apply, inner_smul_right]
      linarith
    rw [congrFun (multivariateGaussianPDFReal_def μ S) x,
      congrFun (multivariateGaussianPDFReal_def μ₀ S₂) x]
    calc
      c₁ * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫_ℝ / 2)
        ≤ c₁ * Real.exp (‖L‖ / 2 + -⟪x - μ₀, S₂⁻¹.toEuclideanLin (x - μ₀)⟫_ℝ / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hc₁_nonneg
      _ = (c₁ / c₂) * Real.exp (‖L‖ / 2) *
            (c₂ * Real.exp (-⟪x - μ₀, S₂⁻¹.toEuclideanLin (x - μ₀)⟫_ℝ / 2)) := by
          rw [Real.exp_add]
          field_simp [hc₂_pos.ne']
  have hf_le : |f x| ≤ M' := (hf_bdd x).trans (le_max_left M 0)
  calc
    |f x| * multivariateGaussianPDFReal μ S x * ‖innerSL ℝ (S⁻¹.toEuclideanLin (x - μ))‖
      ≤ M' * ((c₁ / c₂) * Real.exp (‖L‖ / 2) * multivariateGaussianPDFReal μ₀ S₂ x) *
          (‖L‖ * (‖x - μ₀‖ + 1)) := by
        refine mul_le_mul ?_ h_inner_norm (norm_nonneg _) ?_
        · exact mul_le_mul hf_le h_pdf_bound (multivariateGaussianPDFReal_nonneg μ S x) hM'_nonneg
        · exact mul_nonneg hM'_nonneg (mul_nonneg (mul_nonneg
            (div_nonneg hc₁_nonneg hc₂_pos.le) (Real.exp_nonneg _))
            (multivariateGaussianPDFReal_nonneg μ₀ S₂ x))
    _ = bound x := by dsimp [bound, K]; ring

private lemma integral_multivariateGaussian_eq_volume {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → F) :
    ∫ x, g x ∂multivariateGaussian μ S =
      ∫ x, multivariateGaussianPDFReal μ S x • g x ∂volume := by
  rw [multivariateGaussian_eq_withDensity hS μ, multivariateGaussianPDF_def,
    integral_withDensity_ofReal (measurable_multivariateGaussianPDFReal μ S).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg μ S))]

private lemma integrable_smul_sub_multivariateGaussian {S : Matrix ι ι ℝ}
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (c : ℝ) :
    Integrable (fun x ↦ (c * f x) • (x - μ₀)) (multivariateGaussian μ₀ S) := by
  let C : ℝ := |c| * max M 0
  have h_dom : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * ‖x - μ₀‖)
      (multivariateGaussian μ₀ S) :=
    (((IsGaussian.integrable_id (μ := multivariateGaussian μ₀ S)).sub
      (integrable_const μ₀)).norm).const_mul C
  refine h_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((measurable_const.mul hf_meas).smul
      (measurable_id.sub measurable_const)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left ((hf_bdd x).trans (le_max_left M 0)) (abs_nonneg c)

private lemma integrable_smul_id_multivariateGaussian {S : Matrix ι ι ℝ}
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (c : ℝ) :
    Integrable (fun x ↦ (c * f x) • x) (multivariateGaussian μ₀ S) := by
  let C : ℝ := |c| * max M 0
  have h_dom : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * ‖x‖)
      (multivariateGaussian μ₀ S) :=
    ((IsGaussian.integrable_id (μ := multivariateGaussian μ₀ S)).norm).const_mul C
  refine h_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((measurable_const.mul hf_meas).smul measurable_id).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left ((hf_bdd x).trans (le_max_left M 0)) (abs_nonneg c)

/-- **Gaussian MPPI Log-Expectation Score Theorem (`HasFDerivAt`)**: for positive-definite `S` and
measurable bounded `f : EuclideanSpace ℝ ι → ℝ` with `0 < ∫ x, f x ∂multivariateGaussian μ₀ S`,
`μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)` is Fréchet-differentiable at `μ₀` with
derivative
`innerSL ℝ (S⁻¹.toEuclideanLin (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S))`, where
`η = ∫ x, f x ∂multivariateGaussian μ₀ S`. -/
theorem hasFDerivAt_log_integral_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    HasFDerivAt (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S))
      (innerSL ℝ (S⁻¹.toEuclideanLin
        (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S))) μ₀ := by
  intro η
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨bound, hbound_int, hbound⟩ :=
    exists_integrable_fderiv_bound_multivariateGaussianPDFReal hS μ₀ hM
  let p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun μ x ↦ multivariateGaussianPDFReal μ S x
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (innerSL ℝ).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹)
  let score : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun x ↦ L (x - μ₀)
  have hfun : (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)) =
      fun μ ↦ Real.log (∫ x, f x * p μ x ∂volume) := by
    ext μ; congr 1
    rw [integral_multivariateGaussian_eq_volume hS μ f]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [p, smul_eq_mul, mul_comm])
  have hη_eq : η = ∫ x, f x * p μ₀ x ∂volume := by
    dsimp [η]
    rw [integral_multivariateGaussian_eq_volume hS μ₀ f]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [p, smul_eq_mul, mul_comm])
  have h_pos_vol : 0 < ∫ x, f x * p μ₀ x ∂volume := hη_eq ▸ h_pos
  have h_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (fun x ↦ f x * p μ x) volume :=
    Eventually.of_forall fun μ ↦
      (hf_meas.mul (measurable_multivariateGaussianPDFReal μ S)).aestronglyMeasurable
  have h_score_meas : AEStronglyMeasurable (fun x ↦ (f x * p μ₀ x) • score x) volume :=
    ((hf_meas.mul (measurable_multivariateGaussianPDFReal μ₀ S)).smul
      (L.continuous.measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have h_diff : ∀ᵐ x ∂volume, ∀ μ ∈ Metric.ball μ₀ 1, DifferentiableAt ℝ (fun μ' ↦ p μ' x) μ :=
    ae_of_all _ fun x μ _ ↦ (hasFDerivAt_multivariateGaussianPDFReal hS x μ).differentiableAt
  have h_bound_ae : ∀ᵐ x ∂volume, ∀ μ ∈ Metric.ball μ₀ 1,
      ‖fderiv ℝ (fun μ' ↦ f x * p μ' x) μ‖ ≤ bound x := ae_of_all _ hbound
  have h_score : ∀ᵐ x ∂volume, HasFDerivAt (fun μ ↦ p μ x) (p μ₀ x • score x) μ₀ :=
    ae_of_all _ fun x ↦ hasFDerivAt_multivariateGaussianPDFReal hS x μ₀
  have hderiv := hasFDerivAt_log_integral_mul (Metric.ball_mem_nhds μ₀ one_pos) h_meas
    h_score_meas h_diff h_bound_ae hbound_int h_pos_vol h_score
  rw [hfun]
  refine hderiv.congr_fderiv ?_
  have hg_int : Integrable (fun x ↦ (η⁻¹ * f x) • (x - μ₀)) (multivariateGaussian μ₀ S) :=
    integrable_smul_sub_multivariateGaussian μ₀ hf_meas hM η⁻¹
  have hcomm : L (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S) =
      ∫ x, L ((η⁻¹ * f x) • (x - μ₀)) ∂multivariateGaussian μ₀ S :=
    (L.integral_comp_comm hg_int).symm
  change (∫ x, f x * p μ₀ x ∂volume)⁻¹ • ∫ x, (f x * p μ₀ x) • score x ∂volume =
    L (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S)
  rw [← hη_eq, hcomm, integral_multivariateGaussian_eq_volume hS μ₀, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [score, p]
  rw [map_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- **Gaussian MPPI Log-Expectation Gradient Theorem (`HasGradientAt`)**: for positive-definite
`S` and measurable bounded `f` with `0 < ∫ x, f x ∂multivariateGaussian μ₀ S`, the Hilbert-space
gradient of `μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)` at `μ₀` is
`S⁻¹.toEuclideanLin (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S)`. -/
theorem hasGradientAt_log_integral_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    HasGradientAt (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S))
      (S⁻¹.toEuclideanLin
        (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S)) μ₀ := by
  intro η
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_log_integral_multivariateGaussian hS μ₀ hf_meas hf_bdd h_pos).congr_fderiv ?_
  ext v
  rfl

/-- Explicit `gradient` formula for `μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)` at `μ₀`. -/
theorem gradient_log_integral_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    gradient (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)) μ₀ =
      S⁻¹.toEuclideanLin
        (∫ x, (η⁻¹ * f x) • (x - μ₀) ∂multivariateGaussian μ₀ S) :=
  (hasGradientAt_log_integral_multivariateGaussian hS μ₀ hf_meas hf_bdd h_pos).gradient

/-- **Natural-Gradient / Fisher-Preconditioned MPPI Identity**: applying `S.toEuclideanLin` to the
Euclidean gradient of `μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)` at `μ₀` cancels the
precision matrix `S⁻¹` and yields `(∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S) - μ₀`. -/
theorem toEuclideanLin_cov_log_integral_grad {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    S.toEuclideanLin
        (gradient (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)) μ₀) =
      (∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S) - μ₀ := by
  intro η
  obtain ⟨M, hM⟩ := hf_bdd
  rw [gradient_log_integral_multivariateGaussian hS μ₀ hf_meas ⟨M, hM⟩ h_pos]
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hcancel (w : EuclideanSpace ℝ ι) : S.toEuclideanLin (S⁻¹.toEuclideanLin w) = w := by
    change (S.toEuclideanLin.comp S⁻¹.toEuclideanLin) w = w
    rw [← Matrix.toLpLin_mul_same, hSS, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hcancel]
  have h1 : Integrable (fun x ↦ (η⁻¹ * f x) • x) (multivariateGaussian μ₀ S) :=
    integrable_smul_id_multivariateGaussian μ₀ hf_meas hM η⁻¹
  have hf_int : Integrable (fun x ↦ η⁻¹ * f x) (multivariateGaussian μ₀ S) := by
    let C : ℝ := |η⁻¹| * max M 0
    refine (integrable_const C).mono' (measurable_const.mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg _)
  have h2 : Integrable (fun x ↦ (η⁻¹ * f x) • μ₀) (multivariateGaussian μ₀ S) :=
    hf_int.smul_const μ₀
  have hsplit : (fun x : EuclideanSpace ℝ ι ↦ (η⁻¹ * f x) • (x - μ₀)) =
      fun x ↦ (η⁻¹ * f x) • x - (η⁻¹ * f x) • μ₀ :=
    funext fun x ↦ smul_sub (η⁻¹ * f x) x μ₀
  rw [hsplit, integral_sub h1 h2, integral_smul_const, integral_const_mul,
    inv_mul_cancel₀ h_pos.ne', one_smul]

/-- **Preconditioned Natural-Gradient MPPI Step**: for any step size `α : ℝ`, the covariance-scaled
gradient ascent step `μ₀ + α • S.toEuclideanLin (grad)` equals the convex-interpolation update
`(1 - α) • μ₀ + α • ∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S`. -/
theorem mppiPreconditionedStep_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) (α : ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    μ₀ + α • S.toEuclideanLin
        (gradient (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)) μ₀) =
      (1 - α) • μ₀ + α • ∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S := by
  intro η
  rw [toEuclideanLin_cov_log_integral_grad hS μ₀ hf_meas hf_bdd h_pos, smul_sub, sub_smul,
    one_smul]
  abel

/-- At unit step size `α = 1`, the Fisher-preconditioned natural-gradient step equals the exact
importance-weighted Gaussian expectation `∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S`. -/
theorem mppiPreconditionedStep_one_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (h_pos : 0 < ∫ x, f x ∂multivariateGaussian μ₀ S) :
    let η := ∫ x, f x ∂multivariateGaussian μ₀ S
    μ₀ + S.toEuclideanLin
        (gradient (fun μ ↦ Real.log (∫ x, f x ∂multivariateGaussian μ S)) μ₀) =
      ∫ x, (η⁻¹ * f x) • x ∂multivariateGaussian μ₀ S := by
  simpa using mppiPreconditionedStep_eq hS μ₀ 1 hf_meas hf_bdd h_pos

/-- Automatic strict positivity of the Gaussian exponential-shaping partition integral
`0 < ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S` for measurable lower-bounded `J` and
`0 < lam`. -/
theorem integral_exp_neg_div_multivariateGaussian_pos (μ₀ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S :=
  integral_exp_neg_div_pos_of_bddBelow (multivariateGaussian μ₀ S) hJ_meas hJ_bdd hlam

/-- Automatic strict positivity of `∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S` for
measurable nonnegative cost `0 ≤ J` and temperature `0 < lam`. -/
theorem integral_exp_neg_div_multivariateGaussian_pos_of_nonneg (μ₀ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_nonneg : ∀ x, 0 ≤ J x) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S :=
  integral_exp_neg_div_multivariateGaussian_pos μ₀ S hJ_meas
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hJ_nonneg x⟩ hlam

/-- Unconditional Fréchet derivative of the exponential-shaping Gaussian log-partition functional
`μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S)` for `S.PosDef`, `0 < lam`,
and measurable lower-bounded `J`. -/
theorem hasFDerivAt_log_integral_exp_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    let η := ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S
    HasFDerivAt (fun μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S))
      (innerSL ℝ (S⁻¹.toEuclideanLin
        (∫ x, (η⁻¹ * Real.exp (-J x / lam)) • (x - μ₀) ∂multivariateGaussian μ₀ S))) μ₀ :=
  hasFDerivAt_log_integral_multivariateGaussian hS μ₀
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam))
    (exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd hlam)
    (integral_exp_neg_div_multivariateGaussian_pos μ₀ S hJ_meas hJ_bdd hlam)

/-- Unconditional Hilbert-space gradient `HasGradientAt` of the exponential-shaping Gaussian
log-partition functional `μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S)`. -/
theorem hasGradientAt_log_integral_exp_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    let η := ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S
    HasGradientAt (fun μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S))
      (S⁻¹.toEuclideanLin
        (∫ x, (η⁻¹ * Real.exp (-J x / lam)) • (x - μ₀) ∂multivariateGaussian μ₀ S)) μ₀ :=
  hasGradientAt_log_integral_multivariateGaussian hS μ₀
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam))
    (exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd hlam)
    (integral_exp_neg_div_multivariateGaussian_pos μ₀ S hJ_meas hJ_bdd hlam)

/-- Unconditional **Exponential-Shaping Natural-Gradient MPPI Identity** for measurable
lower-bounded cost `J` and `0 < lam`. -/
theorem toEuclideanLin_cov_log_integral_exp_grad {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    let η := ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S
    S.toEuclideanLin
        (gradient
          (fun μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S)) μ₀) =
      (∫ x, (η⁻¹ * Real.exp (-J x / lam)) • x ∂multivariateGaussian μ₀ S) - μ₀ :=
  toEuclideanLin_cov_log_integral_grad hS μ₀
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam))
    (exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd hlam)
    (integral_exp_neg_div_multivariateGaussian_pos μ₀ S hJ_meas hJ_bdd hlam)

/-- Specialization of `Optimization.toEuclideanLin_cov_log_integral_exp_grad` to nonnegative costs
`0 ≤ J`. -/
theorem toEuclideanLin_cov_log_integral_exp_grad_of_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_nonneg : ∀ x, 0 ≤ J x) {lam : ℝ} (hlam : 0 < lam) :
    let η := ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S
    S.toEuclideanLin
        (gradient
          (fun μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S)) μ₀) =
      (∫ x, (η⁻¹ * Real.exp (-J x / lam)) • x ∂multivariateGaussian μ₀ S) - μ₀ :=
  toEuclideanLin_cov_log_integral_exp_grad hS μ₀ hJ_meas
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hJ_nonneg x⟩ hlam

/-- Preconditioned natural-gradient MPPI step for exponential shaping `exp (-J x / lam)` at step
size `α : ℝ`. -/
theorem mppiPreconditionedStep_exp_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) (α : ℝ) {J : EuclideanSpace ℝ ι → ℝ} (hJ_meas : Measurable J)
    (hJ_bdd : BddBelow (Set.range J)) {lam : ℝ} (hlam : 0 < lam) :
    let η := ∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ₀ S
    μ₀ + α • S.toEuclideanLin
        (gradient
          (fun μ ↦ Real.log (∫ x, Real.exp (-J x / lam) ∂multivariateGaussian μ S)) μ₀) =
      (1 - α) • μ₀ +
        α • ∫ x, (η⁻¹ * Real.exp (-J x / lam)) • x ∂multivariateGaussian μ₀ S :=
  mppiPreconditionedStep_eq hS μ₀ α
    (Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const lam))
    (exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd hlam)
    (integral_exp_neg_div_multivariateGaussian_pos μ₀ S hJ_meas hJ_bdd hlam)

end GaussianMPPI

section LinearEquivariance

variable {E F M : Type*} [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]

/-- Finite-sample MPPI weighted perturbation update `μ + α • ∑ m, w m • ε m` over `[Fintype M]`. -/
def mppiSampleUpdate [Fintype M] (μ : E) (α : ℝ) (w : M → ℝ) (ε : M → E) : E :=
  μ + α • ∑ m, w m • ε m

/-- Function-level definitional expansion of `Optimization.mppiSampleUpdate`. -/
theorem mppiSampleUpdate_def [Fintype M] (μ : E) (α : ℝ) (w : M → ℝ) :
    mppiSampleUpdate μ α w = fun ε : M → E ↦ μ + α • ∑ m, w m • ε m := rfl

/-- Evaluation formula for `Optimization.mppiSampleUpdate`. -/
@[simp, grind =]
theorem mppiSampleUpdate_apply [Fintype M] (μ : E) (α : ℝ) (w : M → ℝ) (ε : M → E) :
    mppiSampleUpdate μ α w ε = μ + α • ∑ m, w m • ε m := rfl

/-- **Linear-map equivariance of finite-set MPPI updates**: any `ℝ`-linear map `Ψ : E →ₗ[ℝ] F`
commutes with `μ + α • ∑ m ∈ s, w m • ε m`. -/
theorem linearMap_mppiUpdate_finset_eq (Ψ : E →ₗ[ℝ] F) (s : Finset M) (μ : E) (α : ℝ)
    (w : M → ℝ) (ε : M → E) :
    Ψ (μ + α • ∑ m ∈ s, w m • ε m) = Ψ μ + α • ∑ m ∈ s, w m • Ψ (ε m) := by
  simp only [map_add, map_smul, map_sum]

/-- **Linear-map equivariance of MPPI updates**: for any `Ψ : E →ₗ[ℝ] F`,
`Ψ (μ + α • ∑ m, w m • ε m) = Ψ μ + α • ∑ m, w m • Ψ (ε m)`. -/
theorem linearMap_mppiUpdate_eq [Fintype M] (Ψ : E →ₗ[ℝ] F) (μ : E) (α : ℝ)
    (w : M → ℝ) (ε : M → E) :
    Ψ (μ + α • ∑ m, w m • ε m) = Ψ μ + α • ∑ m, w m • Ψ (ε m) :=
  linearMap_mppiUpdate_finset_eq Ψ Finset.univ μ α w ε

/-- `Optimization.mppiSampleUpdate` commutes with every `ℝ`-linear map `Ψ : E →ₗ[ℝ] F`. -/
theorem linearMap_mppiSampleUpdate_eq [Fintype M] (Ψ : E →ₗ[ℝ] F) (μ : E) (α : ℝ)
    (w : M → ℝ) (ε : M → E) :
    Ψ (mppiSampleUpdate μ α w ε) = mppiSampleUpdate (Ψ μ) α w (fun m ↦ Ψ (ε m)) :=
  linearMap_mppiUpdate_eq Ψ μ α w ε

end LinearEquivariance

/-! ### Section 3: Finite-sample shifted Boltzmann / softmax weights -/

section ShiftedBoltzmann

variable {ι : Type*}

/-- Baseline-shifted Boltzmann (Gibbs / softmax) sample weight
`exp (-(J i - ρ) / lam) / ∑ j ∈ s, exp (-(J j - ρ) / lam)` over `s : Finset ι`. -/
def shiftedBoltzmannWeight (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) (i : ι) : ℝ :=
  Real.exp (-(J i - ρ) / lam) / ∑ j ∈ s, Real.exp (-(J j - ρ) / lam)

/-- Function-level definitional expansion of `Optimization.shiftedBoltzmannWeight`. -/
theorem shiftedBoltzmannWeight_def (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) :
    shiftedBoltzmannWeight s J lam ρ =
      fun i ↦ Real.exp (-(J i - ρ) / lam) / ∑ j ∈ s, Real.exp (-(J j - ρ) / lam) := rfl

/-- Pointwise evaluation formula for `Optimization.shiftedBoltzmannWeight`. -/
@[simp, grind =]
theorem shiftedBoltzmannWeight_apply (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) (i : ι) :
    shiftedBoltzmannWeight s J lam ρ i =
      Real.exp (-(J i - ρ) / lam) / ∑ j ∈ s, Real.exp (-(J j - ρ) / lam) := rfl

/-- Direct representation of `shiftedBoltzmannWeight` as `Finset.softmax` of the shifted scaled
potential `j ↦ -(J j - ρ) / lam`. -/
theorem shiftedBoltzmannWeight_eq_softmax_sub (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) (i : ι) :
    shiftedBoltzmannWeight s J lam ρ i = s.softmax (fun j ↦ -(J j - ρ) / lam) i := by
  rw [shiftedBoltzmannWeight_apply, Finset.softmax_apply]

/-- **Softmax bridge**: for all `lam, ρ : ℝ`, `shiftedBoltzmannWeight s J lam ρ i` equals
`s.softmax (fun j ↦ -J j / lam) i`, independent of the baseline shift `ρ`. -/
theorem shiftedBoltzmannWeight_eq_softmax (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) (i : ι) :
    shiftedBoltzmannWeight s J lam ρ i = s.softmax (fun j ↦ -J j / lam) i := by
  have hpot : (fun j ↦ -(J j - ρ) / lam) = fun j ↦ -J j / lam + ρ / lam := by ext j; ring
  rw [shiftedBoltzmannWeight_eq_softmax_sub, hpot, Finset.softmax_add_const]

/-- **Shift invariance of `shiftedBoltzmannWeight`**: the weight vector is independent of `ρ`. -/
theorem shiftedBoltzmannWeight_shift_invariance (s : Finset ι) (J : ι → ℝ) (lam ρ₁ ρ₂ : ℝ) :
    shiftedBoltzmannWeight s J lam ρ₁ = shiftedBoltzmannWeight s J lam ρ₂ := by
  ext i
  rw [shiftedBoltzmannWeight_eq_softmax, shiftedBoltzmannWeight_eq_softmax]

/-- Pointwise baseline shift invariance of `shiftedBoltzmannWeight`. -/
theorem shiftedBoltzmannWeight_shift_invariance_apply (s : Finset ι) (J : ι → ℝ)
    (lam ρ₁ ρ₂ : ℝ) (i : ι) :
    shiftedBoltzmannWeight s J lam ρ₁ i = shiftedBoltzmannWeight s J lam ρ₂ i :=
  congrFun (shiftedBoltzmannWeight_shift_invariance s J lam ρ₁ ρ₂) i

/-- Every `shiftedBoltzmannWeight` is nonnegative. -/
theorem shiftedBoltzmannWeight_nonneg (s : Finset ι) (J : ι → ℝ) (lam ρ : ℝ) (i : ι) :
    0 ≤ shiftedBoltzmannWeight s J lam ρ i := by
  rw [shiftedBoltzmannWeight_eq_softmax]
  exact s.softmax_nonneg _ i

/-- On any nonempty finite set `s`, every `shiftedBoltzmannWeight` is strictly positive. -/
theorem shiftedBoltzmannWeight_pos {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ)
    (lam ρ : ℝ) (i : ι) :
    0 < shiftedBoltzmannWeight s J lam ρ i := by
  rw [shiftedBoltzmannWeight_eq_softmax]
  exact Finset.softmax_pos hs _ i

/-- For every `i ∈ s`, `shiftedBoltzmannWeight s J lam ρ i ≤ 1`. -/
theorem shiftedBoltzmannWeight_le_one {s : Finset ι} (J : ι → ℝ) (lam ρ : ℝ)
    {i : ι} (hi : i ∈ s) :
    shiftedBoltzmannWeight s J lam ρ i ≤ 1 := by
  rw [shiftedBoltzmannWeight_eq_softmax]
  exact Finset.softmax_le_one _ hi

/-- On any nonempty finite set `s`, the shifted Boltzmann weights sum to `1`. -/
theorem sum_shiftedBoltzmannWeight_eq_one {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ)
    (lam ρ : ℝ) :
    ∑ i ∈ s, shiftedBoltzmannWeight s J lam ρ i = 1 := by
  simp_rw [shiftedBoltzmannWeight_eq_softmax]
  exact Finset.sum_softmax hs _

/-- On any nonempty finite set `s`, `shiftedBoltzmannWeight s J lam ρ` satisfies
`Finset.IsSimplexWeightOn`. -/
theorem isSimplexWeightOn_shiftedBoltzmannWeight {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ)
    (lam ρ : ℝ) :
    s.IsSimplexWeightOn (shiftedBoltzmannWeight s J lam ρ) :=
  Finset.isSimplexWeightOn_iff.mpr
    ⟨fun i _ ↦ shiftedBoltzmannWeight_nonneg s J lam ρ i,
      sum_shiftedBoltzmannWeight_eq_one hs J lam ρ⟩

/-- Every shifted Boltzmann numerator `Real.exp (-(J i - s.inf' hs J) / lam)` is strictly
positive. -/
theorem exp_neg_sub_min_pos {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) (lam : ℝ) (i : ι) :
    0 < Real.exp (-(J i - s.inf' hs J) / lam) :=
  Real.exp_pos _

/-- **Numerical-stability / overflow-free numerator bound**: for `ρ = s.inf' hs J` and `0 < lam`,
every sample `i ∈ s` satisfies `Real.exp (-(J i - s.inf' hs J) / lam) ≤ 1`. -/
theorem exp_neg_sub_min_le_one {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {i : ι} (hi : i ∈ s) :
    Real.exp (-(J i - s.inf' hs J) / lam) ≤ 1 := by
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (s.inf'_le J hi))) hlam.le

/-- Combined `(0, 1]` enclosure for minimum-shifted Boltzmann numerators at `ρ = s.inf' hs J` and
`0 < lam`. -/
theorem exp_neg_sub_min_mem_Ioc {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {i : ι} (hi : i ∈ s) :
    Real.exp (-(J i - s.inf' hs J) / lam) ∈ Set.Ioc 0 1 :=
  ⟨exp_neg_sub_min_pos hs J lam i, exp_neg_sub_min_le_one hs J hlam hi⟩

/-- **Underflow-free partition-sum lower bound**:
`1 ≤ ∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam)`. -/
theorem one_le_sum_exp_neg_sub_min {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) (lam : ℝ) :
    1 ≤ ∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam) := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs J
  calc
    (1 : ℝ) = Real.exp (-(J i₀ - s.inf' hs J) / lam) := by
      rw [hmin, sub_self, neg_zero, zero_div, Real.exp_zero]
    _ ≤ ∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam) :=
      Finset.single_le_sum (f := fun j ↦ Real.exp (-(J j - s.inf' hs J) / lam))
        (fun j _ ↦ Real.exp_nonneg _) hi₀

/-- Upper bound `∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam) ≤ s.card` for `0 < lam`. -/
theorem sum_exp_neg_sub_min_le_card {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam) ≤ s.card := by
  calc
    ∑ j ∈ s, Real.exp (-(J j - s.inf' hs J) / lam)
      ≤ ∑ _ ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ exp_neg_sub_min_le_one hs J hlam hj
    _ = s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Convex-hull enclosure**: on any nonempty finite sample set `s`,
`∑ i ∈ s, shiftedBoltzmannWeight s J lam ρ i • z i ∈ convexHull ℝ (z '' (s : Set ι))`. -/
theorem shiftedBoltzmannWeight_smul_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (J : ι → ℝ) (lam ρ : ℝ) (z : ι → E) :
    ∑ i ∈ s, shiftedBoltzmannWeight s J lam ρ i • z i ∈ convexHull ℝ (z '' (s : Set ι)) :=
  (convex_convexHull ℝ (z '' (s : Set ι))).sum_mem
    (fun i _ ↦ shiftedBoltzmannWeight_nonneg s J lam ρ i)
    (sum_shiftedBoltzmannWeight_eq_one hs J lam ρ)
    (fun i hi ↦ subset_convexHull ℝ (z '' (s : Set ι)) ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

end ShiftedBoltzmann

/-! ### Section 4: Diminishing non-summable step-size schedules -/

section StepSize

/-- Positive diminishing non-summable step-size schedule `α : ℕ → ℝ`: strict positivity
`∀ k, 0 < α k`, vanishing `Tendsto α atTop (nhds 0)`, and divergence `¬ Summable α`. -/
def IsDiminishingNonSummableStepSize (α : ℕ → ℝ) : Prop :=
  (∀ k, 0 < α k) ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧ ¬ Summable α

/-- Definitional equality for `Optimization.IsDiminishingNonSummableStepSize`. -/
theorem isDiminishingNonSummableStepSize_def (α : ℕ → ℝ) :
    IsDiminishingNonSummableStepSize α =
      ((∀ k, 0 < α k) ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧ ¬ Summable α) := rfl

/-- Unfolding equivalence characterizing `Optimization.IsDiminishingNonSummableStepSize`. -/
@[simp, grind =]
theorem isDiminishingNonSummableStepSize_iff {α : ℕ → ℝ} :
    IsDiminishingNonSummableStepSize α ↔
      (∀ k, 0 < α k) ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧ ¬ Summable α := Iff.rfl

/-- Every `IsDiminishingNonSummableStepSize` sequence is pointwise strictly positive. -/
theorem IsDiminishingNonSummableStepSize.pos {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) (k : ℕ) : 0 < α k := hα.1 k

/-- Every `IsDiminishingNonSummableStepSize` sequence is pointwise nonnegative. -/
theorem IsDiminishingNonSummableStepSize.nonneg {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) (k : ℕ) : 0 ≤ α k := (hα.pos k).le

/-- Every `IsDiminishingNonSummableStepSize` sequence converges to `0`. -/
theorem IsDiminishingNonSummableStepSize.tendsto_zero {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) : Filter.Tendsto α Filter.atTop (nhds 0) := hα.2.1

/-- Every `IsDiminishingNonSummableStepSize` sequence is not summable in `ℝ`. -/
theorem IsDiminishingNonSummableStepSize.not_summable {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) : ¬ Summable α := hα.2.2

/-- The cumulative algorithmic clock `ProbabilityTheory.stepClock α` of any
`IsDiminishingNonSummableStepSize` schedule diverges to `+∞`. -/
theorem IsDiminishingNonSummableStepSize.tendsto_stepClock_atTop {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) :
    Filter.Tendsto (ProbabilityTheory.stepClock α) Filter.atTop Filter.atTop :=
  (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable hα.nonneg).mpr hα.not_summable

/-- Scaling an `IsDiminishingNonSummableStepSize` schedule by `c > 0` preserves the property. -/
theorem IsDiminishingNonSummableStepSize.const_mul {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) {c : ℝ} (hc : 0 < c) :
    IsDiminishingNonSummableStepSize (fun k ↦ c * α k) := by
  refine ⟨fun k ↦ mul_pos hc (hα.pos k), ?_, ?_⟩
  · simpa only [mul_zero] using hα.tendsto_zero.const_mul c
  · intro hs
    exact hα.not_summable ((hs.mul_left c⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hc.ne' (α k))

/-- Shifting an `IsDiminishingNonSummableStepSize` schedule by `m : ℕ` indices preserves the
property. -/
theorem IsDiminishingNonSummableStepSize.shift {α : ℕ → ℝ}
    (hα : IsDiminishingNonSummableStepSize α) (m : ℕ) :
    IsDiminishingNonSummableStepSize (fun k ↦ α (k + m)) :=
  ⟨fun k ↦ hα.pos (k + m), (Filter.tendsto_add_atTop_iff_nat m).mpr hα.tendsto_zero,
    mt (summable_nat_add_iff m).mp hα.not_summable⟩

end StepSize

end Optimization

namespace ProbabilityTheory

/-- **Robbins–Monro bridge**: every strictly positive `ProbabilityTheory.IsRobbinsMonroStepSize`
schedule satisfies `Optimization.IsDiminishingNonSummableStepSize`. -/
theorem IsRobbinsMonroStepSize.isDiminishingNonSummableStepSize {α : ℕ → ℝ}
    (hRM : IsRobbinsMonroStepSize α) (hpos : ∀ k, 0 < α k) :
    Optimization.IsDiminishingNonSummableStepSize α :=
  ⟨hpos, hRM.tendsto_zero, hRM.not_summable⟩

end ProbabilityTheory

namespace Optimization

section StepSizeWitnesses

/-- Sharp polynomial exponent window for `IsDiminishingNonSummableStepSize`: for `c > 0` and
`γ > 0`, `ProbabilityTheory.polyStepSize c γ p` satisfies `IsDiminishingNonSummableStepSize` if and
only if `0 < p ∧ p ≤ 1`. -/
theorem isDiminishingNonSummableStepSize_polyStepSize_iff {c γ p : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IsDiminishingNonSummableStepSize (ProbabilityTheory.polyStepSize c γ p) ↔
      0 < p ∧ p ≤ 1 := by
  have htop : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + γ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop γ tendsto_natCast_atTop_atTop
  rw [isDiminishingNonSummableStepSize_iff, ProbabilityTheory.summable_polyStepSize_iff hc hγ]
  constructor
  · rintro ⟨_, hzero, hns⟩
    refine ⟨?_, not_lt.mp hns⟩
    by_contra hp
    have hp_le : p ≤ 0 := not_lt.mp hp
    have hev_ge : ∀ᶠ k : ℕ in Filter.atTop, c ≤ ProbabilityTheory.polyStepSize c γ p k := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [ProbabilityTheory.polyStepSize_apply]
      have hk1 : 1 ≤ (k : ℝ) + γ := by
        have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        linarith
      have hrpow_pos : 0 < ((k : ℝ) + γ) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have hrpow_le : ((k : ℝ) + γ) ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 hp_le
      rw [le_div_iff₀ hrpow_pos]
      nlinarith
    have hev_lt : ∀ᶠ k : ℕ in Filter.atTop, ProbabilityTheory.polyStepSize c γ p k < c :=
      hzero.eventually (gt_mem_nhds hc)
    obtain ⟨k, hge, hlt⟩ := (hev_ge.and hev_lt).exists
    exact lt_irrefl c (hlt.trans_le' hge)
  · rintro ⟨hp0, hp1⟩
    refine ⟨ProbabilityTheory.polyStepSize_pos hc hγ, ?_, not_lt.mpr hp1⟩
    have hrpow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (-p)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hp0).comp htop
    have hmul : Filter.Tendsto (fun k : ℕ ↦ c * ((k : ℝ) + γ) ^ (-p)) Filter.atTop (nhds 0) := by
      simpa using hrpow.const_mul c
    refine hmul.congr fun k ↦ ?_
    have hpos : 0 < (k : ℝ) + γ := by positivity
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_neg hpos.le, div_eq_mul_inv]

/-- Concrete harmonic witness: `α k = 1 / (k + 1)` satisfies
`IsDiminishingNonSummableStepSize`. -/
theorem isDiminishingNonSummableStepSize_one_div_succ :
    IsDiminishingNonSummableStepSize (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
  ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.isDiminishingNonSummableStepSize
    fun k ↦ by positivity

/-- Sharpness witness separating `IsDiminishingNonSummableStepSize` from
`ProbabilityTheory.IsRobbinsMonroStepSize`: `α k = 1 / √(k + 1)` is diminishing and non-summable
yet not square-summable. -/
theorem isDiminishingNonSummableStepSize_one_div_sqrt_succ :
    IsDiminishingNonSummableStepSize (fun k : ℕ ↦ 1 / √((k : ℝ) + 1)) ∧
      ¬ ProbabilityTheory.IsRobbinsMonroStepSize (fun k : ℕ ↦ 1 / √((k : ℝ) + 1)) := by
  refine ⟨?_, ProbabilityTheory.not_isRobbinsMonroStepSize_one_div_sqrt_succ⟩
  have heq : (fun k : ℕ ↦ 1 / √((k : ℝ) + 1)) = ProbabilityTheory.polyStepSize 1 1 (1 / 2) := by
    ext k; rw [ProbabilityTheory.polyStepSize_apply, Real.sqrt_eq_rpow]
  rw [heq, isDiminishingNonSummableStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- Negative step-size witness: the constant schedule `α k = 1` is not diminishing. -/
theorem not_isDiminishingNonSummableStepSize_const_one :
    ¬ IsDiminishingNonSummableStepSize (fun _ : ℕ ↦ (1 : ℝ)) := by
  have heq : (fun _ : ℕ ↦ (1 : ℝ)) = ProbabilityTheory.polyStepSize 1 1 0 := by
    ext k; simp [ProbabilityTheory.polyStepSize_apply]
  rw [heq, isDiminishingNonSummableStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- Negative step-size witness: the quadratic schedule `α k = 1 / (k + 1) ^ 2` is summable and
therefore fails `IsDiminishingNonSummableStepSize`. -/
theorem not_isDiminishingNonSummableStepSize_one_div_sq_succ :
    ¬ IsDiminishingNonSummableStepSize (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) = ProbabilityTheory.polyStepSize 1 1 2 := by
    ext k; rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_two]
  rw [heq, isDiminishingNonSummableStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

end StepSizeWitnesses

/-! ### Section 5: Anisotropic covariance and numerical shift witnesses -/

section Witnesses

/-- **Non-isotropic 2D Gaussian MPPI sharpness witness (`diag(1, 4)`)**: on
`EuclideanSpace ℝ (Fin 2)` with positive-definite anisotropic covariance
`S = Matrix.diagonal ![1, 4]` and piecewise-constant cost
`J x = if 0 ≤ x 1 then -Real.log 3 else 0` at temperature `lam = 1` and center `μ₀ = 0`, the raw
Euclidean gradient of `μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)` at `0`
is strictly unequal to the importance-weighted perturbation `δ`, whereas the covariance-scaled
natural gradient `S.toEuclideanLin (grad)` equals `δ` identically. -/
theorem witness_anisotropic_mppi_fin2 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if 0 ≤ x 1 then -Real.log 3 else 0
    let η : ℝ := ∫ x, Real.exp (-J x / 1) ∂multivariateGaussian 0 S
    let δ : EuclideanSpace ℝ (Fin 2) :=
      ∫ x, (η⁻¹ * Real.exp (-J x / 1)) • x ∂multivariateGaussian 0 S
    S.PosDef ∧ 0 < η ∧ 0 < δ 1 ∧
      gradient (fun μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)) 0 ≠ δ ∧
      S.toEuclideanLin
        (gradient (fun μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)) 0) =
        δ := by
  intro S J η δ
  have hS : S.PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hJ_meas : Measurable J :=
    Measurable.ite (measurableSet_Ici.preimage proj1.continuous.measurable)
      measurable_const measurable_const
  have hJ_bdd : BddBelow (Set.range J) := by
    refine ⟨-Real.log 3, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp [J]
    split_ifs
    · exact le_rfl
    · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hη : 0 < η :=
    integral_exp_neg_div_multivariateGaussian_pos 0 S hJ_meas hJ_bdd one_pos
  have hnat : S.toEuclideanLin
      (gradient (fun μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)) 0) = δ := by
    simpa only [sub_zero] using
      toEuclideanLin_cov_log_integral_exp_grad hS 0 hJ_meas hJ_bdd one_pos
  have hδ1_pos : 0 < δ 1 := by
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-J x / 1)
    have hf_meas : Measurable f :=
      Real.continuous_exp.measurable.comp (hJ_meas.neg.div_const 1)
    obtain ⟨M, hM⟩ := exists_abs_exp_neg_div_le_of_bddBelow hJ_bdd one_pos
    have hδ_int : Integrable (fun x ↦ (η⁻¹ * f x) • x) (multivariateGaussian 0 S) :=
      integrable_smul_id_multivariateGaussian 0 hf_meas hM η⁻¹
    have hproj : δ 1 = ∫ x, (η⁻¹ * f x) * x 1 ∂multivariateGaussian 0 S :=
      (proj1.integral_comp_comm hδ_int).symm
    have hfx1 : ∀ x : EuclideanSpace ℝ (Fin 2), f x * x 1 = 2 * x 1 + |x 1| := fun x ↦ by
      dsimp [f, J]
      split_ifs with hx
      · rw [neg_neg, div_one, Real.exp_log (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hx]
        ring
      · push Not at hx
        rw [neg_zero, zero_div, Real.exp_zero, abs_of_neg hx]
        ring
    have hx1_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (multivariateGaussian 0 S) :=
      proj1.integrable_comp (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
    have habs_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|)
        (multivariateGaussian 0 S) := hx1_int.abs
    have habs_pos : 0 < ∫ x, |x 1| ∂multivariateGaussian 0 S := by
      rw [integral_pos_iff_support_of_nonneg
        (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) (fun x ↦ abs_nonneg (x 1)) habs_int]
      let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
      have hU_open : IsOpen U := isOpen_lt continuous_const proj1.continuous
      have hU_nonempty : U.Nonempty := ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1, by simp [U]⟩
      have hU_sub : U ⊆ Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
        fun _ hx ↦ (abs_pos.mpr (ne_of_gt hx)).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
      rw [multivariateGaussian_eq_withDensity hS 0, withDensity_apply _ hU_open.measurableSet,
        setLIntegral_pos_iff (measurable_multivariateGaussianPDF 0 S)]
      have hsupp_pdf : Function.support (multivariateGaussianPDF 0 S) ∩ U = U := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        exact fun _ ↦ (multivariateGaussianPDF_pos hS.det_pos 0 x).ne'
      rw [hsupp_pdf]
      exact hU_open.measure_pos volume hU_nonempty
    have hint_f : ∫ x, f x * x 1 ∂multivariateGaussian 0 S =
        ∫ x, |x 1| ∂multivariateGaussian 0 S := by
      simp_rw [hfx1]
      rw [integral_add (hx1_int.const_mul 2) habs_int, integral_const_mul,
        integral_eval_multivariateGaussian 0 S 1]
      simp
    rw [hproj]
    have hpull : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (η⁻¹ * f x) * x 1) =
        fun x ↦ η⁻¹ * (f x * x 1) := by ext x; ring
    rw [hpull, integral_const_mul, hint_f]
    exact mul_pos (inv_pos.mpr hη) habs_pos
  have hne :
      gradient (fun μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)) 0 ≠ δ := by
    intro heq
    have hfixed : S.toEuclideanLin δ = δ := by
      calc
        S.toEuclideanLin δ
          = S.toEuclideanLin
              (gradient
                (fun μ ↦ Real.log (∫ x, Real.exp (-J x / 1) ∂multivariateGaussian μ S)) 0) := by
              rw [← heq]
        _ = δ := hnat
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfixed
    have hdiag : (S.toEuclideanLin δ) 1 = 4 * δ 1 := by
      change (Matrix.diagonal ![1, 4] *ᵥ δ.ofLp) 1 = 4 * δ 1
      rw [Matrix.mulVec_diagonal]
      simp
    rw [hdiag] at hcoord
    linarith
  exact ⟨hS, hη, hδ1_pos, hne, hnat⟩

/-- **3-sample shifted Boltzmann witness**: on `Fin 3` with costs `J = ![-10, 0, 10]` and
temperature `lam = 1`, the unshifted weight `ρ = 0` and minimum-shifted weight `ρ = -10` produce
identical probability weights, while the unshifted numerator at index `0` exceeds `1` (`exp 10 > 1`)
and every minimum-shifted numerator lies in `(0, 1]` with partition sum in `[1, 3]`. -/
theorem witness_shiftedBoltzmann_overflow_guard_fin3 :
    let s : Finset (Fin 3) := Finset.univ
    let J : Fin 3 → ℝ := ![-10, 0, 10]
    let ρ_min : ℝ := s.inf' Finset.univ_nonempty J
    ρ_min = -10 ∧
      shiftedBoltzmannWeight s J 1 0 = shiftedBoltzmannWeight s J 1 ρ_min ∧
      1 < Real.exp (-(J 0 - 0) / 1) ∧
      (∀ i ∈ s, Real.exp (-(J i - ρ_min) / 1) ∈ Set.Ioc 0 1) ∧
      1 ≤ ∑ j ∈ s, Real.exp (-(J j - ρ_min) / 1) ∧
      ∑ j ∈ s, Real.exp (-(J j - ρ_min) / 1) ≤ 3 := by
  intro s J ρ_min
  have hmin : ρ_min = -10 := by
    refine le_antisymm ?_ ?_
    · exact s.inf'_le J (Finset.mem_univ (0 : Fin 3))
    · refine s.le_inf' Finset.univ_nonempty J fun i _ ↦ ?_
      fin_cases i <;> norm_num [J]
  refine ⟨hmin, shiftedBoltzmannWeight_shift_invariance s J 1 0 ρ_min, ?_, ?_,
    one_le_sum_exp_neg_sub_min Finset.univ_nonempty J 1, ?_⟩
  · have hJ0 : -(J 0 - 0) / (1 : ℝ) = 10 := by norm_num [J]
    rw [hJ0]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  · intro i hi
    exact exp_neg_sub_min_mem_Ioc Finset.univ_nonempty J one_pos hi
  · simpa [s] using sum_exp_neg_sub_min_le_card Finset.univ_nonempty J one_pos

end Witnesses

end Optimization
