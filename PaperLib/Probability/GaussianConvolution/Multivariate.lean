module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Smoothing

Multivariate Gaussian smoothing on a finite-dimensional real inner product space `E`:
$$g_\sigma(\mu) = \mathbb{E}_{\varepsilon \sim \mathcal{N}(0, I_E)}[g(\mu + \sigma \varepsilon)],$$
with standard-Gaussian radial moments, measure and Lebesgue density representations, cocompact
decay and global maximum attainment, exact first and second derivative (Stein) identities, global
`TauCeti.HasLipschitzGrad` smoothness bounds, variation in the smoothing radius `σ`, and
concrete evaluation and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.integrable_norm_sq_stdGaussian`, `ProbabilityTheory.integral_norm_stdGaussian`,
  `ProbabilityTheory.integral_norm_stdGaussian_le_sqrt_finrank`,
  `ProbabilityTheory.integral_norm_sq_stdGaussian_eq_finrank`: standard-Gaussian radial moments.
- `ProbabilityTheory.multivariateGaussianSmooth`, `multivariateGaussianSmooth_def`,
  `multivariateGaussianSmooth_zero`, `multivariateGaussianSmooth_const`,
  `multivariateGaussianSmooth_neg_radius`, `multivariateGaussianSmooth_add`,
  `multivariateGaussianSmooth_sub`, `multivariateGaussianSmooth_smul`,
  `multivariateGaussianSmooth_neg`, `multivariateGaussianSmooth_congr`,
  `multivariateGaussianSmooth_nonneg`, `multivariateGaussianSmooth_le_const`,
  `const_le_multivariateGaussianSmooth`,
  `multivariateGaussianSmooth_eq_integral_multivariateGaussian`,
  `multivariateGaussianSmooth_eq_integral_volume`: smoothing operator and representations.
- `ProbabilityTheory.continuous_multivariateGaussianSmooth`,
  `ProbabilityTheory.tendsto_multivariateGaussianSmooth_cocompact`,
  `ProbabilityTheory.multivariateGaussianSmooth_pos`,
  `ProbabilityTheory.exists_isMaxOn_multivariateGaussianSmooth`: continuity, decay, and maxima.
- `ProbabilityTheory.hasFDerivAt_multivariateGaussianSmooth`,
  `ProbabilityTheory.hasGradientAt_multivariateGaussianSmooth`,
  `ProbabilityTheory.gradient_multivariateGaussianSmooth`,
  `ProbabilityTheory.sq_smul_gradient_multivariateGaussianSmooth`,
  `ProbabilityTheory.norm_gradient_multivariateGaussianSmooth_le`,
  `ProbabilityTheory.norm_gradient_multivariateGaussianSmooth_le_sqrt`,
  `ProbabilityTheory.lipschitzWith_multivariateGaussianSmooth`,
  `ProbabilityTheory.hasFDerivAt_gradient_multivariateGaussianSmooth`,
  `ProbabilityTheory.fderiv_gradient_multivariateGaussianSmooth_apply`,
  `ProbabilityTheory.norm_gradient_multivariateGaussianSmooth_sub_le`,
  `ProbabilityTheory.hasLipschitzGrad_multivariateGaussianSmooth`,
  `ProbabilityTheory.hasLipschitzGrad_multivariateGaussianSmooth_finrank`: derivatives and
  `TauCeti.HasLipschitzGrad`.
- `ProbabilityTheory.abs_multivariateGaussianSmooth_sub_le`,
  `ProbabilityTheory.abs_multivariateGaussianSmooth_sub_le_sqrt`,
  `ProbabilityTheory.norm_gradient_multivariateGaussianSmooth_radius_sub_le`: radius variation.
- `ProbabilityTheory.multivariateGaussianSmooth_norm_sq`,
  `ProbabilityTheory.multivariateGaussianSmooth_exp_neg_half_norm_sq`,
  `ProbabilityTheory.isMaxOn_multivariateGaussianSmooth_exp_neg_half_norm_sq_zero`,
  `ProbabilityTheory.not_lipschitzWith_multivariateGaussianSmooth_norm_sq`,
  `ProbabilityTheory.not_lipschitzWith_multivariateGaussianSmooth_zero_radius`: witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Standard-Gaussian radial moments -/

section RadialMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_stdGaussian : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
  IsGaussian.integrable_id.norm

/-- The squared Euclidean norm is integrable under `stdGaussian E`. -/
theorem integrable_norm_sq_stdGaussian : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
  IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)

/-- Exact first radial moment of `stdGaussian E`:
`∫ x, ‖x‖ ∂(stdGaussian E) = √2 * Γ((d + 1) / 2) / Γ(d / 2)` where `d = Module.finrank ℝ E`. -/
theorem integral_norm_stdGaussian :
    ∫ x, ‖x‖ ∂(stdGaussian E) =
      √2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hmap : ∫ x, ‖x‖ ∂(stdGaussian E) =
      ∫ y : ℝ, y ∂((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.stdGaussian_map_norm E,
    TauCeti.Probability.integral_id_chiMeasure (Nat.cast_nonneg _) zero_lt_one, one_mul]

/-- Expected Euclidean norm of `stdGaussian E` is at most `√(Module.finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le_sqrt_finrank :
    ∫ x, ‖x‖ ∂(stdGaussian E) ≤ √(Module.finrank ℝ E : ℝ) := by
  have hmap : ∫ x, ‖x‖ ∂(stdGaussian E) =
      ∫ y : ℝ, y ∂((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.stdGaussian_map_norm E]
  simpa only [one_mul] using
    TauCeti.Probability.integral_id_chiMeasure_le (k := (Module.finrank ℝ E : ℝ)) zero_le_one

/-- Exact second radial moment of `stdGaussian E`:
`∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian_eq_finrank :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  have hmap : ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) =
      ∫ y : ℝ, y ^ 2 ∂((stdGaussian E).map (fun x : E ↦ ‖x‖)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, TauCeti.Probability.stdGaussian_map_norm E,
    TauCeti.Probability.integral_sq_chiMeasure (Nat.cast_nonneg _) zero_lt_one, one_pow, one_mul]

end RadialMoments

/-! ### Multivariate Gaussian smoothing operator -/

section SmoothingBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Multivariate Gaussian smoothing of `g : E → ℝ` with radius `σ : ℝ` at `μ : E`:
`multivariateGaussianSmooth g σ μ = ∫ x, g (μ + σ • x) ∂(stdGaussian E)`. -/
def multivariateGaussianSmooth (g : E → ℝ) (σ : ℝ) (μ : E) : ℝ :=
  ∫ x, g (μ + σ • x) ∂(stdGaussian E)

/-- Definitional unfolding of `multivariateGaussianSmooth`. -/
theorem multivariateGaussianSmooth_def (g : E → ℝ) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth g σ μ = ∫ x, g (μ + σ • x) ∂(stdGaussian E) := rfl

/-- Multivariate Gaussian smoothing at radius `0` recovers `g` pointwise. -/
@[simp, grind =]
theorem multivariateGaussianSmooth_zero (g : E → ℝ) (μ : E) :
    multivariateGaussianSmooth g 0 μ = g μ := by
  simp [multivariateGaussianSmooth]

/-- Multivariate Gaussian smoothing of a constant function is that constant. -/
@[simp]
theorem multivariateGaussianSmooth_const (c σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun _ : E ↦ c) σ μ = c := by
  simp [multivariateGaussianSmooth]

/-- Scalar homogeneity of multivariate Gaussian smoothing. -/
theorem multivariateGaussianSmooth_smul (a : ℝ) (g : E → ℝ) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x ↦ a * g x) σ μ = a * multivariateGaussianSmooth g σ μ :=
  integral_const_mul a _

/-- Negation property of multivariate Gaussian smoothing. -/
theorem multivariateGaussianSmooth_neg (g : E → ℝ) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x ↦ -g x) σ μ = -multivariateGaussianSmooth g σ μ :=
  integral_neg _

/-- Pointwise congruence for multivariate Gaussian smoothing. -/
theorem multivariateGaussianSmooth_congr {g₁ g₂ : E → ℝ} (h : ∀ x, g₁ x = g₂ x) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth g₁ σ μ = multivariateGaussianSmooth g₂ σ μ := by
  simp_rw [multivariateGaussianSmooth, h]

/-- Nonnegativity preservation for multivariate Gaussian smoothing. -/
theorem multivariateGaussianSmooth_nonneg {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (σ : ℝ) (μ : E) :
    0 ≤ multivariateGaussianSmooth g σ μ :=
  integral_nonneg fun x ↦ hg (μ + σ • x)

end SmoothingBasic

section SmoothingOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Symmetry of multivariate Gaussian smoothing in the sign of the smoothing radius `σ`. -/
theorem multivariateGaussianSmooth_neg_radius (g : E → ℝ) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth g (-σ) μ = multivariateGaussianSmooth g σ μ := by
  let fNeg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmap : (stdGaussian E).map fNeg.toMeasurableEquiv = stdGaussian E := stdGaussian_map fNeg
  have hcomp : (fun x : E ↦ g (μ + (-σ) • x)) =
      fun x : E ↦ g (μ + σ • fNeg.toMeasurableEquiv x) := by
    ext x; simp [fNeg, neg_smul, smul_neg]
  rw [multivariateGaussianSmooth, hcomp,
    ← integral_map_equiv fNeg.toMeasurableEquiv (fun x ↦ g (μ + σ • x)), hmap]
  rfl

private lemma stdGaussian_absolutelyContinuous_volume :
    stdGaussian E ≪ (volume : Measure E) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous _ _

private lemma quasiMeasurePreserving_add_smul_stdGaussian {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    QuasiMeasurePreserving (fun x : E ↦ μ + σ • x) (stdGaussian E) (volume : Measure E) := by
  refine ⟨by fun_prop, ?_⟩
  refine (stdGaussian_absolutelyContinuous_volume.map (by fun_prop)).trans ?_
  have hdecomp : (fun x : E ↦ μ + σ • x) = (fun y : E ↦ μ + y) ∘ (fun x : E ↦ σ • x) := rfl
  rw [hdecomp, ← Measure.map_map (continuous_const_add μ).measurable
    (continuous_const_smul σ).measurable, Measure.map_addHaar_smul volume hσ, Measure.map_smul,
    MeasureTheory.map_add_left_eq_self volume μ]
  · exact Measure.AbsolutelyContinuous.smul_left .rfl _
  · exact (continuous_const_add μ).measurable.aemeasurable

private lemma integrable_comp_add_smul_stdGaussian {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) (σ : ℝ) (μ : E) :
    Integrable (fun x : E ↦ g (μ + σ • x)) (stdGaussian E) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simpa only [zero_smul, add_zero] using integrable_const (g μ)
  · exact Integrable.of_bound
      (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul_stdGaussian hσ μ)) M
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hb (μ + σ • x))

/-- Additivity of multivariate Gaussian smoothing for bounded `AEStronglyMeasurable` functions. -/
theorem multivariateGaussianSmooth_add {g₁ g₂ : E → ℝ} (hg₁ : AEStronglyMeasurable g₁ volume)
    {M₁ : ℝ} (hb₁ : ∀ x, |g₁ x| ≤ M₁) (hg₂ : AEStronglyMeasurable g₂ volume) {M₂ : ℝ}
    (hb₂ : ∀ x, |g₂ x| ≤ M₂) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x ↦ g₁ x + g₂ x) σ μ =
      multivariateGaussianSmooth g₁ σ μ + multivariateGaussianSmooth g₂ σ μ :=
  integral_add (integrable_comp_add_smul_stdGaussian hg₁ hb₁ σ μ)
    (integrable_comp_add_smul_stdGaussian hg₂ hb₂ σ μ)

/-- Subtractivity of multivariate Gaussian smoothing for bounded `AEStronglyMeasurable`
functions. -/
theorem multivariateGaussianSmooth_sub {g₁ g₂ : E → ℝ} (hg₁ : AEStronglyMeasurable g₁ volume)
    {M₁ : ℝ} (hb₁ : ∀ x, |g₁ x| ≤ M₁) (hg₂ : AEStronglyMeasurable g₂ volume) {M₂ : ℝ}
    (hb₂ : ∀ x, |g₂ x| ≤ M₂) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x ↦ g₁ x - g₂ x) σ μ =
      multivariateGaussianSmooth g₁ σ μ - multivariateGaussianSmooth g₂ σ μ :=
  integral_sub (integrable_comp_add_smul_stdGaussian hg₁ hb₁ σ μ)
    (integrable_comp_add_smul_stdGaussian hg₂ hb₂ σ μ)

/-- Upper-bound preservation for bounded `AEStronglyMeasurable` functions. -/
theorem multivariateGaussianSmooth_le_const {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {C : ℝ} (hC : ∀ x, g x ≤ C) (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth g σ μ ≤ C := by
  calc multivariateGaussianSmooth g σ μ
      ≤ ∫ _ : E, C ∂(stdGaussian E) :=
        integral_mono (integrable_comp_add_smul_stdGaussian hg hb σ μ) (integrable_const C)
          fun x ↦ hC _
    _ = C := by simp

/-- Lower-bound preservation for bounded `AEStronglyMeasurable` functions. -/
theorem const_le_multivariateGaussianSmooth {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {c : ℝ} (hc : ∀ x, c ≤ g x) (σ : ℝ) (μ : E) :
    c ≤ multivariateGaussianSmooth g σ μ := by
  calc c = ∫ _ : E, c ∂(stdGaussian E) := by simp
    _ ≤ multivariateGaussianSmooth g σ μ :=
        integral_mono (integrable_const c) (integrable_comp_add_smul_stdGaussian hg hb σ μ)
          fun x ↦ hc _

/-- Representation of `multivariateGaussianSmooth g σ μ` on `EuclideanSpace ℝ ι` as the
expectation of `g` under `multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem multivariateGaussianSmooth_eq_integral_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : EuclideanSpace ℝ ι → ℝ) (σ : ℝ) (μ : EuclideanSpace ℝ ι) :
    multivariateGaussianSmooth g σ μ =
      ∫ x, g x ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
      (Homeomorph.smul (Units.mk0 σ hσ)).trans (Homeomorph.addLeft μ)
    have he : (⇑e.toMeasurableEquiv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun z ↦ μ + σ • z := by ext z; simp [e]
    have hlaw : (stdGaussian (EuclideanSpace ℝ ι)).map e.toMeasurableEquiv =
        multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
      rw [he]
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one μ σ
    rw [← hlaw, integral_map_equiv]
    rfl

private lemma rpow_neg_finrank_div_two_mul_inv_abs (σ : ℝ) (d : ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * |(σ ^ d)⁻¹| = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  have habs : |(σ ^ d)⁻¹| = (σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [abs_inv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg σ),
      ← sq_abs σ, ← Real.rpow_natCast |σ|, ← Real.rpow_mul (abs_nonneg σ)]
    congr 1; ring
  rw [habs, ← Real.mul_rpow (by positivity) (sq_nonneg σ)]

private lemma smul_integral_exp_mul_eq_integral_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) (Φ : E → F) :
    (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) •
      ∫ x, (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • Φ (x - μ) ∂volume =
      ∫ ε, g (μ + σ • ε) • Φ (σ • ε) ∂(stdGaussian E) := by
  let d : ℕ := Module.finrank ℝ E
  let ρ : E → ℝ := fun ε ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ε‖ ^ 2 / 2)
  have hstd : ∫ ε, g (μ + σ • ε) • Φ (σ • ε) ∂(stdGaussian E) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) •
        ∫ ε, (g (μ + σ • ε) * Real.exp (-‖ε‖ ^ 2 / 2)) • Φ (σ • ε) ∂volume := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      TauCeti.Probability.integral_withDensity_ofReal (by fun_prop : Measurable ρ).aemeasurable
        (ae_of_all _ fun _ ↦ by dsimp only [ρ]; positivity), ← integral_smul]
    congr 1; ext ε; dsimp only [ρ]; rw [smul_smul, smul_smul]; congr 1; ring
  have hsub : ∀ ε : E,
      (g (μ + σ • ε) * Real.exp (-‖ε‖ ^ 2 / 2)) • Φ (σ • ε) =
        (fun y : E ↦ (g (μ + y) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) • Φ y) (σ • ε) := by
    intro ε; congr 2; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [pow_ne_zero 2 hσ]
  have hcomp : ∫ ε, (g (μ + σ • ε) * Real.exp (-‖ε‖ ^ 2 / 2)) • Φ (σ • ε) ∂volume =
      |(σ ^ d)⁻¹| • ∫ y, (g (μ + y) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) • Φ y ∂volume := by
    simp_rw [hsub]
    exact Measure.integral_comp_smul volume
      (fun y : E ↦ (g (μ + y) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) • Φ y) σ
  have hshift : ∫ y, (g (μ + y) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) • Φ y ∂volume =
      ∫ x, (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • Φ (x - μ) ∂volume := by
    rw [← integral_add_left_eq_self
      (fun x : E ↦ (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • Φ (x - μ)) μ]
    congr 1; ext y; rw [add_sub_cancel_left]
  rw [hstd, hcomp, hshift, smul_smul, rpow_neg_finrank_div_two_mul_inv_abs σ d]

/-- Lebesgue density representation of `multivariateGaussianSmooth g σ μ` for `σ ≠ 0`. -/
theorem multivariateGaussianSmooth_eq_integral_volume (g : E → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    multivariateGaussianSmooth g σ μ =
      (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x, g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume := by
  have h := smul_integral_exp_mul_eq_integral_stdGaussian g hσ μ (fun _ : E ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  exact h.symm

end SmoothingOperator

/-! ### Continuity, cocompact decay, positivity, and global maximum attainment -/

section DecayAndMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of `multivariateGaussianSmooth g σ` for bounded continuous `g`. -/
theorem continuous_multivariateGaussianSmooth {g : E → ℝ} (hg : Continuous g) {M : ℝ}
    (hb : ∀ x, |g x| ≤ M) (σ : ℝ) : Continuous (multivariateGaussianSmooth g σ) :=
  continuous_of_dominated (bound := fun _ : E ↦ M)
    (fun μ ↦ (hg.comp (continuous_const.add (continuous_const.smul continuous_id)))
      |>.aestronglyMeasurable)
    (fun μ ↦ ae_of_all _ fun ε ↦ by simpa [Real.norm_eq_abs] using hb (μ + σ • ε))
    (integrable_const M) (ae_of_all _ fun ε ↦ by fun_prop)

/-- Cocompact decay: if `g` is bounded and `AEStronglyMeasurable` and `g x → 0` along
`cocompact E`, then `multivariateGaussianSmooth g σ μ → 0` along `cocompact E`. -/
theorem tendsto_multivariateGaussianSmooth_cocompact {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) (σ : ℝ) :
    Tendsto g (cocompact E) (𝓝 0) →
      Tendsto (multivariateGaussianSmooth g σ) (cocompact E) (𝓝 0) := by
  intro hg_lim
  rw [hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball]
  intro δ hδ
  obtain ⟨K_g, hK_g, hK_g_bd⟩ :=
    (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp hg_lim (δ / 2) (half_pos hδ)
  obtain ⟨R₀, hR₀⟩ := hK_g.isBounded.subset_closedBall (0 : E)
  let R_g : ℝ := max R₀ 0
  have hK_g_norm : ∀ x ∈ K_g, ‖x‖ ≤ R_g := fun x hx ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx : ‖x‖ ≤ R₀).trans
      (le_max_left _ _)
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  let I : ℝ := ∫ ε : E, ‖σ • ε‖ ∂(stdGaussian E)
  have hI_int : Integrable (fun ε : E ↦ ‖σ • ε‖) (stdGaussian E) :=
    (integrable_norm_stdGaussian.const_mul |σ|).congr (ae_of_all _ fun ε ↦ by simp [norm_smul])
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let R : ℝ := 2 * (M + 1) * (I + 1) / δ + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨Metric.closedBall (0 : E) (R_g + R), isCompact_closedBall 0 (R_g + R), fun μ hμ ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hμ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  let S : Set E := {ε : E | R ≤ ‖σ • ε‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hMarkov : R * (stdGaussian E).real S ≤ I :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hI_int R
  have hS_bd : M * (stdGaussian E).real S < δ / 2 := by
    have hS_le : (stdGaussian E).real S ≤ I / R := (le_div_iff₀' hR_pos).mpr hMarkov
    have hnum : M * I < (δ / 2) * R := by
      have h1 : (δ / 2) * R = (M + 1) * (I + 1) + δ / 2 := by
        dsimp only [R]; field_simp [hδ.ne']
      nlinarith
    calc M * (stdGaussian E).real S ≤ M * (I / R) := mul_le_mul_of_nonneg_left hS_le hM_nn
      _ = M * I / R := by ring
      _ < δ / 2 := (div_lt_iff₀ hR_pos).mpr hnum
  have hint_g := integrable_comp_add_smul_stdGaussian hg hb σ μ
  have hint_ind : Integrable (fun ε : E ↦ δ / 2 + M * S.indicator (fun _ ↦ (1 : ℝ)) ε)
      (stdGaussian E) :=
    (integrable_const (δ / 2)).add
      ((integrable_indicator_iff hS_meas).mpr integrableOn_const |>.const_mul M)
  have hpt : ∀ ε : E, ‖g (μ + σ • ε)‖ ≤ δ / 2 + M * S.indicator (fun _ ↦ (1 : ℝ)) ε := by
    intro ε; rw [Real.norm_eq_abs]
    by_cases hε : R ≤ ‖σ • ε‖
    · rw [Set.indicator_of_mem hε, mul_one]; linarith [hb (μ + σ • ε)]
    · push Not at hε
      rw [Set.indicator_of_notMem (by simpa [S] using hε), mul_zero, add_zero]
      have htri : ‖μ‖ ≤ ‖μ + σ • ε‖ + ‖σ • ε‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (μ + σ • ε) (σ • ε)
      have hnotKg : μ + σ • ε ∉ K_g := fun hmem ↦ by linarith [hK_g_norm _ hmem]
      have hmem := hK_g_bd (μ + σ • ε) hnotKg
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      exact hmem.le
  calc |multivariateGaussianSmooth g σ μ|
      = ‖∫ ε, g (μ + σ • ε) ∂(stdGaussian E)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ε, ‖g (μ + σ • ε)‖ ∂(stdGaussian E) := norm_integral_le_integral_norm _
    _ ≤ ∫ ε, (δ / 2 + M * S.indicator (fun _ ↦ (1 : ℝ)) ε) ∂(stdGaussian E) :=
        integral_mono hint_g.norm hint_ind hpt
    _ = δ / 2 + M * (stdGaussian E).real S := by
        rw [integral_add (integrable_const _) _, integral_const, integral_const_mul,
          integral_indicator hS_meas, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
          measureReal_def]
        · simp
        · exact (integrable_indicator_iff hS_meas).mpr integrableOn_const |>.const_mul M
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

/-- Strict positivity preservation for bounded continuous strictly positive functions. -/
theorem multivariateGaussianSmooth_pos {g : E → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x, 0 < g x) {M : ℝ} (hg_le : ∀ x, g x ≤ M) (σ : ℝ) (μ : E) :
    0 < multivariateGaussianSmooth g σ μ := by
  have hb : ∀ x, |g x| ≤ M := fun x ↦ by rw [abs_of_pos (hg_pos x)]; exact hg_le x
  have hint := integrable_comp_add_smul_stdGaussian hg_cont.aestronglyMeasurable hb σ μ
  rw [multivariateGaussianSmooth, integral_pos_iff_support_of_nonneg (fun ε ↦ (hg_pos _).le) hint]
  have hsupp : Function.support (fun ε : E ↦ g (μ + σ • ε)) = Set.univ := by
    ext ε; simp [(hg_pos (μ + σ • ε)).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Global maximum attainment for multivariate Gaussian smoothing of a strictly positive bounded
continuous function vanishing at infinity. -/
theorem exists_isMaxOn_multivariateGaussianSmooth {g : E → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x, 0 < g x) {M : ℝ} (hg_le : ∀ x, g x ≤ M) (σ : ℝ)
    (hg_lim : Tendsto g (cocompact E) (𝓝 0)) :
    ∃ μStar : E, IsMaxOn (multivariateGaussianSmooth g σ) Set.univ μStar := by
  have hb : ∀ x, |g x| ≤ M := fun x ↦ by rw [abs_of_pos (hg_pos x)]; exact hg_le x
  have hcont := continuous_multivariateGaussianSmooth hg_cont hb σ
  have hpos0 := multivariateGaussianSmooth_pos hg_cont hg_pos hg_le σ 0
  have hlim := tendsto_multivariateGaussianSmooth_cocompact hg_cont.aestronglyMeasurable hb σ hg_lim
  obtain ⟨μStar, hmax⟩ := hcont.exists_forall_ge' 0
    ((hlim.eventually (Iio_mem_nhds hpos0)).mono fun _ h ↦ h.le)
  exact ⟨μStar, fun μ _ ↦ hmax μ⟩

end DecayAndMax

/-! ### First and second derivatives, Stein identity, and `TauCeti.HasLipschitzGrad` -/

section DerivativesAndSmoothness

private lemma norm_sub_le_add_one_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    {μ μ' x : E} (hμ' : μ' ∈ Metric.ball μ 1) : ‖x - μ'‖ ≤ ‖x - μ‖ + 1 := by
  have hdist : ‖μ' - μ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ'
  have h := norm_add_le (x - μ) (μ - μ')
  rw [sub_add_sub_cancel, norm_sub_rev μ μ'] at h
  linarith

private lemma exp_neg_div_le_envelope {E : Type*} [NormedAddCommGroup E] {σ : ℝ} (hσ : σ ≠ 0)
    {μ μ' x : E} (hμ' : μ' ∈ Metric.ball μ 1) :
    Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (1 / (2 * σ ^ 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2) := by
  have hdist : ‖μ' - μ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ'
  have htri : ‖x - μ‖ ≤ ‖x - μ'‖ + 1 := by
    have h := norm_add_le (x - μ') (μ' - μ)
    rw [sub_add_sub_cancel] at h
    linarith
  have hsq : ‖x - μ‖ ^ 2 / 2 - 1 ≤ ‖x - μ'‖ ^ 2 := by
    have h2 : ‖x - μ‖ ^ 2 ≤ (‖x - μ'‖ + 1) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - μ)]) htri
    nlinarith [sq_nonneg (‖x - μ'‖ - 1)]
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hexp : -‖x - μ'‖ ^ 2 / (2 * σ ^ 2) ≤
      1 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2 := by
    have hdiv : (‖x - μ‖ ^ 2 / 2 - 1) / (2 * σ ^ 2) ≤ ‖x - μ'‖ ^ 2 / (2 * σ ^ 2) := by gcongr
    have halg : (‖x - μ‖ ^ 2 / 2 - 1) / (2 * σ ^ 2) =
        (1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2 - 1 / (2 * σ ^ 2) := by ring
    have hneg : -‖x - μ'‖ ^ 2 / (2 * σ ^ 2) = -(‖x - μ'‖ ^ 2 / (2 * σ ^ 2)) := by ring
    linarith
  calc Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))
      ≤ Real.exp (1 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2) :=
        Real.exp_le_exp.mpr hexp
    _ = Real.exp (1 / (2 * σ ^ 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2) :=
        Real.exp_add _ _

private lemma hasFDerivAt_exp_neg_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ ≠ 0) (μ' x : E) :
    HasFDerivAt (fun m : E ↦ Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2)))
      (((σ ^ 2)⁻¹ * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • innerSL ℝ (x - μ')) μ' := by
  have hsub : (fun m : E ↦ Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2))) =
      fun m : E ↦ Real.exp ((-(2 * σ ^ 2)⁻¹) * ‖m - x‖ ^ 2) := by
    ext m; congr 1; rw [norm_sub_rev x m]; ring
  rw [hsub]
  have hnorm : HasFDerivAt (fun m : E ↦ ‖m - x‖ ^ 2) (2 • innerSL ℝ (μ' - x)) μ' := by
    refine ((hasFDerivAt_id μ').sub_const x).norm_sq.congr_fderiv ?_; ext v; simp
  have harg : HasFDerivAt (fun m : E ↦ (-(2 * σ ^ 2)⁻¹) * ‖m - x‖ ^ 2)
      ((σ ^ 2)⁻¹ • innerSL ℝ (x - μ')) μ' := by
    refine (hnorm.const_mul (-(2 * σ ^ 2)⁻¹)).congr_fderiv ?_; ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      inner_sub_left]
    field_simp [pow_ne_zero 2 hσ]; ring
  refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt μ' harg).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [norm_sub_rev μ' x, show -(2 * σ ^ 2)⁻¹ * ‖x - μ'‖ ^ 2 = -‖x - μ'‖ ^ 2 / (2 * σ ^ 2) by ring]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_pow_stdGaussian (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) n (by simp)).integrable_norm_pow'

private lemma integrable_norm_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) (μ : E) :
    Integrable (fun x : E ↦ ‖x - μ‖ ^ k * Real.exp (-b * ‖x - μ‖ ^ 2)) volume := by
  let d : ℕ := Module.finrank ℝ E
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  let ρ : E → ℝ := fun z ↦ c * Real.exp (-‖z‖ ^ 2 / 2)
  have hstd : Integrable (fun z : E ↦ ρ z • ‖z‖ ^ k) volume := by
    refine (TauCeti.Probability.integrable_withDensity_ofReal_iff
      (by fun_prop : Measurable ρ).aemeasurable
      (ae_of_all _ fun _ ↦ by dsimp only [ρ]; positivity)).mp ?_
    have hdens :
        (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) = stdGaussian E := by
      dsimp only [ρ, c, d]; exact (TauCeti.Probability.stdGaussian_eq_withDensity_norm E).symm
    rw [hdens]; exact integrable_norm_pow_stdGaussian k
  have h0 : Integrable (fun z : E ↦ ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2)) volume := by
    refine (hstd.const_mul c⁻¹).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [ρ]
    rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, mul_comm]
  let r : ℝ := √(2 * b)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hy : Integrable (fun y : E ↦ ‖y‖ ^ k * Real.exp (-b * ‖y‖ ^ 2)) volume := by
    refine ((h0.comp_smul hr).const_mul (r ^ k)⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), mul_pow,
      mul_pow, Real.sq_sqrt (by positivity), show -(2 * b * ‖y‖ ^ 2) / 2 = -b * ‖y‖ ^ 2 by ring]
    field_simp [pow_ne_zero k (Real.sqrt_pos.mpr (by positivity)).ne']
  exact hy.comp_sub_right μ

private lemma integrable_g_mul_norm_pow_exp_neg_div {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) (μ : E) :
    Integrable (fun x : E ↦ g x * ‖x - μ‖ ^ k * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) volume := by
  have hk := integrable_norm_pow_mul_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity) k μ
  have hm : AEStronglyMeasurable
      (fun x : E ↦ g x * ‖x - μ‖ ^ k * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) volume :=
    (hg.mul (by fun_prop : Continuous fun x : E ↦ ‖x - μ‖ ^ k).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun x : E ↦
        Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))).aestronglyMeasurable
  refine (hk.const_mul M).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) k),
    abs_of_pos (Real.exp_pos _),
    show -‖x - μ‖ ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2 by ring]
  calc |g x| * ‖x - μ‖ ^ k * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2)
      ≤ M * ‖x - μ‖ ^ k * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2) := by gcongr; exact hb x
    _ = M * (‖x - μ‖ ^ k * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2)) := by ring

private lemma integrable_g_exp_neg_div_smul_sub {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    Integrable (fun x : E ↦ (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ)) volume := by
  have h1 := integrable_norm_pow_mul_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity) 1 μ
  have hm : AEStronglyMeasurable
      (fun x : E ↦ (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ)) volume :=
    (hg.mul (by fun_prop : Continuous fun x : E ↦
      Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))).aestronglyMeasurable).smul (by fun_prop)
  refine (h1.const_mul M).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one,
    show -‖x - μ‖ ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2 by ring]
  calc |g x| * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2) * ‖x - μ‖
      ≤ M * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2) * ‖x - μ‖ := by gcongr; exact hb x
    _ = M * (‖x - μ‖ * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2)) := by ring

private lemma integrable_stdGaussian_smul {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    Integrable (fun ε : E ↦ g (μ + σ • ε) • ε) (stdGaussian E) := by
  have hmeas :=
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul_stdGaussian hσ μ)).smul
      (by fun_prop : Continuous fun ε : E ↦ ε).aestronglyMeasurable
  refine (integrable_norm_stdGaussian.const_mul M).mono' hmeas (ae_of_all _ fun ε ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

private lemma norm_integral_g_smul_stdGaussian_le {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    ‖∫ ε : E, g (μ + σ • ε) • ε ∂(stdGaussian E)‖ ≤ M * ∫ ε : E, ‖ε‖ ∂(stdGaussian E) :=
  calc ‖∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E)‖
      ≤ ∫ ε, ‖g (μ + σ • ε) • ε‖ ∂(stdGaussian E) := norm_integral_le_integral_norm _
    _ ≤ ∫ ε, M * ‖ε‖ ∂(stdGaussian E) :=
        integral_mono (integrable_stdGaussian_smul hg hb hσ μ).norm
          (integrable_norm_stdGaussian.const_mul M) fun ε ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    _ = M * ∫ ε : E, ‖ε‖ ∂(stdGaussian E) := integral_const_mul _ _

/-- Fréchet differentiability of `multivariateGaussianSmooth g σ` for bounded
`AEStronglyMeasurable` `g` and `σ ≠ 0`. -/
theorem hasFDerivAt_multivariateGaussianSmooth {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    HasFDerivAt (multivariateGaussianSmooth g σ)
      (innerSL ℝ (σ⁻¹ • ∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E))) μ := by
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have heq : multivariateGaussianSmooth g σ =
      fun μ' ↦ c * ∫ x, g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2)) ∂volume := by
    ext μ'; exact multivariateGaussianSmooth_eq_integral_volume g hσ μ'
  let F : E → E → ℝ := fun μ' x ↦ g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))
  let F' : E → E → E →L[ℝ] ℝ := fun μ' x ↦
    (g x * (σ ^ 2)⁻¹ * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • innerSL ℝ (x - μ')
  have hF_meas : ∀ μ' : E, AEStronglyMeasurable (F μ') volume := fun μ' ↦
    hg.mul (by fun_prop : Continuous fun x : E ↦
      Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' μ) volume := by
    have hcont : Continuous fun x : E ↦
        ((σ ^ 2)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • innerSL ℝ (x - μ) :=
      (by fun_prop : Continuous fun x : E ↦
        (σ ^ 2)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))).smul
        ((innerSL ℝ (E := E)).continuous.comp (continuous_id.sub continuous_const))
    refine (hg.smul hcont.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
    rw [Pi.smul_apply']; dsimp only [F']; rw [smul_smul]; congr 1; ring
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  have hb_exp : (0 : ℝ) < 1 / (4 * σ ^ 2) := by positivity
  let bound : E → ℝ := fun x ↦
    M * (σ ^ 2)⁻¹ * Real.exp (1 / (2 * σ ^ 2)) *
      ((‖x - μ‖ + 1) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2))
  have hbound_int : Integrable bound volume := by
    refine (((integrable_norm_pow_mul_exp_neg_mul_sq hb_exp 1 μ).add
      (integrable_norm_pow_mul_exp_neg_mul_sq hb_exp 0 μ)).const_mul
      (M * (σ ^ 2)⁻¹ * Real.exp (1 / (2 * σ ^ 2)))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [bound, Pi.add_apply]; simp only [pow_one, pow_zero, one_mul]; ring
  have hF_int : Integrable (F μ) volume := by
    simpa [F] using integrable_g_mul_norm_pow_exp_neg_div hg hb hσ 0 μ
  have h_bound : ∀ᵐ x ∂volume, ∀ μ' ∈ Metric.ball μ 1, ‖F' μ' x‖ ≤ bound x :=
    ae_of_all _ fun x μ' hμ' ↦ by
      dsimp only [F', bound]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), abs_of_pos (Real.exp_pos _),
        innerSL_apply_norm]
      have htri := norm_sub_le_add_one_of_mem_ball hμ' (x := x)
      have henv := exp_neg_div_le_envelope hσ hμ' (x := x)
      calc |g x| * (σ ^ 2)⁻¹ * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2)) * ‖x - μ'‖
          ≤ M * (σ ^ 2)⁻¹ *
              (Real.exp (1 / (2 * σ ^ 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2)) *
              (‖x - μ‖ + 1) := by gcongr; exact hb x
        _ = _ := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ μ' ∈ Metric.ball μ 1, HasFDerivAt (F · x) (F' μ' x) μ' :=
    ae_of_all _ fun x μ' _ ↦ ((hasFDerivAt_exp_neg_sq_div hσ μ' x).const_mul (g x)).congr_fderiv
      (by ext v; dsimp only [F']; simp [mul_assoc])
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds μ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  have hvec_int := integrable_g_exp_neg_div_smul_sub hg hb hσ μ
  let L : E →L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap
  have hcomm : c • ∫ x, F' μ x ∂volume =
      innerSL ℝ (c • (σ ^ 2)⁻¹ •
        ∫ x, (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ) ∂volume) := by
    have hF'eq : (fun x : E ↦ F' μ x) = fun x : E ↦
        L ((σ ^ 2)⁻¹ • ((g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ))) := by
      ext x v
      dsimp only [F', L]
      simp only [InnerProductSpace.toContinuousLinearMap_toDualMap, map_smul, smul_apply,
        smul_eq_mul]
      rw [innerSL_apply_apply]
      ring
    have hvec_int' : Integrable (fun x : E ↦
        (σ ^ 2)⁻¹ • ((g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ))) volume :=
      hvec_int.smul _
    rw [hF'eq, L.integral_comp_comm hvec_int', integral_smul, ← map_smul]
    dsimp only [L]
    rw [InnerProductSpace.toContinuousLinearMap_toDualMap]
  have hcov := smul_integral_exp_mul_eq_integral_stdGaussian g hσ μ (fun y : E ↦ y)
  have hcov' : c • (σ ^ 2)⁻¹ •
      ∫ x, (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • (x - μ) ∂volume =
      σ⁻¹ • ∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E) := by
    rw [smul_comm c (σ ^ 2)⁻¹, hcov]
    simp_rw [← integral_smul]
    congr 1; ext ε; rw [smul_comm (g _) σ ε, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hσ]
  rw [heq]; refine (hder.const_mul c).congr_fderiv ?_; rw [← hcov']; exact hcomm

/-- Gradient formula (`HasGradientAt`) for `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem hasGradientAt_multivariateGaussianSmooth {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    HasGradientAt (multivariateGaussianSmooth g σ)
      (σ⁻¹ • ∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E)) μ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_multivariateGaussianSmooth hg hb hσ μ).congr_fderiv (by ext v; simp)

/-- Exact Stein gradient identity for `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem gradient_multivariateGaussianSmooth {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    gradient (multivariateGaussianSmooth g σ) μ =
      σ⁻¹ • ∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E) :=
  (hasGradientAt_multivariateGaussianSmooth hg hb hσ μ).gradient

/-- Covariance-scaled Stein identity on `EuclideanSpace ℝ ι`:
`σ ^ 2 • ∇ g_σ(μ) = ∫ x, g x • (x - μ) ∂(multivariateGaussian μ ((σ ^ 2) • 1))`. -/
theorem sq_smul_gradient_multivariateGaussianSmooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : EuclideanSpace ℝ ι) :
    σ ^ 2 • gradient (multivariateGaussianSmooth g σ) μ =
      ∫ x, g x • (x - μ) ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [gradient_multivariateGaussianSmooth hg hb hσ μ, smul_smul,
    show σ ^ 2 * σ⁻¹ = σ by field_simp [hσ], ← integral_smul]
  have hpt : (fun ε : EuclideanSpace ℝ ι ↦ σ • (g (μ + σ • ε) • ε)) =
      fun ε ↦ g (μ + σ • ε) • ((μ + σ • ε) - μ) := by
    ext ε; rw [add_sub_cancel_left, smul_comm]
  rw [hpt]
  let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
    (Homeomorph.smul (Units.mk0 σ hσ)).trans (Homeomorph.addLeft μ)
  have he : (⇑e.toMeasurableEquiv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun z ↦ μ + σ • z := by ext z; simp [e]
  have hlaw : (stdGaussian (EuclideanSpace ℝ ι)).map e.toMeasurableEquiv =
      multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    rw [he]; simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one μ σ
  rw [← hlaw, integral_map_equiv]; rfl

/-- Sharp Gamma-ratio gradient norm bound for `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem norm_gradient_multivariateGaussianSmooth_le {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    ‖gradient (multivariateGaussianSmooth g σ) μ‖ ≤
      (M / |σ|) * (√2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  rw [gradient_multivariateGaussianSmooth hg hb hσ μ, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |σ|⁻¹ * ‖∫ ε, g (μ + σ • ε) • ε ∂(stdGaussian E)‖
      ≤ |σ|⁻¹ * (M * ∫ ε : E, ‖ε‖ ∂(stdGaussian E)) :=
        mul_le_mul_of_nonneg_left (norm_integral_g_smul_stdGaussian_le hg hb hσ μ)
          (inv_nonneg.mpr (abs_nonneg σ))
    _ = _ := by rw [integral_norm_stdGaussian]; ring

/-- Dimension-sqrt gradient norm bound for `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem norm_gradient_multivariateGaussianSmooth_le_sqrt {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0)
    (μ : E) :
    ‖gradient (multivariateGaussianSmooth g σ) μ‖ ≤ M * √(Module.finrank ℝ E : ℝ) / |σ| := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  have hle : √2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≤ √(Module.finrank ℝ E : ℝ) := by
    rw [← integral_norm_stdGaussian]; exact integral_norm_stdGaussian_le_sqrt_finrank
  calc ‖gradient (multivariateGaussianSmooth g σ) μ‖
      ≤ (M / |σ|) * (√2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) :=
        norm_gradient_multivariateGaussianSmooth_le hg hb hσ μ
    _ ≤ (M / |σ|) * √(Module.finrank ℝ E : ℝ) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hM_nn (abs_nonneg σ))
    _ = M * √(Module.finrank ℝ E : ℝ) / |σ| := by ring

/-- Global Lipschitz continuity of `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem lipschitzWith_multivariateGaussianSmooth {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) :
    LipschitzWith (Real.toNNReal (M * √(Module.finrank ℝ E : ℝ) / |σ|))
      (multivariateGaussianSmooth g σ) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  have hK_nn : 0 ≤ M * √(Module.finrank ℝ E : ℝ) / |σ| := by positivity
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun μ ↦ (hasFDerivAt_multivariateGaussianSmooth hg hb hσ μ).differentiableAt) fun μ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK_nn,
    ← (by rw [gradient, LinearIsometryEquiv.norm_map] :
      ‖gradient (multivariateGaussianSmooth g σ) μ‖ =
        ‖fderiv ℝ (multivariateGaussianSmooth g σ) μ‖)]
  exact norm_gradient_multivariateGaussianSmooth_le_sqrt hg hb hσ μ

/-- Fréchet differentiability of `gradient (multivariateGaussianSmooth g σ)` at `μ` (`σ ≠ 0`). -/
theorem hasFDerivAt_gradient_multivariateGaussianSmooth {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0)
    (μ : E) :
    HasFDerivAt (gradient (multivariateGaussianSmooth g σ))
      ((σ ^ 2)⁻¹ • ∫ ε : E, g (μ + σ • ε) •
        ((innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E) ∂(stdGaussian E)) μ := by
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hgrad_eq : gradient (multivariateGaussianSmooth g σ) = fun μ' ↦
      (c * (σ ^ 2)⁻¹) • ∫ x : E,
        (g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • (x - μ') ∂volume := by
    ext μ'
    rw [gradient_multivariateGaussianSmooth hg hb hσ μ']
    have hcov := smul_integral_exp_mul_eq_integral_stdGaussian g hσ μ' (fun y : E ↦ y)
    have hcov' : (c * (σ ^ 2)⁻¹) •
        ∫ x, (g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • (x - μ') ∂volume =
        (σ ^ 2)⁻¹ • ∫ ε, g (μ' + σ • ε) • (σ • ε) ∂(stdGaussian E) := by
      rw [mul_smul, smul_comm c (σ ^ 2)⁻¹]; exact congrArg ((σ ^ 2)⁻¹ • ·) hcov
    rw [hcov']; simp_rw [← integral_smul]
    congr 1; ext ε; rw [smul_comm (g _) σ ε, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hσ]
  let G : E → E → E := fun μ' x ↦ (g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • (x - μ')
  let G' : E → E → E →L[ℝ] E := fun μ' x ↦
    (g x * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) •
      ((σ ^ 2)⁻¹ • (innerSL ℝ (x - μ')).smulRight (x - μ') - ContinuousLinearMap.id ℝ E)
  have hG_meas : ∀ μ' : E, AEStronglyMeasurable (G μ') volume := fun μ' ↦
    (hg.mul (by fun_prop : Continuous fun x : E ↦
      Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))).aestronglyMeasurable).smul (by fun_prop)
  have hG'_cont : Continuous fun x : E ↦
      Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) •
        ((σ ^ 2)⁻¹ • (innerSL ℝ (x - μ)).smulRight (x - μ) - ContinuousLinearMap.id ℝ E) := by
    have h1 : Continuous fun x : E ↦ (innerSL ℝ (x - μ)).smulRight (x - μ) :=
      ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
        ((innerSL ℝ (E := E)).continuous.comp (continuous_id.sub continuous_const))).clm_apply
        (continuous_id.sub continuous_const)
    exact (by fun_prop : Continuous fun x : E ↦
      Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))).smul ((h1.const_smul (σ ^ 2)⁻¹).sub continuous_const)
  have hG'_meas : AEStronglyMeasurable (G' μ) volume := by
    refine (hg.smul hG'_cont.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
    rw [Pi.smul_apply']; dsimp only [G']; rw [smul_smul]
  have hG_int : Integrable (G μ) volume := integrable_g_exp_neg_div_smul_sub hg hb hσ μ
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  have hb_exp : (0 : ℝ) < 1 / (4 * σ ^ 2) := by positivity
  let bound : E → ℝ := fun x ↦
    M * Real.exp (1 / (2 * σ ^ 2)) *
      (((σ ^ 2)⁻¹ * (2 * ‖x - μ‖ ^ 2 + 2) + 1) *
        Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2))
  have hbound_int : Integrable bound volume := by
    refine (((integrable_norm_pow_mul_exp_neg_mul_sq hb_exp 2 μ).const_mul (2 * (σ ^ 2)⁻¹)).add
      ((integrable_norm_pow_mul_exp_neg_mul_sq hb_exp 0 μ).const_mul
        (2 * (σ ^ 2)⁻¹ + 1))).const_mul (M * Real.exp (1 / (2 * σ ^ 2)))
      |>.congr (ae_of_all _ fun x ↦ by
        dsimp only [bound, Pi.add_apply]; rw [pow_zero, one_mul]; ring)
  have h_bound : ∀ᵐ x ∂volume, ∀ μ' ∈ Metric.ball μ 1, ‖G' μ' x‖ ≤ bound x :=
    ae_of_all _ fun x μ' hμ' ↦ by
      dsimp only [G', bound]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri := norm_sub_le_add_one_of_mem_ball hμ' (x := x)
      have hsq : ‖x - μ'‖ ^ 2 ≤ 2 * ‖x - μ‖ ^ 2 + 2 := by
        have h1 : ‖x - μ'‖ ^ 2 ≤ (‖x - μ‖ + 1) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x - μ')]) htri
        nlinarith [sq_nonneg (‖x - μ‖ - 1)]
      have hop : ‖(σ ^ 2)⁻¹ • (innerSL ℝ (x - μ')).smulRight (x - μ') -
          ContinuousLinearMap.id ℝ E‖ ≤ (σ ^ 2)⁻¹ * (2 * ‖x - μ‖ ^ 2 + 2) + 1 := by
        have hsmul : ‖(innerSL ℝ (x - μ')).smulRight (x - μ')‖ ≤ ‖x - μ'‖ ^ 2 := by
          rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
        calc ‖(σ ^ 2)⁻¹ • (innerSL ℝ (x - μ')).smulRight (x - μ') -
              ContinuousLinearMap.id ℝ E‖
            ≤ ‖(σ ^ 2)⁻¹ • (innerSL ℝ (x - μ')).smulRight (x - μ')‖ +
                ‖ContinuousLinearMap.id ℝ E‖ := norm_sub_le _ _
          _ ≤ (σ ^ 2)⁻¹ * ‖x - μ'‖ ^ 2 + 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
              exact add_le_add (mul_le_mul_of_nonneg_left hsmul (inv_nonneg.mpr (sq_nonneg σ)))
                ContinuousLinearMap.norm_id_le
          _ ≤ (σ ^ 2)⁻¹ * (2 * ‖x - μ‖ ^ 2 + 2) + 1 := by gcongr
      have henv := exp_neg_div_le_envelope hσ hμ' (x := x)
      calc |g x| * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2)) *
            ‖(σ ^ 2)⁻¹ • (innerSL ℝ (x - μ')).smulRight (x - μ') -
              ContinuousLinearMap.id ℝ E‖
          ≤ M * (Real.exp (1 / (2 * σ ^ 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖x - μ‖ ^ 2)) *
              ((σ ^ 2)⁻¹ * (2 * ‖x - μ‖ ^ 2 + 2) + 1) := by gcongr; exact hb x
        _ = _ := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ μ' ∈ Metric.ball μ 1, HasFDerivAt (G · x) (G' μ' x) μ' :=
    ae_of_all _ fun x μ' _ ↦ by
      have h1 : HasFDerivAt (fun m : E ↦ g x * Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2)))
          ((g x * (σ ^ 2)⁻¹ * Real.exp (-‖x - μ'‖ ^ 2 / (2 * σ ^ 2))) • innerSL ℝ (x - μ')) μ' :=
        ((hasFDerivAt_exp_neg_sq_div hσ μ' x).const_mul (g x)).congr_fderiv
          (by ext v; simp [mul_assoc])
      have h2 : HasFDerivAt (fun m : E ↦ x - m) (-ContinuousLinearMap.id ℝ E) μ' :=
        ((hasFDerivAt_id μ').neg.const_add x).congr_of_eventuallyEq
          (Eventually.of_forall fun m ↦ by simp [sub_eq_add_neg])
      refine (h1.smul h2).congr_fderiv ?_
      ext v; dsimp only [G']
      simp only [FunLike.coe_sub, FunLike.coe_smul, add_apply, neg_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        Pi.sub_apply, Pi.smul_apply, smul_sub]
      module
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds μ one_pos)
    (Eventually.of_forall hG_meas) hG_int hG'_meas h_bound hbound_int h_diff
  have hcov : (c * (σ ^ 2)⁻¹) • ∫ x, G' μ x ∂volume =
      (σ ^ 2)⁻¹ • ∫ ε : E, g (μ + σ • ε) •
        ((innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E) ∂(stdGaussian E) := by
    let Φ : E → (E →L[ℝ] E) := fun y ↦
      (σ ^ 2)⁻¹ • (innerSL ℝ y).smulRight y - ContinuousLinearMap.id ℝ E
    have hΦ_eq : ∫ x, G' μ x ∂volume =
        ∫ x, (g x * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))) • Φ (x - μ) ∂volume := rfl
    have hcov_Φ := smul_integral_exp_mul_eq_integral_stdGaussian g hσ μ Φ
    have hΦ_smul : ∀ ε : E, Φ (σ • ε) =
        (innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E := fun ε ↦ by
      ext v; dsimp only [Φ]
      simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, Pi.sub_apply, Pi.smul_apply, real_inner_smul_left, smul_smul,
        ContinuousLinearMap.id_apply]
      congr 1; field_simp [pow_ne_zero 2 hσ]
    rw [hΦ_eq, mul_smul, smul_comm c (σ ^ 2)⁻¹, hcov_Φ]
    simp_rw [hΦ_smul]
  rw [hgrad_eq, ← hcov]
  exact hder.const_smul (c * (σ ^ 2)⁻¹)

/-- Vector action of the Hessian of `multivariateGaussianSmooth g σ` (`σ ≠ 0`). -/
theorem fderiv_gradient_multivariateGaussianSmooth_apply {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0)
    (μ v : E) :
    fderiv ℝ (gradient (multivariateGaussianSmooth g σ)) μ v =
      (σ ^ 2)⁻¹ • ∫ ε : E, g (μ + σ • ε) • (⟪ε, v⟫ • ε - v) ∂(stdGaussian E) := by
  rw [(hasFDerivAt_gradient_multivariateGaussianSmooth hg hb hσ μ).fderiv, FunLike.coe_smul,
    Pi.smul_apply]
  congr 1
  have hint : Integrable (fun ε : E ↦ g (μ + σ • ε) •
      ((innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E)) (stdGaussian E) := by
    have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
    have hcont_op : Continuous fun ε : E ↦
        (innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E :=
      (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
        (innerSL ℝ (E := E)).continuous).clm_apply continuous_id).sub continuous_const
    have hmeas :=
      (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul_stdGaussian hσ μ)).smul
        hcont_op.aestronglyMeasurable
    refine ((integrable_norm_sq_stdGaussian.add (integrable_const (1 : ℝ))).const_mul M).mono'
      hmeas (ae_of_all _ fun ε ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hop : ‖(innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E‖ ≤ ‖ε‖ ^ 2 + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ContinuousLinearMap.norm_id_le)
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
    exact mul_le_mul (hb _) hop (norm_nonneg _) hM_nn
  rw [ContinuousLinearMap.integral_apply hint v]
  exact integral_congr_ae (ae_of_all _ fun ε ↦ by simp)

private lemma integrable_inner_sq_stdGaussian (u : E) :
    Integrable (fun ε : E ↦ ⟪ε, u⟫ ^ 2) (stdGaussian E) := by
  simpa [innerSL_apply_apply, real_inner_comm] using
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ u) 2 (by simp)).integrable_sq

private lemma integrable_abs_inner_mul_inner_stdGaussian (v w : E) :
    Integrable (fun ε : E ↦ |⟪ε, v⟫ * ⟪ε, w⟫|) (stdGaussian E) := by
  refine (((integrable_inner_sq_stdGaussian v).add
    (integrable_inner_sq_stdGaussian w)).div_const 2).mono' (by fun_prop)
    (ae_of_all _ fun ε ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_abs]
  have h2 := two_mul_le_add_sq |⟪ε, v⟫| |⟪ε, w⟫|
  rw [mul_assoc 2, sq_abs, sq_abs, ← abs_mul] at h2; linarith

private lemma integral_abs_inner_mul_inner_stdGaussian_le (v w : E) :
    ∫ ε : E, |⟪ε, v⟫ * ⟪ε, w⟫| ∂(stdGaussian E) ≤ ‖v‖ * ‖w‖ := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hw : w = 0; · subst hw; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u₁ : E := ‖v‖⁻¹ • v
  let u₂ : E := ‖w‖⁻¹ • w
  have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm hv
  have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm hw
  have hvar (u : E) : ∫ ε : E, ⟪ε, u⟫ ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
    have hv := variance_dual_stdGaussian (innerSL ℝ u)
    rw [variance_eq_sub (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ u) 2 (by simp)),
      integral_strongDual_stdGaussian, zero_pow two_ne_zero, sub_zero] at hv
    simpa [innerSL_apply_apply, real_inner_comm] using hv
  have hunit : ∫ ε : E, |⟪ε, u₁⟫ * ⟪ε, u₂⟫| ∂(stdGaussian E) ≤ 1 := by
    calc ∫ ε : E, |⟪ε, u₁⟫ * ⟪ε, u₂⟫| ∂(stdGaussian E)
        ≤ ∫ ε : E, (⟪ε, u₁⟫ ^ 2 + ⟪ε, u₂⟫ ^ 2) / 2 ∂(stdGaussian E) :=
          integral_mono (integrable_abs_inner_mul_inner_stdGaussian u₁ u₂)
            (((integrable_inner_sq_stdGaussian u₁).add
              (integrable_inner_sq_stdGaussian u₂)).div_const 2) fun ε ↦ by
            have h2 := two_mul_le_add_sq |⟪ε, u₁⟫| |⟪ε, u₂⟫|
            rw [mul_assoc 2, sq_abs, sq_abs, ← abs_mul] at h2; linarith
      _ = (∫ ε : E, ⟪ε, u₁⟫ ^ 2 ∂(stdGaussian E) + ∫ ε : E, ⟪ε, u₂⟫ ^ 2 ∂(stdGaussian E)) / 2 := by
          rw [integral_div, integral_add (integrable_inner_sq_stdGaussian u₁)
            (integrable_inner_sq_stdGaussian u₂)]
      _ = (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) / 2 := by rw [hvar u₁, hvar u₂]
      _ = 1 := by rw [hu₁, hu₂]; norm_num
  have hscale : (fun ε : E ↦ |⟪ε, v⟫ * ⟪ε, w⟫|) =
      fun ε ↦ (‖v‖ * ‖w‖) * |⟪ε, u₁⟫ * ⟪ε, u₂⟫| := by
    ext ε; dsimp only [u₁, u₂]
    rw [real_inner_smul_right, real_inner_smul_right,
      show ⟪ε, v⟫ * ⟪ε, w⟫ = (‖v‖ * ‖w‖) * (‖v‖⁻¹ * ⟪ε, v⟫ * (‖w‖⁻¹ * ⟪ε, w⟫)) by
        field_simp [hv_pos.ne', hw_pos.ne'], abs_mul,
      abs_of_nonneg (mul_nonneg hv_pos.le hw_pos.le)]
  rw [hscale, integral_const_mul]
  exact mul_le_of_le_one_right (mul_nonneg hv_pos.le hw_pos.le) hunit

/-- Dimension-free global Lipschitz gradient estimate for `multivariateGaussianSmooth g σ`:
`‖∇ g_σ(μ₁) - ∇ g_σ(μ₂)‖ ≤ (2 * M / σ ^ 2) * ‖μ₁ - μ₂‖` (`σ ≠ 0`). -/
theorem norm_gradient_multivariateGaussianSmooth_sub_le {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0)
    (μ₁ μ₂ : E) :
    ‖gradient (multivariateGaussianSmooth g σ) μ₁ -
        gradient (multivariateGaussianSmooth g σ) μ₂‖ ≤
      (2 * M / σ ^ 2) * ‖μ₁ - μ₂‖ := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun μ _ ↦ (hasFDerivAt_gradient_multivariateGaussianSmooth hg hb hσ μ).hasFDerivWithinAt)
    (fun μ _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (mem_univ μ₁) (mem_univ μ₂)
  set H : E →L[ℝ] E := (σ ^ 2)⁻¹ • ∫ ε : E, g (μ + σ • ε) •
    ((innerSL ℝ ε).smulRight ε - ContinuousLinearMap.id ℝ E) ∂(stdGaussian E)
  have hHv : H v = (σ ^ 2)⁻¹ • ∫ ε : E, g (μ + σ • ε) • (⟪ε, v⟫ • ε - v) ∂(stdGaussian E) := by
    have hH : H = fderiv ℝ (gradient (multivariateGaussianSmooth g σ)) μ :=
      (hasFDerivAt_gradient_multivariateGaussianSmooth hg hb hσ μ).fderiv.symm
    rw [hH]; exact fderiv_gradient_multivariateGaussianSmooth_apply hg hb hσ μ v
  by_cases hH0 : H v = 0; · rw [hH0, norm_zero]; positivity
  have hint : Integrable (fun ε : E ↦ g (μ + σ • ε) • (⟪ε, v⟫ • ε - v)) (stdGaussian E) := by
    have hmeas :=
      (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul_stdGaussian hσ μ)).smul
        (by fun_prop : Continuous fun ε : E ↦ ⟪ε, v⟫ • ε - v).aestronglyMeasurable
    refine (((integrable_norm_sq_stdGaussian.mul_const ‖v‖).add
      (integrable_const ‖v‖)).const_mul M).mono' hmeas (ae_of_all _ fun ε ↦ ?_)
    dsimp only [Pi.add_apply]; rw [norm_smul, Real.norm_eq_abs]
    have hsmul : ‖⟪ε, v⟫ • ε‖ ≤ ‖ε‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪ε, v⟫| * ‖ε‖ ≤ (‖ε‖ * ‖v‖) * ‖ε‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ε v) (norm_nonneg ε)
        _ = ‖ε‖ ^ 2 * ‖v‖ := by ring
    exact mul_le_mul (hb _) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hM_nn
  have hinner : ‖H v‖ ^ 2 ≤ (2 * M / σ ^ 2) * ‖v‖ * ‖H v‖ := by
    let w : E := H v
    have hcomm : ⟪H v, w⟫ = (σ ^ 2)⁻¹ *
        ∫ ε : E, g (μ + σ • ε) * (⟪ε, v⟫ * ⟪ε, w⟫ - ⟪v, w⟫) ∂(stdGaussian E) := by
      rw [hHv, real_inner_smul_left, real_inner_comm w, ← integral_inner hint w]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm w ε,
        real_inner_comm w v]
    rw [← real_inner_self_eq_norm_sq, hcomm]
    have hint_real : Integrable
        (fun ε : E ↦ g (μ + σ • ε) * (⟪ε, v⟫ * ⟪ε, w⟫ - ⟪v, w⟫)) (stdGaussian E) := by
      refine ((innerSL ℝ w).integrable_comp hint).congr (ae_of_all _ fun ε ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_sub_right, real_inner_comm w]
    have hint_abs : Integrable
        (fun ε : E ↦ M * (|⟪ε, v⟫ * ⟪ε, w⟫| + |⟪v, w⟫|)) (stdGaussian E) :=
      ((integrable_abs_inner_mul_inner_stdGaussian v w).add (integrable_const _)).const_mul M
    calc (σ ^ 2)⁻¹ * ∫ ε : E, g (μ + σ • ε) * (⟪ε, v⟫ * ⟪ε, w⟫ - ⟪v, w⟫) ∂(stdGaussian E)
        ≤ (σ ^ 2)⁻¹ *
            ∫ ε : E, |g (μ + σ • ε) * (⟪ε, v⟫ * ⟪ε, w⟫ - ⟪v, w⟫)| ∂(stdGaussian E) :=
          mul_le_mul_of_nonneg_left (integral_mono hint_real hint_real.abs fun _ ↦ le_abs_self _)
            (inv_nonneg.mpr (sq_nonneg σ))
      _ ≤ (σ ^ 2)⁻¹ * ∫ ε : E, M * (|⟪ε, v⟫ * ⟪ε, w⟫| + |⟪v, w⟫|) ∂(stdGaussian E) :=
          mul_le_mul_of_nonneg_left (integral_mono hint_real.abs hint_abs fun ε ↦ by
            dsimp only; rw [abs_mul]; exact mul_le_mul (hb _) (abs_sub _ _) (abs_nonneg _) hM_nn)
            (inv_nonneg.mpr (sq_nonneg σ))
      _ = (σ ^ 2)⁻¹ * (M * (∫ ε : E, |⟪ε, v⟫ * ⟪ε, w⟫| ∂(stdGaussian E) + |⟪v, w⟫|)) := by
          rw [integral_const_mul,
            integral_add (integrable_abs_inner_mul_inner_stdGaussian v w) (integrable_const _),
            integral_const]; simp
      _ ≤ (σ ^ 2)⁻¹ * (M * (‖v‖ * ‖w‖ + ‖v‖ * ‖w‖)) := by
          gcongr
          · exact integral_abs_inner_mul_inner_stdGaussian_le v w
          · exact abs_real_inner_le_norm v w
      _ = (2 * M / σ ^ 2) * ‖v‖ * ‖H v‖ := by dsimp only [w]; ring
  rw [sq] at hinner
  exact le_of_mul_le_mul_right hinner (norm_pos_iff.mpr hH0)

/-- Global `TauCeti.HasLipschitzGrad` smoothness of `multivariateGaussianSmooth g σ` (`σ ≠ 0`)
with dimension-free smoothness constant `2 * M / σ ^ 2`. -/
theorem hasLipschitzGrad_multivariateGaussianSmooth {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.HasLipschitzGrad (2 * M / σ ^ 2) (multivariateGaussianSmooth g σ)
      (gradient (multivariateGaussianSmooth g σ)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  refine ⟨by positivity, fun μ ↦ ?_, norm_gradient_multivariateGaussianSmooth_sub_le hg hb hσ⟩
  refine (hasFDerivAt_multivariateGaussianSmooth hg hb hσ μ).congr_fderiv ?_
  rw [gradient_multivariateGaussianSmooth hg hb hσ μ]

/-- Dimension-scaled `TauCeti.HasLipschitzGrad` smoothness of `multivariateGaussianSmooth g σ`
with constant `2 * Module.finrank ℝ E * M / σ ^ 2`, valid for all dimensions including `0`. -/
theorem hasLipschitzGrad_multivariateGaussianSmooth_finrank {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hb : ∀ x, |g x| ≤ M) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.HasLipschitzGrad (2 * (Module.finrank ℝ E : ℝ) * M / σ ^ 2)
      (multivariateGaussianSmooth g σ) (gradient (multivariateGaussianSmooth g σ)) := by
  have hbase := hasLipschitzGrad_multivariateGaussianSmooth hg hb hσ
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim | hdim
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    refine ⟨by positivity, fun μ ↦ ?_, fun μ₁ μ₂ ↦ ?_⟩
    · have h0 := hbase.hasFDerivAt μ
      rw [Subsingleton.elim (gradient (multivariateGaussianSmooth g σ) μ) 0] at h0 ⊢; exact h0
    · simp [Subsingleton.elim μ₁ μ₂]
  · refine hbase.mono ?_
    have hd : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    have : 2 * M ≤ 2 * (Module.finrank ℝ E : ℝ) * M := by nlinarith
    exact div_le_div_of_nonneg_right this (sq_nonneg σ)

end DerivativesAndSmoothness

/-! ### Variation with respect to the smoothing radius -/

section RadiusVariation

private lemma continuous_of_lipschitz {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {L_g : ℝ}
    (hLip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) : Continuous g :=
  Metric.continuous_iff.mpr fun x ε hε ↦ by
    refine ⟨ε / (max L_g 0 + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hxy := hLip y x
    have h1 : L_g * ‖y - x‖ ≤ max L_g 0 * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hdy : ‖y - x‖ < ε / (max L_g 0 + 1) := by simpa [dist_eq_norm] using hy
    have h3 : max L_g 0 * ‖y - x‖ ≤ max L_g 0 * (ε / (max L_g 0 + 1)) :=
      mul_le_mul_of_nonneg_left hdy.le (le_max_right _ _)
    have h4 : max L_g 0 * (ε / (max L_g 0 + 1)) <
        (max L_g 0 + 1) * (ε / (max L_g 0 + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hcancel : (max L_g 0 + 1) * (ε / (max L_g 0 + 1)) = ε := by
      field_simp [(by positivity : max L_g 0 + 1 ≠ 0)]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_comp_add_smul_of_lipschitz {g : E → ℝ} {L_g : ℝ}
    (hLip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) (σ : ℝ) (μ : E) :
    Integrable (fun ε : E ↦ g (μ + σ • ε)) (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (fun ε : E ↦ g (μ + σ • ε)) (stdGaussian E) :=
    ((continuous_of_lipschitz hLip).comp (by fun_prop)).aestronglyMeasurable
  refine ((integrable_const |g μ|).add
    (integrable_norm_stdGaussian.const_mul (max L_g 0 * |σ|))).mono' hmeas
    (ae_of_all _ fun ε ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  have htri : |g (μ + σ • ε)| ≤ |g μ| + |g (μ + σ • ε) - g μ| := by
    simpa [sub_add_cancel] using abs_add_le (g μ) (g (μ + σ • ε) - g μ)
  have hlip' : |g (μ + σ • ε) - g μ| ≤ max L_g 0 * |σ| * ‖ε‖ := by
    calc |g (μ + σ • ε) - g μ| ≤ L_g * ‖(μ + σ • ε) - μ‖ := hLip _ _
      _ = L_g * (|σ| * ‖ε‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ max L_g 0 * (|σ| * ‖ε‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (abs_nonneg σ) (norm_nonneg ε))
      _ = max L_g 0 * |σ| * ‖ε‖ := by ring
  linarith

/-- Radius-variation bound for `multivariateGaussianSmooth` in terms of the Gamma-ratio expected
standard-Gaussian norm, for globally `L_g`-Lipschitz `g`. -/
theorem abs_multivariateGaussianSmooth_sub_le {g : E → ℝ} {L_g : ℝ}
    (hLip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) (σ₁ σ₂ : ℝ) (μ : E) :
    |multivariateGaussianSmooth g σ₁ μ - multivariateGaussianSmooth g σ₂ μ| ≤
      L_g * |σ₁ - σ₂| * (√2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hi₁ := integrable_comp_add_smul_of_lipschitz hLip σ₁ μ
  have hi₂ := integrable_comp_add_smul_of_lipschitz hLip σ₂ μ
  rw [multivariateGaussianSmooth, multivariateGaussianSmooth, ← integral_sub hi₁ hi₂]
  calc |∫ ε, (g (μ + σ₁ • ε) - g (μ + σ₂ • ε)) ∂(stdGaussian E)|
      = ‖∫ ε, (g (μ + σ₁ • ε) - g (μ + σ₂ • ε)) ∂(stdGaussian E)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ ε, ‖g (μ + σ₁ • ε) - g (μ + σ₂ • ε)‖ ∂(stdGaussian E) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ε, (L_g * |σ₁ - σ₂|) * ‖ε‖ ∂(stdGaussian E) :=
        integral_mono (hi₁.sub hi₂).norm (integrable_norm_stdGaussian.const_mul _) fun ε ↦ by
          rw [Real.norm_eq_abs]
          calc |g (μ + σ₁ • ε) - g (μ + σ₂ • ε)|
              ≤ L_g * ‖(μ + σ₁ • ε) - (μ + σ₂ • ε)‖ := hLip _ _
            _ = L_g * ‖(σ₁ - σ₂) • ε‖ := by congr 2; rw [add_sub_add_left_eq_sub, sub_smul]
            _ = (L_g * |σ₁ - σ₂|) * ‖ε‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
    _ = L_g * |σ₁ - σ₂| * ∫ ε : E, ‖ε‖ ∂(stdGaussian E) := integral_const_mul _ _
    _ = _ := by rw [integral_norm_stdGaussian]

/-- Dimension-sqrt radius-variation bound for `multivariateGaussianSmooth` for globally
`L_g`-Lipschitz `g`. -/
theorem abs_multivariateGaussianSmooth_sub_le_sqrt {g : E → ℝ} {L_g : ℝ} (hLg : 0 ≤ L_g)
    (hLip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) (σ₁ σ₂ : ℝ) (μ : E) :
    |multivariateGaussianSmooth g σ₁ μ - multivariateGaussianSmooth g σ₂ μ| ≤
      L_g * √(Module.finrank ℝ E : ℝ) * |σ₁ - σ₂| := by
  have hle : √2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) ≤ √(Module.finrank ℝ E : ℝ) := by
    rw [← integral_norm_stdGaussian]; exact integral_norm_stdGaussian_le_sqrt_finrank
  calc |multivariateGaussianSmooth g σ₁ μ - multivariateGaussianSmooth g σ₂ μ|
      ≤ L_g * |σ₁ - σ₂| * (√2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) :=
        abs_multivariateGaussianSmooth_sub_le hLip σ₁ σ₂ μ
    _ ≤ L_g * |σ₁ - σ₂| * √(Module.finrank ℝ E : ℝ) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hLg (abs_nonneg _))
    _ = L_g * √(Module.finrank ℝ E : ℝ) * |σ₁ - σ₂| := by ring

/-- Radius-variation bound for `gradient (multivariateGaussianSmooth g σ)` on `[b, ∞)` (`b > 0`)
for bounded Lipschitz `g`. -/
theorem norm_gradient_multivariateGaussianSmooth_radius_sub_le {g : E → ℝ} {M L_g : ℝ}
    (hb : ∀ x, |g x| ≤ M) (hLip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    {b σ₁ σ₂ : ℝ} (hb_pos : 0 < b) (hσ₁ : b ≤ σ₁) (hσ₂ : b ≤ σ₂) (μ : E) :
    ‖gradient (multivariateGaussianSmooth g σ₁) μ -
        gradient (multivariateGaussianSmooth g σ₂) μ‖ ≤
      (M * √(Module.finrank ℝ E : ℝ) / b ^ 2 + L_g * (Module.finrank ℝ E : ℝ) / b) * |σ₁ - σ₂| := by
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hb_pos hσ₁
  have hσ₂_pos : 0 < σ₂ := lt_of_lt_of_le hb_pos hσ₂
  have hg : AEStronglyMeasurable g volume := (continuous_of_lipschitz hLip).aestronglyMeasurable
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hb 0)
  rw [gradient_multivariateGaussianSmooth hg hb hσ₁_pos.ne' μ,
    gradient_multivariateGaussianSmooth hg hb hσ₂_pos.ne' μ]
  let I₁ : E := ∫ ε : E, g (μ + σ₁ • ε) • ε ∂(stdGaussian E)
  let I₂ : E := ∫ ε : E, g (μ + σ₂ • ε) • ε ∂(stdGaussian E)
  have hint₁ := integrable_stdGaussian_smul hg hb hσ₁_pos.ne' μ
  have hint₂ := integrable_stdGaussian_smul hg hb hσ₂_pos.ne' μ
  have hsplit : σ₁⁻¹ • I₁ - σ₂⁻¹ • I₂ = (σ₁⁻¹ - σ₂⁻¹) • I₁ + σ₂⁻¹ • (I₁ - I₂) := by
    rw [sub_smul, smul_sub]; abel
  have hI₁_norm : ‖I₁‖ ≤ M * √(Module.finrank ℝ E : ℝ) :=
    (norm_integral_g_smul_stdGaussian_le hg hb hσ₁_pos.ne' μ).trans
      (mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le_sqrt_finrank hM_nn)
  have hinv_diff : |σ₁⁻¹ - σ₂⁻¹| ≤ |σ₁ - σ₂| / b ^ 2 := by
    rw [show σ₁⁻¹ - σ₂⁻¹ = (σ₂ - σ₁) / (σ₁ * σ₂) by field_simp [hσ₁_pos.ne', hσ₂_pos.ne'],
      abs_div, abs_sub_comm σ₂ σ₁, abs_of_pos (mul_pos hσ₁_pos hσ₂_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hb_pos)
      ((sq b).symm ▸ mul_le_mul hσ₁ hσ₂ hb_pos.le hσ₁_pos.le)
  have hterm₁ : ‖(σ₁⁻¹ - σ₂⁻¹) • I₁‖ ≤ (M * √(Module.finrank ℝ E : ℝ) / b ^ 2) * |σ₁ - σ₂| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |σ₁⁻¹ - σ₂⁻¹| * ‖I₁‖
        ≤ (|σ₁ - σ₂| / b ^ 2) * (M * √(Module.finrank ℝ E : ℝ)) :=
          mul_le_mul hinv_diff hI₁_norm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdiff_int : I₁ - I₂ = ∫ ε : E, (g (μ + σ₁ • ε) - g (μ + σ₂ • ε)) • ε ∂(stdGaussian E) := by
    rw [← integral_sub hint₁ hint₂]; congr 1; ext ε; rw [sub_smul]
  have hI_diff_norm : ‖I₁ - I₂‖ ≤ L_g * (Module.finrank ℝ E : ℝ) * |σ₁ - σ₂| := by
    rw [hdiff_int]
    calc ‖∫ ε : E, (g (μ + σ₁ • ε) - g (μ + σ₂ • ε)) • ε ∂(stdGaussian E)‖
        ≤ ∫ ε : E, ‖(g (μ + σ₁ • ε) - g (μ + σ₂ • ε)) • ε‖ ∂(stdGaussian E) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ε : E, (L_g * |σ₁ - σ₂|) * ‖ε‖ ^ 2 ∂(stdGaussian E) :=
          integral_mono (hint₁.sub hint₂ |>.congr (ae_of_all _ fun ε ↦ by simp [sub_smul])).norm
            (integrable_norm_sq_stdGaussian.const_mul _) fun ε ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              calc |g (μ + σ₁ • ε) - g (μ + σ₂ • ε)| * ‖ε‖
                  ≤ (L_g * ‖(μ + σ₁ • ε) - (μ + σ₂ • ε)‖) * ‖ε‖ :=
                    mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg _)
                _ = (L_g * (|σ₁ - σ₂| * ‖ε‖)) * ‖ε‖ := by
                    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
                _ = (L_g * |σ₁ - σ₂|) * ‖ε‖ ^ 2 := by ring
      _ = (L_g * |σ₁ - σ₂|) * ∫ ε : E, ‖ε‖ ^ 2 ∂(stdGaussian E) := integral_const_mul _ _
      _ = L_g * (Module.finrank ℝ E : ℝ) * |σ₁ - σ₂| := by
          rw [integral_norm_sq_stdGaussian_eq_finrank]; ring
  have hterm₂ : ‖σ₂⁻¹ • (I₁ - I₂)‖ ≤ (L_g * (Module.finrank ℝ E : ℝ) / b) * |σ₁ - σ₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ₂_pos)]
    calc σ₂⁻¹ * ‖I₁ - I₂‖
        ≤ b⁻¹ * (L_g * (Module.finrank ℝ E : ℝ) * |σ₁ - σ₂|) :=
          mul_le_mul (inv_anti₀ hb_pos hσ₂) hI_diff_norm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hsplit]
  calc ‖(σ₁⁻¹ - σ₂⁻¹) • I₁ + σ₂⁻¹ • (I₁ - I₂)‖
      ≤ ‖(σ₁⁻¹ - σ₂⁻¹) • I₁‖ + ‖σ₂⁻¹ • (I₁ - I₂)‖ := norm_add_le _ _
    _ ≤ (M * √(Module.finrank ℝ E : ℝ) / b ^ 2) * |σ₁ - σ₂| +
          (L_g * (Module.finrank ℝ E : ℝ) / b) * |σ₁ - σ₂| := add_le_add hterm₁ hterm₂
    _ = _ := by ring

end RadiusVariation

/-! ### Concrete evaluations and sharpness witnesses -/

section Witnesses

section BorelWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Closed-form Gaussian smoothing of the squared Euclidean norm on any finite-dimensional real
inner product space: `multivariateGaussianSmooth (fun x ↦ ‖x‖ ^ 2) σ μ = ‖μ‖ ^ 2 + d * σ ^ 2`. -/
theorem multivariateGaussianSmooth_norm_sq (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x : E ↦ ‖x‖ ^ 2) σ μ =
      ‖μ‖ ^ 2 + (Module.finrank ℝ E : ℝ) * σ ^ 2 := by
  have h1 : Integrable (fun _ : E ↦ ‖μ‖ ^ 2) (stdGaussian E) := integrable_const _
  have h2 : Integrable (fun ε : E ↦ 2 * σ * ⟪μ, ε⟫) (stdGaussian E) := by
    simpa [innerSL_apply_apply] using
      (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ μ)).const_mul (2 * σ)
  have h3 : Integrable (fun ε : E ↦ σ ^ 2 * ‖ε‖ ^ 2) (stdGaussian E) :=
    integrable_norm_sq_stdGaussian.const_mul (σ ^ 2)
  have h12 : Integrable (fun ε : E ↦ ‖μ‖ ^ 2 + 2 * σ * ⟪μ, ε⟫) (stdGaussian E) := h1.add h2
  have hexpand : ∀ ε : E, ‖μ + σ • ε‖ ^ 2 = ‖μ‖ ^ 2 + 2 * σ * ⟪μ, ε⟫ + σ ^ 2 * ‖ε‖ ^ 2 := fun ε ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [multivariateGaussianSmooth]
  simp_rw [hexpand]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul,
    integral_const_mul]
  have hm : ∫ ε : E, ⟪μ, ε⟫ ∂(stdGaussian E) = 0 := by
    simpa [innerSL_apply_apply] using integral_strongDual_stdGaussian (innerSL ℝ μ)
  rw [hm, integral_norm_sq_stdGaussian_eq_finrank]
  simp [mul_comm]

/-- Closed-form Gaussian smoothing of the isotropic Gaussian `x ↦ exp (-‖x‖ ^ 2 / 2)` on any
finite-dimensional real inner product space `E`. -/
theorem multivariateGaussianSmooth_exp_neg_half_norm_sq (σ : ℝ) (μ : E) :
    multivariateGaussianSmooth (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) σ μ =
      (1 + σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖μ‖ ^ 2 / (2 * (1 + σ ^ 2))) := by
  let d : ℕ := Module.finrank ℝ E
  let a : ℝ := 1 + σ ^ 2
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let ρ : E → ℝ := fun ε ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ε‖ ^ 2 / 2)
  have hρ_meas : Measurable ρ := by fun_prop
  have hρ_nn : 0 ≤ᵐ[(volume : Measure E)] ρ := ae_of_all _ fun _ ↦ by positivity
  have hunit_std : ∫ ε : E, ρ ε ∂volume = 1 := by
    have h1 := TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn
      (fun _ : E ↦ (1 : ℝ))
    have h2 : (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) = stdGaussian E := by
      dsimp only [ρ, d]; exact (TauCeti.Probability.stdGaussian_eq_withDensity_norm E).symm
    rw [h2, integral_const] at h1; simpa using h1.symm
  let c : E := (σ / a) • μ
  have hsq_id : ∀ ε : E,
      -(‖ε‖ ^ 2 + ‖μ + σ • ε‖ ^ 2) / 2 =
        -‖μ‖ ^ 2 / (2 * a) + -‖√a • (ε + c)‖ ^ 2 / 2 := fun ε ↦ by
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have h1 : ‖μ + σ • ε‖ ^ 2 = ‖μ‖ ^ 2 + 2 * σ * ⟪μ, ε⟫ + σ ^ 2 * ‖ε‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h2 : ‖√a • (ε + c)‖ ^ 2 = a * ‖ε‖ ^ 2 + 2 * σ * ⟪μ, ε⟫ + (σ ^ 2 / a) * ‖μ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a), mul_pow,
        Real.sq_sqrt ha_pos.le, norm_add_sq_real]
      dsimp only [c]
      rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
      field_simp [ha_ne]
    have ha_def : 1 + σ ^ 2 = a := rfl
    rw [h1, h2]; field_simp [ha_ne]; nlinarith [ha_def]
  have hstd : multivariateGaussianSmooth (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) σ μ =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ ε : E, Real.exp (-(‖ε‖ ^ 2 + ‖μ + σ • ε‖ ^ 2) / 2) ∂volume := by
    rw [multivariateGaussianSmooth, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn,
      ← integral_const_mul]
    congr 1; ext ε; dsimp only [ρ]; rw [smul_eq_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hvol_int : ∫ ε : E, Real.exp (-(‖ε‖ ^ 2 + ‖μ + σ • ε‖ ^ 2) / 2) ∂volume =
      Real.exp (-‖μ‖ ^ 2 / (2 * a)) *
        ∫ ε : E, Real.exp (-‖√a • (ε + c)‖ ^ 2 / 2) ∂volume := by
    simp_rw [hsq_id, Real.exp_add, integral_const_mul]
  have hshift : ∫ ε : E, Real.exp (-‖√a • (ε + c)‖ ^ 2 / 2) ∂volume =
      ∫ y : E, Real.exp (-‖√a • y‖ ^ 2 / 2) ∂volume := by
    rw [← integral_add_right_eq_self (fun y : E ↦ Real.exp (-‖√a • y‖ ^ 2 / 2)) c]
  have hscale : ∫ y : E, Real.exp (-‖√a • y‖ ^ 2 / 2) ∂volume =
      |((√a) ^ d)⁻¹| * ∫ z : E, Real.exp (-‖z‖ ^ 2 / 2) ∂volume := by
    simpa [smul_eq_mul] using
      Measure.integral_comp_smul volume (fun z : E ↦ Real.exp (-‖z‖ ^ 2 / 2)) (√a)
  have hjac : |((√a) ^ d)⁻¹| = a ^ (-(d : ℝ) / 2) := by
    rw [abs_inv, abs_pow, abs_of_nonneg (Real.sqrt_nonneg a), ← Real.rpow_natCast,
      ← Real.rpow_neg (Real.sqrt_nonneg a), Real.sqrt_eq_rpow, ← Real.rpow_mul ha_pos.le]
    congr 1; ring
  have hnorm_unit :
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : E, Real.exp (-‖z‖ ^ 2 / 2) ∂volume = 1 := by
    rw [← hunit_std, ← integral_const_mul]
  rw [hstd, hvol_int, hshift, hscale, hjac]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.exp (-‖μ‖ ^ 2 / (2 * a)) *
          (a ^ (-(d : ℝ) / 2) * ∫ z : E, Real.exp (-‖z‖ ^ 2 / 2) ∂volume))
      = a ^ (-(d : ℝ) / 2) * Real.exp (-‖μ‖ ^ 2 / (2 * a)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : E, Real.exp (-‖z‖ ^ 2 / 2) ∂volume) := by ring
    _ = _ := by rw [hnorm_unit, mul_one]

/-- Positive non-vacuity witness for `exists_isMaxOn_multivariateGaussianSmooth`: the Gaussian
smoothing of `x ↦ exp (-‖x‖ ^ 2 / 2)` attains its global maximum on `Set.univ` at `0`. -/
theorem isMaxOn_multivariateGaussianSmooth_exp_neg_half_norm_sq_zero (σ : ℝ) :
    IsMaxOn (multivariateGaussianSmooth (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) σ)
      Set.univ (0 : E) := by
  intro μ _
  rw [Set.mem_ofPred_eq, multivariateGaussianSmooth_exp_neg_half_norm_sq,
    multivariateGaussianSmooth_exp_neg_half_norm_sq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) ?_
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Sharpness witness for boundedness of `g`: on any nontrivial `E`, smoothing the unbounded
quadratic `x ↦ ‖x‖ ^ 2` fails global `LipschitzWith` for every `σ : ℝ` and every constant `K`. -/
theorem not_lipschitzWith_multivariateGaussianSmooth_norm_sq [Nontrivial E] (σ : ℝ) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (multivariateGaussianSmooth (fun x : E ↦ ‖x‖ ^ 2) σ) := by
  rintro ⟨K, hK⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  let t : ℝ := (K : ℝ) + 1
  have ht : 0 < t := by positivity
  have hdist := hK.dist_le_mul (t • u) (0 : E)
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_smul, hu, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ht, multivariateGaussianSmooth_norm_sq,
    multivariateGaussianSmooth_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, hu,
    mul_one, Real.norm_eq_abs, abs_of_pos ht, add_sub_cancel_right,
    abs_of_nonneg (sq_nonneg t)] at hdist
  nlinarith [show (K : ℝ) < t by dsimp only [t]; linarith]

end BorelWitnesses

section ZeroRadiusWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Sharpness witness for `σ ≠ 0`: on any nontrivial `E`, at `σ = 0` even the bounded continuous
function `x ↦ min 1 (√‖x‖)` fails global `LipschitzWith` for every constant `K`. -/
theorem not_lipschitzWith_multivariateGaussianSmooth_zero_radius [Nontrivial E] :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (multivariateGaussianSmooth (fun x : E ↦ min 1 (√‖x‖)) 0) := by
  rintro ⟨K, hK⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  let t : ℝ := ((K : ℝ) + 2)⁻¹ ^ 2
  have ht_pos : 0 < t := by positivity
  have hsqrt_t : √t = ((K : ℝ) + 2)⁻¹ := by dsimp only [t]; rw [Real.sqrt_sq (by positivity)]
  have hdist := hK.dist_le_mul (t • u) (0 : E)
  simp only [multivariateGaussianSmooth_zero, norm_zero, Real.sqrt_zero, dist_eq_norm, sub_zero,
    Real.norm_eq_abs] at hdist
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos, hsqrt_t,
    min_eq_right (inv_le_one_of_one_le₀ (by linarith [K.coe_nonneg])), min_eq_right zero_le_one,
    sub_zero, abs_of_pos (by positivity)] at hdist
  have hmul : ((K : ℝ) + 2)⁻¹ * ((K : ℝ) + 2) ^ 2 ≤
      (K : ℝ) * (((K : ℝ) + 2)⁻¹ ^ 2 * ((K : ℝ) + 2) ^ 2) := by
    dsimp only [t] at hdist
    calc ((K : ℝ) + 2)⁻¹ * ((K : ℝ) + 2) ^ 2
        ≤ ((K : ℝ) * ((K : ℝ) + 2)⁻¹ ^ 2) * ((K : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hdist (by positivity)
      _ = _ := by ring
  have h1 : ((K : ℝ) + 2)⁻¹ * ((K : ℝ) + 2) ^ 2 = (K : ℝ) + 2 := by
    field_simp [(by positivity : (K : ℝ) + 2 ≠ 0)]
  have h2 : ((K : ℝ) + 2)⁻¹ ^ 2 * ((K : ℝ) + 2) ^ 2 = 1 := by
    field_simp [(by positivity : (K : ℝ) + 2 ≠ 0)]
  rw [h1, h2, mul_one] at hmul
  linarith

end ZeroRadiusWitness

end Witnesses

end ProbabilityTheory
