module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Moments.ComplexMGF

/-!
# The Normal Inverse Gaussian Distribution

This module develops the four-parameter normal inverse Gaussian (NIG) distribution
`ProbabilityTheory.normalInvGaussianMeasure α β μ δ` on `ℝ`, introduced by Barndorff-Nielsen
as a normal variance–mean mixture against an inverse Gaussian mixing law and closed under
convolution and nonzero affine transformations.

For tail heaviness `α`, skewness `β` with `|β| < α`, location `μ ∈ ℝ`, and scale `δ > 0`, write
`normalInvGaussianScaleGamma α β = √(α ^ 2 - β ^ 2)`. Drawing a latent variance `Z` from the
inverse Gaussian law
`TauCeti.Probability.inverseGaussianMeasure (δ / normalInvGaussianScaleGamma α β) (δ ^ 2)` and
conditionally sampling `X | Z = z ~ N(μ + β * z, z)` defines
`normalInvGaussianMeasure α β μ δ`. Outside the valid parameter cone `|β| < α ∧ 0 < δ`, both
`normalInvGaussianMixingMeasure` and `normalInvGaussianMeasure` totalize to the zero measure.

Using Tonelli's theorem on the Giry monad bind together with Basset–Macdonald normalization of
`ProbabilityTheory.gigKernel (-1)` and order symmetry `Real.besselK_neg_left`, we prove that
`normalInvGaussianMeasure α β μ δ` has Lebesgue density `normalInvGaussianPDF α β μ δ` given by
Macdonald's modified Bessel function `K₁`, establish exact first and second moments, zero-mean
centering, variance, moment- and cumulant-generating functions on the closed interval
`[-(α + β), α - β]`, the characteristic function via analytic continuation of the complex MGF,
affine transformation rules, and concrete interior and boundary witnesses.

## Main declarations

* `ProbabilityTheory.normalInvGaussianScaleGamma`,
  `ProbabilityTheory.normalInvGaussianMixingMeasure`, `ProbabilityTheory.normalInvGaussianMeasure`,
  `ProbabilityTheory.normalInvGaussianCenteredLoc`: parameter helper `√(α ^ 2 - β ^ 2)`, inverse
  Gaussian mixing measure, normal variance–mean mixture law, and zero-mean location
  `-(δ * β / normalInvGaussianScaleGamma α β)`.
* `ProbabilityTheory.normalInvGaussianPDFReal`, `ProbabilityTheory.normalInvGaussianPDF`,
  `ProbabilityTheory.normalInvGaussianMeasure_eq_withDensity`,
  `ProbabilityTheory.integral_normalInvGaussianPDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_normalInvGaussianMeasure`,
  `ProbabilityTheory.pdf_eq_normalInvGaussianPDF_of_hasLaw`,
  `ProbabilityTheory.rnDeriv_normalInvGaussianMeasure`: modified-Bessel `K₁` Lebesgue density and
  Radon–Nikodym characterization.
* `ProbabilityTheory.memLp_id_normalInvGaussianMeasure`,
  `ProbabilityTheory.integrable_id_normalInvGaussianMeasure`,
  `ProbabilityTheory.integral_id_normalInvGaussianMeasure`,
  `ProbabilityTheory.integral_id_normalInvGaussianMeasure_centered`,
  `ProbabilityTheory.integral_sq_normalInvGaussianMeasure`,
  `ProbabilityTheory.variance_id_normalInvGaussianMeasure`: `L²` integrability, mean, zero-mean
  centering, raw second moment, and variance.
* `ProbabilityTheory.integrable_exp_mul_normalInvGaussianMeasure_iff`,
  `ProbabilityTheory.mgf_id_normalInvGaussianMeasure`,
  `ProbabilityTheory.cgf_id_normalInvGaussianMeasure`,
  `ProbabilityTheory.charFun_normalInvGaussianMeasure`: exponential-moment domain `|β + t| ≤ α`,
  moment-generating function, cumulant-generating function, and characteristic function.
* `ProbabilityTheory.normalInvGaussianMeasure_conv`,
  `ProbabilityTheory.normalInvGaussianMeasure_map_mul_of_pos`,
  `ProbabilityTheory.normalInvGaussianMeasure_map_neg`,
  `ProbabilityTheory.normalInvGaussianMeasure_map_add_const`,
  `ProbabilityTheory.normalInvGaussianMeasure_map_const_add`: convolution closure, positive
  dilation, reflection, and translation closure.
* `ProbabilityTheory.isProbabilityMeasure_normalInvGaussianMeasure_std`,
  `ProbabilityTheory.integral_id_normalInvGaussianMeasure_std`,
  `ProbabilityTheory.variance_id_normalInvGaussianMeasure_std`,
  `ProbabilityTheory.normalInvGaussianMeasure_one_one_zero_one`,
  `ProbabilityTheory.not_isProbabilityMeasure_normalInvGaussianMeasure_one_one_zero_one`: symmetric
  standard witness and boundary non-probability sharpness at `α = β = 1`.

## References

* O. E. Barndorff-Nielsen, *Normal inverse Gaussian distributions and stochastic volatility
  modelling*, Scand. J. Stat. **24**(1) (1997), 1–13.
* O. E. Barndorff-Nielsen, *Processes of normal inverse Gaussian type*, Finance Stoch. **2**(1)
  (1997), 41–68.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Parameter helper and inverse Gaussian mixing measure -/

/-- Transverse tail-decay parameter `γ = √(α ^ 2 - β ^ 2)` of the normal inverse Gaussian law. -/
def normalInvGaussianScaleGamma (α β : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 - β ^ 2)

theorem normalInvGaussianScaleGamma_def (α β : ℝ) : normalInvGaussianScaleGamma α β =
    Real.sqrt (α ^ 2 - β ^ 2) := by rfl

/-- `normalInvGaussianScaleGamma α β` is nonnegative for all `α, β : ℝ`. -/
theorem normalInvGaussianScaleGamma_nonneg (α β : ℝ) : 0 ≤ normalInvGaussianScaleGamma α β :=
  Real.sqrt_nonneg _

@[simp]
theorem normalInvGaussianScaleGamma_neg_right (α β : ℝ) : normalInvGaussianScaleGamma α (-β) =
    normalInvGaussianScaleGamma α β := by
  simp [normalInvGaussianScaleGamma_def]

/-- For `0 ≤ α`, `normalInvGaussianScaleGamma α 0 = α`. -/
theorem normalInvGaussianScaleGamma_zero_right {α : ℝ} (hα : 0 ≤ α) :
    normalInvGaussianScaleGamma α 0 = α := by
  rw [normalInvGaussianScaleGamma_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hα]

private lemma sub_sq_pos_of_abs_lt {α β : ℝ} (hαβ : |β| < α) : 0 < α ^ 2 - β ^ 2 := by
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hαβ
  have hsq : β ^ 2 < α ^ 2 := by
    rw [← sq_abs β, ← sq_abs α, abs_of_pos hα]
    exact pow_lt_pow_left₀ hαβ (abs_nonneg β) two_ne_zero
  exact sub_pos.mpr hsq

private lemma sub_sq_nonneg_of_abs_le {α β : ℝ} (hαβ : |β| ≤ α) : 0 ≤ α ^ 2 - β ^ 2 := by
  have hα : 0 ≤ α := (abs_nonneg β).trans hαβ
  have hsq : β ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs β, ← sq_abs α, abs_of_nonneg hα]
    exact pow_le_pow_left₀ (abs_nonneg β) hαβ 2
  exact sub_nonneg.mpr hsq

/-- Strict positivity `0 < normalInvGaussianScaleGamma α β` inside the valid cone `|β| < α`. -/
theorem normalInvGaussianScaleGamma_pos {α β : ℝ} (hαβ : |β| < α) :
    0 < normalInvGaussianScaleGamma α β :=
  Real.sqrt_pos.mpr (sub_sq_pos_of_abs_lt hαβ)

/-- Squared identity `normalInvGaussianScaleGamma α β ^ 2 = α ^ 2 - β ^ 2` whenever
`|β| ≤ α`. -/
theorem normalInvGaussianScaleGamma_sq {α β : ℝ} (hαβ : |β| ≤ α) :
    normalInvGaussianScaleGamma α β ^ 2 = α ^ 2 - β ^ 2 :=
  Real.sq_sqrt (sub_sq_nonneg_of_abs_le hαβ)

/-- Positive homogeneous scaling
`normalInvGaussianScaleGamma (α / c) (β / c) = normalInvGaussianScaleGamma α β / c` for `0 < c`. -/
theorem normalInvGaussianScaleGamma_div_of_pos (α β : ℝ) {c : ℝ} (hc : 0 < c) :
    normalInvGaussianScaleGamma (α / c) (β / c) = normalInvGaussianScaleGamma α β / c := by
  rw [normalInvGaussianScaleGamma_def, normalInvGaussianScaleGamma_def, div_pow, div_pow, ← sub_div,
    Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Mixing law `IG(δ / normalInvGaussianScaleGamma α β, δ ^ 2)` of the normal inverse Gaussian
distribution, totalized to `0` outside `|β| < α ∧ 0 < δ`. -/
def normalInvGaussianMixingMeasure (α β δ : ℝ) : Measure ℝ :=
  if |β| < α ∧ 0 < δ then
    TauCeti.Probability.inverseGaussianMeasure (δ / normalInvGaussianScaleGamma α β) (δ ^ 2)
  else 0

theorem normalInvGaussianMixingMeasure_def (α β δ : ℝ) :
    normalInvGaussianMixingMeasure α β δ =
      if |β| < α ∧ 0 < δ then
        TauCeti.Probability.inverseGaussianMeasure (δ / normalInvGaussianScaleGamma α β) (δ ^ 2)
      else 0 := by rfl

/-- At valid parameters `|β| < α` and `0 < δ`, `normalInvGaussianMixingMeasure α β δ` is the
inverse Gaussian law with mean `δ / normalInvGaussianScaleGamma α β` and shape `δ ^ 2`. -/
theorem normalInvGaussianMixingMeasure_of_valid {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) :
    normalInvGaussianMixingMeasure α β δ =
      TauCeti.Probability.inverseGaussianMeasure (δ / normalInvGaussianScaleGamma α β) (δ ^ 2) :=
  ite_eq_left ⟨hαβ, hδ⟩

@[simp]
theorem normalInvGaussianMixingMeasure_of_not_valid {α β δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) :
    normalInvGaussianMixingMeasure α β δ = 0 :=
  ite_eq_right h

/-- Every NIG mixing measure is finite, including the zero measure at invalid parameters. -/
instance instIsFiniteMeasureNormalInvGaussianMixingMeasure (α β δ : ℝ) :
    IsFiniteMeasure (normalInvGaussianMixingMeasure α β δ) := by
  rw [normalInvGaussianMixingMeasure_def]
  split_ifs <;> infer_instance

/-- For `|β| < α` and `0 < δ`, `normalInvGaussianMixingMeasure α β δ` is a probability
measure. -/
theorem isProbabilityMeasure_normalInvGaussianMixingMeasure {α β δ : ℝ} (hαβ : |β| < α)
    (hδ : 0 < δ) :
    IsProbabilityMeasure (normalInvGaussianMixingMeasure α β δ) := by
  rw [normalInvGaussianMixingMeasure_of_valid hαβ hδ]
  exact TauCeti.Probability.isProbabilityMeasure_inverseGaussianMeasure
    (div_pos hδ (normalInvGaussianScaleGamma_pos hαβ)) (sq_pos_of_pos hδ)

@[simp]
theorem isProbabilityMeasure_normalInvGaussianMixingMeasure_iff (α β δ : ℝ) :
    IsProbabilityMeasure (normalInvGaussianMixingMeasure α β δ) ↔ |β| < α ∧ 0 < δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_normalInvGaussianMixingMeasure h.1 h.2⟩
  by_contra hnv
  rw [normalInvGaussianMixingMeasure_of_not_valid hnv] at h
  exact not_isProbabilityMeasure_zero h

/-- Samples from `normalInvGaussianMixingMeasure α β δ` are almost surely positive for all
parameter values. -/
theorem ae_pos_normalInvGaussianMixingMeasure (α β δ : ℝ) :
    ∀ᵐ z ∂normalInvGaussianMixingMeasure α β δ, 0 < z := by
  by_cases h : |β| < α ∧ 0 < δ
  · rw [normalInvGaussianMixingMeasure_of_valid h.1 h.2]
    exact TauCeti.Probability.ae_pos_inverseGaussianMeasure _ _
  · simp [normalInvGaussianMixingMeasure_of_not_valid h]

/-! ### Normal inverse Gaussian measure as a normal variance–mean mixture -/

private lemma measurable_normalInvGaussianCondKernel (β μ : ℝ) :
    Measurable fun z : ℝ ↦ gaussianReal (μ + β * z) z.toNNReal :=
  measurable_gaussianReal.comp
    ((measurable_const.add (measurable_const.mul measurable_id)).prodMk measurable_real_toNNReal)

/-- Normal inverse Gaussian measure `NIG(α, β, μ, δ)` on `ℝ`, defined for `|β| < α` and `0 < δ`
as the normal variance–mean mixture
`(normalInvGaussianMixingMeasure α β δ).bind (fun z ↦ N(μ + β * z, z))` and totalized to `0`
outside the valid parameter cone. -/
def normalInvGaussianMeasure (α β μ δ : ℝ) : Measure ℝ :=
  if |β| < α ∧ 0 < δ then
    (normalInvGaussianMixingMeasure α β δ).bind (fun z ↦ gaussianReal (μ + β * z) z.toNNReal)
  else 0

theorem normalInvGaussianMeasure_def (α β μ δ : ℝ) :
    normalInvGaussianMeasure α β μ δ =
      if |β| < α ∧ 0 < δ then
        (normalInvGaussianMixingMeasure α β δ).bind (fun z ↦ gaussianReal (μ + β * z) z.toNNReal)
      else 0 := by rfl

/-- At valid parameters `|β| < α` and `0 < δ`, `normalInvGaussianMeasure α β μ δ` unfolds to the
Giry bind of `normalInvGaussianMixingMeasure α β δ` with the Gaussian variance–mean kernel. -/
theorem normalInvGaussianMeasure_of_valid {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    normalInvGaussianMeasure α β μ δ =
      (normalInvGaussianMixingMeasure α β δ).bind (fun z ↦ gaussianReal (μ + β * z) z.toNNReal) :=
  ite_eq_left ⟨hαβ, hδ⟩

@[simp]
theorem normalInvGaussianMeasure_of_not_valid {α β δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) (μ : ℝ) :
    normalInvGaussianMeasure α β μ δ = 0 :=
  ite_eq_right h

/-- Because `normalInvGaussianMixingMeasure` already vanishes outside `|β| < α ∧ 0 < δ`,
`normalInvGaussianMeasure` equals the mixture bind unconditionally across all parameters. -/
theorem normalInvGaussianMeasure_eq_bind (α β μ δ : ℝ) :
    normalInvGaussianMeasure α β μ δ =
      (normalInvGaussianMixingMeasure α β δ).bind (fun z ↦ gaussianReal (μ +
        β * z) z.toNNReal) := by
  by_cases h : |β| < α ∧ 0 < δ
  · exact normalInvGaussianMeasure_of_valid h.1 h.2 μ
  · rw [normalInvGaussianMeasure_of_not_valid h, normalInvGaussianMixingMeasure_of_not_valid h,
    Measure.bind_zero_left]

/-- For `|β| < α` and `0 < δ`, `normalInvGaussianMeasure α β μ δ` is a probability measure. -/
theorem isProbabilityMeasure_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ)
    (μ : ℝ) :
    IsProbabilityMeasure (normalInvGaussianMeasure α β μ δ) := by
  have := isProbabilityMeasure_normalInvGaussianMixingMeasure hαβ hδ
  refine ⟨?_⟩
  rw [normalInvGaussianMeasure_of_valid hαβ hδ μ,
    Measure.bind_apply MeasurableSet.univ (measurable_normalInvGaussianCondKernel β μ).aemeasurable]
  simp

/-- Every normal inverse Gaussian measure is finite, including the zero measure at invalid
parameters. -/
instance instIsFiniteMeasureNormalInvGaussianMeasure (α β μ δ : ℝ) :
    IsFiniteMeasure (normalInvGaussianMeasure α β μ δ) := by
  by_cases h : |β| < α ∧ 0 < δ
  · have := isProbabilityMeasure_normalInvGaussianMeasure h.1 h.2 μ
    infer_instance
  · rw [normalInvGaussianMeasure_of_not_valid h]
    infer_instance

@[simp]
theorem isProbabilityMeasure_normalInvGaussianMeasure_iff (α β μ δ : ℝ) :
    IsProbabilityMeasure (normalInvGaussianMeasure α β μ δ) ↔ |β| < α ∧ 0 < δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_normalInvGaussianMeasure h.1 h.2 μ⟩
  by_contra hnv
  rw [normalInvGaussianMeasure_of_not_valid hnv] at h
  exact not_isProbabilityMeasure_zero h

/-! ### Modified-Bessel `K₁` Lebesgue density and `withDensity` characterization -/

/-- Real-valued Lebesgue density of `normalInvGaussianMeasure α β μ δ` expressed via Macdonald's
modified Bessel function `Real.besselK 1`, vanishing outside `|β| < α ∧ 0 < δ`. -/
def normalInvGaussianPDFReal (α β μ δ x : ℝ) : ℝ :=
  if |β| < α ∧ 0 < δ then
    (α * δ * Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (x - μ) ^ 2))) /
      (Real.pi * Real.sqrt (δ ^ 2 + (x - μ) ^ 2)) *
      Real.exp (δ * normalInvGaussianScaleGamma α β + β * (x - μ))
  else 0

/-- `ℝ≥0∞`-valued Lebesgue density of `normalInvGaussianMeasure α β μ δ`. -/
def normalInvGaussianPDF (α β μ δ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalInvGaussianPDFReal α β μ δ x)

theorem normalInvGaussianPDFReal_def (α β μ δ x : ℝ) :
    normalInvGaussianPDFReal α β μ δ x =
      if |β| < α ∧ 0 < δ then
        (α * δ * Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (x - μ) ^ 2))) /
          (Real.pi * Real.sqrt (δ ^ 2 + (x - μ) ^ 2)) *
          Real.exp (δ * normalInvGaussianScaleGamma α β + β * (x - μ))
      else 0 := by rfl

theorem normalInvGaussianPDF_eq_ofReal (α β μ δ x : ℝ) :
    normalInvGaussianPDF α β μ δ x = ENNReal.ofReal (normalInvGaussianPDFReal α β μ δ x) := by rfl

/-- At valid parameters `|β| < α` and `0 < δ`, `normalInvGaussianPDFReal` takes its modified-Bessel
`K₁` form. -/
theorem normalInvGaussianPDFReal_of_valid {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ x : ℝ) :
    normalInvGaussianPDFReal α β μ δ x =
      (α * δ * Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (x - μ) ^ 2))) /
        (Real.pi * Real.sqrt (δ ^ 2 + (x - μ) ^ 2)) *
        Real.exp (δ * normalInvGaussianScaleGamma α β + β * (x - μ)) :=
  ite_eq_left ⟨hαβ, hδ⟩

@[simp]
theorem normalInvGaussianPDFReal_of_not_valid {α β δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) (μ x : ℝ) :
    normalInvGaussianPDFReal α β μ δ x = 0 :=
  ite_eq_right h

@[simp]
theorem normalInvGaussianPDF_of_not_valid {α β δ : ℝ} (h : ¬ (|β| < α ∧ 0 < δ)) (μ x : ℝ) :
    normalInvGaussianPDF α β μ δ x = 0 := by
  rw [normalInvGaussianPDF_eq_ofReal, normalInvGaussianPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- For `|β| < α` and `0 < δ`, the real NIG density is strictly positive on all of `ℝ`. -/
theorem normalInvGaussianPDFReal_pos {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ x : ℝ) :
    0 < normalInvGaussianPDFReal α β μ δ x := by
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hαβ
  have hr : 0 < Real.sqrt (δ ^ 2 + (x - μ) ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _))
  have hbessel : 0 < Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (x - μ) ^ 2)) :=
    Real.besselK_pos 1 (mul_pos hα hr)
  rw [normalInvGaussianPDFReal_of_valid hαβ hδ]
  positivity

/-- The real NIG density is nonnegative everywhere. -/
theorem normalInvGaussianPDFReal_nonneg (α β μ δ x : ℝ) : 0 ≤
    normalInvGaussianPDFReal α β μ δ x := by
  by_cases h : |β| < α ∧ 0 < δ
  · exact (normalInvGaussianPDFReal_pos h.1 h.2 μ x).le
  · simp [normalInvGaussianPDFReal_of_not_valid h]

@[simp]
theorem toReal_normalInvGaussianPDF (α β μ δ x : ℝ) : (normalInvGaussianPDF α β μ δ x).toReal =
    normalInvGaussianPDFReal α β μ δ x :=
  ENNReal.toReal_ofReal (normalInvGaussianPDFReal_nonneg α β μ δ x)

private lemma measurable_besselK_one : Measurable (Real.besselK 1) := by
  rw [funext (Real.besselK_def 1)]
  exact (show Continuous fun p : ℝ × ℝ ↦
      Real.exp (-p.1 * Real.cosh p.2) * Real.cosh (1 * p.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

/-- Joint Borel measurability of `normalInvGaussianPDFReal` in `(α, β, μ, δ, x)`. -/
@[fun_prop]
theorem measurable_uncurry_normalInvGaussianPDFReal :
    Measurable fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
      normalInvGaussianPDFReal p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  simp_rw [normalInvGaussianPDFReal_def, normalInvGaussianScaleGamma_def]
  have hcond : MeasurableSet {p : (ℝ × ℝ × ℝ × ℝ) × ℝ |
      |p.1.2.1| < p.1.1 ∧ 0 < p.1.2.2.2} :=
    (measurableSet_lt (by fun_prop) measurable_fst.fst).inter
      (measurableSet_lt measurable_const measurable_fst.snd.snd.snd)
  have hbessel : Measurable fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
      Real.besselK 1 (p.1.1 * Real.sqrt (p.1.2.2.2 ^ 2 + (p.2 - p.1.2.2.1) ^ 2)) :=
    measurable_besselK_one.comp (by fun_prop)
  exact Measurable.ite hcond
    (((by fun_prop : Measurable fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.1 * p.1.2.2.2).mul
      hbessel).div (by fun_prop) |>.mul (by fun_prop))
    measurable_const

/-- Joint Borel measurability of `normalInvGaussianPDF` in `(α, β, μ, δ, x)`. -/
@[fun_prop]
theorem measurable_uncurry_normalInvGaussianPDF :
    Measurable fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
      normalInvGaussianPDF p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 :=
  measurable_uncurry_normalInvGaussianPDFReal.ennreal_ofReal

/-- Borel measurability of `normalInvGaussianPDFReal α β μ δ`. -/
@[fun_prop]
theorem measurable_normalInvGaussianPDFReal (α β μ δ : ℝ)
    : Measurable (normalInvGaussianPDFReal α β μ δ) :=
  measurable_uncurry_normalInvGaussianPDFReal.comp (measurable_prodMk_left (x := (α, β, μ, δ)))

/-- Borel measurability of `normalInvGaussianPDF α β μ δ`. -/
@[fun_prop]
theorem measurable_normalInvGaussianPDF (α β μ δ : ℝ) : Measurable (normalInvGaussianPDF α β μ δ) :=
  (measurable_normalInvGaussianPDFReal α β μ δ).ennreal_ofReal

private lemma mix_integrand_eq_gigKernel {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ x z : ℝ) :
    TauCeti.Probability.inverseGaussianPDFReal (δ / normalInvGaussianScaleGamma α β) (δ ^ 2) z *
        gaussianPDFReal (μ + β * z) z.toNNReal x =
      (δ / (2 * Real.pi) * Real.exp (δ * normalInvGaussianScaleGamma α β + β * (x - μ))) *
        gigKernel (-1) (α ^ 2) (δ ^ 2 + (x - μ) ^ 2) z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hz, zero_mul,
      gigKernel_of_nonpos _ _ _ hz, mul_zero]
  · set γ := normalInvGaussianScaleGamma α β
    have hγ : 0 < γ := normalInvGaussianScaleGamma_pos hαβ
    have hγsq : γ ^ 2 = α ^ 2 - β ^ 2 := normalInvGaussianScaleGamma_sq hαβ.le
    have hm : 0 < δ / γ := div_pos hδ hγ
    have hlam : 0 < δ ^ 2 := sq_pos_of_pos hδ
    rw [TauCeti.Probability.inverseGaussianPDFReal_of_pos hm hlam hz, gaussianPDFReal_def,
      Real.coe_toNNReal z hz.le, gigKernel_of_pos _ _ _ hz]
    have hpref : Real.sqrt (δ ^ 2 / (2 * Real.pi * z ^ 3)) *
        (Real.sqrt (2 * Real.pi * z))⁻¹ = (δ / (2 * Real.pi)) * z ^ (-1 - 1 : ℝ) := by
      have hzpow : z ^ (-1 - 1 : ℝ) = (z ^ 2)⁻¹ := by
        rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le,
          Real.rpow_natCast]
      have hprod : Real.sqrt (2 * Real.pi * z ^ 3) * Real.sqrt (2 * Real.pi * z) =
          2 * Real.pi * z ^ 2 := by
        rw [← Real.sqrt_mul (by positivity),
          show 2 * Real.pi * z ^ 3 * (2 * Real.pi * z) = (2 * Real.pi * z ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hzpow, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le, div_eq_mul_inv, mul_assoc,
        ← mul_inv, hprod]
      field_simp [Real.pi_ne_zero, hz.ne']
    have hexp : -(δ ^ 2 * (z - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * z) +
        -(x - (μ + β * z)) ^ 2 / (2 * z) =
        (δ * γ + β * (x - μ)) + (-(α ^ 2 * z + (δ ^ 2 + (x - μ) ^ 2) / z) / 2) := by
      field_simp [hδ.ne', hγ.ne', hz.ne']
      linear_combination -z ^ 2 * hγsq
    calc Real.sqrt (δ ^ 2 / (2 * Real.pi * z ^ 3)) *
          Real.exp (-(δ ^ 2 * (z - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * z)) *
          ((Real.sqrt (2 * Real.pi * z))⁻¹ * Real.exp (-(x - (μ + β * z)) ^ 2 / (2 * z)))
        = (Real.sqrt (δ ^ 2 / (2 * Real.pi * z ^ 3)) * (Real.sqrt (2 * Real.pi * z))⁻¹) *
            (Real.exp (-(δ ^ 2 * (z - δ / γ) ^ 2) / (2 * (δ / γ) ^ 2 * z)) *
              Real.exp (-(x - (μ + β * z)) ^ 2 / (2 * z))) := by ring
      _ = (δ / (2 * Real.pi) * z ^ (-1 - 1 : ℝ)) *
            Real.exp ((δ * γ + β * (x - μ)) +
              (-(α ^ 2 * z + (δ ^ 2 + (x - μ) ^ 2) / z) / 2)) := by
            rw [hpref, ← Real.exp_add, hexp]
      _ = (δ / (2 * Real.pi) * Real.exp (δ * γ + β * (x - μ))) *
            (z ^ (-1 - 1 : ℝ) * Real.exp (-(α ^ 2 * z + (δ ^ 2 + (x - μ) ^ 2) / z) / 2)) := by
            rw [Real.exp_add]; ring

private lemma lintegral_gaussianPDF_normalInvGaussianMixingMeasure {α β δ : ℝ}
    (hαβ : |β| < α) (hδ : 0 < δ) (μ x : ℝ) :
    ∫⁻ z, gaussianPDF (μ + β * z) z.toNNReal x ∂normalInvGaussianMixingMeasure α β δ =
      normalInvGaussianPDF α β μ δ x := by
  set γ := normalInvGaussianScaleGamma α β
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hαβ
  have hγ : 0 < γ := normalInvGaussianScaleGamma_pos hαβ
  have ha : 0 < α ^ 2 := sq_pos_of_pos hα
  set b := δ ^ 2 + (x - μ) ^ 2
  have hb : 0 < b := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hgmeas : Measurable fun z : ℝ ↦ gaussianPDF (μ + β * z) z.toNNReal x := by
    change Measurable ((fun q : ℝ × ℝ≥0 × ℝ ↦ gaussianPDF q.1 q.2.1 q.2.2) ∘
      fun z : ℝ ↦ (μ + β * z, z.toNNReal, x))
    exact measurable_uncurry_gaussianPDF.comp (by fun_prop)
  rw [normalInvGaussianMixingMeasure_of_valid hαβ hδ,
    TauCeti.Probability.inverseGaussianMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_inverseGaussianPDF _ _) hgmeas]
  have hcongr : (fun z : ℝ ↦
      TauCeti.Probability.inverseGaussianPDF (δ / γ) (δ ^ 2) z *
        gaussianPDF (μ + β * z) z.toNNReal x) =
      fun z : ℝ ↦ ENNReal.ofReal
        ((δ / (2 * Real.pi) * Real.exp (δ * γ + β * (x - μ))) *
          gigKernel (-1) (α ^ 2) b z) := by
    ext z
    rw [TauCeti.Probability.inverseGaussianPDF_eq_ofReal, gaussianPDF_def,
      ← ENNReal.ofReal_mul (TauCeti.Probability.inverseGaussianPDFReal_nonneg _ _ _),
      mix_integrand_eq_gigKernel hαβ hδ μ x z]
  set C := δ / (2 * Real.pi) * Real.exp (δ * γ + β * (x - μ))
  have hC : 0 ≤ C := by positivity
  have hint : Integrable (fun z : ℝ ↦ C * gigKernel (-1) (α ^ 2) b z) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine (integrableOn_zero.congr_fun (fun z hz ↦ ?_) measurableSet_Iic).union
      ((integrableOn_gigKernel_Ioi (-1) ha hb).const_mul C)
    simp [gigKernel_of_nonpos _ _ _ hz]
  rw [Pi.mul_def, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ mul_nonneg hC (gigKernel_nonneg _ _ _ z)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun z hz ↦ by simp [gigKernel_of_nonpos _ _ _ (not_lt.mp hz)]),
    integral_const_mul, integral_gigKernel_Ioi (-1) ha hb, normalInvGaussianPDF_eq_ofReal,
    normalInvGaussianPDFReal_of_valid hαβ hδ μ x]
  congr 1
  rw [gigNormConst_def, Real.besselK_neg_left,
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hpow : (b / α ^ 2) ^ ((-1 : ℝ) / 2) = α / Real.sqrt b := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hb ha).le,
      ← Real.sqrt_eq_rpow, Real.sqrt_div hb.le, Real.sqrt_sq hα.le, inv_div]
  rw [hpow]
  have hrb : Real.sqrt (δ ^ 2 + (x - μ) ^ 2) ≠ 0 := hr.ne'
  dsimp only [C, γ, b]
  field_simp [Real.pi_ne_zero, hrb]

/-- **Modified-Bessel `K₁` density theorem**: `normalInvGaussianMeasure α β μ δ` equals Lebesgue
measure weighted by `normalInvGaussianPDF α β μ δ` across all parameter values. -/
theorem normalInvGaussianMeasure_eq_withDensity (α β μ δ : ℝ) :
    normalInvGaussianMeasure α β μ δ = volume.withDensity (normalInvGaussianPDF α β μ δ) := by
  by_cases h : |β| < α ∧ 0 < δ
  · rw [normalInvGaussianMeasure_of_valid h.1 h.2 μ]
    have hf : Measurable (Function.uncurry fun z x : ℝ ↦
        gaussianPDF (μ + β * z) z.toNNReal x) := by
      change Measurable ((fun q : ℝ × ℝ≥0 × ℝ ↦ gaussianPDF q.1 q.2.1 q.2.2) ∘
        fun p : ℝ × ℝ ↦ (μ + β * p.1, p.1.toNNReal, p.2))
      exact measurable_uncurry_gaussianPDF.comp (by fun_prop)
    have hK : (fun z : ℝ ↦ gaussianReal (μ +
      β * z) z.toNNReal) =ᵐ[normalInvGaussianMixingMeasure α β δ]
        fun z : ℝ ↦ volume.withDensity (gaussianPDF (μ + β * z) z.toNNReal) := by
      filter_upwards [ae_pos_normalInvGaussianMixingMeasure α β δ] with z hz
      exact gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hz).ne'
    rw [Measure.bind_eq_withDensity_of_ae_eq (normalInvGaussianMixingMeasure α β δ) volume hf hK]
    congr 1
    ext x
    exact lintegral_gaussianPDF_normalInvGaussianMixingMeasure h.1 h.2 μ x
  · rw [normalInvGaussianMeasure_of_not_valid h,
      show normalInvGaussianPDF α β μ δ =
        0 from funext (normalInvGaussianPDF_of_not_valid h μ), withDensity_zero]

/-- Every normal inverse Gaussian measure is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassNormalInvGaussianMeasure (α β μ δ : ℝ) :
    NullSingletonClass (normalInvGaussianMeasure α β μ δ) := by
  rw [normalInvGaussianMeasure_eq_withDensity]
  infer_instance

/-- The real NIG density is Lebesgue integrable on `ℝ` for all parameter values. -/
theorem integrable_normalInvGaussianPDFReal (α β μ δ : ℝ) :
    Integrable (normalInvGaussianPDFReal α β μ δ) :=
  TauCeti.Probability.integrable_of_eq_withDensity (normalInvGaussianMeasure_eq_withDensity α β μ δ)
    (measurable_normalInvGaussianPDFReal α β μ δ).aemeasurable
    (ae_of_all _ (normalInvGaussianPDFReal_nonneg α β μ δ))

/-- For `|β| < α` and `0 < δ`, `normalInvGaussianPDFReal α β μ δ` integrates to `1` over `ℝ`. -/
theorem integral_normalInvGaussianPDFReal_eq_one {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, normalInvGaussianPDFReal α β μ δ x = 1 := by
  have := isProbabilityMeasure_normalInvGaussianMeasure hαβ hδ μ
  have hu : (normalInvGaussianMeasure α β μ δ).real univ = 1 := probReal_univ
  rw [normalInvGaussianMeasure_eq_withDensity, funext (normalInvGaussianPDF_eq_ofReal α β μ δ),
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (normalInvGaussianPDFReal_nonneg α β μ δ)) MeasurableSet.univ
      (integrable_normalInvGaussianPDFReal α β μ δ).aemeasurable.restrict,
    Measure.restrict_univ] at hu
  exact hu

@[simp]
theorem lintegral_normalInvGaussianPDF_eq_one {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    ∫⁻ x, normalInvGaussianPDF α β μ δ x = 1 := by
  simp_rw [normalInvGaussianPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normalInvGaussianPDFReal α β μ δ)
    (ae_of_all _ (normalInvGaussianPDFReal_nonneg α β μ δ)),
      integral_normalInvGaussianPDFReal_eq_one hαβ hδ μ,
    ENNReal.ofReal_one]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `normalInvGaussianMeasure α β μ δ` reduces to
`normalInvGaussianPDFReal`-weighted Lebesgue integrability across all parameters. -/
theorem integrable_normalInvGaussianMeasure_iff (α β μ δ : ℝ) {g : ℝ → E} :
    Integrable g (normalInvGaussianMeasure α β μ δ) ↔
      Integrable fun x ↦ normalInvGaussianPDFReal α β μ δ x • g x := by
  rw [normalInvGaussianMeasure_eq_withDensity, funext (normalInvGaussianPDF_eq_ofReal α β μ δ)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_normalInvGaussianPDFReal α β μ δ).aemeasurable
    (ae_of_all _ (normalInvGaussianPDFReal_nonneg α β μ δ))

/-- Bochner integration against `normalInvGaussianMeasure α β μ δ` equals
`normalInvGaussianPDFReal`-weighted Lebesgue integration across all parameters. -/
theorem integral_normalInvGaussianMeasure_eq (α β μ δ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂normalInvGaussianMeasure α β μ δ = ∫ x, normalInvGaussianPDFReal α β μ δ x • g x := by
  rw [normalInvGaussianMeasure_eq_withDensity, funext (normalInvGaussianPDF_eq_ofReal α β μ δ)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_normalInvGaussianPDFReal α β μ δ).aemeasurable
    (ae_of_all _ (normalInvGaussianPDFReal_nonneg α β μ δ)) g

end Transfer

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {α β μ δ : ℝ}

/-- A random variable with law `normalInvGaussianMeasure α β μ δ` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_normalInvGaussianMeasure
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_normalInvGaussianPDF α β μ δ).aemeasurable
    (normalInvGaussianMeasure_eq_withDensity α β μ δ ▸ hX)

/-- The Lebesgue density of a random variable with law `normalInvGaussianMeasure α β μ δ` equals
`normalInvGaussianPDF α β μ δ` almost everywhere. -/
theorem pdf_eq_normalInvGaussianPDF_of_hasLaw
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) :
    pdf X P volume =ᵐ[volume] normalInvGaussianPDF α β μ δ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_normalInvGaussianPDF α β μ δ).aemeasurable
    (normalInvGaussianMeasure_eq_withDensity α β μ δ ▸ hX)

end RandomVariables

/-- The Radon–Nikodym derivative of `normalInvGaussianMeasure α β μ δ` with respect to Lebesgue
measure. -/
theorem rnDeriv_normalInvGaussianMeasure (α β μ δ : ℝ) :
    (normalInvGaussianMeasure α β μ δ).rnDeriv volume =ᵐ[volume] normalInvGaussianPDF α β μ δ := by
  rw [normalInvGaussianMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_normalInvGaussianPDF α β μ δ)

/-- Joint Giry measurability of `normalInvGaussianMeasure` in `(α, β, μ, δ)`. -/
@[fun_prop]
theorem measurable_normalInvGaussianMeasure :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ normalInvGaussianMeasure p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp_rw [normalInvGaussianMeasure_eq_withDensity]
  exact measurable_withDensity (μ := volume) measurable_uncurry_normalInvGaussianPDF

/-! ### Exact moments, zero-mean centering, and variance -/

private lemma memLp_id_normalInvGaussianMixingMeasure (α β δ : ℝ) (p : ℝ≥0) :
    MemLp id p (normalInvGaussianMixingMeasure α β δ) := by
  by_cases h : |β| < α ∧ 0 < δ
  · rw [normalInvGaussianMixingMeasure_of_valid h.1 h.2]
    exact TauCeti.Probability.memLp_id_inverseGaussianMeasure _ _ p
  · simp [normalInvGaussianMixingMeasure_of_not_valid h]

private lemma integrable_id_normalInvGaussianMixingMeasure (α β δ : ℝ) :
    Integrable id (normalInvGaussianMixingMeasure α β δ) :=
  (memLp_id_normalInvGaussianMixingMeasure α β δ 1).integrable le_rfl

private lemma integrable_sq_normalInvGaussianMixingMeasure (α β δ : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2) (normalInvGaussianMixingMeasure α β δ) :=
  (memLp_id_normalInvGaussianMixingMeasure α β δ 2).integrable_sq

/-- The identity belongs to `L²(normalInvGaussianMeasure α β μ δ)` for all parameter values. -/
theorem memLp_id_normalInvGaussianMeasure (α β μ δ : ℝ) :
    MemLp id 2 (normalInvGaussianMeasure α β μ δ) := by
  rw [normalInvGaussianMeasure_eq_bind, Measure.memLp_two_bind_iff
    (measurable_normalInvGaussianCondKernel β μ) measurable_id.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun z ↦ memLp_id_gaussianReal 2, ?_⟩
  have hsq : (fun z : ℝ ↦ ∫ x : ℝ, ‖id x‖ ^ 2 ∂gaussianReal (μ + β * z) z.toNNReal) =ᵐ[
      normalInvGaussianMixingMeasure α β δ] fun z : ℝ ↦ (μ + β * z) ^ 2 + z := by
    filter_upwards [ae_pos_normalInvGaussianMixingMeasure α β δ] with z hz
    simp only [id_eq, Real.norm_eq_abs, sq_abs, TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal z hz.le, add_comm]
  refine Integrable.congr ?_ hsq.symm
  have hpoly : (fun z : ℝ ↦ (μ + β * z) ^ 2 + z) =
      fun z : ℝ ↦ μ ^ 2 + (2 * μ * β + 1) * z + β ^ 2 * z ^ 2 := by ext z; ring
  rw [hpoly]
  exact ((integrable_const (μ ^ 2)).add
    ((integrable_id_normalInvGaussianMixingMeasure α β δ).const_mul (2 * μ * β + 1))).add
    ((integrable_sq_normalInvGaussianMixingMeasure α β δ).const_mul (β ^ 2))

/-- The identity is Bochner integrable under `normalInvGaussianMeasure α β μ δ` for all parameter
values. -/
theorem integrable_id_normalInvGaussianMeasure (α β μ δ : ℝ) :
    Integrable id (normalInvGaussianMeasure α β μ δ) :=
  (memLp_id_normalInvGaussianMeasure α β μ δ).integrable one_le_two

/-- **Mean of a valid NIG law**: for `|β| < α` and `0 < δ`,
`∫ x, x ∂normalInvGaussianMeasure α β μ δ = μ + δ * β / normalInvGaussianScaleGamma α β`. -/
@[simp]
theorem integral_id_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, x ∂normalInvGaussianMeasure α β μ δ = μ + δ * β / normalInvGaussianScaleGamma α β := by
  have := isProbabilityMeasure_normalInvGaussianMixingMeasure hαβ hδ
  have hint : Integrable (fun x : ℝ ↦ x) (normalInvGaussianMeasure α β μ δ) :=
    integrable_id_normalInvGaussianMeasure α β μ δ
  have hz_int : Integrable (fun z : ℝ ↦ z) (normalInvGaussianMixingMeasure α β δ) :=
    integrable_id_normalInvGaussianMixingMeasure α β δ
  rw [normalInvGaussianMeasure_of_valid hαβ hδ μ] at hint ⊢
  rw [Measure.integral_bind (measurable_normalInvGaussianCondKernel β μ).aemeasurable hint]
  simp_rw [integral_id_gaussianReal]
  rw [integral_add (integrable_const μ) (hz_int.const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    normalInvGaussianMixingMeasure_of_valid hαβ hδ,
    TauCeti.Probability.integral_id_inverseGaussianMeasure
      (div_pos hδ (normalInvGaussianScaleGamma_pos hαβ)) (sq_pos_of_pos hδ)]
  ring

/-- Canonical location `-(δ * β / normalInvGaussianScaleGamma α β)` centering the NIG law to mean
zero. -/
def normalInvGaussianCenteredLoc (α β δ : ℝ) : ℝ :=
  -(δ * β / normalInvGaussianScaleGamma α β)

theorem normalInvGaussianCenteredLoc_def (α β δ : ℝ) :
    normalInvGaussianCenteredLoc α β δ = -(δ * β / normalInvGaussianScaleGamma α β) := by rfl

/-- At location `normalInvGaussianCenteredLoc α β δ`, `normalInvGaussianMeasure` has mean zero
across all parameters. -/
@[simp]
theorem integral_id_normalInvGaussianMeasure_centered (α β δ : ℝ) :
    ∫ x, x ∂normalInvGaussianMeasure α β (normalInvGaussianCenteredLoc α β δ) δ = 0 := by
  by_cases h : |β| < α ∧ 0 < δ
  · rw [integral_id_normalInvGaussianMeasure h.1 h.2, normalInvGaussianCenteredLoc_def,
    neg_add_cancel]
  · simp [normalInvGaussianMeasure_of_not_valid h]

/-- Disintegration of the raw second moment of `normalInvGaussianMeasure` against
`normalInvGaussianMixingMeasure`. -/
theorem integral_sq_normalInvGaussianMeasure_eq_integral_normalInvGaussianMixingMeasure {α β δ : ℝ}
    (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, x ^ 2 ∂normalInvGaussianMeasure α β μ δ =
      ∫ z, ((μ + β * z) ^ 2 + z) ∂normalInvGaussianMixingMeasure α β δ := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (normalInvGaussianMeasure α β μ δ) :=
    (memLp_id_normalInvGaussianMeasure α β μ δ).integrable_sq
  rw [normalInvGaussianMeasure_of_valid hαβ hδ μ] at hsq ⊢
  rw [Measure.integral_bind (measurable_normalInvGaussianCondKernel β μ).aemeasurable hsq]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_normalInvGaussianMixingMeasure α β δ] with z hz
  rw [TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal z hz.le, add_comm]

/-- **Raw second moment** of a valid NIG law. -/
theorem integral_sq_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, x ^ 2 ∂normalInvGaussianMeasure α β μ δ =
      (μ + δ * β / normalInvGaussianScaleGamma α β) ^ 2 +
        δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3 := by
  set γ := normalInvGaussianScaleGamma α β
  have hγ : 0 < γ := normalInvGaussianScaleGamma_pos hαβ
  have hγsq : γ ^ 2 = α ^ 2 - β ^ 2 := normalInvGaussianScaleGamma_sq hαβ.le
  have hm : 0 < δ / γ := div_pos hδ hγ
  have hlam : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have := isProbabilityMeasure_normalInvGaussianMixingMeasure hαβ hδ
  have hz_int : Integrable (fun z : ℝ ↦ z) (normalInvGaussianMixingMeasure α β δ) :=
    integrable_id_normalInvGaussianMixingMeasure α β δ
  have hvar := variance_eq_sub (μ :=
    normalInvGaussianMixingMeasure α β δ) (memLp_id_normalInvGaussianMixingMeasure α β δ 2)
  simp only [Pi.pow_apply, id_eq] at hvar
  have hz1 : ∫ z, z ∂normalInvGaussianMixingMeasure α β δ = δ / γ := by
    rw [normalInvGaussianMixingMeasure_of_valid hαβ hδ]
    exact TauCeti.Probability.integral_id_inverseGaussianMeasure hm hlam
  have hvz : Var[id; normalInvGaussianMixingMeasure α β δ] = (δ / γ) ^ 3 / δ ^ 2 := by
    rw [normalInvGaussianMixingMeasure_of_valid hαβ hδ]
    exact TauCeti.Probability.variance_id_inverseGaussianMeasure hm hlam
  have hz2 : ∫ z, z ^ 2 ∂normalInvGaussianMixingMeasure α β δ =
    (δ / γ) ^ 3 / δ ^ 2 + (δ / γ) ^ 2 := by
    rw [hz1, hvz] at hvar
    linarith
  have hpoly : (fun z : ℝ ↦ (μ + β * z) ^ 2 + z) =
      fun z ↦ (μ ^ 2 + (2 * μ * β + 1) * z) + β ^ 2 * z ^ 2 := by ext z; ring
  have h1 : Integrable (fun z : ℝ ↦ μ ^ 2 + (2 * μ * β +
    1) * z) (normalInvGaussianMixingMeasure α β δ) :=
    (integrable_const (μ ^ 2)).add (hz_int.const_mul (2 * μ * β + 1))
  have h2 : Integrable (fun z : ℝ ↦ β ^ 2 * z ^ 2) (normalInvGaussianMixingMeasure α β δ) :=
    (integrable_sq_normalInvGaussianMixingMeasure α β δ).const_mul (β ^ 2)
  rw [integral_sq_normalInvGaussianMeasure_eq_integral_normalInvGaussianMixingMeasure hαβ hδ μ,
    hpoly,
    integral_add h1 h2, integral_add (integrable_const (μ ^ 2)) (hz_int.const_mul (2 * μ * β + 1)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hz1, hz2]
  field_simp [hδ.ne', hγ.ne']
  linear_combination δ * hγsq

/-- **Variance of a valid NIG law**: for `|β| < α` and `0 < δ`,
`Var[id; normalInvGaussianMeasure α β μ δ] = δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3`. -/
@[simp]
theorem variance_id_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) :
    Var[id; normalInvGaussianMeasure α β μ δ] =
      δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3 := by
  have := isProbabilityMeasure_normalInvGaussianMeasure hαβ hδ μ
  rw [variance_eq_sub (memLp_id_normalInvGaussianMeasure α β μ δ)]
  simp only [Pi.pow_apply, id_eq, integral_sq_normalInvGaussianMeasure hαβ hδ μ,
    integral_id_normalInvGaussianMeasure hαβ hδ μ, add_sub_cancel_left]

/-! ### Exponential-moment domain, MGF, CGF, and characteristic function -/

private lemma gaussian_exp_rate_le_iff {α β δ t : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) :
    β * t + t ^ 2 / 2 ≤ δ ^ 2 / (2 * (δ / normalInvGaussianScaleGamma α β) ^ 2) ↔ |β + t| ≤ α := by
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hαβ
  have hγ : 0 < normalInvGaussianScaleGamma α β := normalInvGaussianScaleGamma_pos hαβ
  have hrhs : δ ^ 2 / (2 * (δ / normalInvGaussianScaleGamma α β) ^ 2) = (α ^ 2 - β ^ 2) / 2 := by
    field_simp [hδ.ne', hγ.ne']
    rw [normalInvGaussianScaleGamma_sq hαβ.le]
  rw [hrhs]
  constructor
  · intro h
    have hsq : (β + t) ^ 2 ≤ α ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos hα] at habs
  · intro h
    have hsq : (β + t) ^ 2 ≤ α ^ 2 := by
      rw [← sq_abs (β + t), ← sq_abs α, abs_of_pos hα]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith

/-- Sharp exponential-moment integrability characterization: for `|β| < α` and `0 < δ`,
`x ↦ exp (t * x)` is integrable under `normalInvGaussianMeasure α β μ δ` if and only if `|β + t| ≤
  α`. -/
theorem integrable_exp_mul_normalInvGaussianMeasure_iff {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ)
    (μ t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (normalInvGaussianMeasure α β μ δ) ↔ |β + t| ≤ α := by
  rw [normalInvGaussianMeasure_of_valid hαβ hδ μ,
    Measure.integrable_bind_iff (measurable_normalInvGaussianCondKernel β μ) (by fun_prop)]
  have hall : ∀ᵐ z ∂normalInvGaussianMixingMeasure α β δ,
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal (μ + β * z) z.toNNReal) :=
    ae_of_all _ fun _ ↦ integrable_exp_mul_gaussianReal t
  have hae : (fun z : ℝ ↦ ∫ x : ℝ, ‖Real.exp (t * x)‖ ∂gaussianReal (μ + β * z) z.toNNReal) =ᵐ[
      normalInvGaussianMixingMeasure α β δ]
      fun z : ℝ ↦ Real.exp (μ * t) * Real.exp ((β * t + t ^ 2 / 2) * z) := by
    filter_upwards [ae_pos_normalInvGaussianMixingMeasure α β δ] with z hz
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := μ + β * z) (v := z.toNNReal)) t
    rw [mgf] at hmgf
    rw [hmgf, Real.coe_toNNReal z hz.le, ← Real.exp_add]
    congr 1; ring
  rw [and_iff_right hall, integrable_congr hae,
    integrable_const_mul_iff (Real.exp_ne_zero _).isUnit,
    normalInvGaussianMixingMeasure_of_valid hαβ hδ,
    TauCeti.Probability.integrable_exp_mul_inverseGaussianMeasure_iff
      (div_pos hδ (normalInvGaussianScaleGamma_pos hαβ)) (sq_pos_of_pos hδ)]
  exact gaussian_exp_rate_le_iff hαβ hδ

/-- For `|β| < α` and `0 < δ`, the exponential-integrability domain `integrableExpSet id` of
`normalInvGaussianMeasure α β μ δ` is the compact interval `[-(α + β), α - β]`. -/
theorem integrableExpSet_id_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ)
    (μ : ℝ) :
    integrableExpSet id (normalInvGaussianMeasure α β μ δ) = Icc (-α - β) (α - β) := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq,
    integrable_exp_mul_normalInvGaussianMeasure_iff hαβ hδ μ t, abs_le, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- **Moment-generating function of a valid NIG law**: for `|β| < α`, `0 < δ`, and `|β + t| ≤ α`,
`mgf id (normalInvGaussianMeasure α β μ δ) t` equals
`exp (μ * t + δ * (normalInvGaussianScaleGamma α β - normalInvGaussianScaleGamma α (β + t)))`. -/
theorem mgf_id_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) {t : ℝ}
    (ht : |β + t| ≤ α) :
    mgf id (normalInvGaussianMeasure α β μ δ) t =
      Real.exp (μ * t + δ * (normalInvGaussianScaleGamma α β - normalInvGaussianScaleGamma α (β +
        t))) := by
  set γ := normalInvGaussianScaleGamma α β
  have hγ : 0 < γ := normalInvGaussianScaleGamma_pos hαβ
  have hm : 0 < δ / γ := div_pos hδ hγ
  have hlam : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hmem : t ∈ integrableExpSet id (normalInvGaussianMeasure α β μ δ) := by
    rw [integrableExpSet_id_normalInvGaussianMeasure hαβ hδ μ, mem_Icc]
    have habs := abs_le.mp ht
    exact ⟨by linarith, by linarith⟩
  rw [normalInvGaussianMeasure_of_valid hαβ hδ μ] at hmem ⊢
  rw [Measure.mgf_bind (normalInvGaussianMixingMeasure α β δ)
    (measurable_normalInvGaussianCondKernel β μ).aemeasurable
    id t hmem]
  have hae : (fun z : ℝ ↦ mgf id (gaussianReal (μ + β * z) z.toNNReal) t) =ᵐ[
      normalInvGaussianMixingMeasure α β δ]
      fun z : ℝ ↦ Real.exp (μ * t) * Real.exp ((β * t + t ^ 2 / 2) * z) := by
    filter_upwards [ae_pos_normalInvGaussianMixingMeasure α β δ] with z hz
    rw [mgf_id_gaussianReal, Real.coe_toNNReal z hz.le, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hs : β * t + t ^ 2 / 2 ≤ δ ^ 2 / (2 * (δ / γ) ^ 2) :=
    (gaussian_exp_rate_le_iff hαβ hδ).mpr ht
  rw [integral_congr_ae hae, integral_const_mul, normalInvGaussianMixingMeasure_of_valid hαβ hδ]
  have hmgf_ig := TauCeti.Probability.mgf_id_inverseGaussianMeasure hm hlam hs
  dsimp only [mgf, id_eq, γ] at hmgf_ig ⊢
  rw [hmgf_ig, ← Real.exp_add]
  congr 1
  have hrad : 1 - 2 * (δ / γ) ^ 2 * (β * t + t ^ 2 / 2) / δ ^ 2 =
      (α ^ 2 - (β + t) ^ 2) / γ ^ 2 := by
    have hγsq : γ ^ 2 = α ^ 2 - β ^ 2 := normalInvGaussianScaleGamma_sq hαβ.le
    field_simp [hδ.ne', hγ.ne']
    linear_combination hγsq
  dsimp only [γ] at hrad hγ
  rw [hrad, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hγ.le, ← normalInvGaussianScaleGamma_def]
  field_simp [hδ.ne', hγ.ne']

/-- **Cumulant-generating function of a valid NIG law** on `|β + t| ≤ α`. -/
theorem cgf_id_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ : ℝ) {t : ℝ}
    (ht : |β + t| ≤ α) :
    cgf id (normalInvGaussianMeasure α β μ δ) t =
      μ * t + δ * (normalInvGaussianScaleGamma α β - normalInvGaussianScaleGamma α (β + t)) := by
  rw [cgf, mgf_id_normalInvGaussianMeasure hαβ hδ μ ht, Real.log_exp]

private def normalInvGaussianComplexMGF (α β μ δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((μ : ℂ) * z +
    (δ : ℂ) * ((normalInvGaussianScaleGamma α β : ℂ) - Complex.sqrt ((α : ℂ) ^ 2 - ((β : ℂ) +
      z) ^ 2)))

private lemma analyticOnNhd_normalInvGaussianComplexMGF {α β : ℝ} (μ δ : ℝ) :
    AnalyticOnNhd ℂ (normalInvGaussianComplexMGF α β μ δ) {z : ℂ | z.re ∈ Ioo (-α - β) (α -
      β)} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_Ioo.preimage Complex.continuous_re)
  intro z hz
  have habs : |β + z.re| < α := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hpos := sub_sq_pos_of_abs_lt habs
  have hre : 0 < ((α : ℂ) ^ 2 - ((β : ℂ) + z) ^ 2).re := by
    have hexpr : ((α : ℂ) ^ 2 - ((β : ℂ) + z) ^ 2).re =
        (α ^ 2 - (β + z.re) ^ 2) + z.im ^ 2 := by
      simp only [sq, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add, mul_zero, sub_zero]
      ring
    rw [hexpr]
    exact add_pos_of_pos_of_nonneg hpos (sq_nonneg z.im)
  have hslit : (α : ℂ) ^ 2 - ((β : ℂ) + z) ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  unfold normalInvGaussianComplexMGF
  fun_prop (disch := assumption)

/-- **Characteristic function of a valid NIG law**: for `|β| < α` and `0 < δ`,
`charFun (normalInvGaussianMeasure α β μ δ) t` equals
`exp (I * μ * t + δ * (γ - √(α ^ 2 - (β + I * t) ^ 2)))`,
where `Complex.sqrt` is the principal complex square root. -/
theorem charFun_normalInvGaussianMeasure {α β δ : ℝ} (hαβ : |β| < α) (hδ : 0 < δ) (μ t : ℝ) :
    charFun (normalInvGaussianMeasure α β μ δ) t =
      Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ) +
        (δ : ℂ) * ((normalInvGaussianScaleGamma α β : ℂ) -
          Complex.sqrt ((α : ℂ) ^ 2 - ((β : ℂ) + Complex.I * (t : ℂ)) ^ 2))) := by
  have hsub : Ioo (-α - β) (α - β) ⊆ integrableExpSet id (normalInvGaussianMeasure α β μ δ) := by
    rw [integrableExpSet_id_normalInvGaussianMeasure hαβ hδ μ]
    exact Ioo_subset_Icc_self
  have hreal : ∀ u ∈ Ioo (-α - β) (α - β),
      normalInvGaussianComplexMGF α β μ δ u = mgf id (normalInvGaussianMeasure α β μ δ) u := by
    intro u hu
    have habs : |β + u| < α := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hnn : 0 ≤ α ^ 2 - (β + u) ^ 2 := (sub_sq_pos_of_abs_lt habs).le
    have harg : (α : ℂ) ^ 2 - ((β : ℂ) + (u : ℂ)) ^ 2 = ((α ^ 2 - (β + u) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [mgf_id_normalInvGaussianMeasure hαβ hδ μ habs.le, normalInvGaussianComplexMGF, harg,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hnn), Complex.ofReal_re,
      ← normalInvGaussianScaleGamma_def]
    norm_cast
  have hEq := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Ioo (convex_Ioo (-α - β) (α - β))
    hsub (analyticOnNhd_normalInvGaussianComplexMGF μ δ) hreal
  have hit : (t : ℂ) * Complex.I ∈ {z : ℂ | z.re ∈ Ioo (-α - β) (α - β)} := by
    have habs := abs_lt.mp hαβ
    simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have h := hEq hit
  rw [complexMGF_id_mul_I] at h
  simpa only [normalInvGaussianComplexMGF, mul_comm (t : ℂ) Complex.I,
    show (μ : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (μ : ℂ) * (t : ℂ) by ring] using h

/-- **Convolution semigroup closure of the NIG family**: for `|β| < α` and `0 < δ₁, δ₂`,
`normalInvGaussianMeasure α β μ₁ δ₁ ∗ normalInvGaussianMeasure α β μ₂ δ₂ =
  normalInvGaussianMeasure α β (μ₁ + μ₂) (δ₁ + δ₂)`. -/
theorem normalInvGaussianMeasure_conv {α β δ₁ δ₂ : ℝ} (hαβ : |β| < α) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (μ₁ μ₂ : ℝ) :
    normalInvGaussianMeasure α β μ₁ δ₁ ∗ normalInvGaussianMeasure α β μ₂ δ₂ =
      normalInvGaussianMeasure α β (μ₁ + μ₂) (δ₁ + δ₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [MeasureTheory.charFun_conv, charFun_normalInvGaussianMeasure hαβ hδ₁ μ₁ t,
    charFun_normalInvGaussianMeasure hαβ hδ₂ μ₂ t,
      charFun_normalInvGaussianMeasure hαβ (add_pos hδ₁ hδ₂) (μ₁ + μ₂) t,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### Affine scaling, reflection, translation, and `HasLaw` corollaries -/

private lemma normalInvGaussianMixingMeasure_map_sq_mul {α β δ c : ℝ} (hc : 0 < c) :
    (normalInvGaussianMixingMeasure α β δ).map (fun z ↦ c ^ 2 * z) =
      normalInvGaussianMixingMeasure (α / c) (β / c) (c * δ) := by
  have hiff : (|β / c| < α / c ∧ 0 < c * δ) ↔ (|β| < α ∧ 0 < δ) := by
    rw [abs_div, abs_of_pos hc, div_lt_div_iff_of_pos_right hc, mul_pos_iff_of_pos_left hc]
  by_cases h : |β| < α ∧ 0 < δ
  · have hc' : |β / c| < α / c ∧ 0 < c * δ := hiff.mpr h
    rw [normalInvGaussianMixingMeasure_of_valid h.1 h.2,
      normalInvGaussianMixingMeasure_of_valid hc'.1 hc'.2,
      TauCeti.Probability.inverseGaussianMeasure_map_const_mul (sq_pos_of_pos hc),
      normalInvGaussianScaleGamma_div_of_pos α β hc]
    congr 1 <;> field_simp [hc.ne']
  · have hc' : ¬ (|β / c| < α / c ∧ 0 < c * δ) := mt hiff.mp h
    rw [normalInvGaussianMixingMeasure_of_not_valid h,
      normalInvGaussianMixingMeasure_of_not_valid hc', Measure.map_zero]

/-- **Positive dilation of the NIG law**: for `0 < c`, pushing `normalInvGaussianMeasure α β μ δ`
forward along `x ↦ c * x` yields `normalInvGaussianMeasure (α / c) (β / c) (c * μ) (c * δ)`,
across all parameter values. -/
theorem normalInvGaussianMeasure_map_mul_of_pos (α β μ δ : ℝ) {c : ℝ} (hc : 0 < c) :
    (normalInvGaussianMeasure α β μ δ).map (fun x ↦ c * x) =
      normalInvGaussianMeasure (α / c) (β / c) (c * μ) (c * δ) := by
  rw [normalInvGaussianMeasure_eq_bind, normalInvGaussianMeasure_eq_bind,
    ← normalInvGaussianMixingMeasure_map_sq_mul hc,
    Measure.map_bind (measurable_normalInvGaussianCondKernel β μ).aemeasurable (by fun_prop),
    Measure.bind_map (by fun_prop)
      (measurable_normalInvGaussianCondKernel (β / c) (c * μ)).aemeasurable]
  congr 1
  funext z
  rw [gaussianReal_map_const_mul]
  refine congrArg₂ gaussianReal ?_ ?_
  · field_simp [hc.ne']
  · exact Subtype.ext
      (by simp [Real.coe_toNNReal', mul_max_of_nonneg _ _ (sq_nonneg c)])

/-- **Reflection of the NIG law**: pushing `normalInvGaussianMeasure α β μ δ` forward along `x ↦ -x`
negates both the skewness `β` and the location `μ`. -/
theorem normalInvGaussianMeasure_map_neg (α β μ δ : ℝ) :
    (normalInvGaussianMeasure α β μ δ).map (fun x ↦ -x) =
      normalInvGaussianMeasure α (-β) (-μ) δ := by
  have hmix : normalInvGaussianMixingMeasure α (-β) δ = normalInvGaussianMixingMeasure α β δ := by
    simp [normalInvGaussianMixingMeasure_def]
  rw [normalInvGaussianMeasure_eq_bind, normalInvGaussianMeasure_eq_bind, hmix,
    Measure.map_bind (measurable_normalInvGaussianCondKernel β μ).aemeasurable (by fun_prop)]
  congr 1
  funext z
  rw [gaussianReal_map_neg]
  exact congrArg (fun m ↦ gaussianReal m z.toNNReal) (by ring)

/-- **Translation of the NIG law** on the right (`x ↦ x + a`). -/
theorem normalInvGaussianMeasure_map_add_const (α β μ δ a : ℝ) :
    (normalInvGaussianMeasure α β μ δ).map (fun x ↦ x + a) =
      normalInvGaussianMeasure α β (μ + a) δ := by
  rw [normalInvGaussianMeasure_eq_bind, normalInvGaussianMeasure_eq_bind,
    Measure.map_bind (measurable_normalInvGaussianCondKernel β μ).aemeasurable (by fun_prop)]
  congr 1
  funext z
  rw [gaussianReal_map_add_const]
  exact congrArg (fun m ↦ gaussianReal m z.toNNReal) (by ring)

/-- **Translation of the NIG law** on the left (`x ↦ a + x`). -/
theorem normalInvGaussianMeasure_map_const_add (α β μ δ a : ℝ) :
    (normalInvGaussianMeasure α β μ δ).map (fun x ↦ a + x) =
      normalInvGaussianMeasure α β (a + μ) δ := by
  simpa only [add_comm a] using normalInvGaussianMeasure_map_add_const α β μ δ a

section HasLawCorollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {α β μ δ : ℝ}

/-- Mean of a random variable with law `normalInvGaussianMeasure α β μ δ` for `|β| < α` and
`0 < δ`. -/
theorem integral_of_hasLaw_normalInvGaussianMeasure (hαβ : |β| < α) (hδ : 0 < δ)
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) :
    ∫ ω, X ω ∂P = μ + δ * β / normalInvGaussianScaleGamma α β := by
  rw [hX.integral_eq, integral_id_normalInvGaussianMeasure hαβ hδ μ]

/-- Variance of a random variable with law `normalInvGaussianMeasure α β μ δ` for `|β| < α` and
`0 < δ`. -/
theorem variance_of_hasLaw_normalInvGaussianMeasure (hαβ : |β| < α) (hδ : 0 < δ)
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) :
    Var[X; P] = δ * α ^ 2 / (normalInvGaussianScaleGamma α β) ^ 3 := by
  rw [hX.variance_eq, variance_id_normalInvGaussianMeasure hαβ hδ μ]

/-- Moment-generating function of a random variable with law `normalInvGaussianMeasure α β μ δ` on
`|β + t| ≤ α`. -/
theorem mgf_of_hasLaw_normalInvGaussianMeasure (hαβ : |β| < α) (hδ : 0 < δ)
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) {t : ℝ} (ht : |β + t| ≤ α) :
    mgf X P t = Real.exp (μ * t +
      δ * (normalInvGaussianScaleGamma α β - normalInvGaussianScaleGamma α (β + t))) := by
  have h := hX.integral_comp (by fun_prop :
    AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (normalInvGaussianMeasure α β μ δ))
  rw [← mgf_id_normalInvGaussianMeasure hαβ hδ μ ht]
  simpa only [mgf, Function.comp_def, id_eq] using h

/-- Random-variable form of positive dilation for `normalInvGaussianMeasure`. -/
theorem hasLaw_normalInvGaussianMeasure_const_mul {c : ℝ} (hc : 0 < c)
    (hX : HasLaw X (normalInvGaussianMeasure α β μ δ) P) :
    HasLaw (fun ω ↦ c * X ω) (normalInvGaussianMeasure (α / c) (β / c) (c * μ) (c * δ)) P :=
  (HasLaw.mk (by fun_prop) (normalInvGaussianMeasure_map_mul_of_pos α β μ δ hc)).fun_comp hX

end HasLawCorollaries

/-! ### Concrete interior witnesses and boundary sharpness -/

/-- The standard symmetric NIG law `normalInvGaussianMeasure 1 0 0 1` is a probability measure. -/
theorem isProbabilityMeasure_normalInvGaussianMeasure_std :
    IsProbabilityMeasure (normalInvGaussianMeasure 1 0 0 1) :=
  isProbabilityMeasure_normalInvGaussianMeasure (by norm_num) zero_lt_one 0

/-- The standard symmetric NIG law `normalInvGaussianMeasure 1 0 0 1` has mean `0`. -/
theorem integral_id_normalInvGaussianMeasure_std :
    ∫ x, x ∂normalInvGaussianMeasure 1 0 0 1 = 0 := by
  rw [integral_id_normalInvGaussianMeasure (by norm_num) zero_lt_one 0]
  norm_num

/-- The standard symmetric NIG law `normalInvGaussianMeasure 1 0 0 1` has variance `1`. -/
theorem variance_id_normalInvGaussianMeasure_std :
    Var[id; normalInvGaussianMeasure 1 0 0 1] = 1 := by
  rw [variance_id_normalInvGaussianMeasure (by norm_num) zero_lt_one 0,
    normalInvGaussianScaleGamma_zero_right zero_le_one]
  norm_num

/-- At the boundary `α = β = 1` (`|β| = α`), `normalInvGaussianMeasure 1 1 0 1` degenerates to
`0`. -/
theorem normalInvGaussianMeasure_one_one_zero_one : normalInvGaussianMeasure 1 1 0 1 = 0 :=
  normalInvGaussianMeasure_of_not_valid (by norm_num) 0

/-- Boundary sharpness: `normalInvGaussianMeasure 1 1 0 1` is not a probability measure. -/
theorem not_isProbabilityMeasure_normalInvGaussianMeasure_one_one_zero_one :
    ¬ IsProbabilityMeasure (normalInvGaussianMeasure 1 1 0 1) := by
  rw [isProbabilityMeasure_normalInvGaussianMeasure_iff]
  norm_num

end ProbabilityTheory
