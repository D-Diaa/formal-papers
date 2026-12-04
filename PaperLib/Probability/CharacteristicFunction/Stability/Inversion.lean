module

public import PaperLib.Probability.CharacteristicFunction.Stability.Ushakov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian-Smoothed Densities, Fourier Inversion, and Characteristic-to-Covariance Stability

This module develops quantitative Fourier-inversion and density-to-moment stability bounds for
Gaussian-smoothed probability measures on `EuclideanSpace ℝ (Fin d)`:

1. **Gaussian-smoothed density (`PaperLib.ProbabilityTheory.gaussianConvPDF`)**:
   for `μ` finite and `Q_Z.PosDef`,
   `gaussianConvPDF μ Q_Z y := ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ` is continuous,
   nonnegative, uniformly bounded, integrable with mass `1` when `μ` is a probability measure,
   presents `μ ∗ multivariateGaussian 0 Q_Z` as a Lebesgue density, and satisfies the exact
   Fourier inversion formula against `charFun (μ ∗ multivariateGaussian 0 Q_Z)`.
2. **Pointwise characteristic-function-to-density stability**:
   `PaperLib.ProbabilityTheory.posDef_of_norm_charFun_conv_multivariateGaussian_sub_le` deduces
   strict positive definiteness of `Q` (with lower bound `-2 * log (exp (-lamMin / 2) + ε) > 0`)
   whenever `charFun (μ ∗ multivariateGaussian 0 Q_Z)` is within `ε < 1 - exp (-lamMin / 2)` of
   a Gaussian characteristic function, and
   `PaperLib.ProbabilityTheory.abs_gaussianConvPDF_sub_gaussianPDF_le` bounds
   `|gaussianConvPDF μ Q_Z y - multivariateGaussianPDFReal m Q y|` uniformly by
   `charFunToPdfBound d lamMin ε`, which vanishes at `0` and tends to `0` as `ε → 0⁺`.
3. **Pointwise density-to-$L^1$ and second-moment stability**:
   `PaperLib.ProbabilityTheory.lintegral_abs_pdf_sub_le` and
   `PaperLib.ProbabilityTheory.integral_inner_sq_mul_pdf_le` convert a uniform pointwise density
   bound `|p y - q y| ≤ B₁` into quantitative $L^1$ and directional second-moment bounds
   (`pdfToL1Bound`, `pdfToCovBound`).
4. **Uniform Gaussian-bootstrap second-moment bound**:
   `PaperLib.ProbabilityTheory.gaussian_secondMoment_bound_of_pointwise` bootstraps
   `∫ ‖y‖ ^ 2 * q y ≤ 2 * (∫ ‖y‖ ^ 2 * p y) + 1` for `B₁ ≤ gaussianBootstrapThreshold d M₂`,
   yielding `pdfToGaussianCovBound d (∫ ‖y‖ ^ 2 * p y) B₁` independent of `(Q, m)` and tending
   to `0` as `B₁ → 0⁺`.

## Main declarations

- `PaperLib.ProbabilityTheory.gaussianConvPDF`, `PaperLib.ProbabilityTheory.gaussianConvPDF_def`,
  `PaperLib.ProbabilityTheory.gaussianConvPDF_nonneg`,
  `PaperLib.ProbabilityTheory.gaussianConvPDF_le`,
  `PaperLib.ProbabilityTheory.continuous_gaussianConvPDF`,
  `PaperLib.ProbabilityTheory.conv_multivariateGaussian_eq_withDensity`,
  `PaperLib.ProbabilityTheory.gaussianConvPDF_eq_integral_charFun`.
- `PaperLib.ProbabilityTheory.posDef_of_norm_charFun_conv_multivariateGaussian_sub_le`,
  `PaperLib.ProbabilityTheory.charFunToPdfBound`,
  `PaperLib.ProbabilityTheory.charFunToPdfBound_zero`,
  `PaperLib.ProbabilityTheory.tendsto_charFunToPdfBound_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.abs_gaussianConvPDF_sub_gaussianPDF_le`.
- `PaperLib.ProbabilityTheory.pdfToL1Bound`, `PaperLib.ProbabilityTheory.pdfToL1Bound_zero`,
  `PaperLib.ProbabilityTheory.tendsto_pdfToL1Bound_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.lintegral_abs_pdf_sub_le`.
- `PaperLib.ProbabilityTheory.pdfToCovBound`, `PaperLib.ProbabilityTheory.pdfToCovBound_zero`,
  `PaperLib.ProbabilityTheory.tendsto_pdfToCovBound_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.integral_inner_sq_mul_pdf_le`.
- `PaperLib.ProbabilityTheory.gaussianBootstrapThreshold`,
  `PaperLib.ProbabilityTheory.gaussianBootstrapThreshold_pos`,
  `PaperLib.ProbabilityTheory.pdfToGaussianCovBound`,
  `PaperLib.ProbabilityTheory.pdfToGaussianCovBound_zero`,
  `PaperLib.ProbabilityTheory.tendsto_pdfToGaussianCovBound_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.gaussian_secondMoment_bound_of_pointwise`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Filter Metric Set TauCeti.Probability
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Topology Matrix ComplexOrder

namespace PaperLib.ProbabilityTheory

/-! ### Shared analytic helpers -/

private lemma inner_sq_le_norm_sq_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← sq_abs]
  calc |⟪x, y⟫| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
        sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (abs_real_inner_le_norm x y)
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

private lemma rpow_neg_inv_add_three_mul {d : ℕ} {B : ℝ} (hB : 0 < B) (k : ℕ) (hk : k ≤ d + 3) :
    (B ^ (-(1 : ℝ) / ((d : ℝ) + 3))) ^ k * B =
      B ^ (((d + 3 - k : ℕ) : ℝ) / ((d : ℝ) + 3)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
  conv_lhs => rhs; rw [← Real.rpow_one B]
  rw [← Real.rpow_add hB]
  congr 1
  rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

private lemma rpow_neg_inv_add_three_sq_inv {d : ℕ} {B : ℝ} (hB : 0 < B) :
    ((B ^ (-(1 : ℝ) / ((d : ℝ) + 3))) ^ 2)⁻¹ = B ^ ((2 : ℝ) / ((d : ℝ) + 3)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, ← Real.rpow_neg hB.le]
  congr 1
  field_simp
  ring

/-! ### 1. Gaussian-smoothed density and its basic properties -/

section GaussianConvPDF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise convolution density of a Borel measure `μ` on `EuclideanSpace ℝ ι` with a centered
Gaussian covariance `Q_Z`:
`gaussianConvPDF μ Q_Z y = ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ`. -/
@[expose]
def gaussianConvPDF (μ : Measure (EuclideanSpace ℝ ι)) (Q_Z : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gaussianConvPDF`. -/
lemma gaussianConvPDF_def (μ : Measure (EuclideanSpace ℝ ι)) (Q_Z : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    gaussianConvPDF μ Q_Z y = ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.gaussianConvPDF`. -/
lemma gaussianConvPDF_nonneg (μ : Measure (EuclideanSpace ℝ ι)) (Q_Z : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : 0 ≤ gaussianConvPDF μ Q_Z y :=
  integral_nonneg fun x ↦ multivariateGaussianPDFReal_nonneg 0 Q_Z (y - x)

private lemma multivariateGaussianPDFReal_le_const {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef)
    (z : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 Q_Z z ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hnonneg : 0 ≤ ⟪z - 0, Q_Z⁻¹.toEuclideanLin (z - 0)⟫ := by
    have hinv : Q_Z⁻¹.PosSemidef := hQZ.inv.posSemidef
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm] using hinv.dotProduct_mulVec_nonneg (z - 0).ofLp
  have hexp : Real.exp (-⟪z - 0, Q_Z⁻¹.toEuclideanLin (z - 0)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2) := by
    have := hQZ.det_pos; positivity
  simpa using mul_le_mul_of_nonneg_left hexp hc

/-- Uniform upper bound on `gaussianConvPDF μ Q_Z y` for a finite measure `μ` and `Q_Z.PosDef`. -/
theorem gaussianConvPDF_le_of_isFiniteMeasure {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) (y : EuclideanSpace ℝ ι) :
    gaussianConvPDF μ Q_Z y ≤ μ.real Set.univ *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)) := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
  have hint : Integrable (fun x ↦ multivariateGaussianPDFReal 0 Q_Z (y - x)) μ :=
    ⟨((measurable_multivariateGaussianPDFReal 0 Q_Z).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable,
      .of_bounded (C := C) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
        exact multivariateGaussianPDFReal_le_const hQZ (y - x))⟩
  calc gaussianConvPDF μ Q_Z y = ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ := rfl
    _ ≤ ∫ _x, C ∂μ := integral_mono hint (integrable_const C)
        (fun x ↦ multivariateGaussianPDFReal_le_const hQZ (y - x))
    _ = μ.real Set.univ * C := by simp [smul_eq_mul]

/-- Uniform upper bound on `gaussianConvPDF μ Q_Z y` for a probability measure `μ` and
`Q_Z.PosDef`: `gaussianConvPDF μ Q_Z y ≤ (2 * π) ^ (-(card ι) / 2) * Q_Z.det ^ (-1 / 2)`. -/
theorem gaussianConvPDF_le {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) (y : EuclideanSpace ℝ ι) :
    gaussianConvPDF μ Q_Z y ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2) := by
  simpa using gaussianConvPDF_le_of_isFiniteMeasure (μ := μ) hQZ y

/-- Continuity of `gaussianConvPDF μ Q_Z` for a finite measure `μ` and `Q_Z.PosDef`. -/
@[continuity, fun_prop]
theorem continuous_gaussianConvPDF {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) : Continuous (gaussianConvPDF μ Q_Z) := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
  refine continuous_of_dominated (bound := fun _ ↦ C)
    (fun _ ↦ ((measurable_multivariateGaussianPDFReal 0 Q_Z).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
      exact multivariateGaussianPDFReal_le_const hQZ (y - x))
    (integrable_const C) (ae_of_all _ fun x ↦ by rw [multivariateGaussianPDFReal_def]; fun_prop)

/-- Density presentation of the Gaussian convolution `μ ∗ multivariateGaussian 0 Q_Z`. -/
theorem conv_multivariateGaussian_eq_withDensity {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) :
    μ ∗ multivariateGaussian 0 Q_Z =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianConvPDF μ Q_Z y)) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator_one hs,
    Measure.lintegral_conv (measurable_one.indicator hs)]
  have hmeas_g : Measurable fun z : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z z) :=
    (measurable_multivariateGaussianPDFReal 0 Q_Z).ennreal_ofReal
  have hstep : ∀ x : EuclideanSpace ℝ ι,
      ∫⁻ z, s.indicator 1 (x + z) ∂multivariateGaussian 0 Q_Z =
        ∫⁻ y, s.indicator 1 y *
          ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z (y - x)) ∂volume := fun x ↦ by
    rw [multivariateGaussian_eq_withDensity hQZ 0, multivariateGaussianPDF_def]
    have hl := lintegral_withDensity_eq_lintegral_mul (volume : Measure (EuclideanSpace ℝ ι))
      hmeas_g ((measurable_one.indicator hs).comp (measurable_const_add x))
    calc ∫⁻ z, s.indicator 1 (x + z) ∂volume.withDensity
            (fun z ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z z))
        = ∫⁻ z, ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z z) * s.indicator 1 (x + z)
            ∂volume := hl
      _ = ∫⁻ z, s.indicator 1 (x + z) * ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z z)
            ∂volume := lintegral_congr fun z ↦ mul_comm _ _
      _ = ∫⁻ y, s.indicator 1 y * ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z (y - x))
            ∂volume := by
            simpa [add_sub_cancel_left] using lintegral_add_left_eq_self
              (μ := (volume : Measure (EuclideanSpace ℝ ι)))
              (fun y ↦ s.indicator 1 y *
                ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z (y - x))) x
  simp_rw [hstep]
  rw [lintegral_lintegral_swap (((measurable_one.indicator hs).comp measurable_snd).mul
    (hmeas_g.comp (measurable_snd.sub measurable_fst))).aemeasurable]
  have hinner : ∀ y : EuclideanSpace ℝ ι,
      ∫⁻ x, s.indicator 1 y *
          ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z (y - x)) ∂μ =
        s.indicator 1 y * ENNReal.ofReal (gaussianConvPDF μ Q_Z y) := by
    intro y
    have hmeas_yx : Measurable fun x : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (multivariateGaussianPDFReal 0 Q_Z (y - x)) :=
      hmeas_g.comp (measurable_const.sub measurable_id)
    rw [lintegral_const_mul (s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) y) hmeas_yx]
    congr 1
    let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
    have hint : Integrable (fun x ↦ multivariateGaussianPDFReal 0 Q_Z (y - x)) μ :=
      ⟨((measurable_multivariateGaussianPDFReal 0 Q_Z).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable,
        .of_bounded (C := C) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
          exact multivariateGaussianPDFReal_le_const hQZ (y - x))⟩
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ multivariateGaussianPDFReal_nonneg 0 Q_Z (y - x))).symm
  simp_rw [hinner]
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s <;> simp [hy]

/-- Integrability of `gaussianConvPDF μ Q_Z` with respect to Lebesgue measure. -/
theorem integrable_gaussianConvPDF {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) : Integrable (gaussianConvPDF μ Q_Z) :=
  integrable_of_eq_withDensity (conv_multivariateGaussian_eq_withDensity hQZ)
    (continuous_gaussianConvPDF hQZ).measurable.aemeasurable
    (ae_of_all _ (gaussianConvPDF_nonneg μ Q_Z))

/-- When `μ` is a probability measure and `Q_Z.PosDef`, `gaussianConvPDF μ Q_Z` integrates to
`1`. -/
theorem integral_gaussianConvPDF_eq_one {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) :
    ∫ y, gaussianConvPDF μ Q_Z y = 1 := by
  have h1 : ∫⁻ y, ENNReal.ofReal (gaussianConvPDF μ Q_Z y) = 1 := by
    have hwith := withDensity_apply (fun y ↦ ENNReal.ofReal (gaussianConvPDF μ Q_Z y))
      MeasurableSet.univ (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    rw [Measure.restrict_univ, ← conv_multivariateGaussian_eq_withDensity hQZ, measure_univ]
      at hwith
    exact hwith.symm
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianConvPDF hQZ)
    (ae_of_all _ (gaussianConvPDF_nonneg μ Q_Z)), ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gaussianConvPDF_nonneg μ Q_Z))
    zero_le_one).mp h1

end GaussianConvPDF

/-! ### 2. Fourier inversion for Gaussian-smoothed and multivariate Gaussian densities -/

section FourierInversion

variable {ι : Type*} [Fintype ι]

/-- Integrability of a characteristic function dominated by `M * exp (-c * ‖t‖ ^ 2)` (`c > 0`). -/
theorem integrable_charFun_of_norm_le_mul_exp {ν : Measure (EuclideanSpace ℝ ι)}
    {M c : ℝ} (hc : 0 < c)
    (hbd : ∀ t : EuclideanSpace ℝ ι, ‖charFun ν t‖ ≤ M * Real.exp (-c * ‖t‖ ^ 2)) :
    Integrable (charFun ν) := by
  exact ((integrable_exp_neg_mul_norm_sq_piLp hc).const_mul M).mono'
    TauCeti.continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable (ae_of_all _ hbd)

private lemma norm_charFun_conv_gaussian_le [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) {a : ℝ}
    (hQZ_lb : ∀ t : EuclideanSpace ℝ ι, a * ‖t‖ ^ 2 ≤ t.ofLp ⬝ᵥ (Q_Z *ᵥ t.ofLp))
    (t : EuclideanSpace ℝ ι) :
    ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ ≤
      μ.real Set.univ * Real.exp (-a * ‖t‖ ^ 2 / 2) := by
  rw [charFun_conv, norm_mul]
  have hμ : ‖charFun μ t‖ ≤ μ.real Set.univ := norm_charFun_le t
  have hg : ‖charFun (multivariateGaussian (0 : EuclideanSpace ℝ ι) Q_Z) t‖ ≤
      Real.exp (-a * ‖t‖ ^ 2 / 2) := by
    rw [charFun_multivariateGaussian hQZ.posSemidef, Complex.norm_exp]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.neg_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Real.exp_le_exp]
    linarith [hQZ_lb t]
  exact mul_le_mul hμ hg (norm_nonneg _) (by positivity)

/-- Characteristic function integrability for `μ ∗ multivariateGaussian 0 Q_Z` (`Q_Z.PosDef`). -/
theorem integrable_charFun_conv_multivariateGaussian [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] {Q_Z : Matrix ι ι ℝ}
    (hQZ : Q_Z.PosDef) :
    Integrable (charFun (μ ∗ multivariateGaussian 0 Q_Z)) := by
  obtain ⟨a, _, ha, _, hab⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit)
    (fun _ ↦ Q_Z) continuous_const (fun _ ↦ hQZ)
  refine integrable_charFun_of_norm_le_mul_exp (M := μ.real Set.univ) (c := a / 2)
    (by positivity) fun t ↦ ?_
  have h := norm_charFun_conv_gaussian_le (μ := μ) hQZ
    (fun x ↦ by simpa [Matrix.toQuadraticForm'_apply] using (hab () x).1) t
  simpa [neg_div, div_mul_eq_mul_div] using h

/-- Characteristic function integrability for `multivariateGaussian m Q` (`Q.PosDef`). -/
theorem integrable_charFun_multivariateGaussian [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) : Integrable (charFun (multivariateGaussian m Q)) := by
  obtain ⟨a, _, ha, _, hab⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit)
    (fun _ ↦ Q) continuous_const (fun _ ↦ hQ)
  refine integrable_charFun_of_norm_le_mul_exp (M := 1) (c := a / 2) (by positivity) fun t ↦ ?_
  rw [charFun_multivariateGaussian hQ.posSemidef, Complex.norm_exp, one_mul]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.div_ofNat_re, zero_sub,
    Real.exp_le_exp]
  have hquad : a * ‖t‖ ^ 2 ≤ t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) := by
    simpa [Matrix.toQuadraticForm'_apply] using (hab () t).1
  linarith

/-- Pointwise Fourier inversion formula for any continuous nonnegative Lebesgue density of a
finite Borel measure `ν` with integrable characteristic function. -/
theorem continuous_density_eq_integral_charFun {ν : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure ν] (hcf : Integrable (charFun ν)) {p : EuclideanSpace ℝ ι → ℝ}
    (hp_cont : Continuous p) (hp_nn : 0 ≤ p)
    (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (p y))) (y : EuclideanSpace ℝ ι) :
    p y = (2 * Real.pi)⁻¹ ^ Fintype.card ι *
      (∫ t : EuclideanSpace ℝ ι, Complex.exp (-(⟪t, y⟫ * Complex.I)) * charFun ν t).re := by
  let F : EuclideanSpace ℝ ι → ℂ := fun v ↦ charFun ν ((-2 * Real.pi) • v)
  have hF_int : Integrable F := hcf.comp_smul TauCeti.neg_two_pi_ne_zero
  have hF_cont : Continuous F :=
    TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _)
  have hF_pd : Matrix.PosSemidef fun a b : EuclideanSpace ℝ ι ↦ F (a - b) :=
    TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
  let q : EuclideanSpace ℝ ι → ℝ := fun z ↦ (𝓕⁻ F z).re
  have hq_cont : Continuous q := continuous_re.comp hF_int.continuous_fourierInv
  have hq_nn : 0 ≤ q := fun z ↦ TauCeti.fourierInv_re_nonneg_of_posSemidef F hF_pd hF_cont z
  have hwith : volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (q z)) := by
    rw [← hν]
    exact Measure.eq_withDensity_re_fourierInv_charFun hcf
  have hpq : p = q := continuous_eq_of_withDensity_ofReal_eq hp_cont hq_cont hp_nn hq_nn hwith
  have hy : p y = (𝓕⁻ F y).re := congrFun hpq y
  let g : EuclideanSpace ℝ ι → ℂ := fun t ↦ Complex.exp (-(⟪t, y⟫ * Complex.I)) * charFun ν t
  have hfourier : 𝓕⁻ F y = ∫ v : EuclideanSpace ℝ ι, g ((-2 * Real.pi) • v) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [F, g, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    congr 2
    push_cast
    ring
  have hscale := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ ι)) g
    (-2 * Real.pi)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have habs : |((-2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹| =
      (2 * Real.pi)⁻¹ ^ Fintype.card ι := by
    rw [hfinrank, abs_inv, abs_pow, neg_mul, abs_neg, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      inv_pow]
  rw [hy, hfourier, hscale, habs, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **Fourier inversion identity for `gaussianConvPDF`**: for any finite Borel measure `μ` and
`Q_Z.PosDef`, `gaussianConvPDF μ Q_Z y` equals
`(2 * π)⁻¹ ^ card ι * (∫ t, cexp (-(⟪t, y⟫ * I)) * charFun (μ ∗ multivariateGaussian 0 Q_Z) t).re`.
-/
theorem gaussianConvPDF_eq_integral_charFun [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {Q_Z : Matrix ι ι ℝ} (hQZ : Q_Z.PosDef) (y : EuclideanSpace ℝ ι) :
    gaussianConvPDF μ Q_Z y = (2 * Real.pi)⁻¹ ^ Fintype.card ι *
      (∫ t : EuclideanSpace ℝ ι, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
        charFun (μ ∗ multivariateGaussian 0 Q_Z) t).re :=
  continuous_density_eq_integral_charFun (integrable_charFun_conv_multivariateGaussian hQZ)
    (continuous_gaussianConvPDF hQZ) (gaussianConvPDF_nonneg μ Q_Z)
    (conv_multivariateGaussian_eq_withDensity hQZ) y

/-- **Fourier inversion identity for `multivariateGaussianPDFReal`**: for any `m` and `Q.PosDef`,
`multivariateGaussianPDFReal m Q y` equals
`(2 * π)⁻¹ ^ card ι * (∫ t, cexp (-(⟪t, y⟫ * I)) * charFun (multivariateGaussian m Q) t).re`. -/
theorem multivariateGaussianPDFReal_eq_integral_charFun [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (y : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m Q y = (2 * Real.pi)⁻¹ ^ Fintype.card ι *
      (∫ t : EuclideanSpace ℝ ι, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
        charFun (multivariateGaussian m Q) t).re := by
  have hcont : Continuous (multivariateGaussianPDFReal m Q) := by
    rw [show multivariateGaussianPDFReal m Q = fun z ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        Q.det ^ (-(1 : ℝ) / 2) * Real.exp (-⟪z - m, Q⁻¹.toEuclideanLin (z - m)⟫ / 2) from
      multivariateGaussianPDFReal_def m Q]
    fun_prop
  have hdens : multivariateGaussian m Q =
      volume.withDensity (fun z ↦ ENNReal.ofReal (multivariateGaussianPDFReal m Q z)) := by
    rw [multivariateGaussian_eq_withDensity hQ m, multivariateGaussianPDF_def]
  exact continuous_density_eq_integral_charFun (integrable_charFun_multivariateGaussian m hQ)
    hcont (multivariateGaussianPDFReal_nonneg m Q) hdens y

end FourierInversion

/-! ### 3. Pointwise characteristic-function-to-density stability -/

section PointwiseCfToPdf

/-- Explicit quantitative bound converting a uniform characteristic-function error `ε` to a
pointwise density error for Gaussian-smoothed measures in dimension `d` with smoothing minimum
eigenvalue `lamMin`. -/
def charFunToPdfBound (d : ℕ) (lamMin ε : ℝ) : ℝ :=
  if 0 < ε ∧ ε < 1 - Real.exp (-lamMin / 2) then
    (2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε +
        4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε) /
      ((2 * Real.pi) ^ d * (-2 * Real.log (Real.exp (-lamMin / 2) + ε)) ^ ((d : ℝ) / 2))
  else 0

/-- At `ε = 0`, `charFunToPdfBound d lamMin 0 = 0`. -/
@[simp, grind =]
theorem charFunToPdfBound_zero (d : ℕ) (lamMin : ℝ) : charFunToPdfBound d lamMin 0 = 0 := by
  simp [charFunToPdfBound]

/-- As `ε → 0⁺`, `charFunToPdfBound d lamMin ε → 0` for any `lamMin > 0`. -/
theorem tendsto_charFunToPdfBound_nhdsGT_zero {d : ℕ} {lamMin : ℝ} (hlam : 0 < lamMin) :
    Tendsto (charFunToPdfBound d lamMin) (𝓝[>] 0) (𝓝 0) := by
  have hgap : 0 < 1 - Real.exp (-lamMin / 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hev : ∀ᶠ ε in 𝓝[>] 0, charFunToPdfBound d lamMin ε =
      (2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε +
          4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε) /
        ((2 * Real.pi) ^ d * (-2 * Real.log (Real.exp (-lamMin / 2) + ε)) ^ ((d : ℝ) / 2)) := by
    filter_upwards [Ioo_mem_nhdsGT hgap] with ε hε
    simp [charFunToPdfBound, hε.1, hε.2]
  rw [tendsto_congr' hev]
  have hlog_top : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hrpow_zero :
      Tendsto (fun ε : ℝ ↦ Real.sqrt (-2 * Real.log ε) ^ d * ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) 1 zero_lt_one).comp
      hlog_top
    have h1 := h0.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hlog_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2.le)
    have h2log_nn : 0 ≤ -2 * Real.log ε := by linarith
    simp only [Function.comp_apply]
    rw [neg_one_mul, neg_neg, Real.exp_log hε.1, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul h2log_nn, show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
      show -2 * Real.log ε = 2 * (-Real.log ε) by ring, Real.mul_rpow zero_le_two hlog_nn]
    ring
  have hnum_term1 : Tendsto (fun ε : ℝ ↦ 2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hmul := hrpow_zero.const_mul (2 * (d : ℝ) ^ d)
    rw [mul_zero] at hmul
    exact hmul.congr fun ε ↦ by rw [mul_pow]; ring
  have hnum_term2 : Tendsto (fun ε : ℝ ↦ 4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
    simpa using hid.const_mul (4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2))
  have hnum : Tendsto (fun ε : ℝ ↦
      2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε +
        4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hnum_term1.add hnum_term2
  have hden_lim : Tendsto (fun ε : ℝ ↦
      (2 * Real.pi) ^ d * (-2 * Real.log (Real.exp (-lamMin / 2) + ε)) ^ ((d : ℝ) / 2))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi) ^ d * lamMin ^ ((d : ℝ) / 2))) := by
    have hadd : Tendsto (fun ε : ℝ ↦ Real.exp (-lamMin / 2) + ε) (𝓝[>] 0)
        (𝓝 (Real.exp (-lamMin / 2))) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
      simpa using (tendsto_const_nhds (x := Real.exp (-lamMin / 2))).add hid
    have hlog : Tendsto (fun ε : ℝ ↦ -2 * Real.log (Real.exp (-lamMin / 2) + ε)) (𝓝[>] 0)
        (𝓝 lamMin) := by
      have hclog := (Real.continuousAt_log (Real.exp_pos (-lamMin / 2)).ne').tendsto.comp hadd
      have hmul := hclog.const_mul (-2 : ℝ)
      simpa [Function.comp_def, Real.log_exp, show -2 * (-lamMin / 2) = lamMin by ring] using hmul
    exact ((Real.continuousAt_rpow_const lamMin _ (Or.inl hlam.ne')).tendsto.comp hlog).const_mul
      ((2 * Real.pi) ^ d)
  have hden_ne : (2 * Real.pi) ^ d * lamMin ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  simpa [Pi.div_def] using hnum.div hden_lim hden_ne

/-- **Automatic positive definiteness from characteristic-function proximity**: if
`charFun (μ ∗ multivariateGaussian 0 Q_Z)` is within `ε < 1 - exp (-lamMin / 2)` of the Gaussian
characteristic function with mean `m` and positive-semidefinite matrix `Q`, then `Q.PosDef` and
`lamZeps * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)` for `lamZeps := -2 * log (exp (-lamMin / 2) + ε) > 0`.
-/
theorem posDef_of_norm_charFun_conv_multivariateGaussian_sub_le {d : ℕ} (_hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQZ : Q_Z.PosDef) {lamMin : ℝ} (_hlam : 0 < lamMin)
    (hQZ_lb : ∀ x : EuclideanSpace ℝ (Fin d), lamMin * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q_Z *ᵥ x.ofLp))
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1 - Real.exp (-lamMin / 2))
    (hcf : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
        Complex.exp (⟪t, m⟫ * Complex.I - ((t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) : ℝ) : ℂ) / 2)‖ ≤ ε) :
    Q.PosDef ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      (-2 * Real.log (Real.exp (-lamMin / 2) + ε)) * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  let lamZeps : ℝ := -2 * Real.log (Real.exp (-lamMin / 2) + ε)
  have hsum_pos : 0 < Real.exp (-lamMin / 2) + ε := by positivity
  have hlamZeps_pos : 0 < lamZeps := by
    have hlog_neg := Real.log_neg hsum_pos (by linarith)
    dsimp [lamZeps]; linarith
  have hquad_unit : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ = 1 →
      lamZeps ≤ t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) := fun t ht ↦ by
    have hconv_norm : ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ ≤ Real.exp (-lamMin / 2) := by
      simpa [ht] using norm_charFun_conv_gaussian_le (μ := μ) hQZ hQZ_lb t
    have hφ_norm : ‖Complex.exp (⟪t, m⟫ * Complex.I - ((t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) : ℝ) : ℂ) / 2)‖ =
        Real.exp (-(t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp)) / 2) := by
      rw [Complex.norm_exp]; simp [neg_div]
    have htri : Real.exp (-(t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp)) / 2) ≤ Real.exp (-lamMin / 2) + ε := by
      let z₁ : ℂ := charFun (μ ∗ multivariateGaussian 0 Q_Z) t
      let z₂ : ℂ := Complex.exp (⟪t, m⟫ * Complex.I - ((t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) : ℝ) : ℂ) / 2)
      calc Real.exp (-(t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp)) / 2) = ‖z₂‖ := hφ_norm.symm
        _ = ‖z₁ - (z₁ - z₂)‖ := by ring_nf
        _ ≤ ‖z₁‖ + ‖z₁ - z₂‖ := norm_sub_le z₁ (z₁ - z₂)
        _ ≤ Real.exp (-lamMin / 2) + ε := add_le_add hconv_norm (hcf t)
    have hlog_le : -(t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp)) / 2 ≤ Real.log (Real.exp (-lamMin / 2) + ε) := by
      conv_lhs => rw [← Real.log_exp (-(t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp)) / 2)]
      exact Real.log_le_log (Real.exp_pos _) htri
    dsimp [lamZeps]; linarith
  have hquad_all : ∀ x : EuclideanSpace ℝ (Fin d), lamZeps * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hunit := hquad_unit (‖x‖⁻¹ • x) (by simp [norm_smul, hx_pos.ne'])
    have hscale : (‖x‖⁻¹ • x).ofLp ⬝ᵥ (Q *ᵥ (‖x‖⁻¹ • x).ofLp) =
        (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [hscale] at hunit
    calc lamZeps * ‖x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp))) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hunit (sq_nonneg _)
      _ = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by field_simp [hx_pos.ne']
  have hQ_pd : Q.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hQ.isHermitian fun v hv ↦ by
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hx : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    exact lt_of_lt_of_le (mul_pos hlamZeps_pos (pow_pos (norm_pos_iff.mpr hx) 2)) (hquad_all x)
  exact ⟨hQ_pd, hquad_all⟩

private lemma integral_norm_charFun_sub_le {d : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQZ : Q_Z.PosDef) {lamMin : ℝ} (_hlam : 0 < lamMin)
    (hQZ_lb : ∀ x : EuclideanSpace ℝ (Fin d), lamMin * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q_Z *ᵥ x.ofLp))
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε < 1 - Real.exp (-lamMin / 2))
    (hQ_lb : ∀ x : EuclideanSpace ℝ (Fin d),
      (-2 * Real.log (Real.exp (-lamMin / 2) + ε)) * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp))
    (hcf : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖ ≤ ε) :
    (2 * Real.pi)⁻¹ ^ d * ∫ t : EuclideanSpace ℝ (Fin d),
        ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖ ≤
      charFunToPdfBound d lamMin ε := by
  let lamZeps : ℝ := -2 * Real.log (Real.exp (-lamMin / 2) + ε)
  have hsum_pos : 0 < Real.exp (-lamMin / 2) + ε := by positivity
  have hlamZeps_pos : 0 < lamZeps := by
    have hlog_neg := Real.log_neg hsum_pos (by linarith); dsimp [lamZeps]; linarith
  have hlamZeps_le : lamZeps ≤ lamMin := by
    have hlog_le : -lamMin / 2 ≤ Real.log (Real.exp (-lamMin / 2) + ε) := by
      conv_lhs => rw [← Real.log_exp (-lamMin / 2)]
      exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hε_pos.le)
    dsimp [lamZeps]; linarith
  have hexp_dom : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖ ≤
        2 * Real.exp (-lamZeps * ‖t‖ ^ 2 / 2) := fun t ↦ by
    have h1 : ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t‖ ≤ Real.exp (-lamZeps * ‖t‖ ^ 2 / 2) := by
      simpa using norm_charFun_conv_gaussian_le (μ := μ) hQZ
        (fun x ↦ (mul_le_mul_of_nonneg_right hlamZeps_le (sq_nonneg _)).trans (hQZ_lb x)) t
    have h2 : ‖charFun (multivariateGaussian m Q) t‖ ≤ Real.exp (-lamZeps * ‖t‖ ^ 2 / 2) := by
      rw [charFun_multivariateGaussian hQ.posSemidef, Complex.norm_exp]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.div_ofNat_re, zero_sub,
        Real.exp_le_exp]
      linarith [hQ_lb t]
    exact (norm_sub_le _ _).trans (by linarith)
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε1 (by linarith [Real.exp_pos (-lamMin / 2)])
  have hlog_neg : 0 < -2 * Real.log ε := by have := Real.log_neg hε_pos hε_lt1; linarith
  let T₁ : ℝ := (d : ℝ) * Real.sqrt (-2 * Real.log ε / lamZeps)
  have hT₁_nn : 0 ≤ T₁ := by positivity
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {t | t.l1Norm ≤ T₁}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
  have hdiff_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖) :=
    ((integrable_charFun_conv_multivariateGaussian hQZ).sub
      (integrable_charFun_multivariateGaussian m hQ)).norm
  have hball_bd : ∫ t in B₁, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
      charFun (multivariateGaussian m Q) t‖ ≤ 2 * T₁ ^ d * ε := by
    have hvol_lt_top : volume B₁ < ∞ := by
      rw [show B₁ = {t : EuclideanSpace ℝ (Fin d) | t.l1Norm ≤ T₁} from rfl,
        volume_l1Norm_le hd hT₁_nn]
      exact ENNReal.ofReal_lt_top
    calc ∫ t in B₁, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
            charFun (multivariateGaussian m Q) t‖
        ≤ ∫ _t in B₁, ε := setIntegral_mono_on hdiff_int.integrableOn
            (integrableOn_const hvol_lt_top.ne) hB₁_meas fun t _ ↦ hcf t
      _ = volume.real B₁ * ε := by simp [smul_eq_mul]
      _ ≤ (2 * T₁ ^ d) * ε := mul_le_mul_of_nonneg_right (volume_real_l1Norm_le hd hT₁_nn) hε_pos.le
      _ = 2 * T₁ ^ d * ε := by ring
  have hexp_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-lamZeps * ‖t‖ ^ 2 / 2)) := by
    have : (fun t : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-lamZeps * ‖t‖ ^ 2 / 2)) =
        fun t ↦ Real.exp (-(lamZeps / 2) * ‖t‖ ^ 2) := by ext t; ring_nf
    exact this ▸ integrable_exp_neg_mul_norm_sq_piLp (half_pos hlamZeps_pos)
  have hcompl_bd : ∫ t in B₁ᶜ, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
      charFun (multivariateGaussian m Q) t‖ ≤
      2 * (d : ℝ) * (2 * Real.pi / lamZeps) ^ ((d : ℝ) / 2) * ε := by
    have hcompl_eq : B₁ᶜ = {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm} := by ext t; simp [B₁]
    have hexp_eq : Real.exp (-lamZeps * (T₁ / d) ^ 2 / 2) = ε := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hdiv : T₁ / d = Real.sqrt (-2 * Real.log ε / lamZeps) := by dsimp [T₁]; field_simp
      rw [hdiv, Real.sq_sqrt (by positivity), show -lamZeps * (-2 * Real.log ε / lamZeps) / 2 =
        Real.log ε by field_simp [hlamZeps_pos.ne'], Real.exp_log hε_pos]
    calc ∫ t in B₁ᶜ, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
            charFun (multivariateGaussian m Q) t‖
        ≤ ∫ t in B₁ᶜ, 2 * Real.exp (-lamZeps * ‖t‖ ^ 2 / 2) :=
          setIntegral_mono_on hdiff_int.integrableOn (hexp_int.const_mul 2).integrableOn
            hB₁_meas.compl fun t _ ↦ hexp_dom t
      _ = 2 * ∫ t in {t : EuclideanSpace ℝ (Fin d) | T₁ < t.l1Norm},
            Real.exp (-lamZeps * ‖t‖ ^ 2 / 2) := by rw [hcompl_eq, integral_const_mul]
      _ ≤ 2 * ((d : ℝ) * (2 * Real.pi / lamZeps) ^ ((d : ℝ) / 2) *
            Real.exp (-lamZeps * (T₁ / d) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_l1Norm_gt_exp_neg_mul_norm_sq_le hd hlamZeps_pos hT₁_nn) zero_le_two
      _ = 2 * (d : ℝ) * (2 * Real.pi / lamZeps) ^ ((d : ℝ) / 2) * ε := by rw [hexp_eq]; ring
  have hT₁_pow : T₁ ^ d = ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d /
      lamZeps ^ ((d : ℝ) / 2) := by
    rw [show T₁ = ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) / Real.sqrt lamZeps by
      dsimp [T₁]; rw [Real.sqrt_div (by positivity) lamZeps]; ring, div_pow]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlamZeps_pos.le]
    congr 1; ring
  have hpi_rpow : (2 * Real.pi / lamZeps) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / lamZeps ^ ((d : ℝ) / 2) :=
    Real.div_rpow (by positivity) hlamZeps_pos.le ((d : ℝ) / 2)
  calc (2 * Real.pi)⁻¹ ^ d * ∫ t : EuclideanSpace ℝ (Fin d),
        ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖
      ≤ (2 * Real.pi)⁻¹ ^ d * (2 * T₁ ^ d * ε +
          2 * (d : ℝ) * (2 * Real.pi / lamZeps) ^ ((d : ℝ) / 2) * ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← integral_add_compl hB₁_meas hdiff_int]
        exact add_le_add hball_bd hcompl_bd
    _ ≤ charFunToPdfBound d lamMin ε := by
        simp only [charFunToPdfBound, hε_pos, hε1, and_self, ↓reduceIte]
        rw [hT₁_pow, hpi_rpow, inv_pow, ← div_eq_inv_mul,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hlam_rpow_pos : 0 < lamZeps ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hlamZeps_pos _
        have hle24 : 2 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε ≤
            4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε := by
          have : 0 ≤ (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε := by positivity
          linarith
        calc (2 * (((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d / lamZeps ^ ((d : ℝ) / 2)) * ε +
                2 * (d : ℝ) * ((2 * Real.pi) ^ ((d : ℝ) / 2) / lamZeps ^ ((d : ℝ) / 2)) * ε) *
              ((2 * Real.pi) ^ d * lamZeps ^ ((d : ℝ) / 2))
            = (2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε +
                2 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε) * (2 * Real.pi) ^ d := by
              field_simp [hlam_rpow_pos.ne']
          _ ≤ (2 * ((d : ℝ) * Real.sqrt (-2 * Real.log ε)) ^ d * ε +
                4 * (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2) * ε) * (2 * Real.pi) ^ d := by
              gcongr

/-- **Pointwise characteristic-function-to-density stability**: if
`‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - cexp (⟪t, m⟫ * I - (t ⬝ᵥ Q *ᵥ t : ℂ) / 2)‖ ≤ ε`
for all `t` with `0 ≤ ε < 1 - exp (-lamMin / 2)`, then
`|gaussianConvPDF μ Q_Z y - multivariateGaussianPDFReal m Q y| ≤ charFunToPdfBound d lamMin ε`
for all `y`. -/
theorem abs_gaussianConvPDF_sub_gaussianPDF_le {d : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQZ : Q_Z.PosDef) {lamMin : ℝ} (hlam : 0 < lamMin)
    (hQZ_lb : ∀ x : EuclideanSpace ℝ (Fin d), lamMin * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q_Z *ᵥ x.ofLp))
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 - Real.exp (-lamMin / 2))
    (hcf : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
        Complex.exp (⟪t, m⟫ * Complex.I - ((t.ofLp ⬝ᵥ (Q *ᵥ t.ofLp) : ℝ) : ℂ) / 2)‖ ≤ ε)
    (y : EuclideanSpace ℝ (Fin d)) :
    |gaussianConvPDF μ Q_Z y - multivariateGaussianPDFReal m Q y| ≤
      charFunToPdfBound d lamMin ε := by
  obtain ⟨hQ_pd, hQ_lb⟩ :=
    posDef_of_norm_charFun_conv_multivariateGaussian_sub_le hd hQZ hlam hQZ_lb m hQ hε0 hε1 hcf
  have hcf_int1 := integrable_charFun_conv_multivariateGaussian (μ := μ) hQZ
  have hcf_int2 := integrable_charFun_multivariateGaussian m hQ_pd
  have hphase_int1 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(⟪t, y⟫ * Complex.I)) * charFun (μ ∗ multivariateGaussian 0 Q_Z) t) :=
    hcf_int1.norm.mono' (by fun_prop) (ae_of_all _ fun t ↦ by rw [norm_mul, Complex.norm_exp]; simp)
  have hphase_int2 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(⟪t, y⟫ * Complex.I)) * charFun (multivariateGaussian m Q) t) :=
    hcf_int2.norm.mono' (by fun_prop) (ae_of_all _ fun t ↦ by rw [norm_mul, Complex.norm_exp]; simp)
  have hdiff_le : |gaussianConvPDF μ Q_Z y - multivariateGaussianPDFReal m Q y| ≤
      (2 * Real.pi)⁻¹ ^ d * ∫ t : EuclideanSpace ℝ (Fin d),
        ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖ := by
    rw [gaussianConvPDF_eq_integral_charFun hQZ y,
      multivariateGaussianPDFReal_eq_integral_charFun m hQ_pd y, Fintype.card_fin, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    have hre_sub :
        ((∫ t, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
            charFun (μ ∗ multivariateGaussian 0 Q_Z) t).re -
          (∫ t, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
            charFun (multivariateGaussian m Q) t).re) =
        (∫ t, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
          (charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
            charFun (multivariateGaussian m Q) t)).re := by
      rw [← Complex.sub_re, ← integral_sub hphase_int1 hphase_int2]
      congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    rw [hre_sub]
    calc |(∫ t, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
            (charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
              charFun (multivariateGaussian m Q) t)).re|
        ≤ ‖∫ t, Complex.exp (-(⟪t, y⟫ * Complex.I)) *
            (charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
              charFun (multivariateGaussian m Q) t)‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ t, ‖Complex.exp (-(⟪t, y⟫ * Complex.I)) *
            (charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
              charFun (multivariateGaussian m Q) t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
            charFun (multivariateGaussian m Q) t‖ :=
          integral_congr_ae (ae_of_all _ fun t ↦ by
            dsimp only; rw [norm_mul, Complex.norm_exp]; simp)
  have hcf_diff : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t - charFun (multivariateGaussian m Q) t‖ ≤ ε :=
    fun t ↦ by simpa only [charFun_multivariateGaussian hQ] using hcf t
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · have h0 : ∀ t, ‖charFun (μ ∗ multivariateGaussian 0 Q_Z) t -
        charFun (multivariateGaussian m Q) t‖ = 0 := fun t ↦
      le_antisymm (hcf_diff t) (norm_nonneg _)
    simp only [h0, integral_zero, mul_zero] at hdiff_le
    simpa [charFunToPdfBound_zero] using hdiff_le
  · exact hdiff_le.trans (integral_norm_charFun_sub_le hd hQZ hlam hQZ_lb m hQ_pd hε_pos hε1
      hQ_lb hcf_diff)

end PointwiseCfToPdf

/-! ### 5. Pointwise density-to-$L^1$ and second-moment stability -/

section PointwisePdfToMoment

/-- Quantitative $L^1$ error bound from a pointwise density difference `B₁` and second moment `M₂`.
-/
def pdfToL1Bound (d : ℕ) (M₂ B₁ : ℝ) : ℝ :=
  if 0 < B₁ then
    4 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)) + 2 * (d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3))
  else 0

/-- At `B₁ = 0`, `pdfToL1Bound d M₂ 0 = 0`. -/
@[simp, grind =]
theorem pdfToL1Bound_zero (d : ℕ) (M₂ : ℝ) : pdfToL1Bound d M₂ 0 = 0 := by
  simp [pdfToL1Bound]

/-- As `B₁ → 0⁺`, `pdfToL1Bound d M₂ B₁ → 0`. -/
theorem tendsto_pdfToL1Bound_nhdsGT_zero (d : ℕ) (M₂ : ℝ) :
    Tendsto (pdfToL1Bound d M₂) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ B₁ in 𝓝[>] 0, pdfToL1Bound d M₂ B₁ =
      4 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)) + 2 * (d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) := by
    filter_upwards [self_mem_nhdsWithin] with B₁ hB₁
    simp [pdfToL1Bound, Set.mem_Ioi.mp hB₁]
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun B₁ : ℝ ↦ B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3))) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [Real.zero_rpow (by positivity : (3 : ℝ) / ((d : ℝ) + 3) ≠ 0)])
  have h2 : Tendsto (fun B₁ : ℝ ↦ B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3))) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [Real.zero_rpow (by positivity : (2 : ℝ) / ((d : ℝ) + 3) ≠ 0)])
  simpa using (h1.const_mul 4).add (h2.const_mul (2 * (d : ℝ) * M₂))

private lemma setIntegral_compl_l1Norm_le {d : ℕ} (hd : 0 < d)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hp_one : ∫ y, p y = 1) (hq_one : ∫ y, q y = 1)
    (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hpq : ∀ y, |p y - q y| ≤ B₁) {R : ℝ} (hR : 0 < R) :
    ∫ y in {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm}, p y ≤
        (d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / R ^ 2 ∧
      ∫ y in {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm}, q y ≤
        (d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / R ^ 2 + 2 * R ^ d * B₁ := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | y.l1Norm ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
  have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm} := by ext y; simp [A]
  have hp_tail : ∫ y in Aᶜ, p y ≤ (d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / R ^ 2 := by
    have hpt : ∀ y ∈ Aᶜ, p y ≤ ((d : ℝ) / R ^ 2) * (‖y‖ ^ 2 * p y) := fun y hy ↦ by
      rw [hAc, mem_ofPred_eq] at hy
      have hl1_sq : R ^ 2 ≤ (d : ℝ) * ‖y‖ ^ 2 := by
        calc R ^ 2 ≤ y.l1Norm ^ 2 := sq_le_sq₀ hR.le y.l1Norm_nonneg |>.mpr hy.le
          _ ≤ (Real.sqrt d * ‖y‖) ^ 2 :=
              sq_le_sq₀ y.l1Norm_nonneg (by positivity) |>.mpr
                (by simpa using y.l1Norm_le_sqrt_card_mul_norm)
          _ = (d : ℝ) * ‖y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h1 : 1 ≤ ((d : ℝ) / R ^ 2) * ‖y‖ ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (pow_pos hR 2)]; exact hl1_sq
      calc p y = 1 * p y := (one_mul _).symm
        _ ≤ (((d : ℝ) / R ^ 2) * ‖y‖ ^ 2) * p y := mul_le_mul_of_nonneg_right h1 (hp_nn y)
        _ = ((d : ℝ) / R ^ 2) * (‖y‖ ^ 2 * p y) := by ring
    calc ∫ y in Aᶜ, p y
        ≤ ∫ y in Aᶜ, ((d : ℝ) / R ^ 2) * (‖y‖ ^ 2 * p y) :=
          setIntegral_mono_on hp_int.integrableOn (hp2.const_mul _).integrableOn hA.compl hpt
      _ = ((d : ℝ) / R ^ 2) * ∫ y in Aᶜ, ‖y‖ ^ 2 * p y := integral_const_mul _ _
      _ ≤ ((d : ℝ) / R ^ 2) * ∫ y, ‖y‖ ^ 2 * p y := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hp2
            (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hp_nn y))) (by positivity)
      _ = (d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / R ^ 2 := by ring
  have hvol_lt : volume A < ∞ := by
    rw [show A = {y : EuclideanSpace ℝ (Fin d) | y.l1Norm ≤ R} from rfl,
      volume_l1Norm_le hd hR.le]
    exact ENNReal.ofReal_lt_top
  have hball_diff : ∫ y in A, (p y - q y) ≤ 2 * R ^ d * B₁ := by
    calc ∫ y in A, (p y - q y)
        ≤ ∫ _y in A, B₁ := setIntegral_mono_on (hp_int.sub hq_int).integrableOn
            (integrableOn_const hvol_lt.ne) hA fun y _ ↦ (le_abs_self _).trans (hpq y)
      _ = volume.real A * B₁ := by simp [smul_eq_mul]
      _ ≤ (2 * R ^ d) * B₁ := mul_le_mul_of_nonneg_right (volume_real_l1Norm_le hd hR.le) hB₁
      _ = 2 * R ^ d * B₁ := by ring
  have hsplit_p : (∫ y in A, p y) + (∫ y in Aᶜ, p y) = 1 :=
    (integral_add_compl hA hp_int).trans hp_one
  have hsplit_q : (∫ y in A, q y) + (∫ y in Aᶜ, q y) = 1 :=
    (integral_add_compl hA hq_int).trans hq_one
  have hsub_int : ∫ y in A, (p y - q y) = (∫ y in A, p y) - (∫ y in A, q y) :=
    integral_sub hp_int.integrableOn hq_int.integrableOn
  rw [← hAc]
  exact ⟨hp_tail, by linarith [hp_tail, hball_diff, hsplit_p, hsplit_q, hsub_int]⟩

/-- **Pointwise p.d.f.-to-$L^1$ stability**: for probability densities `p, q` (`0 < d`) with
`Integrable (fun y ↦ ‖y‖ ^ 2 * p y)` and `∀ y, |p y - q y| ≤ B₁` (`0 ≤ B₁`),
`∫ y, |p y - q y| ≤ pdfToL1Bound d (∫ y, ‖y‖ ^ 2 * p y) B₁`. -/
theorem lintegral_abs_pdf_sub_le {d : ℕ} (hd : 0 < d) {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hp_one : ∫ y, p y = 1) (hq_one : ∫ y, q y = 1)
    (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hpq : ∀ y, |p y - q y| ≤ B₁) :
    ∫ y, |p y - q y| ≤ pdfToL1Bound d (∫ y, ‖y‖ ^ 2 * p y) B₁ := by
  have hadiff : Integrable (fun y ↦ |p y - q y|) := (hp_int.sub hq_int).abs
  rcases eq_or_lt_of_le hB₁ with rfl | hB_pos
  · have hzero : ∀ y, |p y - q y| = 0 := fun y ↦ le_antisymm (hpq y) (abs_nonneg _)
    simp [hzero, pdfToL1Bound_zero]
  · let T₂ : ℝ := B₁ ^ (-(1 : ℝ) / ((d : ℝ) + 3))
    have hT₂ : 0 < T₂ := Real.rpow_pos_of_pos hB_pos _
    let A : Set (EuclideanSpace ℝ (Fin d)) := {y | y.l1Norm ≤ T₂}
    have hA : MeasurableSet A :=
      measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
    have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin d) | T₂ < y.l1Norm} := by ext y; simp [A]
    have hvol_lt : volume A < ∞ := by
      rw [show A = {y : EuclideanSpace ℝ (Fin d) | y.l1Norm ≤ T₂} from rfl,
        volume_l1Norm_le hd hT₂.le]
      exact ENNReal.ofReal_lt_top
    have hball : ∫ y in A, |p y - q y| ≤ 2 * T₂ ^ d * B₁ := by
      calc ∫ y in A, |p y - q y|
          ≤ ∫ _y in A, B₁ := setIntegral_mono_on hadiff.integrableOn
              (integrableOn_const hvol_lt.ne) hA fun y _ ↦ hpq y
        _ = volume.real A * B₁ := by simp [smul_eq_mul]
        _ ≤ (2 * T₂ ^ d) * B₁ := mul_le_mul_of_nonneg_right (volume_real_l1Norm_le hd hT₂.le) hB₁
        _ = 2 * T₂ ^ d * B₁ := by ring
    obtain ⟨hp_tail, hq_tail⟩ := setIntegral_compl_l1Norm_le hd hp_nn hp_int hq_int hp_one hq_one
      hp2 hB₁ hpq hT₂
    rw [← hAc] at hp_tail hq_tail
    have hcompl : ∫ y in Aᶜ, |p y - q y| ≤
        2 * ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2) + 2 * T₂ ^ d * B₁ := by
      have htri : ∫ y in Aᶜ, |p y - q y| ≤ ∫ y in Aᶜ, (p y + q y) := by
        refine setIntegral_mono_on hadiff.integrableOn (hp_int.add hq_int).integrableOn hA.compl
          fun y _ ↦ ?_
        calc |p y - q y| ≤ |p y| + |q y| := by simpa using abs_sub_le (p y) 0 (q y)
          _ = p y + q y := by rw [abs_of_nonneg (hp_nn y), abs_of_nonneg (hq_nn y)]
      rw [integral_add hp_int.integrableOn hq_int.integrableOn] at htri
      linarith
    have hpow1 : T₂ ^ d * B₁ = B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)) := by
      have h := rpow_neg_inv_add_three_mul hB_pos d (le_add_right le_rfl)
      rw [Nat.add_sub_cancel_left] at h; simpa [T₂] using h
    have hpow2 : (T₂ ^ 2)⁻¹ = B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) :=
      rpow_neg_inv_add_three_sq_inv hB_pos
    calc ∫ y, |p y - q y|
        = (∫ y in A, |p y - q y|) + (∫ y in Aᶜ, |p y - q y|) :=
          (integral_add_compl hA hadiff).symm
      _ ≤ 2 * T₂ ^ d * B₁ + (2 * ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2) +
            2 * T₂ ^ d * B₁) := add_le_add hball hcompl
      _ = 4 * (T₂ ^ d * B₁) + 2 * (d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) * (T₂ ^ 2)⁻¹ := by ring
      _ = pdfToL1Bound d (∫ y, ‖y‖ ^ 2 * p y) B₁ := by
          simp only [pdfToL1Bound, hB_pos, ↓reduceIte, hpow1, hpow2]

/-- Quantitative second-moment upper bound from pointwise density difference `B₁`, second moment
`M₂` of `p`, and fourth moment `M₄` of `q`. -/
def pdfToCovBound (d : ℕ) (M₂ M₄ B₁ : ℝ) : ℝ :=
  if 0 < B₁ then
    2 * B₁ ^ ((1 : ℝ) / ((d : ℝ) + 3)) +
      Real.sqrt M₄ * Real.sqrt ((d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) +
        2 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)))
  else 0

/-- At `B₁ = 0`, `pdfToCovBound d M₂ M₄ 0 = 0`. -/
@[simp, grind =]
theorem pdfToCovBound_zero (d : ℕ) (M₂ M₄ : ℝ) : pdfToCovBound d M₂ M₄ 0 = 0 := by
  simp [pdfToCovBound]

/-- As `B₁ → 0⁺`, `pdfToCovBound d M₂ M₄ B₁ → 0`. -/
theorem tendsto_pdfToCovBound_nhdsGT_zero (d : ℕ) (M₂ M₄ : ℝ) :
    Tendsto (pdfToCovBound d M₂ M₄) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ B₁ in 𝓝[>] 0, pdfToCovBound d M₂ M₄ B₁ =
      2 * B₁ ^ ((1 : ℝ) / ((d : ℝ) + 3)) +
        Real.sqrt M₄ * Real.sqrt ((d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) +
          2 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3))) := by
    filter_upwards [self_mem_nhdsWithin] with B₁ hB₁
    simp [pdfToCovBound, Set.mem_Ioi.mp hB₁]
  rw [tendsto_congr' hev]
  have hrpow : ∀ (k : ℝ), 0 < k →
      Tendsto (fun B₁ : ℝ ↦ B₁ ^ (k / ((d : ℝ) + 3))) (𝓝[>] 0) (𝓝 0) := fun k hk ↦
    (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [Real.zero_rpow (by positivity : k / ((d : ℝ) + 3) ≠ 0)])
  have h1 := hrpow 1 zero_lt_one
  have h2 := hrpow 2 zero_lt_two
  have h3 := hrpow 3 (by norm_num)
  have hrad : Tendsto (fun B₁ : ℝ ↦ Real.sqrt ((d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) +
      2 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)))) (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun B₁ : ℝ ↦ (d : ℝ) * M₂ * B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) +
        2 * B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h2.const_mul ((d : ℝ) * M₂)).add (h3.const_mul 2)
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa using (h1.const_mul 2).add (hrad.const_mul (Real.sqrt M₄))

private lemma setIntegral_compl_norm_sq_mul_le {d : ℕ} (hd : 0 < d)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hp_one : ∫ y, p y = 1) (hq_one : ∫ y, q y = 1)
    (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    (hq4 : Integrable (fun y ↦ ‖y‖ ^ 4 * q y))
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hpq : ∀ y, |p y - q y| ≤ B₁) {R : ℝ} (hR : 0 < R) :
    ∫ y in {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm}, ‖y‖ ^ 2 * q y ≤
      Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) *
        Real.sqrt ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / R ^ 2 + 2 * R ^ d * B₁) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | y.l1Norm ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
  have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm} := by ext y; simp [A]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2 * Real.sqrt (q y)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Aᶜ.indicator (fun _ ↦ 1) y * Real.sqrt (q y)
  have hsqrt_aesm : AEStronglyMeasurable (fun y ↦ Real.sqrt (q y)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hq_int.aestronglyMeasurable
  have hf_mem : MemLp f (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq]
    · exact hq4.congr (ae_of_all _ fun y ↦ by
        dsimp [f]; rw [mul_pow, ← pow_mul, Real.sq_sqrt (hq_nn y)])
    · exact (continuous_norm.pow 2).aestronglyMeasurable.mul hsqrt_aesm
  have hg_mem : MemLp g (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq]
    · have hind : Integrable (fun y ↦ Aᶜ.indicator (fun _ ↦ 1) y * q y) :=
        (hq_int.indicator hA.compl).congr (ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Aᶜ <;> simp [hy])
      exact hind.congr (ae_of_all _ fun y ↦ by
        dsimp [g]; rw [mul_pow, Real.sq_sqrt (hq_nn y)]; by_cases hy : y ∈ Aᶜ <;> simp [hy])
    · exact (aestronglyMeasurable_const.indicator hA.compl).mul hsqrt_aesm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (ae_of_all _ fun y ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (Real.sqrt_nonneg _)) hf_mem hg_mem
  have hlhs : ∫ y, f y * g y = ∫ y in Aᶜ, ‖y‖ ^ 2 * q y := by
    rw [← integral_indicator hA.compl]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [f, g]; by_cases hy : y ∈ Aᶜ
    · simp only [indicator_of_mem hy, one_mul]; rw [mul_assoc, Real.mul_self_sqrt (hq_nn y)]
    · simp [indicator_of_notMem hy]
  have hf_sq : (∫ y, f y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) := by
    rw [← Real.sqrt_eq_rpow]; congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp [f]; rw [Real.rpow_two, mul_pow, ← pow_mul, Real.sq_sqrt (hq_nn y)])
  have hg_sq : (∫ y, g y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ y in Aᶜ, q y) := by
    rw [← Real.sqrt_eq_rpow]; congr 1; rw [← integral_indicator hA.compl]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp [g]; rw [Real.rpow_two]; by_cases hy : y ∈ Aᶜ <;> simp [hy, Real.sq_sqrt (hq_nn y)])
  have hq_tail := (setIntegral_compl_l1Norm_le hd hp_nn hp_int hq_int hp_one hq_one hp2 hB₁
    hpq hR).2
  rw [← hAc] at hq_tail
  have hcs' : ∫ y in Aᶜ, ‖y‖ ^ 2 * q y ≤
      Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) * Real.sqrt (∫ y in Aᶜ, q y) := by
    simpa only [← hlhs, ← hf_sq, ← hg_sq] using hcs
  rw [← hAc]
  exact hcs'.trans (by gcongr)

/-- **Pointwise p.d.f.-to-second-moment stability**: for probability densities `p, q` (`0 < d`)
where `p` has finite second moment and `q` has finite second and fourth moments, if
`∀ y, |p y - q y| ≤ B₁` (`0 ≤ B₁`), then for every direction `x`,
`∫ y, ⟪x, y⟫ ^ 2 * q y ≤ ∫ y, ⟪x, y⟫ ^ 2 * p y + pdfToCovBound d M₂ M₄ B₁ * ‖x‖ ^ 2`. -/
theorem integral_inner_sq_mul_pdf_le {d : ℕ} (hd : 0 < d) {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hp_one : ∫ y, p y = 1) (hq_one : ∫ y, q y = 1)
    (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    (hq2 : Integrable (fun y ↦ ‖y‖ ^ 2 * q y))
    (hq4 : Integrable (fun y ↦ ‖y‖ ^ 4 * q y))
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hpq : ∀ y, |p y - q y| ≤ B₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪x, y⟫ ^ 2 * q y ≤
      (∫ y, ⟪x, y⟫ ^ 2 * p y) +
        pdfToCovBound d (∫ y, ‖y‖ ^ 2 * p y) (∫ y, ‖y‖ ^ 4 * q y) B₁ * ‖x‖ ^ 2 := by
  have hint_xp : Integrable (fun y ↦ ⟪x, y⟫ ^ 2 * p y) :=
    (hp2.const_mul (‖x‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_nn y))]
      exact (mul_le_mul_of_nonneg_right (inner_sq_le_norm_sq_mul_sq x y)
        (hp_nn y)).trans_eq (by ring))
  have hint_xq : Integrable (fun y ↦ ⟪x, y⟫ ^ 2 * q y) :=
    (hq2.const_mul (‖x‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn y))]
      exact (mul_le_mul_of_nonneg_right (inner_sq_le_norm_sq_mul_sq x y)
        (hq_nn y)).trans_eq (by ring))
  rcases eq_or_lt_of_le hB₁ with rfl | hB_pos
  · have hqp : q = p := funext fun y ↦ by
      linarith [abs_eq_zero.mp (le_antisymm (hpq y) (abs_nonneg _))]
    simp [hqp, pdfToCovBound_zero]
  · let T₂ : ℝ := B₁ ^ (-(1 : ℝ) / ((d : ℝ) + 3))
    have hT₂ : 0 < T₂ := Real.rpow_pos_of_pos hB_pos _
    let A : Set (EuclideanSpace ℝ (Fin d)) := {y | y.l1Norm ≤ T₂}
    have hA : MeasurableSet A :=
      measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
    have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin d) | T₂ < y.l1Norm} := by ext y; simp [A]
    have hvol_lt : volume A < ∞ := by
      rw [show A = {y : EuclideanSpace ℝ (Fin d) | y.l1Norm ≤ T₂} from rfl,
        volume_l1Norm_le hd hT₂.le]
      exact ENNReal.ofReal_lt_top
    have hdiff_split : (∫ y, ⟪x, y⟫ ^ 2 * q y) - ∫ y, ⟪x, y⟫ ^ 2 * p y =
        (∫ y in A, (q y - p y) * ⟪x, y⟫ ^ 2) + (∫ y in Aᶜ, (q y - p y) * ⟪x, y⟫ ^ 2) := by
      have h1 : (∫ y, ⟪x, y⟫ ^ 2 * q y) - ∫ y, ⟪x, y⟫ ^ 2 * p y =
          ∫ y, (q y - p y) * ⟪x, y⟫ ^ 2 := by
        rw [← integral_sub hint_xq hint_xp]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp; ring)
      have hint_qp : Integrable (fun y ↦ (q y - p y) * ⟪x, y⟫ ^ 2) :=
        (hint_xq.sub hint_xp).congr (ae_of_all _ fun y ↦ by dsimp; ring)
      rw [h1, integral_add_compl hA hint_qp]
    have hball_le : ∫ y in A, (q y - p y) * ⟪x, y⟫ ^ 2 ≤ (2 * T₂ ^ (d + 2) * B₁) * ‖x‖ ^ 2 := by
      have hpt : ∀ y ∈ A, (q y - p y) * ⟪x, y⟫ ^ 2 ≤ B₁ * T₂ ^ 2 * ‖x‖ ^ 2 := fun y hy ↦ by
        rw [mem_ofPred_eq] at hy
        have hyn : ‖y‖ ^ 2 ≤ T₂ ^ 2 :=
          sq_le_sq₀ (norm_nonneg y) hT₂.le |>.mpr (y.norm_le_l1Norm.trans hy)
        have hcs : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * T₂ ^ 2 :=
          (inner_sq_le_norm_sq_mul_sq x y).trans (mul_le_mul_of_nonneg_left hyn (sq_nonneg _))
        have hdiff : q y - p y ≤ B₁ := by
          have := le_abs_self (q y - p y); rw [abs_sub_comm] at this; exact this.trans (hpq y)
        exact (mul_le_mul hdiff hcs (sq_nonneg _) hB₁).trans_eq (by ring)
      have hint_diff : IntegrableOn (fun y ↦ (q y - p y) * ⟪x, y⟫ ^ 2) A :=
        (hint_xq.sub hint_xp).integrableOn.congr_fun (fun y _ ↦ by dsimp; ring) hA
      calc ∫ y in A, (q y - p y) * ⟪x, y⟫ ^ 2
          ≤ ∫ _y in A, B₁ * T₂ ^ 2 * ‖x‖ ^ 2 :=
            setIntegral_mono_on hint_diff (integrableOn_const hvol_lt.ne) hA hpt
        _ = volume.real A * (B₁ * T₂ ^ 2 * ‖x‖ ^ 2) := by simp [smul_eq_mul]
        _ ≤ (2 * T₂ ^ d) * (B₁ * T₂ ^ 2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (volume_real_l1Norm_le hd hT₂.le) (by positivity)
        _ = (2 * T₂ ^ (d + 2) * B₁) * ‖x‖ ^ 2 := by rw [pow_add]; ring
    have hcompl_le : ∫ y in Aᶜ, (q y - p y) * ⟪x, y⟫ ^ 2 ≤
        (Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) *
          Real.sqrt ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2 + 2 * T₂ ^ d * B₁)) * ‖x‖ ^ 2 := by
      have hpt : ∀ y ∈ Aᶜ, (q y - p y) * ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * (‖y‖ ^ 2 * q y) := fun y _ ↦
        (mul_le_mul_of_nonneg_right (by linarith [hp_nn y]) (sq_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (inner_sq_le_norm_sq_mul_sq x y) (hq_nn y)).trans_eq
            (by ring))
      have hint_diff : IntegrableOn (fun y ↦ (q y - p y) * ⟪x, y⟫ ^ 2) Aᶜ :=
        (hint_xq.sub hint_xp).integrableOn.congr_fun (fun y _ ↦ by dsimp; ring) hA.compl
      have htail := setIntegral_compl_norm_sq_mul_le hd hp_nn hq_nn hp_int hq_int hp_one hq_one
        hp2 hq4 hB₁ hpq hT₂
      calc ∫ y in Aᶜ, (q y - p y) * ⟪x, y⟫ ^ 2
          ≤ ∫ y in Aᶜ, ‖x‖ ^ 2 * (‖y‖ ^ 2 * q y) :=
            setIntegral_mono_on hint_diff (hq2.const_mul _).integrableOn hA.compl hpt
        _ = ‖x‖ ^ 2 * ∫ y in Aᶜ, ‖y‖ ^ 2 * q y := integral_const_mul _ _
        _ ≤ ‖x‖ ^ 2 * (Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) *
              Real.sqrt ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2 + 2 * T₂ ^ d * B₁)) := by
            rw [← hAc] at htail; exact mul_le_mul_of_nonneg_left htail (sq_nonneg _)
        _ = _ := by ring
    have hpow_d2 : T₂ ^ (d + 2) * B₁ = B₁ ^ ((1 : ℝ) / ((d : ℝ) + 3)) := by
      have h := rpow_neg_inv_add_three_mul hB_pos (d + 2) (Nat.le_succ (d + 2))
      have hsub : ((d + 3 - (d + 2) : ℕ) : ℝ) = 1 := by
        rw [show d + 3 = (d + 2) + 1 from rfl, Nat.add_sub_cancel_left]; norm_num
      simpa [T₂, hsub] using h
    have hpow_d : T₂ ^ d * B₁ = B₁ ^ ((3 : ℝ) / ((d : ℝ) + 3)) := by
      have h := rpow_neg_inv_add_three_mul hB_pos d (le_add_right le_rfl)
      rw [Nat.add_sub_cancel_left] at h; simpa [T₂] using h
    have hpow_2 : (T₂ ^ 2)⁻¹ = B₁ ^ ((2 : ℝ) / ((d : ℝ) + 3)) :=
      rpow_neg_inv_add_three_sq_inv hB_pos
    have hcov_eq : 2 * T₂ ^ (d + 2) * B₁ +
        Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) *
          Real.sqrt ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2 + 2 * T₂ ^ d * B₁) =
        pdfToCovBound d (∫ y, ‖y‖ ^ 2 * p y) (∫ y, ‖y‖ ^ 4 * q y) B₁ := by
      rw [div_eq_mul_inv, hpow_2, mul_assoc 2 (T₂ ^ (d + 2)) B₁, hpow_d2,
        mul_assoc 2 (T₂ ^ d) B₁, hpow_d]
      simp [pdfToCovBound, hB_pos]
    calc ∫ y, ⟪x, y⟫ ^ 2 * q y
        = (∫ y, ⟪x, y⟫ ^ 2 * p y) + ((∫ y, ⟪x, y⟫ ^ 2 * q y) - ∫ y, ⟪x, y⟫ ^ 2 * p y) := by ring
      _ ≤ (∫ y, ⟪x, y⟫ ^ 2 * p y) +
            ((2 * T₂ ^ (d + 2) * B₁) * ‖x‖ ^ 2 + (Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) *
              Real.sqrt ((d : ℝ) * (∫ y, ‖y‖ ^ 2 * p y) / T₂ ^ 2 +
                2 * T₂ ^ d * B₁)) * ‖x‖ ^ 2) := by
          rw [hdiff_split]; exact add_le_add_right (add_le_add hball_le hcompl_le) _
      _ = (∫ y, ⟪x, y⟫ ^ 2 * p y) +
            pdfToCovBound d (∫ y, ‖y‖ ^ 2 * p y) (∫ y, ‖y‖ ^ 4 * q y) B₁ * ‖x‖ ^ 2 := by
          rw [← add_mul, hcov_eq]

/-! ### 6. Uniform Gaussian-bootstrap second-moment bound -/

/-- Explicit positive pointwise-error threshold depending only on `(d, M₂)` below which any
Gaussian density `q = multivariateGaussianPDFReal m Q` within `B₁` of `p` satisfies
`∫ y, ‖y‖ ^ 2 * q y ≤ 2 * M₂ + 1`. -/
def gaussianBootstrapThreshold (d : ℕ) (M₂ : ℝ) : ℝ :=
  let R := Real.sqrt (24 * (d : ℝ) ^ 2 * (M₂ + 1))
  min (1 / (48 * (d : ℝ) * R ^ d)) (1 / (4 * R ^ (d + 2)))

/-- Positivity of `gaussianBootstrapThreshold d M₂` for `0 < d` and `0 ≤ M₂`. -/
theorem gaussianBootstrapThreshold_pos {d : ℕ} (hd : 0 < d) {M₂ : ℝ} (hM₂ : 0 ≤ M₂) :
    0 < gaussianBootstrapThreshold d M₂ := by
  dsimp [gaussianBootstrapThreshold]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR_pos : 0 < Real.sqrt (24 * (d : ℝ) ^ 2 * (M₂ + 1)) := by positivity
  exact lt_min (by positivity) (by positivity)

/-- Uniform Gaussian-bootstrap bound on the second-moment stability constant, independent of
`(Q, m)`. -/
def pdfToGaussianCovBound (d : ℕ) (M₂ B₁ : ℝ) : ℝ :=
  pdfToCovBound d M₂ (3 * (d : ℝ) * (2 * M₂ + 1) ^ 2) B₁

/-- At `B₁ = 0`, `pdfToGaussianCovBound d M₂ 0 = 0`. -/
@[simp, grind =]
theorem pdfToGaussianCovBound_zero (d : ℕ) (M₂ : ℝ) : pdfToGaussianCovBound d M₂ 0 = 0 := by
  exact pdfToCovBound_zero d M₂ (3 * (d : ℝ) * (2 * M₂ + 1) ^ 2)

/-- As `B₁ → 0⁺`, `pdfToGaussianCovBound d M₂ B₁ → 0`. -/
theorem tendsto_pdfToGaussianCovBound_nhdsGT_zero (d : ℕ) (M₂ : ℝ) :
    Tendsto (pdfToGaussianCovBound d M₂) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_pdfToCovBound_nhdsGT_zero d M₂ (3 * (d : ℝ) * (2 * M₂ + 1) ^ 2)

private lemma integrable_norm_pow_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y‖ ^ k * multivariateGaussianPDFReal m Q y) := by
  have hmem := (IsGaussian.memLp_id (multivariateGaussian m Q) k (by simp)).integrable_norm_pow'
  rw [multivariateGaussian_eq_withDensity hQ m, multivariateGaussianPDF_def,
    integrable_withDensity_ofReal_iff (measurable_multivariateGaussianPDFReal m Q).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m Q))] at hmem
  exact hmem.congr (ae_of_all _ fun y ↦ by simp [mul_comm])

private lemma gaussian_pdf_integrable_and_integral_one {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    Integrable (multivariateGaussianPDFReal m Q) ∧
      ∫ y, multivariateGaussianPDFReal m Q y = 1 := by
  have hwith : multivariateGaussian m Q =
      volume.withDensity (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal m Q y)) := by
    rw [multivariateGaussian_eq_withDensity hQ m, multivariateGaussianPDF_def]
  have hq_nn : ∀ y, 0 ≤ multivariateGaussianPDFReal m Q y := multivariateGaussianPDFReal_nonneg m Q
  have hq_int : Integrable (multivariateGaussianPDFReal m Q) :=
    integrable_of_eq_withDensity hwith (measurable_multivariateGaussianPDFReal m Q).aemeasurable
      (ae_of_all _ hq_nn)
  have h1 := withDensity_apply (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal m Q y))
    MeasurableSet.univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  rw [Measure.restrict_univ, ← hwith, measure_univ,
    ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn), ← ENNReal.ofReal_one] at h1
  exact ⟨hq_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hq_nn) zero_le_one).mp h1.symm⟩

private lemma integral_norm_pow_four_multivariateGaussianPDFReal_le {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 4 * multivariateGaussianPDFReal m Q y ≤
      3 * (d : ℝ) *
        (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * multivariateGaussianPDFReal m Q y) ^ 2 := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian m Q
  have hwith : ν =
      volume.withDensity (fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal m Q y)) := by
    dsimp [ν]; rw [multivariateGaussian_eq_withDensity hQ m, multivariateGaussianPDF_def]
  have hmeas_q : AEMeasurable (multivariateGaussianPDFReal m Q) volume :=
    (measurable_multivariateGaussianPDFReal m Q).aemeasurable
  have hnn_q : 0 ≤ᵐ[volume] multivariateGaussianPDFReal m Q :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg m Q)
  have heq2 : ∫ y, ‖y‖ ^ 2 * multivariateGaussianPDFReal m Q y = ∫ y, ‖y‖ ^ 2 ∂ν := by
    rw [hwith, integral_withDensity_ofReal hmeas_q hnn_q]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
  have heq4 : ∫ y, ‖y‖ ^ 4 * multivariateGaussianPDFReal m Q y = ∫ y, ‖y‖ ^ 4 ∂ν := by
    rw [hwith, integral_withDensity_ofReal hmeas_q hnn_q]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
  rw [heq2, heq4]
  have hcoord_mem : ∀ (k : ℕ) (i : Fin d),
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i) ^ k) ν := fun k i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hQ.posSemidef (i := i)
    have hi : Integrable (fun u : ℝ ↦ u ^ k) (gaussianReal (m i) (Q i i).toNNReal) :=
      ((memLp_id_gaussianReal' (μ := m i) (v := (Q i i).toNNReal) k
        (by simp)).integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ fun u ↦ by simp)
    exact (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hcoord4 : ∀ i : Fin d, ∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 4 ∂ν ≤
      3 * (∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 2 ∂ν) ^ 2 := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hQ.posSemidef (i := i)
    let v : ℝ≥0 := (Q i i).toNNReal
    have hi2 : ∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 2 ∂ν = (v : ℝ) + (m i) ^ 2 := by
      rw [← integral_sq_gaussianReal (m i) v, ← hmp.map_eq,
        integral_map (by fun_prop) (by fun_prop)]
    have hi4 : ∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 4 ∂ν =
        ∫ u : ℝ, u ^ 4 ∂gaussianReal (m i) v := by
      rw [← hmp.map_eq, integral_map (by fun_prop) (by fun_prop)]
    have hm1 : ∫ u : ℝ, (u - m i) ∂gaussianReal (m i) v = 0 := by
      simpa [centralMoment] using centralMoment_id_two_mul_add_one_gaussianReal (m i) v 0
    have hm3 : ∫ u : ℝ, (u - m i) ^ 3 ∂gaussianReal (m i) v = 0 := by
      simpa [centralMoment] using centralMoment_id_two_mul_add_one_gaussianReal (m i) v 1
    have hm2 : ∫ u : ℝ, (u - m i) ^ 2 ∂gaussianReal (m i) v = (v : ℝ) := by
      simpa using integral_sub_pow_two_mul_gaussianReal (m i) v 1
    have hm4 : ∫ u : ℝ, (u - m i) ^ 4 ∂gaussianReal (m i) v = 3 * (v : ℝ) ^ 2 :=
      integral_sub_pow_four_gaussianReal (m i) v
    have hi_pow : ∀ k : ℕ, Integrable (fun u : ℝ ↦ (u - m i) ^ k) (gaussianReal (m i) v) :=
      fun k ↦ (((memLp_id_gaussianReal' (μ := m i) (v := v) k (by simp)).sub
        (memLp_const (m i))).integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ fun u ↦ by simp)
    have h4_eq : ∫ u : ℝ, u ^ 4 ∂gaussianReal (m i) v =
        3 * (v : ℝ) ^ 2 + 6 * (m i) ^ 2 * (v : ℝ) + (m i) ^ 4 := by
      have hpoly : ∀ u : ℝ, u ^ 4 = (u - m i) ^ 4 + (4 * m i * (u - m i) ^ 3 +
          (6 * (m i) ^ 2 * (u - m i) ^ 2 + (4 * (m i) ^ 3 * (u - m i) + (m i) ^ 4))) :=
        fun u ↦ by ring
      have h_int3 : Integrable (fun u ↦ 4 * m i * (u - m i) ^ 3) (gaussianReal (m i) v) :=
        (hi_pow 3).const_mul _
      have h_int2 : Integrable (fun u ↦ 6 * (m i) ^ 2 * (u - m i) ^ 2) (gaussianReal (m i) v) :=
        (hi_pow 2).const_mul _
      have h_int1 : Integrable (fun u ↦ 4 * (m i) ^ 3 * (u - m i)) (gaussianReal (m i) v) :=
        ((hi_pow 1).const_mul (4 * (m i) ^ 3)).congr (ae_of_all _ fun u ↦ by simp)
      have h_eq : ∫ u : ℝ, u ^ 4 ∂gaussianReal (m i) v =
          (∫ u : ℝ, (u - m i) ^ 4 ∂gaussianReal (m i) v) +
            ((∫ u : ℝ, 4 * m i * (u - m i) ^ 3 ∂gaussianReal (m i) v) +
              ((∫ u : ℝ, 6 * (m i) ^ 2 * (u - m i) ^ 2 ∂gaussianReal (m i) v) +
                ((∫ u : ℝ, 4 * (m i) ^ 3 * (u - m i) ∂gaussianReal (m i) v) +
                  ∫ _u : ℝ, (m i) ^ 4 ∂gaussianReal (m i) v))) := by
        calc ∫ u, u ^ 4 ∂gaussianReal (m i) v
            = ∫ u, (u - m i) ^ 4 + (4 * m i * (u - m i) ^ 3 +
                (6 * (m i) ^ 2 * (u - m i) ^ 2 + (4 * (m i) ^ 3 * (u - m i) + (m i) ^ 4)))
                ∂gaussianReal (m i) v := integral_congr_ae (ae_of_all _ hpoly)
          _ = _ := by
              rw [integral_add (f := fun u ↦ (u - m i) ^ 4)
                  (g := fun u ↦ 4 * m i * (u - m i) ^ 3 +
                    (6 * (m i) ^ 2 * (u - m i) ^ 2 + (4 * (m i) ^ 3 * (u - m i) + (m i) ^ 4)))
                  (hi_pow 4) (h_int3.add (h_int2.add (h_int1.add (integrable_const _)))),
                integral_add (f := fun u ↦ 4 * m i * (u - m i) ^ 3)
                  (g := fun u ↦ 6 * (m i) ^ 2 * (u - m i) ^ 2 +
                    (4 * (m i) ^ 3 * (u - m i) + (m i) ^ 4))
                  h_int3 (h_int2.add (h_int1.add (integrable_const _))),
                integral_add (f := fun u ↦ 6 * (m i) ^ 2 * (u - m i) ^ 2)
                  (g := fun u ↦ 4 * (m i) ^ 3 * (u - m i) + (m i) ^ 4)
                  h_int2 (h_int1.add (integrable_const _)),
                integral_add (f := fun u ↦ 4 * (m i) ^ 3 * (u - m i))
                  (g := fun _ ↦ (m i) ^ 4) h_int1 (integrable_const _)]
      rw [h_eq, integral_const_mul, integral_const_mul, integral_const_mul,
        hm4, hm3, hm2, hm1, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [hi4, h4_eq, hi2]
    nlinarith [sq_nonneg (m i), v.coe_nonneg]
  have hsum2 : ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂ν =
      ∑ i : Fin d, ∫ y : EuclideanSpace ℝ (Fin d), (y i) ^ 2 ∂ν := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum Finset.univ fun i _ ↦ hcoord_mem 2 i
  have hpt4 : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, (y i) ^ 4 := by
    intro y
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.real_norm_sq_eq]
    calc (∑ i : Fin d, y.ofLp i ^ 2) ^ 2
        ≤ (d : ℝ) * ∑ i : Fin d, (y.ofLp i ^ 2) ^ 2 := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
              (f := fun i ↦ y.ofLp i ^ 2)
      _ = (d : ℝ) * ∑ i : Fin d, y.ofLp i ^ 4 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint4 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 4) ν := by
    simpa using (IsGaussian.memLp_id ν 4 (by simp)).integrable_norm_pow'
  calc ∫ y, ‖y‖ ^ 4 ∂ν
      ≤ ∫ y, (d : ℝ) * ∑ i : Fin d, (y i) ^ 4 ∂ν :=
        integral_mono hint4
          ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord_mem 4 i).const_mul _) hpt4
    _ = (d : ℝ) * ∑ i : Fin d, ∫ y, (y i) ^ 4 ∂ν := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_mem 4 i]
    _ ≤ (d : ℝ) * ∑ i : Fin d, 3 * (∫ y, (y i) ^ 2 ∂ν) ^ 2 := by gcongr with i; exact hcoord4 i
    _ = 3 * (d : ℝ) * ∑ i : Fin d, (∫ y, (y i) ^ 2 ∂ν) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 3 * (d : ℝ) * (∑ i : Fin d, ∫ y, (y i) ^ 2 ∂ν) ^ 2 := by
        gcongr
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    _ = 3 * (d : ℝ) * (∫ y, ‖y‖ ^ 2 ∂ν) ^ 2 := by rw [← hsum2]

/-- **Gaussian second-moment bootstrap**: if `p` is a probability density with finite second
moment `M₂ = ∫ y, ‖y‖ ^ 2 * p y`, `Q.PosDef`, and `|p y - multivariateGaussianPDFReal m Q y| ≤ B₁`
with `0 ≤ B₁ ≤ gaussianBootstrapThreshold d M₂`, then
`∫ y, ‖y‖ ^ 2 * multivariateGaussianPDFReal m Q y ≤ 2 * M₂ + 1`. -/
theorem gaussian_secondMoment_bootstrap {d : ℕ} (hd : 0 < d) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ y, 0 ≤ p y) (hp_int : Integrable p) (hp_one : ∫ y, p y = 1)
    (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB₁_le : B₁ ≤ gaussianBootstrapThreshold d (∫ y, ‖y‖ ^ 2 * p y))
    (hpq : ∀ y, |p y - multivariateGaussianPDFReal m Q y| ≤ B₁) :
    ∫ y, ‖y‖ ^ 2 * multivariateGaussianPDFReal m Q y ≤ 2 * (∫ y, ‖y‖ ^ 2 * p y) + 1 := by
  let q := multivariateGaussianPDFReal m Q
  let M₂ := ∫ y, ‖y‖ ^ 2 * p y
  let S₂ := ∫ y, ‖y‖ ^ 2 * q y
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp_nn y)
  have hq_nn : ∀ y, 0 ≤ q y := multivariateGaussianPDFReal_nonneg m Q
  have hS₂_nn : 0 ≤ S₂ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hq_nn y)
  obtain ⟨hq_int, hq_one⟩ := gaussian_pdf_integrable_and_integral_one m hQ
  have hq2 := integrable_norm_pow_multivariateGaussianPDFReal m hQ 2
  have hq4 := integrable_norm_pow_multivariateGaussianPDFReal m hQ 4
  let R : ℝ := Real.sqrt (24 * (d : ℝ) ^ 2 * (M₂ + 1))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = 24 * (d : ℝ) ^ 2 * (M₂ + 1) := Real.sq_sqrt (by positivity)
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | y.l1Norm ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le EuclideanSpace.continuous_l1Norm.measurable measurable_const
  have hAc : Aᶜ = {y : EuclideanSpace ℝ (Fin d) | R < y.l1Norm} := by ext y; simp [A]
  have hvol_lt : volume A < ∞ := by
    rw [show A = {y : EuclideanSpace ℝ (Fin d) | y.l1Norm ≤ R} from rfl,
      volume_l1Norm_le hd hR_pos.le]
    exact ENNReal.ofReal_lt_top
  have hsplit : S₂ = (∫ y in A, ‖y‖ ^ 2 * q y) + (∫ y in Aᶜ, ‖y‖ ^ 2 * q y) :=
    (integral_add_compl hA hq2).symm
  have hball : ∫ y in A, ‖y‖ ^ 2 * q y ≤ M₂ + 2 * R ^ (d + 2) * B₁ := by
    have hpt : ∀ y ∈ A, ‖y‖ ^ 2 * q y ≤ ‖y‖ ^ 2 * p y + R ^ 2 * B₁ := fun y hy ↦ by
      rw [mem_ofPred_eq] at hy
      have hyn : ‖y‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq₀ (norm_nonneg y) hR_pos.le |>.mpr (y.norm_le_l1Norm.trans hy)
      have hdiff : q y - p y ≤ B₁ := by
        have := le_abs_self (q y - p y); rw [abs_sub_comm] at this; exact this.trans (hpq y)
      calc ‖y‖ ^ 2 * q y = ‖y‖ ^ 2 * p y + ‖y‖ ^ 2 * (q y - p y) := by ring
        _ ≤ ‖y‖ ^ 2 * p y + R ^ 2 * B₁ := by
            linarith [mul_le_mul_of_nonneg_left hdiff (sq_nonneg ‖y‖),
              mul_le_mul_of_nonneg_right hyn hB₁]
    calc ∫ y in A, ‖y‖ ^ 2 * q y
        ≤ ∫ y in A, (‖y‖ ^ 2 * p y + R ^ 2 * B₁) :=
          setIntegral_mono_on hq2.integrableOn
            (hp2.integrableOn.add (integrableOn_const hvol_lt.ne)) hA hpt
      _ = (∫ y in A, ‖y‖ ^ 2 * p y) + volume.real A * (R ^ 2 * B₁) := by
          rw [integral_add hp2.integrableOn (integrableOn_const hvol_lt.ne)]; simp [smul_eq_mul]
      _ ≤ M₂ + (2 * R ^ d) * (R ^ 2 * B₁) := add_le_add
          (setIntegral_le_integral hp2 (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hp_nn y)))
          (mul_le_mul_of_nonneg_right (volume_real_l1Norm_le hd hR_pos.le) (by positivity))
      _ = M₂ + 2 * R ^ (d + 2) * B₁ := by rw [pow_add]; ring
  have hcompl : ∫ y in Aᶜ, ‖y‖ ^ 2 * q y ≤
      S₂ * Real.sqrt (3 * (d : ℝ) * ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁)) := by
    have htail := setIntegral_compl_norm_sq_mul_le hd hp_nn hq_nn hp_int hq_int hp_one hq_one
      hp2 hq4 hB₁ hpq hR_pos
    have h4_bd : Real.sqrt (∫ y, ‖y‖ ^ 4 * q y) ≤ Real.sqrt (3 * (d : ℝ)) * S₂ := by
      calc Real.sqrt (∫ y, ‖y‖ ^ 4 * q y)
          ≤ Real.sqrt (3 * (d : ℝ) * S₂ ^ 2) :=
            Real.sqrt_le_sqrt (integral_norm_pow_four_multivariateGaussianPDFReal_le m hQ)
        _ = Real.sqrt (3 * (d : ℝ)) * S₂ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS₂_nn]
    rw [← hAc] at htail
    calc ∫ y in Aᶜ, ‖y‖ ^ 2 * q y
        ≤ (Real.sqrt (3 * (d : ℝ)) * S₂) *
            Real.sqrt ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁) :=
          htail.trans (mul_le_mul_of_nonneg_right h4_bd (Real.sqrt_nonneg _))
      _ = S₂ * (Real.sqrt (3 * (d : ℝ)) *
            Real.sqrt ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁)) := by ring
      _ = S₂ * Real.sqrt (3 * (d : ℝ) * ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁)) := by
          rw [← Real.sqrt_mul (by positivity)]
  have hB₁_1 : B₁ ≤ 1 / (48 * (d : ℝ) * R ^ d) := hB₁_le.trans (min_le_left _ _)
  have hB₁_2 : B₁ ≤ 1 / (4 * R ^ (d + 2)) := hB₁_le.trans (min_le_right _ _)
  have hterm1 : 3 * (d : ℝ) * ((d : ℝ) * M₂ / R ^ 2) ≤ 8⁻¹ := by
    rw [hR_sq]
    have hM_lt : M₂ ≤ M₂ + 1 := by linarith
    calc 3 * (d : ℝ) * ((d : ℝ) * M₂ / (24 * (d : ℝ) ^ 2 * (M₂ + 1)))
        = M₂ / (8 * (M₂ + 1)) := by field_simp; ring
      _ ≤ (M₂ + 1) / (8 * (M₂ + 1)) := by gcongr
      _ = 8⁻¹ := by field_simp
  have hterm2 : 3 * (d : ℝ) * (2 * R ^ d * B₁) ≤ 8⁻¹ := by
    have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
    calc 3 * (d : ℝ) * (2 * R ^ d * B₁)
        ≤ 3 * (d : ℝ) * (2 * R ^ d * (1 / (48 * (d : ℝ) * R ^ d))) := by gcongr
      _ = 8⁻¹ := by field_simp; ring
  have hsqrt_le : Real.sqrt (3 * (d : ℝ) * ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁)) ≤ 2⁻¹ := by
    calc Real.sqrt (3 * (d : ℝ) * ((d : ℝ) * M₂ / R ^ 2 + 2 * R ^ d * B₁))
        ≤ Real.sqrt (4⁻¹) := Real.sqrt_le_sqrt (by linarith)
      _ = 2⁻¹ := by
          rw [Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hball_bd : 2 * R ^ (d + 2) * B₁ ≤ 2⁻¹ := by
    have hRd2_pos : 0 < R ^ (d + 2) := pow_pos hR_pos (d + 2)
    calc 2 * R ^ (d + 2) * B₁
        ≤ 2 * R ^ (d + 2) * (1 / (4 * R ^ (d + 2))) := by gcongr
      _ = 2⁻¹ := by field_simp; ring
  have hcompl_bd : ∫ y in Aᶜ, ‖y‖ ^ 2 * q y ≤ 2⁻¹ * S₂ :=
    hcompl.trans ((mul_le_mul_of_nonneg_left hsqrt_le hS₂_nn).trans_eq (mul_comm _ _))
  linarith [hsplit, hball, hball_bd, hcompl_bd]

/-- **Uniform Gaussian-bootstrap second-moment bound**: for `0 < d`, a probability density `p`
with finite second moment `M₂ = ∫ y, ‖y‖ ^ 2 * p y`, and any positive-definite Gaussian density
`q = multivariateGaussianPDFReal m Q` satisfying `|p y - q y| ≤ B₁` with
`0 ≤ B₁ ≤ gaussianBootstrapThreshold d M₂`,
`∀ x, ∫ y, ⟪x, y⟫ ^ 2 * q y ≤ ∫ y, ⟪x, y⟫ ^ 2 * p y + pdfToGaussianCovBound d M₂ B₁ * ‖x‖ ^ 2`,
where `pdfToGaussianCovBound d M₂ B₁` is independent of `(m, Q)` and tends to `0` as `B₁ → 0⁺`.
-/
theorem gaussian_secondMoment_bound_of_pointwise {d : ℕ} (hd : 0 < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ y, 0 ≤ p y) (hp_int : Integrable p)
    (hp_one : ∫ y, p y = 1) (hp2 : Integrable (fun y ↦ ‖y‖ ^ 2 * p y))
    (m : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB₁_le : B₁ ≤ gaussianBootstrapThreshold d (∫ y, ‖y‖ ^ 2 * p y))
    (hpq : ∀ y, |p y - multivariateGaussianPDFReal m Q y| ≤ B₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪x, y⟫ ^ 2 * multivariateGaussianPDFReal m Q y ≤
      (∫ y, ⟪x, y⟫ ^ 2 * p y) + pdfToGaussianCovBound d (∫ y, ‖y‖ ^ 2 * p y) B₁ * ‖x‖ ^ 2 := by
  let q := multivariateGaussianPDFReal m Q
  have hq_nn : ∀ y, 0 ≤ q y := multivariateGaussianPDFReal_nonneg m Q
  obtain ⟨hq_int, hq_one⟩ := gaussian_pdf_integrable_and_integral_one m hQ
  have hq2 := integrable_norm_pow_multivariateGaussianPDFReal m hQ 2
  have hq4 := integrable_norm_pow_multivariateGaussianPDFReal m hQ 4
  have hcov := integral_inner_sq_mul_pdf_le hd hp_nn hq_nn hp_int hq_int hp_one hq_one hp2 hq2 hq4
    hB₁ hpq x
  have hboot := gaussian_secondMoment_bootstrap hd hp_nn hp_int hp_one hp2 m hQ hB₁ hB₁_le hpq
  have h4_le : ∫ y, ‖y‖ ^ 4 * q y ≤ 3 * (d : ℝ) * (2 * (∫ y, ‖y‖ ^ 2 * p y) + 1) ^ 2 := by
    refine (integral_norm_pow_four_multivariateGaussianPDFReal_le m hQ).trans ?_
    have hS₂_nn : 0 ≤ ∫ y, ‖y‖ ^ 2 * q y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hq_nn y)
    gcongr
  have hbd_le : pdfToCovBound d (∫ y, ‖y‖ ^ 2 * p y) (∫ y, ‖y‖ ^ 4 * q y) B₁ ≤
      pdfToGaussianCovBound d (∫ y, ‖y‖ ^ 2 * p y) B₁ := by
    rcases eq_or_lt_of_le hB₁ with rfl | hB_pos
    · simp
    · simp only [pdfToGaussianCovBound, pdfToCovBound, hB_pos, ↓reduceIte]
      gcongr
  linarith [hcov, mul_le_mul_of_nonneg_right hbd_le (sq_nonneg ‖x‖)]

end PointwisePdfToMoment

end PaperLib.ProbabilityTheory

end
