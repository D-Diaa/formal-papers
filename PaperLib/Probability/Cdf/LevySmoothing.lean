module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import PaperLib.Probability.Cdf.LevyDistance
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zolotarev Smoothing Inequality and Cauchy-Transform Lévy Distance Bound

This module develops Zolotarev's convolution smoothing inequality for the Lévy distance
`ProbabilityTheory.levyDist`, compares `levyDist` against the Kolmogorov–Smirnov distance
`ProbabilityTheory.kolmogorovSmirnovDist`, connects the imaginary part of the Cauchy transform
`PaperLib.ProbabilityTheory.cauchyTransform` to the Lebesgue density and cumulative distribution
function of the Cauchy-smoothed measure `ProbabilityTheory.cauchySmoothedMeasure`, and derives
the quantitative Cauchy-transform upper bound for `levyDist`.

## Main declarations

* `ProbabilityTheory.cdf_sub_sub_one_sub_cdf_le_cdf_conv`,
  `ProbabilityTheory.cdf_conv_le_cdf_add_add_cdf_neg`: two-sided tail bounds for the cumulative
  distribution function of an additive convolution `μ ∗ γ`.
* `ProbabilityTheory.levyDist_le_conv_add`: Zolotarev's smoothing inequality
  `levyDist μ ν ≤ levyDist (μ ∗ γ) (ν ∗ γ) + max (2 * δ) (1 - cdf γ δ + cdf γ (-δ))`.
* `ProbabilityTheory.levyDist_le_of_forall_abs_cdf_sub_le`,
  `ProbabilityTheory.levyDist_le_kolmogorovSmirnovDist`,
  `ProbabilityTheory.levyDist_le_kolmogorov`: upper bounds on `levyDist` via the Kolmogorov
  supremum distance.
* `ProbabilityTheory.one_sub_cdf_cauchyMeasure_le`,
  `ProbabilityTheory.cdf_cauchyMeasure_neg_le`: `ε / (π δ)` tail bounds for centered Cauchy laws.
* `ProbabilityTheory.cauchySmoothedMeasure`: the Cauchy-smoothed measure
  `μ ∗ cauchyMeasure 0 ε.toNNReal`, with `IsProbabilityMeasure`, Dirac/Cauchy evaluations, and
  Lebesgue density representation `ProbabilityTheory.cauchySmoothedMeasure_eq_withDensity`.
* `ProbabilityTheory.neg_im_cauchyTransform_div_pi_nonneg`,
  `ProbabilityTheory.integrable_neg_im_cauchyTransform_div_pi`,
  `ProbabilityTheory.integral_neg_im_cauchyTransform_div_pi`,
  `ProbabilityTheory.setIntegral_Iic_neg_im_cauchyTransform_div_pi`: nonnegativity,
  integrability, unit mass, and left half-line integral evaluation of
  `t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi`.
* `ProbabilityTheory.levyDist_le_add_integral_cauchyTransform`: quantitative Cauchy-transform
  smoothing bound
  `levyDist μ ν ≤ 2 * √(ε / Real.pi) + (1 / Real.pi) * ∫ t, ‖Im G_μ(t + i ε) - Im G_ν(t + i ε)‖`.
-/

public section

noncomputable section

open MeasureTheory Set Complex
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Convolution CDF bounds and Zolotarev's smoothing inequality -/

private lemma integrable_cdf_sub (μ γ : Measure ℝ) [IsFiniteMeasure γ] (t : ℝ) :
    Integrable (fun y : ℝ ↦ cdf μ (t - y)) γ := by
  have hm : Measurable (fun y : ℝ ↦ cdf μ (t - y)) :=
    (monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ (t - y))]
  exact cdf_le_one μ (t - y)

/-- Lower tail bound for the cumulative distribution function of an additive convolution:
`cdf μ (t - δ) - (1 - cdf γ δ) ≤ cdf (μ ∗ γ) t`. -/
theorem cdf_sub_sub_one_sub_cdf_le_cdf_conv (μ γ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] (t δ : ℝ) :
    cdf μ (t - δ) - (1 - cdf γ δ) ≤ cdf (μ ∗ γ) t := by
  rw [Measure.conv_comm μ γ, Measure.cdf_conv γ μ t]
  have hint_lhs : Integrable (fun y : ℝ ↦ cdf μ (t - δ) * (Iic δ).indicator (1 : ℝ → ℝ) y) γ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _
  have hle :
      ∫ y, cdf μ (t - δ) * (Iic δ).indicator (1 : ℝ → ℝ) y ∂γ ≤ ∫ y, cdf μ (t - y) ∂γ := by
    refine integral_mono hint_lhs (integrable_cdf_sub μ γ t) fun y ↦ ?_
    by_cases hy : y ≤ δ
    · have hmem : y ∈ Iic δ := hy
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact monotone_cdf μ (by linarith)
    · have hnot : y ∉ Iic δ := hy
      rw [indicator_of_notMem hnot, mul_zero]
      exact cdf_nonneg μ (t - y)
  have hval :
      ∫ y, cdf μ (t - δ) * (Iic δ).indicator (1 : ℝ → ℝ) y ∂γ = cdf μ (t - δ) * cdf γ δ := by
    rw [integral_const_mul, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  rw [hval] at hle
  have hprod : cdf μ (t - δ) - (1 - cdf γ δ) ≤ cdf μ (t - δ) * cdf γ δ := by
    nlinarith [cdf_le_one μ (t - δ), cdf_le_one γ δ]
  exact hprod.trans hle

/-- Upper tail bound for the cumulative distribution function of an additive convolution:
`cdf (μ ∗ γ) t ≤ cdf μ (t + δ) + cdf γ (-δ)`. -/
theorem cdf_conv_le_cdf_add_add_cdf_neg (μ γ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] (t δ : ℝ) :
    cdf (μ ∗ γ) t ≤ cdf μ (t + δ) + cdf γ (-δ) := by
  rw [Measure.conv_comm μ γ, Measure.cdf_conv γ μ t]
  have hint_rhs :
      Integrable (fun y : ℝ ↦ cdf μ (t + δ) + (Iic (-δ)).indicator (1 : ℝ → ℝ) y) γ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
  have hle :
      ∫ y, cdf μ (t - y) ∂γ ≤ ∫ y, (cdf μ (t + δ) + (Iic (-δ)).indicator (1 : ℝ → ℝ) y) ∂γ := by
    refine integral_mono (integrable_cdf_sub μ γ t) hint_rhs fun y ↦ ?_
    by_cases hy : y ≤ -δ
    · have hmem : y ∈ Iic (-δ) := hy
      rw [indicator_of_mem hmem, Pi.one_apply]
      linarith [cdf_nonneg μ (t + δ), cdf_le_one μ (t - y)]
    · have hnot : y ∉ Iic (-δ) := hy
      rw [indicator_of_notMem hnot, add_zero]
      exact monotone_cdf μ (by linarith [not_le.1 hy])
  have hadd :
      ∫ y, (cdf μ (t + δ) + (Iic (-δ)).indicator (1 : ℝ → ℝ) y) ∂γ =
        (∫ _y, cdf μ (t + δ) ∂γ) + ∫ y, (Iic (-δ)).indicator (1 : ℝ → ℝ) y ∂γ :=
    integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
  have hval :
      ∫ y, (cdf μ (t + δ) + (Iic (-δ)).indicator (1 : ℝ → ℝ) y) ∂γ =
        cdf μ (t + δ) + cdf γ (-δ) := by
    rw [hadd, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  exact hle.trans_eq hval

/-- **Zolotarev's smoothing inequality for the Lévy distance.**
For Borel probability measures `μ`, `ν`, and `γ` on `ℝ` and any `δ > 0`,
`levyDist μ ν ≤ levyDist (μ ∗ γ) (ν ∗ γ) + max (2 * δ) (1 - cdf γ δ + cdf γ (-δ))`. -/
theorem levyDist_le_conv_add (μ ν γ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    {δ : ℝ} (hδ : 0 < δ) :
    levyDist μ ν ≤ levyDist (μ ∗ γ) (ν ∗ γ) + max (2 * δ) (1 - cdf γ δ + cdf γ (-δ)) := by
  set ε : ℝ := levyDist (μ ∗ γ) (ν ∗ γ)
  set K : ℝ := 1 - cdf γ δ + cdf γ (-δ)
  set η : ℝ := ε + max (2 * δ) K
  have hε_nn : 0 ≤ ε := levyDist_nonneg (μ ∗ γ) (ν ∗ γ)
  have hη_pos : 0 < η := by
    have h2δ : 0 < 2 * δ := by positivity
    exact add_pos_of_nonneg_of_pos hε_nn (lt_of_lt_of_le h2δ (le_max_left (2 * δ) K))
  have h_upper (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
      (hd : levyDist (α ∗ γ) (β ∗ γ) = ε) (x : ℝ) :
      cdf β x ≤ cdf α (x + η) + η := by
    have h1 : cdf β x - (1 - cdf γ δ) ≤ cdf (β ∗ γ) (x + δ) := by
      have h := cdf_sub_sub_one_sub_cdf_le_cdf_conv β γ (x + δ) δ
      rwa [add_sub_cancel_right] at h
    have h2 : cdf (β ∗ γ) (x + δ) ≤ cdf (α ∗ γ) (x + δ + ε) + ε := by
      have h := (forall_cdf_levyDist (α ∗ γ) (β ∗ γ) (x + δ)).2
      rwa [hd] at h
    have h3 : cdf (α ∗ γ) (x + δ + ε) ≤ cdf α (x + δ + ε + δ) + cdf γ (-δ) :=
      cdf_conv_le_cdf_add_add_cdf_neg α γ (x + δ + ε) δ
    have h4 : cdf α (x + δ + ε + δ) ≤ cdf α (x + η) := by
      refine monotone_cdf α ?_
      have hmax : 2 * δ ≤ max (2 * δ) K := le_max_left (2 * δ) K
      dsimp only [η]
      linarith
    have hK_le : K ≤ max (2 * δ) K := le_max_right (2 * δ) K
    dsimp only [η, K] at hK_le ⊢
    linarith
  refine levyDist_le_of_forall_cdf hη_pos fun x ↦ ⟨?_, h_upper μ ν rfl x⟩
  have h := h_upper ν μ (levyDist_symm (ν ∗ γ) (μ ∗ γ)) (x - η)
  rw [sub_add_cancel] at h
  linarith

/-! ### Kolmogorov distance comparison and Cauchy tail bounds -/

/-- Uniform `cdf` discrepancy bounds the Lévy distance: if `|cdf μ x - cdf ν x| ≤ C` for all
`x : ℝ`, then `levyDist μ ν ≤ C`. -/
theorem levyDist_le_of_forall_abs_cdf_sub_le {μ ν : Measure ℝ} {C : ℝ}
    (h : ∀ x : ℝ, |cdf μ x - cdf ν x| ≤ C) :
    levyDist μ ν ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine levyDist_le_of_forall_cdf_nonneg hC fun x ↦ ?_
  have hx := abs_sub_le_iff.1 (h x)
  have h1 : cdf μ (x - C) ≤ cdf μ x := monotone_cdf μ (by linarith)
  have h2 : cdf μ x ≤ cdf μ (x + C) := monotone_cdf μ (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The Lévy distance is bounded above by the Kolmogorov–Smirnov uniform distance
`kolmogorovSmirnovDist μ ν`. -/
theorem levyDist_le_kolmogorovSmirnovDist (μ ν : Measure ℝ) :
    levyDist μ ν ≤ kolmogorovSmirnovDist μ ν :=
  levyDist_le_of_forall_abs_cdf_sub_le (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν)

/-- The Lévy distance is bounded above by the supremum `sSup { |cdf μ x - cdf ν x| | x : ℝ }`. -/
theorem levyDist_le_kolmogorov (μ ν : Measure ℝ) :
    levyDist μ ν ≤ sSup { |cdf μ x - cdf ν x| | x : ℝ } := by
  have hset : { |cdf μ x - cdf ν x| | x : ℝ } = Set.range (fun x : ℝ ↦ |cdf μ x - cdf ν x|) := rfl
  rw [hset, ← kolmogorovSmirnovDist_def]
  exact levyDist_le_kolmogorovSmirnovDist μ ν

/-- Symmetry of the centered nondegenerate Cauchy CDF:
`cdf (cauchyMeasure 0 γ) (-x) = 1 - cdf (cauchyMeasure 0 γ) x` for `γ ≠ 0`. -/
theorem cdf_cauchyMeasure_neg_eq_one_sub {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    cdf (cauchyMeasure 0 γ) (-x) = 1 - cdf (cauchyMeasure 0 γ) x := by
  rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ (-x),
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ x]
  simp only [sub_zero, neg_div, Real.arctan_neg]
  ring

/-- Upper-tail estimate for the centered Cauchy law of positive scale `ε`:
`1 - cdf (cauchyMeasure 0 ⟨ε, hε.le⟩) δ ≤ ε / (Real.pi * δ)` for `0 < δ`. -/
theorem one_sub_cdf_cauchyMeasure_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 - cdf (cauchyMeasure 0 ⟨ε, hε.le⟩) δ ≤ ε / (Real.pi * δ) := by
  let γ : ℝ≥0 := ⟨ε, hε.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.1 hε.ne'
  change 1 - cdf (cauchyMeasure 0 γ) δ ≤ ε / (Real.pi * δ)
  rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ δ, sub_zero]
  have hinv : Real.pi / 2 - Real.arctan (δ / ε) = Real.arctan (ε / δ) := by
    rw [← Real.arctan_inv_of_pos (div_pos hδ hε), inv_div]
  have hsub :
      1 - (1 / 2 + Real.arctan (δ / ε) / Real.pi) =
        (Real.pi / 2 - Real.arctan (δ / ε)) / Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  change 1 - (1 / 2 + Real.arctan (δ / ε) / Real.pi) ≤ ε / (Real.pi * δ)
  rw [hsub, hinv]
  have harc : Real.arctan (ε / δ) ≤ ε / δ := Real.arctan_le_self (div_pos hε hδ).le
  calc Real.arctan (ε / δ) / Real.pi
      ≤ (ε / δ) / Real.pi := by gcongr
    _ = ε / (Real.pi * δ) := by ring

/-- Lower-tail estimate for the centered Cauchy law of positive scale `ε`:
`cdf (cauchyMeasure 0 ⟨ε, hε.le⟩) (-δ) ≤ ε / (Real.pi * δ)` for `0 < δ`. -/
theorem cdf_cauchyMeasure_neg_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    cdf (cauchyMeasure 0 ⟨ε, hε.le⟩) (-δ) ≤ ε / (Real.pi * δ) := by
  let γ : ℝ≥0 := ⟨ε, hε.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.1 hε.ne'
  change cdf (cauchyMeasure 0 γ) (-δ) ≤ ε / (Real.pi * δ)
  rw [cdf_cauchyMeasure_neg_eq_one_sub hγ δ]
  exact one_sub_cdf_cauchyMeasure_le hε hδ

/-! ### Cauchy-smoothed measure, density, and Stieltjes–Cauchy integral formula -/

/-- The Cauchy-smoothed measure `μ ∗ cauchyMeasure 0 ε.toNNReal` of a Borel measure `μ` on `ℝ` at
bandwidth `ε : ℝ` (reducing to `μ ∗ Measure.dirac 0 = μ` when `ε ≤ 0` and `μ` is s-finite). -/
def cauchySmoothedMeasure (μ : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  μ ∗ cauchyMeasure 0 ε.toNNReal

/-- Definitional unfolding of `ProbabilityTheory.cauchySmoothedMeasure`. -/
theorem cauchySmoothedMeasure_def (μ : Measure ℝ) (ε : ℝ) :
    cauchySmoothedMeasure μ ε = μ ∗ cauchyMeasure 0 ε.toNNReal := by
  rw [cauchySmoothedMeasure]

/-- At nonnegative bandwidth `ε ≥ 0`, `cauchySmoothedMeasure μ ε = μ ∗ cauchyMeasure 0 ⟨ε, hε⟩`. -/
theorem cauchySmoothedMeasure_eq_conv (μ : Measure ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    cauchySmoothedMeasure μ ε = μ ∗ cauchyMeasure 0 ⟨ε, hε⟩ := by
  rw [cauchySmoothedMeasure_def, Real.toNNReal_of_nonneg hε]
  rfl

/-- At nonpositive bandwidth `ε ≤ 0`, Cauchy smoothing reduces to the original s-finite measure. -/
@[simp]
theorem cauchySmoothedMeasure_nonpos (μ : Measure ℝ) [SFinite μ] {ε : ℝ} (hε : ε ≤ 0) :
    cauchySmoothedMeasure μ ε = μ := by
  simp [cauchySmoothedMeasure_def, Real.toNNReal_of_nonpos hε]

/-- Convolution with a Cauchy law preserves probability measures. -/
instance isProbabilityMeasure_cauchySmoothedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ε : ℝ) :
    IsProbabilityMeasure (cauchySmoothedMeasure μ ε) := by
  rw [cauchySmoothedMeasure_def]
  infer_instance

/-- Smoothing a Dirac point mass at `a` yields the Cauchy law centered at `a`. -/
@[simp]
theorem cauchySmoothedMeasure_dirac (a ε : ℝ) :
    cauchySmoothedMeasure (Measure.dirac a) ε = cauchyMeasure a ε.toNNReal := by
  rw [cauchySmoothedMeasure_def, Measure.dirac_conv]
  have hfun : (fun y : ℝ ↦ a + y) = (· + a) := by ext y; ring
  rw [hfun, TauCeti.Probability.cauchyMeasure_map_add_const 0 a ε.toNNReal, zero_add]

/-- Smoothing a Cauchy law adds its scale parameters. -/
@[simp]
theorem cauchySmoothedMeasure_cauchyMeasure (x₀ : ℝ) (γ : ℝ≥0) (ε : ℝ) :
    cauchySmoothedMeasure (cauchyMeasure x₀ γ) ε = cauchyMeasure x₀ (γ + ε.toNNReal) := by
  rw [cauchySmoothedMeasure_def, TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure, add_zero]

/-- Pointwise density identity expressing `-(cauchyTransform μ (t + ε * I)).im / Real.pi` as
the `μ`-expectation of the shifted Cauchy density `cauchyPDFReal x ⟨ε, hε⟩ t`. -/
theorem neg_im_cauchyTransform_div_pi_eq_integral_cauchyPDFReal (μ : Measure ℝ)
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi =
      ∫ x, cauchyPDFReal x ⟨ε, hε⟩ t ∂μ := by
  rw [im_cauchyTransform, neg_neg, ← integral_div]
  congr 1
  ext x
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  rw [cauchyPDFReal_def x (⟨ε, hε⟩ : ℝ≥0) t]
  change (ε / ((x - t) ^ 2 + ε ^ 2)) / Real.pi = Real.pi⁻¹ * ε * ((t - x) ^ 2 + ε ^ 2)⁻¹
  have hsq : (t - x) ^ 2 = (x - t) ^ 2 := by ring
  rw [hsq]
  ring

/-- Nonnegativity of `t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi` for `ε ≥ 0`. -/
theorem neg_im_cauchyTransform_div_pi_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 ≤ -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi := by
  rw [neg_im_cauchyTransform_div_pi_eq_integral_cauchyPDFReal μ hε t]
  refine integral_nonneg fun x ↦ ?_
  rw [cauchyPDFReal_def x (⟨ε, hε⟩ : ℝ≥0) t]
  change 0 ≤ Real.pi⁻¹ * ε * ((t - x) ^ 2 + ε ^ 2)⁻¹
  positivity

private lemma integrable_uncurry_cauchyPDFReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ : ℝ≥0} (hγ : γ ≠ 0) :
    Integrable (Function.uncurry fun x t : ℝ ↦ cauchyPDFReal x γ t)
      (μ.prod volume) := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  have hcont : Continuous (Function.uncurry fun x t : ℝ ↦ cauchyPDFReal x γ t) := by
    have hfun :
        (Function.uncurry fun x t : ℝ ↦ cauchyPDFReal x γ t) =
          fun p : ℝ × ℝ ↦ Real.pi⁻¹ * (γ : ℝ) * ((p.2 - p.1) ^ 2 + (γ : ℝ) ^ 2)⁻¹ := by
      ext p
      exact cauchyPDFReal_def p.1 γ p.2
    rw [hfun]
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun p ↦ by positivity)
  rw [integrable_prod_iff hcont.stronglyMeasurable.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ integrable_cauchyPDFReal x, ?_⟩
  have hnorm :
      (fun x : ℝ ↦ ∫ t : ℝ, ‖Function.uncurry (fun x t : ℝ ↦ cauchyPDFReal x γ t) (x, t)‖) =
        fun _ : ℝ ↦ (1 : ℝ) := by
    ext x
    have hnn :
        (fun t : ℝ ↦ ‖Function.uncurry (fun x t : ℝ ↦ cauchyPDFReal x γ t) (x, t)‖) =
          fun t : ℝ ↦ cauchyPDFReal x γ t := by
      ext t
      change ‖cauchyPDFReal x γ t‖ = cauchyPDFReal x γ t
      rw [Real.norm_eq_abs, abs_of_nonneg (cauchyPDF_pos x hγ t).le]
    rw [hnn, integral_cauchyPDFReal_eq_one x hγ]
  rw [hnorm]
  exact integrable_const (1 : ℝ)

/-- Integrability of `t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi` with respect to Lebesgue
measure on `ℝ` for every finite measure `μ` and `ε > 0`. -/
theorem integrable_neg_im_cauchyTransform_div_pi (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : ℝ ↦ -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi)
      volume := by
  let γ : ℝ≥0 := ⟨ε, hε.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.1 hε.ne'
  have hint := (integrable_uncurry_cauchyPDFReal μ hγ).integral_prod_right
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  exact (neg_im_cauchyTransform_div_pi_eq_integral_cauchyPDFReal μ hε.le t).symm

/-- Total mass of `t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi` for any finite measure `μ`
and `ε > 0`, equal to `μ.real Set.univ`. -/
theorem integral_neg_im_cauchyTransform_div_pi_of_isFiniteMeasure (μ : Measure ℝ)
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi = μ.real Set.univ := by
  let γ : ℝ≥0 := ⟨ε, hε.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.1 hε.ne'
  have hswap := integral_integral_swap (integrable_uncurry_cauchyPDFReal μ hγ)
  calc ∫ t : ℝ, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi
      = ∫ t : ℝ, ∫ x, cauchyPDFReal x γ t ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        exact neg_im_cauchyTransform_div_pi_eq_integral_cauchyPDFReal μ hε.le t
    _ = ∫ x, (∫ t : ℝ, cauchyPDFReal x γ t) ∂μ := hswap.symm
    _ = ∫ _x, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        exact integral_cauchyPDFReal_eq_one x hγ
    _ = μ.real Set.univ := by simp

/-- For every Borel probability measure `μ` on `ℝ` and `ε > 0`, the Cauchy-smoothed density
`t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi` integrates to `1` over `ℝ`. -/
theorem integral_neg_im_cauchyTransform_div_pi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi = 1 := by
  simpa using integral_neg_im_cauchyTransform_div_pi_of_isFiniteMeasure μ hε

/-- Stieltjes–Cauchy integral formula for the smoothed cumulative distribution function:
integrating `t ↦ -(cauchyTransform μ (t + ε * I)).im / Real.pi` over `Set.Iic x` yields
`cdf (μ ∗ cauchyMeasure 0 ⟨ε, hε.le⟩) x`. -/
theorem setIntegral_Iic_neg_im_cauchyTransform_div_pi (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t in Set.Iic x, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi =
      cdf (μ ∗ cauchyMeasure 0 ⟨ε, hε.le⟩) x := by
  let γ : ℝ≥0 := ⟨ε, hε.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.1 hε.ne'
  have hprod_res :
      Integrable (Function.uncurry fun u t : ℝ ↦ cauchyPDFReal u γ t)
        (μ.prod (volume.restrict (Iic x))) := by
    have hprod := (integrable_uncurry_cauchyPDFReal μ hγ).integrableOn
      (s := Set.univ ×ˢ Set.Iic x)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hprod
    exact hprod
  have hswap := integral_integral_swap hprod_res
  calc ∫ t in Iic x, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi
      = ∫ t in Iic x, ∫ u, cauchyPDFReal u γ t ∂μ := by
        refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
        exact neg_im_cauchyTransform_div_pi_eq_integral_cauchyPDFReal μ hε.le t
    _ = ∫ u, (∫ t in Iic x, cauchyPDFReal u γ t) ∂μ := hswap.symm
    _ = ∫ u, cdf (cauchyMeasure 0 γ) (x - u) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [TauCeti.Probability.integral_Iic_cauchyPDFReal u hγ x,
          TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ (x - u), sub_zero]
    _ = cdf (μ ∗ cauchyMeasure 0 γ) x := (Measure.cdf_conv μ (cauchyMeasure 0 γ) x).symm

/-- Smoothed-measure formulation of the Stieltjes–Cauchy cumulative distribution identity. -/
theorem setIntegral_Iic_neg_im_cauchyTransform_div_pi_eq_cauchySmoothedMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t in Set.Iic x, -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi =
      cdf (cauchySmoothedMeasure μ ε) x := by
  rw [setIntegral_Iic_neg_im_cauchyTransform_div_pi μ hε x, cauchySmoothedMeasure_eq_conv μ hε.le]

/-- Explicit Lebesgue density representation of `cauchySmoothedMeasure μ ε` for `ε > 0`:
`cauchySmoothedMeasure μ ε` is Lebesgue measure with density
`t ↦ ENNReal.ofReal (-(cauchyTransform μ (t + ε * I)).im / Real.pi)`. -/
theorem cauchySmoothedMeasure_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    cauchySmoothedMeasure μ ε =
      volume.withDensity fun t : ℝ ↦
        ENNReal.ofReal (-(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi) := by
  set p : ℝ → ℝ := fun t ↦ -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi
  set ρ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (p t)
  have hp_nn (t : ℝ) : 0 ≤ p t := neg_im_cauchyTransform_div_pi_nonneg μ hε.le t
  have hp_int : Integrable p volume := integrable_neg_im_cauchyTransform_div_pi μ hε
  have hp_one : ∫ t : ℝ, p t = 1 := integral_neg_im_cauchyTransform_div_pi μ hε
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_one, ENNReal.ofReal_one]
  refine Measure.eq_of_cdf (cauchySmoothedMeasure μ ε) ρ ?_
  ext1 x
  have hρ_cdf : cdf ρ x = ∫ t in Set.Iic x, p t := by
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ hp_nn t)]
  rw [hρ_cdf]
  exact (setIntegral_Iic_neg_im_cauchyTransform_div_pi_eq_cauchySmoothedMeasure μ hε x).symm

/-! ### Quantitative Cauchy-transform bound for the Lévy distance -/

/-- For finite measures `μ, ν` on `ℝ` and `ε > 0`, the difference of imaginary parts
`t ↦ (cauchyTransform μ (t + ε * I)).im - (cauchyTransform ν (t + ε * I)).im` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_im_cauchyTransform_sub (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    Integrable
      (fun t : ℝ ↦
        (cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
          (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im)
      volume := by
  have hsub :=
    ((integrable_neg_im_cauchyTransform_div_pi μ hε).sub
      (integrable_neg_im_cauchyTransform_div_pi ν hε)).const_mul (-Real.pi)
  refine hsub.congr (ae_of_all _ fun t ↦ ?_)
  simp only [Pi.sub_apply]
  field_simp [Real.pi_ne_zero]
  ring

/-- Kolmogorov–Smirnov distance between Cauchy-smoothed probability measures is controlled by the
`L¹` distance of the imaginary parts of their Cauchy transforms at height `ε > 0`. -/
theorem kolmogorovSmirnovDist_cauchySmoothedMeasure_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    kolmogorovSmirnovDist (cauchySmoothedMeasure μ ε) (cauchySmoothedMeasure ν ε) ≤
      (1 / Real.pi) *
        ∫ t : ℝ,
          ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
            (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ := by
  have hpμ := integrable_neg_im_cauchyTransform_div_pi μ hε
  have hpν := integrable_neg_im_cauchyTransform_div_pi ν hε
  have hp_diff :
      Integrable
        (fun t : ℝ ↦
          -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
            (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi))
        volume :=
    hpμ.sub hpν
  have heq (t : ℝ) :
      ‖-(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
          (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi)‖ =
        (1 / Real.pi) *
          ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
            (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show -(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
          (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi) =
        (-(1 / Real.pi)) *
          ((cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
            (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im) by ring,
      abs_mul, abs_neg, abs_of_pos (one_div_pos.2 Real.pi_pos)]
  rw [kolmogorovSmirnovDist_le_iff]
  intro x
  rw [← setIntegral_Iic_neg_im_cauchyTransform_div_pi_eq_cauchySmoothedMeasure μ hε x,
    ← setIntegral_Iic_neg_im_cauchyTransform_div_pi_eq_cauchySmoothedMeasure ν hε x,
    ← integral_sub hpμ.integrableOn hpν.integrableOn, ← Real.norm_eq_abs]
  calc
    ‖∫ t in Set.Iic x,
        (-(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
          (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi))‖
        ≤ ∫ t in Set.Iic x,
            ‖-(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
              (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ,
            ‖-(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi -
              (-(cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im / Real.pi)‖ :=
          setIntegral_le_integral hp_diff.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ = (1 / Real.pi) *
          ∫ t : ℝ,
            ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
              (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ := by
          simp_rw [heq, integral_const_mul]

/-- **Quantitative Cauchy-transform upper bound for the Lévy distance.**
For any Borel probability measures `μ, ν` on `ℝ` and any smoothing height `ε > 0`,
`levyDist μ ν ≤ 2 * √(ε / Real.pi) + (1 / Real.pi) * ∫ t, ‖Im G_μ(t + i ε) - Im G_ν(t + i ε)‖`. -/
theorem levyDist_le_add_integral_cauchyTransform (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    levyDist μ ν ≤
      2 * √(ε / Real.pi) +
        (1 / Real.pi) *
          ∫ t : ℝ,
            ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
              (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ := by
  let γ : Measure ℝ := cauchyMeasure 0 (⟨ε, hε.le⟩ : ℝ≥0)
  have hγ_prob : IsProbabilityMeasure γ :=
    instIsProbabilityMeasure_cauchyMeasure 0 (⟨ε, hε.le⟩ : ℝ≥0)
  set δ : ℝ := √(ε / Real.pi)
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hε Real.pi_pos)
  have hsmooth := levyDist_le_conv_add μ ν γ hδ
  have hconv_eq :
      levyDist (μ ∗ γ) (ν ∗ γ) ≤
        (1 / Real.pi) *
          ∫ t : ℝ,
            ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
              (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ := by
    calc levyDist (μ ∗ γ) (ν ∗ γ)
        = levyDist (cauchySmoothedMeasure μ ε) (cauchySmoothedMeasure ν ε) := by
          rw [cauchySmoothedMeasure_eq_conv μ hε.le, cauchySmoothedMeasure_eq_conv ν hε.le]
      _ ≤ kolmogorovSmirnovDist (cauchySmoothedMeasure μ ε) (cauchySmoothedMeasure ν ε) :=
          levyDist_le_kolmogorovSmirnovDist _ _
      _ ≤ (1 / Real.pi) *
            ∫ t : ℝ,
              ‖(cauchyTransform μ ((t : ℂ) + (ε : ℂ) * I)).im -
                (cauchyTransform ν ((t : ℂ) + (ε : ℂ) * I)).im‖ :=
          kolmogorovSmirnovDist_cauchySmoothedMeasure_le μ ν hε
  have hε_eq : ε / (Real.pi * δ) = δ := by
    rw [div_eq_iff (mul_ne_zero Real.pi_ne_zero hδ.ne')]
    calc ε = Real.pi * (ε / Real.pi) := by field_simp [Real.pi_ne_zero]
      _ = Real.pi * (δ * δ) := by rw [Real.mul_self_sqrt (div_pos hε Real.pi_pos).le]
      _ = δ * (Real.pi * δ) := by ring
  have htail_pos : 1 - cdf γ δ ≤ δ := by
    simpa [γ, hε_eq] using one_sub_cdf_cauchyMeasure_le hε hδ
  have htail_neg : cdf γ (-δ) ≤ δ := by
    simpa [γ, hε_eq] using cdf_cauchyMeasure_neg_le hε hδ
  have hmax : max (2 * δ) (1 - cdf γ δ + cdf γ (-δ)) ≤ 2 * δ :=
    max_le le_rfl (by linarith)
  linarith

end ProbabilityTheory

end
