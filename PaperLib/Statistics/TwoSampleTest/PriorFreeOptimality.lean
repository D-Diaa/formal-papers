module

public import PaperLib.Statistics.TwoSampleTest.HsuDomination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Hsu--Scheffé and Banerjee Heteroscedastic Two-Sample Interval Estimators

This module defines the Hsu--Scheffé and Banerjee heteroscedastic two-sample confidence intervals
for the mean difference `ψ = μ₂ - μ₁`, defines `IsUniformlyValidTwoSampleMeanDiffInterval` for
level-`(1 - α)` uniform finite-sample validity across all heteroscedastic Gaussian parameters
`(μ₁, μ₂) ∈ ℝ²` and `σ₁, σ₂ > 0`, proves uniform validity of both intervals together with a
generalized nontriviality witness on arbitrary finite sample index types, and proves Banerjee's
(1960) strict expected-length domination theorem showing that the Hsu--Scheffé interval is
uniformly dominated in length whenever `|ι₁| ≠ |ι₂|`.

All declarations live in `namespace PaperLib.Statistics.TwoSampleTest` and are proved strictly
under standard Lean axioms.

## Main declarations

- `PaperLib.Statistics.TwoSampleTest.hsuScheffeLower`,
  `PaperLib.Statistics.TwoSampleTest.hsuScheffeUpper`: endpoints of the Hsu--Scheffé interval
  `(x̄₂ - x̄₁) ± t*_{α, min(|ι₁|-1, |ι₂|-1)} f(x₁, x₂)`, with `_apply`, `hsuScheffeLower_le_upper`,
  `hsuScheffeUpper_sub_lower`, `measurable_hsuScheffeLower`, and `measurable_hsuScheffeUpper`.
- `PaperLib.Statistics.TwoSampleTest.IsUniformlyValidTwoSampleMeanDiffInterval`,
  `PaperLib.Statistics.TwoSampleTest.isUniformlyValidTwoSampleMeanDiffInterval_iff`,
  `PaperLib.Statistics.TwoSampleTest.isUniformlyValidTwoSampleMeanDiffInterval_hsuScheffe`,
  `PaperLib.Statistics.TwoSampleTest.exists_not_isUniformlyValidTwoSampleMeanDiffInterval`:
  uniform level-`(1 - α)` validity for the heteroscedastic two-sample Gaussian model, validity of
  the Hsu--Scheffé interval, and a general nontriviality witness.
- `PaperLib.Statistics.TwoSampleTest.banerjeeHalfWidth`,
  `PaperLib.Statistics.TwoSampleTest.banerjeeLower`,
  `PaperLib.Statistics.TwoSampleTest.banerjeeUpper`,
  `PaperLib.Statistics.TwoSampleTest.isUniformlyValidTwoSampleMeanDiffInterval_banerjee`:
  Banerjee's (1960) heteroscedastic two-sample interval
  `(x̄₂ - x̄₁) ± √(t*²_{α, |ι₁|-1} s₁²/|ι₁| + t*²_{α, |ι₂|-1} s₂²/|ι₂|)` and its uniform
  finite-sample validity via concavity of the `χ²₁` cumulative distribution function.
- `PaperLib.Statistics.TwoSampleTest.banerjeeUpper_sub_lower_le_hsuScheffe`,
  `PaperLib.Statistics.TwoSampleTest.ae_banerjeeUpper_sub_lower_lt_hsuScheffe`,
  `PaperLib.Statistics.TwoSampleTest.integral_banerjee_length_lt_hsuScheffe`,
  `PaperLib.Statistics.TwoSampleTest.lintegral_banerjee_length_lt_hsuScheffe`,
  `PaperLib.Statistics.TwoSampleTest.exists_uniformlyValid_shorter_than_hsuScheffe`:
  strict pointwise almost-sure and expected-length domination of Banerjee's interval over the
  Hsu--Scheffé interval whenever `|ι₁| ≠ |ι₂|`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.Statistics.TwoSampleTest

/-! ### Hsu--Scheffé and Banerjee interval estimators and uniform validity -/

section IntervalEstimators

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Lower endpoint of the level-`(1 - α)` Hsu--Scheffé confidence interval for `ψ = μ₂ - μ₁` on
samples `(p.1, p.2) : (ι₁ → ℝ) × (ι₂ → ℝ)`:
`(sampleMean p.2 - sampleMean p.1) - t^*_{α, m} * heteroscedasticTwoSampleStdErr p.1 p.2`,
where `m = min (|ι₁| - 1) (|ι₂| - 1)`. -/
def hsuScheffeLower (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  (sampleMean p.2 - sampleMean p.1) -
    studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
      heteroscedasticTwoSampleStdErr p.1 p.2

/-- Pointwise evaluation of `PaperLib.Statistics.TwoSampleTest.hsuScheffeLower`. -/
@[simp, grind =]
theorem hsuScheffeLower_apply (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    hsuScheffeLower α p =
      (sampleMean p.2 - sampleMean p.1) -
        studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
          heteroscedasticTwoSampleStdErr p.1 p.2 := by
  rfl

/-- Upper endpoint of the level-`(1 - α)` Hsu--Scheffé confidence interval for `ψ = μ₂ - μ₁` on
samples `(p.1, p.2) : (ι₁ → ℝ) × (ι₂ → ℝ)`:
`(sampleMean p.2 - sampleMean p.1) + t^*_{α, m} * heteroscedasticTwoSampleStdErr p.1 p.2`,
where `m = min (|ι₁| - 1) (|ι₂| - 1)`. -/
def hsuScheffeUpper (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  (sampleMean p.2 - sampleMean p.1) +
    studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
      heteroscedasticTwoSampleStdErr p.1 p.2

/-- Pointwise evaluation of `PaperLib.Statistics.TwoSampleTest.hsuScheffeUpper`. -/
@[simp, grind =]
theorem hsuScheffeUpper_apply (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    hsuScheffeUpper α p =
      (sampleMean p.2 - sampleMean p.1) +
        studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
          heteroscedasticTwoSampleStdErr p.1 p.2 := by
  rfl

/-- Endpoint ordering `hsuScheffeLower α p ≤ hsuScheffeUpper α p` when `2 ≤ |ι₁|`, `2 ≤ |ι₂|`,
and `α ∈ (0, 1]`. -/
theorem hsuScheffeLower_le_upper (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    hsuScheffeLower α p ≤ hsuScheffeUpper α p := by
  have hν₁ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    linarith
  have hν₂ : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    linarith
  have hc : 0 ≤ studentTCritical α
      (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) :=
    studentTCritical_nonneg (lt_min hν₁ hν₂) hα
  have hprod : 0 ≤ studentTCritical α
      (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
      heteroscedasticTwoSampleStdErr p.1 p.2 :=
    mul_nonneg hc (heteroscedasticTwoSampleStdErr_nonneg p.1 p.2)
  rw [hsuScheffeLower_apply, hsuScheffeUpper_apply]
  linarith

/-- Length of the Hsu--Scheffé confidence interval. -/
theorem hsuScheffeUpper_sub_lower (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    hsuScheffeUpper α p - hsuScheffeLower α p =
      2 * (studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
        heteroscedasticTwoSampleStdErr p.1 p.2) := by
  rw [hsuScheffeUpper_apply, hsuScheffeLower_apply]
  ring

/-- Borel measurability of `PaperLib.Statistics.TwoSampleTest.hsuScheffeLower α`. -/
@[fun_prop]
theorem measurable_hsuScheffeLower (α : ℝ) :
    Measurable (hsuScheffeLower α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  change Measurable fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
    (sampleMean p.2 - sampleMean p.1) -
      studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
        heteroscedasticTwoSampleStdErr p.1 p.2
  exact ((hm₂.comp measurable_snd).sub (hm₁.comp measurable_fst)).sub
    (measurable_const.mul measurable_heteroscedasticTwoSampleStdErr)

/-- Borel measurability of `PaperLib.Statistics.TwoSampleTest.hsuScheffeUpper α`. -/
@[fun_prop]
theorem measurable_hsuScheffeUpper (α : ℝ) :
    Measurable (hsuScheffeUpper α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  change Measurable fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
    (sampleMean p.2 - sampleMean p.1) +
      studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
        heteroscedasticTwoSampleStdErr p.1 p.2
  exact ((hm₂.comp measurable_snd).sub (hm₁.comp measurable_fst)).add
    (measurable_const.mul measurable_heteroscedasticTwoSampleStdErr)

/-- Half-width of Banerjee's (1960) heteroscedastic two-sample confidence interval for
`ψ = μ₂ - μ₁`:
`√(t^*_{α, |ι₁| - 1} ^ 2 * (s₁ ^ 2 / |ι₁|) + t^*_{α, |ι₂| - 1} ^ 2 * (s₂ ^ 2 / |ι₂|))`. -/
def banerjeeHalfWidth (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  √(studentTCritical α ((Fintype.card ι₁ : ℝ) - 1) ^ 2 *
      (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
    studentTCritical α ((Fintype.card ι₂ : ℝ) - 1) ^ 2 *
      (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)))

/-- Pointwise evaluation of `PaperLib.Statistics.TwoSampleTest.banerjeeHalfWidth`. -/
@[simp, grind =]
theorem banerjeeHalfWidth_apply (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeHalfWidth α p =
      √(studentTCritical α ((Fintype.card ι₁ : ℝ) - 1) ^ 2 *
          (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
        studentTCritical α ((Fintype.card ι₂ : ℝ) - 1) ^ 2 *
          (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))) := by
  rfl

/-- Nonnegativity of `PaperLib.Statistics.TwoSampleTest.banerjeeHalfWidth`. -/
theorem banerjeeHalfWidth_nonneg (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    0 ≤ banerjeeHalfWidth α p :=
  Real.sqrt_nonneg _

/-- Borel measurability of `PaperLib.Statistics.TwoSampleTest.banerjeeHalfWidth α`. -/
@[fun_prop]
theorem measurable_banerjeeHalfWidth (α : ℝ) :
    Measurable (banerjeeHalfWidth α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  have hv₁ : Measurable (unbiasedSampleVariance : (ι₁ → ℝ) → ℝ) := by fun_prop
  have hv₂ : Measurable (unbiasedSampleVariance : (ι₂ → ℝ) → ℝ) := by fun_prop
  change Measurable fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
    √(studentTCritical α ((Fintype.card ι₁ : ℝ) - 1) ^ 2 *
        (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
      studentTCritical α ((Fintype.card ι₂ : ℝ) - 1) ^ 2 *
        (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)))
  exact ((measurable_const.mul ((hv₁.comp measurable_fst).div_const _)).add
    (measurable_const.mul ((hv₂.comp measurable_snd).div_const _))).sqrt

/-- Lower endpoint of Banerjee's (1960) level-`(1 - α)` heteroscedastic two-sample confidence
interval for `ψ = μ₂ - μ₁`. -/
def banerjeeLower (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  (sampleMean p.2 - sampleMean p.1) - banerjeeHalfWidth α p

/-- Pointwise evaluation of `PaperLib.Statistics.TwoSampleTest.banerjeeLower`. -/
@[simp, grind =]
theorem banerjeeLower_apply (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeLower α p = (sampleMean p.2 - sampleMean p.1) - banerjeeHalfWidth α p := by
  rfl

/-- Upper endpoint of Banerjee's (1960) level-`(1 - α)` heteroscedastic two-sample confidence
interval for `ψ = μ₂ - μ₁`. -/
def banerjeeUpper (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : ℝ :=
  (sampleMean p.2 - sampleMean p.1) + banerjeeHalfWidth α p

/-- Pointwise evaluation of `PaperLib.Statistics.TwoSampleTest.banerjeeUpper`. -/
@[simp, grind =]
theorem banerjeeUpper_apply (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeUpper α p = (sampleMean p.2 - sampleMean p.1) + banerjeeHalfWidth α p := by
  rfl

/-- Endpoint ordering `banerjeeLower α p ≤ banerjeeUpper α p`. -/
theorem banerjeeLower_le_upper (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeLower α p ≤ banerjeeUpper α p := by
  rw [banerjeeLower_apply, banerjeeUpper_apply]
  linarith [banerjeeHalfWidth_nonneg α p]

/-- Length of Banerjee's confidence interval. -/
theorem banerjeeUpper_sub_lower (α : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeUpper α p - banerjeeLower α p = 2 * banerjeeHalfWidth α p := by
  rw [banerjeeUpper_apply, banerjeeLower_apply]
  ring

/-- Borel measurability of `PaperLib.Statistics.TwoSampleTest.banerjeeLower α`. -/
@[fun_prop]
theorem measurable_banerjeeLower (α : ℝ) :
    Measurable (banerjeeLower α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  change Measurable fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
    (sampleMean p.2 - sampleMean p.1) - banerjeeHalfWidth α p
  exact ((hm₂.comp measurable_snd).sub (hm₁.comp measurable_fst)).sub
    (measurable_banerjeeHalfWidth α)

/-- Borel measurability of `PaperLib.Statistics.TwoSampleTest.banerjeeUpper α`. -/
@[fun_prop]
theorem measurable_banerjeeUpper (α : ℝ) :
    Measurable (banerjeeUpper α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  change Measurable fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
    (sampleMean p.2 - sampleMean p.1) + banerjeeHalfWidth α p
  exact ((hm₂.comp measurable_snd).sub (hm₁.comp measurable_fst)).add
    (measurable_banerjeeHalfWidth α)

/-- An interval estimator `(l, u)` on `(ι₁ → ℝ) × (ι₂ → ℝ)` is **uniformly valid at level
`1 - α`** for the mean difference `ψ = μ₂ - μ₁` in the heteroscedastic two-sample Gaussian model
if `l` and `u` are Borel measurable, `l ≤ u` everywhere, and `1 - α ≤ P({l ≤ μ₂ - μ₁ ≤ u})` for
every `μ₁, μ₂ ∈ ℝ` and `σ₁, σ₂ > 0`. -/
def IsUniformlyValidTwoSampleMeanDiffInterval (α : ℝ) (l u : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) :
    Prop :=
  Measurable l ∧ Measurable u ∧ (∀ p, l p ≤ u p) ∧
    ∀ μ₁ μ₂ σ₁ σ₂ : ℝ, 0 < σ₁ → 0 < σ₂ →
      1 - α ≤
        (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
            ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real
          {p : (ι₁ → ℝ) × (ι₂ → ℝ) | l p ≤ μ₂ - μ₁ ∧ μ₂ - μ₁ ≤ u p}

/-- Characterization of
`PaperLib.Statistics.TwoSampleTest.IsUniformlyValidTwoSampleMeanDiffInterval`. -/
theorem isUniformlyValidTwoSampleMeanDiffInterval_iff {α : ℝ}
    {l u : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ} :
    IsUniformlyValidTwoSampleMeanDiffInterval α l u ↔
      Measurable l ∧ Measurable u ∧ (∀ p, l p ≤ u p) ∧
        ∀ μ₁ μ₂ σ₁ σ₂ : ℝ, 0 < σ₁ → 0 < σ₂ →
          1 - α ≤
            (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
                ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real
              {p : (ι₁ → ℝ) × (ι₂ → ℝ) | l p ≤ μ₂ - μ₁ ∧ μ₂ - μ₁ ≤ u p} :=
  Iff.rfl

/-- The Hsu--Scheffé interval `(hsuScheffeLower α, hsuScheffeUpper α)` is a uniformly valid
level-`(1 - α)` two-sample mean-difference interval estimator whenever `2 ≤ |ι₁|`, `2 ≤ |ι₂|`,
and `α ∈ (0, 1)`. -/
theorem isUniformlyValidTwoSampleMeanDiffInterval_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsUniformlyValidTwoSampleMeanDiffInterval α
      (hsuScheffeLower α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ)
      (hsuScheffeUpper α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  refine ⟨measurable_hsuScheffeLower α, measurable_hsuScheffeUpper α,
    hsuScheffeLower_le_upper h₁ h₂ (Ioo_subset_Ioc_self hα), fun μ₁ μ₂ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_⟩
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let m : ℝ := min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)
  have hcov := hsu_welchTStatistic_coverage_ge h₁ h₂ μ₁ μ₂ hσ₁ hσ₂ hα
  have hae :
      {p : (ι₁ → ℝ) × (ι₂ → ℝ) | |welchTStatistic (μ₁ - μ₂) p.1 p.2| ≤ studentTCritical α m} ≤ᵐ[P]
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
          hsuScheffeLower α p ≤ μ₂ - μ₁ ∧ μ₂ - μ₁ ≤ hsuScheffeUpper α p} := by
    filter_upwards [ae_pos_heteroscedasticTwoSampleStdErr h₁ h₂ μ₁ μ₂ hσ₁ hσ₂] with p hp hle
    have hmul : |sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)| ≤
        studentTCritical α m * heteroscedasticTwoSampleStdErr p.1 p.2 := by
      rwa [welchTStatistic_apply, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hle
    have hsymm : |sampleMean p.2 - sampleMean p.1 - (μ₂ - μ₁)| =
        |sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)| := by
      rw [show sampleMean p.2 - sampleMean p.1 - (μ₂ - μ₁) =
        -(sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) by ring, abs_neg]
    rw [← hsymm, abs_le] at hmul
    rw [hsuScheffeLower_apply, hsuScheffeUpper_apply]
    exact ⟨by linarith [hmul.1], by linarith [hmul.2]⟩
  have hmono : P.real
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) | |welchTStatistic (μ₁ - μ₂) p.1 p.2| ≤ studentTCritical α m} ≤
      P.real
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
          hsuScheffeLower α p ≤ μ₂ - μ₁ ∧ μ₂ - μ₁ ≤ hsuScheffeUpper α p} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae)
  exact hcov.le.trans hmono

/-- Nontriviality of `IsUniformlyValidTwoSampleMeanDiffInterval`: for any finite sample index
types `ι₁, ι₂` and any `α ∈ (0, 1)`, the degenerate zero interval `[0, 0]` fails uniform
validity. -/
theorem exists_not_isUniformlyValidTwoSampleMeanDiffInterval
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (l u : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ),
      Measurable l ∧ Measurable u ∧ (∀ p, l p ≤ u p) ∧
        ¬ IsUniformlyValidTwoSampleMeanDiffInterval α l u := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, measurable_const, measurable_const, fun _ ↦ le_rfl, fun h ↦ ?_⟩
  have hcov := h.2.2.2 0 1 1 1 one_pos one_pos
  have hemp : {p : (ι₁ → ℝ) × (ι₂ → ℝ) | (0 : ℝ) ≤ 1 - 0 ∧ 1 - 0 ≤ (0 : ℝ)} = ∅ := by
    ext p
    simp only [mem_ofPred_eq, sub_zero, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    exact zero_lt_one
  rw [hemp, measureReal_empty] at hcov
  linarith [hα.2]

end IntervalEstimators

/-! ### Banerjee (1960) uniform finite-sample validity -/

section BanerjeeValidity

private def twoSampleTailKernel (c w : ℝ) : ℝ :=
  TauCeti.Real.erfc (c * √w / √2)

private lemma twoSampleTailKernel_pos (c w : ℝ) : 0 < twoSampleTailKernel c w :=
  TauCeti.Real.erfc_pos _

private lemma twoSampleTailKernel_nonneg (c w : ℝ) : 0 ≤ twoSampleTailKernel c w :=
  (twoSampleTailKernel_pos c w).le

private lemma twoSampleTailKernel_lt_two (c w : ℝ) : twoSampleTailKernel c w < 2 :=
  TauCeti.Real.erfc_lt_two _

private lemma continuous_twoSampleTailKernel (c : ℝ) : Continuous (twoSampleTailKernel c) :=
  TauCeti.Real.continuous_erfc.comp ((continuous_const.mul continuous_sqrt).div_const _)

private lemma measurable_twoSampleTailKernel (c : ℝ) : Measurable (twoSampleTailKernel c) :=
  (continuous_twoSampleTailKernel c).measurable

private lemma hasDerivAt_twoSampleTailKernel (c : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (twoSampleTailKernel c)
      (-(c / √(2 * Real.pi)) * ((√w)⁻¹ * Real.exp (-c ^ 2 * w / 2))) w := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * w ^ (1 / 2 - 1 : ℝ)) w :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hw.ne' (1 / 2)).hasDerivAt
  have hsqrt : HasDerivAt Real.sqrt ((2 * √w)⁻¹) w := by
    have hpow_eq : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * w ^ (1 / 2 - 1 : ℝ)) w := by
      rwa [show (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt from
        funext fun t ↦ (Real.sqrt_eq_rpow t).symm] at hpow
    refine hpow_eq.congr_deriv ?_
    have hinv : w ^ (1 / 2 - 1 : ℝ) = (√w)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
        ← Real.sqrt_eq_rpow]
    rw [hinv]; ring
  have hinner : HasDerivAt (fun t : ℝ ↦ c * √t / √2) (c * (2 * √w)⁻¹ / √2) w :=
    (hsqrt.const_mul c).div_const (√2)
  have herfc := (TauCeti.Real.hasDerivAt_erfc (c * √w / √2)).comp w hinner
  refine herfc.congr_deriv ?_
  have hsq : -((c * √w / √2) ^ 2) = -c ^ 2 * w / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt zero_le_two]; ring
  have hpi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have hs2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hspi : (√Real.pi : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsw : (√w : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hw
  rw [hsq, hpi]
  field_simp [hs2, hspi, hsw]

private lemma strictConvexOn_twoSampleTailKernel_one :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (twoSampleTailKernel 1) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici (0 : ℝ))
    (continuous_twoSampleTailKernel 1).continuousOn ?_
  rw [interior_Ici]
  intro w₁ hw₁ w₂ hw₂ h12
  have hw₁' : 0 < w₁ := hw₁
  have hw₂' : 0 < w₂ := hw₂
  rw [(hasDerivAt_twoSampleTailKernel 1 hw₁').deriv,
    (hasDerivAt_twoSampleTailKernel 1 hw₂').deriv]
  have hconst_pos : 0 < 1 / √(2 * Real.pi) :=
    div_pos one_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
  have hsw : √w₁ < √w₂ := Real.sqrt_lt_sqrt hw₁'.le h12
  have hinv_lt : (√w₂)⁻¹ < (√w₁)⁻¹ := inv_strictAnti₀ (Real.sqrt_pos.mpr hw₁') hsw
  have hexp_lt : Real.exp (-1 ^ 2 * w₂ / 2) < Real.exp (-1 ^ 2 * w₁ / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hprod_lt :
      (√w₂)⁻¹ * Real.exp (-1 ^ 2 * w₂ / 2) < (√w₁)⁻¹ * Real.exp (-1 ^ 2 * w₁ / 2) :=
    mul_lt_mul'' hinv_lt hexp_lt (inv_nonneg.mpr (Real.sqrt_nonneg w₂)) (Real.exp_pos _).le
  have hmul :
      (1 / √(2 * Real.pi)) * ((√w₂)⁻¹ * Real.exp (-1 ^ 2 * w₂ / 2)) <
        (1 / √(2 * Real.pi)) * ((√w₁)⁻¹ * Real.exp (-1 ^ 2 * w₁ / 2)) :=
    mul_lt_mul_of_pos_left hprod_lt hconst_pos
  linarith

private lemma twoSampleTailKernel_one_mul_sq {c w : ℝ} (hc : 0 ≤ c) :
    twoSampleTailKernel 1 (c ^ 2 * w) = twoSampleTailKernel c w := by
  simp only [twoSampleTailKernel, one_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma gaussianReal_zero_one_real_lt_abs {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {z : ℝ | a < |z|} = TauCeti.Real.erfc (a / √2) := by
  have hsplit : {z : ℝ | a < |z|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext z; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]; constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [mem_Iio.mp hz1, mem_Ioi.mp hz2]
  have hneg : (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ioi a))
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    rw [neg_zero, map_measureReal_apply (by fun_prop) measurableSet_Ioi] at hmap
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext z; simp
    rwa [hpre] at hmap
  have hIoi : (gaussianReal 0 1).real (Set.Ioi a) = TauCeti.Real.erfc (a / √2) / 2 := by
    simpa [sub_zero, NNReal.coe_one, mul_one] using
      TauCeti.Probability.measureReal_Ioi_gaussianReal (m := 0) (v := (1 : ℝ≥0)) one_ne_zero a
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hneg, hIoi]
  ring

private lemma gaussianReal_zero_one_sqrt_lt_abs (u : ℝ) :
    gaussianReal 0 1 {z : ℝ | √u < |z|} = ENNReal.ofReal (twoSampleTailKernel 1 u) := by
  have hr := gaussianReal_zero_one_real_lt_abs (Real.sqrt_nonneg u)
  dsimp only [twoSampleTailKernel]
  rw [one_mul, ← hr, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma integrable_twoSampleTailKernel_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ twoSampleTailKernel c (g x)) μ :=
  Integrable.of_bound ((measurable_twoSampleTailKernel c).comp hg).aestronglyMeasurable 2
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (twoSampleTailKernel_nonneg _ _)]
      exact (twoSampleTailKernel_lt_two _ _).le)

private lemma studentTMeasure_real_lt_abs_eq_integral_twoSample
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    (TauCeti.Probability.studentTMeasure ν).real {x : ℝ | c < |x|} =
      ∫ q : ℝ, twoSampleTailKernel c (q / ν) ∂(TauCeti.Probability.chiSquaredMeasure ν) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν.le
  let s : Set ℝ := {x : ℝ | c < |x|}
  have hs : MeasurableSet s := measurableSet_Ioi.preimage continuous_abs.measurable
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 / √(p.2 / ν)) := by fun_prop
  rw [← TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hν, Measure.real_def,
    Measure.map_apply hf_meas hs, Measure.prod_apply_symm (hs.preimage hf_meas)]
  have hslice : (fun q : ℝ ↦
      gaussianReal 0 1 ((fun z : ℝ ↦ (z, q)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ p.1 / √(p.2 / ν)) ⁻¹' s))) =ᵐ[TauCeti.Probability.chiSquaredMeasure ν]
      fun q : ℝ ↦ ENNReal.ofReal (twoSampleTailKernel c (q / ν)) := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hν] with q hq
    have hsw : 0 < √(q / ν) := Real.sqrt_pos.mpr (div_pos hq hν)
    have hset : (fun z : ℝ ↦ (z, q)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 / √(p.2 / ν)) ⁻¹' s) =
        {z : ℝ | c * √(q / ν) < |z|} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, s, abs_div, abs_of_pos hsw, lt_div_iff₀ hsw]
    rw [hset]
    dsimp only [twoSampleTailKernel]
    rw [← gaussianReal_zero_one_real_lt_abs (mul_nonneg hc hsw.le), Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_congr_ae hslice]
  have hint := integrable_twoSampleTailKernel_comp
    (TauCeti.Probability.chiSquaredMeasure ν) c (by fun_prop : Measurable (· / ν))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun q ↦ twoSampleTailKernel_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun q ↦ twoSampleTailKernel_nonneg _ _)]

/-- **Banerjee's (1960) uniform finite-sample coverage theorem**: for any finite sample index
types `ι₁, ι₂` with `2 ≤ |ι₁|`, `2 ≤ |ι₂|` and any `α ∈ (0, 1)`, Banerjee's heteroscedastic
interval `(banerjeeLower α, banerjeeUpper α)` is a uniformly valid level-`(1 - α)` interval
estimator for `ψ = μ₂ - μ₁` (and in fact attains coverage strictly exceeding `1 - α`). -/
theorem isUniformlyValidTwoSampleMeanDiffInterval_banerjee {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsUniformlyValidTwoSampleMeanDiffInterval α
      (banerjeeLower α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ)
      (banerjeeUpper α : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ) := by
  refine ⟨measurable_banerjeeLower α, measurable_banerjeeUpper α, banerjeeLower_le_upper α,
    fun μ₁ μ₂ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_⟩
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let n₁ : ℝ := Fintype.card ι₁
  let n₂ : ℝ := Fintype.card ι₂
  let ν₁ : ℝ := n₁ - 1
  let ν₂ : ℝ := n₂ - 1
  have hcard₁ : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
  have hcard₂ : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
  have hn₁ : 0 < n₁ := by dsimp [n₁]; linarith
  have hn₂ : 0 < n₂ := by dsimp [n₂]; linarith
  have hν₁ : 0 < ν₁ := by dsimp [ν₁, n₁]; linarith
  have hν₂ : 0 < ν₂ := by dsimp [ν₂, n₂]; linarith
  let t₁ : ℝ := studentTCritical α ν₁
  let t₂ : ℝ := studentTCritical α ν₂
  have ht₁ : 0 < t₁ := studentTCritical_pos hν₁ hα
  have ht₂ : 0 < t₂ := studentTCritical_pos hν₂ hα
  let ξ : ℝ := varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂
  have hξ : ξ ∈ Set.Ioo (0 : ℝ) 1 :=
    varianceRatioWeight_mem_Ioo (by omega) (by omega) hσ₁ hσ₂
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let covSet : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
    {p | banerjeeLower α p ≤ μ₂ - μ₁ ∧ μ₂ - μ₁ ≤ banerjeeUpper α p}
  have hcovSet : MeasurableSet covSet :=
    (measurableSet_le (measurable_banerjeeLower α) measurable_const).inter
      (measurableSet_le measurable_const (measurable_banerjeeUpper α))
  let failSet : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
    {p | banerjeeHalfWidth α p < |sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)|}
  have hcov_compl : covSetᶜ = failSet := by
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, covSet, failSet, banerjeeLower_apply,
      banerjeeUpper_apply]
    have hsymm : |sampleMean p.2 - sampleMean p.1 - (μ₂ - μ₁)| =
        |sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)| := by
      rw [show sampleMean p.2 - sampleMean p.1 - (μ₂ - μ₁) =
        -(sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) by ring, abs_neg]
    rw [← hsymm]
    constructor
    · intro h
      by_contra hle
      rw [not_lt, abs_le] at hle
      exact h ⟨by linarith [hle.1], by linarith [hle.2]⟩
    · rintro hlt ⟨hl, hu⟩
      have hle : |sampleMean p.2 - sampleMean p.1 - (μ₂ - μ₁)| ≤ banerjeeHalfWidth α p :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  let S : Set (ℝ × ℝ) := {z | √((t₁ ^ 2 + t₂ ^ 2 * z.2) / (1 + z.2)) < |z.1|}
  have hS : MeasurableSet S := by
    refine measurableSet_lt ?_ (continuous_abs.measurable.comp measurable_fst)
    fun_prop
  let pairMap : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ × ℝ :=
    fun p ↦ (welchTStatistic (μ₁ - μ₂) p.1 p.2, sampleVarianceRatio p.1 p.2)
  have hfail_ae : failSet =ᵐ[P] pairMap ⁻¹' S := by
    filter_upwards [ae_pos_unbiasedSampleVariance_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂]
      with p ⟨hv₁, hv₂⟩
    simp only [mem_ofPred_eq, mem_preimage, failSet, S, pairMap, welchTStatistic_apply,
      sampleVarianceRatio_apply, banerjeeHalfWidth_apply, heteroscedasticTwoSampleStdErr_apply]
    set s₁ : ℝ := unbiasedSampleVariance p.1
    set s₂ : ℝ := unbiasedSampleVariance p.2
    have hse_pos : 0 < √(s₁ / n₁ + s₂ / n₂) := Real.sqrt_pos.mpr (by positivity)
    have hratio : (t₁ ^ 2 + t₂ ^ 2 * (n₁ * s₂ / (n₂ * s₁))) / (1 + n₁ * s₂ / (n₂ * s₁)) =
        (t₁ ^ 2 * (s₁ / n₁) + t₂ ^ 2 * (s₂ / n₂)) / (s₁ / n₁ + s₂ / n₂) := by
      field_simp [hn₁.ne', hn₂.ne', hv₁.ne', hv₂.ne']
    have hsqrt_div :
        √((t₁ ^ 2 * (s₁ / n₁) + t₂ ^ 2 * (s₂ / n₂)) / (s₁ / n₁ + s₂ / n₂)) =
          √(t₁ ^ 2 * (s₁ / n₁) + t₂ ^ 2 * (s₂ / n₂)) / √(s₁ / n₁ + s₂ / n₂) :=
      Real.sqrt_div (by positivity) (s₁ / n₁ + s₂ / n₂)
    change √(t₁ ^ 2 * (s₁ / n₁) + t₂ ^ 2 * (s₂ / n₂)) <
        |sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)| ↔
      √((t₁ ^ 2 + t₂ ^ 2 * (n₁ * s₂ / (n₂ * s₁))) / (1 + n₁ * s₂ / (n₂ * s₁))) <
        |(sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) / √(s₁ / n₁ + s₂ / n₂)|
    rw [hratio, hsqrt_div, abs_div, abs_of_pos hse_pos, div_lt_div_iff_of_pos_right hse_pos]
  have hlaw := hasLaw_welchTStatistic_pair_heteroscedasticTwoSampleGaussianMeasure
    h₁ h₂ μ₁ μ₂ hσ₁ hσ₂
  let ρ := (TauCeti.Probability.chiSquaredMeasure ν₁).prod
    (TauCeti.Probability.chiSquaredMeasure ν₂)
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2), ((p.2.2 / ν₂) / (p.2.1 / ν₁)) * (1 - ξ) / ξ)
  have hψ_meas : Measurable ψ := by fun_prop
  have hmap_law :
      P.map pairMap = ((gaussianReal 0 1).prod ρ).map ψ := by
    rw [hlaw.map_eq, behrensFisherAuxPairMeasure_def ν₁ ν₂ ξ,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hfail_real : P.real failSet = ((gaussianReal 0 1).prod ρ).real (ψ ⁻¹' S) := by
    rw [measureReal_congr hfail_ae, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hS,
      hmap_law, map_measureReal_apply hψ_meas hS]
  have hfail_int :
      P.real failSet =
        ∫ q : ℝ × ℝ,
          twoSampleTailKernel 1 (ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)))
            ∂ρ := by
    rw [hfail_real, Measure.real_def, Measure.prod_apply_symm (hS.preimage hψ_meas)]
    have hae_chi : ∀ᵐ q ∂ρ, 0 < q.1 ∧ 0 < q.2 :=
      (Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_pos_chiSquaredMeasure hν₁)).and
        (Measure.quasiMeasurePreserving_snd.ae
          (TauCeti.Probability.ae_pos_chiSquaredMeasure hν₂))
    have hslice :
        (fun q : ℝ × ℝ ↦ gaussianReal 0 1 ((fun z : ℝ ↦ (z, q)) ⁻¹' (ψ ⁻¹' S))) =ᵐ[ρ]
          fun q : ℝ × ℝ ↦
            ENNReal.ofReal
              (twoSampleTailKernel 1
                (ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)))) := by
      filter_upwards [hae_chi] with q ⟨hq₁, hq₂⟩
      let d : ℝ := behrensFisherMixDenom ν₁ ν₂ ξ q
      have hd : 0 < d := behrensFisherMixDenom_pos hν₁ hν₂ (Ioo_subset_Icc_self hξ) hq₁ hq₂
      have hsd : 0 < √d := Real.sqrt_pos.mpr hd
      let r : ℝ := ((q.2 / ν₂) / (q.1 / ν₁)) * (1 - ξ) / ξ
      have hr_id : (t₁ ^ 2 + t₂ ^ 2 * r) / (1 + r) =
          (ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂))) / d := by
        dsimp [r, d]
        rw [behrensFisherMixDenom_apply]
        field_simp [hξ0.ne', hν₁.ne', hν₂.ne', hq₁.ne', hq₂.ne']
      have hnum_nn : 0 ≤ ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)) := by
        positivity
      have hset : (fun z : ℝ ↦ (z, q)) ⁻¹' (ψ ⁻¹' S) =
          {z : ℝ | √(ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂))) < |z|} := by
        ext z
        simp only [mem_preimage, mem_ofPred_eq, ψ, S]
        change √((t₁ ^ 2 + t₂ ^ 2 * r) / (1 + r)) < |z / √d| ↔
          √(ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂))) < |z|
        rw [hr_id, Real.sqrt_div hnum_nn d, abs_div, abs_of_pos hsd,
          div_lt_div_iff_of_pos_right hsd]
      rw [hset]
      exact gaussianReal_zero_one_sqrt_lt_abs _
    rw [lintegral_congr_ae hslice]
    have hint := integrable_twoSampleTailKernel_comp ρ 1
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦
        ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun q ↦ twoSampleTailKernel_nonneg _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun q ↦ twoSampleTailKernel_nonneg _ _)]
  have hint_mix := integrable_twoSampleTailKernel_comp ρ 1
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)))
  have hint1 := integrable_twoSampleTailKernel_comp
    (TauCeti.Probability.chiSquaredMeasure ν₁) t₁ (by fun_prop : Measurable (· / ν₁))
  have hint2 := integrable_twoSampleTailKernel_comp
    (TauCeti.Probability.chiSquaredMeasure ν₂) t₂ (by fun_prop : Measurable (· / ν₂))
  have hint1p : Integrable (fun q : ℝ × ℝ ↦ ξ * twoSampleTailKernel t₁ (q.1 / ν₁)) ρ :=
    (hint1.comp_fst (TauCeti.Probability.chiSquaredMeasure ν₂)).const_mul ξ
  have hint2p : Integrable (fun q : ℝ × ℝ ↦ (1 - ξ) * twoSampleTailKernel t₂ (q.2 / ν₂)) ρ :=
    (hint2.comp_snd (TauCeti.Probability.chiSquaredMeasure ν₁)).const_mul (1 - ξ)
  have hae_chi : ∀ᵐ q ∂ρ, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_chiSquaredMeasure hν₁)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_chiSquaredMeasure hν₂))
  have hconv := strictConvexOn_twoSampleTailKernel_one.convexOn
  have hmono : ∀ᵐ q ∂ρ,
      twoSampleTailKernel 1 (ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂))) ≤
        ξ * twoSampleTailKernel t₁ (q.1 / ν₁) +
          (1 - ξ) * twoSampleTailKernel t₂ (q.2 / ν₂) := by
    filter_upwards [hae_chi] with q ⟨hq₁, hq₂⟩
    have hq₁d : 0 ≤ q.1 / ν₁ := (div_pos hq₁ hν₁).le
    have hq₂d : 0 ≤ q.2 / ν₂ := (div_pos hq₂ hν₂).le
    have hpt := hconv.2
      (show t₁ ^ 2 * (q.1 / ν₁) ∈ Set.Ici (0 : ℝ) from mul_nonneg (sq_nonneg t₁) hq₁d)
      (show t₂ ^ 2 * (q.2 / ν₂) ∈ Set.Ici (0 : ℝ) from mul_nonneg (sq_nonneg t₂) hq₂d)
      hξ.1.le (sub_nonneg.mpr hξ.2.le) (by ring)
    simp only [smul_eq_mul] at hpt
    rwa [twoSampleTailKernel_one_mul_sq ht₁.le, twoSampleTailKernel_one_mul_sq ht₂.le] at hpt
  have hle_int :
      ∫ q : ℝ × ℝ,
          twoSampleTailKernel 1 (ξ * (t₁ ^ 2 * (q.1 / ν₁)) + (1 - ξ) * (t₂ ^ 2 * (q.2 / ν₂)))
            ∂ρ ≤
        ∫ q : ℝ × ℝ,
          (ξ * twoSampleTailKernel t₁ (q.1 / ν₁) +
            (1 - ξ) * twoSampleTailKernel t₂ (q.2 / ν₂)) ∂ρ :=
    integral_mono_ae hint_mix (hint1p.add hint2p) hmono
  have hfst : ∫ q : ℝ × ℝ, ξ * twoSampleTailKernel t₁ (q.1 / ν₁) ∂ρ =
      ξ * ∫ q₁ : ℝ, twoSampleTailKernel t₁ (q₁ / ν₁)
        ∂(TauCeti.Probability.chiSquaredMeasure ν₁) := by
    rw [integral_const_mul,
      integral_prod _ (hint1.comp_fst (TauCeti.Probability.chiSquaredMeasure ν₂))]
    simp [integral_const]
  have hsnd : ∫ q : ℝ × ℝ, (1 - ξ) * twoSampleTailKernel t₂ (q.2 / ν₂) ∂ρ =
      (1 - ξ) * ∫ q₂ : ℝ, twoSampleTailKernel t₂ (q₂ / ν₂)
        ∂(TauCeti.Probability.chiSquaredMeasure ν₂) := by
    rw [integral_const_mul,
      integral_prod _ (hint2.comp_snd (TauCeti.Probability.chiSquaredMeasure ν₁))]
    simp
  rw [integral_add hint1p hint2p, hfst, hsnd,
    ← studentTMeasure_real_lt_abs_eq_integral_twoSample hν₁ ht₁.le,
    ← studentTMeasure_real_lt_abs_eq_integral_twoSample hν₂ ht₂.le,
    measureReal_studentTCritical_lt_abs hν₁ hα,
    measureReal_studentTCritical_lt_abs hν₂ hα, ← hfail_int] at hle_int
  have hfail_le : P.real failSet ≤ α := by
    calc P.real failSet ≤ ξ * α + (1 - ξ) * α := hle_int
      _ = α := by ring
  have hcov_eq : P.real covSet = 1 - P.real failSet := by
    rw [← hcov_compl, measureReal_compl hcovSet]
    simp [Measure.real_def]
  change 1 - α ≤ P.real covSet
  linarith

end BanerjeeValidity

/-! ### Strict length domination of Banerjee's interval over Hsu--Scheffé -/

section LengthDomination

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Pointwise half-width domination of Banerjee's interval over the Hsu--Scheffé interval whenever
`2 ≤ |ι₁|`, `2 ≤ |ι₂|`, and `α ∈ (0, 1]`. -/
theorem banerjeeHalfWidth_le_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeHalfWidth α p ≤
      studentTCritical α (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)) *
        heteroscedasticTwoSampleStdErr p.1 p.2 := by
  have hν₁ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    linarith
  have hν₂ : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    linarith
  let ν₁ : ℝ := (Fintype.card ι₁ : ℝ) - 1
  let ν₂ : ℝ := (Fintype.card ι₂ : ℝ) - 1
  let m : ℝ := min ν₁ ν₂
  have hm : 0 < m := lt_min hν₁ hν₂
  have htm : 0 ≤ studentTCritical α m := studentTCritical_nonneg hm hα
  have ht₁_nn : 0 ≤ studentTCritical α ν₁ := studentTCritical_nonneg hν₁ hα
  have ht₂_nn : 0 ≤ studentTCritical α ν₂ := studentTCritical_nonneg hν₂ hα
  have hanti := studentTCritical_anti_df hα
  have ht₁_le : studentTCritical α ν₁ ≤ studentTCritical α m :=
    hanti hm hν₁ (min_le_left _ _)
  have ht₂_le : studentTCritical α ν₂ ≤ studentTCritical α m :=
    hanti hm hν₂ (min_le_right _ _)
  have hs₁ : 0 ≤ unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) :=
    div_nonneg (unbiasedSampleVariance_nonneg p.1) (Nat.cast_nonneg _)
  have hs₂ : 0 ≤ unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ) :=
    div_nonneg (unbiasedSampleVariance_nonneg p.2) (Nat.cast_nonneg _)
  have hsq₁ : studentTCritical α ν₁ ^ 2 ≤ studentTCritical α m ^ 2 :=
    sq_le_sq' (by linarith) ht₁_le
  have hsq₂ : studentTCritical α ν₂ ^ 2 ≤ studentTCritical α m ^ 2 :=
    sq_le_sq' (by linarith) ht₂_le
  have hsum_le :
      studentTCritical α ν₁ ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
          studentTCritical α ν₂ ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) ≤
        studentTCritical α m ^ 2 *
          (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
            unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
    calc
      studentTCritical α ν₁ ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
            studentTCritical α ν₂ ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))
          ≤ studentTCritical α m ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
              studentTCritical α m ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hsq₁ hs₁)
              (mul_le_mul_of_nonneg_right hsq₂ hs₂)
      _ = studentTCritical α m ^ 2 *
            (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
              unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by ring
  calc
    banerjeeHalfWidth α p
        ≤ √(studentTCritical α m ^ 2 *
            (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
              unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))) := Real.sqrt_le_sqrt hsum_le
    _ = studentTCritical α m * heteroscedasticTwoSampleStdErr p.1 p.2 := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htm, heteroscedasticTwoSampleStdErr_apply]

/-- Pointwise interval-length domination of Banerjee's interval over the Hsu--Scheffé interval
whenever `2 ≤ |ι₁|`, `2 ≤ |ι₂|`, and `α ∈ (0, 1]`. -/
theorem banerjeeUpper_sub_lower_le_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    banerjeeUpper α p - banerjeeLower α p ≤ hsuScheffeUpper α p - hsuScheffeLower α p := by
  rw [banerjeeUpper_sub_lower, hsuScheffeUpper_sub_lower]
  exact mul_le_mul_of_nonneg_left (banerjeeHalfWidth_le_hsuScheffe h₁ h₂ hα p) zero_le_two

/-- Pointwise strict interval-length improvement of Banerjee's interval over the Hsu--Scheffé
interval whenever `2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `|ι₁| ≠ |ι₂|`, `α ∈ (0, 1)`, and both unbiased sample
variances are strictly positive. -/
theorem banerjeeUpper_sub_lower_lt_hsuScheffe_of_pos
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (hne : Fintype.card ι₁ ≠ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p : (ι₁ → ℝ) × (ι₂ → ℝ)}
    (hv₁ : 0 < unbiasedSampleVariance p.1) (hv₂ : 0 < unbiasedSampleVariance p.2) :
    banerjeeUpper α p - banerjeeLower α p < hsuScheffeUpper α p - hsuScheffeLower α p := by
  have hν₁ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    linarith
  have hν₂ : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    linarith
  let ν₁ : ℝ := (Fintype.card ι₁ : ℝ) - 1
  let ν₂ : ℝ := (Fintype.card ι₂ : ℝ) - 1
  let m : ℝ := min ν₁ ν₂
  have hm : 0 < m := lt_min hν₁ hν₂
  have htm : 0 < studentTCritical α m := studentTCritical_pos hm hα
  have ht₁_pos : 0 < studentTCritical α ν₁ := studentTCritical_pos hν₁ hα
  have ht₂_pos : 0 < studentTCritical α ν₂ := studentTCritical_pos hν₂ hα
  have hstrict := studentTCritical_strictAnti_df hα
  have hs₁ : 0 < unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) :=
    div_pos hv₁ (Nat.cast_pos.mpr (by omega))
  have hs₂ : 0 < unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ) :=
    div_pos hv₂ (Nat.cast_pos.mpr (by omega))
  have hsum_lt :
      studentTCritical α ν₁ ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
          studentTCritical α ν₂ ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) <
        studentTCritical α m ^ 2 *
          (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
            unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hν_lt : ν₁ < ν₂ := by
        have : (Fintype.card ι₁ : ℝ) < (Fintype.card ι₂ : ℝ) := by exact_mod_cast hlt
        dsimp [ν₁, ν₂]; linarith
      have hm_eq : m = ν₁ := min_eq_left hν_lt.le
      have ht₂_lt : studentTCritical α ν₂ < studentTCritical α m := by
        rw [hm_eq]
        exact hstrict hν₁ hν₂ hν_lt
      have hsq₂_lt : studentTCritical α ν₂ ^ 2 < studentTCritical α m ^ 2 :=
        sq_lt_sq' (by linarith) ht₂_lt
      calc
        studentTCritical α ν₁ ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
              studentTCritical α ν₂ ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))
            = studentTCritical α m ^ 2 *
                  (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
                studentTCritical α ν₂ ^ 2 *
                  (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
              rw [hm_eq]
        _ < studentTCritical α m ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
              studentTCritical α m ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
            gcongr
        _ = studentTCritical α m ^ 2 *
              (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
                unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by ring
    · have hν_lt : ν₂ < ν₁ := by
        have : (Fintype.card ι₂ : ℝ) < (Fintype.card ι₁ : ℝ) := by exact_mod_cast hgt
        dsimp [ν₁, ν₂]; linarith
      have hm_eq : m = ν₂ := min_eq_right hν_lt.le
      have ht₁_lt : studentTCritical α ν₁ < studentTCritical α m := by
        rw [hm_eq]
        exact hstrict hν₂ hν₁ hν_lt
      have hsq₁_lt : studentTCritical α ν₁ ^ 2 < studentTCritical α m ^ 2 :=
        sq_lt_sq' (by linarith) ht₁_lt
      calc
        studentTCritical α ν₁ ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
              studentTCritical α ν₂ ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))
            = studentTCritical α ν₁ ^ 2 *
                  (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
                studentTCritical α m ^ 2 *
                  (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
              rw [hm_eq]
        _ < studentTCritical α m ^ 2 * (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ)) +
              studentTCritical α m ^ 2 * (unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by
            gcongr
        _ = studentTCritical α m ^ 2 *
              (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
                unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ)) := by ring
  have hsqrt_lt :
      banerjeeHalfWidth α p <
        studentTCritical α m * heteroscedasticTwoSampleStdErr p.1 p.2 := by
    have hrhs_eq :
        √(studentTCritical α m ^ 2 *
            (unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
              unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ))) =
          studentTCritical α m * heteroscedasticTwoSampleStdErr p.1 p.2 := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htm.le, heteroscedasticTwoSampleStdErr_apply]
    rw [banerjeeHalfWidth_apply, ← hrhs_eq]
    exact Real.sqrt_lt_sqrt (by positivity) hsum_lt
  rw [banerjeeUpper_sub_lower, hsuScheffeUpper_sub_lower]
  exact mul_lt_mul_of_pos_left hsqrt_lt zero_lt_two

/-- Almost-sure strict interval-length improvement of Banerjee's interval over the Hsu--Scheffé
interval whenever `2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `|ι₁| ≠ |ι₂|`, `α ∈ (0, 1)`, and `0 < σ₁, σ₂`. -/
theorem ae_banerjeeUpper_sub_lower_lt_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (hne : Fintype.card ι₁ ≠ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ᵐ p ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      banerjeeUpper α p - banerjeeLower α p < hsuScheffeUpper α p - hsuScheffeLower α p := by
  filter_upwards [ae_pos_unbiasedSampleVariance_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂]
    with p ⟨hv₁, hv₂⟩
  exact banerjeeUpper_sub_lower_lt_hsuScheffe_of_pos h₁ h₂ hne hα hv₁ hv₂

private lemma integrable_coord_sq_pi_gaussianReal {ι : Type*} [Fintype ι]
    (μ : ℝ) (v : ℝ≥0) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ x i ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal μ v) := by
  have _ : IsProbabilityMeasure (gaussianReal μ v) := inferInstance
  have hmp : MeasurePreserving (fun x : ι → ℝ ↦ x i)
      (Measure.pi fun _ : ι ↦ gaussianReal μ v) (gaussianReal μ v) :=
    MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal μ v) i
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v) := by
    simpa using (memLp_id_gaussianReal 2).integrable_sq
  exact hmp.integrable_comp_of_integrable hsq

private lemma integrable_heteroscedasticTwoSampleStdErr
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} :
    Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ heteroscedasticTwoSampleStdErr p.1 p.2)
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  let μ_pi₁ := Measure.pi fun _ : ι₁ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  let μ_pi₂ := Measure.pi fun _ : ι₂ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hg₁ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have hg₂ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hpi₁ : IsProbabilityMeasure μ_pi₁ :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : ι₁ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
  have hpi₂ : IsProbabilityMeasure μ_pi₂ :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : ι₂ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
  have hP_def : P = μ_pi₁.prod μ_pi₂ :=
    heteroscedasticTwoSampleGaussianMeasure_def ι₁ ι₂ μ₁ μ₂
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let c₁ : ℝ := (((Fintype.card ι₁ : ℝ) - 1) * (Fintype.card ι₁ : ℝ))⁻¹
  let c₂ : ℝ := (((Fintype.card ι₂ : ℝ) - 1) * (Fintype.card ι₂ : ℝ))⁻¹
  have hc₁ : 0 < c₁ := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    dsimp [c₁]
    exact inv_pos.mpr (mul_pos (by linarith) (by linarith))
  have hc₂ : 0 < c₂ := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    dsimp [c₂]
    exact inv_pos.mpr (mul_pos (by linarith) (by linarith))
  let bound : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦
    1 + c₁ * (∑ i, p.1 i ^ 2) + c₂ * (∑ j, p.2 j ^ 2)
  have hsum₁ : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ∑ i, p.1 i ^ 2) P := by
    classical
    have hfin : ∀ s : Finset ι₁,
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ∑ i ∈ s, p.1 i ^ 2) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcoord : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.1 a ^ 2) P := by
          rw [hP_def]
          exact (integrable_coord_sq_pi_gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ a).comp_fst μ_pi₂
        exact hcoord.add ih
    exact hfin Finset.univ
  have hsum₂ : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ∑ j, p.2 j ^ 2) P := by
    classical
    have hfin : ∀ s : Finset ι₂,
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ∑ j ∈ s, p.2 j ^ 2) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcoord : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.2 a ^ 2) P := by
          rw [hP_def]
          exact (integrable_coord_sq_pi_gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ a).comp_snd μ_pi₁
        exact hcoord.add ih
    exact hfin Finset.univ
  have hbound : Integrable bound P :=
    ((integrable_const 1).add (hsum₁.const_mul c₁)).add (hsum₂.const_mul c₂)
  refine hbound.mono' measurable_heteroscedasticTwoSampleStdErr.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (heteroscedasticTwoSampleStdErr_nonneg p.1 p.2)]
  have hsqrt_le : ∀ u : ℝ, 0 ≤ u → √u ≤ 1 + u := fun u hu ↦ by
    rcases le_total u 1 with hle | hge
    · exact (Real.sqrt_le_one.mpr hle).trans (by linarith)
    · have hu_sq : u ≤ u ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff.mpr ⟨by linarith, hu_sq⟩).trans (by linarith)
  have hu₁ : unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) ≤ c₁ * ∑ i, p.1 i ^ 2 := by
    have hss : sampleSumSqDev p.1 ≤ ∑ i, p.1 i ^ 2 := by
      have hde := sum_sq_eq_sumSqDev_add_mul_sampleMean_sq p.1
      have hm : 0 ≤ (Fintype.card ι₁ : ℝ) * sampleMean p.1 ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    rw [unbiasedSampleVariance_def, div_div, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left hss hc₁.le
  have hu₂ : unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ) ≤ c₂ * ∑ j, p.2 j ^ 2 := by
    have hss : sampleSumSqDev p.2 ≤ ∑ j, p.2 j ^ 2 := by
      have hde := sum_sq_eq_sumSqDev_add_mul_sampleMean_sq p.2
      have hm : 0 ≤ (Fintype.card ι₂ : ℝ) * sampleMean p.2 ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    rw [unbiasedSampleVariance_def, div_div, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left hss hc₂.le
  have hnonneg :
      0 ≤ unbiasedSampleVariance p.1 / (Fintype.card ι₁ : ℝ) +
        unbiasedSampleVariance p.2 / (Fintype.card ι₂ : ℝ) :=
    add_nonneg (div_nonneg (unbiasedSampleVariance_nonneg p.1) (Nat.cast_nonneg _))
      (div_nonneg (unbiasedSampleVariance_nonneg p.2) (Nat.cast_nonneg _))
  rw [heteroscedasticTwoSampleStdErr_apply]
  exact (hsqrt_le _ hnonneg).trans (by dsimp [bound]; linarith)

/-- Integrability of the Hsu--Scheffé interval length under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem integrable_hsuScheffeUpper_sub_lower
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (α μ₁ μ₂ : ℝ) (σ₁ σ₂ : ℝ) :
    Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ hsuScheffeUpper α p - hsuScheffeLower α p)
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  simp_rw [hsuScheffeUpper_sub_lower]
  exact ((integrable_heteroscedasticTwoSampleStdErr h₁ h₂ μ₁ μ₂).const_mul _).const_mul 2

/-- Integrability of Banerjee's interval length under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem integrable_banerjeeUpper_sub_lower
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (μ₁ μ₂ σ₁ σ₂ : ℝ) :
    Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ banerjeeUpper α p - banerjeeLower α p)
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  refine (integrable_hsuScheffeUpper_sub_lower h₁ h₂ α μ₁ μ₂ σ₁ σ₂).mono'
    (((measurable_banerjeeUpper α).sub (measurable_banerjeeLower α)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  have hnn : 0 ≤ banerjeeUpper α p - banerjeeLower α p := by
    rw [banerjeeUpper_sub_lower]
    exact mul_nonneg zero_le_two (banerjeeHalfWidth_nonneg α p)
  rw [Real.norm_of_nonneg hnn]
  exact banerjeeUpper_sub_lower_le_hsuScheffe h₁ h₂ hα p

/-- **Banerjee's (1960) strict expected-length domination theorem (Bochner integral)**: whenever
`2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `|ι₁| ≠ |ι₂|`, and `α ∈ (0, 1)`, Banerjee's interval has strictly smaller
expected length than the Hsu--Scheffé interval at every parameter tuple `(μ₁, μ₂, σ₁, σ₂)` with
`σ₁, σ₂ > 0`. -/
theorem integral_banerjee_length_lt_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (hne : Fintype.card ι₁ ≠ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∫ p : (ι₁ → ℝ) × (ι₂ → ℝ), (banerjeeUpper α p - banerjeeLower α p)
        ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ <
      ∫ p : (ι₁ → ℝ) × (ι₂ → ℝ), (hsuScheffeUpper α p - hsuScheffeLower α p)
        ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ := by
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let diff : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦
    (hsuScheffeUpper α p - hsuScheffeLower α p) - (banerjeeUpper α p - banerjeeLower α p)
  have hlt_ae := ae_banerjeeUpper_sub_lower_lt_hsuScheffe h₁ h₂ hne hα μ₁ μ₂ hσ₁ hσ₂
  have hdiff_nn : 0 ≤ᵐ[P] diff := by
    filter_upwards [hlt_ae] with p hp
    exact (sub_pos.mpr hp).le
  have hdiff_supp : 0 < P (Function.support diff) := by
    have huniv : Function.support diff =ᵐ[P] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hlt_ae)
      intro hlt
      exact hp (ne_of_gt (sub_pos.mpr hlt))
    rw [measure_congr huniv, measure_univ]
    exact zero_lt_one
  have hint_hs := integrable_hsuScheffeUpper_sub_lower h₁ h₂ α μ₁ μ₂ σ₁ σ₂
  have hint_b := integrable_banerjeeUpper_sub_lower h₁ h₂ (Ioo_subset_Ioc_self hα) μ₁ μ₂ σ₁ σ₂
  have hpos_int : 0 < ∫ p : (ι₁ → ℝ) × (ι₂ → ℝ), diff p ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hint_hs.sub hint_b)).mpr hdiff_supp
  rw [integral_sub hint_hs hint_b] at hpos_int
  linarith

/-- **Banerjee's (1960) strict expected-length domination theorem (`lintegral`)**: whenever
`2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `|ι₁| ≠ |ι₂|`, and `α ∈ (0, 1)`, Banerjee's interval has strictly smaller
`ENNReal` expected length than the Hsu--Scheffé interval at every `(μ₁, μ₂, σ₁, σ₂)` with
`σ₁, σ₂ > 0`. -/
theorem lintegral_banerjee_length_lt_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (hne : Fintype.card ι₁ ≠ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∫⁻ p : (ι₁ → ℝ) × (ι₂ → ℝ), ENNReal.ofReal (banerjeeUpper α p - banerjeeLower α p)
        ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ <
      ∫⁻ p : (ι₁ → ℝ) × (ι₂ → ℝ), ENNReal.ofReal (hsuScheffeUpper α p - hsuScheffeLower α p)
        ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ := by
  let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hint_hs := integrable_hsuScheffeUpper_sub_lower h₁ h₂ α μ₁ μ₂ σ₁ σ₂
  have hint_b := integrable_banerjeeUpper_sub_lower h₁ h₂ (Ioo_subset_Ioc_self hα) μ₁ μ₂ σ₁ σ₂
  have hnn_b : 0 ≤ᵐ[P] fun p ↦ banerjeeUpper α p - banerjeeLower α p := ae_of_all _ fun p ↦ by
    change 0 ≤ banerjeeUpper α p - banerjeeLower α p
    rw [banerjeeUpper_sub_lower]
    exact mul_nonneg zero_le_two (banerjeeHalfWidth_nonneg α p)
  have hnn_hs : 0 ≤ᵐ[P] fun p ↦ hsuScheffeUpper α p - hsuScheffeLower α p := ae_of_all _ fun p ↦ by
    change 0 ≤ hsuScheffeUpper α p - hsuScheffeLower α p
    have hle := hsuScheffeLower_le_upper h₁ h₂ (Ioo_subset_Ioc_self hα) p
    linarith
  have hlt := integral_banerjee_length_lt_hsuScheffe h₁ h₂ hne hα μ₁ μ₂ hσ₁ hσ₂
  have hpos_hs : 0 < ∫ p, (hsuScheffeUpper α p - hsuScheffeLower α p) ∂P := by
    have hnn_b_int : 0 ≤ ∫ p, (banerjeeUpper α p - banerjeeLower α p) ∂P :=
      integral_nonneg_of_ae hnn_b
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint_b hnn_b,
    ← ofReal_integral_eq_lintegral_ofReal hint_hs hnn_hs]
  exact ENNReal.ofReal_lt_ofReal_iff hpos_hs |>.mpr hlt

/-- **Inadmissibility of the Hsu--Scheffé interval for unequal sample sizes**: whenever
`2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `|ι₁| ≠ |ι₂|`, and `α ∈ (0, 1)`, there exists a uniformly valid
level-`(1 - α)` two-sample mean-difference interval estimator `(l, u)` whose expected length is
strictly smaller than that of `(hsuScheffeLower α, hsuScheffeUpper α)` for every parameter tuple
`(μ₁, μ₂, σ₁, σ₂)` with `σ₁, σ₂ > 0`. -/
theorem exists_uniformlyValid_shorter_than_hsuScheffe
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (hne : Fintype.card ι₁ ≠ Fintype.card ι₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (l u : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ),
      IsUniformlyValidTwoSampleMeanDiffInterval α l u ∧
      (∀ p, u p - l p ≤ hsuScheffeUpper α p - hsuScheffeLower α p) ∧
      ∀ μ₁ μ₂ σ₁ σ₂ : ℝ, 0 < σ₁ → 0 < σ₂ →
        let P := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
        ∫⁻ p, ENNReal.ofReal (u p - l p) ∂P <
          ∫⁻ p, ENNReal.ofReal (hsuScheffeUpper α p - hsuScheffeLower α p) ∂P :=
  ⟨banerjeeLower α, banerjeeUpper α,
    isUniformlyValidTwoSampleMeanDiffInterval_banerjee h₁ h₂ hα,
    banerjeeUpper_sub_lower_le_hsuScheffe h₁ h₂ (Ioo_subset_Ioc_self hα),
    fun μ₁ μ₂ _ _ hσ₁ hσ₂ ↦ lintegral_banerjee_length_lt_hsuScheffe h₁ h₂ hne hα μ₁ μ₂ hσ₁ hσ₂⟩

end LengthDomination

end PaperLib.Statistics.TwoSampleTest

end
