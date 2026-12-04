module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.TwoSampleTest.PooledVariance
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.StudentT.Cdf
public import TauCeti.Probability.Distributions.StudentT.ChiSquared
public import TauCeti.Probability.Distributions.StudentT.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Heteroscedastic Two-Sample $t$-Statistics and Behrens--Fisher Scale Mixtures

Welch's heteroscedastic two-sample $t$-statistic `ProbabilityTheory.welchTStatistic`, the
heteroscedastic two-sample Gaussian product law
`ProbabilityTheory.heteroscedasticTwoSampleGaussianMeasure`, the Behrens--Fisher chi-squared
scale-mixture measure `ProbabilityTheory.behrensFisherMixMeasure` and its auxiliary joint pair
`ProbabilityTheory.behrensFisherAuxPairMeasure`, the explicit Gaussian-precision mixture density
`ProbabilityTheory.behrensFisherMixPDF`, exact finite-sample distributional reductions under
independent heteroscedastic Gaussian sampling, boundary total-variation (Scheffé) and weak
convergence as the variance-ratio weight approaches $0$ or $1$, and distinctness of Student-$t$
laws across distinct positive integer degrees of freedom.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.heteroscedasticTwoSampleStdErr`, `ProbabilityTheory.welchTStatistic`,
  `ProbabilityTheory.heteroscedasticTwoSampleGaussianMeasure`,
  `ProbabilityTheory.varianceRatioWeight`, `ProbabilityTheory.sampleVarianceRatio`.
- `ProbabilityTheory.behrensFisherMixDenom`, `ProbabilityTheory.behrensFisherMixMeasure`,
  `ProbabilityTheory.behrensFisherAuxPairMeasure`, `ProbabilityTheory.behrensFisherMixPDF`,
  `ProbabilityTheory.behrensFisherMixMeasure_eq_withDensity`,
  `ProbabilityTheory.isProbabilityMeasure_behrensFisherMixMeasure`,
  `ProbabilityTheory.nullSingletonClass_behrensFisherMixMeasure`,
  `ProbabilityTheory.isNegInvariant_behrensFisherMixMeasure`,
  `ProbabilityTheory.behrensFisherMixMeasure_one`,
  `ProbabilityTheory.behrensFisherMixMeasure_zero`,
  `ProbabilityTheory.behrensFisherMixMeasure_swap`,
  `ProbabilityTheory.behrensFisherMixMeasure_half_eq`.
- `ProbabilityTheory.ae_pos_unbiasedSampleVariance_heteroscedastic`,
  `ProbabilityTheory.ae_pos_heteroscedasticTwoSampleStdErr`,
  `ProbabilityTheory.ae_pos_sampleVarianceRatio`,
  `ProbabilityTheory.hasLaw_welchTStatistic_heteroscedasticTwoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_welchTStatistic_sub_swap_heteroscedasticTwoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_welchTStatistic_pair_heteroscedasticTwoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_welchTStatistic_sub_swap_pair_heteroscedasticTwoSampleGaussianMeasure`.
- `ProbabilityTheory.tendsto_behrensFisherMixPDF_one`,
  `ProbabilityTheory.tendsto_behrensFisherMixPDF_zero`,
  `ProbabilityTheory.tendsto_integral_abs_sub_behrensFisherMixPDF_one`,
  `ProbabilityTheory.tendsto_integral_abs_sub_behrensFisherMixPDF_zero`,
  `ProbabilityTheory.abs_measureReal_behrensFisherMixMeasure_sub_studentTMeasure_le`,
  `ProbabilityTheory.tendsto_measureReal_behrensFisherMixMeasure_one`,
  `ProbabilityTheory.tendsto_measureReal_behrensFisherMixMeasure_zero`,
  `ProbabilityTheory.tendsto_probabilityMeasure_behrensFisherMixMeasure_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_behrensFisherMixMeasure_zero`,
  `ProbabilityTheory.studentTMeasure_ne_of_nat_ne`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section HeteroscedasticDefinitions

/-- Product measure `(∏_{i : ι₁} N(μ₁, v₁)) ⊗ (∏_{j : ι₂} N(μ₂, v₂))` of two independent
heteroscedastic Gaussian samples of sizes `Fintype.card ι₁` and `Fintype.card ι₂`. -/
def heteroscedasticTwoSampleGaussianMeasure (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
  (Measure.pi fun _ : ι₁ ↦ gaussianReal μ₁ v₁).prod (Measure.pi fun _ : ι₂ ↦ gaussianReal μ₂ v₂)

/-- Definitional unfolding of `ProbabilityTheory.heteroscedasticTwoSampleGaussianMeasure`. -/
theorem heteroscedasticTwoSampleGaussianMeasure_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ v₁ v₂ =
      (Measure.pi fun _ : ι₁ ↦ gaussianReal μ₁ v₁).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal μ₂ v₂) := by rfl

/-- `ProbabilityTheory.heteroscedasticTwoSampleGaussianMeasure` is a probability measure. -/
instance isProbabilityMeasure_heteroscedasticTwoSampleGaussianMeasure
    (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ v₁ v₂) := by
  rw [heteroscedasticTwoSampleGaussianMeasure_def]; infer_instance

/-- Variance-ratio weight `(σ₁² / n₁) / (σ₁² / n₁ + σ₂² / n₂)` governing the Behrens--Fisher
scale mixture of two independent heteroscedastic Gaussian samples. -/
def varianceRatioWeight (n₁ n₂ : ℕ) (σ₁ σ₂ : ℝ) : ℝ :=
  (σ₁ ^ 2 / (n₁ : ℝ)) / (σ₁ ^ 2 / (n₁ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ))

/-- Unapplied definitional unfolding of `ProbabilityTheory.varianceRatioWeight`. -/
theorem varianceRatioWeight_def :
    varianceRatioWeight = fun (n₁ n₂ : ℕ) (σ₁ σ₂ : ℝ) ↦
      (σ₁ ^ 2 / (n₁ : ℝ)) / (σ₁ ^ 2 / (n₁ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ)) := by rfl

/-- Pointwise unfolding of `ProbabilityTheory.varianceRatioWeight`. -/
@[grind =]
theorem varianceRatioWeight_apply (n₁ n₂ : ℕ) (σ₁ σ₂ : ℝ) :
    varianceRatioWeight n₁ n₂ σ₁ σ₂ =
      (σ₁ ^ 2 / (n₁ : ℝ)) / (σ₁ ^ 2 / (n₁ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ)) := by rfl

/-- For positive sample sizes and standard deviations, `varianceRatioWeight n₁ n₂ σ₁ σ₂` lies in
`(0, 1)`. -/
theorem varianceRatioWeight_mem_Ioo {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    varianceRatioWeight n₁ n₂ σ₁ σ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn₁ : (0 : ℝ) < n₁ := Nat.cast_pos.mpr h₁
  have hn₂ : (0 : ℝ) < n₂ := Nat.cast_pos.mpr h₂
  have ha : 0 < σ₁ ^ 2 / (n₁ : ℝ) := by positivity
  have hb : 0 < σ₂ ^ 2 / (n₂ : ℝ) := by positivity
  rw [varianceRatioWeight_apply]
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right _ hb)⟩

/-- Complementary weight identity
`1 - varianceRatioWeight n₁ n₂ σ₁ σ₂ = varianceRatioWeight n₂ n₁ σ₂ σ₁`. -/
theorem one_sub_varianceRatioWeight {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    1 - varianceRatioWeight n₁ n₂ σ₁ σ₂ = varianceRatioWeight n₂ n₁ σ₂ σ₁ := by
  have hn₁ : (0 : ℝ) < n₁ := Nat.cast_pos.mpr h₁
  have hn₂ : (0 : ℝ) < n₂ := Nat.cast_pos.mpr h₂
  have hsum : σ₁ ^ 2 / (n₁ : ℝ) + σ₂ ^ 2 / (n₂ : ℝ) ≠ 0 := by positivity
  rw [varianceRatioWeight_apply, varianceRatioWeight_apply, add_comm (σ₂ ^ 2 / (n₂ : ℝ))]
  field_simp [hsum]; ring

section SampleStatistics

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Heteroscedastic (Welch) two-sample standard error
`√(unbiasedSampleVariance x / |ι₁| + unbiasedSampleVariance y / |ι₂|)`. -/
def heteroscedasticTwoSampleStdErr (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  √(unbiasedSampleVariance x / (Fintype.card ι₁ : ℝ) +
    unbiasedSampleVariance y / (Fintype.card ι₂ : ℝ))

/-- Unapplied definitional unfolding of `ProbabilityTheory.heteroscedasticTwoSampleStdErr`. -/
theorem heteroscedasticTwoSampleStdErr_def :
    (heteroscedasticTwoSampleStdErr : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
      √(unbiasedSampleVariance x / (Fintype.card ι₁ : ℝ) +
        unbiasedSampleVariance y / (Fintype.card ι₂ : ℝ)) := by rfl

/-- Pointwise unfolding of `ProbabilityTheory.heteroscedasticTwoSampleStdErr`. -/
@[grind =]
theorem heteroscedasticTwoSampleStdErr_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    heteroscedasticTwoSampleStdErr x y =
      √(unbiasedSampleVariance x / (Fintype.card ι₁ : ℝ) +
        unbiasedSampleVariance y / (Fintype.card ι₂ : ℝ)) := by rfl

/-- Nonnegativity of `ProbabilityTheory.heteroscedasticTwoSampleStdErr`. -/
theorem heteroscedasticTwoSampleStdErr_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    0 ≤ heteroscedasticTwoSampleStdErr x y := Real.sqrt_nonneg _

/-- Symmetry of `ProbabilityTheory.heteroscedasticTwoSampleStdErr` under sample swap. -/
theorem heteroscedasticTwoSampleStdErr_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    heteroscedasticTwoSampleStdErr y x = heteroscedasticTwoSampleStdErr x y := by
  rw [heteroscedasticTwoSampleStdErr_apply, heteroscedasticTwoSampleStdErr_apply, add_comm]

/-- Positivity of `ProbabilityTheory.heteroscedasticTwoSampleStdErr` when both samples are
nonempty and at least one has positive unbiased sample variance. -/
theorem heteroscedasticTwoSampleStdErr_pos {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hv : 0 < unbiasedSampleVariance x ∨ 0 < unbiasedSampleVariance y) :
    0 < heteroscedasticTwoSampleStdErr x y := by
  rw [heteroscedasticTwoSampleStdErr_apply, Real.sqrt_pos]
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr h₁
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr h₂
  rcases hv with hx | hy
  · exact add_pos_of_pos_of_nonneg (div_pos hx hn₁)
      (div_nonneg (unbiasedSampleVariance_nonneg y) hn₂.le)
  · exact add_pos_of_nonneg_of_pos (div_nonneg (unbiasedSampleVariance_nonneg x) hn₁.le)
      (div_pos hy hn₂)

/-- Joint measurability of `ProbabilityTheory.heteroscedasticTwoSampleStdErr`. -/
@[fun_prop]
theorem measurable_heteroscedasticTwoSampleStdErr :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ heteroscedasticTwoSampleStdErr p.1 p.2) := by
  simp_rw [heteroscedasticTwoSampleStdErr_apply]
  exact (((measurable_unbiasedSampleVariance.comp measurable_fst).div_const _).add
    ((measurable_unbiasedSampleVariance.comp measurable_snd).div_const _)).sqrt

/-- Shifted Welch heteroscedastic two-sample $t$-statistic
`(sampleMean x - sampleMean y - θ₀) / heteroscedasticTwoSampleStdErr x y`, defaulting to `0` when
the standard error vanishes. -/
def welchTStatistic (θ₀ : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleMean x - sampleMean y - θ₀) / heteroscedasticTwoSampleStdErr x y

/-- Unapplied definitional unfolding of `ProbabilityTheory.welchTStatistic`. -/
theorem welchTStatistic_def (θ₀ : ℝ) :
    (welchTStatistic θ₀ : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
      (sampleMean x - sampleMean y - θ₀) / heteroscedasticTwoSampleStdErr x y := by rfl

/-- Pointwise unfolding of `ProbabilityTheory.welchTStatistic`. -/
@[grind =]
theorem welchTStatistic_apply (θ₀ : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    welchTStatistic θ₀ x y =
      (sampleMean x - sampleMean y - θ₀) / heteroscedasticTwoSampleStdErr x y := by rfl

/-- Antisymmetry of `ProbabilityTheory.welchTStatistic` under sample swap and shift negation. -/
theorem welchTStatistic_swap (θ₀ : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    welchTStatistic (-θ₀) y x = -welchTStatistic θ₀ x y := by
  rw [welchTStatistic_apply, welchTStatistic_apply, heteroscedasticTwoSampleStdErr_comm,
    show sampleMean y - sampleMean x - -θ₀ = -(sampleMean x - sampleMean y - θ₀) by ring, neg_div]

/-- Joint measurability of `ProbabilityTheory.welchTStatistic θ₀`. -/
@[fun_prop]
theorem measurable_welchTStatistic (θ₀ : ℝ) :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ welchTStatistic θ₀ p.1 p.2) := by
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  simp_rw [welchTStatistic_apply]
  exact (((hm₁.comp measurable_fst).sub (hm₂.comp measurable_snd)).sub measurable_const).div
    measurable_heteroscedasticTwoSampleStdErr

/-- Sample variance ratio `(|ι₁| * unbiasedSampleVariance y) / (|ι₂| * unbiasedSampleVariance x)`.
-/
def sampleVarianceRatio (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ((Fintype.card ι₁ : ℝ) * unbiasedSampleVariance y) /
    ((Fintype.card ι₂ : ℝ) * unbiasedSampleVariance x)

/-- Unapplied definitional unfolding of `ProbabilityTheory.sampleVarianceRatio`. -/
theorem sampleVarianceRatio_def :
    (sampleVarianceRatio : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
      ((Fintype.card ι₁ : ℝ) * unbiasedSampleVariance y) /
        ((Fintype.card ι₂ : ℝ) * unbiasedSampleVariance x) := by rfl

/-- Pointwise unfolding of `ProbabilityTheory.sampleVarianceRatio`. -/
@[grind =]
theorem sampleVarianceRatio_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleVarianceRatio x y =
      ((Fintype.card ι₁ : ℝ) * unbiasedSampleVariance y) /
        ((Fintype.card ι₂ : ℝ) * unbiasedSampleVariance x) := by rfl

/-- Joint measurability of `ProbabilityTheory.sampleVarianceRatio`. -/
@[fun_prop]
theorem measurable_sampleVarianceRatio :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ sampleVarianceRatio p.1 p.2) := by
  simp_rw [sampleVarianceRatio_apply]
  exact (measurable_const.mul (measurable_unbiasedSampleVariance.comp measurable_snd)).div
    (measurable_const.mul (measurable_unbiasedSampleVariance.comp measurable_fst))

end SampleStatistics
end HeteroscedasticDefinitions

section BehrensFisherMixture

private lemma isFiniteMeasure_chiSquaredMeasure (k : ℝ) :
    IsFiniteMeasure (chiSquaredMeasure k) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [chiSquaredMeasure_of_neg hk]; infer_instance
  · have _ := isProbabilityMeasure_chiSquaredMeasure hk; infer_instance

/-- Convex combination `ξ * (q.1 / ν₁) + (1 - ξ) * (q.2 / ν₂)` appearing inside the square-root
denominator of the Behrens--Fisher scale mixture. -/
def behrensFisherMixDenom (ν₁ ν₂ ξ : ℝ) (q : ℝ × ℝ) : ℝ :=
  ξ * (q.1 / ν₁) + (1 - ξ) * (q.2 / ν₂)

/-- Unapplied definitional unfolding of `ProbabilityTheory.behrensFisherMixDenom`. -/
theorem behrensFisherMixDenom_def (ν₁ ν₂ ξ : ℝ) :
    behrensFisherMixDenom ν₁ ν₂ ξ = fun q : ℝ × ℝ ↦ ξ * (q.1 / ν₁) + (1 - ξ) * (q.2 / ν₂) := by
  rfl

/-- Pointwise unfolding of `ProbabilityTheory.behrensFisherMixDenom`. -/
@[simp, grind =]
theorem behrensFisherMixDenom_apply (ν₁ ν₂ ξ : ℝ) (q : ℝ × ℝ) :
    behrensFisherMixDenom ν₁ ν₂ ξ q = ξ * (q.1 / ν₁) + (1 - ξ) * (q.2 / ν₂) := by rfl

/-- Measurability of `ProbabilityTheory.behrensFisherMixDenom ν₁ ν₂ ξ`. -/
@[fun_prop]
theorem measurable_behrensFisherMixDenom (ν₁ ν₂ ξ : ℝ) :
    Measurable (behrensFisherMixDenom ν₁ ν₂ ξ) := by
  rw [behrensFisherMixDenom_def]; fun_prop

/-- Positivity of `behrensFisherMixDenom` for positive degrees of freedom, `ξ ∈ [0, 1]`, and
strictly positive chi-squared coordinates. -/
theorem behrensFisherMixDenom_pos {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) :
    0 < behrensFisherMixDenom ν₁ ν₂ ξ q := by
  rw [behrensFisherMixDenom_apply]
  have h1 : 0 < q.1 / ν₁ := div_pos hq₁ hν₁
  have h2 : 0 < q.2 / ν₂ := div_pos hq₂ hν₂
  rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
  · simpa using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos hξ0 h1) (mul_nonneg (sub_nonneg.mpr hξ.2) h2.le)

private lemma behrensFisherMixDenom_le_add {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) :
    behrensFisherMixDenom ν₁ ν₂ ξ q ≤ q.1 / ν₁ + q.2 / ν₂ := by
  rw [behrensFisherMixDenom_apply]
  have h1 : 0 ≤ q.1 / ν₁ := div_nonneg hq₁ hν₁.le
  have h2 : 0 ≤ q.2 / ν₂ := div_nonneg hq₂ hν₂.le
  have hξ1 : 1 - ξ ≤ 1 := by linarith [hξ.1]
  nlinarith [hξ.2]

/-- Behrens--Fisher scale-mixture law: the distribution of
`Z / √(ξ * (Q₁ / ν₁) + (1 - ξ) * (Q₂ / ν₂))` where `Z ~ N(0, 1)`, `Q₁ ~ χ²(ν₁)`, and
`Q₂ ~ χ²(ν₂)` are mutually independent. -/
def behrensFisherMixMeasure (ν₁ ν₂ ξ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).map
    (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2))

/-- Definitional unfolding of `ProbabilityTheory.behrensFisherMixMeasure`. -/
theorem behrensFisherMixMeasure_def (ν₁ ν₂ ξ : ℝ) :
    behrensFisherMixMeasure ν₁ ν₂ ξ =
      ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).map
        (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) := by rfl

/-- Joint auxiliary Behrens--Fisher pair law: the distribution of
`(Z / √(ξ * (Q₁ / ν₁) + (1 - ξ) * (Q₂ / ν₂)), (Q₂ / ν₂) / (Q₁ / ν₁))`. -/
def behrensFisherAuxPairMeasure (ν₁ ν₂ ξ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).map
    (fun p : ℝ × ℝ × ℝ ↦
      (p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2), (p.2.2 / ν₂) / (p.2.1 / ν₁)))

/-- Definitional unfolding of `ProbabilityTheory.behrensFisherAuxPairMeasure`. -/
theorem behrensFisherAuxPairMeasure_def (ν₁ ν₂ ξ : ℝ) :
    behrensFisherAuxPairMeasure ν₁ ν₂ ξ =
      ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).map
        (fun p : ℝ × ℝ × ℝ ↦
          (p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2), (p.2.2 / ν₂) / (p.2.1 / ν₁))) := by rfl

/-- The first marginal of `behrensFisherAuxPairMeasure` is `behrensFisherMixMeasure`. -/
theorem behrensFisherAuxPairMeasure_map_fst (ν₁ ν₂ ξ : ℝ) :
    (behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map Prod.fst = behrensFisherMixMeasure ν₁ ν₂ ξ := by
  rw [behrensFisherAuxPairMeasure_def, behrensFisherMixMeasure_def,
    Measure.map_map measurable_fst (by fun_prop)]; rfl

/-- The second marginal of `behrensFisherAuxPairMeasure` is the scaled chi-squared ratio
`(Q₂ / ν₂) / (Q₁ / ν₁)`. -/
theorem behrensFisherAuxPairMeasure_map_snd {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ξ : ℝ) :
    (behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map Prod.snd =
      ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)).map
        (fun q : ℝ × ℝ ↦ (q.2 / ν₂) / (q.1 / ν₁)) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  rw [behrensFisherAuxPairMeasure_def, Measure.map_map measurable_snd (by fun_prop)]
  change (((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).map
    ((fun q : ℝ × ℝ ↦ (q.2 / ν₂) / (q.1 / ν₁)) ∘ Prod.snd)) = _
  rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul]

/-- Explicit Gaussian-precision mixture density of `behrensFisherMixMeasure ν₁ ν₂ ξ`. -/
def behrensFisherMixPDF (ν₁ ν₂ ξ x : ℝ) : ℝ :=
  ∫ q : ℝ × ℝ,
    (if 0 < behrensFisherMixDenom ν₁ ν₂ ξ q then
        √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
          Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
      else 0)
    ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))

/-- Unapplied definitional unfolding of `ProbabilityTheory.behrensFisherMixPDF`. -/
theorem behrensFisherMixPDF_def (ν₁ ν₂ ξ : ℝ) :
    behrensFisherMixPDF ν₁ ν₂ ξ = fun x ↦
      ∫ q : ℝ × ℝ,
        (if 0 < behrensFisherMixDenom ν₁ ν₂ ξ q then
            √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
              Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
          else 0)
        ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)) := by rfl

/-- Pointwise unfolding of `ProbabilityTheory.behrensFisherMixPDF`. -/
@[grind =]
theorem behrensFisherMixPDF_apply (ν₁ ν₂ ξ x : ℝ) :
    behrensFisherMixPDF ν₁ ν₂ ξ x =
      ∫ q : ℝ × ℝ,
        (if 0 < behrensFisherMixDenom ν₁ ν₂ ξ q then
            √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
              Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
          else 0)
        ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)) := by rfl

/-- Nonnegativity of `ProbabilityTheory.behrensFisherMixPDF`. -/
theorem behrensFisherMixPDF_nonneg (ν₁ ν₂ ξ x : ℝ) : 0 ≤ behrensFisherMixPDF ν₁ ν₂ ξ x := by
  rw [behrensFisherMixPDF_apply]
  exact integral_nonneg fun q ↦ by split_ifs <;> positivity

/-- Even symmetry of `ProbabilityTheory.behrensFisherMixPDF`. -/
@[simp]
theorem behrensFisherMixPDF_neg (ν₁ ν₂ ξ x : ℝ) :
    behrensFisherMixPDF ν₁ ν₂ ξ (-x) = behrensFisherMixPDF ν₁ ν₂ ξ x := by
  simp only [behrensFisherMixPDF_apply, neg_sq]

/-- Measurability of `ProbabilityTheory.behrensFisherMixPDF ν₁ ν₂ ξ`. -/
@[fun_prop]
theorem measurable_behrensFisherMixPDF (ν₁ ν₂ ξ : ℝ) :
    Measurable (behrensFisherMixPDF ν₁ ν₂ ξ) := by
  have _ := isFiniteMeasure_chiSquaredMeasure ν₁
  have _ := isFiniteMeasure_chiSquaredMeasure ν₂
  have hpair : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
      if 0 < behrensFisherMixDenom ν₁ ν₂ ξ p.2 then
        √(behrensFisherMixDenom ν₁ ν₂ ξ p.2 / (2 * Real.pi)) *
          Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ p.2) * p.1 ^ 2 / 2)
      else 0) :=
    Measurable.ite
      (measurableSet_lt measurable_const ((measurable_behrensFisherMixDenom ν₁ ν₂ ξ).comp
        measurable_snd)) (by fun_prop) measurable_const
  simpa only [behrensFisherMixPDF_def] using
    (hpair.stronglyMeasurable.integral_prod_right'
      (ν := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))).measurable

/-- `behrensFisherMixMeasure ν₁ ν₂ ξ` is a probability measure whenever `0 ≤ ν₁` and `0 ≤ ν₂`. -/
theorem isProbabilityMeasure_behrensFisherMixMeasure {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (ξ : ℝ) : IsProbabilityMeasure (behrensFisherMixMeasure ν₁ ν₂ ξ) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  rw [behrensFisherMixMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Symmetry under negation of `behrensFisherMixMeasure`. -/
theorem isNegInvariant_behrensFisherMixMeasure {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (ξ : ℝ) : (behrensFisherMixMeasure ν₁ ν₂ ξ).IsNegInvariant := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
  let μ := (gaussianReal 0 1).prod ρ
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)
  let refl : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Prod.map (fun z : ℝ ↦ -z) id
  have hrefl : μ.map refl = μ := by
    rw [← Measure.map_prod_map (gaussianReal 0 1) ρ (by fun_prop) measurable_id,
      gaussianReal_map_neg, neg_zero, Measure.map_id]
  refine ⟨?_⟩
  change (behrensFisherMixMeasure ν₁ ν₂ ξ).map (fun x : ℝ ↦ -x) = behrensFisherMixMeasure ν₁ ν₂ ξ
  rw [behrensFisherMixMeasure_def]
  calc (μ.map f).map (fun x : ℝ ↦ -x)
      = μ.map ((fun x : ℝ ↦ -x) ∘ f) := Measure.map_map (by fun_prop) (by fun_prop)
    _ = μ.map (f ∘ refl) := Measure.map_congr (ae_of_all _ fun ⟨z, q⟩ ↦ by
        simp only [Function.comp_apply, f, refl, Prod.map_apply, id_eq, neg_div])
    _ = (μ.map refl).map f := (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = μ.map f := by rw [hrefl]

/-- Endpoint specialization `ξ = 1`: `behrensFisherMixMeasure ν₁ ν₂ 1 = studentTMeasure ν₁`. -/
theorem behrensFisherMixMeasure_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 ≤ ν₂) :
    behrensFisherMixMeasure ν₁ ν₂ 1 = studentTMeasure ν₁ := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  rw [behrensFisherMixMeasure_def]
  have hcomp : (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ 1 p.2)) =
      (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / ν₁)) ∘ (Prod.map id Prod.fst) := by
    funext p; simp [behrensFisherMixDenom_apply]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map (gaussianReal 0 1) _ measurable_id measurable_fst,
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul,
    map_div_sqrt_chiSquaredMeasure hν₁]

/-- Swap symmetry: `behrensFisherMixMeasure ν₂ ν₁ (1 - ξ) = behrensFisherMixMeasure ν₁ ν₂ ξ`. -/
theorem behrensFisherMixMeasure_swap {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ξ : ℝ) :
    behrensFisherMixMeasure ν₂ ν₁ (1 - ξ) = behrensFisherMixMeasure ν₁ ν₂ ξ := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  rw [behrensFisherMixMeasure_def, behrensFisherMixMeasure_def]
  have hcomp :
      (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₂ ν₁ (1 - ξ) p.2)) =
        (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) ∘
          (Prod.map id Prod.swap) := by
    funext ⟨z, q₁, q₂⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Prod.swap_prod_mk,
      behrensFisherMixDenom_apply]
    congr 2; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map (gaussianReal 0 1) _ measurable_id measurable_swap,
    Measure.map_id, Measure.prod_swap]

/-- Endpoint specialization `ξ = 0`: `behrensFisherMixMeasure ν₁ ν₂ 0 = studentTMeasure ν₂`. -/
theorem behrensFisherMixMeasure_zero {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    behrensFisherMixMeasure ν₁ ν₂ 0 = studentTMeasure ν₂ := by
  rw [← behrensFisherMixMeasure_swap hν₁ hν₂.le 0, sub_zero, behrensFisherMixMeasure_one hν₂ hν₁]

/-- Balanced midpoint specialization:
`behrensFisherMixMeasure ν ν (1 / 2) = studentTMeasure (2 * ν)` for `0 < ν`. -/
theorem behrensFisherMixMeasure_half_eq {ν : ℝ} (hν : 0 < ν) :
    behrensFisherMixMeasure ν ν (1 / 2) = studentTMeasure (2 * ν) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  have _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : 0 ≤ 2 * ν)
  rw [behrensFisherMixMeasure_def]
  have hcomp :
      (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν ν (1 / 2) p.2)) =
        (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / (2 * ν))) ∘ (Prod.map id (fun q : ℝ × ℝ ↦ q.1 + q.2)) := by
    funext ⟨z, q₁, q₂⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, behrensFisherMixDenom_apply]
    congr 2; ring
  have hconv :
      ((chiSquaredMeasure ν).prod (chiSquaredMeasure ν)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) =
        chiSquaredMeasure (2 * ν) := by
    change chiSquaredMeasure ν ∗ chiSquaredMeasure ν = chiSquaredMeasure (2 * ν)
    rw [chiSquaredMeasure_conv_chiSquaredMeasure hν.le hν.le, two_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map (gaussianReal 0 1) _ measurable_id (by fun_prop),
    Measure.map_id, hconv, map_div_sqrt_chiSquaredMeasure (by positivity)]

private lemma ae_pos_prod_chiSquaredMeasure {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∀ᵐ q ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)), 0 < q.1 ∧ 0 < q.2 := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hν₁)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν₂))

private lemma integrable_mixDominator {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    Integrable (fun q : ℝ × ℝ ↦ (√(2 * Real.pi))⁻¹ * √(q.1 / ν₁ + q.2 / ν₂))
      ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  have hint1 : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure ν₁) := by
    simpa [Real.rpow_one] using (integrable_rpow_chiSquaredMeasure_iff hν₁ 1).2 (by linarith)
  have hint2 : Integrable (fun y : ℝ ↦ y) (chiSquaredMeasure ν₂) := by
    simpa [Real.rpow_one] using (integrable_rpow_chiSquaredMeasure_iff hν₂ 1).2 (by linarith)
  have hdom : Integrable (fun q : ℝ × ℝ ↦ (√(2 * Real.pi))⁻¹ * (1 + q.1 / ν₁ + q.2 / ν₂))
      ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)) :=
    (((integrable_const (1 : ℝ)).add ((hint1.comp_fst _).div_const ν₁)).add
      ((hint2.comp_snd _).div_const ν₂)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
  have hu : 0 ≤ q.1 / ν₁ + q.2 / ν₂ := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq : √(q.1 / ν₁ + q.2 / ν₂) ≤ 1 + (q.1 / ν₁ + q.2 / ν₂) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

private lemma mixKernel_le_dominator {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) {q : ℝ × ℝ} (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) :
    ‖if 0 < behrensFisherMixDenom ν₁ ν₂ ξ q then
        √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
          Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
      else 0‖ ≤ (√(2 * Real.pi))⁻¹ * √(q.1 / ν₁ + q.2 / ν₂) := by
  have hd := behrensFisherMixDenom_pos hν₁ hν₂ hξ hq₁ hq₂
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hd).elim), Real.norm_of_nonneg (by positivity),
    Real.sqrt_div hd.le, div_eq_inv_mul]
  have hexp : Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have hsqrt : √(behrensFisherMixDenom ν₁ ν₂ ξ q) ≤ √(q.1 / ν₁ + q.2 / ν₂) :=
    Real.sqrt_le_sqrt (behrensFisherMixDenom_le_add hν₁ hν₂ hξ hq₁.le hq₂.le)
  calc (√(2 * Real.pi))⁻¹ * √(behrensFisherMixDenom ν₁ ν₂ ξ q) *
        Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
      ≤ (√(2 * Real.pi))⁻¹ * √(behrensFisherMixDenom ν₁ ν₂ ξ q) * 1 := by gcongr
    _ = (√(2 * Real.pi))⁻¹ * √(behrensFisherMixDenom ν₁ ν₂ ξ q) := mul_one _
    _ ≤ (√(2 * Real.pi))⁻¹ * √(q.1 / ν₁ + q.2 / ν₂) := by gcongr

private lemma gaussianReal_map_div_sqrt_eq_withDensity {d : ℝ} (hd : 0 < d) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ z / √d) =
      volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal (√(d / (2 * Real.pi)) * Real.exp (-d * x ^ 2 / 2))) := by
  let v : ℝ≥0 := ⟨d⁻¹, inv_nonneg.mpr hd.le⟩
  have hv : v ≠ 0 := fun h ↦ inv_ne_zero hd.ne' (congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) h)
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ z / √d) = gaussianReal 0 v := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1; apply NNReal.coe_injective
    change (1 : ℝ) / (√d) ^ 2 = d⁻¹; rw [Real.sq_sqrt hd.le, one_div]
  rw [hmap, gaussianReal_of_var_ne_zero 0 hv]
  congr 1; funext x; rw [gaussianPDF_def, gaussianPDFReal_def]; dsimp only; congr 1
  have hsqrt : (√(2 * Real.pi * (v : ℝ)))⁻¹ = √(d / (2 * Real.pi)) := by
    change (√(2 * Real.pi * d⁻¹))⁻¹ = √(d / (2 * Real.pi))
    rw [← Real.sqrt_inv, ← div_eq_mul_inv, inv_div]
  have hexp : -(x - 0) ^ 2 / (2 * (v : ℝ)) = -d * x ^ 2 / 2 := by
    change -(x - 0) ^ 2 / (2 * d⁻¹) = -d * x ^ 2 / 2; field_simp [hd.ne']; ring
  rw [hsqrt, hexp]

/-- Density representation of `behrensFisherMixMeasure ν₁ ν₂ ξ` with respect to Lebesgue measure
whenever `0 < ν₁`, `0 < ν₂`, and `ξ ∈ Set.Icc 0 1`. -/
theorem behrensFisherMixMeasure_eq_withDensity {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    behrensFisherMixMeasure ν₁ ν₂ ξ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (behrensFisherMixPDF ν₁ ν₂ ξ x)) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
  let K : (ℝ × ℝ) → ℝ → ℝ := fun q x ↦
    if 0 < behrensFisherMixDenom ν₁ ν₂ ξ q then
      √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
        Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)
    else 0
  have hK_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ K p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const
      ((measurable_behrensFisherMixDenom ν₁ ν₂ ξ).comp measurable_fst))
      (by fun_prop) measurable_const
  have hK_nn : ∀ q x, 0 ≤ K q x := fun q x ↦ by dsimp only [K]; split_ifs <;> positivity
  ext s hs
  rw [behrensFisherMixMeasure_def, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply_symm (hs.preimage (by fun_prop)), withDensity_apply _ hs]
  have hslice : (fun q : ℝ × ℝ ↦
      gaussianReal 0 1 ((fun z : ℝ ↦ (z, q)) ⁻¹'
        ((fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) ⁻¹' s)))
      =ᵐ[ρ] fun q : ℝ × ℝ ↦ ∫⁻ x in s, ENNReal.ofReal (K q x) ∂volume := by
    filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
    have hd := behrensFisherMixDenom_pos hν₁ hν₂ hξ hq₁ hq₂
    have hpre : (fun z : ℝ ↦ (z, q)) ⁻¹'
        ((fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) ⁻¹' s) =
        (fun z : ℝ ↦ z / √(behrensFisherMixDenom ν₁ ν₂ ξ q)) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) hs,
      gaussianReal_map_div_sqrt_eq_withDensity hd, withDensity_apply _ hs]
    exact setLIntegral_congr_fun hs fun x _ ↦ by
      simp only [K, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]
  rw [lintegral_congr_ae hslice,
    lintegral_lintegral_swap (by exact (ENNReal.measurable_ofReal.comp hK_meas).aemeasurable)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hint : Integrable (fun q : ℝ × ℝ ↦ K q x) ρ := by
    refine (integrable_mixDominator hν₁ hν₂).mono'
      (hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
    exact mixKernel_le_dominator hν₁ hν₂ hξ x hq₁ hq₂
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q ↦ hK_nn q x),
    behrensFisherMixPDF_apply]

/-- `behrensFisherMixMeasure ν₁ ν₂ ξ` assigns measure zero to every singleton when `0 < ν₁`,
`0 < ν₂`, and `ξ ∈ Set.Icc 0 1`. -/
theorem nullSingletonClass_behrensFisherMixMeasure {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : NullSingletonClass (behrensFisherMixMeasure ν₁ ν₂ ξ) := by
  rw [behrensFisherMixMeasure_eq_withDensity hν₁ hν₂ hξ]; infer_instance

/-- Continuity of `behrensFisherMixPDF ν₁ ν₂ ξ` for `0 < ν₁`, `0 < ν₂`, and `ξ ∈ Set.Icc 0 1`. -/
theorem continuous_behrensFisherMixPDF {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : Continuous (behrensFisherMixPDF ν₁ ν₂ ξ) := by
  rw [behrensFisherMixPDF_def]
  refine continuous_of_dominated (bound := fun q : ℝ × ℝ ↦
      (√(2 * Real.pi))⁻¹ * √(q.1 / ν₁ + q.2 / ν₂))
    (fun x ↦ (Measurable.ite (measurableSet_lt measurable_const
      (measurable_behrensFisherMixDenom ν₁ ν₂ ξ)) (by fun_prop)
      measurable_const).aestronglyMeasurable)
    (fun x ↦ by
      filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
      exact mixKernel_le_dominator hν₁ hν₂ hξ x hq₁ hq₂)
    (integrable_mixDominator hν₁ hν₂) ?_
  filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
  have hd := behrensFisherMixDenom_pos hν₁ hν₂ hξ hq₁ hq₂
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]; fun_prop

/-- Integrability of `behrensFisherMixPDF ν₁ ν₂ ξ` with respect to Lebesgue measure. -/
theorem integrable_behrensFisherMixPDF {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : Integrable (behrensFisherMixPDF ν₁ ν₂ ξ) := by
  have _ := isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le ξ
  exact integrable_of_eq_withDensity (behrensFisherMixMeasure_eq_withDensity hν₁ hν₂ hξ)
    (measurable_behrensFisherMixPDF ν₁ ν₂ ξ).aemeasurable
    (ae_of_all _ (behrensFisherMixPDF_nonneg ν₁ ν₂ ξ))

/-- Normalization: `∫ x, behrensFisherMixPDF ν₁ ν₂ ξ x = 1` for `0 < ν₁`, `0 < ν₂`, and
`ξ ∈ Set.Icc 0 1`. -/
theorem integral_behrensFisherMixPDF {ν₁ ν₂ ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : ∫ x, behrensFisherMixPDF ν₁ ν₂ ξ x = 1 := by
  have _ := isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le ξ
  have hreal := measureReal_withDensity_ofReal (μ := volume) (s := Set.univ)
    (ae_of_all _ (behrensFisherMixPDF_nonneg ν₁ ν₂ ξ)) MeasurableSet.univ
    (measurable_behrensFisherMixPDF ν₁ ν₂ ξ).aemeasurable
  rw [← behrensFisherMixMeasure_eq_withDensity hν₁ hν₂ hξ, probReal_univ,
    Measure.restrict_univ] at hreal
  exact hreal.symm

/-- Endpoint density identity `behrensFisherMixPDF ν₁ ν₂ 1 x = studentTPDFReal ν₁ x`. -/
theorem behrensFisherMixPDF_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (x : ℝ) :
    behrensFisherMixPDF ν₁ ν₂ 1 x = studentTPDFReal ν₁ x := by
  have hmeas_eq :
      volume.withDensity (fun t ↦ ENNReal.ofReal (behrensFisherMixPDF ν₁ ν₂ 1 t)) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (studentTPDFReal ν₁ t)) := by
    rw [← behrensFisherMixMeasure_eq_withDensity hν₁ hν₂ ⟨zero_le_one, le_rfl⟩,
      behrensFisherMixMeasure_one hν₁ hν₂.le, studentTMeasure_def]
    congr 1; funext t; exact studentTPDF_eq_ofReal ν₁ t
  have hlint_ne_top : ∫⁻ t, ENNReal.ofReal (behrensFisherMixPDF ν₁ ν₂ 1 t) ∂volume ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_behrensFisherMixPDF hν₁ hν₂ ⟨zero_le_one, le_rfl⟩)
      (ae_of_all _ (behrensFisherMixPDF_nonneg ν₁ ν₂ 1))]
    exact ENNReal.ofReal_ne_top
  have hae_enn := (withDensity_eq_iff
      (f := fun t ↦ ENNReal.ofReal (behrensFisherMixPDF ν₁ ν₂ 1 t))
      (g := fun t ↦ ENNReal.ofReal (studentTPDFReal ν₁ t))
      (ENNReal.measurable_ofReal.comp (measurable_behrensFisherMixPDF ν₁ ν₂ 1)).aemeasurable
      (ENNReal.measurable_ofReal.comp (measurable_studentTPDFReal ν₁)).aemeasurable
      hlint_ne_top).mp hmeas_eq
  have hae : behrensFisherMixPDF ν₁ ν₂ 1 =ᵐ[volume] studentTPDFReal ν₁ := by
    filter_upwards [hae_enn] with t ht
    exact (ENNReal.ofReal_eq_ofReal_iff (behrensFisherMixPDF_nonneg ν₁ ν₂ 1 t)
      (studentTPDFReal_nonneg ν₁ t)).mp ht
  have hcont_t : Continuous (studentTPDFReal ν₁) := by
    rw [show studentTPDFReal ν₁ = fun t ↦
        Real.Gamma ((ν₁ + 1) / 2) / (√(ν₁ * Real.pi) * Real.Gamma (ν₁ / 2)) *
          (1 + t ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)) from funext (studentTPDFReal_of_pos hν₁)]
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) fun t ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg t) hν₁.le)).ne')
  exact congrFun ((continuous_behrensFisherMixPDF hν₁ hν₂ ⟨zero_le_one, le_rfl⟩).ae_eq_iff_eq
    volume hcont_t |>.mp hae) x

/-- Swap identity for `behrensFisherMixPDF`. -/
theorem behrensFisherMixPDF_swap {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ξ x : ℝ) :
    behrensFisherMixPDF ν₂ ν₁ (1 - ξ) x = behrensFisherMixPDF ν₁ ν₂ ξ x := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂
  rw [behrensFisherMixPDF_apply, behrensFisherMixPDF_apply,
    ← Measure.prod_swap (μ := chiSquaredMeasure ν₁) (ν := chiSquaredMeasure ν₂),
    integral_map measurable_swap.aemeasurable
      (Measurable.ite (measurableSet_lt measurable_const
        (measurable_behrensFisherMixDenom ν₂ ν₁ (1 - ξ))) (by fun_prop)
        measurable_const).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ⟨q₁, q₂⟩ ↦ ?_)
  have hd : behrensFisherMixDenom ν₂ ν₁ (1 - ξ) (q₂, q₁) =
      behrensFisherMixDenom ν₁ ν₂ ξ (q₁, q₂) := by simp only [behrensFisherMixDenom_apply]; ring
  simp only [Prod.swap_prod_mk, hd]

/-- Endpoint density identity `behrensFisherMixPDF ν₁ ν₂ 0 x = studentTPDFReal ν₂ x`. -/
theorem behrensFisherMixPDF_zero {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (x : ℝ) :
    behrensFisherMixPDF ν₁ ν₂ 0 x = studentTPDFReal ν₂ x := by
  rw [← behrensFisherMixPDF_swap hν₁.le hν₂.le 0 x, sub_zero, behrensFisherMixPDF_one hν₂ hν₁ x]

end BehrensFisherMixture

section FiniteSampleReduction

private lemma unbiasedSampleVariance_eq_sampleSumSqDev_div {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := by
  rw [unbiasedSampleVariance_def, sampleSumSqDev_def]

private lemma card_sub_one_pos {ι : Type*} [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h
  linarith

private lemma map_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let f : (α × β) × (γ × δ) → (α × γ) × (β × δ) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hf : Measurable f := by fun_prop
  rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hf)]
  have hslice (x : α × β) :
      (μ₂.prod ν₂) (Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t))) =
        μ₂ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t) := by
    have hpre : Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by
      ext y; simp [f]
    rw [hpre, Measure.prod_prod]
  simp_rw [hslice]
  have hm_s : Measurable fun a : α ↦ μ₂ (Prod.mk a ⁻¹' s) := measurable_measure_prodMk_left hs
  have hm_t : Measurable fun b : β ↦ ν₂ (Prod.mk b ⁻¹' t) := measurable_measure_prodMk_left ht
  have hm_st : Measurable fun x : α × β ↦ μ₂ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t) :=
    (hm_s.comp measurable_fst).mul (hm_t.comp measurable_snd)
  rw [lintegral_prod _ hm_st.aemeasurable]
  simp_rw [lintegral_const_mul _ hm_t]
  rw [lintegral_mul_const _ hm_s, ← Measure.prod_apply hs, ← Measure.prod_apply ht]

private lemma map_standardizedDiff_prod_gaussianReal {μ₁ μ₂ s : ℝ} (hs : 0 < s)
    {v₁ v₂ : ℝ≥0} (hv : (v₁ : ℝ) + v₂ = s ^ 2) :
    ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)).map
        (fun m : ℝ × ℝ ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s) =
      gaussianReal 0 1 := by
  have hsub : ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)).map
      (Prod.map (fun x : ℝ ↦ x - μ₁) (fun y : ℝ ↦ μ₂ - y)) =
      (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const, gaussianReal_map_const_sub, sub_self, sub_self]
  have hadd : ((gaussianReal (0 : ℝ) v₁).prod (gaussianReal (0 : ℝ) v₂)).map
      (fun q : ℝ × ℝ ↦ q.1 + q.2) = gaussianReal 0 (v₁ + v₂) := by
    change gaussianReal (0 : ℝ) v₁ ∗ gaussianReal (0 : ℝ) v₂ = _
    rw [gaussianReal_conv_gaussianReal, add_zero]
  have hdiv : (gaussianReal (0 : ℝ) (v₁ + v₂)).map (fun u : ℝ ↦ u / s) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1; apply NNReal.coe_injective
    change ((v₁ : ℝ) + v₂) / s ^ 2 = 1; rw [hv, div_self (pow_ne_zero 2 hs.ne')]
  have hcomp : (fun m : ℝ × ℝ ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s) =
      (fun u : ℝ ↦ u / s) ∘ (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun x : ℝ ↦ x - μ₁) (fun y : ℝ ↦ μ₂ - y) := by
    funext m; dsimp only [Function.comp_apply, Prod.map]; congr 1; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hsub, hadd, hdiv]

private lemma map_standardizedTriple_heteroscedastic
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ((sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) /
              √(σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ)),
            (sampleSumSqDev p.1 / σ₁ ^ 2, sampleSumSqDev p.2 / σ₂ ^ 2))) =
      (gaussianReal 0 1).prod
        ((chiSquaredMeasure ((Fintype.card ι₁ : ℝ) - 1)).prod
          (chiSquaredMeasure ((Fintype.card ι₂ : ℝ) - 1))) := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty ι₂ := Fintype.card_pos_iff.mp (by omega)
  let n₁ : ℝ := Fintype.card ι₁; let n₂ : ℝ := Fintype.card ι₂
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr (by omega)
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2 / n₁, by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ₂ ^ 2 / n₂, by positivity⟩
  have _ := isProbabilityMeasure_chiSquaredMeasure (card_sub_one_pos h₁).le
  have _ := isProbabilityMeasure_chiSquaredMeasure (card_sub_one_pos h₂).le
  have _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have _ := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  let f₁ : (ι₁ → ℝ) → ℝ × ℝ := fun x ↦ (sampleMean x, sampleSumSqDev x / σ₁ ^ 2)
  let f₂ : (ι₂ → ℝ) → ℝ × ℝ := fun y ↦ (sampleMean y, sampleSumSqDev y / σ₂ ^ 2)
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hcochran :
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).map (Prod.map f₁ f₂) =
        ((gaussianReal μ₁ v₁).prod (chiSquaredMeasure (n₁ - 1))).prod
          ((gaussianReal μ₂ v₂).prod (chiSquaredMeasure (n₂ - 1))) := by
    rw [heteroscedasticTwoSampleGaussianMeasure_def ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      ← Measure.map_prod_map _ _ hf₁ hf₂,
      map_sampleMean_sampleSumSqDev_pi_gaussianReal μ₁ hσ₁,
      map_sampleMean_sampleSumSqDev_pi_gaussianReal μ₂ hσ₂]
  let swapInner : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  let s : ℝ := √(σ₁ ^ 2 / n₁ + σ₂ ^ 2 / n₂)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hv_sum : (v₁ : ℝ) + v₂ = s ^ 2 := by
    change σ₁ ^ 2 / n₁ + σ₂ ^ 2 / n₂ = (√(σ₁ ^ 2 / n₁ + σ₂ ^ 2 / n₂)) ^ 2
    rw [Real.sq_sqrt (by positivity)]
  let g_num : ℝ × ℝ → ℝ := fun m ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s
  have htarget :
      (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ((sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) / s,
            (sampleSumSqDev p.1 / σ₁ ^ 2, sampleSumSqDev p.2 / σ₂ ^ 2))) =
        Prod.map g_num id ∘ swapInner ∘ Prod.map f₁ f₂ := rfl
  rw [htarget, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hcochran,
    map_prodProdProdComm, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    map_standardizedDiff_prod_gaussianReal hs hv_sum, Measure.map_id]

private lemma heteroscedasticTwoSampleStdErr_eq_mul_sqrt_denom
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    heteroscedasticTwoSampleStdErr x y =
      √(σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ)) *
        √(behrensFisherMixDenom ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)
          (varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂)
          (sampleSumSqDev x / σ₁ ^ 2, sampleSumSqDev y / σ₂ ^ 2)) := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr (by omega)
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr (by omega)
  have hν₁ := card_sub_one_pos h₁; have hν₂ := card_sub_one_pos h₂
  have hS : 0 < σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ) := by positivity
  rw [heteroscedasticTwoSampleStdErr_apply, ← Real.sqrt_mul hS.le]; congr 1
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div, unbiasedSampleVariance_eq_sampleSumSqDev_div,
    behrensFisherMixDenom_apply, one_sub_varianceRatioWeight (by omega) (by omega) hσ₁ hσ₂,
    varianceRatioWeight_apply, varianceRatioWeight_apply]
  have hS' : σ₂ ^ 2 / (Fintype.card ι₂ : ℝ) + σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) ≠ 0 := by
    rw [add_comm]; exact hS.ne'
  field_simp [hn₁.ne', hn₂.ne', hν₁.ne', hν₂.ne', hσ₁.ne', hσ₂.ne', hS.ne', hS']; ring

private lemma sampleVarianceRatio_eq_mul_weight
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleVarianceRatio x y =
      ((sampleSumSqDev y / σ₂ ^ 2 / ((Fintype.card ι₂ : ℝ) - 1)) /
          (sampleSumSqDev x / σ₁ ^ 2 / ((Fintype.card ι₁ : ℝ) - 1))) *
        (1 - varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂) /
        varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂ := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr (by omega)
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr (by omega)
  have hν₁ := card_sub_one_pos h₁; have hν₂ := card_sub_one_pos h₂
  have hS : 0 < σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ) := by positivity
  rw [sampleVarianceRatio_apply, unbiasedSampleVariance_eq_sampleSumSqDev_div,
    unbiasedSampleVariance_eq_sampleSumSqDev_div,
    one_sub_varianceRatioWeight (by omega) (by omega) hσ₁ hσ₂,
    varianceRatioWeight_apply, varianceRatioWeight_apply]
  by_cases hx : sampleSumSqDev x = 0
  · rw [hx]; simp
  · have hS' : σ₂ ^ 2 / (Fintype.card ι₂ : ℝ) + σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) ≠ 0 := by
      rw [add_comm]; exact hS.ne'
    field_simp [hn₁.ne', hn₂.ne', hν₁.ne', hν₂.ne', hσ₁.ne', hσ₂.ne', hS.ne', hS', hx]; ring

/-- Almost-sure positivity of both unbiased sample variances under
`heteroscedasticTwoSampleGaussianMeasure` when `2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `0 < σ₁`, and `0 < σ₂`. -/
theorem ae_pos_unbiasedSampleVariance_heteroscedastic
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ᵐ p ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      0 < unbiasedSampleVariance p.1 ∧ 0 < unbiasedSampleVariance p.2 := by
  have hν₁ := card_sub_one_pos h₁; have hν₂ := card_sub_one_pos h₂
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let μ := heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
    ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  let Q : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ × ℝ := fun p ↦
    (sampleSumSqDev p.1 / σ₁ ^ 2, sampleSumSqDev p.2 / σ₂ ^ 2)
  have hQ_law : HasLaw Q
      ((chiSquaredMeasure ((Fintype.card ι₁ : ℝ) - 1)).prod
        (chiSquaredMeasure ((Fintype.card ι₂ : ℝ) - 1))) μ :=
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp
      ⟨by fun_prop, map_standardizedTriple_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂⟩
  have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hae_Q : ∀ᵐ p ∂μ, 0 < (Q p).1 ∧ 0 < (Q p).2 :=
    (ae_map_iff hQ_law.aemeasurable hset).mp (by
      rw [hQ_law.map_eq]; exact ae_pos_prod_chiSquaredMeasure hν₁ hν₂)
  filter_upwards [hae_Q] with p ⟨hp₁, hp₂⟩
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div, unbiasedSampleVariance_eq_sampleSumSqDev_div]
  exact ⟨div_pos ((div_pos_iff_of_pos_right (sq_pos_of_pos hσ₁)).mp hp₁) hν₁,
    div_pos ((div_pos_iff_of_pos_right (sq_pos_of_pos hσ₂)).mp hp₂) hν₂⟩

/-- Almost-sure positivity of `heteroscedasticTwoSampleStdErr` under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem ae_pos_heteroscedasticTwoSampleStdErr
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ᵐ p ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      0 < heteroscedasticTwoSampleStdErr p.1 p.2 := by
  filter_upwards [ae_pos_unbiasedSampleVariance_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂] with p hp
  exact heteroscedasticTwoSampleStdErr_pos (by omega) (by omega) (Or.inl hp.1)

/-- Almost-sure positivity of `sampleVarianceRatio` under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem ae_pos_sampleVarianceRatio
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ᵐ p ∂heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      0 < sampleVarianceRatio p.1 p.2 := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr (by omega)
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr (by omega)
  filter_upwards [ae_pos_unbiasedSampleVariance_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂] with p hp
  rw [sampleVarianceRatio_apply]; exact div_pos (mul_pos hn₁ hp.2) (mul_pos hn₂ hp.1)

/-- **Joint finite-sample Behrens--Fisher reduction** for
`(welchTStatistic (μ₁ - μ₂) p.1 p.2, sampleVarianceRatio p.1 p.2)` under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem hasLaw_welchTStatistic_pair_heteroscedasticTwoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let ξ := varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        (welchTStatistic (μ₁ - μ₂) p.1 p.2, sampleVarianceRatio p.1 p.2))
      ((behrensFisherAuxPairMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ).map
        (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)))
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  intro ξ
  set ν₁ : ℝ := (Fintype.card ι₁ : ℝ) - 1; set ν₂ : ℝ := (Fintype.card ι₂ : ℝ) - 1
  set s : ℝ := √(σ₁ ^ 2 / (Fintype.card ι₁ : ℝ) + σ₂ ^ 2 / (Fintype.card ι₂ : ℝ))
  have hm₁ : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm₂ : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have htriple : HasLaw
      (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ((sampleMean p.1 - sampleMean p.2 - (μ₁ - μ₂)) / s,
          (sampleSumSqDev p.1 / σ₁ ^ 2, sampleSumSqDev p.2 / σ₂ ^ 2)))
      ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)))
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) :=
    ⟨by fun_prop, map_standardizedTriple_heteroscedastic h₁ h₂ μ₁ μ₂ hσ₁ hσ₂⟩
  have haux : HasLaw
      (fun p : ℝ × ℝ × ℝ ↦
        (p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2), (p.2.2 / ν₂) / (p.2.1 / ν₁)))
      (behrensFisherAuxPairMeasure ν₁ ν₂ ξ)
      ((gaussianReal 0 1).prod ((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂))) :=
    ⟨by fun_prop, (behrensFisherAuxPairMeasure_def ν₁ ν₂ ξ).symm⟩
  have hscale : HasLaw (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ))
      ((behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)))
      (behrensFisherAuxPairMeasure ν₁ ν₂ ξ) := ⟨by fun_prop, rfl⟩
  refine ((hscale.fun_comp haux).fun_comp htriple).congr (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  refine Prod.ext ?_ (sampleVarianceRatio_eq_mul_weight h₁ h₂ hσ₁ hσ₂ p.1 p.2)
  rw [welchTStatistic_apply,
    heteroscedasticTwoSampleStdErr_eq_mul_sqrt_denom h₁ h₂ hσ₁ hσ₂ p.1 p.2, div_div]

/-- **Exact finite-sample Behrens--Fisher law** of `welchTStatistic (μ₁ - μ₂)` under
`heteroscedasticTwoSampleGaussianMeasure`. -/
theorem hasLaw_welchTStatistic_heteroscedasticTwoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ welchTStatistic (μ₁ - μ₂) p.1 p.2)
      (behrensFisherMixMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)
        (varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂))
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  let ξ := varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (behrensFisherMixMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ)
      ((behrensFisherAuxPairMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ).map
        (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ))) :=
    ⟨measurable_fst.aemeasurable, by
      rw [Measure.map_map measurable_fst (by fun_prop)]
      exact behrensFisherAuxPairMeasure_map_fst _ _ _⟩
  exact hfst.fun_comp
    (hasLaw_welchTStatistic_pair_heteroscedasticTwoSampleGaussianMeasure h₁ h₂ μ₁ μ₂ hσ₁ hσ₂)

/-- **Joint finite-sample Behrens--Fisher reduction** for the swapped Welch statistic and
`sampleVarianceRatio`. -/
theorem hasLaw_welchTStatistic_sub_swap_pair_heteroscedasticTwoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let ξ := varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        (welchTStatistic (μ₂ - μ₁) p.2 p.1, sampleVarianceRatio p.1 p.2))
      ((behrensFisherAuxPairMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ).map
        (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)))
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  intro ξ
  set ν₁ : ℝ := (Fintype.card ι₁ : ℝ) - 1; set ν₂ : ℝ := (Fintype.card ι₂ : ℝ) - 1
  have _ := isProbabilityMeasure_chiSquaredMeasure (card_sub_one_pos h₁).le
  have _ := isProbabilityMeasure_chiSquaredMeasure (card_sub_one_pos h₂).le
  have hrefl_aux :
      (behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map (Prod.map (fun z : ℝ ↦ -z) id) =
        behrensFisherAuxPairMeasure ν₁ ν₂ ξ := by
    let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
    let f : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
      (p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2), (p.2.2 / ν₂) / (p.2.1 / ν₁))
    have hrefl_src : ((gaussianReal 0 1).prod ρ).map (Prod.map (fun z : ℝ ↦ -z) id) =
        (gaussianReal 0 1).prod ρ := by
      rw [← Measure.map_prod_map (gaussianReal 0 1) ρ (by fun_prop) measurable_id,
        gaussianReal_map_neg, neg_zero, Measure.map_id]
    rw [behrensFisherAuxPairMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : Prod.map (fun z : ℝ ↦ -z) id ∘ f = f ∘ Prod.map (fun z : ℝ ↦ -z) id := by
      funext ⟨z, q⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, f, neg_div]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hrefl_src]
  have hrefl_scaled :
      ((behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map
          (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ))).map (Prod.map (fun z : ℝ ↦ -z) id) =
        (behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map
          (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomm : Prod.map (fun z : ℝ ↦ -z) id ∘ (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)) =
        (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)) ∘ Prod.map (fun z : ℝ ↦ -z) id := by
      funext ⟨a, b⟩; rfl
    rw [hcomm, ← Measure.map_map (by fun_prop) (by fun_prop), hrefl_aux]
  have hneg : HasLaw (Prod.map (fun z : ℝ ↦ -z) id)
      ((behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ)))
      ((behrensFisherAuxPairMeasure ν₁ ν₂ ξ).map (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ))) :=
    ⟨by fun_prop, hrefl_scaled⟩
  refine (hneg.fun_comp
    (hasLaw_welchTStatistic_pair_heteroscedasticTwoSampleGaussianMeasure
      h₁ h₂ μ₁ μ₂ hσ₁ hσ₂)).congr (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  refine Prod.ext ?_ rfl
  rw [show μ₂ - μ₁ = -(μ₁ - μ₂) by ring, welchTStatistic_swap]

/-- **Exact finite-sample Behrens--Fisher law** of the swapped Welch statistic
`welchTStatistic (μ₂ - μ₁) p.2 p.1` under `heteroscedasticTwoSampleGaussianMeasure`. -/
theorem hasLaw_welchTStatistic_sub_swap_heteroscedasticTwoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ welchTStatistic (μ₂ - μ₁) p.2 p.1)
      (behrensFisherMixMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)
        (varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂))
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) := by
  let ξ := varianceRatioWeight (Fintype.card ι₁) (Fintype.card ι₂) σ₁ σ₂
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (behrensFisherMixMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ)
      ((behrensFisherAuxPairMeasure ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ξ).map
        (fun z : ℝ × ℝ ↦ (z.1, z.2 * (1 - ξ) / ξ))) :=
    ⟨measurable_fst.aemeasurable, by
      rw [Measure.map_map measurable_fst (by fun_prop)]
      exact behrensFisherAuxPairMeasure_map_fst _ _ _⟩
  exact hfst.fun_comp
    (hasLaw_welchTStatistic_sub_swap_pair_heteroscedasticTwoSampleGaussianMeasure
      h₁ h₂ μ₁ μ₂ hσ₁ hσ₂)

end FiniteSampleReduction

section BoundaryConvergence

/-- Pointwise convergence `behrensFisherMixPDF ν₁ ν₂ ξ x → studentTPDFReal ν₁ x` as
`ξ → 1` within `[0, 1]`. -/
theorem tendsto_behrensFisherMixPDF_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (x : ℝ) :
    Tendsto (fun ξ ↦ behrensFisherMixPDF ν₁ ν₂ ξ x) (𝓝[Set.Icc (0 : ℝ) 1] 1)
      (𝓝 (studentTPDFReal ν₁ x)) := by
  rw [← behrensFisherMixPDF_one hν₁ hν₂ x]
  simp_rw [behrensFisherMixPDF_apply]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ ↦ (√(2 * Real.pi))⁻¹ * √(q.1 / ν₁ + q.2 / ν₂))
    (Eventually.of_forall fun ξ ↦ (Measurable.ite (measurableSet_lt measurable_const
      (measurable_behrensFisherMixDenom ν₁ ν₂ ξ)) (by fun_prop)
      measurable_const).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ξ hξ ↦ by
      filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
      exact mixKernel_le_dominator hν₁ hν₂ hξ x hq₁ hq₂)
    (integrable_mixDominator hν₁ hν₂) ?_
  filter_upwards [ae_pos_prod_chiSquaredMeasure hν₁ hν₂] with q ⟨hq₁, hq₂⟩
  have hcont : Continuous (fun ξ : ℝ ↦
      √(behrensFisherMixDenom ν₁ ν₂ ξ q / (2 * Real.pi)) *
        Real.exp (-(behrensFisherMixDenom ν₁ ν₂ ξ q) * x ^ 2 / 2)) := by
    simp_rw [behrensFisherMixDenom_apply]; fun_prop
  have hd1 := behrensFisherMixDenom_pos hν₁ hν₂ ⟨zero_le_one, le_rfl⟩ hq₁ hq₂
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hd1).elim)]
  refine (hcont.tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun ξ hξ ↦ ?_)
  dsimp only
  have hd := behrensFisherMixDenom_pos hν₁ hν₂ hξ hq₁ hq₂
  exact (ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)).symm

/-- Pointwise convergence `behrensFisherMixPDF ν₁ ν₂ ξ x → studentTPDFReal ν₂ x` as
`ξ → 0` within `[0, 1]`. -/
theorem tendsto_behrensFisherMixPDF_zero {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (x : ℝ) :
    Tendsto (fun ξ ↦ behrensFisherMixPDF ν₁ ν₂ ξ x) (𝓝[Set.Icc (0 : ℝ) 1] 0)
      (𝓝 (studentTPDFReal ν₂ x)) := by
  have hmap : Tendsto (fun ξ : ℝ ↦ 1 - ξ) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝[Set.Icc (0 : ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun ξ hξ ↦
      ⟨by linarith [hξ.2], by linarith [hξ.1]⟩⟩
    have h0 : Tendsto (fun ξ : ℝ ↦ 1 - ξ) (𝓝 0) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  exact ((tendsto_behrensFisherMixPDF_one hν₂ hν₁ x).comp hmap).congr fun ξ ↦
    behrensFisherMixPDF_swap hν₁.le hν₂.le ξ x

private lemma scheffe_tendsto_integral_abs_sub {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_nn : ∀ᶠ i in l, ∀ x, 0 ≤ f i x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∀ᶠ i in l, Integrable (f i)) (hg_int : Integrable g)
    (hf_eq : ∀ᶠ i in l, ∫ x, f i x = 1) (hg_eq : ∫ x, g x = 1)
    (htend : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, |f i x - g x|) l (𝓝 0) := by
  have hpos_tend : Tendsto (fun i ↦ ∫ x, max (g x - f i x) 0) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg_int ?_
    · filter_upwards [hf_int] with i hi
      exact (hg_int.aestronglyMeasurable.sub hi.aestronglyMeasurable).sup
        aestronglyMeasurable_const
    · filter_upwards [hf_nn] with i hi
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hi x)) (hg_nn x)
    · refine ae_of_all _ fun x ↦ ?_
      have hsub : Tendsto (fun i ↦ max (g x - f i x) 0) l (𝓝 (max (g x - g x) 0)) :=
        (tendsto_const_nhds.sub (htend x)).max tendsto_const_nhds
      simpa [sub_self] using hsub
  rw [integral_zero] at hpos_tend
  have h2 : Tendsto (fun i ↦ 2 * ∫ x, max (g x - f i x) 0) l (𝓝 0) := by
    simpa [mul_zero] using hpos_tend.const_mul 2
  refine h2.congr' ?_
  filter_upwards [hf_nn, hf_int, hf_eq] with i hnn hi hfi
  have hpt : ∀ x, |f i x - g x| = (f i x - g x) + 2 * max (g x - f i x) 0 := fun x ↦ by
    rcases le_total (f i x) (g x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
  have hmax_int : Integrable (fun x ↦ max (g x - f i x) 0) :=
    hg_int.mono' ((hg_int.aestronglyMeasurable.sub hi.aestronglyMeasurable).sup
      aestronglyMeasurable_const) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hnn x)) (hg_nn x))
  have hfg : Integrable (fun x ↦ f i x - g x) := hi.sub hg_int
  symm; simp_rw [hpt]
  rw [integral_add hfg (hmax_int.const_mul 2), integral_sub hi hg_int,
    integral_const_mul, hfi, hg_eq, sub_self, zero_add]

/-- **Scheffé $L^1$ convergence at $\xi = 1$**:
`∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν₁ x| → 0` as `ξ → 1` in `[0, 1]`. -/
theorem tendsto_integral_abs_sub_behrensFisherMixPDF_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) :
    Tendsto (fun ξ ↦ ∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν₁ x|)
      (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 0) :=
  scheffe_tendsto_integral_abs_sub
    (Eventually.of_forall fun ξ x ↦ behrensFisherMixPDF_nonneg ν₁ ν₂ ξ x)
    (studentTPDFReal_nonneg ν₁)
    (eventually_nhdsWithin_of_forall fun _ hξ ↦ integrable_behrensFisherMixPDF hν₁ hν₂ hξ)
    (integrable_studentTPDFReal ν₁)
    (eventually_nhdsWithin_of_forall fun _ hξ ↦ integral_behrensFisherMixPDF hν₁ hν₂ hξ)
    (integral_studentTPDFReal hν₁) (tendsto_behrensFisherMixPDF_one hν₁ hν₂)

/-- **Scheffé $L^1$ convergence at $\xi = 0$**:
`∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν₂ x| → 0` as `ξ → 0` in `[0, 1]`. -/
theorem tendsto_integral_abs_sub_behrensFisherMixPDF_zero {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) :
    Tendsto (fun ξ ↦ ∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν₂ x|)
      (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 0) :=
  scheffe_tendsto_integral_abs_sub
    (Eventually.of_forall fun ξ x ↦ behrensFisherMixPDF_nonneg ν₁ ν₂ ξ x)
    (studentTPDFReal_nonneg ν₂)
    (eventually_nhdsWithin_of_forall fun _ hξ ↦ integrable_behrensFisherMixPDF hν₁ hν₂ hξ)
    (integrable_studentTPDFReal ν₂)
    (eventually_nhdsWithin_of_forall fun _ hξ ↦ integral_behrensFisherMixPDF hν₁ hν₂ hξ)
    (integral_studentTPDFReal hν₂) (tendsto_behrensFisherMixPDF_zero hν₁ hν₂)

/-- Uniform total-variation bound comparing `behrensFisherMixMeasure ν₁ ν₂ ξ` with
`studentTMeasure ν` on any measurable set `B`. -/
theorem abs_measureReal_behrensFisherMixMeasure_sub_studentTMeasure_le
    {ν₁ ν₂ ν ξ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B) :
    |(behrensFisherMixMeasure ν₁ ν₂ ξ).real B - (studentTMeasure ν).real B| ≤
      ∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν x| := by
  have hint_mix := integrable_behrensFisherMixPDF hν₁ hν₂ hξ
  have hint_t := integrable_studentTPDFReal ν
  have hmix : (behrensFisherMixMeasure ν₁ ν₂ ξ).real B =
      ∫ x in B, behrensFisherMixPDF ν₁ ν₂ ξ x := by
    rw [behrensFisherMixMeasure_eq_withDensity hν₁ hν₂ hξ]
    exact measureReal_withDensity_ofReal
      (ae_of_all _ (behrensFisherMixPDF_nonneg ν₁ ν₂ ξ)) hB
      (measurable_behrensFisherMixPDF ν₁ ν₂ ξ).aemeasurable
  rw [hmix, measureReal_studentTMeasure, ← integral_sub hint_mix.integrableOn hint_t.integrableOn]
  calc |∫ x in B, (behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν x)|
      ≤ ∫ x in B, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν x| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν x)
    _ ≤ ∫ x, |behrensFisherMixPDF ν₁ ν₂ ξ x - studentTPDFReal ν x| :=
      setIntegral_le_integral (hint_mix.sub hint_t).abs (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- Setwise (and total-variation) convergence
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real B → (studentTMeasure ν₁).real B` as `ξ → 1` in `[0, 1]`.
-/
theorem tendsto_measureReal_behrensFisherMixMeasure_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Tendsto (fun ξ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).real B)
      (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 ((studentTMeasure ν₁).real B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using
        abs_measureReal_behrensFisherMixMeasure_sub_studentTMeasure_le hν₁ hν₂ hξ hB)
    (tendsto_integral_abs_sub_behrensFisherMixPDF_one hν₁ hν₂)

/-- Setwise (and total-variation) convergence
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real B → (studentTMeasure ν₂).real B` as `ξ → 0` in `[0, 1]`.
-/
theorem tendsto_measureReal_behrensFisherMixMeasure_zero {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Tendsto (fun ξ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).real B)
      (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 ((studentTMeasure ν₂).real B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ by
      simpa [Real.norm_eq_abs] using
        abs_measureReal_behrensFisherMixMeasure_sub_studentTMeasure_le hν₁ hν₂ hξ hB)
    (tendsto_integral_abs_sub_behrensFisherMixPDF_zero hν₁ hν₂)

/-- Weak convergence in `ProbabilityMeasure ℝ` of `behrensFisherMixMeasure ν₁ ν₂ ξ` to
`studentTMeasure ν₁` as `ξ → 1` in `[0, 1]`. -/
theorem tendsto_probabilityMeasure_behrensFisherMixMeasure_one
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    let _ : ∀ ξ, IsProbabilityMeasure (behrensFisherMixMeasure ν₁ ν₂ ξ) :=
      isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le
    let _ : IsProbabilityMeasure (studentTMeasure ν₁) :=
      isProbabilityMeasure_studentTMeasure hν₁
    Tendsto (fun ξ : ℝ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).toProbabilityMeasure)
      (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (studentTMeasure ν₁).toProbabilityMeasure) := by
  intro _ _
  have _ : NullSingletonClass ((studentTMeasure ν₁).toProbabilityMeasure : Measure ℝ) := by
    change NullSingletonClass (studentTMeasure ν₁); rw [studentTMeasure_def]; infer_instance
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro x
  change Tendsto (fun ξ : ℝ ↦ cdf (behrensFisherMixMeasure ν₁ ν₂ ξ) x)
    (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (cdf (studentTMeasure ν₁) x))
  simp_rw [cdf_eq_real]
  exact tendsto_measureReal_behrensFisherMixMeasure_one hν₁ hν₂ measurableSet_Iic

/-- Weak convergence in `ProbabilityMeasure ℝ` of `behrensFisherMixMeasure ν₁ ν₂ ξ` to
`studentTMeasure ν₂` as `ξ → 0` in `[0, 1]`. -/
theorem tendsto_probabilityMeasure_behrensFisherMixMeasure_zero
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    let _ : ∀ ξ, IsProbabilityMeasure (behrensFisherMixMeasure ν₁ ν₂ ξ) :=
      isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le
    let _ : IsProbabilityMeasure (studentTMeasure ν₂) :=
      isProbabilityMeasure_studentTMeasure hν₂
    Tendsto (fun ξ : ℝ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).toProbabilityMeasure)
      (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (studentTMeasure ν₂).toProbabilityMeasure) := by
  intro _ _
  have _ : NullSingletonClass ((studentTMeasure ν₂).toProbabilityMeasure : Measure ℝ) := by
    change NullSingletonClass (studentTMeasure ν₂); rw [studentTMeasure_def]; infer_instance
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro x
  change Tendsto (fun ξ : ℝ ↦ cdf (behrensFisherMixMeasure ν₁ ν₂ ξ) x)
    (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (cdf (studentTMeasure ν₂) x))
  simp_rw [cdf_eq_real]
  exact tendsto_measureReal_behrensFisherMixMeasure_zero hν₁ hν₂ measurableSet_Iic

/-- Distinct positive natural degrees of freedom produce distinct Student-$t$ probability laws
(distinguished by finiteness of the `min ν₁ ν₂`-th polynomial moment). -/
theorem studentTMeasure_ne_of_nat_ne {ν₁ ν₂ : ℕ} (h₁ : 0 < ν₁) (h₂ : 0 < ν₂) (hne : ν₁ ≠ ν₂) :
    studentTMeasure (ν₁ : ℝ) ≠ studentTMeasure (ν₂ : ℝ) := by
  intro heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ Integrable (fun x : ℝ ↦ x ^ ν₁) (studentTMeasure (ν₁ : ℝ)) := by
      rw [integrable_pow_studentTMeasure_iff (Nat.cast_pos.mpr h₁)]; exact lt_irrefl _
    exact hnot (heq ▸ (integrable_pow_studentTMeasure_iff
      (Nat.cast_pos.mpr h₂) ν₁).mpr (Nat.cast_lt.mpr hlt))
  · have hnot : ¬ Integrable (fun x : ℝ ↦ x ^ ν₂) (studentTMeasure (ν₂ : ℝ)) := by
      rw [integrable_pow_studentTMeasure_iff (Nat.cast_pos.mpr h₂)]; exact lt_irrefl _
    exact hnot (heq.symm ▸ (integrable_pow_studentTMeasure_iff
      (Nat.cast_pos.mpr h₁) ν₂).mpr (Nat.cast_lt.mpr hgt))

end BoundaryConvergence

end ProbabilityTheory
