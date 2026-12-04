module

public import PaperLib.Probability.MonteCarlo.Multilevel.BivariatePowerSum
public import PaperLib.Probability.MonteCarlo.Multilevel.SampleVarianceMoments

import Mathlib.Probability.Independence.Integration

/-!
# Mixed Central Moments, Bivariate Sample Covariance Variance, and Multilevel Variance Estimation

This module establishes the measure-theoretic theory of bivariate sample covariance variance,
unbiased estimation of coupled fine--coarse variance-difference variance, and multilevel
Bessel-variance telescoping estimation:

1. **Mixed central moments and Cauchy--Schwarz bounds** (`ProbabilityTheory.mixedCentralMoment`):
   $\mu_{a,b}(X, Y; \mu) = \int_\Omega (X - \mathbb{E}[X])^a (Y - \mathbb{E}[Y])^b\,\mathrm{d}\mu$,
   with `_def`, `@[simp, grind =]` `_apply`, symmetry, zero-exponent and diagonal reductions to
   `ProbabilityTheory.centralMoment`, identification
   $\mu_{1,1}(X, Y; \mu) = \mathrm{Cov}_\mu(X, Y)$, distributional invariance under paired
   `IdentDistrib`, the Cauchy--Schwarz inequalities $\mu_{1,1}^2 \le \mu_{2,2}$ and
   $\mu_{1,1}^2 \le \mu_{2,0}\mu_{0,2}$ for $X, Y \in L^4(\mu)$, and nonnegativity
   `ProbabilityTheory.bivariateCovPopFactor_mixedCentralMoment_nonneg` for $N \ge 2$.
2. **Expectation, variance, and unbiased variance-factor estimation for sample covariance and
   coupled variance differences**: for independent pairs $(X_n, Y_n)_{n < N}$ in $L^4(\mu)$ with
   common moments (and in particular i.i.d. pairs), unbiasedness of sample covariance
   (`ProbabilityTheory.integral_mcSampleCovariance_eq`), exact sample-covariance variance
   (`ProbabilityTheory.variance_mcSampleCovariance_eq`), coupled variance-difference variance
   (`ProbabilityTheory.variance_sub_mcSampleBesselVariance_eq`) for $N \ge 2$, and unbiasedness of
   `ProbabilityTheory.bivariateCovSampleFactor` and
   `ProbabilityTheory.coupledVarDiffSampleFactor`
   (`ProbabilityTheory.integral_bivariateCovSampleFactor_eq`,
   `ProbabilityTheory.integral_coupledVarDiffSampleFactor_eq_mul_variance`) for $N \ge 4$.
3. **Multilevel Bessel-variance telescoping estimator**
   (`ProbabilityTheory.mlmcVarianceLevelTerm`, `ProbabilityTheory.mlmcVarianceEstimator`,
   `ProbabilityTheory.randomMLMCVarianceLevelTerm`,
   `ProbabilityTheory.randomMLMCVarianceEstimator`): exact expectation telescoping to
   $\mathrm{Var}_\mu(U_{L-1, 0})$ (`ProbabilityTheory.integral_randomMLMCVarianceEstimator_eq`),
   levelwise-independent variance additivity
   (`ProbabilityTheory.variance_randomMLMCVarianceEstimator_eq`), and bias--variance MSE
   decomposition (`ProbabilityTheory.meanSquaredError_randomMLMCVarianceEstimator_eq`), together
   with a concrete four-sample independent Rademacher-pair non-vacuity witness
   (`ProbabilityTheory.exists_iid_four_coupledVariance_witness`).

## Main declarations

- `ProbabilityTheory.mixedCentralMoment`, `ProbabilityTheory.mixedCentralMoment_def`,
  `ProbabilityTheory.mixedCentralMoment_apply`, `ProbabilityTheory.mixedCentralMoment_comm`,
  `ProbabilityTheory.mixedCentralMoment_zero_right`,
  `ProbabilityTheory.mixedCentralMoment_self_eq_centralMoment`,
  `ProbabilityTheory.sq_mixedCentralMoment_one_one_le_two_two`,
  `ProbabilityTheory.sq_mixedCentralMoment_one_one_le_mul`,
  `ProbabilityTheory.bivariateCovPopFactor_mixedCentralMoment_nonneg`
- `ProbabilityTheory.memLp_mcSampleCovariance_two`,
  `ProbabilityTheory.integrable_bivariateCovSampleFactor`,
  `ProbabilityTheory.integrable_coupledVarDiffSampleFactor`,
  `ProbabilityTheory.integral_mcSampleCovariance_eq`,
  `ProbabilityTheory.variance_mcSampleCovariance_eq`,
  `ProbabilityTheory.variance_sub_mcSampleBesselVariance_eq`,
  `ProbabilityTheory.integral_bivariateCovSampleFactor_eq`,
  `ProbabilityTheory.integral_coupledVarDiffSampleFactor_eq_mul_variance`
- `ProbabilityTheory.mlmcVarianceLevelTerm`, `ProbabilityTheory.mlmcVarianceEstimator`,
  `ProbabilityTheory.randomMLMCVarianceLevelTerm`,
  `ProbabilityTheory.randomMLMCVarianceEstimator`,
  `ProbabilityTheory.integral_randomMLMCVarianceEstimator_eq`,
  `ProbabilityTheory.variance_randomMLMCVarianceEstimator_eq`,
  `ProbabilityTheory.meanSquaredError_randomMLMCVarianceEstimator_eq`,
  `ProbabilityTheory.exists_iid_four_coupledVariance_witness`
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory
open scoped ENNReal

/-! ### Mixed central moments and Cauchy--Schwarz bounds -/

section MixedCentralMoments

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- The $(a, b)$-th mixed central moment
$\mu_{a,b}(X, Y; \mu) = \int_\Omega (X(\omega) - \mathbb{E}_\mu[X])^a
(Y(\omega) - \mathbb{E}_\mu[Y])^b\,\mathrm{d}\mu(\omega)$. -/
noncomputable def mixedCentralMoment (X Y : Ω → ℝ) (a b : ℕ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ a * (Y ω - ∫ ω', Y ω' ∂μ) ^ b ∂μ

/-- Definitional expansion of `ProbabilityTheory.mixedCentralMoment`. -/
theorem mixedCentralMoment_def (X Y : Ω → ℝ) (a b : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X Y a b μ =
      ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ a * (Y ω - ∫ ω', Y ω' ∂μ) ^ b ∂μ := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mixedCentralMoment`. -/
@[simp, grind =]
lemma mixedCentralMoment_apply (X Y : Ω → ℝ) (a b : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X Y a b μ =
      ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ a * (Y ω - ∫ ω', Y ω' ∂μ) ^ b ∂μ := by rfl

/-- Symmetry of `ProbabilityTheory.mixedCentralMoment` under exchanging $(X, Y)$ and $(a, b)$. -/
theorem mixedCentralMoment_comm (X Y : Ω → ℝ) (a b : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X Y a b μ = mixedCentralMoment Y X b a μ := by
  simp only [mixedCentralMoment_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- At right exponent $b = 0$, `ProbabilityTheory.mixedCentralMoment` reduces to
`ProbabilityTheory.centralMoment` of $X$. -/
theorem mixedCentralMoment_zero_right (X Y : Ω → ℝ) (a : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X Y a 0 μ = centralMoment X a μ := by
  simp [mixedCentralMoment_apply, centralMoment]

/-- At left exponent $a = 0$, `ProbabilityTheory.mixedCentralMoment` reduces to
`ProbabilityTheory.centralMoment` of $Y$. -/
theorem mixedCentralMoment_zero_left (X Y : Ω → ℝ) (b : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X Y 0 b μ = centralMoment Y b μ := by
  rw [mixedCentralMoment_comm, mixedCentralMoment_zero_right]

/-- On identical random variables $X = Y$, `ProbabilityTheory.mixedCentralMoment` reduces to
`ProbabilityTheory.centralMoment` of order $a + b$. -/
theorem mixedCentralMoment_self_eq_centralMoment (X : Ω → ℝ) (a b : ℕ) (μ : Measure Ω) :
    mixedCentralMoment X X a b μ = centralMoment X (a + b) μ := by
  simp only [mixedCentralMoment_apply, centralMoment, Pi.pow_apply, Pi.sub_apply, pow_add]

/-- At exponents $(1, 1)$, `ProbabilityTheory.mixedCentralMoment` coincides with
`ProbabilityTheory.covariance`. -/
theorem mixedCentralMoment_one_one_eq_covariance (X Y : Ω → ℝ) (μ : Measure Ω) :
    mixedCentralMoment X Y 1 1 μ = cov[X, Y; μ] := by
  simp [mixedCentralMoment_apply, covariance]

/-- Identically distributed pairs of real random variables have equal mixed central moments of
every bi-order $(a, b)$. -/
theorem IdentDistrib.mixedCentralMoment_eq {X₁ Y₁ : Ω → ℝ} {X₂ Y₂ : Ω' → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ ν) (a b : ℕ) :
    mixedCentralMoment X₁ Y₁ a b μ = mixedCentralMoment X₂ Y₂ a b ν := by
  have hx : IdentDistrib X₁ X₂ μ ν := h.comp measurable_fst
  have hy : IdentDistrib Y₁ Y₂ μ ν := h.comp measurable_snd
  let φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - ∫ ω, X₁ ω ∂μ) ^ a * (p.2 - ∫ ω, Y₁ ω ∂μ) ^ b
  have hφ : Measurable φ :=
    ((measurable_fst.sub measurable_const).pow_const a).mul
      ((measurable_snd.sub measurable_const).pow_const b)
  simpa only [mixedCentralMoment_apply, Function.comp_def, φ, hx.integral_eq,
    hy.integral_eq] using (h.comp hφ).integral_eq

private lemma sq_integral_mul_le_mul_integral_sq {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * (∫ ω, f ω ^ 2 ∂μ) +
      2 * t * (∫ ω, f ω * g ω ∂μ) + (∫ ω, g ω ^ 2 ∂μ) := by
    have hnonneg : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * f ω + g ω) ^ 2) =
        fun ω ↦ t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω) + g ω ^ 2 := by ext ω; ring
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) μ := h1.add h2
    rw [hexp, integral_add h12 hg2, integral_add h1 h2, integral_const_mul,
      integral_const_mul] at hnonneg
    exact hnonneg
  set A : ℝ := ∫ ω, f ω ^ 2 ∂μ
  set B : ℝ := ∫ ω, f ω * g ω ∂μ
  set C : ℝ := ∫ ω, g ω ^ 2 ∂μ
  rcases eq_or_lt_of_le (integral_nonneg fun ω ↦ sq_nonneg (f ω) : 0 ≤ A) with hA0 | hA_pos
  · have hA_zero : A = 0 := hA0.symm
    have hB0 : B = 0 := by
      by_contra hB
      have hspec := hquad (-(C + 1) / (2 * B))
      change 0 ≤ _ * A + 2 * _ * B + C at hspec
      rw [hA_zero, mul_zero, zero_add] at hspec
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
        field_simp [h2B]
      rw [hsimp] at hspec
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, hA_zero]; norm_num
  · have hspec := hquad (-B / A)
    change 0 ≤ (-B / A) ^ 2 * A + 2 * (-B / A) * B + C at hspec
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_ne]; ring
    rw [hsimp, div_nonneg_iff] at hspec
    change B ^ 2 ≤ A * C
    rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- On a probability space, for $X, Y \in L^4(\mu)$, Cauchy--Schwarz gives
$\mu_{1,1}(X, Y; \mu)^2 \le \mu_{2,2}(X, Y; \mu)$. -/
theorem sq_mixedCentralMoment_one_one_le_two_two [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    mixedCentralMoment X Y 1 1 μ ^ 2 ≤ mixedCentralMoment X Y 2 2 μ := by
  let U : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂μ
  let V : Ω → ℝ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ
  have hU : MemLp U 4 μ := hX.sub (memLp_const _)
  have hV : MemLp V 4 μ := hY.sub (memLp_const _)
  have hmeas : AEStronglyMeasurable (fun ω ↦ U ω * V ω) μ :=
    hU.aestronglyMeasurable.mul hV.aestronglyMeasurable
  have hUV2 : MemLp (fun ω ↦ U ω * V ω) 2 μ := by
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun ω ↦ (U ω * V ω) ^ 2) = fun ω ↦ U ω * U ω * V ω * V ω := by ext ω; ring
    rw [hsq]
    exact integrable_mul_four_of_memLp_four hU hU hV hV
  have hcs := sq_integral_mul_le_mul_integral_sq hUV2 (memLp_const (1 : ℝ))
  have h1int : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ = 1 := by simp
  rw [h1int, mul_one] at hcs
  simpa only [mixedCentralMoment_apply, pow_one, mul_one, mul_pow, U, V] using hcs

/-- On a probability space, for $X, Y \in L^4(\mu)$, Cauchy--Schwarz gives
$\mu_{1,1}(X, Y; \mu)^2 \le \mu_2(X; \mu) \mu_2(Y; \mu)$. -/
theorem sq_mixedCentralMoment_one_one_le_mul [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    mixedCentralMoment X Y 1 1 μ ^ 2 ≤ centralMoment X 2 μ * centralMoment Y 2 μ := by
  have hU : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) 2 μ :=
    (hX.mono_exponent (by norm_num)).sub (memLp_const _)
  have hV : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) 2 μ :=
    (hY.mono_exponent (by norm_num)).sub (memLp_const _)
  simpa only [mixedCentralMoment_apply, centralMoment, Pi.pow_apply, Pi.sub_apply, pow_one] using
    sq_integral_mul_le_mul_integral_sq hU hV

/-- On a probability space, `ProbabilityTheory.bivariateCovPopFactor` evaluated at the central and
mixed central moments of any $X, Y \in L^4(\mu)$ is nonnegative whenever $N \ge 2$. -/
theorem bivariateCovPopFactor_mixedCentralMoment_nonneg [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    0 ≤ bivariateCovPopFactor N (centralMoment X 2 μ) (centralMoment Y 2 μ)
      (mixedCentralMoment X Y 1 1 μ) (mixedCentralMoment X Y 2 2 μ) :=
  bivariateCovPopFactor_nonneg hN (sq_mixedCentralMoment_one_one_le_two_two hX hY)
    (sq_mixedCentralMoment_one_one_le_mul hX hY)

end MixedCentralMoments

/-! ### Bivariate sample covariance variance and unbiased estimation -/

section BivariateSampleCovarianceMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a probability space, for $X_0, \dots, X_{N-1}, Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the
Bessel-corrected sample covariance $\omega \mapsto s_N(X(\omega), Y(\omega))$ belongs to
$L^2(\mu)$. -/
theorem memLp_mcSampleCovariance_two [IsProbabilityMeasure μ] {N : ℕ}
    {X Y : ℕ → Ω → ℝ} (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    MemLp (fun ω ↦ mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω)) 2 μ := by
  have hmx : MemLp (fun ω ↦ mcSampleMean N (fun n ↦ X n ω)) 4 μ := memLp_mcSampleMean hX
  have hmy : MemLp (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) 4 μ := memLp_mcSampleMean hY
  have hterm : ∀ n ∈ range N, MemLp (fun ω ↦
      (X n ω - mcSampleMean N (fun k ↦ X k ω)) * (Y n ω - mcSampleMean N (fun k ↦ Y k ω))) 2 μ := by
    intro n hn
    have hdx : MemLp (fun ω ↦ X n ω - mcSampleMean N (fun k ↦ X k ω)) 4 μ :=
      (hX n (mem_range.mp hn)).sub hmx
    have hdy : MemLp (fun ω ↦ Y n ω - mcSampleMean N (fun k ↦ Y k ω)) 4 μ :=
      (hY n (mem_range.mp hn)).sub hmy
    have hmeas : AEStronglyMeasurable (fun ω ↦
        (X n ω - mcSampleMean N (fun k ↦ X k ω)) * (Y n ω - mcSampleMean N (fun k ↦ Y k ω))) μ :=
      hdx.aestronglyMeasurable.mul hdy.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun ω ↦ ((X n ω - mcSampleMean N (fun k ↦ X k ω)) *
        (Y n ω - mcSampleMean N (fun k ↦ Y k ω))) ^ 2) =
        fun ω ↦ (X n ω - mcSampleMean N (fun k ↦ X k ω)) *
          (X n ω - mcSampleMean N (fun k ↦ X k ω)) *
          (Y n ω - mcSampleMean N (fun k ↦ Y k ω)) *
          (Y n ω - mcSampleMean N (fun k ↦ Y k ω)) := by ext ω; ring
    rw [hsq]
    exact integrable_mul_four_of_memLp_four hdx hdx hdy hdy
  simpa only [mcSampleCovariance_apply] using
    (memLp_finsetSum (range N) hterm).const_mul (((N : ℝ) - 1)⁻¹)

private lemma integrable_biv_monomials [IsProbabilityMeasure μ] {N : ℕ} {X Y : ℕ → Ω → ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ bivariatePowerSum 2 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 1 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 1 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 2 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 2 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 *
      bivariatePowerSum 2 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
      bivariatePowerSum 1 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ ∧
    Integrable (fun ω ↦ bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 *
      bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2) μ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bivariatePowerSum_apply]
    refine integrable_finsetSum _ fun n hn ↦ ?_
    have hm : (fun ω ↦ X n ω ^ 2 * Y n ω ^ 2) = fun ω ↦ X n ω * X n ω * Y n ω * Y n ω := by
      ext ω; ring
    rw [hm]
    exact integrable_mul_four_of_memLp_four (hX n (mem_range.mp hn)) (hX n (mem_range.mp hn))
      (hY n (mem_range.mp hn)) (hY n (mem_range.mp hn))
  · simp_rw [bivariatePowerSum_one_one_sq_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_mul_four_of_memLp_four (hX i (mem_range.mp hi)) (hY i (mem_range.mp hi))
        (hX j (mem_range.mp hj)) (hY j (mem_range.mp hj))
  · simp_rw [bivariatePowerSum_one_zero_mul_one_two_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_mul_four_of_memLp_four (hX i (mem_range.mp hi)) (hX j (mem_range.mp hj))
        (hY j (mem_range.mp hj)) (hY j (mem_range.mp hj))
  · simp_rw [bivariatePowerSum_zero_one_mul_two_one_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hX j (mem_range.mp hj))
        (hX j (mem_range.mp hj)) (hY j (mem_range.mp hj))
  · simp_rw [bivariatePowerSum_zero_two_mul_two_zero_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY i (mem_range.mp hi))
        (hX j (mem_range.mp hj)) (hX j (mem_range.mp hj))
  · simp_rw [bivariatePowerSum_zero_two_mul_one_zero_sq_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦ integrable_mul_four_of_memLp_four
        (hY i (mem_range.mp hi)) (hY i (mem_range.mp hi))
        (hX j (mem_range.mp hj)) (hX k (mem_range.mp hk))
  · simp_rw [bivariatePowerSum_zero_one_sq_mul_two_zero_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦ integrable_mul_four_of_memLp_four
        (hY i (mem_range.mp hi)) (hY j (mem_range.mp hj))
        (hX k (mem_range.mp hk)) (hX k (mem_range.mp hk))
  · simp_rw [bivariatePowerSum_zero_one_mul_one_zero_mul_one_one_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦ integrable_mul_four_of_memLp_four
        (hY i (mem_range.mp hi)) (hX j (mem_range.mp hj))
        (hX k (mem_range.mp hk)) (hY k (mem_range.mp hk))
  · simp_rw [bivariatePowerSum_zero_one_sq_mul_one_zero_sq_eq]
    exact integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
        integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY j (mem_range.mp hj))
          (hX k (mem_range.mp hk)) (hX l (mem_range.mp hl))

private noncomputable def bivFactorTerm (N : ℕ) (x y : ℕ → ℝ) (r : Fin 9) : ℝ :=
  match r.1 with
  | 0 => (N : ℝ) * (-(N : ℝ) ^ 2 + (N : ℝ) + 2) * bivariatePowerSum 1 1 N x y ^ 2
  | 1 => (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 * bivariatePowerSum 2 2 N x y
  | 2 => (-2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2) *
      (bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 2 N x y)
  | 3 => (N : ℝ) * ((N : ℝ) - 1) *
      (bivariatePowerSum 0 2 N x y * bivariatePowerSum 1 0 N x y ^ 2)
  | 4 => (-(N : ℝ) * ((N : ℝ) - 1)) *
      (bivariatePowerSum 0 2 N x y * bivariatePowerSum 2 0 N x y)
  | 5 => (6 - 4 * (N : ℝ)) *
      (bivariatePowerSum 0 1 N x y ^ 2 * bivariatePowerSum 1 0 N x y ^ 2)
  | 6 => (((N : ℝ) - 1) * (N : ℝ)) *
      (bivariatePowerSum 0 1 N x y ^ 2 * bivariatePowerSum 2 0 N x y)
  | 7 => (-2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2) *
      (bivariatePowerSum 0 1 N x y * bivariatePowerSum 2 1 N x y)
  | 8 => (-2 * (N : ℝ) * (5 - 3 * (N : ℝ))) *
      (bivariatePowerSum 0 1 N x y * bivariatePowerSum 1 0 N x y * bivariatePowerSum 1 1 N x y)
  | _ => 0

private lemma bivariateCovSampleFactor_eq_sum_fin9 (N : ℕ) (x y : ℕ → ℝ) :
    bivariateCovSampleFactor N x y =
      (∑ r : Fin 9, bivFactorTerm N x y r) /
        (((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2 * (N : ℝ)) := by
  rw [bivariateCovSampleFactor_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [bivFactorTerm, Fin.val_zero, Fin.val_succ]
  ring

private lemma integrable_bivFactorTerm [IsProbabilityMeasure μ] {N : ℕ}
    {X Y : ℕ → Ω → ℝ} (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (r : Fin 9) :
    Integrable (fun ω ↦ bivFactorTerm N (fun n ↦ X n ω) (fun n ↦ Y n ω) r) μ := by
  obtain ⟨m22, m11, m1012, m0121, m0220, m0210, m0120, m011011, m0110⟩ :=
    integrable_biv_monomials hX hY
  fin_cases r <;> dsimp only [bivFactorTerm]
  · exact m11.const_mul _
  · exact m22.const_mul _
  · exact m1012.const_mul _
  · exact m0210.const_mul _
  · exact m0220.const_mul _
  · exact m0110.const_mul _
  · exact m0120.const_mul _
  · exact m0121.const_mul _
  · exact m011011.const_mul _

/-- On a probability space, for $X_0, \dots, X_{N-1}, Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the
bivariate sample variance-of-covariance factor $\omega \mapsto
\widehat{V}_{2,N}^{\mathrm{biv}}(X(\omega), Y(\omega))$ is Bochner integrable. -/
theorem integrable_bivariateCovSampleFactor [IsProbabilityMeasure μ] {N : ℕ}
    {X Y : ℕ → Ω → ℝ} (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ bivariateCovSampleFactor N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ := by
  simp_rw [bivariateCovSampleFactor_eq_sum_fin9]
  exact (integrable_finsetSum _ fun r _ ↦ integrable_bivFactorTerm hX hY r).div_const _

/-- On a probability space, for $U_0, \dots, U_{N-1}, V_0, \dots, V_{N-1} \in L^4(\mu)$, the
coupled level-difference variance factor $\omega \mapsto
\widehat{V}_{2,N}^{\mathrm{diff}}(U(\omega), V(\omega))$ is Bochner integrable. -/
theorem integrable_coupledVarDiffSampleFactor [IsProbabilityMeasure μ] {N : ℕ}
    {U V : ℕ → Ω → ℝ} (hU : ∀ n < N, MemLp (U n) 4 μ) (hV : ∀ n < N, MemLp (V n) 4 μ) :
    Integrable (fun ω ↦ coupledVarDiffSampleFactor N (fun n ↦ U n ω) (fun n ↦ V n ω)) μ := by
  simp only [coupledVarDiffSampleFactor_apply]
  exact integrable_bivariateCovSampleFactor
    (fun n hn ↦ (hU n hn).add (hV n hn)) (fun n hn ↦ (hU n hn).sub (hV n hn))

private lemma pair_centered_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} {X Y : ℕ → Ω → ℝ} {mX mY μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hmX : ∀ n < N, ∫ ω, X n ω ∂μ = mX) (hmY : ∀ n < N, ∫ ω, Y n ω ∂μ = mY)
    (h20 : ∀ n < N, centralMoment (X n) 2 μ = μ₂₀)
    (h02 : ∀ n < N, centralMoment (Y n) 2 μ = μ₀₂)
    (h11 : ∀ n < N, mixedCentralMoment (X n) (Y n) 1 1 μ = μ₁₁)
    (h22 : ∀ n < N, mixedCentralMoment (X n) (Y n) 2 2 μ = μ₂₂)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    let Xc : ℕ → Ω → ℝ := fun n ω ↦ X n ω - mX
    let Yc : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - mY
    (∀ n < N, MemLp (Xc n) 4 μ) ∧ (∀ n < N, MemLp (Yc n) 4 μ) ∧
    (∀ n < N, ∫ ω, Xc n ω ∂μ = 0) ∧ (∀ n < N, ∫ ω, Yc n ω ∂μ = 0) ∧
    (∀ n < N, ∫ ω, Xc n ω ^ 2 ∂μ = μ₂₀) ∧ (∀ n < N, ∫ ω, Yc n ω ^ 2 ∂μ = μ₀₂) ∧
    (∀ n < N, ∫ ω, Xc n ω * Yc n ω ∂μ = μ₁₁) ∧
    (∀ n < N, ∫ ω, Xc n ω ^ 2 * Yc n ω ^ 2 ∂μ = μ₂₂) ∧
    iIndepFun (fun i : Fin N ↦ fun ω ↦ (Xc i ω, Yc i ω)) μ := by
  intro Xc Yc
  refine ⟨fun n hn ↦ (hX n hn).sub (memLp_const mX),
    fun n hn ↦ (hY n hn).sub (memLp_const mY), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [integral_sub (integrable_of_memLp_four (hX n hn)) (integrable_const mX), hmX n hn,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  · intro n hn
    rw [integral_sub (integrable_of_memLp_four (hY n hn)) (integrable_const mY), hmY n hn,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  · intro n hn; simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmX n hn] using h20 n hn
  · intro n hn; simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmY n hn] using h02 n hn
  · intro n hn; simpa only [mixedCentralMoment_apply, pow_one, hmX n hn, hmY n hn] using h11 n hn
  · intro n hn; simpa only [mixedCentralMoment_apply, hmX n hn, hmY n hn] using h22 n hn
  · exact hindep.comp (fun _ p ↦ (p.1 - mX, p.2 - mY))
      (fun _ ↦ (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))

private lemma integral_biv_yyxx {N : ℕ} {X Y : ℕ → Ω → ℝ} {μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hX1 : ∀ n < N, ∫ ω, X n ω ∂μ = 0) (hY1 : ∀ n < N, ∫ ω, Y n ω ∂μ = 0)
    (hX2 : ∀ n < N, ∫ ω, X n ω ^ 2 ∂μ = μ₂₀) (hY2 : ∀ n < N, ∫ ω, Y n ω ^ 2 ∂μ = μ₀₂)
    (hXY : ∀ n < N, ∫ ω, X n ω * Y n ω ∂μ = μ₁₁)
    (hX2Y2 : ∀ n < N, ∫ ω, X n ω ^ 2 * Y n ω ^ 2 ∂μ = μ₂₂)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ)
    {i j k l : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N) :
    ∫ ω, Y i ω * Y j ω * X k ω * X l ω ∂μ =
      (if i = j ∧ k = l then (if i = k then μ₂₂ else μ₀₂ * μ₂₀) else 0) +
      (if i = k ∧ j = l ∧ i ≠ j then μ₁₁ ^ 2 else 0) +
      (if i = l ∧ j = k ∧ i ≠ j then μ₁₁ ^ 2 else 0) := by
  let fi : Fin N := ⟨i, hi⟩
  let fj : Fin N := ⟨j, hj⟩
  let fk : Fin N := ⟨k, hk⟩
  let fl : Fin N := ⟨l, hl⟩
  let eX : Fin N → ℕ := fun u ↦ (if u = fk then 1 else 0) + (if u = fl then 1 else 0)
  let eY : Fin N → ℕ := fun u ↦ (if u = fi then 1 else 0) + (if u = fj then 1 else 0)
  have hvan (u : Fin N) (h : (eX u = 1 ∧ eY u = 0) ∨ (eX u = 0 ∧ eY u = 1)) :
      ∫ ω, Y i ω * Y j ω * X k ω * X l ω ∂μ = 0 := by
    have hprod : ∀ ω, Y i ω * Y j ω * X k ω * X l ω =
        ∏ v : Fin N, X v.1 ω ^ eX v * Y v.1 ω ^ eY v := fun ω ↦ by
      have h1 (v : Fin N) : X v.1 ω ^ eX v * Y v.1 ω ^ eY v =
          (Y v.1 ω ^ (if v = fi then 1 else 0) * Y v.1 ω ^ (if v = fj then 1 else 0)) *
          (X v.1 ω ^ (if v = fk then 1 else 0) * X v.1 ω ^ (if v = fl then 1 else 0)) := by
        simp only [eX, eY, pow_add]; ring
      simp_rw [h1, prod_mul_distrib]
      have hsX (w : Fin N) : ∏ v : Fin N, X v.1 ω ^ (if v = w then 1 else 0) = X w.1 ω := by
        rw [prod_eq_single w (fun v _ hvw ↦ by simp [hvw]) (fun hw ↦ absurd (mem_univ w) hw)]; simp
      have hsY (w : Fin N) : ∏ v : Fin N, Y v.1 ω ^ (if v = w then 1 else 0) = Y w.1 ω := by
        rw [prod_eq_single w (fun v _ hvw ↦ by simp [hvw]) (fun hw ↦ absurd (mem_univ w) hw)]; simp
      rw [hsY fi, hsY fj, hsX fk, hsX fl]; ring
    simp_rw [hprod]
    let f : Fin N → ℝ × ℝ → ℝ := fun v p ↦ p.1 ^ eX v * p.2 ^ eY v
    rw [hindep.integral_fun_prod_comp (f := f)
      (fun v ↦ (hX v.1 v.2).aemeasurable.prodMk (hY v.1 v.2).aemeasurable)
      (fun v ↦ ((measurable_fst.pow_const (eX v)).mul
        (measurable_snd.pow_const (eY v))).aestronglyMeasurable)]
    refine prod_eq_zero (mem_univ u) ?_
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simpa only [f, hx, hy, pow_one, pow_zero, mul_one] using hX1 u.1 u.2
    · simpa only [f, hx, hy, pow_one, pow_zero, one_mul] using hY1 u.1 u.2
  have hpair (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b)
      (fa fb : ℝ × ℝ → ℝ) (hfa : Measurable fa) (hfb : Measurable fb) :
      ∫ ω, fa (X a ω, Y a ω) * fb (X b ω, Y b ω) ∂μ =
        (∫ ω, fa (X a ω, Y a ω) ∂μ) * (∫ ω, fb (X b ω, Y b ω) ∂μ) := by
    have hab_fin : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Fin.val h)
    have hma := (hfa.comp_aemeasurable
      ((hX a ha).aemeasurable.prodMk (hY a ha).aemeasurable)).aestronglyMeasurable
    have hmb := (hfb.comp_aemeasurable
      ((hX b hb).aemeasurable.prodMk (hY b hb).aemeasurable)).aestronglyMeasurable
    exact ((hindep.indepFun hab_fin).comp hfa hfb).integral_fun_mul_eq_mul_integral hma hmb
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne k l with rfl | hkl
    · rcases eq_or_ne i k with rfl | hik
      · have heq : (fun ω ↦ Y i ω * Y i ω * X i ω * X i ω) =
            fun ω ↦ X i ω ^ 2 * Y i ω ^ 2 := by ext ω; ring
        rw [heq, hX2Y2 i hi]; simp
      · have heq : (fun ω ↦ Y i ω * Y i ω * X k ω * X k ω) =
            fun ω ↦ (fun p : ℝ × ℝ ↦ p.2 ^ 2) (X i ω, Y i ω) *
              (fun p : ℝ × ℝ ↦ p.1 ^ 2) (X k ω, Y k ω) := by ext ω; ring
        rw [heq, hpair i k hi hk hik (fun p ↦ p.2 ^ 2) (fun p ↦ p.1 ^ 2)
          (measurable_snd.pow_const 2) (measurable_fst.pow_const 2), hY2 i hi, hX2 k hk]
        simp [hik]
    · by_cases hik : i = k
      · subst hik
        have hfl_fk : fl ≠ fk := fun h ↦ hkl (congrArg Fin.val h).symm
        have hfl_fi : fl ≠ fi := fun h ↦ hkl (congrArg Fin.val h).symm
        have hfl_fj : fl ≠ fj := fun h ↦ hkl (congrArg Fin.val h).symm
        rw [hvan fl (Or.inl ⟨by simp [eX, hfl_fk], by simp [eY, hfl_fi, hfl_fj]⟩)]
        simp [hkl]
      · have hfk_fl : fk ≠ fl := fun h ↦ hkl (congrArg Fin.val h)
        have hfk_fi : fk ≠ fi := fun h ↦ hik (congrArg Fin.val h).symm
        have hfk_fj : fk ≠ fj := fun h ↦ hik (congrArg Fin.val h).symm
        rw [hvan fk (Or.inl ⟨by simp [eX, hfk_fl], by simp [eY, hfk_fi, hfk_fj]⟩)]
        simp [hkl]
  · rcases eq_or_ne i k with rfl | hik
    · rcases eq_or_ne j l with rfl | hjl
      · have heq : (fun ω ↦ Y i ω * Y j ω * X i ω * X j ω) =
            fun ω ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (X i ω, Y i ω) *
              (fun p : ℝ × ℝ ↦ p.1 * p.2) (X j ω, Y j ω) := by ext ω; ring
        rw [heq, hpair i j hi hj hij (fun p ↦ p.1 * p.2) (fun p ↦ p.1 * p.2)
          (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd),
          hXY i hi, hXY j hj, ← sq]
        simp [hij]
      · by_cases hil : i = l
        · subst hil
          have hfj_fi : fj ≠ fi := fun h ↦ hij (congrArg Fin.val h).symm
          have hfj_fk : fj ≠ fk := fun h ↦ hij (congrArg Fin.val h).symm
          have hfj_fl : fj ≠ fl := fun h ↦ hij (congrArg Fin.val h).symm
          rw [hvan fj (Or.inr ⟨by simp [eX, hfj_fk, hfj_fl], by simp [eY, hfj_fi]⟩)]
          simp [hij, hjl]
        · have hfl_fk : fl ≠ fk := fun h ↦ hil (congrArg Fin.val h).symm
          have hfl_fi : fl ≠ fi := fun h ↦ hil (congrArg Fin.val h).symm
          have hfl_fj : fl ≠ fj := fun h ↦ hjl (congrArg Fin.val h).symm
          rw [hvan fl (Or.inl ⟨by simp [eX, hfl_fk], by simp [eY, hfl_fi, hfl_fj]⟩)]
          simp [hij, hjl, hil]
    · rcases eq_or_ne i l with rfl | hil
      · rcases eq_or_ne j k with rfl | hjk
        · have heq : (fun ω ↦ Y i ω * Y j ω * X j ω * X i ω) =
              fun ω ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (X i ω, Y i ω) *
                (fun p : ℝ × ℝ ↦ p.1 * p.2) (X j ω, Y j ω) := by ext ω; ring
          rw [heq, hpair i j hi hj hij (fun p ↦ p.1 * p.2) (fun p ↦ p.1 * p.2)
            (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd),
            hXY i hi, hXY j hj, ← sq]
          simp [hij, hij.symm]
        · have hfk_fl : fk ≠ fl := fun h ↦ hik (congrArg Fin.val h).symm
          have hfk_fi : fk ≠ fi := fun h ↦ hik (congrArg Fin.val h).symm
          have hfk_fj : fk ≠ fj := fun h ↦ hjk (congrArg Fin.val h).symm
          rw [hvan fk (Or.inl ⟨by simp [eX, hfk_fl], by simp [eY, hfk_fi, hfk_fj]⟩)]
          simp [hij, hik, hjk]
      · have hfi_fk : fi ≠ fk := fun h ↦ hik (congrArg Fin.val h)
        have hfi_fl : fi ≠ fl := fun h ↦ hil (congrArg Fin.val h)
        have hfi_fj : fi ≠ fj := fun h ↦ hij (congrArg Fin.val h)
        rw [hvan fi (Or.inr ⟨by simp [eX, hfi_fk, hfi_fl], by simp [eY, hfi_fj]⟩)]
        simp [hij, hik, hil]

private lemma sum_ne_const_range (N : ℕ) (c : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i ≠ j then c else 0) =
      (N : ℝ) * ((N : ℝ) - 1) * c := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hinner : ∀ i ∈ range N, ∑ j ∈ range N, (if i ≠ j then c else 0) =
        ((N : ℝ) - 1) * c := fun i hi ↦ by
      have heq : ∑ j ∈ range N, (if i ≠ j then c else 0) = ∑ j ∈ (range N).erase i, c := by
        rw [sum_congr rfl fun j _ ↦ if_congr ne_comm rfl rfl, ← sum_filter, Finset.filter_ne']
      rw [heq, sum_const, card_erase_of_mem hi, card_range, nsmul_eq_mul,
        Nat.cast_sub hN1, Nat.cast_one]
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]; ring

private lemma sum_eq_const_range (N : ℕ) (c : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i = j then c else 0) = (N : ℝ) * c := by
  have hinner : ∀ i ∈ range N, ∑ j ∈ range N, (if i = j then c else 0) = c := fun i hi ↦ by
    simp [Finset.sum_ite_eq, hi]
  rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]

private lemma integral_sum₂ {N : ℕ} {f : ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, Integrable (f i j) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, f i j ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∫ ω, f i j ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦
    integrable_finsetSum _ fun j hj ↦ hf i (mem_range.mp hi) j (mem_range.mp hj)]
  exact sum_congr rfl fun i hi ↦
    integral_finsetSum _ fun j hj ↦ hf i (mem_range.mp hi) j (mem_range.mp hj)

private lemma integral_sum₃ {N : ℕ} {f : ℕ → ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, ∀ k < N, Integrable (f i j k) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f i j k ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∫ ω, f i j k ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦
      hf i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk)]
  exact sum_congr rfl fun i hi ↦
    integral_sum₂ (fun j hj k hk ↦ hf i (mem_range.mp hi) j hj k hk)

private lemma integral_sum₄ {N : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, ∀ k < N, ∀ l < N, Integrable (f i j k l) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, f i j k l ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, ∫ ω, f i j k l ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      hf i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk) l (mem_range.mp hl)]
  exact sum_congr rfl fun i hi ↦
    integral_sum₃ (fun j hj k hk l hl ↦ hf i (mem_range.mp hi) j hj k hk l hl)

private lemma integral_biv_centered_moments [IsProbabilityMeasure μ]
    {N : ℕ} {X Y : ℕ → Ω → ℝ} {μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hX1 : ∀ n < N, ∫ ω, X n ω ∂μ = 0) (hY1 : ∀ n < N, ∫ ω, Y n ω ∂μ = 0)
    (hX2 : ∀ n < N, ∫ ω, X n ω ^ 2 ∂μ = μ₂₀) (hY2 : ∀ n < N, ∫ ω, Y n ω ^ 2 ∂μ = μ₀₂)
    (hXY : ∀ n < N, ∫ ω, X n ω * Y n ω ∂μ = μ₁₁)
    (hX2Y2 : ∀ n < N, ∫ ω, X n ω ^ 2 * Y n ω ^ 2 ∂μ = μ₂₂)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    (∫ ω, bivariatePowerSum 2 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ = (N : ℝ) * μ₂₂) ∧
    (∫ ω, bivariatePowerSum 1 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2) ∧
    (∫ ω, bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 1 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ = (N : ℝ) * μ₂₂) ∧
    (∫ ω, bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 2 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ = (N : ℝ) * μ₂₂) ∧
    (∫ ω, bivariatePowerSum 0 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 2 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀)) ∧
    (∫ ω, bivariatePowerSum 0 2 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀)) ∧
    (∫ ω, bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 *
        bivariatePowerSum 2 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀)) ∧
    (∫ ω, bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) *
        bivariatePowerSum 1 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2) ∧
    (∫ ω, bivariatePowerSum 0 1 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 *
        bivariatePowerSum 1 0 N (fun n ↦ X n ω) (fun n ↦ Y n ω) ^ 2 ∂μ =
      (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀ + 2 * μ₁₁ ^ 2)) := by
  have hi4 (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < N)
      (l : ℕ) (hl : l < N) : Integrable (fun ω ↦ Y i ω * Y j ω * X k ω * X l ω) μ :=
    integrable_mul_four_of_memLp_four (hY i hi) (hY j hj) (hX k hk) (hX l hl)
  have h4 {i j k l : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N) :=
    integral_biv_yyxx hX hY hX1 hY1 hX2 hY2 hXY hX2Y2 hindep hi hj hk hl
  have hite_left (P : Prop) [Decidable P] (f : ℕ → ℝ) :
      ∑ k ∈ range N, (if P then f k else 0) = if P then ∑ k ∈ range N, f k else 0 := by
    split_ifs <;> simp
  have hsum2_split (a b : ℝ) :
      ∑ i ∈ range N, ∑ j ∈ range N, ((if i = j then a else 0) + (if i ≠ j then b else 0)) =
        (N : ℝ) * a + (N : ℝ) * ((N : ℝ) - 1) * b := by
    simp_rw [sum_add_distrib]; rw [sum_eq_const_range, sum_ne_const_range]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bivariatePowerSum_apply]
    rw [integral_finsetSum _ fun n hn ↦ by
      have hm : (fun ω ↦ X n ω ^ 2 * Y n ω ^ 2) = fun ω ↦ X n ω * X n ω * Y n ω * Y n ω := by
        ext ω; ring
      rw [hm]
      exact integrable_mul_four_of_memLp_four (hX n (mem_range.mp hn)) (hX n (mem_range.mp hn))
        (hY n (mem_range.mp hn)) (hY n (mem_range.mp hn))]
    rw [sum_congr rfl fun n hn ↦ hX2Y2 n (mem_range.mp hn), sum_const, card_range, nsmul_eq_mul]
  · simp_rw [bivariatePowerSum_one_one_sq_eq]
    have hperm (ω : Ω) (i j : ℕ) : X i ω * Y i ω * X j ω * Y j ω =
        Y i ω * Y j ω * X i ω * X j ω := by ring
    simp_rw [hperm]
    rw [integral_sum₂ (fun i hi j hj ↦ hi4 i hi j hj i hi j hj)]
    refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (hsum2_split _ _)
    rw [h4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hi) (mem_range.mp hj)]
    by_cases hij : i = j <;> simp [hij]
  · simp_rw [bivariatePowerSum_one_zero_mul_one_two_eq]
    have hperm (ω : Ω) (i j : ℕ) : X i ω * X j ω * Y j ω * Y j ω =
        Y j ω * Y j ω * X i ω * X j ω := by ring
    simp_rw [hperm]
    rw [integral_sum₂ (fun i hi j hj ↦ hi4 j hj j hj i hi j hj)]
    refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (sum_eq_const_range _ _)
    rw [h4 (mem_range.mp hj) (mem_range.mp hj) (mem_range.mp hi) (mem_range.mp hj)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp_rw [bivariatePowerSum_zero_one_mul_two_one_eq]
    have hperm (ω : Ω) (i j : ℕ) : Y i ω * X j ω * X j ω * Y j ω =
        Y i ω * Y j ω * X j ω * X j ω := by ring
    simp_rw [hperm]
    rw [integral_sum₂ (fun i hi j hj ↦ hi4 i hi j hj j hj j hj)]
    refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (sum_eq_const_range _ _)
    rw [h4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hj) (mem_range.mp hj)]
    by_cases hij : i = j <;> simp [hij]
  · simp_rw [bivariatePowerSum_zero_two_mul_two_zero_eq]
    rw [integral_sum₂ (fun i hi j hj ↦ hi4 i hi i hi j hj j hj)]
    refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (hsum2_split _ _)
    rw [h4 (mem_range.mp hi) (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hj)]
    by_cases hij : i = j <;> simp [hij]
  · simp_rw [bivariatePowerSum_zero_two_mul_one_zero_sq_eq]
    rw [integral_sum₃ (fun i hi j hj k hk ↦ hi4 i hi i hi j hj k hk)]
    have hstep : ∀ i ∈ range N, ∀ j ∈ range N, ∀ k ∈ range N,
        ∫ ω, Y i ω * Y i ω * X j ω * X k ω ∂μ =
          if j = k then (if i = j then μ₂₂ else 0) + (if i ≠ j then μ₀₂ * μ₂₀ else 0) else 0 := by
      intro i hi j hj k hk
      rw [h4 (mem_range.mp hi) (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)]
      rcases eq_or_ne j k with rfl | hjk
      · by_cases hij : i = j <;> simp [hij]
      · simp [hjk]
    rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
      hstep i hi j hj k hk]
    refine (sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_).trans (hsum2_split _ _)
    simp [Finset.sum_ite_eq, hj]
  · simp_rw [bivariatePowerSum_zero_one_sq_mul_two_zero_eq]
    rw [integral_sum₃ (fun i hi j hj k hk ↦ hi4 i hi j hj k hk k hk)]
    have hstep : ∀ i ∈ range N, ∀ j ∈ range N, ∀ k ∈ range N,
        ∫ ω, Y i ω * Y j ω * X k ω * X k ω ∂μ =
          if i = j then (if i = k then μ₂₂ else 0) + (if i ≠ k then μ₀₂ * μ₂₀ else 0) else 0 := by
      intro i hi j hj k hk
      rw [h4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hk)]
      rcases eq_or_ne i j with rfl | hij
      · by_cases hik : i = k <;> simp [hik]
      · rcases eq_or_ne i k with rfl | hik
        · simp [hij, hij.symm]
        · simp [hij, hik]
    rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
      hstep i hi j hj k hk]
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hsum2_split _ _)
    simp_rw [hite_left]; simp [Finset.sum_ite_eq, hi]
  · simp_rw [bivariatePowerSum_zero_one_mul_one_zero_mul_one_one_eq]
    have hperm (ω : Ω) (i j k : ℕ) : Y i ω * X j ω * X k ω * Y k ω =
        Y i ω * Y k ω * X j ω * X k ω := by ring
    simp_rw [hperm]
    rw [integral_sum₃ (fun i hi j hj k hk ↦ hi4 i hi k hk j hj k hk)]
    have hstep : ∀ i ∈ range N, ∀ j ∈ range N, ∀ k ∈ range N,
        ∫ ω, Y i ω * Y k ω * X j ω * X k ω ∂μ =
          if i = j then (if i = k then μ₂₂ else 0) + (if i ≠ k then μ₁₁ ^ 2 else 0) else 0 := by
      intro i hi j hj k hk
      rw [h4 (mem_range.mp hi) (mem_range.mp hk) (mem_range.mp hj) (mem_range.mp hk)]
      rcases eq_or_ne i j with rfl | hij
      · by_cases hik : i = k <;> simp [hik]
      · rcases eq_or_ne i k with rfl | hik
        · simp [hij, hij.symm]
        · simp [hij, hik]
    rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
      hstep i hi j hj k hk]
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hsum2_split _ _)
    simp_rw [hite_left]; simp [Finset.sum_ite_eq, hi]
  · simp_rw [bivariatePowerSum_zero_one_sq_mul_one_zero_sq_eq]
    rw [integral_sum₄ hi4,
      sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
        sum_congr rfl fun l hl ↦
          h4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)]
    simp_rw [sum_add_distrib]
    have s1 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = j ∧ k = l then (if i = k then μ₂₂ else μ₀₂ * μ₂₀) else 0) =
        (N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀) := by
      have hterm (i j k l : ℕ) :
          (if i = j ∧ k = l then (if i = k then μ₂₂ else μ₀₂ * μ₂₀) else 0) =
            if i = j then if k = l then
              (if i = k then μ₂₂ else 0) + (if i ≠ k then μ₀₂ * μ₂₀ else 0) else 0 else 0 := by
        rcases eq_or_ne i j with rfl | hij
        · rcases eq_or_ne k l with rfl | hkl
          · by_cases hik : i = k <;> simp [hik]
          · simp [hkl]
        · simp [hij]
      simp_rw [hterm]
      refine (sum_congr rfl fun i hi ↦ ?_).trans (hsum2_split _ _)
      simp_rw [hite_left]; simp only [Finset.sum_ite_eq, hi, ↓reduceIte]
      exact sum_congr rfl fun k hk ↦ by simp [hk]
    have s2 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = k ∧ j = l ∧ i ≠ j then μ₁₁ ^ 2 else 0) =
        (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2 := by
      have hterm (i j k l : ℕ) : (if i = k ∧ j = l ∧ i ≠ j then μ₁₁ ^ 2 else 0) =
          if i = k then if j = l then if i ≠ j then μ₁₁ ^ 2 else 0 else 0 else 0 := by
        by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = j <;> simp [h1, h2, h3]
      simp_rw [hterm]
      refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (sum_ne_const_range _ _)
      simp_rw [hite_left]; simp [Finset.sum_ite_eq, hi, hj]
    have s3 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = l ∧ j = k ∧ i ≠ j then μ₁₁ ^ 2 else 0) =
        (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2 := by
      have hterm (i j k l : ℕ) : (if i = l ∧ j = k ∧ i ≠ j then μ₁₁ ^ 2 else 0) =
          if j = k then if i = l then if i ≠ j then μ₁₁ ^ 2 else 0 else 0 else 0 := by
        by_cases h1 : i = l <;> by_cases h2 : j = k <;> by_cases h3 : i = j <;> simp [h1, h2, h3]
      simp_rw [hterm]
      refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (sum_ne_const_range _ _)
      simp_rw [hite_left]; simp [Finset.sum_ite_eq, hi, hj]
    rw [s1, s2, s3]; ring

private lemma nat_sub_ne_zero {N k : ℕ} (hk : k < N) : (N : ℝ) - (k : ℝ) ≠ 0 := by
  have h : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk
  linarith

/-- Unbiasedness of `ProbabilityTheory.mcSampleCovariance` under independent $L^4(\mu)$ pairs
with common means and common mixed central moment $\mu_{1,1}$, for $N \ge 2$. -/
theorem integral_mcSampleCovariance_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {X Y : ℕ → Ω → ℝ} {mX mY μ₁₁ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hmX : ∀ n < N, ∫ ω, X n ω ∂μ = mX) (hmY : ∀ n < N, ∫ ω, Y n ω ∂μ = mY)
    (h11 : ∀ n < N, mixedCentralMoment (X n) (Y n) 1 1 μ = μ₁₁)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    ∫ ω, mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ = μ₁₁ := by
  let Xc : ℕ → Ω → ℝ := fun n ω ↦ X n ω - mX
  let Yc : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - mY
  have hXc : ∀ n < N, MemLp (Xc n) 4 μ := fun n hn ↦ (hX n hn).sub (memLp_const mX)
  have hYc : ∀ n < N, MemLp (Yc n) 4 μ := fun n hn ↦ (hY n hn).sub (memLp_const mY)
  have hXc1 : ∀ n < N, ∫ ω, Xc n ω ∂μ = 0 := fun n hn ↦ by
    rw [integral_sub (integrable_of_memLp_four (hX n hn)) (integrable_const mX), hmX n hn,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hXYc : ∀ n < N, ∫ ω, Xc n ω * Yc n ω ∂μ = μ₁₁ := fun n hn ↦ by
    simpa only [mixedCentralMoment_apply, pow_one, hmX n hn, hmY n hn] using h11 n hn
  have hshift : (fun ω ↦ mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω)) =
      fun ω ↦ ((N : ℝ) * bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) -
        bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
        bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
    ext ω
    rw [← mcSampleCovariance_sub_const N (fun n ↦ X n ω) (fun n ↦ Y n ω) mX mY,
      mcSampleCovariance_eq_bivariatePowerSum]
  have hmul_int (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) :
      Integrable (fun ω ↦ Xc i ω * Yc j ω) μ :=
    ((hXc i hi).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      ((hYc j hj).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hint11 : Integrable (fun ω ↦
      bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) μ := by
    simp only [bivariatePowerSum_apply, pow_one]
    exact integrable_finsetSum _ fun n hn ↦ hmul_int n (mem_range.mp hn) n (mem_range.mp hn)
  have hprod_eq : (fun ω ↦ bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
      bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) =
      fun ω ↦ ∑ i ∈ range N, ∑ j ∈ range N, Xc i ω * Yc j ω := by
    ext ω
    simp only [bivariatePowerSum_apply, pow_one, pow_zero, mul_one, one_mul, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  have hint10_01 : Integrable (fun ω ↦
      bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
      bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) μ := by
    rw [hprod_eq]
    exact integrable_finsetSum _ fun i hi ↦
      integrable_finsetSum _ fun j hj ↦ hmul_int i (mem_range.mp hi) j (mem_range.mp hj)
  have hE11 : ∫ ω, bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ∂μ =
      (N : ℝ) * μ₁₁ := by
    simp only [bivariatePowerSum_apply, pow_one]
    rw [integral_finsetSum _ fun n hn ↦ hmul_int n (mem_range.mp hn) n (mem_range.mp hn),
      sum_congr rfl fun n hn ↦ hXYc n (mem_range.mp hn), sum_const, card_range, nsmul_eq_mul]
  have hindep_c : iIndepFun (fun i : Fin N ↦ fun ω ↦ (Xc i ω, Yc i ω)) μ :=
    hindep.comp (fun _ p ↦ (p.1 - mX, p.2 - mY))
      (fun _ ↦ (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
  have hE10_01 : ∫ ω, bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
      bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ∂μ = (N : ℝ) * μ₁₁ := by
    rw [hprod_eq, integral_sum₂ hmul_int]
    refine (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_).trans (sum_eq_const_range _ _)
    rcases eq_or_ne i j with rfl | hij
    · simp [hXYc i (mem_range.mp hi)]
    · have hij_fin : (⟨i, mem_range.mp hi⟩ : Fin N) ≠ ⟨j, mem_range.mp hj⟩ :=
        fun h ↦ hij (congrArg Fin.val h)
      have hind : Xc i ⟂ᵢ[μ] Yc j :=
        (hindep_c.indepFun hij_fin).comp measurable_fst measurable_snd
      rw [hind.integral_fun_mul_eq_mul_integral (hXc i (mem_range.mp hi)).aestronglyMeasurable
        (hYc j (mem_range.mp hj)).aestronglyMeasurable, hXc1 i (mem_range.mp hi), zero_mul]
      simp [hij]
  rw [hshift, integral_div, integral_sub (hint11.const_mul _) hint10_01, integral_const_mul,
    hE11, hE10_01]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_sub_ne_zero (by omega : 1 < N)
  field_simp [hN0, hN1]

/-- Unbiasedness of `ProbabilityTheory.mcSampleCovariance` for i.i.d. $L^4(\mu)$ pairs
$(X_n, Y_n)_{n < N}$ on a probability space when $N \ge 2$. -/
theorem integral_mcSampleCovariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {X Y : ℕ → Ω → ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    ∫ ω, mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      mixedCentralMoment (X 0) (Y 0) 1 1 μ :=
  integral_mcSampleCovariance_eq_of_moments hN hX hY
    (fun n hn ↦ ((hid n hn).comp measurable_fst).integral_eq)
    (fun n hn ↦ ((hid n hn).comp measurable_snd).integral_eq)
    (fun n hn ↦ (hid n hn).mixedCentralMoment_eq 1 1) hindep

/-- Exact variance of `ProbabilityTheory.mcSampleCovariance` under common-moment independent
$L^4(\mu)$ pairs for $N \ge 2$:
$\mathrm{Var}_\mu(s_N(X, Y)) = V_{2,N}^{\mathrm{biv}}(\mu_{2,0}, \mu_{0,2}, \mu_{1,1}, \mu_{2,2})
/ N$. -/
theorem variance_mcSampleCovariance_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {X Y : ℕ → Ω → ℝ} {mX mY μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hmX : ∀ n < N, ∫ ω, X n ω ∂μ = mX) (hmY : ∀ n < N, ∫ ω, Y n ω ∂μ = mY)
    (h20 : ∀ n < N, centralMoment (X n) 2 μ = μ₂₀)
    (h02 : ∀ n < N, centralMoment (Y n) 2 μ = μ₀₂)
    (h11 : ∀ n < N, mixedCentralMoment (X n) (Y n) 1 1 μ = μ₁₁)
    (h22 : ∀ n < N, mixedCentralMoment (X n) (Y n) 2 2 μ = μ₂₂)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    variance (fun ω ↦ mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ =
      bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ / (N : ℝ) := by
  let Xc : ℕ → Ω → ℝ := fun n ω ↦ X n ω - mX
  let Yc : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - mY
  obtain ⟨hXc, hYc, hXc1, hYc1, hXc2, hYc2, hXYc, hX2Y2c, hInd⟩ :=
    pair_centered_of_moments hX hY hmX hmY h20 h02 h11 h22 hindep
  obtain ⟨-, hE11sq, -, -, -, -, -, hE011011, hE01sq10sq⟩ :=
    integral_biv_centered_moments hXc hYc hXc1 hYc1 hXc2 hYc2 hXYc hX2Y2c hInd
  obtain ⟨-, m11, -, -, -, -, -, m011011, m0110⟩ := integrable_biv_monomials hXc hYc
  have hshift : (fun ω ↦ mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω)) =
      fun ω ↦ mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) := by
    ext ω; exact (mcSampleCovariance_sub_const N (fun n ↦ X n ω) (fun n ↦ Y n ω) mX mY).symm
  have hmean : ∫ ω, mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ∂μ = μ₁₁ := by
    rw [← hshift]
    exact integral_mcSampleCovariance_eq_of_moments hN hX hY hmX hmY h11 hindep
  rw [hshift, variance_eq_sub (memLp_mcSampleCovariance_two hXc hYc)]
  have i1 : Integrable (fun ω ↦ (N : ℝ) ^ 2 *
      bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ^ 2) μ :=
    m11.const_mul ((N : ℝ) ^ 2)
  have i2 : Integrable (fun ω ↦ (-2 * (N : ℝ)) *
      (bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
        bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
        bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω))) μ :=
    m011011.const_mul (-2 * (N : ℝ))
  have i12 : Integrable (fun ω ↦ (N : ℝ) ^ 2 *
      bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ^ 2 +
      (-2 * (N : ℝ)) * (bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
        bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
        bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω))) μ := i1.add i2
  have hsq : ∀ ω, ((fun ω ↦ mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) ^ 2) ω =
      (((N : ℝ) ^ 2 * bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ^ 2 +
        (-2 * (N : ℝ)) * (bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
          bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) *
          bivariatePowerSum 1 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω))) +
        bivariatePowerSum 0 1 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ^ 2 *
          bivariatePowerSum 1 0 N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ^ 2) /
      ((N : ℝ) * ((N : ℝ) - 1)) ^ 2 := fun ω ↦ by
    simp only [Pi.pow_apply, mcSampleCovariance_eq_bivariatePowerSum, div_pow]; ring
  have hsec : ∫ ω, ((fun ω ↦ mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) ^ 2) ω ∂μ =
      (((N : ℝ) ^ 2 * ((N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2) +
        (-2 * (N : ℝ)) * ((N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * μ₁₁ ^ 2)) +
        ((N : ℝ) * μ₂₂ + (N : ℝ) * ((N : ℝ) - 1) * (μ₀₂ * μ₂₀ + 2 * μ₁₁ ^ 2))) /
      ((N : ℝ) * ((N : ℝ) - 1)) ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_div,
      integral_add i12 m0110, integral_add i1 i2, integral_const_mul, integral_const_mul,
      hE11sq, hE011011, hE01sq10sq]
  change (∫ ω, ((fun ω ↦ mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω)) ^ 2) ω ∂μ) -
      (∫ ω, mcSampleCovariance N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) ∂μ) ^ 2 =
    bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ / (N : ℝ)
  rw [hsec, hmean, bivariateCovPopFactor_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_sub_ne_zero (by omega : 1 < N)
  field_simp [hN0, hN1]
  ring

/-- Exact variance of `ProbabilityTheory.mcSampleCovariance` for i.i.d. $L^4(\mu)$ pairs
$(X_n, Y_n)_{n < N}$ when $N \ge 2$. -/
theorem variance_mcSampleCovariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {X Y : ℕ → Ω → ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    variance (fun ω ↦ mcSampleCovariance N (fun n ↦ X n ω) (fun n ↦ Y n ω)) μ =
      bivariateCovPopFactor N (centralMoment (X 0) 2 μ) (centralMoment (Y 0) 2 μ)
        (mixedCentralMoment (X 0) (Y 0) 1 1 μ) (mixedCentralMoment (X 0) (Y 0) 2 2 μ) /
        (N : ℝ) :=
  variance_mcSampleCovariance_eq_of_moments hN hX hY
    (fun n hn ↦ ((hid n hn).comp measurable_fst).integral_eq)
    (fun n hn ↦ ((hid n hn).comp measurable_snd).integral_eq)
    (fun n hn ↦ ((hid n hn).comp measurable_fst).centralMoment_eq 2)
    (fun n hn ↦ ((hid n hn).comp measurable_snd).centralMoment_eq 2)
    (fun n hn ↦ (hid n hn).mixedCentralMoment_eq 1 1)
    (fun n hn ↦ (hid n hn).mixedCentralMoment_eq 2 2) hindep

/-- Exact variance of the coupled sample-variance difference $S_N^2(U) - S_N^2(V)$ for i.i.d.
$L^4(\mu)$ pairs $(U_n, V_n)_{n < N}$ ($N \ge 2$), expressed via the sum and difference variables
$X_0 = U_0 + V_0$ and $Y_0 = U_0 - V_0$. -/
theorem variance_sub_mcSampleBesselVariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {U V : ℕ → Ω → ℝ}
    (hU : ∀ n < N, MemLp (U n) 4 μ) (hV : ∀ n < N, MemLp (V n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (fun ω ↦ (U n ω, V n ω)) (fun ω ↦ (U 0 ω, V 0 ω)) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (U i ω, V i ω)) μ) :
    variance (fun ω ↦ mcSampleBesselVariance N (fun n ↦ U n ω) -
        mcSampleBesselVariance N (fun n ↦ V n ω)) μ =
      bivariateCovPopFactor N
        (centralMoment (fun ω ↦ U 0 ω + V 0 ω) 2 μ)
        (centralMoment (fun ω ↦ U 0 ω - V 0 ω) 2 μ)
        (mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 1 1 μ)
        (mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 2 2 μ) /
        (N : ℝ) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 - p.2)
  have hψ : Measurable ψ :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  have hpol : (fun ω ↦ mcSampleBesselVariance N (fun n ↦ U n ω) -
      mcSampleBesselVariance N (fun n ↦ V n ω)) =
      fun ω ↦ mcSampleCovariance N (fun n ↦ U n ω + V n ω) (fun n ↦ U n ω - V n ω) := by
    ext ω; exact mcSampleBesselVariance_sub_eq_mcSampleCovariance N _ _
  rw [hpol]
  exact variance_mcSampleCovariance_eq (X := fun n ω ↦ U n ω + V n ω)
    (Y := fun n ω ↦ U n ω - V n ω) hN (fun n hn ↦ (hU n hn).add (hV n hn))
    (fun n hn ↦ (hU n hn).sub (hV n hn)) (fun n hn ↦ (hid n hn).comp hψ)
    (hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ))

/-- Unbiasedness of `ProbabilityTheory.bivariateCovSampleFactor` under common-moment independent
$L^4(\mu)$ pairs for $N \ge 4$. -/
theorem integral_bivariateCovSampleFactor_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {X Y : ℕ → Ω → ℝ} {mX mY μ₂₀ μ₀₂ μ₁₁ μ₂₂ : ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hmX : ∀ n < N, ∫ ω, X n ω ∂μ = mX) (hmY : ∀ n < N, ∫ ω, Y n ω ∂μ = mY)
    (h20 : ∀ n < N, centralMoment (X n) 2 μ = μ₂₀)
    (h02 : ∀ n < N, centralMoment (Y n) 2 μ = μ₀₂)
    (h11 : ∀ n < N, mixedCentralMoment (X n) (Y n) 1 1 μ = μ₁₁)
    (h22 : ∀ n < N, mixedCentralMoment (X n) (Y n) 2 2 μ = μ₂₂)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    ∫ ω, bivariateCovSampleFactor N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      bivariateCovPopFactor N μ₂₀ μ₀₂ μ₁₁ μ₂₂ := by
  let Xc : ℕ → Ω → ℝ := fun n ω ↦ X n ω - mX
  let Yc : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - mY
  obtain ⟨hXc, hYc, hXc1, hYc1, hXc2, hYc2, hXYc, hX2Y2c, hInd⟩ :=
    pair_centered_of_moments hX hY hmX hmY h20 h02 h11 h22 hindep
  obtain ⟨hE22, hE11sq, hE1012, hE0121, hE0220, hE0210sq, hE01sq20, hE011011, hE01sq10sq⟩ :=
    integral_biv_centered_moments hXc hYc hXc1 hYc1 hXc2 hYc2 hXYc hX2Y2c hInd
  have hshift : (fun ω ↦ bivariateCovSampleFactor N (fun n ↦ X n ω) (fun n ↦ Y n ω)) =
      fun ω ↦ bivariateCovSampleFactor N (fun n ↦ Xc n ω) (fun n ↦ Yc n ω) := by
    ext ω; exact (bivariateCovSampleFactor_sub_const N _ _ mX mY).symm
  rw [hshift]
  simp_rw [bivariateCovSampleFactor_eq_sum_fin9]
  rw [integral_div, integral_finsetSum _ fun r _ ↦ integrable_bivFactorTerm hXc hYc r,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [bivFactorTerm, Fin.val_zero, Fin.val_succ, integral_const_mul, hE11sq, hE22, hE1012,
    hE0210sq, hE0220, hE01sq10sq, hE01sq20, hE0121, hE011011, bivariateCovPopFactor_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_sub_ne_zero (by omega : 1 < N)
  have hN2 : (N : ℝ) - 2 ≠ 0 := by simpa using nat_sub_ne_zero (by omega : 2 < N)
  have hN3 : (N : ℝ) - 3 ≠ 0 := by simpa using nat_sub_ne_zero (by omega : 3 < N)
  field_simp [hN0, hN1, hN2, hN3]
  ring

/-- Unbiasedness of `ProbabilityTheory.bivariateCovSampleFactor` for i.i.d. $L^4(\mu)$ pairs
$(X_n, Y_n)_{n < N}$ on a probability space when $N \ge 4$. -/
theorem integral_bivariateCovSampleFactor_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {X Y : ℕ → Ω → ℝ}
    (hX : ∀ n < N, MemLp (X n) 4 μ) (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (X i ω, Y i ω)) μ) :
    ∫ ω, bivariateCovSampleFactor N (fun n ↦ X n ω) (fun n ↦ Y n ω) ∂μ =
      bivariateCovPopFactor N (centralMoment (X 0) 2 μ) (centralMoment (Y 0) 2 μ)
        (mixedCentralMoment (X 0) (Y 0) 1 1 μ) (mixedCentralMoment (X 0) (Y 0) 2 2 μ) :=
  integral_bivariateCovSampleFactor_eq_of_moments hN hX hY
    (fun n hn ↦ ((hid n hn).comp measurable_fst).integral_eq)
    (fun n hn ↦ ((hid n hn).comp measurable_snd).integral_eq)
    (fun n hn ↦ ((hid n hn).comp measurable_fst).centralMoment_eq 2)
    (fun n hn ↦ ((hid n hn).comp measurable_snd).centralMoment_eq 2)
    (fun n hn ↦ (hid n hn).mixedCentralMoment_eq 1 1)
    (fun n hn ↦ (hid n hn).mixedCentralMoment_eq 2 2) hindep

/-- Variance-scaled unbiasedness of `ProbabilityTheory.coupledVarDiffSampleFactor`: for i.i.d.
$L^4(\mu)$ coupled pairs $(U_n, V_n)_{n < N}$ ($N \ge 4$),
$\int_\Omega \widehat{V}_{2,N}^{\mathrm{diff}}(U(\omega), V(\omega))\,\mathrm{d}\mu(\omega) =
N\,\mathrm{Var}_\mu(S_N^2(U) - S_N^2(V))$. -/
theorem integral_coupledVarDiffSampleFactor_eq_mul_variance [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {U V : ℕ → Ω → ℝ}
    (hU : ∀ n < N, MemLp (U n) 4 μ) (hV : ∀ n < N, MemLp (V n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (fun ω ↦ (U n ω, V n ω)) (fun ω ↦ (U 0 ω, V 0 ω)) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ fun ω ↦ (U i ω, V i ω)) μ) :
    ∫ ω, coupledVarDiffSampleFactor N (fun n ↦ U n ω) (fun n ↦ V n ω) ∂μ =
      (N : ℝ) * variance (fun ω ↦ mcSampleBesselVariance N (fun n ↦ U n ω) -
        mcSampleBesselVariance N (fun n ↦ V n ω)) μ := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 - p.2)
  have hψ : Measurable ψ :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [coupledVarDiffSampleFactor_apply]
  rw [variance_sub_mcSampleBesselVariance_eq (by omega) hU hV hid hindep,
    integral_bivariateCovSampleFactor_eq (X := fun n ω ↦ U n ω + V n ω)
      (Y := fun n ω ↦ U n ω - V n ω) hN (fun n hn ↦ (hU n hn).add (hV n hn))
      (fun n hn ↦ (hU n hn).sub (hV n hn)) (fun n hn ↦ (hid n hn).comp hψ)
      (hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ)),
    mul_div_cancel₀ _ hN0]

end BivariateSampleCovarianceMoments

/-! ### Multilevel Bessel-variance telescoping estimator -/

section MLMCVarianceEstimator

variable {Ω : Type*}

/-- The level-$\ell$ contribution to the multilevel Bessel-variance estimator: $S_{N_0}^2(u_0)$
at $\ell = 0$ and $S_{N_{\ell+1}}^2(u_{\ell+1}) - S_{N_{\ell+1}}^2(v_{\ell+1})$ at $\ell + 1$. -/
noncomputable def mlmcVarianceLevelTerm (ℓ : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) : ℝ :=
  match ℓ with
  | 0 => mcSampleBesselVariance (N 0) (u 0)
  | k + 1 => mcSampleBesselVariance (N (k + 1)) (u (k + 1)) -
      mcSampleBesselVariance (N (k + 1)) (v (k + 1))

/-- Definitional expansion of `ProbabilityTheory.mlmcVarianceLevelTerm`. -/
theorem mlmcVarianceLevelTerm_def (ℓ : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) :
    mlmcVarianceLevelTerm ℓ N u v =
      match ℓ with
      | 0 => mcSampleBesselVariance (N 0) (u 0)
      | k + 1 => mcSampleBesselVariance (N (k + 1)) (u (k + 1)) -
          mcSampleBesselVariance (N (k + 1)) (v (k + 1)) := by rfl

/-- Evaluation of `ProbabilityTheory.mlmcVarianceLevelTerm` at level $0$. -/
@[simp, grind =]
lemma mlmcVarianceLevelTerm_zero (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) :
    mlmcVarianceLevelTerm 0 N u v = mcSampleBesselVariance (N 0) (u 0) := by rfl

/-- Evaluation of `ProbabilityTheory.mlmcVarianceLevelTerm` at successor level $\ell + 1$. -/
@[simp, grind =]
lemma mlmcVarianceLevelTerm_succ (ℓ : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) :
    mlmcVarianceLevelTerm (ℓ + 1) N u v =
      mcSampleBesselVariance (N (ℓ + 1)) (u (ℓ + 1)) -
        mcSampleBesselVariance (N (ℓ + 1)) (v (ℓ + 1)) := by rfl

/-- The deterministic $L$-level telescoping Bessel-variance estimator
$h_2^{\mathrm{ML}}(L, N, u, v) = \sum_{\ell=0}^{L-1} Z_\ell$. -/
noncomputable def mlmcVarianceEstimator (L : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ range L, mlmcVarianceLevelTerm ℓ N u v

/-- Definitional expansion of `ProbabilityTheory.mlmcVarianceEstimator`. -/
theorem mlmcVarianceEstimator_def (L : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) :
    mlmcVarianceEstimator L N u v = ∑ ℓ ∈ range L, mlmcVarianceLevelTerm ℓ N u v := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcVarianceEstimator`. -/
@[simp, grind =]
lemma mlmcVarianceEstimator_apply (L : ℕ) (N : ℕ → ℕ) (u v : ℕ → ℕ → ℝ) :
    mlmcVarianceEstimator L N u v = ∑ ℓ ∈ range L, mlmcVarianceLevelTerm ℓ N u v := by rfl

/-- The random level-$\ell$ contribution $Z_\ell(\omega)$ to the multilevel Bessel-variance
estimator. -/
noncomputable def randomMLMCVarianceLevelTerm (ℓ : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  mlmcVarianceLevelTerm ℓ N (fun k n ↦ U k n ω) (fun k n ↦ V k n ω)

/-- Definitional expansion of `ProbabilityTheory.randomMLMCVarianceLevelTerm`. -/
theorem randomMLMCVarianceLevelTerm_def (ℓ : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCVarianceLevelTerm ℓ N U V ω =
      mlmcVarianceLevelTerm ℓ N (fun k n ↦ U k n ω) (fun k n ↦ V k n ω) := by rfl

/-- Evaluation of `ProbabilityTheory.randomMLMCVarianceLevelTerm` at level $0$. -/
@[simp, grind =]
lemma randomMLMCVarianceLevelTerm_zero (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCVarianceLevelTerm 0 N U V ω = mcSampleBesselVariance (N 0) (fun n ↦ U 0 n ω) := by
  rfl

/-- Evaluation of `ProbabilityTheory.randomMLMCVarianceLevelTerm` at successor level $\ell + 1$. -/
@[simp, grind =]
lemma randomMLMCVarianceLevelTerm_succ (ℓ : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCVarianceLevelTerm (ℓ + 1) N U V ω =
      mcSampleBesselVariance (N (ℓ + 1)) (fun n ↦ U (ℓ + 1) n ω) -
        mcSampleBesselVariance (N (ℓ + 1)) (fun n ↦ V (ℓ + 1) n ω) := by rfl

/-- The random $L$-level multilevel Bessel-variance estimator
$h_2^{\mathrm{ML}}(\omega) = \sum_{\ell=0}^{L-1} Z_\ell(\omega)$. -/
noncomputable def randomMLMCVarianceEstimator (L : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  mlmcVarianceEstimator L N (fun k n ↦ U k n ω) (fun k n ↦ V k n ω)

/-- Definitional expansion of `ProbabilityTheory.randomMLMCVarianceEstimator`. -/
theorem randomMLMCVarianceEstimator_def (L : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCVarianceEstimator L N U V ω =
      ∑ ℓ ∈ range L, randomMLMCVarianceLevelTerm ℓ N U V ω := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.randomMLMCVarianceEstimator`. -/
@[simp, grind =]
lemma randomMLMCVarianceEstimator_apply (L : ℕ) (N : ℕ → ℕ) (U V : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCVarianceEstimator L N U V ω =
      ∑ ℓ ∈ range L, randomMLMCVarianceLevelTerm ℓ N U V ω := by rfl

section MeasureTheoreticMLMCVariance

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a probability space, each random level term `ProbabilityTheory.randomMLMCVarianceLevelTerm`
lies in $L^2(\mu)$ when its level samples belong to $L^4(\mu)$. -/
theorem memLp_randomMLMCVarianceLevelTerm_two [IsProbabilityMeasure μ] {ℓ : ℕ} {N : ℕ → ℕ}
    {U V : ℕ → ℕ → Ω → ℝ}
    (hU : ∀ n < N ℓ, MemLp (U ℓ n) 4 μ)
    (hV : 0 < ℓ → ∀ n < N ℓ, MemLp (V ℓ n) 4 μ) :
    MemLp (randomMLMCVarianceLevelTerm ℓ N U V) 2 μ := by
  cases ℓ with
  | zero =>
    have heq : randomMLMCVarianceLevelTerm 0 N U V =
        fun ω ↦ mcSampleBesselVariance (N 0) (fun n ↦ U 0 n ω) := rfl
    rw [heq]
    exact memLp_mcSampleBesselVariance_two hU
  | succ k =>
    have heq : randomMLMCVarianceLevelTerm (k + 1) N U V =
        (fun ω ↦ mcSampleBesselVariance (N (k + 1)) (fun n ↦ U (k + 1) n ω)) -
        fun ω ↦ mcSampleBesselVariance (N (k + 1)) (fun n ↦ V (k + 1) n ω) := rfl
    rw [heq]
    exact (memLp_mcSampleBesselVariance_two hU).sub
      (memLp_mcSampleBesselVariance_two (hV (Nat.succ_pos k)))

/-- On a probability space, `ProbabilityTheory.randomMLMCVarianceEstimator` belongs to $L^2(\mu)$
when all level samples belong to $L^4(\mu)$. -/
theorem memLp_randomMLMCVarianceEstimator_two [IsProbabilityMeasure μ] {L : ℕ} {N : ℕ → ℕ}
    {U V : ℕ → ℕ → Ω → ℝ}
    (hU : ∀ ℓ < L, ∀ n < N ℓ, MemLp (U ℓ n) 4 μ)
    (hV : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, MemLp (V ℓ n) 4 μ) :
    MemLp (randomMLMCVarianceEstimator L N U V) 2 μ := by
  have heq : randomMLMCVarianceEstimator L N U V =
      ∑ ℓ ∈ range L, randomMLMCVarianceLevelTerm ℓ N U V := by
    ext ω; simp [randomMLMCVarianceEstimator_apply, Finset.sum_apply]
  rw [heq]
  exact memLp_finsetSum' _ fun ℓ hℓ ↦
    memLp_randomMLMCVarianceLevelTerm_two (hU ℓ (mem_range.mp hℓ)) (hV ℓ (mem_range.mp hℓ))

private lemma sum_telescoping_var (f : ℕ → ℝ) :
    ∀ k : ℕ, f 0 + ∑ ℓ ∈ range k, (f (ℓ + 1) - f ℓ) = f k
  | 0 => by simp
  | k + 1 => by rw [sum_range_succ, ← add_assoc, sum_telescoping_var f k]; ring

/-- Expectation telescoping for `ProbabilityTheory.randomMLMCVarianceEstimator`: when $L \ge 1$,
$N_\ell \ge 2$, each level's fine and coarse samples are homoscedastic pairwise uncorrelated
$L^4(\mu)$ sequences, and the marginal coarse variance matches the previous level's fine variance
($\mathrm{Var}_\mu(V_{\ell+1,0}) = \mathrm{Var}_\mu(U_{\ell,0})$), one has
$\int_\Omega h_2^{\mathrm{ML}}(\omega)\,\mathrm{d}\mu(\omega) = \mathrm{Var}_\mu(U_{L-1, 0})$. -/
theorem integral_randomMLMCVarianceEstimator_eq [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {N : ℕ → ℕ} (hN : ∀ ℓ < L, 2 ≤ N ℓ) {U V : ℕ → ℕ → Ω → ℝ}
    (hU : ∀ ℓ < L, ∀ n < N ℓ, MemLp (U ℓ n) 4 μ)
    (hV : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, MemLp (V ℓ n) 4 μ)
    (hU_mean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, U ℓ n ω ∂μ = ∫ ω, U ℓ 0 ω ∂μ)
    (hV_mean : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, ∫ ω, V ℓ n ω ∂μ = ∫ ω, V ℓ 0 ω ∂μ)
    (hU_var : ∀ ℓ < L, ∀ n < N ℓ, variance (U ℓ n) μ = variance (U ℓ 0) μ)
    (hV_var : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, variance (V ℓ n) μ = variance (V ℓ 0) μ)
    (hU_cov : ∀ ℓ < L, ∀ i < N ℓ, ∀ j < N ℓ, i ≠ j → cov[U ℓ i, U ℓ j; μ] = 0)
    (hV_cov : ∀ ℓ < L, 0 < ℓ → ∀ i < N ℓ, ∀ j < N ℓ, i ≠ j → cov[V ℓ i, V ℓ j; μ] = 0)
    (hmatch : ∀ ℓ, ℓ + 1 < L → variance (V (ℓ + 1) 0) μ = variance (U ℓ 0) μ) :
    ∫ ω, randomMLMCVarianceEstimator L N U V ω ∂μ = variance (U (L - 1) 0) μ := by
  have hint : ∀ ℓ ∈ range L, Integrable (randomMLMCVarianceLevelTerm ℓ N U V) μ := fun ℓ hℓ ↦
    (memLp_randomMLMCVarianceLevelTerm_two (hU ℓ (mem_range.mp hℓ))
      (hV ℓ (mem_range.mp hℓ))).integrable one_le_two
  simp only [randomMLMCVarianceEstimator_apply]
  rw [integral_finsetSum _ hint]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [sum_range_succ']
  have h0 : ∫ ω, randomMLMCVarianceLevelTerm 0 N U V ω ∂μ = variance (U 0 0) μ := by
    simp only [randomMLMCVarianceLevelTerm_zero]
    exact integral_mcSampleBesselVariance_eq (hN 0 (by omega))
      (fun n hn ↦ (hU 0 (by omega) n hn).mono_exponent (by norm_num))
      (hU_mean 0 (by omega)) (hU_var 0 (by omega)) (hU_cov 0 (by omega))
  have hsucc : ∀ ℓ ∈ range k, ∫ ω, randomMLMCVarianceLevelTerm (ℓ + 1) N U V ω ∂μ =
        variance (U (ℓ + 1) 0) μ - variance (U ℓ 0) μ := fun ℓ hℓ ↦ by
    have hℓ' : ℓ + 1 < k + 1 := by have := mem_range.mp hℓ; omega
    have hU_int := (memLp_mcSampleBesselVariance_two (hU (ℓ + 1) hℓ')).integrable one_le_two
    have hV_int :=
      (memLp_mcSampleBesselVariance_two (hV (ℓ + 1) hℓ' (Nat.succ_pos ℓ))).integrable one_le_two
    simp only [randomMLMCVarianceLevelTerm_succ]
    rw [integral_sub hU_int hV_int,
      integral_mcSampleBesselVariance_eq (hN (ℓ + 1) hℓ')
        (fun n hn ↦ (hU (ℓ + 1) hℓ' n hn).mono_exponent (by norm_num))
        (hU_mean (ℓ + 1) hℓ') (hU_var (ℓ + 1) hℓ') (hU_cov (ℓ + 1) hℓ'),
      integral_mcSampleBesselVariance_eq (hN (ℓ + 1) hℓ')
        (fun n hn ↦ (hV (ℓ + 1) hℓ' (Nat.succ_pos ℓ) n hn).mono_exponent (by norm_num))
        (hV_mean (ℓ + 1) hℓ' (Nat.succ_pos ℓ)) (hV_var (ℓ + 1) hℓ' (Nat.succ_pos ℓ))
        (hV_cov (ℓ + 1) hℓ' (Nat.succ_pos ℓ)),
      hmatch ℓ hℓ']
  rw [h0, sum_congr rfl hsucc, add_comm, sum_telescoping_var (fun ℓ ↦ variance (U ℓ 0) μ) k]; simp

/-- Levelwise-independent variance additivity for `ProbabilityTheory.randomMLMCVarianceEstimator`:
under pairwise independence of the level terms $(Z_\ell)_{\ell < L}$,
$\mathrm{Var}_\mu(h_2^{\mathrm{ML}}) = \sum_{\ell=0}^{L-1} \mathrm{Var}_\mu(Z_\ell)$. -/
theorem variance_randomMLMCVarianceEstimator_eq [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {U V : ℕ → ℕ → Ω → ℝ}
    (hU : ∀ ℓ < L, ∀ n < N ℓ, MemLp (U ℓ n) 4 μ)
    (hV : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, MemLp (V ℓ n) 4 μ)
    (hindep : (↑(range L) : Set ℕ).Pairwise
      (fun ℓ₁ ℓ₂ ↦ IndepFun (randomMLMCVarianceLevelTerm ℓ₁ N U V)
        (randomMLMCVarianceLevelTerm ℓ₂ N U V) μ)) :
    variance (randomMLMCVarianceEstimator L N U V) μ =
      ∑ ℓ ∈ range L, variance (randomMLMCVarianceLevelTerm ℓ N U V) μ := by
  have heq : randomMLMCVarianceEstimator L N U V =
      ∑ ℓ ∈ range L, randomMLMCVarianceLevelTerm ℓ N U V := by
    ext ω; simp [randomMLMCVarianceEstimator_apply, Finset.sum_apply]
  rw [heq]
  exact IndepFun.variance_sum (fun ℓ hℓ ↦ memLp_randomMLMCVarianceLevelTerm_two
    (hU ℓ (mem_range.mp hℓ)) (hV ℓ (mem_range.mp hℓ))) hindep

/-- Mean squared error decomposition for `ProbabilityTheory.randomMLMCVarianceEstimator`:
$\mathrm{MSE}_\mu(h_2^{\mathrm{ML}}, q) = \sum_{\ell=0}^{L-1} \mathrm{Var}_\mu(Z_\ell) +
(\mathrm{Var}_\mu(U_{L-1, 0}) - q)^2$. -/
theorem meanSquaredError_randomMLMCVarianceEstimator_eq [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {N : ℕ → ℕ} (hN : ∀ ℓ < L, 2 ≤ N ℓ) {U V : ℕ → ℕ → Ω → ℝ} (q : ℝ)
    (hU : ∀ ℓ < L, ∀ n < N ℓ, MemLp (U ℓ n) 4 μ)
    (hV : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, MemLp (V ℓ n) 4 μ)
    (hU_mean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, U ℓ n ω ∂μ = ∫ ω, U ℓ 0 ω ∂μ)
    (hV_mean : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, ∫ ω, V ℓ n ω ∂μ = ∫ ω, V ℓ 0 ω ∂μ)
    (hU_var : ∀ ℓ < L, ∀ n < N ℓ, variance (U ℓ n) μ = variance (U ℓ 0) μ)
    (hV_var : ∀ ℓ < L, 0 < ℓ → ∀ n < N ℓ, variance (V ℓ n) μ = variance (V ℓ 0) μ)
    (hU_cov : ∀ ℓ < L, ∀ i < N ℓ, ∀ j < N ℓ, i ≠ j → cov[U ℓ i, U ℓ j; μ] = 0)
    (hV_cov : ∀ ℓ < L, 0 < ℓ → ∀ i < N ℓ, ∀ j < N ℓ, i ≠ j → cov[V ℓ i, V ℓ j; μ] = 0)
    (hmatch : ∀ ℓ, ℓ + 1 < L → variance (V (ℓ + 1) 0) μ = variance (U ℓ 0) μ)
    (hindep : (↑(range L) : Set ℕ).Pairwise
      (fun ℓ₁ ℓ₂ ↦ IndepFun (randomMLMCVarianceLevelTerm ℓ₁ N U V)
        (randomMLMCVarianceLevelTerm ℓ₂ N U V) μ)) :
    meanSquaredError (randomMLMCVarianceEstimator L N U V) q μ =
      (∑ ℓ ∈ range L, variance (randomMLMCVarianceLevelTerm ℓ N U V) μ) +
        (variance (U (L - 1) 0) μ - q) ^ 2 := by
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq
      (memLp_randomMLMCVarianceEstimator_two hU hV) q,
    variance_randomMLMCVarianceEstimator_eq hU hV hindep,
    estimatorBias_apply,
    integral_randomMLMCVarianceEstimator_eq hL hN hU hV hU_mean hV_mean hU_var hV_var
      hU_cov hV_cov hmatch]

end MeasureTheoreticMLMCVariance

end MLMCVarianceEstimator

/-! ### Four-sample independent Rademacher-pair non-vacuity witness -/

section Witnesses

/-- Joint non-vacuity witness on `Fin 4 → Bool × Bool`: four i.i.d. pairs $(X_n, Y_n)$ of
independent symmetric $\{-1, +1\}$ Rademacher coordinates (giving coupled pairs
$U_n = (X_n + Y_n) / 2$, $V_n = (X_n - Y_n) / 2$ with $U_n + V_n = X_n$, $U_n - V_n = Y_n$)
satisfy all hypotheses of `ProbabilityTheory.integral_mcSampleCovariance_eq`,
`ProbabilityTheory.variance_mcSampleCovariance_eq`,
`ProbabilityTheory.variance_sub_mcSampleBesselVariance_eq`,
`ProbabilityTheory.integral_bivariateCovSampleFactor_eq`, and
`ProbabilityTheory.integral_coupledVarDiffSampleFactor_eq_mul_variance`, with
$\mu_{2,0} = \mu_{0,2} = \mu_{2,2} = 1$, $\mu_{1,1} = 0$,
$\mathrm{Var}(s_4(X, Y)) = \mathrm{Var}(S_4^2(U) - S_4^2(V)) = 1 / 3$, and
$\mathbb{E}[\widehat{V}_{2,4}^{\mathrm{biv}}(X, Y)] =
\mathbb{E}[\widehat{V}_{2,4}^{\mathrm{diff}}(U, V)] = 4 / 3$. -/
theorem exists_iid_four_coupledVariance_witness :
    ∃ (μ : Measure (Fin 4 → Bool × Bool)) (U V : ℕ → (Fin 4 → Bool × Bool) → ℝ),
      IsProbabilityMeasure μ ∧ (∀ n < 4, MemLp (U n) 4 μ) ∧ (∀ n < 4, MemLp (V n) 4 μ) ∧
      (∀ n < 4, IdentDistrib (fun ω ↦ (U n ω, V n ω)) (fun ω ↦ (U 0 ω, V 0 ω)) μ μ) ∧
      iIndepFun (fun i : Fin 4 ↦ fun ω ↦ (U i ω, V i ω)) μ ∧
      centralMoment (fun ω ↦ U 0 ω + V 0 ω) 2 μ = 1 ∧
      centralMoment (fun ω ↦ U 0 ω - V 0 ω) 2 μ = 1 ∧
      mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 1 1 μ = 0 ∧
      mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 2 2 μ = 1 ∧
      ∫ ω, mcSampleCovariance 4 (fun n ↦ U n ω + V n ω) (fun n ↦ U n ω - V n ω) ∂μ = 0 ∧
      variance (fun ω ↦ mcSampleBesselVariance 4 (fun n ↦ U n ω) -
        mcSampleBesselVariance 4 (fun n ↦ V n ω)) μ = 1 / 3 ∧
      ∫ ω, coupledVarDiffSampleFactor 4 (fun n ↦ U n ω) (fun n ↦ V n ω) ∂μ = 4 / 3 := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  let ν₂ : Measure (Bool × Bool) := ν.prod ν
  have hν₂_prob : IsProbabilityMeasure ν₂ := inferInstance
  let μ : Measure (Fin 4 → Bool × Bool) := Measure.pi (fun _ : Fin 4 ↦ ν₂)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let pairUV : Bool × Bool → ℝ × ℝ := fun p ↦ ((rad p.1 + rad p.2) / 2, (rad p.1 - rad p.2) / 2)
  let U : ℕ → (Fin 4 → Bool × Bool) → ℝ := fun n ω ↦
    if h : n < 4 then (pairUV (ω ⟨n, h⟩)).1 else 0
  let V : ℕ → (Fin 4 → Bool × Bool) → ℝ := fun n ω ↦
    if h : n < 4 then (pairUV (ω ⟨n, h⟩)).2 else 0
  have hpair_meas : Measurable pairUV := Measurable.of_discrete
  have hU_meas : ∀ n < 4, Measurable (U n) := fun n hn ↦ by
    have heq : U n = fun ω ↦ (pairUV (ω ⟨n, hn⟩)).1 := by ext ω; simp [U, hn]
    rw [heq]; exact (measurable_fst.comp hpair_meas).comp (measurable_pi_apply (⟨n, hn⟩ : Fin 4))
  have hV_meas : ∀ n < 4, Measurable (V n) := fun n hn ↦ by
    have heq : V n = fun ω ↦ (pairUV (ω ⟨n, hn⟩)).2 := by ext ω; simp [V, hn]
    rw [heq]; exact (measurable_snd.comp hpair_meas).comp (measurable_pi_apply (⟨n, hn⟩ : Fin 4))
  have hU_memLp : ∀ n < 4, MemLp (U n) 4 μ := fun n hn ↦
    MemLp.of_bound (hU_meas n hn).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      simp only [U, hn, ↓reduceDIte, pairUV, rad]
      cases (ω ⟨n, hn⟩).1 <;> cases (ω ⟨n, hn⟩).2 <;> norm_num)
  have hV_memLp : ∀ n < 4, MemLp (V n) 4 μ := fun n hn ↦
    MemLp.of_bound (hV_meas n hn).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      simp only [V, hn, ↓reduceDIte, pairUV, rad]
      cases (ω ⟨n, hn⟩).1 <;> cases (ω ⟨n, hn⟩).2 <;> norm_num)
  have h_mp : ∀ i : Fin 4, MeasurePreserving (fun ω : Fin 4 → Bool × Bool ↦ ω i) μ ν₂ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin 4 ↦ ν₂) i
  have hid : ∀ n < 4,
      IdentDistrib (fun ω ↦ (U n ω, V n ω)) (fun ω ↦ (U 0 ω, V 0 ω)) μ μ := fun n hn ↦ by
    have h1 : (fun ω ↦ (U n ω, V n ω)) = pairUV ∘ (fun ω : Fin 4 → Bool × Bool ↦ ω ⟨n, hn⟩) := by
      ext ω <;> simp [U, V, hn]
    have h0 : (fun ω ↦ (U 0 ω, V 0 ω)) = pairUV ∘ (fun ω : Fin 4 → Bool × Bool ↦ ω 0) := by
      ext ω <;> simp [U, V]
    rw [h1, h0]
    refine ⟨(hpair_meas.comp (measurable_pi_apply (⟨n, hn⟩ : Fin 4))).aemeasurable,
      (hpair_meas.comp (measurable_pi_apply (0 : Fin 4))).aemeasurable, ?_⟩
    rw [← Measure.map_map hpair_meas (measurable_pi_apply (⟨n, hn⟩ : Fin 4)),
      ← Measure.map_map hpair_meas (measurable_pi_apply (0 : Fin 4)),
      (h_mp ⟨n, hn⟩).map_eq, (h_mp 0).map_eq]
  have hindep : iIndepFun (fun i : Fin 4 ↦ fun ω ↦ (U i ω, V i ω)) μ := by
    have hpi : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → Bool × Bool) ↦ pairUV (ω i)) μ :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp (fun _ ↦ pairUV)
        (fun _ ↦ hpair_meas)
    exact hpi.congr fun i ↦ Filter.EventuallyEq.of_eq (by ext ω <;> simp [U, V, i.2])
  have hint_ν : ∀ g : Bool → ℝ, ∫ b, g b ∂ν = (g true + g false) / 2 := fun g ↦ by
    have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf
    have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf
    dsimp only [ν]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_div]; ring
  have hint_ν₂ : ∀ g : Bool × Bool → ℝ, ∫ p, g p ∂ν₂ =
      (g (true, true) + g (true, false) + g (false, true) + g (false, false)) / 4 := fun g ↦ by
    dsimp only [ν₂]
    rw [integral_prod g Integrable.of_finite]
    simp_rw [hint_ν]; ring
  have hpush : ∀ g : Bool × Bool → ℝ, ∫ ω, g (ω 0) ∂μ = ∫ p, g p ∂ν₂ := fun g ↦ by
    have hmp : Measure.map (fun ω : Fin 4 → Bool × Bool ↦ ω 0) μ = ν₂ := (h_mp 0).map_eq
    have hg_meas : AEStronglyMeasurable g ν₂ :=
      (Measurable.of_discrete : Measurable g).aestronglyMeasurable
    have hint := integral_map (h_mp 0).aemeasurable (hmp ▸ hg_meas)
    rw [hmp] at hint; exact hint.symm
  have h0lt : (0 : ℕ) < 4 := by omega
  have hX0_eq : (fun ω ↦ U 0 ω + V 0 ω) = fun ω ↦ rad (ω 0).1 := by
    ext ω; simp only [U, V, h0lt, ↓reduceDIte, Fin.zero_eta, pairUV]; ring
  have hY0_eq : (fun ω ↦ U 0 ω - V 0 ω) = fun ω ↦ rad (ω 0).2 := by
    ext ω; simp only [U, V, h0lt, ↓reduceDIte, Fin.zero_eta, pairUV]; ring
  have hmX0 : ∫ ω, rad (ω 0).1 ∂μ = 0 := by rw [hpush (fun p ↦ rad p.1), hint_ν₂]; norm_num [rad]
  have hmY0 : ∫ ω, rad (ω 0).2 ∂μ = 0 := by rw [hpush (fun p ↦ rad p.2), hint_ν₂]; norm_num [rad]
  have h20 : centralMoment (fun ω ↦ U 0 ω + V 0 ω) 2 μ = 1 := by
    rw [hX0_eq]; simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmX0, sub_zero]
    rw [hpush (fun p ↦ rad p.1 ^ 2), hint_ν₂]; norm_num [rad]
  have h02 : centralMoment (fun ω ↦ U 0 ω - V 0 ω) 2 μ = 1 := by
    rw [hY0_eq]; simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmY0, sub_zero]
    rw [hpush (fun p ↦ rad p.2 ^ 2), hint_ν₂]; norm_num [rad]
  have h11 : mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 1 1 μ = 0 := by
    rw [hX0_eq, hY0_eq]; simp only [mixedCentralMoment_apply, pow_one, hmX0, hmY0, sub_zero]
    rw [hpush (fun p ↦ rad p.1 * rad p.2), hint_ν₂]; norm_num [rad]
  have h22 : mixedCentralMoment (fun ω ↦ U 0 ω + V 0 ω) (fun ω ↦ U 0 ω - V 0 ω) 2 2 μ = 1 := by
    rw [hX0_eq, hY0_eq]; simp only [mixedCentralMoment_apply, hmX0, hmY0, sub_zero]
    rw [hpush (fun p ↦ rad p.1 ^ 2 * rad p.2 ^ 2), hint_ν₂]; norm_num [rad]
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 - p.2)
  have hψ : Measurable ψ :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  have hcov_int : ∫ ω, mcSampleCovariance 4 (fun n ↦ U n ω + V n ω)
      (fun n ↦ U n ω - V n ω) ∂μ = 0 := by
    rw [integral_mcSampleCovariance_eq (X := fun n ω ↦ U n ω + V n ω)
      (Y := fun n ω ↦ U n ω - V n ω) (by omega)
      (fun n hn ↦ (hU_memLp n hn).add (hV_memLp n hn))
      (fun n hn ↦ (hU_memLp n hn).sub (hV_memLp n hn))
      (fun n hn ↦ (hid n hn).comp hψ) (hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ)), h11]
  have hvar : variance (fun ω ↦ mcSampleBesselVariance 4 (fun n ↦ U n ω) -
      mcSampleBesselVariance 4 (fun n ↦ V n ω)) μ = 1 / 3 := by
    rw [variance_sub_mcSampleBesselVariance_eq (by omega) hU_memLp hV_memLp hid hindep,
      h20, h02, h11, h22, bivariateCovPopFactor_apply]; norm_num
  have hdiff_int : ∫ ω, coupledVarDiffSampleFactor 4 (fun n ↦ U n ω) (fun n ↦ V n ω) ∂μ =
      4 / 3 := by
    rw [integral_coupledVarDiffSampleFactor_eq_mul_variance le_rfl hU_memLp hV_memLp hid hindep,
      hvar]; norm_num
  exact ⟨μ, U, V, hμ_prob, hU_memLp, hV_memLp, hid, hindep, h20, h02, h11, h22, hcov_int,
    hvar, hdiff_int⟩

end Witnesses

end ProbabilityTheory
